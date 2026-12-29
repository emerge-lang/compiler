package compiler.compiler.moduleinterface

import compiler.binding.context.ModuleContext
import compiler.binding.context.SoftwareContext
import compiler.compiler.negative.IntegrationTestModule
import compiler.compiler.negative.emptySoftwareContext
import compiler.compiler.negative.registerModule
import compiler.compiler.negative.shouldFind
import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.Diagnostic
import compiler.diagnostic.ElementNotAccessibleDiagnostic
import compiler.diagnostic.PurityViolationDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.UnresolvableFunctionOverloadDiagnostic
import compiler.diagnostic.UnresolvableImportDiagnostic
import compiler.moduleinterface.InvalidModuleInterfaceException
import compiler.moduleinterface.ModuleInterface
import compiler.moduleinterface.ModuleInterfaceWriter
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseType
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.backend.api.ir.independentToString
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.assertions.throwables.shouldThrow
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldNotBeEmpty
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.deleteIfExists
import kotlin.io.path.writeBytes

private const val VERSION = "test-version"

private val builtins: Pair<ModuleInterfaceWriter.Result, Map<String, String>> by lazy {
    val swCtx = emptySoftwareContext()
    Pair(ModuleInterfaceWriter.write(swCtx.modulesForTest, VERSION, includeAll = true), describe(swCtx.toBackendIr()))
}

private val SoftwareContext.modulesForTest: List<ModuleContext> get() = toBackendIr().modules.map { getRegisteredModule(it.name) }

private fun <T> withInterfaceFiles(written: ModuleInterfaceWriter.Result, action: (Path, Path) -> T): T {
    val interfaceFile = Files.createTempFile("module", ".emi")
    val locationsFile = Files.createTempFile("module", ".emi-src")
    try {
        interfaceFile.writeBytes(written.interfaceFile)
        locationsFile.writeBytes(written.locationsFile)
        return action(interfaceFile, locationsFile)
    } finally {
        interfaceFile.deleteIfExists()
        locationsFile.deleteIfExists()
    }
}

private fun read(written: ModuleInterfaceWriter.Result): ModuleInterface = withInterfaceFiles(written) { interfaceFile, locationsFile ->
    ModuleInterface.read(interfaceFile, locationsFile, VERSION)
}

private fun module(name: String, uses: Set<String>, code: String) = IntegrationTestModule.of(name, "package $name\n" + code.trimIndent(), uses.map { CanonicalElementName.Package(it.split('.')) }.toSet())

/** Compiles [module] against the interfaces of the standard library and of [dependencies] */
private fun compile(module: IntegrationTestModule, dependencies: List<ModuleInterfaceWriter.Result> = emptyList()): Pair<SoftwareContext, Collection<Diagnostic>> {
    val swCtx = SoftwareContext()
    swCtx.registerModules(read(builtins.first))
    dependencies.forEach { swCtx.registerModules(read(it)) }
    swCtx.registerModule(module)
    val diagnosis = CollectingDiagnosis()
    module.lexerDiagnostics.forEach(diagnosis::add)
    swCtx.doSemanticAnalysis(diagnosis)
    return Pair(swCtx, diagnosis.findings.toSet())
}

private fun interfaceOf(name: String, code: String): ModuleInterfaceWriter.Result {
    val (swCtx, findings) = compile(module(name, emptySet(), code))
    findings.filter { it.severity >= Diagnostic.Severity.ERROR }.shouldBeEmpty()
    return ModuleInterfaceWriter.write(
        listOf(swCtx.getRegisteredModule(CanonicalElementName.Package(listOf(name)))),
        VERSION,
        includeAll = false,
    )
}

/** Everything the backend gets to know about the declarations, except for the code */
private fun describe(ir: IrSoftwareContext): Map<String, String> {
    val descriptions = LinkedHashMap<String, String>()
    fun add(name: String, description: String) {
        var uniqueName = name
        while (uniqueName in descriptions) uniqueName += "'"
        descriptions[uniqueName] = description
    }
    fun describeFunction(function: IrFunction) = listOfNotNull(
        function.typeParameters.joinToString { "${it.name} : ${it.bound.independentToString()}" },
        function.parameters.joinToString { "${it.name} ${it.type.independentToString()} ${it.isBorrowed}" },
        function.returnType.independentToString(),
        function.isNothrow,
        function.implementation,
        function.externalSymbolName,
        function.declaresReceiver,
        (function as? IrMemberFunction)?.overrides?.map { it.canonicalName.toString() }?.sorted(),
        (function as? IrMemberFunction)?.supportsDynamicDispatch,
    ).joinToString(" | ")
    fun addBaseType(type: IrBaseType) {
        add(type.canonicalName.toString(), listOf(
            type.isConst,
            type.isNonToken,
            type.parameters.joinToString { "${it.name} : ${it.bound.independentToString()}" },
            type.supertypes.map { it.canonicalName.toString() },
            type.parameterizedSupertypes.values.map { it.independentToString() }.sorted(),
        ).joinToString(" | "))
        type.memberFunctions.flatMap { it.overloads }.forEach { add(it.canonicalName.toString(), describeFunction(it)) }
    }

    for (irPackage in ir.modules.flatMap { it.packages }) {
        irPackage.functions.flatMap { it.overloads }.forEach { add(it.canonicalName.toString(), describeFunction(it)) }
        irPackage.variables.forEach { add(it.name.toString(), "${it.declaration.type.independentToString()} ${it.needsCodeToInitialize}") }
        irPackage.interfaces.forEach(::addBaseType)
        irPackage.classes.forEach { clazz: IrClass ->
            addBaseType(clazz)
            add("${clazz.canonicalName} constructor", describeFunction(clazz.constructor))
            add("${clazz.canonicalName} variables", clazz.memberVariables.joinToString { member ->
                val fieldId = (member.readStrategy as IrClass.MemberVariable.AccessStrategy.BareField).fieldId
                "${member.name} ${member.type.independentToString()} #$fieldId"
            })
            add("${clazz.canonicalName} type parameter fields", clazz.typeParameterFields.entries.joinToString { "${it.key.name} #${it.value.id}" })
        }
    }
    return descriptions
}

class ModuleInterfaceTests : FreeSpec({
    "the standard library is the same when read from its interface" {
        val (written, expected) = builtins
        val swCtx = SoftwareContext()
        swCtx.registerModules(read(written))
        val diagnosis = CollectingDiagnosis()
        swCtx.doSemanticAnalysis(diagnosis)
        diagnosis.findings.toList().shouldBeEmpty()

        val actual = describe(swCtx.toBackendIr())
        val differences = (expected.keys + actual.keys)
            .filter { expected[it] != actual[it] }
            .map { "$it\n  is ${actual[it]}\n  was ${expected[it]}" }
        differences.shouldBeEmpty()
        expected.keys.shouldNotBeEmpty()
    }

    "writing what was read gives the same file" {
        val swCtx = SoftwareContext()
        swCtx.registerModules(read(builtins.first))
        swCtx.doSemanticAnalysis(CollectingDiagnosis())
        val writtenAgain = ModuleInterfaceWriter.write(swCtx.modulesForTest, VERSION, includeAll = true)
        writtenAgain.interfaceFile.contentEquals(builtins.first.interfaceFile) shouldBe true
    }

    "a program compiles against interfaces only" {
        val library = interfaceOf("library", """
            import emerge.core.annotations.*

            export interface Shape<T> {
                export fn area(self) -> T
            }
            export class ShapeTrait : Shape<S32> {
                private _area: S32 = init
                export nothrow constructor {}
                export override fn area(self) -> S32 = self._area
            }
            export class Square : Shape<S32> {
                export side: S32 = init
                export nothrow constructor {
                    mixin ShapeTrait(self.side)
                }
            }
            export typealias Color = Red | Green
            export atom Red
            export atom Green
            export fn pick(first: Bool) -> Color = if (first) Red else Green
            #[Annotatable([FunctionTarget])]
            export class Note {
                export number: S32 = init
                export nothrow constructor {}
            }
            export CONSTANT: S32 = 3
            export NO_CONSTANT: S32 = readIt()
            external(C) nothrow fn readIt() -> S32
        """)
        val (_, findings) = compile(module("app", setOf("library"), """
            import library.*

            class Room : Shape<S32> {
                floor: Square = init
                nothrow constructor {
                    mixin ShapeTrait(3)
                }
            }
            #[Note(CONSTANT)]
            fn total(room: Room) -> S32 = room.area() + room.floor.side + room.floor.area()
            fn describe(c: Color) -> String = when c {
                is Red -> "red"
                is Green -> "green"
            }
            fn use() -> String = describe(pick(true))
        """), listOf(library))
        findings.shouldBeEmpty()
    }

    "errors are found as with source code" - {
        val library = interfaceOf("library", """
            export class Foo {
                export x: S32 = init
                private y: S32 = init
                export nothrow constructor {}
            }
            export NO_CONSTANT: S32 = readIt()
            external(C) nothrow fn readIt() -> S32
        """)
        fun findingsOf(code: String) = compile(module("app", setOf("library"), "import library.*\n" + code.trimIndent()), listOf(library)).second

        "type mismatch" {
            findingsOf("fn foo(p: Foo) -> String = p.x").shouldFind<ReturnTypeMismatchDiagnostic>()
        }
        "private member" {
            findingsOf("fn foo(p: Foo) -> S32 = p.y").shouldFind<ElementNotAccessibleDiagnostic>()
        }
        "variable that is not a compile-time constant" {
            findingsOf("""
                import emerge.core.annotations.*
                #[Annotatable([FunctionTarget])]
                class Note {
                    number: S32 = init
                }
                #[Note(NO_CONSTANT)]
                fn foo() {}
            """).shouldFind<PurityViolationDiagnostic>()
        }
        "the place of the declaration is shown" {
            findingsOf("fn foo(p: Foo) -> S32 = p.y").shouldFind<ElementNotAccessibleDiagnostic> {
                it.toString() shouldContain "ModuleInterfaceTests.kt"
            }
        }
    }

    "the file with the locations is only read for diagnostics" {
        val library = interfaceOf("library", """
            export class Foo {
                export x: S32 = init
                export nothrow constructor {}
                export get fn double(self) -> S32 = self.x * 2
            }
        """)
        fun isLocationsFileUsedFor(code: String): Boolean {
            val swCtx = SoftwareContext()
            val interfaces = listOf(builtins.first, library).map(::read)
            interfaces.forEach(swCtx::registerModules)
            swCtx.registerModule(module("app", setOf("library"), "import library.Foo\n" + code.trimIndent()))
            val diagnosis = CollectingDiagnosis()
            swCtx.doSemanticAnalysis(diagnosis)
            swCtx.toBackendIr()
            diagnosis.findings.forEach { it.toString() }
            return interfaces.any { it.isLocationsFileUsed }
        }

        isLocationsFileUsedFor("""
            fn foo(p: Foo) -> S32 = p.x + p.double + Foo(3).x
            fn bar() -> String = foo(Foo(1)).toString() + "a"
        """) shouldBe false
        isLocationsFileUsedFor("fn foo(p: Foo) -> S32 = p.unknown()") shouldBe true
    }

    "what is not exported is reported as such" - {
        val library = interfaceOf("library", """
            class Internal {}
            fn helper() -> S32 = 1
            export class Foo {
                export nothrow constructor {}
                private fn additional(self) -> S32 = 5
            }
        """)
        fun findingsOf(code: String) = withInterfaceFiles(library) { interfaceFile, locationsFile ->
            val swCtx = SoftwareContext()
            swCtx.registerModules(read(builtins.first))
            swCtx.registerModules(ModuleInterface.read(interfaceFile, locationsFile, VERSION))
            swCtx.registerModule(module("app", setOf("library"), code))
            val diagnosis = CollectingDiagnosis()
            swCtx.doSemanticAnalysis(diagnosis)
            // the message is only determined on demand, for which the files are needed
            diagnosis.findings.toList().onEach { it.message }
        }

        "imported function" {
            findingsOf("import library.helper\nfn foo() {}").shouldFind<UnresolvableImportDiagnostic> { it.isHidden shouldBe true }
        }
        "imported type" {
            findingsOf("import library.Internal\nfn foo() {}").shouldFind<UnresolvableImportDiagnostic> { it.isHidden shouldBe true }
        }
        "member function" {
            findingsOf("import library.Foo\nfn foo(p: Foo) -> S32 = p.additional()")
                .shouldFind<UnresolvableFunctionOverloadDiagnostic> { it.isHidden shouldBe true }
        }
        "but not what doesn't exist" {
            findingsOf("import library.unknown\nfn foo() {}").shouldFind<UnresolvableImportDiagnostic> { it.isHidden shouldBe false }
        }
    }

    "the interface only depends on what is visible outside" - {
        val original = interfaceOf("library", """
            export class Foo {
                export x: S32 = init
                export nothrow constructor {}
                export fn bar(self) -> S32 = self.x
            }
            export VALUE: S32 = 3
            fn helper() -> S32 = 1
        """)

        "not changed by" - {
            for ((description, code) in listOf(
                "the same code" to """
                    export class Foo {
                        export x: S32 = init
                        export nothrow constructor {}
                        export fn bar(self) -> S32 = self.x
                    }
                    export VALUE: S32 = 3
                    fn helper() -> S32 = 1
                """,
                "bodies, comments, values and what is not exported" to """
                    // a comment
                    export class Foo {
                        export x: S32 = init
                        export nothrow constructor {}

                        export fn bar(self) -> S32 {
                            return self.x + self.additional()
                        }
                        private fn additional(self) -> S32 = 5
                    }
                    export VALUE: S32 = 4
                    class Internal {}
                    fn differentHelper(p: Internal) {}
                """,
            )) {
                description {
                    interfaceOf("library", code).interfaceFile.contentEquals(original.interfaceFile) shouldBe true
                }
            }
        }

        "changed by" - {
            for ((description, code) in listOf(
                "a private member variable" to """
                    export class Foo {
                        export x: S32 = init
                        private y: S32 = 3
                        export nothrow constructor {}
                        export fn bar(self) -> S32 = self.x
                    }
                    export VALUE: S32 = 3
                """,
                "a return type" to """
                    export class Foo {
                        export x: S32 = init
                        export nothrow constructor {}
                        export fn bar(self) -> S32? = self.x
                    }
                    export VALUE: S32 = 3
                """,
            )) {
                description {
                    interfaceOf("library", code).interfaceFile.contentEquals(original.interfaceFile) shouldBe false
                }
            }
        }
    }

    "types that are not exported are not mentioned" {
        val written = interfaceOf("library", """
            class Internal {}
            export class Foo {
                private x: Internal = Internal()
                export nothrow constructor {}
            }
        """)
        String(written.interfaceFile, Charsets.UTF_8) shouldContain "Foo"
        String(written.interfaceFile, Charsets.UTF_8).contains("Internal") shouldBe false
    }

    "the interface tells whether a module can start a program" {
        fun hasMainFunction(code: String) = read(interfaceOf("program", code)).modules.single().hasMainFunction

        hasMainFunction("fn main() {}") shouldBe true
        hasMainFunction("import emerge.platform.World\nfn main(world: mut World) {}") shouldBe true
        hasMainFunction("fn foo() {}") shouldBe false
        // only a top-level function named main starts a program
        hasMainFunction("class C {\n fn main(self) {}\n}") shouldBe false
    }

    "files that cannot be used" - {
        "from another version of the compiler" {
            withInterfaceFiles(builtins.first) { interfaceFile, locationsFile ->
                shouldThrow<InvalidModuleInterfaceException> {
                    ModuleInterface.read(interfaceFile, locationsFile, "other-version")
                }.message!! shouldContain "has to be compiled again"
            }
        }

        "not an interface file" {
            withInterfaceFiles(ModuleInterfaceWriter.Result(ByteArray(100), ByteArray(0))) { interfaceFile, locationsFile ->
                shouldThrow<InvalidModuleInterfaceException> { ModuleInterface.read(interfaceFile, locationsFile, VERSION) }
            }
        }

        "truncated" {
            val truncated = builtins.first.interfaceFile.copyOf(builtins.first.interfaceFile.size / 2)
            withInterfaceFiles(ModuleInterfaceWriter.Result(truncated, ByteArray(0))) { interfaceFile, locationsFile ->
                shouldThrow<InvalidModuleInterfaceException> { ModuleInterface.read(interfaceFile, locationsFile, VERSION) }
            }
        }

        "compiled against another version of a dependency" {
            val base = interfaceOf("base", "export class Foo {\n export nothrow constructor {}\n}")
            val changedBase = interfaceOf("base", "export class Renamed {\n export nothrow constructor {}\n}")
            val (librarySwCtx, findings) = compile(
                module("library", setOf("base"), "import base.Foo\nexport fn foo(p: Foo) {}"),
                listOf(base),
            )
            findings.shouldBeEmpty()
            val library = ModuleInterfaceWriter.write(
                listOf(librarySwCtx.getRegisteredModule(CanonicalElementName.Package(listOf("library")))), VERSION, includeAll = false,
            )
            shouldThrow<InvalidModuleInterfaceException> {
                compile(module("app", setOf("library"), "fn foo() {}"), listOf(changedBase, library))
            }.message!! shouldContain "don't fit together"
        }
    }
})
