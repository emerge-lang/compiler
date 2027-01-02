package compiler.compiler.negative

import compiler.ast.type.AstAbsoluteTypeReference
import compiler.binding.context.SoftwareContext
import compiler.binding.type.ErroneousType
import compiler.diagnostic.AmbiguousImportsDiagnostic
import compiler.diagnostic.AmbiguousInvocationDiagnostic
import compiler.diagnostic.AmbiguousTypeReferenceDiagnostic
import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.Diagnostic
import compiler.diagnostic.RedundantImportsDiagnostic
import compiler.diagnostic.UnresolvableFunctionOverloadDiagnostic
import compiler.diagnostic.UnresolvableImportDiagnostic
import compiler.diagnostic.UnresolvablePackageNameDiagnostic
import compiler.diagnostic.UndefinedIdentifierDiagnostic
import compiler.diagnostic.UnknownTypeDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.diagnostic.rendering.createBufferedMonospaceCanvas
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.inspectors.forAll
import io.kotest.inspectors.forOne
import io.kotest.matchers.collections.haveSize
import io.kotest.matchers.nulls.shouldNotBeNull
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf

class ImportErrors : FreeSpec({
    "unresolvable unused import" - {
        "unknown package" {
            validateModule("""
                import foo.bar.unused
                
                fn foo() -> String {
                    return "123"
                }
            """.trimIndent())
                .shouldFind<UnresolvablePackageNameDiagnostic>()
        }

        "unknown symbol in known package" {
            validateModule("""
                import emerge.core.asdoghwegsdfas
                
                fn foo() -> String {
                    return "123"
                }
            """.trimIndent())
                .shouldFind<UnresolvableImportDiagnostic>()
        }
    }

    "a function reachable through more than one import is not ambiguous" - {
        "explicit import of a function that is also imported by default" {
            validateModule("""
                import emerge.std.println
                import emerge.std.io.PrintStream

                fn test(borrow stream: mut PrintStream) {
                    stream.println("x")
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "errors in the invocation are reported specifically" {
            validateModule("""
                import emerge.std.println
                import emerge.std.io.PrintStream

                fn test(borrow stream: mut PrintStream) {
                    stream.println(1)
                }
            """.trimIndent())
                .shouldNotFind<AmbiguousInvocationDiagnostic>()
                .shouldNotFind<UnresolvableFunctionOverloadDiagnostic>()
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "by name and by wildcard" {
            val exportingModule = IntegrationTestModule.of("module_a", """
                package module_a

                export fn foo() {}
            """.trimIndent())
            validateModules(
                exportingModule,
                IntegrationTestModule.of(
                    moduleName = "testmodule",
                    uses = setOf(exportingModule.moduleName),
                    code = """
                        package testmodule

                        import module_a.foo
                        import module_a.*

                        fn test() {
                            foo()
                        }
                    """.trimIndent(),
                )
            )
                .shouldHaveNoDiagnostics()
        }

        "from the package of the importing file" {
            validateModule("""
                import testmodule.foo

                fn foo() {}

                fn test() {
                    foo()
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "ambiguous wildcard import on use" {
        validateModules(
            IntegrationTestModule.of("test.a", """
                package test.a
                
                export interface SomeType {}
            """.trimIndent()),
            IntegrationTestModule.of("test.b", """
                package test.b
                
                export interface SomeType {}
            """.trimIndent()),
            IntegrationTestModule.of(
                "test.c",
                """
                    package test.c
                    
                    import test.a.*
                    import test.b.*
                    
                    fn foo(p: SomeType) {}
                """.trimIndent(),
                uses = setOf(
                    CanonicalElementName.Package(listOf("test", "a")),
                    CanonicalElementName.Package(listOf("test", "b")),
                )
            ),
        )
            .shouldFind<AmbiguousTypeReferenceDiagnostic> {
                it.reference.simpleName shouldBe "SomeType"
                it.candidates should haveSize(2)
                it.candidates.forOne { candidate ->
                    candidate.toString() shouldBe "test.a.SomeType"
                }
                it.candidates.forOne { candidate ->
                    candidate.toString() shouldBe "test.b.SomeType"
                }
            }
    }

    "single-element import aliases" - {
        val exportingModule = IntegrationTestModule.of("alias_source", """
            package alias_source

            export fn sourceFunction(value: S32) -> S32 = value
            export fn sourceFunction(value: String) -> String = value
            export class SourceType {
                export nothrow constructor {}
            }
            export atom SourceAtom
            export typealias SourceAlias = S32
            export SOURCE_VARIABLE: S32 = 42
        """.trimIndent())
        val otherExportingModule = IntegrationTestModule.of("alias_other", """
            package alias_other

            export class SourceType {}
            export class OtherType {}
        """.trimIndent())

        fun validateAliasCode(code: String, vararg additionalModules: IntegrationTestModule) = validateModules(
            exportingModule,
            *additionalModules,
            IntegrationTestModule.of(
                moduleName = "testmodule",
                uses = setOf(exportingModule.moduleName) + additionalModules.map { it.moduleName },
                code = code.trimIndent(),
            )
        )

        "aliases expose all declaration kinds without renaming their bound identities" {
            val (softwareContext, _) = validateAliasCode("""
                package testmodule

                import alias_source.sourceFunction as localFunction
                import alias_source.SourceType as LocalType
                import alias_source.SourceAtom as LocalAtom
                import alias_source.SourceAlias as LocalAlias
                import alias_source.SOURCE_VARIABLE as LOCAL_VARIABLE

                fn overloadedNumber(number: LocalAlias) -> S32 = localFunction(number)
                fn overloadedString(value: String) -> String = localFunction(value)
                fn construct() -> LocalType = LocalType()
                fn atomValue() -> LocalAtom = LocalAtom
                fn globalValue() -> S32 = LOCAL_VARIABLE
            """).shouldHaveNoDiagnostics()

            val fileContext = softwareContext
                .getRegisteredModule(CanonicalElementName.Package(listOf("testmodule")))
                .sourceFiles.single().context
            val functionSet = fileContext.getToplevelFunctionOverloadSetsBySimpleName("localFunction").single()
            functionSet.canonicalName.toString() shouldBe "alias_source.sourceFunction"
            functionSet.overloads should haveSize(2)
            fileContext.resolveBaseType("LocalType").single().canonicalName.toString() shouldBe "alias_source.SourceType"
            fileContext.resolveBaseType("LocalAtom").single().canonicalName.toString() shouldBe "alias_source.SourceAtom"
            fileContext.resolveTypeAlias("LocalAlias").shouldNotBeNull().simpleName shouldBe "SourceAlias"
            fileContext.resolveVariable("LOCAL_VARIABLE").shouldNotBeNull().name shouldBe "SOURCE_VARIABLE"

            fileContext.getToplevelFunctionOverloadSetsBySimpleName("sourceFunction").isEmpty() shouldBe true
            fileContext.resolveBaseType("SourceType").toList().isEmpty() shouldBe true
            fileContext.resolveBaseType("SourceAtom").toList().isEmpty() shouldBe true
            fileContext.resolveTypeAlias("SourceAlias") shouldBe null
            fileContext.resolveVariable("SOURCE_VARIABLE") shouldBe null
        }

        "distinct aliases of the same source do not collide" {
            validateAliasCode("""
                package testmodule

                import alias_source.sourceFunction as firstFunction
                import alias_source.sourceFunction as secondFunction
                import alias_source.SourceType as FirstType
                import alias_source.SourceType as SecondType

                fn test(value: S32) -> S32 = firstFunction(value) + secondFunction(value)
                fn types(first: FirstType, second: SecondType) {}
            """).shouldHaveNoDiagnostics()
        }

        "different sources with the same alias are ambiguous" {
            val firstLine = "import alias_source.SourceType as Shared"
            val secondLine = "import alias_other.OtherType as Shared"
            val result = validateAliasCode("""
                package testmodule

                $firstLine
                $secondLine

                fn dummy(value: Shared) {}
            """, otherExportingModule)
            result
                .shouldNotFind<RedundantImportsDiagnostic>()
                .shouldFind<AmbiguousImportsDiagnostic> {
                    it.commonSimpleName shouldBe "Shared"
                    val rendered = renderDiagnostic(it)
                    rendered shouldContain firstLine
                    rendered shouldContain secondLine
                    assertHighlight(rendered, firstLine, "Shared")
                    assertHighlight(rendered, secondLine, "Shared")
                }
            assertAmbiguousType(result, "Shared", setOf(
                "alias_source.SourceType",
                "alias_other.OtherType",
            ))
        }

        "different source symbols in one package with the same alias are ambiguous" {
            val result = validateAliasCode("""
                package testmodule

                import alias_source.SourceType as Shared
                import alias_source.SourceAtom as Shared

                fn dummy(value: Shared) {}
            """)
            result
                .shouldNotFind<RedundantImportsDiagnostic>()
                .shouldFind<AmbiguousImportsDiagnostic> {
                    it.commonSimpleName shouldBe "Shared"
                }
            assertAmbiguousType(result, "Shared", setOf(
                "alias_source.SourceType",
                "alias_source.SourceAtom",
            ))
        }

        "an aliased and an unaliased import of different symbols in one package are ambiguous" {
            validateAliasCode("""
                package testmodule

                import alias_source.SourceType as SourceAtom
                import alias_source.SourceAtom

                fn dummy() {}
            """)
                .shouldNotFind<RedundantImportsDiagnostic>()
                .shouldFind<AmbiguousImportsDiagnostic> {
                    it.commonSimpleName shouldBe "SourceAtom"
                }
        }

        "exact duplicate aliased imports are redundant" {
            val importLine = "import alias_source.SourceType as Shared"
            validateAliasCode("""
                package testmodule

                $importLine
                $importLine

                fn dummy() {}
            """)
                .shouldNotFind<AmbiguousImportsDiagnostic>()
                .shouldFind<RedundantImportsDiagnostic> {
                    it.commonSimpleName shouldBe "Shared"
                    val rendered = renderDiagnostic(it)
                    rendered shouldContain importLine
                    assertHighlight(rendered, importLine, "Shared", occurrence = 0)
                    assertHighlight(rendered, importLine, "Shared", occurrence = 1)
                }
        }

        "aliased and unaliased imports collide by local name" {
            validateAliasCode("""
                package testmodule

                import alias_source.SourceType as OtherType
                import alias_other.OtherType

                fn dummy() {}
            """, otherExportingModule)
                .shouldNotFind<RedundantImportsDiagnostic>()
                .shouldFind<AmbiguousImportsDiagnostic> {
                    it.commonSimpleName shouldBe "OtherType"
                }
        }

        "aliased and unaliased imports of the same target are redundant" {
            validateAliasCode("""
                package testmodule

                import alias_source.SourceType as SourceType
                import alias_source.SourceType

                fn dummy() {}
            """)
                .shouldNotFind<AmbiguousImportsDiagnostic>()
                .shouldFind<RedundantImportsDiagnostic> {
                    it.commonSimpleName shouldBe "SourceType"
                }
        }

        "unresolved imports retain the source token and only suppress uses of the alias" {
            val importLine = "import alias_source.MissingSource as LocalMissing"
            val result = validateAliasCode("""
                package testmodule

                $importLine
                fn useAlias(value: LocalMissing) {}
                fn useSource(value: MissingSource) {}
            """)

            result.shouldFind<UnresolvableImportDiagnostic> {
                it.symbol.value shouldBe "MissingSource"
                it.span shouldBe it.symbol.span
                it.symbol.span.fromColumnNumber shouldBe (importLine.indexOf("MissingSource") + 1).toUInt()
                it.symbol.span.toColumnNumber shouldBe (importLine.indexOf("MissingSource") + "MissingSource".length).toUInt()
                renderDiagnostic(it) shouldContain importLine
            }

            val fileContext = result.first
                .getRegisteredModule(CanonicalElementName.Package(listOf("testmodule")))
                .sourceFiles.single().context
            fileContext.hasUnresolvableImportForSimpleName("LocalMissing") shouldBe true
            fileContext.hasUnresolvableImportForSimpleName("MissingSource") shouldBe false

            val unknownTypes = result.second.filterIsInstance<UnknownTypeDiagnostic>()
            unknownTypes should haveSize(2)
            val unknownTypesByName = unknownTypes.associateBy { it.erroneousReference.simpleName }
            unknownTypesByName.getValue("LocalMissing").fileHasErroneousImportForSimpleName shouldBe true
            unknownTypesByName.getValue("MissingSource").fileHasErroneousImportForSimpleName shouldBe false
        }

        "absolute type references do not use import suppression" {
            val module = IntegrationTestModule.of("testmodule", """
                package testmodule

                import alias_source.MissingSource

                fn absolute(value: MissingSource) {}
            """.trimIndent(), uses = setOf(exportingModule.moduleName))
            val sourceFile = module.parseAsOneSourceFileOfMultiple()
            val function = sourceFile.functions.single()
            val parameter = function.parameters.parameters.single()
            val absoluteReference = AstAbsoluteTypeReference(
                CanonicalElementName.BaseType(
                    CanonicalElementName.Package(listOf("emerge", "core")),
                    "MissingSource",
                ),
                span = parameter.declaredAt,
            )
            sourceFile.functions[0] = function.copy(
                parameters = function.parameters.copy(
                    parameters = listOf(parameter.copy(type = absoluteReference)),
                ),
            )

            val softwareContext = emptySoftwareContext(validate = false)
            softwareContext.registerModule(exportingModule)
            softwareContext.registerModule(module.moduleName, module.dependsOnModules).addSourceFile(sourceFile)
            val diagnosis = CollectingDiagnosis()
            module.lexerDiagnostics.forEach(diagnosis::add)
            softwareContext.doSemanticAnalysis(diagnosis)
            val findings = diagnosis.findings.toSet()

            findings.shouldFind<UnresolvableImportDiagnostic>()
            findings.shouldFind<UnknownTypeDiagnostic> {
                it.erroneousReference.shouldBeInstanceOf<AstAbsoluteTypeReference>()
                it.erroneousReference.simpleName shouldBe "MissingSource"
                it.fileHasErroneousImportForSimpleName shouldBe false
                it.severity shouldBe Diagnostic.Severity.ERROR
            }
        }

        "the original source name of a resolved import is not introduced" {
            validateAliasCode("""
                package testmodule

                import alias_source.SourceType as LocalType

                fn test(value: SourceType) {}
            """).shouldFind<UnknownTypeDiagnostic> {
                it.erroneousReference.simpleName shouldBe "SourceType"
                it.fileHasErroneousImportForSimpleName shouldBe false
            }
        }

        "the original source name of a global variable is not introduced" {
            validateAliasCode("""
                package testmodule

                import alias_source.SOURCE_VARIABLE as LOCAL_VARIABLE

                fn test() -> S32 = SOURCE_VARIABLE
            """).shouldFind<UndefinedIdentifierDiagnostic> {
                it.expr.value shouldBe "SOURCE_VARIABLE"
            }
        }
    }

    "ambiguous imports" - {
        val exportingModuleA = IntegrationTestModule.of("module_a", """
            package module_a
            
            export interface I {}
            export interface AX {}
            export interface AY {}
        """.trimIndent())
        val exportingModuleB = IntegrationTestModule.of("module_b", """
            package module_b
            
            export interface I {}
            export interface BX {}
            export interface BY {}
        """.trimIndent())

        "single-symbol x single-symbol is ambiguous" {
            validateModules(
                exportingModuleA,
                exportingModuleB,
                IntegrationTestModule.of(
                    moduleName = "testmodule",
                    uses = setOf(exportingModuleA.moduleName, exportingModuleB.moduleName),
                    code = """
                        package testmodule
                        
                        import module_a.I
                        import module_b.I
                        
                        fn dummy() {}
                    """.trimIndent(),
                )
            )
                .shouldFind<AmbiguousImportsDiagnostic> { diag ->
                    diag.imports.forAll { import ->
                        import.declaredAt.sourceFile.packageName shouldBe CanonicalElementName.Package(listOf("testmodule"))
                    }
                    diag.commonSimpleName shouldBe "I"
                }
        }

        "single-symbol x multi-symbol is ambiguous" {
            validateModules(
                exportingModuleA,
                exportingModuleB,
                IntegrationTestModule.of(
                    moduleName = "testmodule",
                    uses = setOf(exportingModuleA.moduleName, exportingModuleB.moduleName),
                    code = """
                        package testmodule
                        
                        import module_a.I
                        import module_b.{BX, I, BY}
                        
                        fn dummy() {}
                    """.trimIndent(),
                )
            )
                .shouldFind<AmbiguousImportsDiagnostic> { diag ->
                    diag.imports.forAll { import ->
                        import.declaredAt.sourceFile.packageName shouldBe CanonicalElementName.Package(listOf("testmodule"))
                    }
                    diag.commonSimpleName shouldBe "I"
                }
        }

        "multi-symbol x multi-symbol is ambiguous" {
            validateModules(
                exportingModuleA,
                exportingModuleB,
                IntegrationTestModule.of(
                    moduleName = "testmodule",
                    uses = setOf(exportingModuleA.moduleName, exportingModuleB.moduleName),
                    code = """
                        package testmodule
                        
                        import module_a.{AX, AY, I}
                        import module_b.{BX, I, BY}
                        
                        fn dummy() {}
                    """.trimIndent(),
                )
            )
                .shouldFind<AmbiguousImportsDiagnostic> { diag ->
                    diag.imports.forAll { import ->
                        import.declaredAt.sourceFile.packageName shouldBe CanonicalElementName.Package(listOf("testmodule"))
                    }
                    diag.commonSimpleName shouldBe "I"
                }
        }

        "importing the same element twice is not ambiguous but redundant" - {
            "single-symbol x single-symbol" {
                validateModules(
                    exportingModuleA,
                    exportingModuleB,
                    IntegrationTestModule.of(
                        moduleName = "testmodule",
                        uses = setOf(exportingModuleA.moduleName, exportingModuleB.moduleName),
                        code = """
                            package testmodule
                            
                            import module_a.I
                            import module_a.I
                            import module_b.BX
                            
                            fn dummy() {}
                        """.trimIndent(),
                    )
                )
                    .shouldNotFind<AmbiguousImportsDiagnostic>()
                    .shouldFind<RedundantImportsDiagnostic> {
                        it.commonSimpleName shouldBe "I"
                    }
            }

            "single-symbol x multi-symbol" {
                validateModules(
                    exportingModuleA,
                    exportingModuleB,
                    IntegrationTestModule.of(
                        moduleName = "testmodule",
                        uses = setOf(exportingModuleA.moduleName, exportingModuleB.moduleName),
                        code = """
                            package testmodule
                            
                            import module_a.I
                            import module_a.{AX, I}
                            import module_b.BX
                            
                            fn dummy() {}
                        """.trimIndent(),
                    )
                )
                    .shouldNotFind<AmbiguousImportsDiagnostic>()
                    .shouldFind<RedundantImportsDiagnostic> {
                        it.commonSimpleName shouldBe "I"
                    }
            }

            "multi-symbol x multi-symbol" {
                validateModules(
                    exportingModuleA,
                    exportingModuleB,
                    IntegrationTestModule.of(
                        moduleName = "testmodule",
                        uses = setOf(exportingModuleA.moduleName, exportingModuleB.moduleName),
                        code = """
                            package testmodule
                            
                            import module_a.{I, AX}
                            import module_a.{AY, I}
                            
                            fn dummy() {}
                        """.trimIndent(),
                    )
                )
                    .shouldNotFind<AmbiguousImportsDiagnostic>()
                    .shouldFind<RedundantImportsDiagnostic> {
                        it.commonSimpleName shouldBe "I"
                    }
            }

            "one multi-symbol import" {
                validateModules(
                    exportingModuleA,
                    exportingModuleB,
                    IntegrationTestModule.of(
                        moduleName = "testmodule",
                        uses = setOf(exportingModuleA.moduleName, exportingModuleB.moduleName),
                        code = """
                            package testmodule
                            
                            import module_a.{I, AX, I}
                            
                            fn dummy() {}
                        """.trimIndent(),
                    )
                )
                    .shouldNotFind<AmbiguousImportsDiagnostic>()
                    .shouldFind<RedundantImportsDiagnostic> {
                        it.commonSimpleName shouldBe "I"
                    }
            }
        }
    }
})

private fun assertAmbiguousType(
    result: Pair<SoftwareContext, Collection<Diagnostic>>,
    localName: String,
    expectedCandidates: Set<String>,
) {
    result.shouldFind<AmbiguousTypeReferenceDiagnostic> {
        it.reference.simpleName shouldBe localName
        it.candidates.map { candidate -> candidate.toString() }.toSet() shouldBe expectedCandidates
        it.severity shouldBe Diagnostic.Severity.CONSECUTIVE
    }

    val fileContext = result.first
        .getRegisteredModule(CanonicalElementName.Package(listOf("testmodule")))
        .sourceFiles.single().context
    val erroneousType = fileContext.functions.single { it.name == "dummy" }
        .parameters.parameters.single().typeAtDeclarationTime
        .shouldNotBeNull()
        .shouldBeInstanceOf<ErroneousType>()
    erroneousType.simpleName shouldBe localName
    erroneousType.toString() shouldBe localName
}

private fun renderDiagnostic(diagnostic: Diagnostic): String {
    val canvas = createBufferedMonospaceCanvas()
    diagnostic.render(canvas)
    return canvas.toString()
}

private fun assertHighlight(rendered: String, sourceLine: String, localName: String, occurrence: Int = 0) {
    val lines = rendered.lines()
    val sourceLineIndexes = lines.withIndex()
        .filter { it.value.endsWith("| $sourceLine") }
        .map { it.index }
    val sourceLineIndex = sourceLineIndexes.getOrElse(occurrence) {
        throw AssertionError("Rendered diagnostic does not contain occurrence $occurrence of '$sourceLine':\n$rendered")
    }
    val markerLine = lines[sourceLineIndex + 1].substringAfter("| ")
    markerLine.indexOfFirst { !it.isWhitespace() } shouldBe sourceLine.indexOf(localName)
}