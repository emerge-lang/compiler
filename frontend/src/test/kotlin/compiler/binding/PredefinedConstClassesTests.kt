package compiler.compiler.binding

import compiler.compiler.negative.emptySoftwareContext
import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnostic
import compiler.lexer.SourceSet
import compiler.lexer.lex
import compiler.parser.SourceFileRule
import compiler.parser.grammar.rule.MatchingResult
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.shouldBe
import java.nio.file.Paths

class PredefinedConstClassesTests : FreeSpec({
    "predefined value classes have the expected constness" {
        val swCtx = emptySoftwareContext(validate = false)
        val coreSources = Paths.get(System.getProperty("emerge.frontend.core.sources"))
            .toAbsolutePath()
            .normalize()
        val linuxPlatformSources = coreSources.parent.parent
            .resolve("llvm-backend/src/main/emerge-platform-linux")
        val boxesFile = SourceSet.load(
            linuxPlatformSources,
            EmergeConstants.PlatformModule.NAME,
            Diagnosis.failOnError(),
        ).single { it.name == "boxes.em" }
        val tokens = lex(boxesFile, Diagnosis.failOnError())
        val boxesAst = when (val result = SourceFileRule.match(tokens, boxesFile)) {
            is MatchingResult.Success -> result.item
            is MatchingResult.Error -> throw AssertionError("Could not parse boxes.em: ${result.diagnostic}")
        }
        swCtx.getRegisteredModule(EmergeConstants.PlatformModule.NAME).addSourceFile(boxesAst)

        val diagnosis = CollectingDiagnosis()
        swCtx.doSemanticAnalysis(diagnosis)
        diagnosis.findings.filter { it.severity >= Diagnostic.Severity.ERROR }.shouldBeEmpty()

        fun boundType(packageName: CanonicalElementName.Package, simpleName: String) =
            swCtx.resolveBaseType(CanonicalElementName.BaseType(packageName, simpleName))
                ?: throw AssertionError("Missing type $packageName.$simpleName")

        val expectedConstBoxes = setOf(
            "S8Box",
            "U8Box",
            "S16Box",
            "U16Box",
            "S32Box",
            "U32Box",
            "S64Box",
            "U64Box",
            "F32Box",
            "F64Box",
            "SWordBox",
            "UWordBox",
            "BoolBox",
            "ReflectionBaseTypeBox",
        )
        val boxes = swCtx.getPackage(EmergeConstants.PlatformModule.NAME)!!
            .types
            .filter { it.simpleName.endsWith("Box") }
            .associateBy { it.simpleName }

        boxes.keys shouldBe expectedConstBoxes + "ArrayBox"
        boxes.filterValues { it.isConst }.keys shouldBe expectedConstBoxes
        boxes.getValue("ArrayBox").isConst shouldBe false
        boxes.getValue("ArrayBox").isToken shouldBe true
        boundType(EmergeConstants.CoreModule.NAME, "String").isConst shouldBe true
        boundType(EmergeConstants.UnwindModule.NAME, "StackTraceElement").isConst shouldBe true
    }
})
