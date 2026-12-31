package io.github.tmarsteel.emerge.toolchain.config

import com.fasterxml.jackson.core.JsonParser
import com.fasterxml.jackson.core.JsonToken
import com.fasterxml.jackson.databind.DeserializationContext
import com.fasterxml.jackson.databind.JsonDeserializer
import com.fasterxml.jackson.databind.JsonMappingException
import io.github.tmarsteel.emerge.toolchain.targetBackends

class TargetConfigsDeserializer : JsonDeserializer<Map<String, Any>>() {
    override fun deserialize(p: JsonParser, ctx: DeserializationContext): Map<String, Any> {
        if (p.currentToken() == JsonToken.START_OBJECT) {
            p.nextToken()
        }

        val result = HashMap<String, Any>()
        while (p.currentToken() != JsonToken.END_OBJECT) {
            if (p.currentToken() != JsonToken.FIELD_NAME) {
                ctx.reportWrongTokenException(this, JsonToken.FIELD_NAME, "")
            }
            val targetName = p.text
            val backend = targetBackends[targetName]
                ?: throw JsonMappingException(p, "Unknown target: $targetName; available: ${targetBackends.keys.sorted().joinToString()}")
            if (targetName in result) {
                throw JsonMappingException(p, "Duplicate target name: $targetName")
            }
            p.nextToken()
            val configValue = try {
                ctx.readValue<Any>(p, ctx.constructType(backend.toolchainConfigKClass.java))
            } catch (ex: JsonMappingException) {
                ex.prependPath(result, targetName)
                throw ex
            }
            result[targetName] = configValue
            p.nextToken()
        }

        return result
    }
}
