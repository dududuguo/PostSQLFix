"""MySQL proposals for the BEAVER profile on a vLLM-compatible endpoint."""

from postsqlfix.repair.llm_client import LLMClient, RepairServiceError


class BeaverClient(LLMClient):
    direct_roles = True
    structured_choices = True
    supports_retry_count = True

    def _send(self, messages, temperature, top_p, **options):
        if not self.model:
            return None
        if self.seed is not None:
            options["seed"] = self.seed + self.request_count
        try:
            result = self._complete(
                model=self.model, messages=messages, temperature=temperature, top_p=top_p, **options
            )
        except RepairServiceError:
            raise
        except Exception as exc:
            if (
                getattr(exc, "status_code", None) == 400
                and "maximum context length" in str(exc).lower()
            ):
                self.usage_complete = False
                return None
            raise RepairServiceError("BEAVER model request failed") from None
        return result.choices[0] if result.choices else None

    def _choice(self, prompt, temperature, choices):
        reply = self._send(
            [{"role": "user", "content": prompt}],
            temperature,
            0.65,
            max_tokens=8,
            extra_body={"structured_outputs": {"choice": choices}},
        )
        if reply is None or reply.finish_reason != "stop":
            return None
        value = (reply.message.content or "").strip().upper()
        return value if value in choices else None

    def choose_lookup(self, prompt, temperature, *, option_count):
        if not 1 <= option_count <= 26:
            return None
        choices = [chr(65 + i) for i in range(option_count)] + ["NONE"]
        answer = self._choice(prompt, temperature, choices)
        if answer == "NONE":
            return 0
        return ord(answer) - 64 if answer is not None else None

    def choose_field(self, prompt, temperature):
        return self.choose_group(prompt)

    def choose_group(self, prompt):
        answer = self._choice(prompt, 0.0, ["1", "0"])
        return int(answer) if answer is not None else None

    def fix_sql(self, sql, schema, errors, dialect="mysql", temperature=1.0, *, retry_count=0):
        if not self.model:
            return "give up"
        if retry_count is None:
            system = "Repair the MySQL query. Return only the corrected SQL."
        elif retry_count < 3:
            system = (
                "Repair the MySQL query. Follow the edit and output instructions. "
                "Prefer one permitted correction even if other errors remain."
            )
        else:
            system = (
                "Repair the MySQL query using only the permitted edit. "
                "Return the complete changed SQL without commentary. "
                "If no permitted edit fits, return exactly 'give up'. "
                "Never return the unchanged query or repeat a rejected draft."
            )
        # The endpoint caps output at the smaller of its generation and context limits.
        reply = self._send(
            [{"role": "system", "content": system}, {"role": "user", "content": errors}],
            temperature,
            0.95 if retry_count else 0.65,
        )
        if reply is None or reply.finish_reason != "stop":
            return None
        text = reply.message.content or ""
        if "<ans>" in text:
            text = text.partition("<ans>")[2]
        return self._extract_sql(text.partition("</ans>")[0]) or ""
