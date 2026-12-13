"""OpenAI-compatible client wrapper for open-weight LLM APIs."""

from __future__ import annotations

import os
import re
import time
from pathlib import Path
from typing import Any

import openai
from dotenv import load_dotenv
from openai import OpenAI

PROJECT_ROOT = Path(__file__).resolve().parent.parent
ENV_PATH = PROJECT_ROOT / ".env"

PACING_DELAY_SECONDS = 2.0
MAX_RATE_LIMIT_RETRIES = 6
MAX_RATE_LIMIT_SLEEP = 65.0
MAX_FAIL_FAST_RETRY_AFTER = 120.0
DEFAULT_MAX_TOKENS = 4096
REQUEST_TIMEOUT_SECONDS = 60.0
FAIL_FAST_PATTERNS = ("request too large", "exceed the enforced limit", "tokens per day")
TPD_WORD_RE = re.compile(r"\btpd\b", re.IGNORECASE)
TPM_LIMIT_RE = re.compile(r"Limit\s+(\d+),\s*Requested\s+(\d+)", re.IGNORECASE)
RETRY_AFTER_SEC_RE = re.compile(
    r"try again in\s+(?:(\d+)h\s*)?(?:(\d+)m\s*)?(\d+(?:\.\d+)?)s\b", re.IGNORECASE
)
RETRY_AFTER_MS_RE = re.compile(
    r"try again in\s+(\d+(?:\.\d+)?)ms\b", re.IGNORECASE
)


def _parse_retry_after_seconds(error: Exception) -> float | None:
    """Parse Groq 'try again in XhYmZs' or 'try again in Xms' delay in seconds."""
    message = str(error)
    sec_match = RETRY_AFTER_SEC_RE.search(message)
    if sec_match:
        hours = int(sec_match.group(1)) if sec_match.group(1) else 0
        minutes = int(sec_match.group(2)) if sec_match.group(2) else 0
        seconds = float(sec_match.group(3))
        return hours * 3600.0 + minutes * 60.0 + seconds

    ms_match = RETRY_AFTER_MS_RE.search(message)
    if ms_match:
        return float(ms_match.group(1)) / 1000.0

    return None


def _compute_rate_limit_sleep(error: Exception, retry_index: int) -> float:
    """Parse Groq 'try again in Xs' delay (+2s) or fall back to 10, 20, 30...s, capped at MAX_RATE_LIMIT_SLEEP."""
    parsed = _parse_retry_after_seconds(error)
    if parsed is not None:
        return min(MAX_RATE_LIMIT_SLEEP, parsed + 2.0)

    return min(MAX_RATE_LIMIT_SLEEP, float((retry_index + 1) * 10))


def call_llm(
    system_prompt: str,
    user_prompt: str,
    temperature: float = 0.2,
    max_tokens: int = DEFAULT_MAX_TOKENS,
) -> dict[str, Any]:
    """Call an OpenAI-compatible open-weight LLM endpoint configured via .env."""
    load_dotenv(dotenv_path=ENV_PATH, override=False)

    api_key = os.getenv("LLM_API_KEY", "").strip()
    base_url = os.getenv("LLM_BASE_URL", "").strip() or None
    model = os.getenv("LLM_MODEL", "").strip()

    if not api_key or api_key == "your_api_key_here":
        raise RuntimeError(
            "LLM_API_KEY is missing or unset. Set LLM_API_KEY in .env before running live LLM calls."
        )
    if not model:
        raise RuntimeError(
            "LLM_MODEL is missing or unset. Set LLM_MODEL in .env before running live LLM calls."
        )

    client = OpenAI(
        api_key=api_key,
        base_url=base_url,
        timeout=REQUEST_TIMEOUT_SECONDS,
        max_retries=0,
    )

    request_kwargs: dict[str, Any] = {
        "model": model,
        "temperature": temperature,
        "max_tokens": max_tokens,
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ],
    }
    if "gpt-oss" in model.lower():
        # Prevent gpt-oss reasoning models from exhausting max_tokens before emitting Lean code.
        request_kwargs["reasoning_effort"] = "low"

    # Pacing pause to stay under Groq free-tier TPM limits.
    time.sleep(PACING_DELAY_SECONDS)

    response = None
    for attempt in range(MAX_RATE_LIMIT_RETRIES + 1):
        try:
            response = client.chat.completions.create(**request_kwargs)
            break
        except openai.RateLimitError as exc:
            err_msg = str(exc)
            err_lower = err_msg.lower()
            if any(pat in err_lower for pat in FAIL_FAST_PATTERNS) or TPD_WORD_RE.search(err_msg):
                raise
            parsed_delay = _parse_retry_after_seconds(exc)
            if parsed_delay is not None and parsed_delay > MAX_FAIL_FAST_RETRY_AFTER:
                raise
            if attempt >= MAX_RATE_LIMIT_RETRIES:
                raise
            wait_sec = _compute_rate_limit_sleep(exc, attempt)
            print(
                f"  [llm_client] RateLimitError (retry {attempt + 1}/{MAX_RATE_LIMIT_RETRIES}); "
                f"sleeping {wait_sec:.2f}s...",
                flush=True,
            )
            time.sleep(wait_sec)
        except openai.APIStatusError as exc:
            if getattr(exc, "status_code", None) == 413:
                m = TPM_LIMIT_RE.search(str(exc))
                if m:
                    limit_tok = int(m.group(1))
                    requested_tok = int(m.group(2))
                    cur_max_tok = int(request_kwargs["max_tokens"])
                    est_prompt_tok = max(0, requested_tok - cur_max_tok)
                    headroom = limit_tok - est_prompt_tok - 128
                    if 1024 <= headroom < cur_max_tok:
                        print(
                            f"  [llm_client] 413 TPM limit ({requested_tok}/{limit_tok}); "
                            f"clamping max_tokens {cur_max_tok} -> {headroom} and retrying...",
                            flush=True,
                        )
                        request_kwargs["max_tokens"] = headroom
                        time.sleep(PACING_DELAY_SECONDS)
                        continue
            raise

    message_text = response.choices[0].message.content or ""
    usage_obj = getattr(response, "usage", None)
    usage = {
        "prompt_tokens": getattr(usage_obj, "prompt_tokens", None) if usage_obj else None,
        "completion_tokens": getattr(usage_obj, "completion_tokens", None) if usage_obj else None,
        "total_tokens": getattr(usage_obj, "total_tokens", None) if usage_obj else None,
    }

    return {
        "text": message_text,
        "model": getattr(response, "model", model),
        "usage": usage,
    }
