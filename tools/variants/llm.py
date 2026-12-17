#!/usr/bin/env python3
"""The Anthropic Messages API call of the variants pilot's generation loop.

Four small functions, copied from a private tool so that the pilot does not depend on it:
`api_key`, `call_api`, `api_error_text` and `reply_text`. One change: `call_api` takes the list
of messages, since a repair round continues the conversation.

The key is `ANTHROPIC_API_KEY` in ~/.env (one `KEY=value` line; an `export` prefix and quotes are
allowed). It is read into one variable, sent in the `x-api-key` header, and never printed, logged
or echoed. Every error message is built from this file's own text plus, on an HTTP error, the
API's own error type and message; the server never echoes the key.

One request shape: the model id, `max_tokens`, the system prompt and the messages. No sampling
parameter and no fallback model. POST https://api.anthropic.com/v1/messages with stdlib urllib.
"""
from __future__ import annotations

import json
import pathlib
import re
import urllib.error
import urllib.request

API_URL = "https://api.anthropic.com/v1/messages"
API_VERSION = "2023-06-01"
API_TIMEOUT_SECONDS = 900


class LlmError(Exception):
    pass


def env_path() -> pathlib.Path:
    """~/.env, looked up when called, so that a changed HOME is honoured."""
    return pathlib.Path.home() / ".env"


def api_key() -> str:
    """ANTHROPIC_API_KEY from ~/.env. The value is returned and nothing else is done with it."""
    try:
        lines = env_path().read_text(encoding="utf-8").splitlines()
    except OSError:
        raise LlmError("~/.env is missing: add a line ANTHROPIC_API_KEY=... to it") from None
    for line in lines:
        m = re.fullmatch(r"\s*(?:export\s+)?ANTHROPIC_API_KEY\s*=\s*(.*?)\s*", line)
        if m:
            value = m.group(1)
            if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
                value = value[1:-1]
            if value:
                return value
    raise LlmError("~/.env has no ANTHROPIC_API_KEY line")


def call_api(key: str, model: str, system: str, messages: list[dict], max_output_tokens: int) -> dict:
    """One Messages API call; the response object. Raises LlmError on any failure."""
    body = json.dumps({"model": model, "max_tokens": max_output_tokens, "system": system,
                       "messages": messages}).encode("utf-8")
    req = urllib.request.Request(API_URL, data=body, method="POST", headers={
        "content-type": "application/json", "anthropic-version": API_VERSION, "x-api-key": key})
    try:
        with urllib.request.urlopen(req, timeout=API_TIMEOUT_SECONDS) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        raise LlmError(f"the API returned HTTP {e.code} ({api_error_text(e)})") from None
    except (urllib.error.URLError, TimeoutError, OSError, ValueError):
        raise LlmError("the API could not be reached, or its reply was not JSON") from None


def api_error_text(e: urllib.error.HTTPError) -> str:
    """The API's own error type and message, cut to 200 characters; it never carries the key."""
    try:
        err = json.loads(e.read().decode("utf-8")).get("error", {})
        return f"{err.get('type', 'error')}: {err.get('message', '')}"[:200]
    except (ValueError, OSError, AttributeError):
        return "no readable error body"


def reply_text(resp: dict) -> str:
    """The text blocks of a response, joined."""
    return "".join(block.get("text", "") for block in resp.get("content", []) if block.get("type") == "text")
