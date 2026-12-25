#!/usr/bin/env python3
"""
Strict AST security & zero-float audit for both independent C_20c verifiers:
  - verify_c20c_v1.py (pure stdlib: json, pathlib, sys, fractions)
  - verify_c20c_v2.py (pure stdlib: json, pathlib, sys ONLY -- fractions ALSO banned!)

Enforces:
  1. Zero float or complex constants anywhere in the AST.
  2. Zero '/' (ast.Div) operators anywhere in the AST (pure integer // and exact helpers only).
  3. Zero 'assert' statements (safe under Python -O).
  4. Zero banned imports (math, cmath, numpy, scipy, mpmath, decimal, statistics, random, torch, jax;
     plus fractions banned on V2).
  5. Zero forbidden calls (float, complex, round, eval, exec, __import__).
  6. Mandatory strict JSON rejection of parse_float and parse_constant in both verifiers.
"""
import ast
import json
import pathlib
import sys

BASE_DIR = pathlib.Path(__file__).resolve().parent

BANNED_IMPORTS_COMMON = {
    "math", "cmath", "numpy", "scipy", "mpmath",
    "decimal", "statistics", "random", "torch", "jax",
    "sympy", "gmpy2", "ctypes", "subprocess",
}
BANNED_CALLS = {"float", "complex", "round", "eval", "exec", "__import__"}


def audit_file(path: pathlib.Path, ban_fractions: bool) -> dict:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    banned_imports = set(BANNED_IMPORTS_COMMON)
    if ban_fractions:
        banned_imports.add("fractions")

    violations: list[str] = []
    imports_found: set[str] = set()
    has_parse_float = False
    has_parse_constant = False

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: float/complex constant {node.value!r}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: forbidden '/' (ast.Div) operator")
        elif isinstance(node, ast.Assert):
            violations.append(f"line {node.lineno}: forbidden assert statement")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                imports_found.add(root)
                if root in banned_imports:
                    violations.append(f"line {node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                imports_found.add(root)
                if root in banned_imports:
                    violations.append(f"line {node.lineno}: forbidden from-import '{node.module}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in BANNED_CALLS:
                violations.append(f"line {node.lineno}: forbidden call '{node.func.id}()'")
            for kw in node.keywords:
                if kw.arg == "parse_float":
                    has_parse_float = True
                elif kw.arg == "parse_constant":
                    has_parse_constant = True

    if not has_parse_float:
        violations.append("missing strict json.loads(..., parse_float=...) rejection")
    if not has_parse_constant:
        violations.append("missing strict json.loads(..., parse_constant=...) rejection")

    return {
        "file": path.name,
        "imports": sorted(imports_found),
        "strict_json_parse_float": has_parse_float,
        "strict_json_parse_constant": has_parse_constant,
        "violations": violations,
        "pass": len(violations) == 0,
    }


def main() -> None:
    r1 = audit_file(BASE_DIR / "verify_c20c_v1.py", ban_fractions=False)
    r2 = audit_file(BASE_DIR / "verify_c20c_v2.py", ban_fractions=True)
    ok = r1["pass"] and r2["pass"]
    report = {
        "status": "AST_AUDIT_PASS" if ok else "AST_AUDIT_FAIL",
        "results": [r1, r2],
    }
    print(json.dumps(report, indent=2))
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
