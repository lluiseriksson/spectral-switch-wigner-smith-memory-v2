"""
Pytest suite with strict AST zero-float audit for verification/verify_zero_float.py.
Run with: pytest -W error
"""

from __future__ import annotations

import ast
from pathlib import Path

from verification import verify_zero_float


VERIFY_PATH = Path(__file__).resolve().parents[1] / "verification" / "verify_zero_float.py"


def test_ast_zero_float_strict() -> None:
    """Forbid float literals, float() calls, and numpy/scipy imports in verify_zero_float.py."""
    source = VERIFY_PATH.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(VERIFY_PATH))

    forbidden_modules = {"numpy", "scipy", "math", "cmath", "mpmath"}
    forbidden_calls = {"float", "complex", "evalf"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Forbidden float/complex literal at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                assert root not in forbidden_modules, f"Forbidden import {alias.name} at line {node.lineno}"
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            assert root not in forbidden_modules, f"Forbidden import from {node.module} at line {node.lineno}"
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in forbidden_calls, f"Forbidden call {node.func.id}() at line {node.lineno}"
            elif isinstance(node.func, ast.Attribute):
                assert node.func.attr not in forbidden_calls, f"Forbidden method .{node.func.attr}() at line {node.lineno}"


def test_cone_equivalence() -> None:
    res = verify_zero_float.verify_cone_equivalence()
    assert all(res.values()), res


def test_hermitian_and_psd_block_bounds() -> None:
    res = verify_zero_float.verify_hermitian_and_psd_block_bounds()
    assert all(res.values()), res


def test_interferometric_family() -> None:
    res = verify_zero_float.verify_interferometric_family()
    assert all(res.values()), res


def test_tomography_and_reservoir() -> None:
    res = verify_zero_float.verify_tomography_and_reservoir()
    assert all(res.values()), res


def test_algebraic_degree_floors() -> None:
    res = verify_zero_float.verify_algebraic_degree_floors()
    assert all(res.values()), res
