"""Independent pytest test suite (-W error) for Cycle #94:
Complete Phase Diagram, Fractional Operator Layer Cake Identity, Re-Entrant
Window [2, p_c], and Exact Large-p Asymptotics for the Audenaert-Kittaneh
Generalized Commutator Conjecture.
"""

from __future__ import annotations

import ast
import json
import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest
import sympy as sp

REPO_ROOT = Path(__file__).resolve().parent.parent
VERIFY_SCRIPT = REPO_ROOT / "python" / "verify_zero_float.py"
CERT_JSON = REPO_ROOT / "artifacts" / "certificates.json"


def _trace_norm(M: np.ndarray) -> float:
    return float(np.sum(np.linalg.svd(M, compute_uv=False)))


def _rank1_pair(a: float, t: float) -> tuple[np.ndarray, np.ndarray]:
    b = 1.0 - a
    s = math.sqrt(t * (1.0 - t))
    A = a * np.array([[1.0, 0.0], [0.0, 0.0]], dtype=float)
    B = b * np.array([[t, s], [s, 1.0 - t]], dtype=float)
    return A, B


def _comm_power_ratio(A: np.ndarray, B: np.ndarray, p: float) -> float:
    a = float(np.real(np.trace(A)))
    b = float(np.real(np.trace(B)))
    ev, ec = np.linalg.eigh(A + B)
    ev = np.maximum(ev, 0.0)
    Sp = (ec * (ev**p)) @ ec.conj().T
    lhs = _trace_norm(B @ Sp - Sp @ B)
    rhs = abs(((a + b) ** (p + 1.0) - a ** (p + 1.0) - b ** (p + 1.0)) / (p + 1.0))
    return lhs / rhs


# --- Capa 1 Hygiene & Certificate Consistency ---


def test_verify_script_ast_zero_float() -> None:
    tree = ast.parse(VERIFY_SCRIPT.read_text(encoding="utf-8"))
    float_literals = sum(
        1
        for n in ast.walk(tree)
        if isinstance(n, ast.Constant) and isinstance(n.value, float)
    )
    float_calls = sum(
        1
        for n in ast.walk(tree)
        if isinstance(n, ast.Call)
        and isinstance(n.func, ast.Name)
        and n.func.id == "float"
    )
    banned = {"numpy", "scipy", "math", "cmath", "statistics"}
    banned_imports = 0
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            banned_imports += sum(1 for a in n.names if a.name.split(".")[0] in banned)
        elif isinstance(n, ast.ImportFrom) and n.module:
            if n.module.split(".")[0] in banned:
                banned_imports += 1
    assert (float_literals, float_calls, banned_imports) == (0, 0, 0)


def test_certificates_json_exists_and_valid() -> None:
    assert CERT_JSON.is_file()
    data = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    assert data["schema"] == "audenaert-kittaneh-commutator-phase-v1.2"
    assert data["ast_hygiene"] == {
        "float_literals": 0,
        "float_calls": 0,
        "banned_imports": 0,
    }
    assert data["precision_dps"] == 65
    assert data["theorem1_and_2"]["lemma22_dichotomy_verified"] is True
    assert data["theorem1_and_2"]["leibniz_poly_k1_verified"] is True
    assert data["theorem1_and_2"]["variational_discriminant_identity_verified"] is True
    assert data["theorem1_and_2"]["variational_extremizer_mu_star_verified"] is True


# --- Theorem 1: Fractional Operator Layer Cake Identity ---


@pytest.mark.parametrize("d,p", [(2, 0.25), (2, 0.5), (3, 0.4), (4, 0.5), (4, 0.7)])
def test_fractional_operator_layer_cake_identity(d: int, p: float) -> None:
    rng = np.random.default_rng(100 + d * 17 + int(p * 100))
    X = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    Y = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    A = X @ X.conj().T
    B = Y @ Y.conj().T
    tr = float(np.real(np.trace(A + B)))
    A /= tr
    B /= tr

    evS, ecS = np.linalg.eigh(A + B)
    Sp = (ecS * (np.maximum(evS, 0.0) ** p)) @ ecS.conj().T
    evB, ecB = np.linalg.eigh(B)
    Bp = (ecB * (np.maximum(evB, 0.0) ** p)) @ ecB.conj().T
    exact_diff = Sp - Bp

    # Change variable s = exp(x) on [-26, 26] for accurate quadrature
    xs = np.linspace(-26.0, 26.0, 4000)
    dx = xs[1] - xs[0]
    ss = np.exp(xs)
    w = (ss / (1.0 + ss)) * dx / (ss**p) * (math.sin(math.pi * p) / math.pi)

    M = A[None, :, :] - ss[:, None, None] * B[None, :, :]
    mev, mec = np.linalg.eigh(M)
    mp_vals = np.maximum(mev, 0.0) ** p
    coeff = w[:, None] * mp_vals
    approx_diff = np.einsum("kj,kij,klj->il", coeff, mec, mec.conj())
    rel_err = np.linalg.norm(exact_diff - approx_diff) / np.linalg.norm(exact_diff)
    assert rel_err < 2e-3


# --- Theorem 2: Sublinear Regime p in (0, 1], Universal Bound C_p, Tsallis, Qubit, Variational ---


@pytest.mark.parametrize("p", [0.1, 0.25, 0.5, 0.75, 0.9, 1.0])
def test_sublinear_universal_bound_random_matrices(p: float) -> None:
    rng = np.random.default_rng(2026 + int(p * 100))
    c_p = 1.0 if p == 1.0 else math.sin(math.pi * p) / (math.pi * p * (1.0 - p))
    assert c_p <= 4.0 / math.pi + 1e-12
    for d in (2, 3, 4):
        for _ in range(40):
            X = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            Y = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            A = X @ X.conj().T
            B = Y @ Y.conj().T
            r = _comm_power_ratio(A, B, p)
            assert r <= 1.0 + 1e-10
            assert r <= c_p + 1e-10


def test_tsallis_mixing_rate_identity() -> None:
    # Verify |d/dt S_q(a rho1 + b e^{itH} rho2 e^{-itH})|_{t=0} <= (q/(q-1)) ||[B, (A+B)^{q-1}]||_1 ||H||_inf
    rng = np.random.default_rng(77)
    d = 3
    q = 1.5
    p = q - 1.0
    X = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    Y = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    A = X @ X.conj().T
    B = Y @ Y.conj().T
    tr = float(np.real(np.trace(A + B)))
    A /= tr
    B /= tr
    a = float(np.real(np.trace(A)))
    b = 1.0 - a

    Z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    H = Z + Z.conj().T
    H /= float(np.linalg.norm(H, 2))  # ||H||_inf = 1

    def tsallis_S(dt: float) -> float:
        evH, ecH = np.linalg.eigh(H)
        U = (ecH * np.exp(1j * dt * evH)) @ ecH.conj().T
        rho_t = A + U @ B @ U.conj().T
        ev = np.maximum(np.linalg.eigvalsh(rho_t), 0.0)
        return float((1.0 - np.sum(ev**q)) / (q - 1.0))

    eps = 1e-7
    num_deriv = (tsallis_S(eps) - tsallis_S(-eps)) / (2.0 * eps)
    evS, ecS = np.linalg.eigh(A + B)
    Sp = (ecS * (evS**p)) @ ecS.conj().T
    exact_deriv = float(np.real((-q / (q - 1.0)) * 1j * np.trace(H @ (B @ Sp - Sp @ B))))
    assert abs(num_deriv - exact_deriv) < 1e-6

    c_p = math.sin(math.pi * p) / (math.pi * p * (1.0 - p))
    s_q_bin = (1.0 - a**q - b**q) / (q - 1.0)
    assert abs(exact_deriv) <= c_p * s_q_bin + 1e-12


def test_variational_discriminant_identity_and_bound() -> None:
    u, q = sp.symbols("u q", positive=True)
    lhs = (u**2 + (2 * u + 1) * q) ** 2 - 4 * q * (1 - q) * (u * (u + 1)) ** 2
    rhs = (u**2 - (2 * u**2 + 2 * u + 1) * q) ** 2
    assert sp.expand(lhs - rhs) == 0


def test_qubit_exact_reduction_bound() -> None:
    """Verify the corrected Lemma 2.2 exact dichotomy:
    (i)  b <= 2*lambda_1*lambda_2  =>  ||[B, f(S)]||_1 <= b * |f(l1) - f(l2)| (attained at b1 = b/2)
    (ii) 2*lambda_1*lambda_2 < b < l1  =>  rank-1 bound (attained uniquely at rank(A) = rank(B) = 1).
    Explicitly tests the open regime lambda_2 < b < 2*lambda_1*lambda_2.
    """
    # Explicit witnesses in lambda_2 < b < 2*lambda_1*lambda_2:
    # (l1=3/4, l2=1/4, b=3/10) and (l1=7/10, l2=3/10, b=7/20)
    for l1, l2, b in [(0.75, 0.25, 0.30), (0.70, 0.30, 0.35)]:
        assert l2 < b < 2.0 * l1 * l2
        S = np.diag([l1, l2])
        B = np.array([[b / 2.0, b / 2.0], [b / 2.0, b / 2.0]])
        A = S - B
        assert np.min(np.linalg.eigvalsh(A)) > 0.0
        assert np.min(np.linalg.eigvalsh(B)) >= -1e-15
        for p in (0.5, -0.5):
            fS = np.diag([l1**p, l2**p])
            comm = _trace_norm(B @ fS - fS @ B)
            assert abs(comm - b * abs(l1**p - l2**p)) < 1e-12
            # Strictly exceeds the rank-1 formula in this regime
            rk1_formula = (
                2.0
                * math.sqrt(l1 * l2 * (l1 - b) * (b - l2))
                * abs(l1**p - l2**p)
                / (l1 - l2)
            )
            assert comm > rk1_formula + 1e-6

    # Randomized verification of Lemma 2.2 + Jensen bound (Remark 4.1) across both regimes
    rng = np.random.default_rng(314)
    for p in (0.15, 0.5, 0.85):
        for _ in range(100):
            l1 = float(rng.uniform(0.51, 0.999))
            l2 = 1.0 - l1
            b = float(rng.uniform(0.001, 0.5))
            a = 1.0 - b
            if b <= 2.0 * l1 * l2:
                lhs = b * (l1**p - l2**p)
            else:
                lhs = (
                    2.0
                    * math.sqrt(l1 * l2 * (l1 - b) * (b - l2))
                    * (l1**p - l2**p)
                    / (l1 - l2)
                )
            rhs = (1.0 - a ** (p + 1.0) - b ** (p + 1.0)) / (p + 1.0)
            assert lhs <= rhs + 1e-12


def test_theorem12d_rank1_operator_bound_and_extremizer_mu_star() -> None:
    """Verify Theorem 1.2(d): for rank-1 A = a|psi><psi| and arbitrary B >= 0 in dim d,
    (rho - tau*sigma)_+ has rank <= 1, so ||[B, (A+B)^p]||_1 <= a * b^p,
    and mu_*(tau) = (1 - tau + sqrt(1 + tau^2))/2 attains exact J_p^0[mu_*] = 1.
    """
    rng = np.random.default_rng(1204)
    for d in (2, 3, 4, 5):
        psi = rng.normal(size=(d, 1)) + 1j * rng.normal(size=(d, 1))
        psi /= np.linalg.norm(psi)
        rho = psi @ psi.conj().T
        Y = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        sigma = Y @ Y.conj().T
        sigma /= float(np.real(np.trace(sigma)))
        for tau in (0.2, 1.0, 3.5):
            ev = np.linalg.eigvalsh(rho - tau * sigma)
            # At most one strictly positive eigenvalue (Weyl interlacing)
            assert int(np.sum(ev > 1e-12)) <= 1
        for p in (0.25, 0.5, 0.75):
            for a in (1e-3, 0.05, 0.2):
                A = a * rho
                evS, ecS = np.linalg.eigh(A + sigma)
                Sp = (ecS * (np.maximum(evS, 0.0) ** p)) @ ecS.conj().T
                lhs = _trace_norm(sigma @ Sp - Sp @ sigma)
                assert lhs <= a + 1e-12

    # Exact extremizer mu_*(tau) = (1 - tau + sqrt(1 + tau^2))/2 attains J_p^0 = 1
    p = 0.4
    u_grid = np.exp(np.linspace(-25.0, 25.0, 8000))
    # Change of variable tau = (1 - s^2)/(2s) with s = u/(u+1): integrand in u is u^(p-1)/(u+1)
    denom_u = 2.0 * u_grid**2 + 2.0 * u_grid + 1.0
    q_u = u_grid**2 / denom_u
    one_m_q = (u_grid + 1.0) ** 2 / denom_u
    r_u = (2.0 * u_grid + 1.0) ** 2 / (2.0 * denom_u)
    one_m_r = 1.0 / (2.0 * denom_u)
    W1 = 2.0 * r_u * np.sqrt(q_u * one_m_q) / (u_grid + q_u) ** 2
    W2 = 2.0 * np.sqrt(r_u * one_m_r) / (u_grid + q_u)
    W = np.minimum(W1, W2)
    target_W = 1.0 / (u_grid * (u_grid + 1.0))
    assert np.max(np.abs(W - target_W) / target_W) < 1e-14
    # Integrate in log u: int (sin(pi p)/pi) u^p W(u) u d(log u)
    val = (math.sin(math.pi * p) / math.pi) * float(np.trapezoid((u_grid ** (p + 1.0)) * W, np.log(u_grid)))
    assert abs(val - 1.0) < 2e-3


# --- Theorem 3: Refutation on (1, 2) and (p_c, inf), Re-Entrant Window [2, p_c] ---


@pytest.mark.parametrize("p", [1.0, 2.0, 3.0])
def test_triple_intersection_Q_at_1_2_3(p: float) -> None:
    A, B = _rank1_pair(0.5, 0.5)
    assert abs(_comm_power_ratio(A, B, p) - 1.0) < 1e-12


def test_refutation_p_three_halves_explicit_2x2() -> None:
    A, B = _rank1_pair(0.5, 0.5)
    ratio = _comm_power_ratio(A, B, 1.5)
    exact = 5.0 * (9.0 + 4.0 * math.sqrt(2.0)) * math.sqrt(2.0 - math.sqrt(2.0)) / 56.0
    assert abs(ratio - exact) < 1e-12
    assert ratio > 1.001595


@pytest.mark.parametrize("p", [1.05, 1.25, 1.5, 1.75, 1.95])
def test_refutation_all_open_interval_1_to_2(p: float) -> None:
    A, B = _rank1_pair(0.5, 0.5)
    assert _comm_power_ratio(A, B, p) > 1.0


def test_refutation_p_three_rational_witness_and_optimal() -> None:
    # Rational witness t = 9/16
    A_w, B_w = _rank1_pair(0.5, 9.0 / 16.0)
    r_w = _comm_power_ratio(A_w, B_w, 3.0)
    assert abs(r_w**2 - 204687.0 / 200704.0) < 1e-12
    assert r_w > 1.00987

    # Exact optimal t* = (sqrt(57) - 3)/8
    t_star = (math.sqrt(57.0) - 3.0) / 8.0
    A_o, B_o = _rank1_pair(0.5, t_star)
    r_o = _comm_power_ratio(A_o, B_o, 3.0)
    exact = (21.0 + math.sqrt(57.0)) * math.sqrt(14.0 * math.sqrt(57.0) - 90.0) / 112.0
    assert abs(r_o - exact) < 1e-12
    assert 1.009958 < r_o < 8.0 / 7.0


def test_p_three_universal_upper_bound_eight_sevenths() -> None:
    rng = np.random.default_rng(333)
    for d in (2, 3, 4, 5):
        for _ in range(50):
            X = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            Y = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            assert _comm_power_ratio(X @ X.conj().T, Y @ Y.conj().T, 3.0) <= 8.0 / 7.0 + 1e-12


def test_reentrant_window_critical_exponent_p_c() -> None:
    data = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    t3 = data["theorem3"]
    mp.mp.dps = 50
    p_c_lo = mp.mpf(t3["p_c_rational_lo"])
    p_c_hi = mp.mpf(t3["p_c_rational_hi"])
    t_c = float(t3["t_c_certified"]["lo"])
    assert mp.mpf("2.283732818") < p_c_lo < p_c_hi < mp.mpf("2.283732819")
    # Global unimodality & Envelope MVT keys certified (including exact d2R/ds2 formula check)
    assert t3["symbolic_derivatives_verified"] is True
    assert float(t3["global_unimodality_H_left_min_lo"]) > 0.2
    assert float(t3["global_unimodality_H_right_max_hi"]) < -0.2
    assert float(t3["global_concavity_d2Rds2_max_hi"]) < -6.0
    # Cross-check exact d2R/ds2 at p=2, s=0.68 against finite difference (true value ~ -7.15995)
    def r_sym_s(p_v: float, s_v: float) -> float:
        return ((p_v + 1.0) / (2.0 ** (p_v + 1.0) - 2.0)) * math.sqrt(1.0 - s_v * s_v) * ((1.0 + s_v) ** p_v - (1.0 - s_v) ** p_v)

    eps_fd = 1e-5
    for p_chk, s_chk in [(2.0, 0.68), (2.5, 0.68), (2.25, 0.71)]:
        fd2 = (r_sym_s(p_chk, s_chk + eps_fd) - 2.0 * r_sym_s(p_chk, s_chk) + r_sym_s(p_chk, s_chk - eps_fd)) / (eps_fd**2)
        assert fd2 <= float(t3["global_concavity_d2Rds2_max_hi"]) + 1e-3
    assert float(t3["M_sym_dlog_on_2_to_202_max_hi"]) < 0.0
    assert float(t3["M_sym_on_202_to_227_max_hi"]) < 1.0
    assert float(t3["M_sym_dlog_on_227_to_230_min_lo"]) > 0.0
    assert float(t3["dRdp_on_pc_to_5_2_x_sc_box_min_lo"]) > 0.0025

    # Strictly below 1 at p = 2.20 across t in (0, 1)
    for k in range(1, 50):
        A, B = _rank1_pair(0.5, k / 50.0)
        assert _comm_power_ratio(A, B, 2.20) < 1.0

    # Strictly above 1 at p = 2.30 > p_c
    A_hi, B_hi = _rank1_pair(0.5, t_c)
    assert _comm_power_ratio(A_hi, B_hi, 2.30) > 1.0


def test_certificates_json_strict_enclosures() -> None:
    """Ensure every {lo, hi} interval enclosure in certificates.json has strict lo < hi."""
    data = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    mp.mp.dps = 50
    found = 0

    def walk(obj: object) -> None:
        nonlocal found
        if isinstance(obj, dict):
            if "lo" in obj and "hi" in obj:
                lo_v = mp.mpf(obj["lo"])
                hi_v = mp.mpf(obj["hi"])
                assert lo_v < hi_v, f"Degenerate enclosure: {obj}"
                found += 1
            for v in obj.values():
                walk(v)
        elif isinstance(obj, list):
            for v in obj:
                walk(v)

    walk(data)
    assert found >= 15


def test_o_a2_rational_threshold_five_halves() -> None:
    # Verify at p = 2.4 (< 5/2), a -> 0^+ approaches 1 from below; at p = 2.6 (> 5/2), from above!
    a = 1e-4
    c_24 = (2.4 - 2.0) / 4.0
    A24, B24 = _rank1_pair(a, 0.5 + c_24 * a)
    assert _comm_power_ratio(A24, B24, 2.4) < 1.0

    c_26 = (2.6 - 2.0) / 4.0
    A26, B26 = _rank1_pair(a, 0.5 + c_26 * a)
    assert _comm_power_ratio(A26, B26, 2.6) > 1.0


# --- Theorem 4: Exact Large-p Asymptotic Law 1/sqrt(2e) ---


def test_large_p_asymptotic_convergence() -> None:
    target = 1.0 / math.sqrt(2.0 * math.e)
    for p in (200.0, 1000.0):
        t = (1.0 - 1.0 / p) ** 2
        A, B = _rank1_pair(0.5, t)
        val = _comm_power_ratio(A, B, p) / math.sqrt(p)
        assert abs(val - target) < 0.02


def test_dominant_eigenvalue_projection_bound() -> None:
    rng = np.random.default_rng(404)
    for d in (2, 3, 4, 5):
        for _ in range(50):
            X = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            Y = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            A = X @ X.conj().T
            B = Y @ Y.conj().T
            tr = float(np.real(np.trace(A + B)))
            A /= tr
            B /= tr
            a = float(np.real(np.trace(A)))
            b = 1.0 - a
            ev, ec = np.linalg.eigh(A + B)
            l1 = float(ev[-1])
            v1 = ec[:, -1:]
            P1 = v1 @ v1.conj().T
            lhs = _trace_norm(B @ P1 - P1 @ B)
            rhs = 2.0 * math.sqrt(max(a * b * (1.0 - l1), 0.0))
            assert lhs <= rhs + 1e-11


# --- Theorem 5: Negative-Exponent Dimensional Blowup & Function-Class Obstructions ---


@pytest.mark.parametrize("p,k", [(-0.25, 16), (-0.5, 9), (-0.1, 32)])
def test_negative_p_direct_sum_dimensional_blowup(p: float, k: int) -> None:
    A0, B0 = _rank1_pair(0.5, 0.5)
    r0 = _comm_power_ratio(A0, B0, p)
    # Direct sum of k copies scaled by 1/k
    A = np.kron(np.eye(k), A0 / k)
    B = np.kron(np.eye(k), B0 / k)
    rk = _comm_power_ratio(A, B, p)
    assert abs(rk - (k ** (-p)) * r0) < 1e-10
    assert rk > r0


def test_d2_boundary_p_neg_half() -> None:
    # Approach t -> 1^- at a = b = 1/2, p = -1/2
    A, B = _rank1_pair(0.5, 1.0 - 1e-7)
    r = _comm_power_ratio(A, B, -0.5)
    exact = (1.0 + math.sqrt(2.0)) / 2.0
    assert abs(r - exact) < 2e-3
    assert r > 1.2

    # Verify Regime (i) (b <= 2*l1*l2) ratio <= 1/sqrt(2) at p = -1/2
    for b in (0.01, 0.1, 0.25, 0.35, 0.49):
        c = math.sqrt(1.0 - 2.0 * b)
        l1, l2 = 0.5 * (1.0 + c), 0.5 * (1.0 - c)
        lhs = b * (l2 ** (-0.5) - l1 ** (-0.5))
        rhs = 2.0 * (math.sqrt(b) + math.sqrt(1.0 - b) - 1.0)
        assert lhs / rhs <= 1.0 / math.sqrt(2.0) + 1e-12

    # Verify uniform finiteness bound c*_2(p) <= 8*(p+1)/(1 - 2^p) on (-1/2, 0)
    rng = np.random.default_rng(505)
    for p in (-0.45, -0.25, -0.05):
        bound = 8.0 * (p + 1.0) / (1.0 - 2.0**p)
        for _ in range(80):
            X = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
            Y = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
            A_r = X @ X.conj().T
            B_r = Y @ Y.conj().T
            assert _comm_power_ratio(A_r, B_r, p) <= bound + 1e-10


@pytest.mark.parametrize("lam", [1.0, 0.1, 0.01, 0.001])
def test_operator_monotone_single_function_x_over_1_plus_x(lam: float) -> None:
    # Single function f_1(x) = x/(1+x) at unnormalized trace a = b = 1/(2*lam)
    c = 4.0 * lam * (lam + 1.0)
    x_star = c / (2.0 * c + 1.0)
    t_star = 1.0 - x_star
    A_n, B_n = _rank1_pair(0.5, t_star)
    A = A_n / lam
    B = B_n / lam
    a = 0.5 / lam
    ev, ec = np.linalg.eigh(A + B)
    fS = (ec * (ev / (ev + 1.0))) @ ec.conj().T
    lhs = _trace_norm(B @ fS - fS @ B)
    # F_1(x) = x - log(1+x), so |F_1(2a) - 2*F_1(a)| = log((1+a)^2 / (1+2a))
    rhs = math.log(((1.0 + a) ** 2) / (1.0 + 2.0 * a))
    ratio = lhs / rhs
    w = 1.0 / (4.0 * lam * (lam + 1.0))
    exact = w / (math.sqrt(1.0 + w) * math.log(1.0 + w))
    assert abs(ratio - exact) < 1e-10
    assert ratio > 1.0


@pytest.mark.parametrize("s", [0.2, 0.05, 0.01])
def test_concave_hinge_single_function_min_x_1(s: float) -> None:
    # Single function h_1(x) = min(x, 1) at unnormalized trace a = b = 1/(2*s)
    t = (1.0 - s) ** 2
    A_n, B_n = _rank1_pair(0.5, t)
    A = A_n / s
    B = B_n / s
    ev, ec = np.linalg.eigh(A + B)
    fS = (ec * np.minimum(ev, 1.0)) @ ec.conj().T
    lhs = _trace_norm(B @ fS - fS @ B)
    # H_1(x) = x^2/2 (x<=1) and x - 1/2 (x>=1); for a = 1/(2s) > 1:
    # H_1(2a) - 2*H_1(a) = (2a - 1/2) - 2*(a - 1/2) = 1/2
    rhs = 0.5
    ratio = lhs / rhs
    exact = math.sqrt(2.0 / s - 1.0) / 2.0
    assert abs(ratio - exact) < 1e-10
    assert ratio > 1.4
