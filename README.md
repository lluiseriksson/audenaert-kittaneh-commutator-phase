# Phase Structure, Fractional Operator Layer Cake Identity, Exact Large-p Asymptotics, and Single-Function Obstructions for the Audenaert-Kittaneh Generalized Commutator Conjecture

**Author:** Lluis Eriksson (`editor@airr.science`) — Independent Researcher, Östersund, Sweden  
**License:** Manuscript CC-BY-4.0 | Code & Lean 4 formalization MIT  
**Release:** `v1.1.0`

## Overview

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and three-layer reproducible verification suite for the Audenaert–Kittaneh Generalized Commutator Conjecture (Banach Center Publ. 112, 2017, Sec. 6, Conjecture 7):
$$\|[B, f(A+B)]\|_1 \le c(f)\,\bigl|F(a+b) - F(a) - F(b)\bigr|, \qquad F(x) = \int_0^x f(y)\,dy.$$

### Main Results
1. **Theorem 1.1 (Fractional Operator Layer Cake Identity):** For all $A, B \in \mathcal{S}_1(\mathcal{H})_+$ and $p \in (0, 1)$,
   $$(A+B)^p - B^p = \frac{\sin(\pi p)}{\pi} \int_0^\infty \frac{(A - s B)_+^p}{s^p (1 + s)}\,ds,$$
   with Bochner convergence in $\mathcal{B}(\mathcal{H})$ (and $\mathcal{S}_1(\mathcal{H})$ when $A^p \in \mathcal{S}_1$) and trace-norm commutator convergence for all $A, B \in \mathcal{S}_1(\mathcal{H})_+$.
2. **Theorem 1.2 (Sublinear Finiteness, Tsallis SIM, All-p Finiteness, and Rank-One Exact Small-a Bound):**
   - $1 \le c^*(p) \le C_p := \frac{\sin(\pi p)}{\pi p(1 - p)} \le \frac{4}{\pi}$ for all $p \in (0, 1)$, with $\lim_{p \to 0^+, 1^-} c^*(p) = 1$.
   - Dimension-free small incremental mixing for Tsallis entropies $S_q(\rho) = (1 - \operatorname{Tr}\rho^q)/(q - 1)$ across all $q \in (1, 2]$.
   - Universal finiteness $1 \le c^*(p) \le \frac{p+1}{2(1 - 2^{-p})}$ for all $p > 0$.
   - Exact convex-curve bound $\mathcal{J}_p^0[\mu] \le 1$ (attained by $\mu_*(\tau) = \frac{1-\tau+\sqrt{1+\tau^2}}{2}$), implying $\|[B, (A+B)^p]\|_1 \le a b^p$ and $\limsup_{a \to 0^+} \|[B, (A+B)^p]\|_1 / T_p(a,b) \le 1$ for every rank-one $A$ and arbitrary $B \in \mathcal{S}_1(\mathcal{H})_+$ in any dimension.
3. **Theorem 1.3 (Refutation on $(1, 2) \cup (p_c, \infty)$ and Certified Symmetric Sub-Unitary Window $[2, p_c]$):**
   - Unconditional refutation on $(1, 2)$ ($Q(3/2) = \frac{5(9+4\sqrt{2})\sqrt{2-\sqrt{2}}}{56} \approx 1.001596 > 1$).
   - Exact rational $O(a^2)$ threshold $p = 5/2$ and globally certified unique symmetric rank-one crossing $p_c \in [2.283732818340773866234917352386, 2.283732818340773866234917352387]$ (with $M_{\mathrm{sym}}(p) < 1$ on $(2, p_c)$ and $c^*(p) > 1$ on $(p_c, \infty)$).
   - Exact cubic bounds $c^*_{\mathrm{sym}}(3) = \frac{(21+\sqrt{57})\sqrt{14\sqrt{57}-90}}{112} \approx 1.009958 \le c^*(3) \le 4/3$, with rational witness $t = 9/16$ ($R_3^2 = 204687/200704 > 1$).
4. **Theorem 1.4 (Exact All-Dimension Large-p Asymptotics):** $\lim_{p \to \infty} c^*(p)/\sqrt{p} = (2e)^{-1/2}$ with an explicit non-asymptotic upper bound for all $p \ge 16$.
5. **Theorem 1.5 (Negative-p Blowup and Single-Function Obstructions):**
   - $c^*_{2k}(p) \ge k^{|p|} c^*_2(p) \to \infty$ for all $-1 < p < 0$, while $c^*_2(-1/2) = (1+\sqrt{2})/2$ and $c^*_2(p) \le \frac{8(p+1)}{1-2^p}$ on $(-1/2, 0)$.
   - Oscillation blowup criterion and single-function blowup already in $d = 2$: $c^*_2(x/(1+x)) = +\infty$ and $c^*_2(\min(x, 1)) = +\infty$.

## Verification Layers

```bash
# Layer 1: Zero-float exact & 65-digit interval verifier (AST=(0,0,0))
python python/verify_zero_float.py

# Layer 2: Independent automated test suite (44 tests, zero warnings)
pytest -W error -v tests/test_commutator_phase.py

# Layer 3: Pure-Init Lean 4.36.0 formalization of exact algebraic cores (29 theorems, 0 sorry, 0 warnings)
cd lean && lake build && lean -DwarningAsError=true AudenaertKittanehCommutator.lean
```
