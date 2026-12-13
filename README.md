# Complete Phase Diagram, Fractional Operator Layer Cake Identity, Re-Entrant Window $[2, p_c]$, and Exact Large-$p$ Asymptotics for the Audenaert--Kittaneh Generalized Commutator Conjecture

Companion verification repository for the paper by **Lluis Eriksson** (Independent Researcher, Östersund, Sweden, `editor@airr.science`).

## Main Results

For positive trace-class operators $A, B \ge 0$ on a separable Hilbert space $\mathcal{H}$ with $a = \operatorname{Tr} A$, $b = \operatorname{Tr} B$, $f_p(x) = x^p$ ($p \ne 0$; $f_0(x) = \log x$), and antiderivative $F_p(x) = \int_0^x f_p(y)\,dy$, we determine the global phase diagram of the optimal dimension-independent constant $c^*(p)$ in the Audenaert--Kittaneh (2012/2017) commutator inequality
$$\|[B, f_p(A+B)]\|_1 \le c^*(p)\,|F_p(a+b) - F_p(a) - F_p(b)|:$$

1. **Fractional Operator Layer Cake Identity (Theorem 1.1):** $(A+B)^p - B^p = \frac{\sin(\pi p)}{\pi}\int_0^\infty \frac{(A - sB)_+^p}{s^p(1+s)}\,ds$ for all $A, B \ge 0$ and $p \in (0, 1)$, extending the Cheng--Liu / Frenkel / Stottmeister ($p=0$) logarithmic layer cake representation.
2. **Sublinear Finiteness & Tsallis Small Incremental Mixing (Theorem 1.2):** $1 \le c^*(p) \le \frac{\sin(\pi p)}{\pi p(1-p)} \le \frac{4}{\pi}$ across $p \in (0, 1)$ (converging to $1$ at both endpoints $0^+$ and $1^-$), implying dimension-free small incremental mixing for Tsallis entropies $S_q$ ($q = p+1 \in (1, 2]$); plus universal finiteness $c^*(p) \le \frac{p+1}{2(1-2^{-p})}$ for all $p > 0$ and the sharp convex-curve variational bound $\mathcal{J}_p^0[\mu] \le 1$.
3. **Refutation of $c=1$ on $(1, 2) \cup (p_c, \infty)$ & Re-Entrant Window $[2, p_c]$ (Theorem 1.3):** Complete refutation on $(1, 2)$ via $(\frac{1}{p+1}-2^{-p})a^p > 0$ and $Q(3/2) = \frac{5(9+4\sqrt{2})\sqrt{2-\sqrt{2}}}{56} \approx 1.001596 > 1$; discovery of the re-entrant window $[2, p_c]$ with first-order transcendental boundary $p_c \approx 2.283732818340773866$ and rational $O(a^2)$ threshold $p = 5/2$; exact cubic bounds $1.009958 \approx \frac{(21+\sqrt{57})\sqrt{14\sqrt{57}-90}}{112} \le c^*(3) \le \frac{4}{3}$ (with rational witness $t = 9/16$, ratio squared $204687/200704 > 1$).
4. **Exact Large-$p$ Asymptotic Law (Theorem 1.4):** $\lim_{p \to \infty} c^*(p)/\sqrt{p} = (2e)^{-1/2} \approx 0.42888194$ in all dimensions.
5. **Negative-Exponent Blowup & Function-Class Obstructions (Theorem 1.5):** $c^*(p) = +\infty$ for all $p < 0$ via $k^{|p|}$ direct-sum scaling (while $d=2$ stays finite down to $p = -1/2$ with $c^*_2(-1/2) = (1+\sqrt{2})/2$); refutation of uniform constants over operator-monotone / Bernstein ($f_\lambda(x) = x/(x+\lambda)$) and concave increasing ($h_s(x) = \min(x, s)$) classes.

## Verification Layers

| Layer | Artifact | Command |
|---|---|---|
| Layer 1 (`AST=(0,0,0)` zero-float + 65-digit `mpmath.iv`) | `python/verify_zero_float.py`, `artifacts/certificates.json` | `python python/verify_zero_float.py` |
| Layer 2 (42 independent tests) | `tests/test_commutator_phase.py` | `pytest -W error -v tests/test_commutator_phase.py` |
| Layer 3 (Pure-Init Lean 4.36.0, 0 `sorry`, 0 warnings) | `lean/AudenaertKittanehCommutator.lean` | `cd lean && lake build && lean -DwarningAsError=true AudenaertKittanehCommutator.lean` |
| Layer 4 (LaTeX manuscript) | `paper/main.tex` | `cd paper && pdflatex main.tex` |

## License

Code and Lean formalization: **MIT License**. Manuscript: **CC-BY-4.0**.
