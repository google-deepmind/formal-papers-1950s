# A Characterization of Normal Matrices

> This formalization is of the published version of the paper (DOI `10.6028/jres.052.004`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alan J. Hoffman and Olga Taussky, *A Characterization of Normal Matrices*, Journal of Research of the National Bureau of Standards, Vol. 52, No. 1 (January 1954), pp. 17–19, Research Paper 2467 (DOI: `10.6028/jres.052.004`).

## Main Results

All declarations live in `Papers/hoffman_taussky_normal_matrices_1954/Main.lean` under `namespace Papers.hoffman_taussky_normal_matrices_1954`:

- **Theorem 1** (p. 17): `Papers.hoffman_taussky_normal_matrices_1954.theorem_1` — if $\alpha \ne 0$, $\beta \ne 0$, and the eigenvalues of $\alpha A + \beta A^*$ are $\alpha \alpha_i + \beta \overline{\alpha}_{P i}$, then $A$ is normal.
- **Theorem 2** (p. 18): `Papers.hoffman_taussky_normal_matrices_1954.theorem_2` — if the eigenvalues of $A A^*$ are $\alpha_i \overline{\alpha}_{P i}$, then $A$ is normal.
- **Theorem 3** (p. 18): `Papers.hoffman_taussky_normal_matrices_1954.theorem_3` — if $c_1 + c_2 \ne 0$ and the eigenvalues of $a_1 A + a_2 A^* + b_1 A^2 + b_2 A^{*2} + c_1 A A^* + c_2 A^* A$ are $a_1 \alpha_i + a_2 \overline{\alpha}_{P i} + b_1 \alpha_i^2 + b_2 \overline{\alpha}_{P i}^2 + (c_1 + c_2) \alpha_i \overline{\alpha}_{P i}$, then $A$ is normal.
- **Theorem 4** (pp. 18–19): `Papers.hoffman_taussky_normal_matrices_1954.theorem_4` — if the quadratic polynomial is formally Hermitian ($a_2 = \overline{a}_1$, $b_2 = \overline{b}_1$, and $c, d \in \mathbb{R}$ not both $0$), then $A$ is normal without requiring $c + d \ne 0$ (proved via Ky Fan's inequality `Papers.hoffman_taussky_normal_matrices_1954.ky_fan_inequality`, eq. (18)).
- **Counterexamples for $c_1 + c_2 = 0$** (p. 18):
  - Case (i) ($c_1 = c_2 = 0$): `Papers.hoffman_taussky_normal_matrices_1954.counterexample_case_i_b1` ($b_1 \ne 0$), `Papers.hoffman_taussky_normal_matrices_1954.counterexample_case_i_b2` ($b_2 \ne 0$), and `Papers.hoffman_taussky_normal_matrices_1954.counterexample_case_i_a_zero` ($b_1 = b_2 = 0$, $a_1 a_2 = 0$).
  - Case (ii) ($c_1 \ne 0$, $c_2 = -c_1$, $a_1 a_2 \in \mathbb{R}_{<0}$): `Papers.hoffman_taussky_normal_matrices_1954.counterexample_case_ii` ($c_1 = 1, c_2 = -1$) and `Papers.hoffman_taussky_normal_matrices_1954.counterexample_case_ii_real` (arbitrary nonzero real $c_1$ with $c_2 = -c_1$).
- **Non-vacuity witness**: `Papers.hoffman_taussky_normal_matrices_1954.nonvacuity_normal_matrix`.

## Formalization Notes

- Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
- Eigenvalue conditions for an $n \times n$ complex matrix $M$ are formalized as complete factorization of the characteristic polynomial `M.charpoly = ∏ i : Fin n, (X - C (γ i))` (capturing eigenvalues with algebraic multiplicity).
- On p. 18 after eq. (15), the printed text asks "What if condition (15) is omitted; i.e., if $c_1 = c_2$?"—a typographical slip for $c_1 + c_2 = 0$ ($c_1 = -c_2$), as confirmed by the surrounding condition (15) ($c_1 + c_2 \ne 0$), Cases (i)–(ii), and Theorem 4's $c = -d$ case. Additionally, in Case (ii), the paper's $2 \times 2$ counterexample $\begin{pmatrix} 0 & a \\ 0 & 0 \end{pmatrix}$ with $a^2 c_1^2 = -a_1 a_2$ takes real $a$ (so $|a|^2 = a^2$), corresponding to nonzero real $c_1$ with $c_2 = -c_1$ when $a_1 a_2 < 0$ (formalized in `counterexample_case_ii_real`, alongside the normalized `c₁ = 1, c₂ = -1` case `counterexample_case_ii`).
