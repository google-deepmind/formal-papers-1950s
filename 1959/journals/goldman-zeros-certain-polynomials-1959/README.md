# Zeros of Certain Polynomials

> This formalization is of the published version of the paper (DOI `10.6028/jres.063b.004`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of `goldman-zeros-certain-polynomials-1959` (Alan J. Goldman, 1959).

## Source & Attribution

- **Title:** Zeros of Certain Polynomials
- **Author:** Alan J. Goldman
- **Venue:** *Journal of Research of the National Bureau of Standards — B. Mathematics and Mathematical Physics*, Vol. 63B, No. 1 (July–September 1959), pp. 21–22
- **DOI:** `10.6028/jres.063b.004`
- **URL:** `https://nvlpubs.nist.gov/nistpubs/jres/63B/jresv63Bn1p21_A1b.pdf`
- **License / Status:** Public Domain (`CC-PDM-1.0`; US Federal Government work by National Bureau of Standards staff, 17 U.S.C. 105; non-US copyright status is not asserted).

## Main Results

- `main_theorem`: For every `n : ℕ`, `S n = {P : ℝ | 0 < P ∧ P < 2 * Real.sin (Real.pi / (4 * n + 2))}`.
- `roots_in_open_unit_disk_iff`: All complex roots of `z ^ (n + 1) - z ^ n + P = 0` satisfy `‖z‖ < 1` if and only if `0 < P ∧ P < 2 * Real.sin (Real.pi / (4 * n + 2))`.
- `lemma_1_even` / `lemma_1_odd`: Characterization of `A n` for `n > 0` even (`{P | P ≤ 0 ∨ 2 ≤ P}`) and odd (`{P | P ≤ 0}`).
- `lemma_2`: Characterization of `G n` for `n > 0` (`{P | 2 * Real.sin (Real.pi / (4 * n + 2)) ≤ P}`), backed by the derivative formula `hasDerivAt_f` and maximal subinterval decomposition `B_eq_iUnion_subinterval`.
- `lemma_3`: For `n > 0`, `S n = (A n ∪ G n)ᶜ`.
- `strict_superset_bernoulli_interval`: For `n > 0`, `{P | 0 < P ∧ P < n ^ n / (n + 1) ^ (n + 1)} ⊂ S n`.
- `bernoulli_denom_ne_zero_iff` / `bernoulli_param_mem_S` / `bernoulli_denom_ne_zero`: Equivalence between the generating-function denominator `1 - s + (1 - p) * p ^ n * s ^ (n + 1)` having no zeros in `‖s‖ ≤ 1` and `(1 - p) * p ^ n ∈ S n`, and verification for `0 < p < 1`.
- `length_ratio_tendsto`: Asymptotic ratio `2 * Real.sin (Real.pi / (4 * n + 2)) / (n ^ n / (n + 1) ^ (n + 1)) → Real.pi * Real.exp 1 / 2` as `n → ∞`.

## Formalization Notes

- Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
- **Section 2, Proof of Lemma 2(c), eq. (8):** The printed paper states `θ_j = (4j + 1)π / (2n + 1)` for `0 ≤ 2j < 2n` and writes `4j + 1 < 4n + 2` in (8). However, the domain requirement `0 ≤ θ* < π` (eq. (7)) and `sin((n + 1)θ*) > 0` (eq. (6)) hold precisely for `2j < n` (equivalently `4j + 1 < 2n + 1`): for example, at `n = 2, j = 1`, `0 ≤ 2j < 2n` holds yet `θ_1 = π ∉ B 2` and `sin(3π) = 0` (`leftEndpoint_two_one_not_mem_B`). `B_eq_iUnion_subinterval` uses the sharp index condition `2 * j < n`.
