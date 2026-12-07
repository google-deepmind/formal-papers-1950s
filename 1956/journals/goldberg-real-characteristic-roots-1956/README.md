# A Matrix with Real Characteristic Roots

> This formalization is of the published version of the paper (DOI `10.6028/jres.056.012`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Karl Goldberg's paper *"A Matrix with Real Characteristic
Roots"* (Journal of Research of the National Bureau of Standards, vol. 56, no. 2, February 1956,
p. 87, RP2652) in `Papers/goldberg_real_characteristic_roots_1956/Main.lean`.

## Source & Attribution

- **Title:** A Matrix with Real Characteristic Roots
- **Author:** Karl Goldberg
- **Venue:** Journal of Research of the National Bureau of Standards, vol. 56, no. 2 (1956),
  p. 87, RP2652
- **DOI / URL:** `10.6028/jres.056.012` (<https://doi.org/10.6028/jres.056.012>)
- **Source Public Domain Basis:** `CC-PDM-1.0` — Work of the United States Government (National
  Bureau of Standards employee), not subject to US copyright under 17 U.S.C. 105 (non-US copyright
  status is not asserted).

## Main Results

- **Properties (1)–(4):** `HasNonnegDiag`, `HasNonposOffDiag`, `HasZeroColSum`,
  `HasCycleSymmetry`, and `IsHoffmanAxilrodMatrix`, together with
  `hasNonnegDiag_of_nonpos_offDiag_zero_col_sum`, `hasCycleSymmetry_iff_injective`, and
  `hasCycleSymmetry_of_detailed_balance`.
- **Symmetric Partner Construction:** `symmPartner`, `symmPartner_isSymm`, and
  `symmPartner_isHermitian`.
- **Principal Minors & Characteristic Polynomial:** `det_symmPartner_eq_det`,
  `principal_minors_eq`, `principal_minor_fin_eq`, `charpoly_eq_sum_principal_minors`,
  `charpoly_eq_of_principal_minors_eq`, and `charpoly_symmPartner_eq`.
- **Real Roots & Gershgorin Bounds:** `charpoly_complex_root_isReal`,
  `complex_eigenvalue_isReal`, `real_root_bounds`, and `hoffman_axilrod_conjecture`.
- **Non-Vacuity & Non-Collapse Witnesses:** `nonvacuity_asymmetric_3x3`,
  `symmPartner_exampleAsymm3_nonzero`, `nonvacuity_nondiag_similar_2x2`, and
  `exampleAsymm2_root_one`.

## Formalization Notes

Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry` and zero custom axioms.

1. **Diagonal convention of `B = symmPartner A`:** Goldberg (1956, p. 87) writes
   `b_{ij} = -(a_{ij} a_{ji})^{1/2}` without explicitly separating the diagonal case `i = j`,
   while using `b_{ii} = a_{ii}` in the subsequent cycle-product and principal-minor comparison
   (otherwise `-(a_{ii}^2)^{1/2} = -|a_{ii}|` would negate positive diagonal entries and alter the
   trace and characteristic roots). The formalization sets `symmPartner A i i = A i i` on the
   diagonal and `symmPartner A i j = -Real.sqrt (A i j * A j i)` for `i ≠ j`.
2. **Closed walks vs. simple cycles in property (4):** `HasCycleSymmetry` states the
   cycle-product equality for arbitrary closed walks `Fin (k + 1) → ι`, matching property (4) of
   Goldberg (1956, p. 87) directly, and `hasCycleSymmetry_iff_injective` proves equivalence to
   the restriction to injective (simple) cycles.
3. **Nonempty index type `[Nonempty ι]`:** `real_root_bounds` and `hoffman_axilrod_conjecture`
   include `[Nonempty ι]` so that the maximum diagonal entry `Finset.univ.sup'` is taken over a
   nonempty index set (for empty `ι`, `A.charpoly = 1` has no complex roots).
