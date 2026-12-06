/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic

/-!
# A Matrix with Real Characteristic Roots (Goldberg, 1956)

Lean 4 formalization of Karl Goldberg's paper *"A Matrix with Real Characteristic Roots"*
(J. Res. NBS 56(2), 1956, p. 87, RP2652) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `HasNonnegDiag`, `HasNonposOffDiag`, `HasZeroColSum`, `HasCycleSymmetry`,
  `IsHoffmanAxilrodMatrix`: properties (1)–(4) of Hoffman–Axilrod and Goldberg (1956).
* `symmPartner`: Goldberg's real symmetric matrix `B = (b_{ij})` with `b_{ii} = a_{ii}` and
  `b_{ij} = -√(a_{ij} a_{ji})` for `i ≠ j`.

## Main results

* `symmPartner_isSymm`: `symmPartner A` is real symmetric.
* `principal_minors_eq`: under (2) and (4), every principal minor of `symmPartner A` equals
  the corresponding principal minor of `A`.
* `charpoly_eq_of_principal_minors_eq`, `charpoly_symmPartner_eq`: `A` and `symmPartner A`
  have the same characteristic polynomial.
* `charpoly_complex_root_isReal`, `complex_eigenvalue_isReal`: every complex characteristic
  root of a matrix satisfying (2) and (4) is real.
* `hoffman_axilrod_conjecture`: every complex characteristic root `z` of a nonempty matrix
  satisfying (1)–(4) is real and satisfies `0 ≤ z.re ≤ 2 * max_i a_{ii}`.

## References

* K. Goldberg, *A Matrix with Real Characteristic Roots*, Journal of Research of the National
  Bureau of Standards **56** (1956), no. 2, 87, RP2652, `doi:10.6028/jres.056.012`.
-/

public section

namespace Papers.goldberg_real_characteristic_roots_1956

open Matrix Polynomial Finset Equiv.Perm

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Property (1) of Goldberg (1956): every diagonal entry is nonnegative (`a_{ii} ≥ 0`). -/
@[expose, nolint defsWithUnderscore] def HasNonnegDiag (A : Matrix ι ι ℝ) : Prop :=
  ∀ i : ι, 0 ≤ A i i

/-- Property (2) of Goldberg (1956): every off-diagonal entry is nonpositive (`a_{ij} ≤ 0` for
`i ≠ j`). -/
@[expose, nolint defsWithUnderscore] def HasNonposOffDiag (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j : ι, i ≠ j → A i j ≤ 0

/-- Property (3) of Goldberg (1956): every column sums to zero (`∑_i a_{ij} = 0` for all `j`). -/
@[expose, nolint defsWithUnderscore] def HasZeroColSum (A : Matrix ι ι ℝ) : Prop :=
  ∀ j : ι, ∑ i : ι, A i j = 0

/-- Property (4) of Goldberg (1956): cyclic product symmetry, stating that for any closed walk
of `k + 1` indices `c 0, ..., c k`, the forward cycle product equals the reverse cycle
product: `∏ r, a_{c r, c (r + 1)} = ∏ r, a_{c (r + 1), c r}`. -/
@[expose, nolint defsWithUnderscore] def HasCycleSymmetry (A : Matrix ι ι ℝ) : Prop :=
  ∀ (k : ℕ) (c : Fin (k + 1) → ι),
    ∏ r : Fin (k + 1), A (c r) (c (r + 1)) = ∏ r : Fin (k + 1), A (c (r + 1)) (c r)

/-- A real matrix satisfying properties (1)–(4) of Hoffman–Axilrod and Goldberg (1956). -/
structure IsHoffmanAxilrodMatrix (A : Matrix ι ι ℝ) : Prop where
  /-- Property (1): `a_{ii} ≥ 0` for all `i`. -/
  nonneg_diag : HasNonnegDiag A
  /-- Property (2): `a_{ij} ≤ 0` for all `i ≠ j`. -/
  nonpos_offDiag : HasNonposOffDiag A
  /-- Property (3): `∑_i a_{ij} = 0` for all `j`. -/
  zero_col_sum : HasZeroColSum A
  /-- Property (4): forward and reverse cycle products coincide. -/
  cycle_symm : HasCycleSymmetry A

omit [DecidableEq ι] in
/-- Properties (2) and (3) together automatically imply property (1). -/
lemma hasNonnegDiag_of_nonpos_offDiag_zero_col_sum {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h3 : HasZeroColSum A) : HasNonnegDiag A := by
  classical
  intro j
  have hsum : A j j + ∑ i ∈ Finset.univ.erase j, A i j = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun i => A i j) (Finset.mem_univ j)]
    exact h3 j
  have hoff : ∑ i ∈ Finset.univ.erase j, A i j ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    exact h2 i j (Finset.ne_of_mem_erase hi)
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Simple-cycle symmetry (injective cycles) implies full cyclic product symmetry (4) for
arbitrary closed walks. -/
lemma hasCycleSymmetry_of_injective {A : Matrix ι ι ℝ}
    (h : ∀ (k : ℕ) (c : Fin (k + 1) → ι), Function.Injective c →
      ∏ r : Fin (k + 1), A (c r) (c (r + 1)) = ∏ r : Fin (k + 1), A (c (r + 1)) (c r)) :
    HasCycleSymmetry A := by
  intro k c
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hc : Function.Injective c
    · exact h k c hc
    · rw [Function.Injective] at hc
      push Not at hc
      obtain ⟨u, v, hcuv, huv⟩ := hc
      wlog huv_lt : u < v generalizing u v
      · exact this v u hcuv.symm huv.symm (lt_of_le_of_ne (not_lt.mp huv_lt) huv.symm)
      have hk_pos : 0 < k := by
        have := u.isLt; have := v.isLt; exact by omega
      let c' : Fin (k + 1) → ι := fun r => c (r + u)
      have hshiftF : ∏ r : Fin (k + 1), A (c r) (c (r + 1)) =
          ∏ r : Fin (k + 1), A (c' r) (c' (r + 1)) := by
        rw [← Equiv.prod_comp (Equiv.addRight u) (fun r => A (c r) (c (r + 1)))]
        refine Finset.prod_congr rfl fun r _ => ?_
        simp [c', add_right_comm]
      have hshiftR : ∏ r : Fin (k + 1), A (c (r + 1)) (c r) =
          ∏ r : Fin (k + 1), A (c' (r + 1)) (c' r) := by
        rw [← Equiv.prod_comp (Equiv.addRight u) (fun r => A (c (r + 1)) (c r))]
        refine Finset.prod_congr rfl fun r _ => ?_
        simp [c', add_right_comm]
      rw [hshiftF, hshiftR]
      set m : ℕ := v.val - u.val
      have hm_pos : 0 < m := Nat.sub_pos_of_lt huv_lt
      have hm_lt : m < k + 1 := by omega
      have hcm : c' 0 = c' ⟨m, hm_lt⟩ := by
        simp only [c', zero_add]
        have hm_eq : (⟨m, hm_lt⟩ : Fin (k + 1)) + u = v := by
          ext
          change (m + u.val) % (k + 1) = v.val
          rw [Nat.sub_add_cancel huv_lt.le, Nat.mod_eq_of_lt v.isLt]
        rw [hm_eq, hcuv]
      set k₁ : ℕ := m - 1
      set k₂ : ℕ := k - m
      have hk_sum : (k₁ + 1) + (k₂ + 1) = k + 1 := by omega
      let c₁ : Fin (k₁ + 1) → ι := fun i => c' ⟨i.val, by omega⟩
      let c₂ : Fin (k₂ + 1) → ι := fun j => c' ⟨m + j.val, by omega⟩
      have hc₁_step : ∀ i : Fin (k₁ + 1),
          c' (⟨i.val, by omega⟩ + 1) = c₁ (i + 1) := by
        intro i
        by_cases hi : i.val + 1 < k₁ + 1
        · have h1 : (⟨i.val, by omega⟩ + 1 : Fin (k + 1)) = ⟨i.val + 1, by omega⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 1),
              Nat.mod_eq_of_lt (by omega : i.val + 1 < k + 1)]
          have h2 : i + 1 = ⟨i.val + 1, hi⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k₁ + 1),
              Nat.mod_eq_of_lt hi]
          rw [h1, h2]
        · have hi_eq : i.val + 1 = m := by omega
          have h1 : (⟨i.val, by omega⟩ + 1 : Fin (k + 1)) = ⟨m, hm_lt⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 1),
              hi_eq, Nat.mod_eq_of_lt hm_lt]
          have h2 : i + 1 = 0 := by
            by_cases hk₁ : k₁ = 0
            · exact Fin.ext (Nat.lt_one_iff.mp (by simpa [hk₁] using (i + 1).isLt))
            · ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k₁ + 1),
                show i.val + 1 = k₁ + 1 by omega]
          rw [h1, h2]
          exact hcm.symm
      have hc₂_step : ∀ j : Fin (k₂ + 1),
          c' (⟨m + j.val, by omega⟩ + 1) = c₂ (j + 1) := by
        intro j
        by_cases hj : j.val + 1 < k₂ + 1
        · have h1 : (⟨m + j.val, by omega⟩ + 1 : Fin (k + 1)) = ⟨m + (j.val + 1), by omega⟩ := by
            ext
            simp only [Fin.val_add, Fin.val_one']
            rw [Nat.mod_eq_of_lt (by omega : 1 < k + 1), ← add_assoc,
              Nat.mod_eq_of_lt (by omega : m + j.val + 1 < k + 1)]
          have h2 : j + 1 = ⟨j.val + 1, hj⟩ := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k₂ + 1),
              Nat.mod_eq_of_lt hj]
          rw [h1, h2]
        · have hj_eq : m + j.val + 1 = k + 1 := by omega
          have h1 : (⟨m + j.val, by omega⟩ + 1 : Fin (k + 1)) = 0 := by
            ext
            simp only [Fin.val_add, Fin.val_one', Fin.val_zero]
            rw [Nat.mod_eq_of_lt (by omega : 1 < k + 1), hj_eq, Nat.mod_self]
          have h2 : j + 1 = 0 := by
            by_cases hk₂ : k₂ = 0
            · exact Fin.ext (Nat.lt_one_iff.mp (by simpa [hk₂] using (j + 1).isLt))
            · ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k₂ + 1),
                show j.val + 1 = k₂ + 1 by omega]
          rw [h1, h2]
          exact hcm
      have hsplit : ∀ f : Fin (k + 1) → ℝ,
          ∏ r : Fin (k + 1), f r =
            (∏ i : Fin (k₁ + 1), f ⟨i.val, by omega⟩) *
            (∏ j : Fin (k₂ + 1), f ⟨m + j.val, by omega⟩) := by
        intro f
        let e : Fin (k₁ + 1) ⊕ Fin (k₂ + 1) ≃ Fin (k + 1) :=
          finSumFinEquiv.trans (finCongr hk_sum)
        rw [← Equiv.prod_comp e f, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          congr 1
          ext
          simp [e, finSumFinEquiv, show k₁ + 1 + j.val = m + j.val by omega]
      rw [hsplit (fun r => A (c' r) (c' (r + 1))), hsplit (fun r => A (c' (r + 1)) (c' r))]
      have ih₁ := ih k₁ (by omega) c₁
      have ih₂ := ih k₂ (by omega) c₂
      have hF₁ : ∏ i : Fin (k₁ + 1), A (c' ⟨i.val, by omega⟩) (c' (⟨i.val, by omega⟩ + 1)) =
          ∏ i : Fin (k₁ + 1), A (c₁ i) (c₁ (i + 1)) :=
        Finset.prod_congr rfl fun i _ => by rw [hc₁_step i]
      have hR₁ : ∏ i : Fin (k₁ + 1), A (c' (⟨i.val, by omega⟩ + 1)) (c' ⟨i.val, by omega⟩) =
          ∏ i : Fin (k₁ + 1), A (c₁ (i + 1)) (c₁ i) :=
        Finset.prod_congr rfl fun i _ => by rw [hc₁_step i]
      have hF₂ : ∏ j : Fin (k₂ + 1), A (c' ⟨m + j.val, by omega⟩) (c' (⟨m + j.val, by omega⟩ + 1)) =
          ∏ j : Fin (k₂ + 1), A (c₂ j) (c₂ (j + 1)) :=
        Finset.prod_congr rfl fun j _ => by rw [hc₂_step j]
      have hR₂ : ∏ j : Fin (k₂ + 1), A (c' (⟨m + j.val, by omega⟩ + 1)) (c' ⟨m + j.val, by omega⟩) =
          ∏ j : Fin (k₂ + 1), A (c₂ (j + 1)) (c₂ j) :=
        Finset.prod_congr rfl fun j _ => by rw [hc₂_step j]
      rw [hF₁, hR₁, hF₂, hR₂, ih₁, ih₂]

omit [Fintype ι] [DecidableEq ι] in
/-- Property (4) holds for all closed walks if and only if it holds for all simple
(injective) cycles. -/
theorem hasCycleSymmetry_iff_injective {A : Matrix ι ι ℝ} :
    HasCycleSymmetry A ↔
      ∀ (k : ℕ) (c : Fin (k + 1) → ι), Function.Injective c →
        ∏ r : Fin (k + 1), A (c r) (c (r + 1)) = ∏ r : Fin (k + 1), A (c (r + 1)) (c r) :=
  ⟨fun h k c _ => h k c, hasCycleSymmetry_of_injective⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Detailed balance with strictly positive weights `w` implies property (4)
(`HasCycleSymmetry`). -/
lemma hasCycleSymmetry_of_detailed_balance {A : Matrix ι ι ℝ}
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hbal : ∀ i j, w j * A i j = w i * A j i) :
    HasCycleSymmetry A := by
  intro k c
  have hw_pos : 0 < ∏ r : Fin (k + 1), w (c r) :=
    Finset.prod_pos fun r _ => hw (c r)
  have hshift : ∏ r : Fin (k + 1), w (c (r + 1)) = ∏ r : Fin (k + 1), w (c r) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (k + 1))) (fun r => w (c r))
  apply mul_left_cancel₀ hw_pos.ne'
  calc
    (∏ r : Fin (k + 1), w (c r)) * ∏ r : Fin (k + 1), A (c r) (c (r + 1))
        = (∏ r : Fin (k + 1), w (c (r + 1))) * ∏ r : Fin (k + 1), A (c r) (c (r + 1)) := by
          rw [hshift]
    _ = ∏ r : Fin (k + 1), (w (c (r + 1)) * A (c r) (c (r + 1))) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ r : Fin (k + 1), (w (c r) * A (c (r + 1)) (c r)) :=
          Finset.prod_congr rfl fun r _ => hbal (c r) (c (r + 1))
    _ = (∏ r : Fin (k + 1), w (c r)) * ∏ r : Fin (k + 1), A (c (r + 1)) (c r) := by
          rw [Finset.prod_mul_distrib]

/-- Goldberg's symmetric partner matrix `B = (b_{ij})` from Goldberg (1956):
`b_{ii} = a_{ii}` on the diagonal and `b_{ij} = -√(a_{ij} a_{ji})` off the diagonal. -/
@[expose, nolint defsWithUnderscore] noncomputable def symmPartner (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then A i i else -Real.sqrt (A i j * A j i)

omit [Fintype ι] in
/-- Diagonal entries of `symmPartner A` equal those of `A`. -/
lemma symmPartner_diag (A : Matrix ι ι ℝ) (i : ι) :
    symmPartner A i i = A i i := by
  simp [symmPartner]

omit [Fintype ι] in
/-- Off-diagonal entries of `symmPartner A` are `-√(a_{ij} a_{ji})`. -/
lemma symmPartner_offDiag (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    symmPartner A i j = -Real.sqrt (A i j * A j i) := by
  simp [symmPartner, hij]

omit [Fintype ι] in
/-- Goldberg (1956): the constructed matrix `B = symmPartner A` is real symmetric. -/
theorem symmPartner_isSymm (A : Matrix ι ι ℝ) : (symmPartner A).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; simp [symmPartner]
  · have h' : j ≠ i := Ne.symm h
    simp [symmPartner, h, h', mul_comm]

omit [Fintype ι] in
/-- Since `symmPartner A` is a real symmetric matrix, it is Hermitian. -/
theorem symmPartner_isHermitian (A : Matrix ι ι ℝ) : (symmPartner A).IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose] using congrFun (congrFun (symmPartner_isSymm A) i) j

omit [Fintype ι] in
/-- Off-diagonal entries of `symmPartner A` are nonpositive. -/
lemma symmPartner_nonpos_offDiag (A : Matrix ι ι ℝ) : HasNonposOffDiag (symmPartner A) := by
  intro i j hij
  rw [symmPartner_offDiag A hij]
  linarith [Real.sqrt_nonneg (A i j * A j i)]

end Definitions

section CycleProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In `Fin (k + 2)`, every element is distinct from its cyclic successor `r + 1`. -/
lemma fin_ne_add_one {k : ℕ} (r : Fin (k + 2)) : r ≠ r + 1 := by
  intro h
  have h1 : (0 : Fin (k + 2)) = 1 := add_left_cancel (by rw [add_zero]; exact h)
  have h2 := congrArg Fin.val h1
  simp at h2

omit [Fintype ι] [DecidableEq ι] in
/-- For a matrix with nonpositive off-diagonal entries, the negated product along any simple
cycle of length `k + 2` is nonnegative. -/
lemma prod_neg_cycle_nonneg {A : Matrix ι ι ℝ} (h2 : HasNonposOffDiag A)
    {k : ℕ} {c : Fin (k + 2) → ι} (hc : Function.Injective c) :
    0 ≤ ∏ r : Fin (k + 2), -A (c r) (c (r + 1)) := by
  apply Finset.prod_nonneg
  intro r _
  exact neg_nonneg.mpr (h2 _ _ (hc.ne (fin_ne_add_one r)))

omit [Fintype ι] in
/-- Goldberg (1956): along any simple cycle of length `k + 2`, the product of entries of
`symmPartner A` equals the product of entries of `A`. -/
lemma cycle_prod_symmPartner_eq {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h4 : HasCycleSymmetry A)
    {k : ℕ} {c : Fin (k + 2) → ι} (hc : Function.Injective c) :
    ∏ r : Fin (k + 2), symmPartner A (c r) (c (r + 1)) =
      ∏ r : Fin (k + 2), A (c r) (c (r + 1)) := by
  have hne : ∀ r : Fin (k + 2), c r ≠ c (r + 1) :=
    fun r => hc.ne (fin_ne_add_one r)
  have hprod_nonneg : ∀ r : Fin (k + 2), 0 ≤ A (c r) (c (r + 1)) * A (c (r + 1)) (c r) :=
    fun r => mul_nonneg_of_nonpos_of_nonpos (h2 _ _ (hne r)) (h2 _ _ (hne r).symm)
  have hX_nonneg :
      0 ≤ ∏ r : Fin (k + 2), Real.sqrt (A (c r) (c (r + 1)) * A (c (r + 1)) (c r)) :=
    Finset.prod_nonneg fun r _ => Real.sqrt_nonneg _
  have hY_nonneg : 0 ≤ ∏ r : Fin (k + 2), -A (c r) (c (r + 1)) :=
    prod_neg_cycle_nonneg h2 hc
  have hsq :
      (∏ r : Fin (k + 2), Real.sqrt (A (c r) (c (r + 1)) * A (c (r + 1)) (c r))) ^ 2 =
        (∏ r : Fin (k + 2), -A (c r) (c (r + 1))) ^ 2 := by
    calc
      (∏ r : Fin (k + 2), Real.sqrt (A (c r) (c (r + 1)) * A (c (r + 1)) (c r))) ^ 2
          = ∏ r : Fin (k + 2), (Real.sqrt (A (c r) (c (r + 1)) * A (c (r + 1)) (c r))) ^ 2 := by
            rw [Finset.prod_pow]
      _ = ∏ r : Fin (k + 2), (A (c r) (c (r + 1)) * A (c (r + 1)) (c r)) := by
            refine Finset.prod_congr rfl fun r _ => Real.sq_sqrt (hprod_nonneg r)
      _ = (∏ r : Fin (k + 2), A (c r) (c (r + 1))) * (∏ r : Fin (k + 2), A (c (r + 1)) (c r)) := by
            rw [Finset.prod_mul_distrib]
      _ = (∏ r : Fin (k + 2), A (c r) (c (r + 1))) * (∏ r : Fin (k + 2), A (c r) (c (r + 1))) := by
            rw [← h4 (k + 1) c]
      _ = (∏ r : Fin (k + 2), A (c r) (c (r + 1))) ^ 2 := by
            rw [sq]
      _ = ∏ r : Fin (k + 2), (A (c r) (c (r + 1))) ^ 2 := by
            rw [Finset.prod_pow]
      _ = ∏ r : Fin (k + 2), (-A (c r) (c (r + 1))) ^ 2 := by
            refine Finset.prod_congr rfl fun r _ => by ring
      _ = (∏ r : Fin (k + 2), -A (c r) (c (r + 1))) ^ 2 := by
            rw [← Finset.prod_pow]
  have hXY :
      ∏ r : Fin (k + 2), Real.sqrt (A (c r) (c (r + 1)) * A (c (r + 1)) (c r)) =
        ∏ r : Fin (k + 2), -A (c r) (c (r + 1)) := by
    nlinarith
  calc
    ∏ r : Fin (k + 2), symmPartner A (c r) (c (r + 1))
        = ∏ r : Fin (k + 2), (-1 : ℝ) * Real.sqrt (A (c r) (c (r + 1)) * A (c (r + 1)) (c r)) := by
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [symmPartner_offDiag A (hne r)]
          ring
    _ = (∏ _r : Fin (k + 2), (-1 : ℝ)) *
          ∏ r : Fin (k + 2), Real.sqrt (A (c r) (c (r + 1)) * A (c (r + 1)) (c r)) := by
          rw [Finset.prod_mul_distrib]
    _ = (∏ _r : Fin (k + 2), (-1 : ℝ)) * ∏ r : Fin (k + 2), -A (c r) (c (r + 1)) := by
          rw [hXY]
    _ = ∏ r : Fin (k + 2), (-1 : ℝ) * (-A (c r) (c (r + 1))) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ r : Fin (k + 2), A (c r) (c (r + 1)) := by
          refine Finset.prod_congr rfl fun r _ => by ring

/-- Any nontrivial cycle permutation `σ` can be parametrized by an injective map
`c : Fin (k + 2) → ι` onto `σ.support` satisfying `σ (c r) = c (r + 1)`. -/
lemma isCycle_exists_fin_param {σ : Equiv.Perm ι} (hσ : σ.IsCycle) :
    ∃ (k : ℕ) (c : Fin (k + 2) → ι),
      Function.Injective c ∧
      (∀ x : ι, x ∈ σ.support ↔ ∃ r : Fin (k + 2), c r = x) ∧
      (∀ r : Fin (k + 2), σ (c r) = c (r + 1)) := by
  have h2 : 2 ≤ σ.support.card := hσ.two_le_card_support
  have hord : orderOf σ = σ.support.card := hσ.orderOf
  obtain ⟨x₀, hx₀, hsame⟩ := hσ
  set k : ℕ := σ.support.card - 2
  have hk : k + 2 = orderOf σ := by omega
  let c : Fin (k + 2) → ι := fun r => (σ ^ r.val) x₀
  have hpow_k : σ ^ (k + 2) = 1 := by
    rw [hk, pow_orderOf_eq_one]
  have hsucc : ∀ r : Fin (k + 2), σ (c r) = c (r + 1) := by
    intro r
    change σ ((σ ^ r.val) x₀) = (σ ^ (r + 1).val) x₀
    have hstep : σ ((σ ^ r.val) x₀) = (σ ^ (r.val + 1)) x₀ := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hstep]
    have h1 : (1 : Fin (k + 2)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : r.val + 1 < k + 2
    · have hr1 : (r + 1).val = r.val + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
      rw [hr1]
    · have heq : r.val + 1 = k + 2 := by omega
      have hr1 : (r + 1).val = 0 := by
        rw [Fin.val_add, h1, heq, Nat.mod_self]
      rw [hr1, pow_zero, heq, hpow_k]
  have hinj : Function.Injective c := by
    have hpow_eq : ∀ d < orderOf σ, (σ ^ d) x₀ = x₀ → d = 0 := by
      intro d hd hdx
      have h1 : σ ^ d = 1 := by
        ext y
        simp only [Equiv.Perm.coe_one, id_eq]
        by_cases hy : σ y = y
        · clear hd hdx
          induction d with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih]
            exact hy
        · obtain ⟨i, rfl⟩ := hsame hy
          have hcomm : (σ ^ (d : ℤ)) * (σ ^ i) = (σ ^ i) * (σ ^ (d : ℤ)) := by
            rw [← _root_.zpow_add, ← _root_.zpow_add, add_comm]
          calc (σ ^ d) ((σ ^ i) x₀)
              = ((σ ^ (d : ℤ)) * (σ ^ i)) x₀ := by rw [zpow_natCast, Equiv.Perm.mul_apply]
            _ = ((σ ^ i) * (σ ^ (d : ℤ))) x₀ := by rw [hcomm]
            _ = (σ ^ i) ((σ ^ d) x₀) := by rw [Equiv.Perm.mul_apply, zpow_natCast]
            _ = (σ ^ i) x₀ := by rw [hdx]
      exact Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one h1) hd
    intro r s hrs
    dsimp only [c] at hrs
    apply Fin.ext
    rcases le_total r.val s.val with hle | hle
    · have hdx : (σ ^ (s.val - r.val)) x₀ = x₀ := by
        apply (σ ^ r.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
        exact hrs.symm
      have hd0 := hpow_eq (s.val - r.val) (by omega) hdx
      omega
    · have hdx : (σ ^ (r.val - s.val)) x₀ = x₀ := by
        apply (σ ^ s.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
        exact hrs
      have hd0 := hpow_eq (r.val - s.val) (by omega) hdx
      omega
  refine ⟨k, c, hinj, ?_, hsucc⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ := hsame (Equiv.Perm.mem_support.mp hx)
    have hpos : (0 : ℤ) < (k + 2 : ℕ) := by omega
    have hmod_nonneg : 0 ≤ i % ((k + 2 : ℕ) : ℤ) := Int.emod_nonneg i (by omega)
    have hmod_lt : i % ((k + 2 : ℕ) : ℤ) < ((k + 2 : ℕ) : ℤ) := Int.emod_lt_of_pos i hpos
    set m : ℕ := (i % ((k + 2 : ℕ) : ℤ)).toNat
    have hm_cast : (m : ℤ) = i % ((k + 2 : ℕ) : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hm_lt : m < k + 2 := by omega
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    dsimp only [c]
    have hi : i = ((k + 2 : ℕ) : ℤ) * (i / ((k + 2 : ℕ) : ℤ)) + (m : ℤ) := by
      rw [hm_cast, Int.mul_ediv_add_emod]
    have hpow_eq_i : σ ^ i = σ ^ m := by
      rw [hi, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, hpow_k, _root_.one_zpow, one_mul,
        zpow_natCast]
    rw [hpow_eq_i]
  · rintro ⟨r, rfl⟩
    rw [Equiv.Perm.mem_support, hsucc]
    intro h
    exact fin_ne_add_one r (hinj h.symm)

/-- For any single cycle `σ`, the product over `σ.support` of `symmPartner A x (σ x)` equals
the corresponding product for `A`. -/
lemma cycle_support_prod_symmPartner_eq {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h4 : HasCycleSymmetry A)
    {σ : Equiv.Perm ι} (hσ : σ.IsCycle) :
    ∏ x ∈ σ.support, symmPartner A x (σ x) = ∏ x ∈ σ.support, A x (σ x) := by
  obtain ⟨k, c, hc, hsupp, hstep⟩ := isCycle_exists_fin_param hσ
  have hprod : ∀ M : Matrix ι ι ℝ,
      ∏ x ∈ σ.support, M x (σ x) = ∏ r : Fin (k + 2), M (c r) (c (r + 1)) := by
    intro M
    symm
    refine Finset.prod_bij (fun r _ => c r) ?_ ?_ ?_ ?_
    · intro r _
      exact (hsupp (c r)).mpr ⟨r, rfl⟩
    · intro r₁ _ r₂ _ h
      exact hc h
    · intro x hx
      obtain ⟨r, hr⟩ := (hsupp x).mp hx
      exact ⟨r, Finset.mem_univ r, hr⟩
    · intro r _
      rw [hstep r]
  rw [hprod (symmPartner A), hprod A]
  exact cycle_prod_symmPartner_eq h2 h4 hc

/-- Partitioning `σ.support` into the disjoint supports of the cycle factors of `σ`. -/
lemma prod_support_eq_prod_cycleFactors {α : Type*} [CommMonoid α]
    (σ : Equiv.Perm ι) (f : ι → ι → α) :
    ∏ x ∈ σ.support, f x (σ x) =
      ∏ c ∈ σ.cycleFactorsFinset, ∏ x ∈ c.support, f x (c x) := by
  have hsupp : σ.support = σ.cycleFactorsFinset.biUnion Equiv.Perm.support := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · intro hx
      refine ⟨σ.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx, ?_⟩
      rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
      exact Equiv.Perm.mem_support.mp hx
    · rintro ⟨c, hc, hx⟩
      have h := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx
      rw [Equiv.Perm.mem_support] at hx ⊢
      simpa [h] using hx
  have hdisj : (σ.cycleFactorsFinset : Set (Equiv.Perm ι)).PairwiseDisjoint Equiv.Perm.support := by
    intro c₁ hc₁ c₂ hc₂ hne
    have hd := σ.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      (hd x).elim (Equiv.Perm.mem_support.mp hx₁) (Equiv.Perm.mem_support.mp hx₂)
  rw [hsupp, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun c hc => ?_
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]

/-- Goldberg (1956): for every permutation `σ`, the Leibniz term `∏ i, b_{i, σ i}` equals
`∏ i, a_{i, σ i}`. -/
theorem perm_prod_symmPartner_eq {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h4 : HasCycleSymmetry A) (σ : Equiv.Perm ι) :
    ∏ i : ι, symmPartner A i (σ i) = ∏ i : ι, A i (σ i) := by
  rw [← Finset.prod_mul_prod_compl σ.support (fun i => symmPartner A i (σ i)),
    ← Finset.prod_mul_prod_compl σ.support (fun i => A i (σ i))]
  congr 1
  · rw [prod_support_eq_prod_cycleFactors σ (symmPartner A),
      prod_support_eq_prod_cycleFactors σ A]
    refine Finset.prod_congr rfl fun c hc => ?_
    exact cycle_support_prod_symmPartner_eq h2 h4
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hσi : σ i = i := by
      simpa [Finset.mem_compl, Equiv.Perm.mem_support] using hi
    rw [hσi, symmPartner_diag]

/-- Under properties (2) and (4), `symmPartner A` and `A` have the same determinant. -/
theorem det_symmPartner_eq_det {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h4 : HasCycleSymmetry A) :
    (symmPartner A).det = A.det := by
  rw [← Matrix.det_transpose (symmPartner A), ← Matrix.det_transpose A]
  simp only [Matrix.det_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [perm_prod_symmPartner_eq h2 h4 σ]

omit [Fintype ι] [DecidableEq ι] in
/-- Principal submatrices inherit property (2) (nonpositive off-diagonal entries). -/
lemma submatrix_hasNonposOffDiag {κ : Type*}
    {A : Matrix ι ι ℝ} (h2 : HasNonposOffDiag A)
    {f : κ → ι} (hf : Function.Injective f) :
    HasNonposOffDiag (A.submatrix f f) := by
  intro i j hij
  exact h2 (f i) (f j) (fun h => hij (hf h))

omit [Fintype ι] [DecidableEq ι] in
/-- Principal submatrices inherit property (4) (cyclic product symmetry). -/
lemma submatrix_hasCycleSymmetry {κ : Type*}
    {A : Matrix ι ι ℝ} (h4 : HasCycleSymmetry A) (f : κ → ι) :
    HasCycleSymmetry (A.submatrix f f) := by
  intro k c
  exact h4 k (f ∘ c)

omit [Fintype ι] in
/-- Taking a principal submatrix commutes with forming `symmPartner`. -/
lemma symmPartner_submatrix {κ : Type*} [DecidableEq κ]
    (A : Matrix ι ι ℝ) {f : κ → ι} (hf : Function.Injective f) :
    (symmPartner A).submatrix f f = symmPartner (A.submatrix f f) := by
  ext i j
  simp [symmPartner, hf.eq_iff]

omit [Fintype ι] in
/-- Goldberg (1956), Main Identity `|A(s₁, ..., sₘ)| = |B(s₁, ..., sₘ)|`:
under properties (2) and (4), every principal minor of `symmPartner A` equals the corresponding
principal minor of `A`. -/
theorem principal_minors_eq {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h4 : HasCycleSymmetry A) (s : Finset ι) :
    ((symmPartner A).submatrix (Subtype.val : s → ι) Subtype.val).det =
      (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  rw [symmPartner_submatrix A Subtype.val_injective]
  exact det_symmPartner_eq_det
    (submatrix_hasNonposOffDiag h2 Subtype.val_injective)
    (submatrix_hasCycleSymmetry h4 Subtype.val)

omit [Fintype ι] in
/-- Indexed form of Goldberg's principal minor identity for any injection `f : Fin m → ι`. -/
theorem principal_minor_fin_eq {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h4 : HasCycleSymmetry A)
    {m : ℕ} {f : Fin m → ι} (hf : Function.Injective f) :
    ((symmPartner A).submatrix f f).det = (A.submatrix f f).det := by
  rw [symmPartner_submatrix A hf]
  exact det_symmPartner_eq_det
    (submatrix_hasNonposOffDiag h2 hf)
    (submatrix_hasCycleSymmetry h4 f)

end CycleProducts

section CharpolyFromPrincipalMinors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]

/-- Multilinearity expansion of `det (P + Q)` as a sum over row-subsets `s : Finset ι` of the
determinants formed by choosing rows of `P` on `s` and rows of `Q` off `s`. -/
lemma det_add_eq_sum_piecewise (P Q : Matrix ι ι R) :
    (P + Q).det = ∑ s : Finset ι, (Matrix.of (s.piecewise P.row Q.row)).det := by
  have h : ∀ (t : Finset ι) (M : Matrix ι ι R),
      (Matrix.of (t.piecewise (P + Q).row M.row)).det =
        ∑ s ∈ t.powerset, (Matrix.of (s.piecewise P.row (t.piecewise Q.row M.row))).det := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro M
      simp
    | @insert a t ha ih =>
      intro M
      have hupd : Matrix.of ((insert a t).piecewise (P + Q).row M.row) =
          (Matrix.of (t.piecewise (P + Q).row M.row)).updateRow a (P.row a + Q.row a) := by
        ext i j
        by_cases hi : i = a
        · subst hi
          simp [Finset.piecewise, Matrix.row]
        · simp [Finset.piecewise, hi]
      rw [hupd, Matrix.det_updateRow_add]
      have hP : (Matrix.of (t.piecewise (P + Q).row M.row)).updateRow a (P.row a) =
          Matrix.of (t.piecewise (P + Q).row (M.updateRow a (P.row a)).row) := by
        ext i j
        by_cases hi : i = a
        · subst hi
          simp [Finset.piecewise, ha, Matrix.row]
        · simp [Finset.piecewise, hi, Matrix.row]
      have hQ : (Matrix.of (t.piecewise (P + Q).row M.row)).updateRow a (Q.row a) =
          Matrix.of (t.piecewise (P + Q).row (M.updateRow a (Q.row a)).row) := by
        ext i j
        by_cases hi : i = a
        · subst hi
          simp [Finset.piecewise, ha, Matrix.row]
        · simp [Finset.piecewise, hi, Matrix.row]
      rw [hP, hQ, ih, ih, Finset.powerset_insert]
      have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rcases Finset.mem_image.mp hs2 with ⟨s', _, rfl⟩
        exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a s'))
      rw [Finset.sum_union hdisj, Finset.sum_image]
      · rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun s hs => ?_
          congr 1
          ext i j
          by_cases hi : i = a
          · have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
            simp [hi, Finset.piecewise, ha, has, Matrix.row]
          · simp [Finset.piecewise, hi, Matrix.row]
        · refine Finset.sum_congr rfl fun s hs => ?_
          congr 1
          ext i j
          by_cases hi : i = a
          · have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
            simp [hi, Finset.piecewise, ha, has, Matrix.row]
          · simp [Finset.piecewise, hi, Matrix.row]
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 : a ∉ s₁ := fun h => ha (Finset.mem_powerset.mp hs₁ h)
        have h2 : a ∉ s₂ := fun h => ha (Finset.mem_powerset.mp hs₂ h)
        have := congrArg (fun s => s.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  have huniv := h Finset.univ Q
  have h1 : Matrix.of (Finset.univ.piecewise (P + Q).row Q.row) = P + Q := by
    ext i j
    simp
  rw [h1] at huniv
  simpa [Finset.powerset_univ] using huniv

/-- Factoring a scalar `c` out of the rows outside `s` in a piecewise matrix with `c • 1`. -/
lemma det_piecewise_smul_one (M : Matrix ι ι R) (c : R) (s : Finset ι) :
    (Matrix.of (s.piecewise M.row (c • (1 : Matrix ι ι R)).row)).det =
      c ^ (Fintype.card ι - s.card) *
        (M.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  have h_eq : Matrix.of (s.piecewise M.row (c • (1 : Matrix ι ι R)).row) =
      Matrix.diagonal (fun i => if i ∈ s then (1 : R) else c) *
        Matrix.of (s.piecewise M.row (1 : Matrix ι ι R).row) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul]
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [h_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_piecewise_one_eq_submatrix_det]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hfilt : Finset.univ.filter (fun i => i ∉ s) = sᶜ := by
    ext i
    simp
  rw [hfilt, Finset.card_compl]

/-- Expansion of the characteristic polynomial of a matrix in terms of its principal minors:
`M.charpoly = ∑ s, (-1)^|s| * C (det M|_s) * X^(|ι| - |s|)`. -/
theorem charpoly_eq_sum_principal_minors (M : Matrix ι ι R) :
    M.charpoly =
      ∑ s : Finset ι,
        (-1 : R[X]) ^ s.card *
          Polynomial.C (M.submatrix (Subtype.val : s → ι) Subtype.val).det *
          Polynomial.X ^ (Fintype.card ι - s.card) := by
  have hchar : M.charmatrix = (-M.map Polynomial.C)
      + (Polynomial.X : R[X]) • (1 : Matrix ι ι R[X]) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.charmatrix_apply_eq, sub_eq_neg_add]
    · simp [Matrix.charmatrix_apply_ne, h]
  rw [Matrix.charpoly, hchar, det_add_eq_sum_piecewise]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [det_piecewise_smul_one]
  have hsub : ((-M.map Polynomial.C).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det =
      (-1 : R[X]) ^ s.card * Polynomial.C (M.submatrix (Subtype.val : s → ι) (Subtype.val : s
          → ι)).det := by
    have h1 : (-M.map Polynomial.C).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) =
        -((M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).map Polynomial.C) := by
      ext i j
      simp
    rw [h1, Matrix.det_neg, Fintype.card_coe, RingHom.map_det]
    rfl
  rw [hsub]
  ring

/-- Goldberg (1956): two matrices with identical principal minors have the same characteristic
polynomial. -/
theorem charpoly_eq_of_principal_minors_eq {A B : Matrix ι ι R}
    (h : ∀ s : Finset ι,
      (A.submatrix (Subtype.val : s → ι) Subtype.val).det =
        (B.submatrix (Subtype.val : s → ι) Subtype.val).det) :
    A.charpoly = B.charpoly := by
  rw [charpoly_eq_sum_principal_minors A, charpoly_eq_sum_principal_minors B]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h s]

/-- Goldberg (1956): under properties (2) and (4), `symmPartner A` and `A` have the same
characteristic polynomial. -/
theorem charpoly_symmPartner_eq {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h4 : HasCycleSymmetry A) :
    (symmPartner A).charpoly = A.charpoly :=
  charpoly_eq_of_principal_minors_eq (principal_minors_eq h2 h4)

end CharpolyFromPrincipalMinors

section RealRootsAndGershgorin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under properties (2) and (4), `A.charpoly` factors completely into linear factors over `ℝ`
given by the eigenvalues of `symmPartner A`. -/
lemma charpoly_eq_prod_linear_real {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h4 : HasCycleSymmetry A) :
    A.charpoly =
      ∏ i : ι, (Polynomial.X - Polynomial.C ((symmPartner_isHermitian A).eigenvalues i)) := by
  rw [← charpoly_symmPartner_eq h2 h4]
  exact (symmPartner_isHermitian A).charpoly_eq

/-- Goldberg (1956), First Main Result: every complex characteristic root of a real matrix
satisfying properties (2) and (4) is real. -/
theorem charpoly_complex_root_isReal {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h4 : HasCycleSymmetry A)
    {z : ℂ} (hz : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) :
    z.im = 0 := by
  rw [charpoly_eq_prod_linear_real h2 h4, Polynomial.IsRoot.def, Polynomial.map_prod,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, -, hi⟩ := hz
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  rw [hi]
  simp

/-- Equivalently, every complex eigenvalue of the complexification of `A` is real. -/
theorem complex_eigenvalue_isReal {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h4 : HasCycleSymmetry A)
    {z : ℂ} (hz : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) z) :
    z.im = 0 := by
  have h1 : (Matrix.toLin' (A.map (algebraMap ℝ ℂ))).charpoly =
      (A.map (algebraMap ℝ ℂ)).charpoly := by simp
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, h1, Matrix.charpoly_map] at hz
  exact charpoly_complex_root_isReal h2 h4 hz

/-- Column-sum Gershgorin circle bound for real characteristic roots:
every real root `r` of `A.charpoly` satisfies `|r - a_{jj}| ≤ ∑_{i ≠ j} |a_{ij}|` for some `j`.
(Goldberg 1956, citing Gershgorin [4] and Brauer [5].) -/
lemma gershgorin_col_bound (A : Matrix ι ι ℝ) {r : ℝ} (hr : A.charpoly.IsRoot r) :
    ∃ j : ι, |r - A j j| ≤ ∑ i ∈ Finset.univ.erase j, |A i j| := by
  have hT : Module.End.HasEigenvalue (Matrix.toLin' Aᵀ) r := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    simpa [Matrix.charpoly_transpose] using hr
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball hT
  refine ⟨j, ?_⟩
  simpa [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs] using hj

/-- Under properties (2) and (3), the sum of absolute values of off-diagonal entries in
column `j` equals the diagonal entry `a_{jj}`. -/
lemma sum_abs_offDiag_eq_diag {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h3 : HasZeroColSum A) (j : ι) :
    ∑ i ∈ Finset.univ.erase j, |A i j| = A j j := by
  have h1 : ∑ i ∈ Finset.univ.erase j, |A i j| = ∑ i ∈ Finset.univ.erase j, -A i j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact abs_of_nonpos (h2 i j (Finset.mem_erase.mp hi).1)
  have hsum : A j j + ∑ i ∈ Finset.univ.erase j, A i j = 0 :=
    (Finset.add_sum_erase Finset.univ (fun i => A i j) (Finset.mem_univ j)).trans (h3 j)
  rw [h1, Finset.sum_neg_distrib]
  linarith

/-- Under properties (2) and (3), every real characteristic root `r` of `A` satisfies
`0 ≤ r ≤ 2 a_{jj}` for some `j`. -/
lemma real_root_in_diag_interval {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h3 : HasZeroColSum A)
    {r : ℝ} (hr : A.charpoly.IsRoot r) :
    0 ≤ r ∧ ∃ j : ι, r ≤ 2 * A j j := by
  obtain ⟨j, hj⟩ := gershgorin_col_bound A hr
  rw [sum_abs_offDiag_eq_diag h2 h3 j, abs_le] at hj
  exact ⟨by linarith, j, by linarith⟩

/-- Under properties (2) and (3) on a nonempty index type, every real characteristic root
of `A` lies between `0` and twice the maximum diagonal element. -/
theorem real_root_bounds [Nonempty ι] {A : Matrix ι ι ℝ}
    (h2 : HasNonposOffDiag A) (h3 : HasZeroColSum A)
    {r : ℝ} (hr : A.charpoly.IsRoot r) :
    0 ≤ r ∧ r ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun i => A i i) := by
  obtain ⟨hr0, j, hj⟩ := real_root_in_diag_interval h2 h3 hr
  refine ⟨hr0, hj.trans ?_⟩
  have hle : A j j ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => A i i) :=
    Finset.le_sup' (fun i => A i i) (Finset.mem_univ j)
  linarith

/-- Goldberg (1956), Main Theorem (Conjecture of Hoffman and Axilrod):
for any nonempty real matrix `A` satisfying properties (1)–(4), every complex characteristic root
`z` of `A` is real (`z.im = 0`) and lies between `0` and twice the maximum diagonal element of
`A`. -/
theorem hoffman_axilrod_conjecture [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : IsHoffmanAxilrodMatrix A)
    {z : ℂ} (hz : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) :
    z.im = 0 ∧
      0 ≤ z.re ∧
      z.re ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun i => A i i) := by
  have him : z.im = 0 :=
    charpoly_complex_root_isReal hA.nonpos_offDiag hA.cycle_symm hz
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hroot : A.charpoly.IsRoot z.re := by
    rw [Polynomial.IsRoot] at hz ⊢
    have h1 : Polynomial.aeval (algebraMap ℝ ℂ z.re) A.charpoly = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      change (A.charpoly.map (algebraMap ℝ ℂ)).eval (z.re : ℂ) = 0
      rwa [← hz_eq]
    rw [Polynomial.aeval_algebraMap_apply] at h1
    exact (map_eq_zero_iff (algebraMap ℝ ℂ) (RingHom.injective _)).mp h1
  exact ⟨him, real_root_bounds hA.nonpos_offDiag hA.zero_col_sum hroot⟩

end RealRootsAndGershgorin

section NonVacuity

/-- Concrete `3 × 3` asymmetric matrix satisfying Hoffman–Axilrod–Goldberg properties (1)–(4)
with all off-diagonal entries nonzero. -/
@[expose, nolint defsWithUnderscore] def exampleAsymm3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 6 | 0, 1 => -1 | 0, 2 => -1
    | 1, 0 => -2 | 1, 1 => 3 | 1, 2 => -1
    | 2, 0 => -4 | 2, 1 => -2 | 2, 2 => 2

/-- Non-vacuity witness: `exampleAsymm3` satisfies all four properties of
`IsHoffmanAxilrodMatrix` while failing to be symmetric. -/
theorem nonvacuity_asymmetric_3x3 :
    IsHoffmanAxilrodMatrix exampleAsymm3 ∧ ¬ exampleAsymm3.IsSymm := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [exampleAsymm3]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [exampleAsymm3]
  · intro j
    fin_cases j <;> simp [exampleAsymm3, Fin.sum_univ_three] <;> norm_num
  · refine hasCycleSymmetry_of_detailed_balance (![1, 2, 4] : Fin 3 → ℝ) ?_ ?_
    · intro i
      fin_cases i <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [exampleAsymm3] <;> norm_num
  · intro h
    have h01 : exampleAsymm3 1 0 = exampleAsymm3 0 1 := congrFun (congrFun h 0) 1
    norm_num [exampleAsymm3] at h01

/-- Non-collapse witness for `symmPartner`: off-diagonal entries of `symmPartner exampleAsymm3`
do not collapse to zero (`b_{01} = -√2 ≠ 0`). -/
theorem symmPartner_exampleAsymm3_nonzero :
    symmPartner exampleAsymm3 0 1 = -Real.sqrt 2 ∧ symmPartner exampleAsymm3 0 1 ≠ 0 := by
  have h01 : symmPartner exampleAsymm3 0 1 = -Real.sqrt 2 := by
    rw [symmPartner_offDiag exampleAsymm3 (by decide)]
    norm_num [exampleAsymm3]
  refine ⟨h01, ?_⟩
  rw [h01]
  simp

/-- Concrete `2 × 2` asymmetric matrix satisfying properties (1)–(4) whose zero pattern is
asymmetric (hence not diagonally similar to any symmetric matrix). -/
@[expose, nolint defsWithUnderscore] def exampleAsymm2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => -1 | 1, 1 => 0

/-- Non-vacuity witness: `exampleAsymm2` satisfies `IsHoffmanAxilrodMatrix`, is not symmetric,
and has asymmetric zero pattern (`a_{01} = 0` while `a_{10} ≠ 0`). -/
theorem nonvacuity_nondiag_similar_2x2 :
    IsHoffmanAxilrodMatrix exampleAsymm2 ∧
      ¬ exampleAsymm2.IsSymm ∧
      exampleAsymm2 0 1 = 0 ∧ exampleAsymm2 1 0 ≠ 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [exampleAsymm2]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [exampleAsymm2]
  · intro j
    fin_cases j <;> simp [exampleAsymm2, Fin.sum_univ_two]
  · rw [hasCycleSymmetry_iff_injective]
    intro k c hc
    rcases k with _ | _ | k
    · rw [Fin.prod_univ_one, Fin.prod_univ_one]
      rfl
    · rw [Fin.prod_univ_two, Fin.prod_univ_two]
      exact mul_comm _ _
    · have hcard := Fintype.card_le_of_injective c hc
      simp only [Fintype.card_fin] at hcard
      omega
  · intro h
    have h01 : exampleAsymm2 1 0 = exampleAsymm2 0 1 := congrFun (congrFun h 0) 1
    norm_num [exampleAsymm2] at h01
  · norm_num [exampleAsymm2]
  · norm_num [exampleAsymm2]

/-- Non-vacuity witness for characteristic-root theorems: `exampleAsymm2` has the nonzero
characteristic root `1` in `ℂ`, so `hoffman_axilrod_conjecture` applies non-vacuously. -/
theorem exampleAsymm2_root_one :
    (exampleAsymm2.charpoly.map (algebraMap ℝ ℂ)).IsRoot (1 : ℂ) := by
  have hchar : exampleAsymm2.charpoly = Polynomial.X ^ 2 - Polynomial.X := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [exampleAsymm2, Matrix.charmatrix]
    ring
  rw [hchar]
  simp

end NonVacuity

end Papers.goldberg_real_characteristic_roots_1956
