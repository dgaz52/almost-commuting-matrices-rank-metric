module
public import Mathlib

/-!
# Ordered evaluation of plane polynomials

The inner variable acts on the left. The outer variable acts first on
vectors. This evaluation is additive without any commutation assumption.
-/

@[expose] public section
noncomputable section
namespace RankRepair
open Polynomial Module
open scoped Polynomial.Bivariate

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable (A B : Module.End F V)

def ordered (p : F[X][Y]) : Module.End F V :=
  p.eval₂ (aeval A).toRingHom B

@[simp] theorem ordered_zero : ordered A B 0 = 0 := by simp [ordered]
@[simp] theorem ordered_one : ordered A B 1 = 1 := by simp [ordered]

theorem ordered_add (p q : F[X][Y]) :
    ordered A B (p + q) = ordered A B p + ordered A B q := by simp [ordered]

theorem ordered_sub (p q : F[X][Y]) :
    ordered A B (p - q) = ordered A B p - ordered A B q := by
  rw [eq_sub_iff_add_eq, ← ordered_add, sub_add_cancel]

@[simp] theorem ordered_C (f : F[X]) : ordered A B (C f) = aeval A f := by
  simp [ordered]

@[simp] theorem ordered_map_C (f : F[X]) : ordered A B (f.map C) = aeval B f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [ordered_add, hp, hq]
  | monomial i c => simp [ordered, Polynomial.map_monomial]

@[simp] theorem ordered_monomial (j : ℕ) (f : F[X]) :
    ordered A B (monomial j f) = aeval A f * B ^ j := by
  simp [ordered]

theorem ordered_mm (i j : ℕ) (c : F) :
    ordered A B (monomial j (monomial i c)) = c • (A ^ i * B ^ j) := by
  rw [ordered_monomial, aeval_monomial, mul_assoc, Algebra.smul_def]

theorem ordered_sum {I : Type} (s : Finset I) (f : I → F[X][Y]) :
    ordered A B (∑ i ∈ s, f i) = ∑ i ∈ s, ordered A B (f i) :=
  map_sum (eval₂AddMonoidHom (aeval A).toRingHom B) f s

theorem ordered_eq_sum (p : F[X][Y]) :
    ordered A B p = ∑ j ∈ Finset.range (p.natDegree + 1), aeval A (p.coeff j) * B ^ j := by
  conv_lhs => rw [p.as_sum_range]
  simp only [ordered_sum, ordered_monomial]

theorem swap_coeff_coeff (p : F[X][Y]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n r =>
      rw [Bivariate.swap_monomial_monomial, coeff_monomial_apply, coeff_monomial_apply]
      split_ifs <;> simp_all

theorem coeff_natDegree_le_swap (p : F[X][Y]) (j : ℕ) :
    (p.coeff j).natDegree ≤ (Bivariate.swap p).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [← swap_coeff_coeff, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

variable {L d : ℕ}

def rectPoly (c : Fin L × Fin d → F) : F[X][Y] :=
  ∑ i, monomial i.2.val (monomial i.1.val (c i))

theorem rectPoly_add (c e : Fin L × Fin d → F) :
    rectPoly (c+e) = rectPoly c + rectPoly e := by
  simp [rectPoly, Finset.sum_add_distrib]

theorem rectPoly_smul (r : F) (c : Fin L × Fin d → F) :
    rectPoly (r • c) = r • rectPoly c := by
  simp [rectPoly, Finset.smul_sum, Polynomial.smul_monomial]

theorem rectPoly_coeff (c : Fin L × Fin d → F) (i : Fin L) (j : Fin d) :
    ((rectPoly c).coeff j.val).coeff i.val = c (i,j) := by
  rw [rectPoly, finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single (i,j)]
  · simp
  · rintro ⟨k,l⟩ _ h
    by_cases e : l.val = j.val
    · have hn : k.val ≠ i.val := fun hh => h (Prod.ext (Fin.ext hh) (Fin.ext e))
      simp [e, hn]
    · simp [e]
  · simp

theorem rectPoly_ne_zero (c : Fin L × Fin d → F) (hc : c ≠ 0) : rectPoly c ≠ 0 := by
  intro h
  apply hc
  funext ⟨i,j⟩
  simpa [h] using (rectPoly_coeff c i j).symm

theorem rectPoly_natDegree (c : Fin L × Fin d → F) (hc : c ≠ 0) :
    (rectPoly c).natDegree < d := by
  by_contra! he
  apply leadingCoeff_ne_zero.mpr (rectPoly_ne_zero c hc)
  rw [leadingCoeff, rectPoly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  exact coeff_monomial_of_ne _ (ne_of_gt (i.2.isLt.trans_le he))

theorem swap_rectPoly_natDegree (c : Fin L × Fin d → F) (hc : c ≠ 0) :
    (Bivariate.swap (rectPoly c)).natDegree < L := by
  by_contra! he
  apply leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr
    (rectPoly_ne_zero c hc))
  rw [leadingCoeff]
  ext j
  rw [swap_coeff_coeff, coeff_zero, rectPoly, finsetSum_coeff, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial_apply]
  split
  · exact coeff_monomial_of_ne _ (ne_of_gt (i.1.isLt.trans_le he))
  · simp

theorem ordered_rectPoly (c : Fin L × Fin d → F) :
    ordered A B (rectPoly c) = ∑ i, c i • (A ^ i.1.val * B ^ i.2.val) := by
  simp only [rectPoly, ordered_sum, ordered_mm]

theorem rect_poly (c : Fin L × Fin d → F) (hc : c ≠ 0) :
    ∃ p : F[X][Y], p ≠ 0 ∧ p.natDegree < d ∧ (Bivariate.swap p).natDegree < L ∧
      ordered A B p = ∑ i, c i • (A ^ i.1.val * B ^ i.2.val) :=
  ⟨rectPoly c, rectPoly_ne_zero c hc, rectPoly_natDegree c hc,
    swap_rectPoly_natDegree c hc, ordered_rectPoly A B c⟩

end RankRepair
