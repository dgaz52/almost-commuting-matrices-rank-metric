module
public import Repair.RectangleRank

/-!
# Detection of a large irreducible kernel

The weight is additive for nonzero products, so the number of losses in
a factorization is bounded by the sum of the two partial degrees.
-/

@[expose] public section
noncomputable section
namespace RankRepair

open Module Polynomial LinearMap
open scoped Polynomial.Bivariate

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

theorem rectWeight_mul {p q : F[X][Y]} (hp : p ≠ 0) (hq : q ≠ 0) :
    rectWeight (p*q) = rectWeight p + rectWeight q := by
  unfold rectWeight
  rw [map_mul, natDegree_mul hp hq,
    natDegree_mul ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hp)
      ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hq)]
  omega

theorem rectWeight_pos {p : F[X][Y]} (hp : p ≠ 0) (hu : ¬ IsUnit p) :
    0 < rectWeight p := by
  by_contra! he
  have he' := coeff_natDegree_le_swap p 0
  unfold rectWeight at he
  have h₀ := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
  have h₁ := eq_C_of_natDegree_eq_zero (show (p.coeff 0).natDegree = 0 by omega)
  have h₂ : (p.coeff 0).coeff 0 ≠ 0 := by
    intro h
    apply hp
    rw [h₀, h₁, h, map_zero, map_zero]
  exact hu (by rw [h₀, h₁]; exact ((isUnit_iff_ne_zero.mpr h₂).map C).map C)

variable (A B : Module.End F V)

theorem ordered_unit_ker (p : F[X][Y]) (h : IsUnit p) :
    LinearMap.ker (ordered A B p) = ⊥ := by
  obtain ⟨r,hr,rfl⟩ := Polynomial.isUnit_iff.mp h
  rw [ordered_C, LinearMap.ker_eq_bot]
  obtain ⟨u, hu⟩ := hr.map (aeval A)
  rw [← hu]
  intro x y hxy
  have h := congrArg (fun z => (↑u⁻¹ : Module.End F V) z) hxy
  change ((↑u⁻¹ : Module.End F V) * ↑u) x = ((↑u⁻¹ : Module.End F V) * ↑u) y at h
  simpa using h

variable [FiniteDimensional F V]

theorem ordered_null_mul (p q : F[X][Y]) (N : ℕ) (h : rectWeight p + rectWeight q < N) :
    finrank F (ker (ordered A B (p*q))) ≤
      finrank F (ker (ordered A B p)) + finrank F (ker (ordered A B q)) +
      N*N*finrank F (LinearMap.range (A*B-B*A)) := by
  have he := rect_null_change (ordered A B (p*q)) (ordered A B p * ordered A B q)
  apply he.trans
  apply Nat.add_le_add (rect_null_mul _ _)
  exact rect_rank_on A B _ _ N (fun v => (ordered_mul_on A B v p q h).symm)

theorem ordered_factor_bound (m N : ℕ)
    (h : ∀ p : F[X][Y], Irreducible p → rectWeight p < N →
      finrank F (ker (ordered A B p)) ≤ m)
    (p : F[X][Y]) (hp : p ≠ 0) (hu : ¬ IsUnit p) (hw : rectWeight p < N) :
    finrank F (ker (ordered A B p)) + N*N*finrank F (LinearMap.range (A*B-B*A)) ≤
      rectWeight p * (m + N*N*finrank F (LinearMap.range (A*B-B*A))) := by
  induction p using WellFounded.induction (measure rectWeight).wf with
  | h p ih =>
    by_cases hir : Irreducible p
    · exact (Nat.add_le_add_right (h p hir hw) _).trans
        (Nat.le_mul_of_pos_left _ (rectWeight_pos hp hu))
    obtain ⟨r,s,he,hr,hs⟩ : ∃ r s, p = r*s ∧ ¬ IsUnit r ∧ ¬ IsUnit s := by
      by_contra! hc
      exact hir ⟨hu,fun a b hab => or_iff_not_imp_left.mpr (hc a b hab)⟩
    subst p
    have h₁ : r ≠ 0 := left_ne_zero_of_mul hp
    have h₂ : s ≠ 0 := right_ne_zero_of_mul hp
    have e := rectWeight_mul h₁ h₂
    have pr := rectWeight_pos h₁ hr
    have ps := rectWeight_pos h₂ hs
    have hr' := ih r (show rectWeight r < rectWeight (r*s) by omega) h₁ hr (by omega)
    have hs' := ih s (show rectWeight s < rectWeight (r*s) by omega) h₂ hs (by omega)
    have hm := ordered_null_mul A B r s N (by omega)
    rw [e, Nat.add_mul]
    omega

theorem ordered_bounded (m N : ℕ)
    (h : ∀ p : F[X][Y], Irreducible p → rectWeight p < N →
      finrank F (ker (ordered A B p)) ≤ m)
    (p : F[X][Y]) (hp : p ≠ 0) (hw : rectWeight p < N) :
    finrank F (ker (ordered A B p)) ≤
      rectWeight p * (m + N*N*finrank F (LinearMap.range (A*B-B*A))) := by
  by_cases hu : IsUnit p
  · rw [ordered_unit_ker A B p hu]; simp
  exact (Nat.le_add_right _ _).trans (ordered_factor_bound A B m N h p hp hu hw)

end RankRepair
