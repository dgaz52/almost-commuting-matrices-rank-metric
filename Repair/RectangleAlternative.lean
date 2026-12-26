module
public import Repair.Rectangle
public import Repair.RectangleFactor

/-!
# The free phase of the repair algorithm

For a given error budget either cyclic arrays repair the pair, or a bounded
irreducible polynomial has a large kernel in one of the two orientations.
-/

@[expose] public section
noncomputable section
namespace RankRepair
open Module Polynomial LinearMap
open scoped Polynomial.Bivariate

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable (A B : Module.End F V)

omit [FiniteDimensional F V] in
/-- A polynomial independent of Y can be reoriented without changing its evaluation. -/
theorem rect_orient (p : F[X][Y]) (hp : Irreducible p) :
    ∃ q : F[X][Y], Irreducible q ∧ 0 < q.natDegree ∧ rectWeight q = rectWeight p ∧
      (ordered A B q = ordered A B p ∨ ordered B A q = ordered A B p) := by
  by_cases h : 0 < p.natDegree
  · exact ⟨p,hp,h,rfl,Or.inl rfl⟩
  have h₀ : p.natDegree = 0 := by omega
  have he := rectWeight_pos hp.ne_zero hp.not_isUnit
  unfold rectWeight at he
  refine ⟨Bivariate.swap p, (MulEquiv.irreducible_iff Bivariate.swap.toMulEquiv).mpr hp,
    by omega, by simp [rectWeight, Bivariate.swap_swap_apply, add_comm], Or.inr ?_⟩
  rw [eq_C_of_natDegree_eq_zero h₀, Bivariate.swap_C, ordered_map_C, ordered_C]

theorem rectangle_alternative (L m : ℕ) (hL : 0 < L) :
    (∃ S T : Module.End F V, Commute S T ∧ IsUnit S ∧ IsUnit T ∧
      max (finrank F (LinearMap.range (A-S))) (finrank F (LinearMap.range (B-T))) * L <
        (2*L*(m + (2*L)*(2*L)*finrank F (LinearMap.range (A*B-B*A))) +
          L*L*finrank F (LinearMap.range (A*B-B*A)) + L*L) * L + finrank F V) ∨
    ∃ p : F[X][Y], Irreducible p ∧ 0 < p.natDegree ∧ rectWeight p ≤ 2*L ∧
      (m < finrank F (ker (ordered A B p)) ∨ m < finrank F (ker (ordered B A p))) := by
  by_cases h : ∀ p : F[X][Y], Irreducible p → rectWeight p < 2*L →
      finrank F (ker (ordered A B p)) ≤ m
  · left
    let ν := 2*L*(m + (2*L)*(2*L)*finrank F (LinearMap.range (A*B-B*A)))
    suffices hν : ∀ c : Fin L × Fin L → F, c ≠ 0 →
        finrank F (ker (∑ i, c i • rectWord L L A B i)) ≤ ν by
      simpa only [min_self] using rectangle_repair L L hL hL A B ν hν
    intro c hc
    obtain ⟨p,hp,hd,hs,he⟩ := rect_poly A B c hc
    have hw : rectWeight p < 2*L := by unfold rectWeight; omega
    unfold rectWord
    rw [← he]
    exact (ordered_bounded A B m (2*L) h p hp hw).trans (Nat.mul_le_mul_right _ hw.le)
  · right
    push Not at h
    obtain ⟨p,hp,hw,hg⟩ := h
    obtain ⟨q,hq,hd,he,hor⟩ := rect_orient A B p hp
    refine ⟨q,hq,hd,he.le.trans hw.le,?_⟩
    rcases hor with e | e
    · exact Or.inl (by rwa [e])
    · exact Or.inr (by rwa [e])

end RankRepair
