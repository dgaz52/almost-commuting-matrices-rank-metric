module

public import Mathlib

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

variable {ι M : Type} [Fintype ι] [AddCommGroup M] [Module F M] {L : ℕ}

/-- A comparison on initial segments of unequal lengths in one basis. -/
theorem curve_partial_rows (b : Basis (Fin L × ι) F M)
    (f : M →ₗ[F] V) (cost : ι → ℕ)
    (h : ∀ i (a : Fin L), a.val + cost i < L → f (b (a,i)) = 0) :
    finrank F (range f) ≤ ∑ i, cost i := by
  classical
  let _ := Module.Finite.of_basis b
  let I := Σ i, Fin (L - cost i)
  let j : I → Fin L × ι := fun x => (⟨x.2.val, by have := x.2.isLt; omega⟩, x.1)
  have hj : Function.Injective j := by
    rintro ⟨i,a⟩ ⟨t,c⟩ he
    obtain rfl : i = t := congrArg Prod.snd he
    have hh : a = c := Fin.ext (congrArg (fun z => z.1.val) he)
    rw [hh]
  have hs : Submodule.span F (Set.range (b ∘ j)) ≤ ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,a⟩,rfl⟩
    exact h i _ (by dsimp [j]; omega)
  have hsmall := Submodule.finrank_mono hs
  rw [finrank_span_eq_card (b.linearIndependent.comp j hj)] at hsmall
  change Fintype.card (Σ i, Fin (L - cost i)) ≤ _ at hsmall
  simp only [Fintype.card_sigma, Fintype.card_fin] at hsmall
  have hdim := finrank_range_add_finrank_ker f
  rw [finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin] at hdim
  have htotal : L * Fintype.card ι ≤ (∑ i, (L - cost i)) + ∑ i, cost i := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : ι, L := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by omega)
  omega

variable {R : Type} [CommRing R] [Algebra F R] [Module R M] [IsScalarTower F R M]

/-- Construct the commuting companion operator directly on a free module over a
finite coefficient algebra. A separate unit in each row permits a nonmonic leading
coefficient, with the loss paid for its degree rather than that of its inverse. -/
theorem curve_close (X Y : End F V) (φ : M →ₗ[F] V)
    (x : R) (b : Basis (Fin L) F R) (hb : ∀ a, b a = x ^ a.val)
    (e : Basis ι R M) (h : ι → Rˣ) (t : ι → M) (cost : ι → ℕ)
    (hx : IsUnit x)
    (hX : ∀ i (a : Fin L), a.val + 1 < L →
      X (φ (x ^ a.val • e i)) = φ (x ^ (a.val + 1) • e i))
    (hY : ∀ i (a : Fin L), a.val + cost i < L →
      Y (φ (x ^ a.val • (h i • e i))) = φ (x ^ a.val • t i)) :
    ∃ X' Y' : End F M, Commute X' Y' ∧ IsUnit X' ∧
      (Submodule.span R (Set.range t) = ⊤ → IsUnit Y') ∧
      finrank F (range (X.comp φ - φ.comp X')) ≤ Fintype.card ι ∧
      finrank F (range (Y.comp φ - φ.comp Y')) ≤ ∑ i, cost i := by
  let D : End R M := (e.unitsSMul h).constr R t
  let T : End F M := (x • (LinearMap.id : End R M)).restrictScalars F
  let _ := Module.Finite.of_basis (b.smulTower e)
  refine ⟨T, D.restrictScalars F, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    exact (map_smul D x v).symm
  · rw [LinearMap.isUnit_iff_range_eq_top, range_eq_top]
    intro w
    obtain ⟨u,rfl⟩ := hx
    exact ⟨u⁻¹ • w, smul_inv_smul u w⟩
  · intro hs
    have hr : range D = ⊤ := by
      apply top_unique
      rw [← hs]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨_, Basis.constr_basis (e.unitsSMul h) R t i⟩
    rw [LinearMap.isUnit_iff_range_eq_top, range_eq_top]
    have surj : Function.Surjective D := range_eq_top.mp hr
    exact surj
  · have hr := curve_partial_rows (b.smulTower e) (X.comp φ - φ.comp T) (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hr
    apply hr
    intro i a ha
    rw [LinearMap.sub_apply, sub_eq_zero, comp_apply, comp_apply, Basis.smulTower_apply]
    change X (φ (b a • e i)) = φ (x • b a • e i)
    rw [hb, hX i a ha, pow_succ', mul_smul]
  · apply curve_partial_rows (b.smulTower (e.unitsSMul h)) _ cost
    intro i a ha
    rw [LinearMap.sub_apply, sub_eq_zero, comp_apply, comp_apply, Basis.smulTower_apply]
    change Y (φ (b a • (e.unitsSMul h) i)) = φ (D (b a • (e.unitsSMul h) i))
    rw [hb, map_smul D, show D ((e.unitsSMul h) i) = t i from Basis.constr_basis _ _ _ _,
      Basis.unitsSMul_apply, hY i a ha]

end RankRepair
