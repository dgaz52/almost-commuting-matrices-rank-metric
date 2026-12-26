module

public import Repair.Curve

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

variable {ι : Type} [Fintype ι] [FiniteDimensional F V]

/-- The joint kernel bound on all nonzero coefficient vectors gives the rank
condition for selection, with the loss for restricting the source paid once. -/
theorem curve_stage_rank (P : End F V) (Z : Submodule F V) (A : ι → End F V)
    (k l z : ℕ) (hz : finrank F V ≤ finrank F Z + z)
    (hker : ∀ c : ι → F, c ≠ 0 →
      finrank F (ker P ⊓ ker (∑ a, c a • A a) : Submodule F V) ≤ l)
    (T : ι → (ker (P ^ (k+1)) ⊓ Z : Submodule F V) →ₗ[F] chainBottom P k)
    (hT : ∀ a x, (T a x).val = A a ((P ^ k) x.val))
    (c : ι → F) (hc : c ≠ 0) :
    finrank F (chainBottom P k) ≤ finrank F (range (∑ a, c a • T a)) + (l+z) := by
  let S := ker (P ^ (k+1)) ⊓ Z
  let Q := ∑ a, c a • A a
  let B := ∑ a, c a • T a
  have heq : (Q.comp (P ^ k)).domRestrict S = (chainBottom P k).subtype.comp B := by
    ext x
    simp only [B, Q, domRestrict_apply, comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, Submodule.subtype_apply, hT]
  have h := chainBottom_combination P Q k Z
  rw [← range_domRestrict, heq, range_comp] at h
  have hr := Submodule.finrank_map_le (chainBottom P k).subtype (range B)
  have hq : finrank F (ker P ⊓ ker Q : Submodule F V) ≤ l := hker c hc
  change _ ≤ finrank F (range B) + (l+z)
  omega

omit [FiniteDimensional F V] [Fintype ι] in
theorem curve_step_merge {γ δ : Type} (C : Submodule F V)
    (b : γ × ι → C) (w : δ × ι → C)
    (hb : LinearIndependent F b)
    (hw : LinearIndependent F ((Submodule.span F (Set.range b)).mkQ ∘ w)) :
    LinearIndependent F
      (fun i : (γ ⊕ δ) × ι =>
        (Sum.elim b w (Equiv.sumProdDistrib γ δ ι i)).val) := by
  let H := Submodule.span F (Set.range b)
  let f (i : γ × ι) : H := ⟨b i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hf : LinearIndependent F f := LinearIndependent.of_comp H.subtype hb
  have h : LinearIndependent F (Sum.elim b w) :=
    LinearIndependent.sumElim_of_quotient hf w hw
  exact (h.comp _ (Equiv.sumProdDistrib γ δ ι).injective).map' C.subtype C.ker_subtype

omit [FiniteDimensional F V] [Fintype ι] in
theorem curve_height_step {γ : Type} [Fintype γ] (height : γ → ℕ)
    (k m : ℕ) (h : ∀ i, k < height i) :
    (∑ i : γ ⊕ Fin m, (Sum.elim height (fun _ => k+1) i - k)) =
    (∑ i, (height i - (k+1))) + Fintype.card γ + m := by
  rw [Fintype.sum_sum_type]
  have h' : ∀ i, height i - k = (height i - (k+1)) + 1 := by
    intro i
    have := h i
    omega
  simp [h', Finset.sum_add_distrib]

end RankRepair
