/-
Copyright (c) 2026 David Ganz. All rights reserved.
-/
module
public import Repair.Compression

@[expose] public section
noncomputable section
namespace RankRepair.Projection

open Module LinearMap

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

variable [FiniteDimensional F V]

theorem unit_restrict (A : Module.End F V) (W : Submodule F V)
    (h : ∀ x ∈ W, A x ∈ W) (hi : Set.InjOn A (W : Set V)) :
    IsUnit (A.restrict h) := by
  apply (LinearMap.isUnit_iff_ker_eq_bot _).mpr
  apply LinearMap.ker_eq_bot.mpr
  intro x y he
  exact Subtype.ext (hi x.property y.property (congrArg Subtype.val he))

theorem restriction_error (A : Module.End F V) (W : Submodule F V)
    (h : ∀ x ∈ W, A x ∈ W) : localErr A W.subtype (A.restrict h) = 0 := by
  have hx : A.comp W.subtype = W.subtype.comp (A.restrict h) := by
    apply LinearMap.ext
    intro x
    rfl
  unfold localErr
  rw [hx,sub_self]
  simp

/-- Glue a point model to any repair on the remainder. The point model
is obtained by restriction, so it contributes no change on its own space. -/
theorem point_glue (A B E : Module.End F V) (he : E*E=E) (p q : Bool)
    {l : ℕ} (hA : rk (br E A) ≤ l) (hB : rk (br E B) ≤ l)
    (W : Submodule F V) (hW : W ≤ LinearMap.range E)
    (ha : ∀ x ∈ W, A x ∈ W) (hb : ∀ x ∈ W, B x ∈ W)
    (hc : ∀ x ∈ W, A (B x) = B (A x))
    (hp : p = true → Set.InjOn A (W : Set V)) (hq : q = true → Set.InjOn B (W : Set V))
    (A' B' : Module.End F (ker E)) (hc' : Commute A' B')
    (hX' : p = true → IsUnit A') (hY' : q = true → IsUnit B') :
    ∃ U V' : Module.End F V, Commute U V' ∧ (p = true → IsUnit U) ∧ (q = true → IsUnit V') ∧
      max (rk (A-U)) (rk (B-V')) ≤ (rk E - finrank F W) +
        max (rk (compress E he A-A')) (rk (compress E he B-B')) + l := by
  have hcomm : Commute (A.restrict ha) (B.restrict hb) := by
    show A.restrict ha * B.restrict hb = B.restrict hb * A.restrict ha
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hc x x.property)
  have hr : LinearMap.range W.subtype ≤ LinearMap.range E := by
    rw [Submodule.range_subtype]
    exact hW
  obtain ⟨U,V',hUV,hu,hv,h⟩ := glue A B E he p q hA hB W.subtype W.subtype_injective hr
    _ _ hcomm (fun h => unit_restrict A W ha (hp h)) (fun h => unit_restrict B W hb (hq h))
    A' B' hc' hX' hY'
  rw [restriction_error,restriction_error,max_self,add_zero] at h
  exact ⟨U,V',hUV,hu,hv,h⟩

open Polynomial

/-- Point separation as a recursion step, with the rank of the removed
summand, the compressed defect and the two global costs all explicit. -/
theorem point_step (A B : Module.End F V) (f g : F[X])
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    {d : ℕ} (hf' : f.natDegree ≤ d) (hg' : g.natDegree ≤ d)
    {α : ℝ} (ha : 0 < α) (p q : Bool) :
    ∃ (E : Module.End F V) (he : E*E=E),
      finrank F (ker (aeval A f) ⊓ ker (aeval B g) : Submodule F V) ≤ rk E ∧
      ∃ l : ℕ, (l : ℝ) ≤ 8 * (α * finrank F V +
          ((2*d*J α+2).choose 2 : ℝ) * rk (br A B)) ∧
      defect (compress E he A) (compress E he B) p q ≤ defect A B p q + 4*l ∧
      ∀ A' B' : Module.End F (ker E), Commute A' B' →
        (p = true → IsUnit A') → (q = true → IsUnit B') →
        ∃ U V' : Module.End F V, Commute U V' ∧
          (p = true → IsUnit U) ∧ (q = true → IsUnit V') ∧
          max (rk (A-U)) (rk (B-V')) ≤ (d * J α)^2 * defect A B p q +
            max (rk (compress E he A-A')) (rk (compress E he B-B')) + l := by
  obtain ⟨E,W,he,hd,hl,hW,hA,hB,hc,hp,hq,hsize⟩ :=
    point_separation A B f g hf hg hf' hg' ha p q
  let l := max (rk (br E A)) (rk (br E B))
  have h₁ : rk (br E A) ≤ l := le_max_left _ _
  have h₂ : rk (br E B) ≤ l := le_max_right _ _
  refine ⟨E,he,hd,l,?_,compression_bound A B E he p q h₁ h₂,?_⟩
  · unfold l
    rw [Nat.cast_max]
    exact max_le (hl A (Or.inl rfl)) (hl B (Or.inr rfl))
  intro A' B' hc' hX' hY'
  obtain ⟨U,V',huv,hu,hv,hcost⟩ := point_glue A B E he p q h₁ h₂
    W hW hA hB hc hp hq A' B' hc' hX' hY'
  refine ⟨U,V',huv,hu,hv,?_⟩
  unfold defect
  omega

end RankRepair.Projection

