module
public import Repair.Steps

/-!
# Exchange of the two coordinates

Exchanging the operators exchanges their invertibility flags. The projection
and its complementary space are unchanged.
-/

@[expose] public section
namespace RankRepair
open Module Projection

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {A B : Module.End F V} {p q : Bool} {ε γ β δ τ t : ℝ} {d : ℕ}

omit [FiniteDimensional F V] in
theorem Good.symm (h : Good ε t A B p q) : Good ε t B A q p := by
  obtain ⟨S,T,hc,hs,ht,hr⟩ := h
  exact ⟨T,S,hc.symm,ht,hs,by rwa [max_comm]⟩

theorem SmallPair.symm (h : SmallPair δ t A B p q) : SmallPair δ t B A q p := by
  unfold SmallPair defect at *
  rwa [br_flip B A, add_right_comm]

omit [FiniteDimensional F V] in
theorem Regular.symm (h : Regular d τ t A B) : Regular d τ t B A := by
  intro f g hf hg hf' hg'
  rw [inf_comm]
  exact h g f hg hf hg' hf'

theorem Step.symm (h : Step ε γ β t A B p q) : Step ε γ β t B A q p := by
  obtain ⟨E,he,hd,hs,hg⟩ := h
  exact ⟨E,he,hd,hs.symm,fun k => (hg k.symm).symm⟩

end RankRepair
