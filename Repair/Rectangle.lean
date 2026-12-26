module
public import Repair.RectangleBounds
public import Repair.Packing

/-!
# Rectangular repair over an arbitrary field

The independent arrays are chosen on a single common domain. Closing each
array cyclically and acting by the identity on a complement gives invertible
outputs even if the original operators are singular.
-/

@[expose] public section
noncomputable section
namespace RankRepair

open Module LinearMap
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Disjoint rectangular arrays with an explicit codimension estimate. -/
theorem rectangle_packing (a b : ℕ) (A B : Module.End F V) (ν : ℕ)
    (hν : ∀ c : RectIndex a b → F, c ≠ 0 →
      finrank F (LinearMap.ker (∑ i, c i • rectWord (a+1) (b+1) A B i)) ≤ ν) :
    ∃ (k : ℕ) (v : Fin k → rectDomain (a+1) (b+1) A B),
      LinearIndependent F (rectVectors v) ∧
      finrank F V < k * ((a+1)*(b+1)) +
        (ν + (a+1)*(b+1)*finrank F (LinearMap.range (A*B-B*A)) + (a+1)*(b+1)) := by
  obtain ⟨k, v, hi, hc⟩ := packing (rectRestricted (a+1) (b+1) A B)
    (⊥ : Submodule F V) _ (rect_restricted_rank _ _ A B ν hν)
  refine ⟨k, v, LinearIndependent.of_comp (⊥ : Submodule F V).mkQ hi, ?_⟩
  simpa [add_assoc] using hc

/-- The bound uses the rectangle area in place of the larger triangular count.
It is stated after multiplying by the shorter side to avoid rounding. -/
theorem rectangle_repair (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (A B : Module.End F V) (ν : ℕ)
    (hν : ∀ c : Fin a × Fin b → F, c ≠ 0 →
      finrank F (LinearMap.ker (∑ i, c i • rectWord a b A B i)) ≤ ν) :
    ∃ A' B' : Module.End F V, Commute A' B' ∧ IsUnit A' ∧ IsUnit B' ∧
      max (finrank F (LinearMap.range (A - A'))) (finrank F (LinearMap.range (B - B'))) *
        min a b < (ν + a*b*finrank F (LinearMap.range (A*B-B*A)) + a*b) *
        min a b + finrank F V := by
  obtain _ | a := a
  · omega
  obtain _ | b := b
  · omega
  obtain ⟨k,v,hi,he⟩ := rectangle_packing a b A B ν hν
  obtain ⟨A', B', hc, _, _, hx, hy, h⟩ := rect_repair_arrays (cyclicRect F a b) v hi _ he
  exact ⟨A', B', hc, hx (cyclicRect_X_unit F a b), hy (cyclicRect_Y_unit F a b), h⟩

end RankRepair
