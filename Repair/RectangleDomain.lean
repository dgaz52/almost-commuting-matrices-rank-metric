module
public import Mathlib

/-!
# A common domain for rectangular arrays

Only the commutators tested inside a single rectangle are needed. This gives
a loss of at most the area times the commutator rank.
-/

@[expose] public section
noncomputable section
namespace RankRepair

open Module LinearMap

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable (a b : ℕ) (A B : Module.End F V)

/-- Ordered words indexed by the rectangle. -/
def rectWord (i : Fin a × Fin b) : Module.End F V :=
  A ^ i.1.val * B ^ i.2.val

/-- All commutator tests have their values in the same small image space. -/
def rectTests : V →ₗ[F] (Fin a × Fin b → LinearMap.range (A * B - B * A)) :=
  LinearMap.pi fun i => (A * B - B * A).rangeRestrict.comp (rectWord a b A B i)

/-- The common subspace of admissible generators. -/
def rectDomain : Submodule F V := LinearMap.ker (rectTests a b A B)

theorem rect_reorder (v : rectDomain a b A B)
    (i j : ℕ) (hi : i < a) (hj : j < b) :
    B ((A ^ i) ((B ^ j) v.val)) = (A ^ i) ((B ^ (j + 1)) v.val) := by
  induction i with
  | zero => simp [pow_succ']
  | succ i ih =>
    have he : (rectTests a b A B) v.val = 0 := v.property
    have hz := congrArg Subtype.val (congrFun he (⟨i, by omega⟩, ⟨j, hj⟩))
    change (A * B - B * A) ((A ^ i) ((B ^ j) v.val)) = 0 at hz
    rw [LinearMap.sub_apply, sub_eq_zero] at hz
    simp only [mul_apply_eq_comp] at hz
    rw [pow_succ' A, mul_apply_eq_comp, mul_apply_eq_comp, ← hz, ih (by omega)]

variable [FiniteDimensional F V]

theorem rect_domain_loss :
    finrank F V ≤ finrank F (rectDomain a b A B) +
      a * b * finrank F (LinearMap.range (A * B - B * A)) := by
  let T := rectTests a b A B
  have h := Submodule.finrank_le (LinearMap.range T)
  simp [Module.finrank_pi_fintype] at h
  change finrank F V ≤ finrank F (LinearMap.ker T) + _
  have := T.finrank_range_add_finrank_ker
  omega

/-- Restriction cannot enlarge the dimension of a kernel. -/
theorem rect_ker_restrict {U : Submodule F V} (f : Module.End F V) :
    finrank F (LinearMap.ker (f.comp U.subtype)) ≤ finrank F (LinearMap.ker f) := by
  let S := LinearMap.ker (f.comp U.subtype)
  let g : S →ₗ[F] LinearMap.ker f :=
    (U.subtype.comp S.subtype).codRestrict _ fun x => x.property
  exact LinearMap.finrank_le_finrank_of_injective (f := g)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : LinearMap.ker f => y.val) h)))

def rectRestricted (i : Fin a × Fin b) : rectDomain a b A B →ₗ[F] V :=
  (rectWord a b A B i).comp (rectDomain a b A B).subtype

/-- A common nullity bound on the ordered words gives the packing hypothesis. -/
theorem rect_restricted_rank (ν : ℕ)
    (hν : ∀ c : Fin a × Fin b → F, c ≠ 0 →
      finrank F (LinearMap.ker (∑ i, c i • rectWord a b A B i)) ≤ ν)
    (c : Fin a × Fin b → F) (hc : c ≠ 0) :
    finrank F V ≤ finrank F (LinearMap.range (∑ i, c i • rectRestricted a b A B i)) +
      (ν + a * b * finrank F (LinearMap.range (A * B - B * A))) := by
  let T : Module.End F V := ∑ i, c i • rectWord a b A B i
  have he : (∑ i, c i • rectRestricted a b A B i) =
      T.comp (rectDomain a b A B).subtype := by
    ext x
    simp [rectRestricted, T, LinearMap.sum_apply]
  rw [he]
  have h₁ := rect_domain_loss a b A B
  have h₂ := (rect_ker_restrict (U := rectDomain a b A B) T).trans (hν c hc)
  have h₃ := (T.comp (rectDomain a b A B).subtype).finrank_range_add_finrank_ker
  omega

end RankRepair
