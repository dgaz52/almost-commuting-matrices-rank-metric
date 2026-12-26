module
public import Repair.RectangleClosure

/-!
# Numerical bounds for a rectangular repair

We clear the denominator in every error estimate. The strict inequality
comes from the stopping criterion in the packing argument.
-/

@[expose] public section
noncomputable section
namespace RankRepair

open Module LinearMap

theorem rect_area_le_choose (a b : ℕ) : a * b ≤ Nat.choose (a+b) 2 := by
  obtain _ | a := a
  · simp
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_succ, show Nat.succ 1 = 2 from rfl]
    omega

theorem rect_boundary (a b k N : ℕ) (h : k * (a * b) ≤ N) :
    max (k * b) (k * a) * min a b ≤ N := by
  rw [Nat.mul_max_mul_left, Nat.mul_assoc]
  rcases le_total a b with hab | hba
  · rwa [max_eq_left hab, min_eq_left hab, mul_comm b a]
  · rwa [max_eq_right hba, min_eq_right hba]

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {a b k : ℕ} {A B : Module.End F V}

theorem rect_repair_arrays (R : RectModel F a b)
    (v : Fin k → rectDomain (a+1) (b+1) A B)
    (hi : LinearIndependent F (rectVectors v))
    (l : ℕ) (h : finrank F V < k * ((a+1)*(b+1)) + l) :
    ∃ A' B' : Module.End F V, Commute A' B' ∧
      A'.comp (rectMap v) = (rectMap v).comp (rectCopies k R.X) ∧
      B'.comp (rectMap v) = (rectMap v).comp (rectCopies k R.Y) ∧
      (IsUnit R.X → IsUnit A') ∧ (IsUnit R.Y → IsUnit B') ∧
      max (finrank F (LinearMap.range (A - A'))) (finrank F (LinearMap.range (B - B'))) *
        min (a+1) (b+1) < l * min (a+1) (b+1) + finrank F V := by
  have hinj : Function.Injective (rectMap v) := hi.fintypeLinearCombination_injective
  obtain ⟨A', B', hc, ha, hb, ux, uy, hx, hy⟩ :=
    rect_extend (rectMap v) hinj _ _ (rectCopies_commute R.comm) A B
  refine ⟨A', B', hc, ha, hb, fun h => ux (rectCopies_unit h),
    fun h => uy (rectCopies_unit h), ?_⟩
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, RectIndex, Fintype.card_prod, Fintype.card_fin] at hdim hx hy
  have h₁ := rect_cost_x R v
  have h₂ := rect_cost_y R v
  have h₃ := rect_boundary _ _ _ _ hdim
  have hm : max (finrank F (LinearMap.range (A - A'))) (finrank F (LinearMap.range (B - B'))) <
      l + max (k * (b+1)) (k * (a+1)) := by omega
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (by positivity : 0 < min (a+1) (b+1)))
  rw [Nat.add_mul]
  exact Nat.add_le_add_left h₃ _

end RankRepair
