module

public import Repair.CurveStep

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

variable {ι γ : Type} [Fintype ι] [Fintype γ]

abbrev CurveIndices (height : γ → ℕ) (ι : Type) :=
  Σ i : γ × ι, Fin (height i.1)

/-- Read each tower from the bottom. The last level in the index has exponent zero. -/
def curveCells (P : End F V) (A : ι → End F V) (height : γ → ℕ) (v : γ → V)
    (i : CurveIndices height ι) : V :=
  A i.1.2 ((P ^ (height i.1.1 - 1 - i.2.val)) (v i.1.1))

theorem curve_array_lift (P : End F V) (Z : Submodule F V) (A : ι → End F V)
    (J loss : ℕ) (height : γ → ℕ) (v : γ → V)
    (hmove : ∀ (x : V), x ∈ Z → ∀ a k, k ≤ J →
      (P ^ k) (A a x) = A a ((P ^ k) x))
    (hv : ∀ i, 0 < height i ∧ height i ≤ J ∧ v i ∈ Z ∧ (P ^ height i) (v i) = 0)
    (hb : LinearIndependent F (fun i : γ × ι => A i.2 ((P ^ (height i.1 - 1)) (v i.1))))
    (hsize : finrank F (ker (P ^ J)) ≤ (∑ i, height i) * Fintype.card ι + loss) :
    LinearIndependent F (curveCells P A height v) ∧
      Submodule.span F (Set.range (curveCells P A height v)) ≤ ker (P ^ J) ∧
      finrank F (ker (P ^ J)) ≤
        finrank F (Submodule.span F (Set.range (curveCells P A height v))) + loss := by
  refine joint_chain_estimate P (fun i : γ × ι => height i.1)
    (fun i : γ × ι => A i.2 ((P ^ (height i.1 - 1)) (v i.1)))
    (curveCells P A height v) J loss hb ?_ ?_ (fun i => (hv i.1).2.1) ?_
  · intro i
    obtain ⟨h1,h2,h3,h4⟩ := hv i.1
    rw [← hmove _ h3 _ _ (by omega), ← mul_apply_eq_comp, ← pow_succ',
      Nat.sub_add_cancel h1, hmove _ h3 _ _ h2, h4, map_zero]
  · intro i k
    obtain ⟨h1,h2,h3,h4⟩ := hv i.1
    dsimp only [curveCells]
    rw [← hmove _ h3 _ _ (by omega), ← mul_apply_eq_comp, ← pow_add,
      show k.val + (height i.1 - 1 - k.val) = height i.1 - 1 by omega,
      hmove _ h3 _ _ (by omega)]
  · rw [Fintype.sum_prod_type]
    simpa [Finset.sum_mul, mul_comm (Fintype.card ι)] using hsize

end RankRepair
