module
public import Repair.Recursion
public import Repair.RectangleFree
public import Repair.CurvePhase
public import Repair.Symmetry
public import Repair.MatrixTransfer

/-! Two finite inductions give a bound independent of the field and dimension.
The outer induction counts curve steps. Inside each phase, point steps have
their own scale, fixed before the field is chosen. -/
@[expose] public section
namespace RankRepair
open Module LinearMap Projection

theorem uniform_repair (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (A B : End F V) (p q : Bool) (t : ℝ), 0 < t → (finrank F V : ℝ) ≤ t →
        SmallPair δ t A B p q → Good ε t A B p q := by
  obtain ⟨γ,δ,H,hg,hδ,hfree⟩ := free_phase ε he
  have go (k : ℕ) : Bound ε (k*γ) := by
    induction k with
    | zero =>
      refine ⟨1,one_pos,?_⟩
      intro F V _ _ _ _ A B p q t ht _ hd _
      exact good_zero he ht (by simpa using hd)
    | succ k ih =>
      obtain ⟨β,hβ,hprev⟩ := ih
      obtain ⟨τ,δ',d,hτ,hδ',hcurve⟩ := curve_phase ε γ β he hg hβ H
      apply handle_points he hτ d _ (lt_min hδ hδ')
      intro F V _ _ _ _ A B p q t ht hn hd hs hr
      have hf := hs.mono ht (min_le_left _ _)
      have hc := hs.mono ht (min_le_right _ _)
      have hcomm : (rk (br A B) : ℝ) + 1 ≤ δ*t := by
        have ha : rk (br A B) ≤ defect A B p q := by unfold defect; omega
        exact le_trans (add_le_add_left (Nat.cast_le.mpr ha) 1) hf
      rcases hfree F V A B t ht hn hcomm with ⟨X,Y,hXY,hX,hY,hcost⟩ | ⟨f,hf₁,hf₂,hf₃,hlarge⟩
      · exact ⟨X,Y,hXY,fun _ => hX,fun _ => hY,
          hcost.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) he.le)⟩
      have step : Step ε γ β t A B p q := by
        rcases hlarge with h|h
        · exact hcurve F V A B p q t ht hn hc hr f hf₁ hf₂ hf₃ h
        · exact (hcurve F V B A q p t ht hn hc.symm hr.symm f hf₁ hf₂ hf₃ h).symm
      rw [Nat.cast_succ,add_mul,one_mul] at hd
      exact step_use step hn hd fun W _ _ _ X Y hw hw' _ => hprev F W X Y p q t ht hw hw'
  obtain ⟨k,hk⟩ := exists_nat_gt (1/γ)
  obtain ⟨δ₀,h₀,h⟩ := go k
  refine ⟨δ₀,h₀,?_⟩
  intro F V _ _ _ _ A B p q t ht hn
  have ht' := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hg).mp hk).le ht.le
  rw [one_mul] at ht'
  exact h F V A B p q t ht hn (hn.trans ht')
end RankRepair
