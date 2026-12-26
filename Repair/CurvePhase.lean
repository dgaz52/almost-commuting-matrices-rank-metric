module

public import Repair.CurveBudget
public import Repair.CurveUnit
public import Repair.RectangleRank
public import Repair.ProjectionPowers

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

open Polynomial Projection
open scoped Polynomial.Bivariate

private theorem choose_curve_scales {γ θ : ℝ} (hg : 0 < γ) (hθ : 0 < θ) (H : ℕ) :
    ∃ (L : ℕ) (δ : ℝ), 2*H < L ∧ (H : ℝ) ≤ θ*L ∧
      0 < δ ∧ δ ≤ γ ∧ δ ≤ θ ∧
      ((curveCost (J (θ/4)) H L (L+H) : ℕ) : ℝ) * δ ≤ θ ∧
      ((2*J (θ/4)*((H+2)*(H+2)) : ℕ) : ℝ)*δ ≤ θ/2 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max (↑(2*H : ℕ) : ℝ) ((H : ℝ)/θ))
  let a := curveCost (J (θ/4)) H L (L+H)
  let b := 2*J (θ/4)*((H+2)*(H+2))
  let δ := min (min γ θ) (min (θ / ((a : ℝ)+1)) (θ/2 / ((b : ℝ)+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ min γ θ := min_le_left _ _
  have h₂ : δ ≤ min (θ / ((a : ℝ)+1)) (θ/2 / ((b : ℝ)+1)) := min_le_right _ _
  refine ⟨L,δ,?_,?_,hδ,h₁.trans (min_le_left _ _),h₁.trans (min_le_right _ _),?_,?_⟩
  · exact_mod_cast (max_lt_iff.mp hL).1
  · rw [mul_comm]
    exact ((div_lt_iff₀ hθ).mp (max_lt_iff.mp hL).2).le
  · have ha := (le_div_iff₀ (show 0 < (a : ℝ)+1 by positivity)).mp
      (h₂.trans (min_le_left _ _))
    change (a : ℝ)*δ ≤ θ
    linarith
  · have hb := (le_div_iff₀ (show 0 < (b : ℝ)+1 by positivity)).mp
      (h₂.trans (min_le_right _ _))
    change (b : ℝ)*δ ≤ θ/2
    linarith

set_option maxHeartbeats 850000 in
/-- Given a large kernel of an irreducible polynomial of bounded size, a regular
pair can be compressed, locally repaired and glued at the prescribed cost. -/
theorem curve_phase (ε γ β : ℝ) (he : 0 < ε) (hg : 0 < γ) (hb : 0 < β) (H : ℕ) :
    ∃ (τ δ : ℝ) (d : ℕ), 0 < τ ∧ 0 < δ ∧
      ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (A B : End F V) (p q : Bool) (t : ℝ), 0 < t → (finrank F V : ℝ) ≤ t →
        SmallPair δ t A B p q → Regular d τ t A B →
        ∀ f : F[X][Y], Irreducible f → 0 < f.natDegree → rectWeight f ≤ H →
          γ*t ≤ (finrank F (ker (ordered A B f)) : ℝ) → Step ε γ β t A B p q := by
  let θ := min (ε*γ/3) (β/5)
  have hθ : 0 < θ := by unfold θ; positivity
  have hε : 3*θ ≤ ε*γ := by linarith only [show θ ≤ ε*γ/3 from min_le_left _ _]
  have hβ : 5*θ ≤ β := by linarith only [show θ ≤ β/5 from min_le_right _ _]
  obtain ⟨L,δ,hL,hw,hδ,hδγ,hδθ,hcost,hpr⟩ := choose_curve_scales hg hθ H
  let D := L+H
  refine ⟨δ,δ,elimSize D + D,hδ,hδ,?_⟩
  intro F V _ _ _ _ A B p q t ht hn hsmall hreg f hf hd hH hmass
  let K := ⌊δ*t⌋₊
  have hK : (K : ℝ) ≤ δ*t := Nat.floor_le (by positivity)
  have hK' : defect A B p q + 1 ≤ K := Nat.le_floor (by
    rw [Nat.cast_add, Nat.cast_one]
    exact hsmall)
  have hr : rk (br A B) ≤ K := by unfold defect at hK'; omega
  have hr' := (Nat.cast_le (α := ℝ) |>.mpr hr).trans hK
  obtain ⟨j,hj,hj',E,hE,hproj⟩ := power_kernel_split (ordered A B f)
    (show 0 < θ/4 by positivity)
  have hE' : rk E = finrank F (ker (ordered A B f ^ j)) := by unfold rk; rw [hE.1]
  have hγ : γ*t ≤ (rk E : ℝ) := by
    rw [hE']
    exact hmass.trans (Nat.cast_le.mpr (Submodule.finrank_mono (ker_le_pow _ hj)))
  have htest := curve_joint A B f hf L D (by unfold D; omega) (by unfold D; omega) K hreg
  obtain ⟨M, _, _, _, φ, X', Y', hi, hs, hc, hu, hv, hcod, ha, hbw⟩ :=
    curve_repair A B f j H L _ hd hH hL htest
  have hu' (hq : q = true) : IsUnit Y' := by
    apply hv
    apply curve_coeff_ne_zero A B f hf
    have hker : finrank F (ker B) + 1 ≤ K := by
      unfold defect at hK'
      rw [hq, show flagLoss B true = finrank F (ker B) from rfl] at hK'
      omega
    have hc' := (Nat.cast_le (α := ℝ) |>.mpr hker).trans
      (hK.trans ((mul_le_mul_of_nonneg_right hδγ ht.le).trans hmass))
    exact (Nat.cast_le (α := ℝ) |>.mp hc')
  have hsmall' : SmallPair θ t A B p q :=
    le_trans hsmall (mul_le_mul_of_nonneg_right hδθ ht.le)
  refine curve_glue A B E hE.2 p q φ X' Y' hi (hs.trans hE.1.ge) hc hu hu'
    he ht hε hβ hsmall' hγ ?_ ?_ ?_
  · obtain ⟨hA,hB⟩ := ordered_comm_rank A B f (H+2) (by omega)
    rw [Nat.cast_max]
    apply max_le
    · refine (hproj A).trans (curve_projection_estimate ht hθ hn hr' ?_ hpr)
      rw [br_flip]
      exact hA
    · refine (hproj B).trans (curve_projection_estimate ht hθ hn hr' ?_ hpr)
      rw [br_flip]
      exact hB
  · rw [hE']
    apply le_trans _ (curve_scale ht hK hcost)
    apply Nat.cast_le.mpr
    refine (Nat.sub_le_iff_le_add'.mpr hcod).trans
      (curve_count_le hj' ?_ hr (by omega))
    unfold rectWeight at hH
    omega
  · have hm : (finrank F M : ℝ) ≤ t :=
      (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective (f := φ) hi)).trans hn
    rw [Nat.cast_max]
    exact max_le (curve_local_estimate hθ (by omega) hw hm ha)
      (curve_local_estimate hθ (by omega) hw hm hbw)

end RankRepair
