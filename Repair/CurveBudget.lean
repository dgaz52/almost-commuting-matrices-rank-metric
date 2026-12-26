module

public import Repair.CurveRepair
public import Repair.CurveGlue

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

open Projection

def curveCost (m H L D : ℕ) :=
  m * (1 + (elimWidth D)^2 + (curveWidth m H L)^2 + L*H)

/-- Bound the total omitted dimension uniformly in the selected power. -/
theorem curve_count_le {j m H L D r K d : ℕ}
    (hj : j ≤ m) (hd : d ≤ H) (hr : r ≤ K) (hk : 1 ≤ K) :
    j * (K + (elimWidth D)^2*r + (curveWidth j H L)^2*r + L*d) ≤
      curveCost m H L D * K := by
  have hw : curveWidth j H L ≤ curveWidth m H L := by
    have := Nat.mul_le_mul_right H hj
    unfold curveWidth
    omega
  unfold curveCost
  rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul]
  exact Nat.mul_le_mul hj (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hr))
      (Nat.mul_le_mul (Nat.pow_le_pow_left hw 2) hr))
    ((Nat.mul_le_mul_left L hd).trans (Nat.le_mul_of_pos_right _ hk)))

theorem curve_scale {K c : ℕ} {δ t θ : ℝ} (ht : 0 < t)
    (hK : (K : ℝ) ≤ δ*t) (hc : (c : ℝ)*δ ≤ θ) :
    ((c*K : ℕ) : ℝ) ≤ θ*t := by
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg c)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc ht.le)

theorem curve_local_estimate {H L err m : ℕ} {t θ : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hw : (H : ℝ) ≤ θ*L) (hd : (m : ℝ) ≤ t) (h : err*L ≤ H*m) :
    (err : ℝ) ≤ θ*t := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < L by exact_mod_cast hL)
  calc
    _ ≤ (H : ℝ)*m := by exact_mod_cast h
    _ ≤ θ*L*t := mul_le_mul hw hd (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

theorem curve_projection_estimate {θ δ t : ℝ} {n r c N m : ℕ}
    (ht : 0 < t) (hθ : 0 < θ) (hn : (n : ℝ) ≤ t)
    (hr : (r : ℝ) ≤ δ*t) (hc : c ≤ N*N*r)
    (hs : ((2*m*(N*N) : ℕ) : ℝ) * δ ≤ θ/2) :
    2 * (θ/4) * n + 2 * (m : ℝ) * c ≤ θ*t := by
  have hsm := curve_scale ht hr hs
  have hcr := Nat.mul_le_mul_left (2*m) hc
  have hcn := Nat.cast_le (α := ℝ) |>.mpr hcr
  push_cast at hsm hcn
  linarith only [hsm,hcn,mul_le_mul_of_nonneg_left hn hθ.le]

end RankRepair
