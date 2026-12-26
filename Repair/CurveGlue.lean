module

public import Repair.Steps

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

open Projection

variable {M : Type} [AddCommGroup M] [Module F M]
    [FiniteDimensional F V] [FiniteDimensional F M]

/-- Spending at most one share each for projection, omitted dimension and
local disagreement leaves the advertised budget after compression. -/
theorem curve_glue (A B E : End F V) (he : E*E = E) (p q : Bool)
    (φ : M →ₗ[F] V) (A' B' : End F M)
    (hinj : Function.Injective φ) (hr : range φ ≤ range E)
    (hcomm : Commute A' B') (hu : IsUnit A') (hv : q = true → IsUnit B')
    {ε γ β t θ : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hθ : 3*θ ≤ ε*γ) (hβ : 5*θ ≤ β) (hsmall : SmallPair θ t A B p q)
    (hdim : γ*t ≤ (rk E : ℝ))
    (hpr : (↑(max (rk (br E A)) (rk (br E B))) : ℝ) ≤ θ*t)
    (hloss : (↑(rk E - finrank F M) : ℝ) ≤ θ*t)
    (hlocal : (↑(max (localErr A φ A') (localErr B φ B')) : ℝ) ≤ θ*t) :
    Step ε γ β t A B p q := by
  let m := max (rk (br E A)) (rk (br E B))
  have ha : rk (br E A) ≤ m := le_max_left _ _
  have hb : rk (br E B) ≤ m := le_max_right _ _
  change (m : ℝ) ≤ θ*t at hpr
  refine ⟨E,he,hdim,?_,?_⟩
  · have hcomp := Nat.cast_le (α := ℝ) |>.mpr (compression_bound A B E he p q ha hb)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcomp
    unfold SmallPair at *
    linarith only [hcomp, hsmall, hpr, mul_le_mul_of_nonneg_right hβ ht.le]
  · rintro ⟨U,W,hc,hU,hW,hres⟩
    obtain ⟨X,Y,hc',hx,hy,hcost⟩ :=
      glue A B E he p q ha hb φ hinj hr A' B' hcomm (fun _ => hu) hv U W hc hU hW
    refine ⟨X,Y,hc',hx,hy,?_⟩
    have hc := Nat.cast_le (α := ℝ) |>.mpr hcost
    simp only [Nat.cast_add] at hc
    have hdim' := E.finrank_range_add_finrank_ker
    have hd : (rk E : ℝ) + (finrank F (ker E) : ℝ) = finrank F V := by
      exact_mod_cast hdim'
    have hbudget : 3*θ*t ≤ ε*(rk E : ℝ) := by
      calc
        _ ≤ ε*γ*t := mul_le_mul_of_nonneg_right hθ ht.le
        _ = ε*(γ*t) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hdim hε.le
    linarith only [hc,hbudget,hres,hloss,hlocal,hpr,congrArg (fun x => ε*x) hd]

end RankRepair
