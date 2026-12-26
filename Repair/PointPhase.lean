/-
Copyright (c) 2026 David Ganz. All rights reserved.
-/
module
public import Repair.CompressionPoint
public import Repair.Steps

@[expose] public section
noncomputable section
namespace RankRepair

open Module LinearMap Polynomial Projection

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

private theorem point_const [FiniteDimensional F V] (A : End F V) (f : F[X]) (hf : f ≠ 0)
    (hd : f.natDegree ≤ 0) : ker (aeval A f) = ⊥ := by
  have hc : f.coeff 0 ≠ 0 := by
    intro h
    apply hf
    rw [eq_C_of_natDegree_le_zero hd,h,map_zero]
  rw [eq_C_of_natDegree_le_zero hd,aeval_C]
  apply (LinearMap.isUnit_iff_ker_eq_bot _).mp
  exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap F (End F V))

private theorem point_large [FiniteDimensional F V] (A B : End F V) (d : ℕ) (τ t : ℝ)
    (hr : ¬ Regular d τ t A B) :
    ∃ f g : F[X], 0 < f.natDegree ∧ 0 < g.natDegree ∧
      f.natDegree ≤ d ∧ g.natDegree ≤ d ∧
      τ*t ≤ (finrank F (ker (aeval A f) ⊓ ker (aeval B g) : Submodule F V) : ℝ) := by
  unfold Regular JointTest at hr
  push Not at hr
  obtain ⟨f,g,hf,hg,hd,hd',h⟩ := hr
  refine ⟨f,g,?_,?_,hd,hd',(Nat.lt_of_floor_lt h).le⟩
  · by_contra! he
    rw [point_const A f hf he, bot_inf_eq,finrank_bot] at h
    omega
  · by_contra! he
    rw [point_const B g hg he, inf_bot_eq,finrank_bot] at h
    omega

private theorem point_scale (α t C D u v : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hv : 0 ≤ v) (hu : u ≤ v)
    (hs : v+1 ≤ (α/(C+D+1))*t) :
    C*u ≤ α*t ∧ D*v ≤ α*t ∧ v+1 ≤ α*t := by
  have h : (C+D+1)*(v+1) ≤ α*t := by
    rw [div_mul_eq_mul_div] at hs
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C+D+1)).mp hs
  have h₁ := mul_le_mul_of_nonneg_left hu hC
  have h₂ := mul_nonneg hC hv
  have h₃ := mul_nonneg hD hv
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

/-- A failed joint test removes a summand of size at least `τ*t`. The
projection error is small enough both to pass on the requested defect
budget and to pay for gluing the restricted model back to the remainder. -/
theorem point_phase (ε τ β : ℝ) (he : 0 < ε) (htau : 0 < τ) (hb : 0 < β) (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V]
      [FiniteDimensional F V] (A B : Module.End F V) (p q : Bool) (t : ℝ),
      0 < t → (finrank F V : ℝ) ≤ t → SmallPair δ t A B p q →
        ¬ Regular d τ t A B → Step ε τ β t A B p q := by
  let α := min β (ε*τ) / 80
  have hα : 0 < α := by unfold α; positivity
  let C : ℝ := ((2*d*J α+2).choose 2 : ℝ)
  let D : ℝ := (((d*J α)^2 : ℕ) : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨α/(C+D+1),by positivity,?_⟩
  intro F V _ _ _ _ A B p q t ht hn hs hr
  obtain ⟨f,g,hf,hg,hd,hd',hlarge⟩ := point_large A B d τ t hr
  obtain ⟨E,hE,hrk,l,hl,hcomp,hglue⟩ := point_step A B f g hf hg hd hd' hα p q
  have hsize := hlarge.trans (Nat.cast_le.mpr hrk)
  have hdef : rk (br A B) ≤ defect A B p q := by unfold defect; omega
  obtain ⟨h₁,h₂,h₃⟩ := point_scale α t C D (rk (br A B)) (defect A B p q) hC hD
    (by positivity) (Nat.cast_le.mpr hdef) hs
  have h₄ : (l : ℝ) ≤ 16*(α*t) := by
    change (l : ℝ) ≤ 8 * (α * finrank F V + C * rk (br A B)) at hl
    linarith only [hl,h₁,mul_le_mul_of_nonneg_left hn hα.le]
  have h₅ : 80*(α*t) ≤ β*t := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ht.le
    unfold α
    linarith only [min_le_left β (ε*τ)]
  have h₆ : 80*(α*t) ≤ ε*(rk E : ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsize he.le)
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ht.le
    unfold α
    linarith only [min_le_right β (ε*τ)]
  have hpos := mul_pos hα ht
  refine ⟨E,hE,hsize,?_,?_⟩
  · unfold SmallPair
    have h := (Nat.cast_le (α := ℝ)).mpr hcomp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    linarith only [h,h₃,h₄,h₅,hpos]
  rintro ⟨A',B',hc,ha,hb',herr⟩
  obtain ⟨U,V',huv,hu,hv,hcost⟩ := hglue A' B' hc ha hb'
  refine ⟨U,V',huv,hu,hv,?_⟩
  apply le_trans (Nat.cast_le.mpr hcost)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  have hdim : (rk E : ℝ) + finrank F (ker E) = finrank F V := by
    exact_mod_cast E.finrank_range_add_finrank_ker
  rw [← hdim]
  unfold D at h₂
  linarith only [h₂,h₄,h₆,herr,hpos]

end RankRepair

