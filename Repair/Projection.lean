/-
Copyright (c) 2026 David Ganz. All rights reserved.
-/
module
public import Mathlib

@[expose] public section
noncomputable section

namespace RankRepair.Projection

open Module LinearMap

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

abbrev rk (A : Module.End F V) := finrank F (LinearMap.range A)

abbrev br (A B : Module.End F V) := A * B - B * A

/-- The projection acts as the identity on its prescribed image. -/
def Projects (E : Module.End F V) (U : Submodule F V) : Prop :=
  LinearMap.range E = U ∧ E * E = E

theorem Projects.fix {E : Module.End F V} {U : Submodule F V} (he : Projects E U)
    {v : V} (hv : v ∈ U) : E v = v := by
  rw [← he.1] at hv
  obtain ⟨w,rfl⟩ := hv
  exact DFunLike.congr_fun he.2 w

theorem Projects.mem {E : Module.End F V} {U : Submodule F V} (he : Projects E U)
    (v : V) : E v ∈ U := by
  rw [← he.1]
  exact ⟨v, rfl⟩

theorem projects_along {U W : Submodule F V} (h : IsCompl U W) :
    Projects (U.projection W h) U := by
  constructor
  · exact Submodule.range_projection h
  · ext v
    exact Submodule.projection_apply_of_mem_left h (Submodule.projection_apply_mem h v)

variable [FiniteDimensional F V]

theorem rk_mul_left (A B : Module.End F V) : rk (A * B) ≤ rk A :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range B A)

theorem rk_mul_right (A B : Module.End F V) : rk (A * B) ≤ rk B := by
  change finrank F (LinearMap.range (A.comp B)) ≤ _
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem rk_by_ker {A B : Module.End F V} (h : ker B ≤ ker A) : rk A ≤ rk B := by
  have h' := Submodule.finrank_mono h
  have ha := A.finrank_range_add_finrank_ker
  have hb := B.finrank_range_add_finrank_ker
  unfold rk
  omega

theorem dim_sup (U W : Submodule F V) :
    finrank F (U ⊔ W : Submodule F V) ≤ finrank F U + finrank F W := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

theorem rk_sub (A B : Module.End F V) : rk (A-B) ≤ rk A + rk B := by
  refine le_trans (Submodule.finrank_mono ?_) (dim_sup _ _)
  rintro _ ⟨x,rfl⟩
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x,rfl⟩) (Submodule.mem_sup_right ⟨x,rfl⟩)

theorem rk_add (A B : Module.End F V) : rk (A+B) ≤ rk A + rk B := by
  refine le_trans (Submodule.finrank_mono ?_) (dim_sup _ _)
  rintro _ ⟨x,rfl⟩
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x,rfl⟩) (Submodule.mem_sup_right ⟨x,rfl⟩)

theorem br_flip (A B : Module.End F V) : rk (br A B) = rk (br B A) := by
  apply le_antisymm <;> apply rk_by_ker <;> intro x hx <;>
    simp only [mem_ker, br, LinearMap.sub_apply, sub_eq_zero] at * <;> exact hx.symm


/-- Choose a projection along all but the overlap of the image with the kernel. -/
theorem split_data (Q : Module.End F V) :
    ∃ (E : Module.End F V) (L : Submodule F V),
      Projects E (ker Q) ∧
      ker E ≤ LinearMap.range Q ⊔ L ∧
      finrank F L = finrank F (ker Q ⊓ LinearMap.range Q : Submodule F V) ∧
      rk (E * Q) ≤ finrank F L := by
  let U := ker Q
  let D := LinearMap.range Q
  obtain ⟨J,hJ⟩ := (U ⊓ D).exists_isCompl
  let R := J ⊓ D
  have hr : Disjoint U R := by
    rw [disjoint_iff]
    change U ⊓ (J ⊓ D) = ⊥
    rw [inf_comm J, ← inf_assoc]
    exact hJ.inf_eq_bot
  have hD : U ⊓ D ⊔ R = D := by
    change U ⊓ D ⊔ J ⊓ D = D
    rw [← sup_inf_assoc_of_le J (show U ⊓ D ≤ D from inf_le_right), hJ.sup_eq_top, top_inf_eq]
  obtain ⟨L,hL⟩ := (U ⊔ R).exists_isCompl
  have h := hr.isCompl_sup_right_of_isCompl_sup_left hL
  let E := U.projection (R ⊔ L) h
  have he : Projects E U := projects_along h
  have hk : ker E = R ⊔ L := Submodule.ker_projection h
  have hd : finrank F L = finrank F (U ⊓ D : Submodule F V) := by
    have hu : U ⊔ R = U ⊔ D := by
      calc
        U ⊔ R = U ⊔ (U ⊓ D ⊔ R) := by rw [← sup_assoc, sup_inf_self]
        _ = _ := by rw [hD]
    have h1 := Submodule.finrank_add_eq_of_isCompl hL
    rw [hu] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U D
    have h3 : finrank F D + finrank F U = finrank F V := Q.finrank_range_add_finrank_ker
    omega
  refine ⟨E,L,he,?_,hd,?_⟩
  · rw [hk]
    exact sup_le_sup_right inf_le_right _
  · rw [hd]
    apply Submodule.finrank_mono
    rintro _ ⟨v,rfl⟩
    have hv : Q v ∈ D := ⟨v,rfl⟩
    rw [← hD] at hv
    obtain ⟨u,hu,w,hw,heq⟩ := Submodule.mem_sup.mp hv
    have hw0 : E w = 0 := by
      rw [← mem_ker, hk]
      exact Submodule.mem_sup_left hw
    change E (Q v) ∈ U ⊓ D
    rw [← heq,map_add,he.fix (Submodule.mem_inf.mp hu).1,hw0,add_zero]
    exact hu

/-- Lemma 5.1. A single projection works simultaneously for every comparison map. -/
theorem approx_split (Q : Module.End F V) :
    ∃ E : Module.End F V, Projects E (ker Q) ∧ ∀ T : Module.End F V,
      rk (br E T) ≤ 2 * rk (br Q T) +
        2 * finrank F (ker Q ⊓ LinearMap.range Q : Submodule F V) := by
  obtain ⟨E,L,he,hcomp,hd,heq⟩ := split_data Q
  refine ⟨E,he,fun T => ?_⟩
  have ha : rk (E*T*E - T*E) ≤ rk (br Q T) := by
    refine le_trans (rk_by_ker (B := br Q T * E) ?_) (rk_mul_left _ _)
    intro x hx
    have hz : Q (E x) = 0 := he.mem x
    have ht : T (E x) ∈ ker Q := by
      change Q (T (E x)) - T (Q (E x)) = 0 at hx
      rw [hz,map_zero,sub_zero] at hx
      exact hx
    exact sub_eq_zero.mpr (he.fix ht)
  have hb : rk (E*T*Q) ≤ finrank F L + rk (br Q T) := by
    rw [show E*T*Q = E*Q*T - E * br Q T by unfold br; noncomm_ring]
    exact (rk_sub _ _).trans <| Nat.add_le_add ((rk_mul_left _ _).trans heq) (rk_mul_right _ _)
  have hc : rk (E*T*(1-E)) ≤ rk (E*T*Q) + finrank F L := by
    refine le_trans (Submodule.finrank_mono ?_) ((dim_sup (LinearMap.range (E*T*Q))
      (L.map (E*T))).trans (Nat.add_le_add_left (Submodule.finrank_map_le _ _) _))
    rintro _ ⟨x,rfl⟩
    have hx : (1-E) x ∈ ker E := by
      change E (x - E x) = 0
      rw [map_sub,he.fix (he.mem x),sub_self]
    obtain ⟨u,⟨w,rfl⟩,v,hv,h⟩ := Submodule.mem_sup.mp (hcomp hx)
    change (E*T) ((1-E) x) ∈ _
    rw [← h,map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨w,rfl⟩) (Submodule.mem_sup_right ⟨v,hv,rfl⟩)
  rw [show br E T = E*T*(1-E) + (E*T*E - T*E) by unfold br; noncomm_ring]
  exact (rk_add _ _).trans (by omega)

/-- Correction of a product of projections to an actual intersection. -/
theorem intersection {E₁ E₂ S : Module.End F V} {U : Submodule F V}
    (h₁ : Projects E₁ U) (h₂ : Projects E₂ (ker S)) :
    ∃ E : Module.End F V, Projects E (U ⊓ ker S) ∧
      rk (E - E₁ * E₂) ≤ rk (br S E₁) ∧
      ∀ T : Module.End F V, rk (br E T) ≤
        rk (br E₁ T) + rk (br E₂ T) + 2 * rk (br S E₁) := by
  let M := U ⊓ ker S
  let P := E₁ * E₂
  obtain ⟨L,hL⟩ := M.exists_isCompl
  let R := M.projection L hL
  have hr : Projects R M := projects_along hL
  let E := R * P
  have hm (x : V) : E x ∈ M := hr.mem _
  have hf (x : V) (hx : x ∈ M) : E x = x := by
    change R (E₁ (E₂ x)) = x
    rw [h₂.fix hx.2, h₁.fix hx.1, hr.fix hx]
  have he : Projects E M := by
    constructor
    · apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        exact hm x
      · exact fun x hx => ⟨x,hf x hx⟩
    · ext x
      exact hf _ (hm x)
  have hb : rk (E-P) ≤ rk (br S E₁) := by
    refine le_trans (rk_by_ker (B := br S E₁ * E₂) ?_) (rk_mul_left _ _)
    intro x hx
    change S (E₁ (E₂ x)) - E₁ (S (E₂ x)) = 0 at hx
    rw [show S (E₂ x) = 0 from h₂.mem x,map_zero,sub_zero] at hx
    exact sub_eq_zero.mpr (hr.fix (show P x ∈ M from ⟨h₁.mem _, hx⟩))
  refine ⟨E,he,hb,fun T => ?_⟩
  have hprod : rk (br P T) ≤ rk (br E₁ T) + rk (br E₂ T) := by
    rw [show br P T = br E₁ T * E₂ + E₁ * br E₂ T by unfold P br; noncomm_ring]
    exact (rk_add _ _).trans (Nat.add_le_add (rk_mul_left _ _) (rk_mul_right _ _))
  have hrest : rk (br (E-P) T) ≤ 2 * rk (br S E₁) := by
    rw [two_mul]
    exact (rk_sub _ _).trans (Nat.add_le_add ((rk_mul_left _ _).trans hb)
      ((rk_mul_right _ _).trans hb))
  rw [show br E T = br P T + br (E-P) T by unfold br; noncomm_ring]
  exact (rk_add _ _).trans (Nat.add_le_add hprod hrest)

abbrev overlap (Q : Module.End F V) := finrank F (ker Q ⊓ LinearMap.range Q : Submodule F V)

/-- Rank-nullity on the restriction from the second kernel to the first. -/
theorem overlap_eq (Q : Module.End F V) :
    overlap Q + finrank F (ker Q) = finrank F (ker (Q * Q)) := by
  let U := ker (Q*Q)
  let f := Q.domRestrict U
  have hr : LinearMap.range f = ker Q ⊓ LinearMap.range Q := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨v.property, v.val, rfl⟩
    · rintro _ ⟨hv,v,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
  have hk : (ker f).map U.subtype = ker Q := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact hv
    · intro v hv
      have hv' : v ∈ U := by
        change Q (Q v) = 0
        rw [show Q v = 0 from hv,map_zero]
      exact ⟨⟨v,hv'⟩,hv,rfl⟩
  have hd := Submodule.finrank_map_subtype_eq U (ker f)
  rw [hk] at hd
  have h := f.finrank_range_add_finrank_ker
  rw [hr,← hd] at h
  exact h

theorem overlap_power (P : Module.End F V) (j : ℕ) :
    overlap (P ^ j) + finrank F (ker (P ^ j)) = finrank F (ker (P ^ (2*j))) := by
  rw [two_mul,pow_add]
  exact overlap_eq _

/-- The dyadic stopping argument works for every positive tolerance. -/
theorem small_overlap (P : Module.End F V) {α : ℝ} (ha : 0 < α) :
    ∃ l < ⌈1/α⌉₊, (overlap (P ^ (2^l)) : ℝ) ≤ α * finrank F V := by
  let n := finrank F V
  let e := ⌈1/α⌉₊
  let d (l : ℕ) := finrank F (ker (P ^ (2^l)))
  have hceil : 1/α ≤ (e : ℝ) := Nat.le_ceil _
  have he : 0 < e := Nat.ceil_pos.mpr (by positivity)
  by_contra! h
  have hstep (l : ℕ) (hl : l < e) : α * n + d l < (d (l+1) : ℝ) := by
    have eq : overlap (P ^ (2^l)) + d l = d (l+1) := by
      unfold d
      rw [pow_succ']
      exact overlap_power _ _
    rw [← eq, Nat.cast_add]
    exact add_lt_add_left (h l hl) _
  have hh (l : ℕ) (hl : l < e) : (l+1 : ℝ) * (α * n) < d (l+1) := by
    induction l with
    | zero =>
      have h0 := hstep 0 hl
      simpa using (lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg _)) h0)
    | succ l ih =>
      have h0 := hstep (l+1) hl
      have h1 := ih (by omega)
      push_cast
      linarith
  have he' := hh (e-1) (by omega)
  rw [show e-1+1 = e by omega] at he'
  rw [Nat.cast_sub (by omega : 1 ≤ e), Nat.cast_one, sub_add_cancel] at he'
  have hu : d e ≤ n := Submodule.finrank_le _
  have hl : (n : ℝ) ≤ e * (α * (n : ℝ)) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) ((div_le_iff₀ ha).mp hceil)
  exact (not_lt_of_ge ((Nat.cast_le.mpr hu).trans hl)) he'

end RankRepair.Projection

