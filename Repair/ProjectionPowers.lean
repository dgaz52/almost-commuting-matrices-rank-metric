/-
Copyright (c) 2026 David Ganz. All rights reserved.
-/
module
public import Repair.Projection

@[expose] public section
noncomputable section
namespace RankRepair.Projection

open Module LinearMap Polynomial

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Product rule with the sum of the two rank bounds. -/
theorem br_mul (A B T : Module.End F V) :
    rk (br (A * B) T) ≤ rk (br A T) + rk (br B T) := by
  rw [show br (A*B) T = br A T * B + A * br B T by unfold br; noncomm_ring]
  exact (rk_add _ _).trans (Nat.add_le_add (rk_mul_left _ _) (rk_mul_right _ _))

theorem br_pow (A T : Module.End F V) (j : ℕ) :
    rk (br (A^j) T) ≤ j * rk (br A T) := by
  induction j with
  | zero => simp [br,rk]
  | succ j ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (br_mul _ _ _).trans (Nat.add_le_add_right ih _)

/-- Univariate division by X gives a linear degree loss. -/
theorem br_aeval (A T : Module.End F V) (f : F[X]) {d : ℕ} (hd : f.natDegree ≤ d) :
    rk (br (aeval A f) T) ≤ d * rk (br A T) := by
  induction d generalizing f with
  | zero =>
    rw [Polynomial.eq_C_of_natDegree_le_zero hd, aeval_C]
    simp [br,rk, (Algebra.commutes (R := F) _ T)]
  | succ d ih =>
    have h : f.divX.natDegree ≤ d := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    have h₀ : aeval A f = A * aeval A f.divX + algebraMap F (Module.End F V) (f.coeff 0) := by
      simpa only [map_add,map_mul,aeval_X,aeval_C] using
        (congrArg (aeval A) (X_mul_divX_add f)).symm
    have h₁ : br (aeval A f) T = br (A * aeval A f.divX) T := by
      unfold br
      rw [h₀,add_mul,mul_add,(Algebra.commutes (f.coeff 0) T),add_sub_add_right_eq_sub]
    rw [h₁,Nat.succ_mul,add_comm]
    exact (br_mul _ _ _).trans (Nat.add_le_add_left (ih _ h) _)

def J (α : ℝ) : ℕ := 2 ^ ⌈1/α⌉₊

set_option maxHeartbeats 700000 in
/-- A single projection works with all comparison operators and only the first
commutator of the original endomorphism enters the estimate. -/
theorem power_kernel_split (P : Module.End F V) {α : ℝ} (ha : 0 < α) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ J α ∧ ∃ E : Module.End F V, Projects E (ker (P^j)) ∧
      ∀ T : Module.End F V, (rk (br E T) : ℝ) ≤
        2 * α * finrank F V + 2 * J α * rk (br P T) := by
  obtain ⟨l,hl,hsmall⟩ := small_overlap P ha
  obtain ⟨E,he,hbound⟩ := approx_split (P ^ (2^l))
  have hj : 2^l ≤ J α := Nat.pow_le_pow_right (by decide) hl.le
  refine ⟨2^l, Nat.one_le_pow _ _ (by decide), hj, E, he, fun T => ?_⟩
  have h : rk (br E T) ≤
      2 * (J α * rk (br P T)) + 2 * overlap (P ^ (2^l)) :=
    (hbound T).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 ((br_pow _ _ _).trans (Nat.mul_le_mul_right _ hj))) _)
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hc
  linarith

omit [FiniteDimensional F V] in
theorem ker_le_pow (A : Module.End F V) {j : ℕ} (hj : 1 ≤ j) : ker A ≤ ker (A^j) := by
  cases j with
  | zero => omega
  | succ j =>
    intro x hx
    rw [pow_succ,mem_ker, mul_apply_eq_comp, show A x = 0 from hx,map_zero]


/-- Project simultaneously onto two power-kernels. The powers need not commute. -/
theorem joint_operators (P S : Module.End F V) {α : ℝ} (ha : 0 < α) :
    ∃ j k : ℕ, 1 ≤ j ∧ j ≤ J α ∧ 1 ≤ k ∧ k ≤ J α ∧
      ∃ E : Module.End F V, Projects E (ker (P^j) ⊓ ker (S^k)) ∧
      finrank F (ker P ⊓ ker S : Submodule F V) ≤ rk E ∧
      ∀ (T : Module.End F V) (z : ℕ),
        rk (br (P^j) T) ≤ z → rk (br (S^k) T) ≤ z → rk (br (P^j) (S^k)) ≤ z →
        (rk (br E T) : ℝ) ≤ 8 * (α * finrank F V + z) := by
  obtain ⟨l,hl,hl'⟩ := small_overlap P ha
  obtain ⟨m,hm,hm'⟩ := small_overlap S ha
  let j := 2^l
  let k := 2^m
  have hj : 1 ≤ j := Nat.one_le_pow l 2 (by decide)
  have hk : 1 ≤ k := Nat.one_le_pow m 2 (by decide)
  obtain ⟨E₁,h₁,b₁⟩ := approx_split (P^j)
  obtain ⟨E₂,h₂,b₂⟩ := approx_split (S^k)
  obtain ⟨E,he,_,hb⟩ := intersection h₁ h₂
  refine ⟨j,k,hj,Nat.pow_le_pow_right (by decide) hl.le,hk,
    Nat.pow_le_pow_right (by decide) hm.le,E,he,?_,?_⟩
  · unfold rk
    rw [he.1]
    exact Submodule.finrank_mono (inf_le_inf (ker_le_pow P hj) (ker_le_pow S hk))
  intro T z hP hS hPS
  have b : rk (br E T) ≤ 8*z + 6*overlap (P^j) + 2*overlap (S^k) := by
    have b₁' : rk (br E₁ T) ≤ 2 * rk (br (P^j) T) + 2 * overlap (P^j) := b₁ T
    have b₂' : rk (br E₂ T) ≤ 2 * rk (br (S^k) T) + 2 * overlap (S^k) := b₂ T
    have bc : rk (br E₁ (S^k)) ≤ 2 * rk (br (P^j) (S^k)) + 2 * overlap (P^j) := b₁ _
    have hp := hb T
    rw [br_flip (S^k) E₁] at hp
    omega
  have hc := Nat.cast_le (α := ℝ) |>.mpr b
  push_cast at hc
  change (overlap (P^j) : ℝ) ≤ _ at hl'
  change (overlap (S^k) : ℝ) ≤ _ at hm'
  linarith only [hc,hl',hm']

private theorem choose_bound (m : ℕ) :
    m ≤ (2*m+2).choose 2 ∧ m*m ≤ (2*m+2).choose 2 := by
  rw [Nat.choose_two_right,show 2*m+2-1 = 2*m+1 by omega]
  constructor <;> rw [Nat.le_div_iff_mul_le (by decide)] <;> nlinarith

/-- Proposition 5.4. The two inputs are arbitrary endomorphisms over a field.
Neither polynomial needs a separability or squarefreeness assumption. -/
theorem simultaneous_powers (A B : Module.End F V) (f g : F[X])
    {d : ℕ} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    {α : ℝ} (ha : 0 < α) :
    ∃ j k : ℕ, 1 ≤ j ∧ j ≤ J α ∧ 1 ≤ k ∧ k ≤ J α ∧
      ∃ E : Module.End F V,
        Projects E (ker ((aeval A f)^j) ⊓ ker ((aeval B g)^k)) ∧
        finrank F (ker (aeval A f) ⊓ ker (aeval B g) : Submodule F V) ≤ rk E ∧
        ∀ T : Module.End F V, T = A ∨ T = B →
          (rk (br E T) : ℝ) ≤ 8 * (α * finrank F V +
            ((2*d*J α+2).choose 2 : ℝ) * rk (br A B)) := by
  obtain ⟨j,k,hj,hj',hk,hk',E,he,hd,h⟩ := joint_operators (aeval A f) (aeval B g) ha
  refine ⟨j,k,hj,hj',hk,hk',E,he,hd,fun T hT => ?_⟩
  let m := d * J α
  let c := (2*m+2).choose 2
  have hdeg : (f^j).natDegree ≤ m := by
    rw [natDegree_pow, mul_comm]
    exact Nat.mul_le_mul hf hj'
  have hdeg' : (g^k).natDegree ≤ m := by
    rw [natDegree_pow, mul_comm]
    exact Nat.mul_le_mul hg hk'
  have h1 (W : Module.End F V) :
      rk (br ((aeval A f)^j) W) ≤ m * rk (br A W) := by
    rw [← map_pow]
    exact br_aeval _ _ _ hdeg
  have h2 (W : Module.End F V) :
      rk (br ((aeval B g)^k) W) ≤ m * rk (br B W) := by
    rw [← map_pow]
    exact br_aeval _ _ _ hdeg'
  have hz : rk (br T T) = 0 := by
    rw [show br T T = 0 from sub_self _]
    change finrank F (LinearMap.range (0 : V →ₗ[F] V)) = 0
    simp
  have hAT : rk (br A T) ≤ rk (br A B) := by
    rcases hT with rfl | rfl
    · rw [hz]; exact Nat.zero_le _
    · exact le_rfl
  have hBT : rk (br B T) ≤ rk (br A B) := by
    rcases hT with rfl | rfl
    · exact le_of_eq (br_flip _ _)
    · rw [hz]; exact Nat.zero_le _
  have hcross : rk (br ((aeval A f)^j) ((aeval B g)^k)) ≤ c * rk (br A B) := by
    refine (h1 _).trans ?_
    rw [br_flip A _]
    have hb := h2 A
    rw [br_flip B A] at hb
    exact (Nat.mul_le_mul_left _ hb).trans (by rw [← Nat.mul_assoc]
                                               exact Nat.mul_le_mul_right _ (choose_bound m).2)
  have out := h T (c * rk (br A B))
    ((h1 T).trans (Nat.mul_le_mul (choose_bound m).1 hAT))
    ((h2 T).trans (Nat.mul_le_mul (choose_bound m).1 hBT)) hcross
  rw [Nat.cast_mul] at out
  simpa only [c,m,Nat.mul_assoc] using out

end RankRepair.Projection

