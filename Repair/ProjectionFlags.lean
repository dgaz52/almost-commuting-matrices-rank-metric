/-
Copyright (c) 2026 David Ganz. All rights reserved.
-/
module
public import Repair.ProjectionPoint

@[expose] public section
noncomputable section
namespace RankRepair.Projection

open Module LinearMap Polynomial

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

variable [FiniteDimensional F V]

/-- A flag imposes injectivity of a designated linear map on the retained space. -/
def flagLoss (A : Module.End F V) (flag : Bool) : ℕ :=
  if flag then finrank F (ker A) else 0

theorem flag_space (A : Module.End F V) (flag : Bool) :
    ∃ U : Submodule F V, loss U = flagLoss A flag ∧
      (flag = true → Set.InjOn A (U : Set V)) := by
  cases flag with
  | false => exact ⟨⊤,by simp [loss,flagLoss],by simp⟩
  | true =>
    obtain ⟨U,h⟩ := (ker A).exists_isCompl
    refine ⟨U,?_,fun _ x hx y hy he => ?_⟩
    · have := Submodule.finrank_add_eq_of_isCompl h
      simp only [loss,flagLoss,ite_true]
      omega
    · apply sub_eq_zero.mp
      have hm : x - y ∈ ker A ⊓ U :=
        ⟨by change A (x-y) = 0; rw [map_sub,he,sub_self], U.sub_mem hx hy⟩
      rw [h.inf_eq_bot] at hm
      exact hm

/-- Two optional injectivity requirements, with the sum of their nullities
charged only when their respective flags are set. -/
theorem point_with_flags (A B : Module.End F V) (f g : F[X]) (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) (p q : Bool) :
    ∃ W : Submodule F V,
      W ≤ ker (aeval A f) ⊓ ker (aeval B g) ∧
      (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) ∧
      (∀ x ∈ W, A (B x) = B (A x)) ∧
      (p = true → Set.InjOn A (W : Set V)) ∧ (q = true → Set.InjOn B (W : Set V)) ∧
      finrank F (ker (aeval A f) ⊓ ker (aeval B g) : Submodule F V) ≤
        finrank F W + f.natDegree * g.natDegree *
          (rk (br A B) + flagLoss A p + flagLoss B q) := by
  obtain ⟨U,hU,hA⟩ := flag_space A p
  obtain ⟨Z,hZ,hB⟩ := flag_space B q
  obtain ⟨W,hW,hm,ha,hb,hc,hd⟩ := point_core A B f g hf hg (U ⊓ Z)
  refine ⟨W,hW,ha,hb,hc,fun h => (hA h).mono (fun x hx => (hm hx).1),
    fun h => (hB h).mono (fun x hx => (hm hx).2),?_⟩
  have hl := loss_inf U Z
  rw [hU,hZ] at hl
  rw [Nat.add_assoc (rk _)]
  exact hd.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hl _)) _)

/-- Separation for the pair problem. The selected common power-kernel is large,
its projection has small commutators, and the omitted dimension in that kernel
is controlled even when one or both injectivity flags are requested. -/
theorem point_separation (A B : Module.End F V) (f g : F[X])
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    {d : ℕ} (hf' : f.natDegree ≤ d) (hg' : g.natDegree ≤ d)
    {α : ℝ} (ha : 0 < α) (p q : Bool) :
    ∃ (E : Module.End F V) (W : Submodule F V),
      E * E = E ∧
      finrank F (ker (aeval A f) ⊓ ker (aeval B g) : Submodule F V) ≤ rk E ∧
      (∀ T : Module.End F V, T = A ∨ T = B →
        (rk (br E T) : ℝ) ≤ 8 * (α * finrank F V +
          ((2*d*J α+2).choose 2 : ℝ) * rk (br A B))) ∧
      W ≤ LinearMap.range E ∧
      (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) ∧
      (∀ x ∈ W, A (B x) = B (A x)) ∧
      (p = true → Set.InjOn A (W : Set V)) ∧ (q = true → Set.InjOn B (W : Set V)) ∧
      rk E ≤ finrank F W + (d * J α)^2 *
        (rk (br A B) + flagLoss A p + flagLoss B q) := by
  obtain ⟨j,k,hj,hj',hk,hk',E,he,hd,hc⟩ := simultaneous_powers A B f g hf' hg' ha
  have hfj : 0 < (f^j).natDegree := by rw [natDegree_pow]; exact Nat.mul_pos hj hf
  have hgk : 0 < (g^k).natDegree := by rw [natDegree_pow]; exact Nat.mul_pos hk hg
  obtain ⟨W,hW,hA,hB,hAB,hp,hq,hsize⟩ := point_with_flags A B _ _ hfj hgk p q
  rw [map_pow,map_pow] at hW hsize
  refine ⟨E,W,he.2,hd,hc,he.1.symm ▸ hW,hA,hB,hAB,hp,hq,?_⟩
  unfold rk
  rw [he.1]
  refine hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  rw [pow_two,natDegree_pow,natDegree_pow,mul_comm j,mul_comm k]
  exact Nat.mul_le_mul (Nat.mul_le_mul hf' hj') (Nat.mul_le_mul hg' hk')

end RankRepair.Projection

