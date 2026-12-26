module
public import Repair.Steps

/-!
# Transfer of the endomorphism estimate to square matrices

A positive commutator rank absorbs the extra unit in the phase budget.
For rank zero the original matrices themselves suffice, including in size zero.
-/

@[expose] public section
noncomputable section
namespace RankRepair

open Module LinearMap Projection

private theorem loss_of_unit_flag {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (A : Module.End F V) (p : Bool) (u : p = true → IsUnit A) :
    flagLoss A p = 0 := by
  cases p with
  | false => simp [flagLoss]
  | true =>
    obtain ⟨g,rfl⟩ := u rfl
    have hk : ker (g : Module.End F V) = ⊥ := by
      apply ker_eq_bot.mpr
      intro x y h
      have he := congrArg (fun z => (↑g⁻¹ : Module.End F V) z) h
      change ((↑g⁻¹ : Module.End F V)*↑g) x = ((↑g⁻¹ : Module.End F V)*↑g) y at he
      simpa using he
    simp [flagLoss, hk]

theorem matrix_transfer
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (A B : Module.End F V) (p q : Bool) (t : ℝ), 0 < t → (finrank F V : ℝ) ≤ t →
        SmallPair δ t A B p q → Good ε t A B p q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Type) [Field F] (n : ℕ)
      (A B : Matrix (Fin n) (Fin n) F),
      ((A * B - B * A).rank : ℝ) ≤ δ * n →
      ∃ A' B' : Matrix (Fin n) (Fin n) F,
        A' * B' = B' * A' ∧ ((A - A').rank : ℝ) ≤ ε * n ∧
        ((B - B').rank : ℝ) ≤ ε * n ∧ (IsUnit A → IsUnit A') ∧ (IsUnit B → IsUnit B') := by
  classical
  obtain ⟨δ,hδ,hgood⟩ := h (ε/2) (by positivity)
  refine ⟨δ/2, by positivity, ?_⟩
  intro F _ n A B hAB
  let e : Matrix (Fin n) (Fin n) F ≃ₐ[F] Module.End F (Fin n → F) := Matrix.toLinAlgEquiv'
  have rank_eq (M : Matrix (Fin n) (Fin n) F) : M.rank = rk (e M) := rfl
  by_cases h0 : (A * B - B * A).rank = 0
  · rw [rank_eq, rk, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
      map_eq_zero_iff e e.injective, sub_eq_zero] at h0
    have hnn : 0 ≤ ε * (n : ℝ) := by positivity
    exact ⟨A, B, h0, by simpa using hnn, by simpa using hnn, id, id⟩
  have hpos : 1 ≤ ((A * B - B * A).rank : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have hn : 0 < (n : ℝ) := by
    by_contra! hn'
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hn']
  let p : Bool := decide (IsUnit A)
  let q : Bool := decide (IsUnit B)
  have hp : p = true ↔ IsUnit A := decide_eq_true_iff
  have hq : q = true ↔ IsUnit B := decide_eq_true_iff
  have hs : SmallPair δ n (e A) (e B) p q := by
    unfold SmallPair defect br
    rw [loss_of_unit_flag _ p (fun h => (hp.mp h).map e),
      loss_of_unit_flag _ q (fun h => (hq.mp h).map e), add_zero, add_zero,
      ← map_mul, ← map_mul, ← map_sub, ← rank_eq]
    linarith
  obtain ⟨S,T,hc,hu,hv,herr⟩ :=
    hgood F (Fin n → F) (e A) (e B) p q n hn (by simp) hs
  have hb : (max (rk (e A-S)) (rk (e B-T)) : ℝ) ≤ ε * n := by
    rw [Module.finrank_pi, Fintype.card_fin, Nat.cast_max] at herr
    linarith
  refine ⟨e.symm S, e.symm T, ?_, ?_, ?_, fun ha => (hu (hp.mpr ha)).map e.symm,
    fun ha => (hv (hq.mpr ha)).map e.symm⟩
  · rw [← map_mul, ← map_mul, hc.eq]
  · rw [rank_eq, map_sub, AlgEquiv.apply_symm_apply]
    exact (le_max_left _ _).trans hb
  · rw [rank_eq, map_sub, AlgEquiv.apply_symm_apply]
    exact (le_max_right _ _).trans hb

end RankRepair
