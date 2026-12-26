module
public import Repair.RectangleMove

/-!
# Rank estimates for ordered multiplication, coordinate exchange and commutators
-/

@[expose] public section
noncomputable section
namespace RankRepair

open Module Polynomial LinearMap
open scoped Polynomial.Bivariate

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable (A B : Module.End F V)

theorem rect_rank_on (S T : Module.End F V) (N : ℕ)
    (h : ∀ v : rectDomain N N A B, S v.val = T v.val) :
    finrank F (LinearMap.range (S - T)) ≤ N*N*finrank F (LinearMap.range (A*B-B*A)) := by
  have hk : rectDomain N N A B ≤ LinearMap.ker (S - T) := by
    intro x hx
    exact sub_eq_zero.mpr (h ⟨x,hx⟩)
  have h₀ := Submodule.finrank_mono hk
  have h₁ := rect_domain_loss N N A B
  have h₂ := (S-T).finrank_range_add_finrank_ker
  omega

theorem ordered_mul_rank (p q : F[X][Y]) (N : ℕ) (h : rectWeight p + rectWeight q < N) :
    finrank F (LinearMap.range (ordered A B (p*q) - ordered A B p * ordered A B q)) ≤
      N*N*finrank F (LinearMap.range (A*B-B*A)) :=
  rect_rank_on A B _ _ N (fun v => ordered_mul_on A B v p q h)

theorem ordered_swap_rank (p : F[X][Y]) (N : ℕ) (h : rectWeight p < N) :
    finrank F (LinearMap.range (ordered B A (Bivariate.swap p) - ordered A B p)) ≤
      N*N*finrank F (LinearMap.range (A*B-B*A)) :=
  rect_rank_on A B _ _ N (fun v => ordered_swap_on A B v p h)

theorem ordered_pow_rank (p : F[X][Y]) (k N : ℕ) (h : k * rectWeight p < N) :
    finrank F (LinearMap.range (ordered A B (p^k) - ordered A B p ^ k)) ≤
      N*N*finrank F (LinearMap.range (A*B-B*A)) :=
  rect_rank_on A B _ _ N (fun v => ordered_pow_on A B v p k h)

theorem ordered_comm_rank (p : F[X][Y]) (N : ℕ) (h : rectWeight p + 1 < N) :
    finrank F (LinearMap.range (A * ordered A B p - ordered A B p * A)) ≤
      N*N*finrank F (LinearMap.range (A*B-B*A)) ∧
    finrank F (LinearMap.range (B * ordered A B p - ordered A B p * B)) ≤
      N*N*finrank F (LinearMap.range (A*B-B*A)) := by
  constructor
  · apply rect_rank_on A B
    intro v
    simpa using (ordered_pow_move A B v p 1 1 0 (by simpa using h)).symm
  · apply rect_rank_on A B
    intro v
    simpa using (ordered_pow_move A B v p 1 0 1 (by simpa using h)).symm

/-- Nullity comparison after changing a map by low rank. -/
theorem rect_null_change (S T : Module.End F V) :
    finrank F (LinearMap.ker S) ≤ finrank F (LinearMap.ker T) +
      finrank F (LinearMap.range (T-S)) := by
  have hr : LinearMap.range T ≤ LinearMap.range S ⊔ LinearMap.range (T-S) := by
    rintro x ⟨y,rfl⟩
    have hs : S y ∈ LinearMap.range S := ⟨y,rfl⟩
    have ht : T y - S y ∈ LinearMap.range (T-S) := ⟨y,rfl⟩
    simpa using Submodule.add_mem (LinearMap.range S ⊔ LinearMap.range (T-S))
      (Submodule.mem_sup_right ht) (Submodule.mem_sup_left hs)
  have h₁ := Submodule.finrank_mono hr
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range S) (LinearMap.range (T-S))
  have h₃ := S.finrank_range_add_finrank_ker
  have h₄ := T.finrank_range_add_finrank_ker
  omega

theorem rect_null_mul (S T : Module.End F V) :
    finrank F (LinearMap.ker (S*T)) ≤
      finrank F (LinearMap.ker S) + finrank F (LinearMap.ker T) := by
  let U := LinearMap.ker (S*T)
  have h₁ : LinearMap.range (T.comp U.subtype) ≤ LinearMap.ker S := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have h₂ := (T.comp U.subtype).finrank_range_add_finrank_ker
  have h₃ := rect_ker_restrict (U := U) T
  rw [← h₂]
  exact Nat.add_le_add (Submodule.finrank_mono h₁) h₃

end RankRepair
