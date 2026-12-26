module

public import Repair.CurveCompanion
public import Repair.CurveRing
public import Repair.RectanglePolynomial

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

open Polynomial
open scoped Polynomial.Bivariate

variable {R M : Type} [CommRing R] [Algebra F R] [AddCommGroup M] [Module F M]
    [Module R M] [IsScalarTower F R M]

/-- Transferring a polynomial row with no reduction of any coefficient. -/
theorem curve_poly_row (φ : M →ₗ[F] V) (A : End F V) (x : R)
    (u : M) (w : V) (q : F[X]) (a L : ℕ)
    (ha : a + q.natDegree < L)
    (hw : ∀ k, k < L → φ (x ^ k • u) = (A ^ k) w) :
    φ (x ^ a • (aeval x q • u)) = (A ^ a) ((aeval A q) w) := by
  rw [q.as_sum_range, map_sum, map_sum, Finset.sum_smul, Finset.smul_sum,
    map_sum, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      smul_assoc, smul_comm (x ^ a) (q.coeff k), map_smul, LinearMap.smul_apply,
      map_smul (A ^ a), ← mul_smul, ← pow_add, hw _ (by omega), pow_add, mul_apply_eq_comp]

/-- At the last row the defining relation replaces the next power of Y. -/
theorem curve_last_row (A B : End F V) (p : F[X][Y]) (w : V) (a : ℕ) :
    (A ^ a) ((aeval A (p.coeff p.natDegree)) ((B ^ p.natDegree) w)) =
      (A ^ a) (ordered A B p w) -
        ∑ j : Fin p.natDegree, (A ^ a) ((aeval A (p.coeff j)) ((B ^ j.val) w)) := by
  rw [ordered_eq_sum, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.sum_apply,
    mul_apply_eq_comp, map_add, map_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [mul_apply_eq_comp, add_sub_cancel_left]


variable {γ : Type} {height : γ → ℕ} {L d : ℕ}

/-- The formal predecessor in the companion column acts on a generator as the
next power of P. This includes the zero at the bottom of every chain. -/
theorem curve_previous (φ : M →ₗ[F] V) (A P : End F V) (x : R)
    (e : Basis (CurveLevels height × Fin d) R M) (b : Fin d) (v : γ → V)
    (hv : ∀ i, (P ^ height i) (v i) = 0)
    (a : ℕ) (hφ : ∀ i : CurveLevels height, φ (x ^ a • e (i,b)) =
      (A ^ a) ((P ^ (height i.1 - 1 - i.2.val)) (v i.1))) (i : CurveLevels height) :
    φ (x ^ a • previousLevel e b i) =
      (A ^ a) (P ((P ^ (height i.1 - 1 - i.2.val)) (v i.1))) := by
  rw [← mul_apply_eq_comp P, ← pow_succ']
  unfold previousLevel
  split
  · next hi =>
      rw [show height i.1 - 1 - i.2.val + 1 = height i.1 by have := i.2.isLt; omega, hv,
        smul_zero, map_zero, map_zero]
  · next hi =>
      rw [hφ]
      dsimp
      rw [show height i.1 - 1 - (i.2.val - 1) = height i.1 - 1 - i.2.val + 1 by
        have := i.2.isLt; omega]

end RankRepair

