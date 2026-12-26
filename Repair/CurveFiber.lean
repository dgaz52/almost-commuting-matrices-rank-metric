module

public import Repair.CurveRows

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

open Polynomial
open scoped Polynomial.Bivariate

variable {γ R M : Type} [Fintype γ] {height : γ → ℕ} {L H : ℕ}
    [CommRing R] [Algebra F R] [AddCommGroup M] [Module F M]
    [Module R M] [IsScalarTower F R M]

def levelVector (P : End F V) (v : γ → V) (i : CurveLevels height) :=
  (P ^ (height i.1 - 1 - i.2.val)) (v i.1)

/-- Model all generators together. The last column of the companion map
implements the defining polynomial along each successive pair of levels. -/
theorem curve_companion_model (A B : End F V) (p : F[X][Y]) (hd : 0 < p.natDegree)
    (hH : (Bivariate.swap p).natDegree ≤ H) (hpos : 0 < H)
    (x : R) (b : Basis (Fin L) F R) (hb : ∀ i, b i = x ^ i.val) (hx : IsUnit x)
    (hu : IsUnit (aeval x (p.coeff p.natDegree)))
    (hc : p.coeff 0 ≠ 0 → IsUnit (aeval x (p.coeff 0)))
    (e : Basis (CurveLevels height × Fin p.natDegree) R M) (φ : M →ₗ[F] V)
    (v : γ → V) (hv : ∀ i, (ordered A B p ^ height i) (v i) = 0)
    (hφ : ∀ (i : CurveLevels height) (j : Fin p.natDegree) (a : ℕ), a < L →
      φ (x ^ a • e (i,j)) =
        (A ^ a) ((B ^ j.val) (levelVector (ordered A B p) v i)))
    (hstep : ∀ (i : CurveLevels height) (j : Fin p.natDegree) (a : ℕ), a < L →
      B ((A ^ a) ((B ^ j.val) (levelVector (ordered A B p) v i))) =
        (A ^ a) ((B ^ (j.val+1)) (levelVector (ordered A B p) v i))) :
    ∃ A' B' : End F M, Commute A' B' ∧ IsUnit A' ∧
      (p.coeff 0 ≠ 0 → IsUnit B') ∧
      finrank F (range (A.comp φ - φ.comp A')) * L ≤ H * finrank F M ∧
      finrank F (range (B.comp φ - φ.comp B')) * L ≤ H * finrank F M := by
  let I := CurveLevels height × Fin p.natDegree
  let u (i : I) := if i.2.val+1 < p.natDegree then (1 : Rˣ) else hu.unit
  let c (j : Fin p.natDegree) := aeval x (p.coeff j.val)
  let t := curveColumn e hd c
  have hX (i : I) (a : Fin L) (ha : a.val + 1 < L) :
      A (φ (x ^ a.val • e i)) = φ (x ^ (a.val + 1) • e i) := by
    obtain ⟨i,j⟩ := i
    rw [hφ i j _ a.isLt, hφ i j _ ha, pow_succ' A, mul_apply_eq_comp]
  have hY (i : I) (a : Fin L) (ha : a.val + H < L) :
      B (φ (x ^ a.val • (u i • e i))) = φ (x ^ a.val • t i) := by
    obtain ⟨i,j⟩ := i
    dsimp only [u,t,curveColumn]
    by_cases hj : j.val+1 < p.natDegree
    · rw [ite_eq_left hj, dite_eq_left hj, one_smul, hφ i j _ a.isLt, hstep i j _ a.isLt,
        hφ i ⟨_,hj⟩ _ a.isLt]
    rw [ite_eq_right hj, dite_eq_right hj, Units.smul_def, IsUnit.unit_spec]
    have hq (j : ℕ) : a.val + (p.coeff j).natDegree < L := by
      have := coeff_natDegree_le_swap p j
      omega
    have hprev := curve_previous φ A (ordered A B p) x e ⟨0,hd⟩ v hv a.val
      (fun i => by simpa [levelVector] using hφ i ⟨0,hd⟩ a.val a.isLt) i
    have htop : j.val+1 = p.natDegree := by omega
    have hh := curve_poly_row (B.comp φ) A x (e (i,j))
      ((B ^ p.natDegree) (levelVector (ordered A B p) v i))
      (p.coeff p.natDegree) a.val L (hq _) (by
        intro k hk
        rw [comp_apply, hφ i j _ hk, hstep i j _ hk, htop])
    rw [comp_apply] at hh
    rw [hh, smul_sub, map_sub, hprev, curve_last_row, Finset.smul_sum, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    exact (curve_poly_row φ A x (e (i,b)) _ (p.coeff b.val) a.val L (hq _) (hφ i b)).symm
  obtain ⟨A',B',hcomm,hA,hB,hra,hrb⟩ :=
    curve_close A B φ x b hb e u t (fun _ => H) hx hX hY
  have fd : finrank F M = L * Fintype.card I := by
    rw [finrank_eq_card_basis (b.smulTower e), Fintype.card_prod, Fintype.card_fin]
  refine ⟨A',B',hcomm,hA,fun h => hB (curveColumn_span e hd c (hc h)), ?_, ?_⟩
  · rw [fd]
    exact (Nat.mul_le_mul_right L hra).trans
      (by rw [mul_comm _ L]; exact Nat.le_mul_of_pos_left _ hpos)
  · rw [fd]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hrb
    exact (Nat.mul_le_mul_right L hrb).trans_eq (by dsimp [I]; ring)

end RankRepair
