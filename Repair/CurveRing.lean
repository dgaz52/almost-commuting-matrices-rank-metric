module

public import Mathlib

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

open Polynomial AdjoinRoot

/-- The coefficient algebra can avoid both the leading and, when nonzero,
constant coefficients. The polynomial defining it need not be monic. -/
theorem curve_coefficient_modulus (h q : F[X]) (L : ℕ) (hh : h ≠ 0)
    (hL : h.natDegree + q.natDegree < L) :
    ∃ g : F[X], g ≠ 0 ∧ g.natDegree = L ∧ IsUnit (root g) ∧
      IsUnit (AdjoinRoot.mk g h) ∧ (q ≠ 0 → IsUnit (AdjoinRoot.mk g q)) := by
  classical
  let c := if q = 0 then 1 else q
  have hc : c ≠ 0 := by by_cases hq : q = 0 <;> simp [c,hq]
  have hdeg : c.natDegree = q.natDegree := by by_cases hq : q = 0 <;> simp [c,hq]
  let n := L - (h*c).natDegree
  have hpos : 0 < n := by unfold n; rw [natDegree_mul hh hc,hdeg]; omega
  let g := h*c*X^n - 1
  have d : (h*c*X^n).natDegree = L := by
    rw [natDegree_mul (mul_ne_zero hh hc) (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    omega
  have dg : g.natDegree = L := by
    unfold g
    rw [natDegree_sub_eq_left_of_natDegree_lt, d]
    rw [natDegree_one,d]
    omega
  have hu : IsUnit ((AdjoinRoot.mk g h * AdjoinRoot.mk g c) * (root g)^n) := by
    have e : AdjoinRoot.mk g g = 0 := AdjoinRoot.mk_self
    change AdjoinRoot.mk g (h*c*X^n - 1) = 0 at e
    rw [map_sub,map_one,map_mul,map_mul,map_pow,mk_X,sub_eq_zero] at e
    rw [e]
    exact isUnit_one
  obtain ⟨hu,hx⟩ := (Commute.all _ _).isUnit_mul_iff.mp hu
  obtain ⟨hh',hc'⟩ := (Commute.all _ _).isUnit_mul_iff.mp hu
  refine ⟨g, ne_zero_of_natDegree_gt (show 0 < g.natDegree by omega), dg, ?_, hh', ?_⟩
  · rw [show n = n-1+1 by omega, pow_succ'] at hx
    exact ((Commute.all _ _).isUnit_mul_iff.mp hx).1
  · intro hq
    simpa [c,hq] using hc'

/-- The standard power basis, indexed by the requested array width. -/
theorem curve_coefficient_basis (g : F[X]) (hg : g ≠ 0) (L : ℕ) (hd : g.natDegree = L) :
    ∃ b : Basis (Fin L) F (AdjoinRoot g), ∀ i, b i = (root g)^i.val := by
  subst L
  exact ⟨(AdjoinRoot.powerBasis hg).basis, (AdjoinRoot.powerBasis hg).basis_eq_pow⟩

end RankRepair
