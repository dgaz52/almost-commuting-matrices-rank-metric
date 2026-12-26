module
public import Repair.RectanglePolynomial
public import Repair.RectangleDomain

/-!
# Ordered polynomial identities on a common domain
-/

@[expose] public section
noncomputable section
namespace RankRepair

open Polynomial Module
open scoped Polynomial.Bivariate

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- The sum of the two partial degrees. -/
def rectWeight (p : F[X][Y]) : ℕ := p.natDegree + (Bivariate.swap p).natDegree

theorem rectWeight_mul_le (p q : F[X][Y]) :
    rectWeight (p*q) ≤ rectWeight p + rectWeight q := by
  unfold rectWeight
  rw [map_mul, add_add_add_comm p.natDegree]
  exact Nat.add_le_add natDegree_mul_le natDegree_mul_le

theorem rectWeight_pow_le (p : F[X][Y]) (k : ℕ) :
    rectWeight (p^k) ≤ k * rectWeight p := by
  unfold rectWeight
  rw [map_pow, Nat.mul_add]
  exact Nat.add_le_add natDegree_pow_le natDegree_pow_le

theorem rectWeight_mm (i j : ℕ) (c : F) :
    rectWeight (monomial j (monomial i c)) ≤ i+j := by
  unfold rectWeight
  rw [Bivariate.swap_monomial_monomial, add_comm i]
  exact Nat.add_le_add (natDegree_monomial_le _) (natDegree_monomial_le _)

/-- It suffices to verify an additive identity on the monomials of the two supports. -/
theorem rect_monomials (p : F[X][Y]) (P : F[X][Y] → Prop) (h0 : P 0)
    (ha : ∀ f g, P f → P g → P (f+g))
    (hm : ∀ i j : ℕ, i + j ≤ rectWeight p → ∀ c : F, P (monomial j (monomial i c))) :
    P p := by
  rw [p.as_sum_support]
  apply Finset.sum_induction _ _ ha h0
  intro j hj
  rw [(p.coeff j).as_sum_support, map_sum]
  apply Finset.sum_induction _ _ ha h0
  intro i hi
  have h₁ := (le_natDegree_of_mem_supp i hi).trans (coeff_natDegree_le_swap p j)
  have h₂ := le_natDegree_of_mem_supp j hj
  exact hm i j (by unfold rectWeight; omega) _

variable (A B : Module.End F V) {N : ℕ} (v : rectDomain N N A B)

theorem rect_reorder_power (i j m : ℕ) (hi : i < N) (hj : j + m < N) :
    (B ^ m) ((A ^ i) ((B ^ j) v.val)) = (A ^ i) ((B ^ (j+m)) v.val) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' B m, mul_apply_eq_comp, ih (by omega),
      rect_reorder _ _ A B v i (j+m) hi (by omega), Nat.add_assoc]

/-- On the common domain ordered evaluation respects multiplication. -/
theorem ordered_mul_on (p q : F[X][Y]) (h : rectWeight p + rectWeight q < N) :
    ordered A B (p*q) v.val = ordered A B p (ordered A B q v.val) := by
  refine rect_monomials p
    (fun f => ordered A B (f*q) v.val = ordered A B f (ordered A B q v.val)) (by simp)
    (fun f g hf hg => by simp only [add_mul, ordered_add, LinearMap.add_apply, hf, hg]) ?_
  intro i j hij c
  let m := monomial j (monomial i c)
  refine rect_monomials q
    (fun g => ordered A B (m*g) v.val = ordered A B m (ordered A B g v.val)) (by simp)
    (fun f g hf hg => by simp only [mul_add, ordered_add, LinearMap.add_apply, map_add, hf, hg]) ?_
  intro l r hlr d
  simp only [m, monomial_mul_monomial, ordered_mm, LinearMap.smul_apply, mul_apply_eq_comp,
    map_smul, smul_smul, rect_reorder_power A B v l r j (by omega) (by omega)]
  rw [pow_add A, Nat.add_comm j, mul_apply_eq_comp, mul_comm c d]

/-- The swapped evaluation has precisely the same value on the common domain. -/
theorem ordered_swap_on (p : F[X][Y]) (h : rectWeight p < N) :
    ordered B A (Bivariate.swap p) v.val = ordered A B p v.val := by
  refine rect_monomials p
    (fun f => ordered B A (Bivariate.swap f) v.val = ordered A B f v.val) (by simp)
    (fun f g hf hg => by simp only [map_add, ordered_add, LinearMap.add_apply, hf, hg]) ?_
  intro i j hij c
  have hr := rect_reorder_power A B v i 0 j (by omega) (by omega)
  simp only [pow_zero, one_apply_eq_self, zero_add] at hr
  simp only [Bivariate.swap_monomial_monomial, ordered_mm, LinearMap.smul_apply,
    mul_apply_eq_comp, hr]

end RankRepair
