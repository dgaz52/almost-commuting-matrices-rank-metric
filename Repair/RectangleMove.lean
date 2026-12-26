module
public import Repair.RectangleProduct

/-!
# Moving polynomial powers past basis vectors
-/

@[expose] public section
noncomputable section
namespace RankRepair
open Module Polynomial
open scoped Polynomial.Bivariate

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable (A B : Module.End F V) {N : ℕ} (v : rectDomain N N A B)

theorem ordered_pow_mul_on (p q : F[X][Y]) (k : ℕ)
    (h : k * rectWeight p + rectWeight q < N) :
    ordered A B (p^k * q) v.val = (ordered A B p ^ k) (ordered A B q v.val) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at h
    have h₁ := rectWeight_pow_le p k
    have h₂ := rectWeight_mul_le (p^k) q
    rw [pow_succ', mul_assoc, ordered_mul_on A B v _ _ (by omega),
      ih (by omega), pow_succ', mul_apply_eq_comp]

theorem ordered_pow_on (p : F[X][Y]) (k : ℕ) (h : k * rectWeight p < N) :
    ordered A B (p^k) v.val = (ordered A B p ^ k) v.val := by
  simpa using ordered_pow_mul_on A B v p 1 k (by simpa [rectWeight] using h)

theorem ordered_mul_pow_on (p q : F[X][Y]) (k : ℕ)
    (h : k * rectWeight p + rectWeight q < N) :
    ordered A B (q * p^k) v.val = ordered A B q ((ordered A B p ^ k) v.val) := by
  have := rectWeight_pow_le p k
  rw [ordered_mul_on A B v q _ (by omega), ordered_pow_on A B v p k (by omega)]

theorem ordered_pow_move (p : F[X][Y]) (k i j : ℕ) (h : k * rectWeight p + i + j < N) :
    (ordered A B p ^ k) ((A ^ i * B ^ j) v.val) =
      (A ^ i * B ^ j) ((ordered A B p ^ k) v.val) := by
  let m := monomial j (monomial i (1 : F))
  have hw : k * rectWeight p + rectWeight m < N := by
    have hm : rectWeight m ≤ i+j := rectWeight_mm i j _
    omega
  have hm : ordered A B m = A ^ i * B ^ j := by simp [m]
  rw [← hm, ← ordered_pow_mul_on A B v p m k hw, mul_comm (p^k),
    ordered_mul_pow_on A B v p m k hw]

theorem ordered_pow_step (p : F[X][Y]) (k i j : ℕ)
    (h : k * rectWeight p + i + j + 1 < N) :
    B ((A ^ i * B ^ j) ((ordered A B p ^ k) v.val)) =
      (A ^ i * B ^ (j+1)) ((ordered A B p ^ k) v.val) := by
  let m := monomial j (monomial i (1 : F))
  let y := monomial 1 (monomial 0 (1 : F))
  have hm : rectWeight m ≤ i+j := rectWeight_mm i j _
  have hy : rectWeight y ≤ 0+1 := rectWeight_mm 0 1 _
  have hf := rectWeight_mul_le m (p^k)
  have hg := rectWeight_pow_le p k
  have he : ordered A B (y * (m * p^k)) v.val =
      ordered A B (y*m) ((ordered A B p ^ k) v.val) := by
    rw [← mul_assoc, ordered_mul_pow_on A B v p (y*m) k (by
      have := rectWeight_mul_le y m
      omega)]
  rw [ordered_mul_on A B v _ _ (by omega), ordered_mul_pow_on A B v p m k (by omega)] at he
  simpa only [m, y, monomial_mul_monomial, ordered_mm, one_smul, pow_zero, one_mul,
    pow_one, zero_add, Nat.add_comm 1] using he

end RankRepair
