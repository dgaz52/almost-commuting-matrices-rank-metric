/-
Copyright (c) 2026 David Ganz. All rights reserved.
-/
module
public import Repair.ProjectionPowers

@[expose] public section
noncomputable section
namespace RankRepair.Projection

open Module LinearMap Polynomial

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- The rectangular collection of preimage conditions. -/
def box (A B : Module.End F V) (a b : ℕ) (U : Submodule F V) :=
  ⨅ i : Fin a, ⨅ j : Fin b, U.comap ((A ^ (i : ℕ)) * (B ^ (j : ℕ)))

theorem mem_box {A B : Module.End F V} {a b : ℕ} {U : Submodule F V} {x : V} :
    x ∈ box A B a b U ↔ ∀ i < a, ∀ j < b, (A^i) ((B^j) x) ∈ U := by
  simp only [box, Submodule.mem_iInf, Submodule.mem_comap, mul_apply_eq_comp]
  exact ⟨fun h i hi j hj => h ⟨i,hi⟩ ⟨j,hj⟩, fun h i j => h i i.isLt j j.isLt⟩

theorem move_power (A B : Module.End F V) (x : V) (n : ℕ)
    (h : ∀ i < n, A (B ((A^i) x)) = B (A ((A^i) x))) :
    (A^n) (B x) = B ((A^n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih (fun i hi => h i (by omega))]
    exact h n (by omega)

theorem eval_apply (A : Module.End F V) (f : F[X]) (x : V) :
    aeval A f x = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • (A^i) x := by
  rw [aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]

theorem eval_move (A B : Module.End F V) (x : V) (f : F[X])
    (h : ∀ i < f.natDegree, A (B ((A^i) x)) = B (A ((A^i) x))) :
    aeval A f (B x) = B (aeval A f x) := by
  rw [eval_apply,eval_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,move_power A B x i (fun j hj => h j (by
    simp only [Finset.mem_range] at hi; omega))]

/-- At the boundary of the box, the leading coefficient can be divided out. -/
theorem top_power (A : Module.End F V) (f : F[X]) (hf : 0 < f.natDegree)
    (x : V) (h : aeval A f x = 0) (U : Submodule F V)
    (hu : ∀ i < f.natDegree, (A^i) x ∈ U) :
    (A^f.natDegree) x ∈ U := by
  have hn : f ≠ 0 := by intro e; simp [e] at hf
  have hc : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
  apply (U.smul_mem_iff hc).mp
  rw [eval_apply,Finset.sum_range_succ] at h
  rw [eq_neg_of_add_eq_zero_right h]
  exact U.neg_mem (U.sum_mem fun i hi => U.smul_mem _ (hu i (Finset.mem_range.mp hi)))

variable [FiniteDimensional F V]

def loss (U : Submodule F V) := finrank F V - finrank F U

theorem loss_ker (A : Module.End F V) : loss (ker A) = rk A := by
  have h := A.finrank_range_add_finrank_ker
  unfold loss rk
  omega

theorem loss_inf (U W : Submodule F V) : loss (U ⊓ W) ≤ loss U + loss W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h' := Submodule.finrank_le (U ⊔ W : Submodule F V)
  unfold loss
  omega

theorem loss_comap (A : Module.End F V) (U : Submodule F V) : loss (U.comap A) ≤ loss U := by
  obtain ⟨L,hL⟩ := U.exists_isCompl
  let E := L.projection U hL.symm
  have he : ker E = U := Submodule.ker_projection hL.symm
  have eq : ker (E * A) = U.comap A := by
    change ker (E.comp A) = _
    rw [LinearMap.ker_comp,he]
  rw [← eq,← he,loss_ker,loss_ker]
  exact rk_mul_left _ _

theorem loss_iInf {n k : ℕ} (W : Fin n → Submodule F V)
    (h : ∀ i, loss (W i) ≤ k) : loss (⨅ i, W i) ≤ n * k := by
  induction n with
  | zero =>
    have h0 : (⨅ i, W i) = ⊤ := top_unique (le_iInf fun i => Fin.elim0 i)
    rw [h0]
    simp [loss]
  | succ n ih =>
    have he : (⨅ i, W i) = W 0 ⊓ (⨅ i : Fin n, W i.succ) := by
      refine le_antisymm (le_inf (iInf_le W 0) (le_iInf fun i => iInf_le W i.succ)) ?_
      refine le_iInf ?_
      intro i
      cases i using Fin.cases with
      | zero => exact inf_le_left
      | succ j => exact inf_le_right.trans (iInf_le _ j)
    rw [he, Nat.succ_mul, add_comm (n*k) k]
    exact (loss_inf _ _).trans (Nat.add_le_add (h 0)
      (ih (fun i => W i.succ) (fun i => h _)))

theorem loss_box (A B : Module.End F V) (a b : ℕ) (U : Submodule F V) :
    loss (box A B a b U) ≤ a * b * loss U := by
  rw [Nat.mul_assoc]
  exact loss_iInf _ (fun i => loss_iInf _ (fun j => loss_comap _ _))

/-- A rectangular test gives an invariant common kernel inside an arbitrary
prescribed subspace. The cost is proportional to the area of the rectangle. -/
theorem point_core (A B : Module.End F V) (f g : F[X]) (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) (U : Submodule F V) :
    ∃ W : Submodule F V,
      W ≤ ker (aeval A f) ⊓ ker (aeval B g) ∧ W ≤ U ∧
      (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) ∧
      (∀ x ∈ W, A (B x) = B (A x)) ∧
      finrank F (ker (aeval A f) ⊓ ker (aeval B g) : Submodule F V) ≤
        finrank F W + f.natDegree * g.natDegree * (rk (br A B) + loss U) := by
  let M := ker (aeval A f) ⊓ ker (aeval B g)
  let C := ker (br A B) ⊓ U
  let Z := box A B f.natDegree g.natDegree C
  let W := M ⊓ Z
  have grid (x : V) (hx : x ∈ W) (i : ℕ) (hi : i < f.natDegree)
      (j : ℕ) (hj : j < g.natDegree) : (A^i) ((B^j) x) ∈ C :=
    mem_box.mp hx.2 i hi j hj
  have comm (x : V) (hx : x ∈ C) : A (B x) = B (A x) :=
    sub_eq_zero.mp (show A (B x) - B (A x) = 0 from hx.1)
  have cin (x : V) (hx : x ∈ W) : x ∈ C := by simpa using grid x hx 0 hf 0 hg
  have row (x : V) (hx : x ∈ W) (j : ℕ) (hj : j ≤ g.natDegree) :
      aeval A f ((B^j) x) = 0 := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact hx.1.1
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,
        eval_move A B _ f (fun i hi => comm _ (grid x hx i hi j hj)),
        ih (by omega),map_zero]
  have swap (x : V) (hx : x ∈ W) (j : ℕ) (hj : j ≤ g.natDegree) :
      (B^j) (A x) = A ((B^j) x) := by
    apply move_power
    intro i hi
    have h : (B^i) x ∈ C := by simpa using grid x hx 0 hf i (hi.trans_le hj)
    exact (comm _ h).symm
  refine ⟨W,inf_le_left,fun x hx => (cin x hx).2,?_,?_,fun x hx => comm _ (cin x hx),?_⟩
  · intro x hx
    refine ⟨⟨?_,?_⟩,mem_box.mpr ?_⟩
    · change aeval A f (A x) = 0
      rw [eval_move A A x f (fun _ _ => rfl),show aeval A f x = 0 from hx.1.1,map_zero]
    · change aeval B g (A x) = 0
      rw [eval_move B A x g (fun i hi => (comm _ (by simpa using grid x hx 0 hf i hi)).symm),
        show aeval B g x = 0 from hx.1.2,map_zero]
    intro i hi j hj
    rw [swap x hx j hj.le,← mul_apply_eq_comp,← pow_succ]
    by_cases h : i+1 < f.natDegree
    · exact grid x hx _ h _ hj
    · rw [show i+1 = f.natDegree by omega]
      exact top_power A f hf _ (row x hx j hj.le) C (fun k hk => grid x hx k hk j hj)
  · intro x hx
    refine ⟨⟨?_,?_⟩,mem_box.mpr ?_⟩
    · simpa using row x hx 1 hg
    · change aeval B g (B x) = 0
      rw [eval_move B B x g (fun _ _ => rfl),show aeval B g x = 0 from hx.1.2,map_zero]
    intro i hi j hj
    rw [← mul_apply_eq_comp (B^j) B,← pow_succ]
    by_cases h : j+1 < g.natDegree
    · exact grid x hx _ hi _ h
    · rw [show j+1 = g.natDegree by omega]
      exact top_power B g hg x hx.1.2 (C.comap (A^i)) (fun k hk => grid x hx i hi k hk)
  · have hU : loss C ≤ rk (br A B) + loss U := by
      rw [← loss_ker]
      exact loss_inf _ _
    have hZ : loss Z ≤ f.natDegree * g.natDegree * (rk (br A B) + loss U) :=
      (loss_box _ _ _ _ _).trans (Nat.mul_le_mul_left _ hU)
    have hW : loss W ≤ loss M + loss Z := loss_inf _ _
    have hM := Submodule.finrank_le M
    change finrank F M ≤ _
    unfold loss at hW
    unfold loss at hZ ⊢
    omega

end RankRepair.Projection

