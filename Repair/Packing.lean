module
public import Repair.Selection
@[expose] public section
namespace RankRepair
open Module LinearMap
variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [FiniteDimensional F U] [FiniteDimensional F V]
  {ι : Type} [Fintype ι]

theorem rank_project (H : Submodule F V) (A : U →ₗ[F] V) :
    finrank F (range A) ≤ finrank F (range (H.mkQ.comp A)) + finrank F H := by
  let R := H.mkQ.domRestrict (range A)
  have h : finrank F (ker R) ≤ finrank F H := by
    let g : ker R →ₗ[F] H := ((range A).subtype.comp (ker R).subtype).codRestrict H
      (fun x => (Submodule.Quotient.mk_eq_zero H).mp x.property)
    exact LinearMap.finrank_le_finrank_of_injective (f:=g)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : H => (z : V)) h)))
  rw [range_comp, ← range_domRestrict]
  exact R.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add_left h _)

omit [FiniteDimensional F V] in
theorem selectFamily (T : ι → U →ₗ[F] V)
    (h : ∀ c : ι → F, c ≠ 0 → Fintype.card ι ≤ finrank F (range (∑ i, c i • T i))) :
    ∃ v, LinearIndependent F (fun i => T i v) := by
  let L : (ι → F) →ₗ[F] U →ₗ[F] V := ∑ i, (LinearMap.proj i).smulRight (T i)
  have hl (c : ι → F) : L c = ∑ i, c i • T i := by simp [L, LinearMap.sum_apply]
  obtain ⟨v,hv⟩ := selectLinear L.flip (by
    intro c hc
    change finrank F (ι → F) ≤ finrank F (range (L c))
    rw [hl,Module.finrank_pi]
    exact h c hc)
  refine ⟨v,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc i
  have eq : L.flip v c = L.flip v 0 := by
    rw [map_zero,LinearMap.flip_apply,hl,LinearMap.sum_apply]
    exact hc
  exact congrFun (hv eq) i

omit [FiniteDimensional F V] in
private theorem appendLists {k : ℕ} (A : Fin k × ι → V) (B : ι → V)
    (ha : LinearIndependent F A)
    (hb : LinearIndependent F (fun i => (Submodule.span F (Set.range A)).mkQ (B i))) :
    LinearIndependent F (fun i : Fin (k+1) × ι =>
      Fin.cons (α:=fun _ => ι → V) B (fun j a => A (j,a)) i.1 i.2) := by
  classical
  let W := Submodule.span F (Set.range A)
  rw [Fintype.linearIndependent_iff]
  intro c he
  rw [Fintype.sum_prod_type,Fin.sum_univ_succ] at he
  simp only [Fin.cons_zero,Fin.cons_succ] at he
  have hb0 : ∀ i, c (0,i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hb (fun i => c (0,i))
    have hz : ∀ j, W.mkQ (A j) = 0 :=
      fun j => (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (Set.mem_range_self _))
    simpa only [map_add,map_sum,map_smul,hz,smul_zero,Finset.sum_const_zero,add_zero,map_zero]
      using congrArg W.mkQ he
  simp only [hb0,zero_smul,Finset.sum_const_zero,zero_add] at he
  have ha0 := Fintype.linearIndependent_iff.mp ha (fun i => c (i.1.succ,i.2))
    (by rw [Fintype.sum_prod_type]; exact he)
  rintro ⟨j,i⟩
  cases j using Fin.cases with
  | zero => exact hb0 i
  | succ j => exact ha0 (j,i)

theorem packing [Nonempty ι] (T : ι → U →ₗ[F] V) (H : Submodule F V) (l : ℕ)
    (h : ∀ c : ι → F, c ≠ 0 → finrank F V ≤
      finrank F (range (∑ i, c i • T i)) + l) :
    ∃ (k : ℕ) (v : Fin k → U),
      LinearIndependent F (fun i : Fin k × ι => H.mkQ (T i.2 (v i.1))) ∧
      finrank F V < finrank F H + k * Fintype.card ι + l + Fintype.card ι := by
  classical
  let P (k : ℕ) := ∃ v : Fin k → U, LinearIndependent F
    (fun i : Fin k × ι => H.mkQ (T i.2 (v i.1)))
  have bound {k} (hp : P k) : k ≤ finrank F (V ⧸ H) := by
    obtain ⟨v,hv⟩ := hp
    have hc := hv.fintype_card_le_finrank
    rw [Fintype.card_prod,Fintype.card_fin] at hc
    exact (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans hc
  let k := Nat.findGreatest P (finrank F (V ⧸ H))
  obtain ⟨v,hv⟩ : P k := Nat.findGreatest_spec (Nat.zero_le _) ⟨0,linearIndependent_empty_type⟩
  refine ⟨k,v,hv,?_⟩
  by_contra! he
  let A := fun i : Fin k × ι => H.mkQ (T i.2 (v i.1))
  let W := Submodule.span F (Set.range A)
  have hw : finrank F W ≤ k * Fintype.card ι := by
    have hA := finrank_range_le_card (R:=F) A
    rw [Fintype.card_prod,Fintype.card_fin] at hA
    exact hA
  let L := W.mkQ.comp H.mkQ
  obtain ⟨x,hx⟩ := selectFamily (fun i => L.comp (T i)) (by
    intro c hc
    let S := ∑ i, c i • T i
    have eq : (∑ i, c i • L.comp (T i)) = W.mkQ.comp (H.mkQ.comp S) := by
      ext u
      simp [LinearMap.sum_apply,L,S]
    rw [eq]
    have ha := rank_project H S
    have hb := rank_project W (H.mkQ.comp S)
    have hh : finrank F V ≤ finrank F (range S) + l := h c hc
    omega)
  have hnew : P (k+1) := by
    refine ⟨Fin.cons x v,?_⟩
    convert appendLists A (fun i => H.mkQ (T i x)) hv hx using 1
    funext ⟨j,i⟩
    cases j using Fin.cases <;> simp [A]
  exact (Nat.not_succ_le_self k) (Nat.le_findGreatest (bound hnew) hnew)
end RankRepair
