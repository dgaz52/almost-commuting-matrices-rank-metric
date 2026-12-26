module

public import Repair.CurveArrays
public import Repair.Packing

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

variable {ι : Type} [Fintype ι] [Nonempty ι] [FiniteDimensional F V]

/-- Descending induction. Every choice is taken modulo the **whole** preceding family. -/
theorem curve_pack_from (P : End F V) (Z : Submodule F V) (A : ι → End F V)
    (J l z : ℕ) (hz : finrank F V ≤ finrank F Z + z)
    (hker : ∀ c : ι → F, c ≠ 0 →
      finrank F (ker P ⊓ ker (∑ a, c a • A a) : Submodule F V) ≤ l)
    (hmove : ∀ (x : V), x ∈ Z → ∀ a k, k ≤ J →
      (P ^ k) (A a x) = A a ((P ^ k) x))
    (k : ℕ) (hk : k ≤ J) :
    ∃ (γ : Type) (_ : Fintype γ) (height : γ → ℕ) (v : γ → V),
      (∀ i, k < height i ∧ height i ≤ J ∧ v i ∈ Z ∧ (P ^ height i) (v i) = 0) ∧
      LinearIndependent F (fun i : γ × ι => A i.2 ((P ^ (height i.1 - 1)) (v i.1))) ∧
      finrank F (ker (P ^ J)) ≤ finrank F (ker (P ^ k)) +
        (∑ i, (height i - k)) * Fintype.card ι + (J-k) * (l+z+Fintype.card ι) := by
  classical
  induction hk using Nat.decreasingInduction with
  | self =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim,
      linearIndependent_empty_type, ?_⟩
    simp
  | of_succ k hk ih =>
    obtain ⟨γ, inst, height, v, hv, hb, hsize⟩ := ih
    let _ := inst
    let C := chainBottom P k
    let S := ker (P ^ (k+1)) ⊓ Z
    have hm (x : V) (hx : x ∈ Z) (a : ι) {m : ℕ} (hm : 0 < m) (hmJ : m ≤ J)
        (hpx : (P ^ m) x = 0) :
        A a ((P ^ (m-1)) x) ∈ chainBottom P (m-1) := by
      refine ⟨A a x, ?_, hmove x hx a _ (by omega)⟩
      change (P ^ (m-1+1)) (A a x) = 0
      rw [Nat.sub_add_cancel hm, hmove x hx a _ hmJ, hpx, map_zero]
    let b (i : γ × ι) : C := ⟨A i.2 ((P ^ (height i.1-1)) (v i.1)), by
      obtain ⟨h1,h2,h3,h4⟩ := hv i.1
      exact chainBottom_anti P (show k ≤ height i.1-1 by omega)
        (hm _ h3 _ (by omega) h2 h4)⟩
    have hb' : LinearIndependent F b := LinearIndependent.of_comp C.subtype hb
    let T (a : ι) : S →ₗ[F] C := ((A a).comp (P ^ k)).domRestrict S |>.codRestrict C
      (fun x => hm x.val x.property.2 a (m := k+1) (Nat.succ_pos k) hk x.property.1)
    have hr := curve_stage_rank P Z A k l z hz hker T (fun _ _ => rfl)
    let H := Submodule.span F (Set.range b)
    obtain ⟨m, w, hw, hcount⟩ := packing T H (l+z) hr
    let u (i : Fin m × ι) := T i.2 (w i.1)
    let ht := Sum.elim height (fun _ : Fin m => k+1)
    let vec := Sum.elim v (fun i : Fin m => (w i).val)
    refine ⟨γ ⊕ Fin m, inferInstance, ht, vec, ?_, ?_, ?_⟩
    · intro i
      cases i with
      | inl i =>
        obtain ⟨h1,h2,h3,h4⟩ := hv i
        exact ⟨Nat.lt_of_succ_lt h1,h2,h3,h4⟩
      | inr i =>
        exact ⟨Nat.lt_succ_self _,hk,(w i).property.2,(w i).property.1⟩
    · have h := curve_step_merge C b u hb' hw
      convert h using 1
      funext ⟨i,a⟩
      cases i <;> rfl
    · have hh : finrank F H = Fintype.card γ * Fintype.card ι := by
        exact (finrank_span_eq_card hb').trans (Fintype.card_prod _ _)
      have hor := chainBottom_finrank P k
      change finrank F C + _ = _ at hor
      dsimp only [ht]
      rw [curve_height_step height k m (fun i => Nat.lt_of_succ_lt (hv i).1),
        show J-k = J-(k+1)+1 by omega, add_mul, add_mul, add_mul, one_mul]
      omega


/-- Pack and lift all arrays simultaneously. Every row uses the same space Z. -/
theorem curve_pack (P : End F V) (Z : Submodule F V) (A : ι → End F V)
    (J l z : ℕ) (hz : finrank F V ≤ finrank F Z + z)
    (hker : ∀ c : ι → F, c ≠ 0 →
      finrank F (ker P ⊓ ker (∑ a, c a • A a) : Submodule F V) ≤ l)
    (hmove : ∀ (x : V), x ∈ Z → ∀ a k, k ≤ J →
      (P ^ k) (A a x) = A a ((P ^ k) x)) :
    ∃ (γ : Type) (_ : Fintype γ) (height : γ → ℕ) (v : γ → V),
      (∀ i, 0 < height i ∧ height i ≤ J ∧ v i ∈ Z ∧ (P ^ height i) (v i) = 0) ∧
      LinearIndependent F (curveCells P A height v) ∧
      Submodule.span F (Set.range (curveCells P A height v)) ≤ ker (P ^ J) ∧
      finrank F (ker (P ^ J)) ≤
        finrank F (Submodule.span F (Set.range (curveCells P A height v))) +
        J * (l+z+Fintype.card ι) := by
  obtain ⟨γ, inst, height, v, hv, hb, hsize⟩ :=
    curve_pack_from P Z A J l z hz hker hmove 0 (Nat.zero_le _)
  have hker0 : ker (P ^ 0) = ⊥ := by rw [pow_zero]; exact LinearMap.ker_id
  rw [hker0] at hsize
  refine ⟨γ, inst, height, v, hv, curve_array_lift P Z A J _ height v hmove hv hb ?_⟩
  simpa using hsize

end RankRepair
