module
public import Mathlib

@[expose] public section

/-! Linear selection over arbitrary fields, following the selection argument in
the rank repair manuscript, after Meshulam and Šemrl. -/

namespace RankRepair
open Module LinearMap

variable {F U V C : Type} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [AddCommGroup C] [Module F C]
  [FiniteDimensional F C] [FiniteDimensional F U] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
private theorem pencil [Infinite F] (A B : C →ₗ[F] V) (ha : Function.Injective A) :
    ∃ t : F, Function.Injective (B - t • A) := by
  obtain ⟨P,hP⟩ := A.exists_leftInverse_of_injective (ker_eq_bot.mpr ha)
  obtain ⟨t,ht⟩ := (Module.End.finite_hasEigenvalue (P.comp B)).exists_notMem
  refine ⟨t, ker_eq_bot.mp (ker_eq_bot'.mpr ?_)⟩
  intro x hx
  by_contra hn
  apply ht
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hn⟩
  have h := congrArg P (sub_eq_zero.mp (show B x - t • A x = 0 from hx))
  have e : P (A x) = x := LinearMap.congr_fun hP x
  rw [map_smul,e] at h
  exact h

omit [FiniteDimensional F V] in
private theorem pencil_range [Infinite F] (A B : C →ₗ[F] V) (c : C) (hc : A c = 0)
    (hm : ∀ t : F, finrank F (range (B - t • A)) ≤ finrank F (range A)) :
    B c ∈ range A := by
  by_contra hz
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hs (x : range A) : A (S x) = x := congrArg Subtype.val (LinearMap.congr_fun hS x)
  let L : (range A × F) →ₗ[F] V :=
    A.range.subtype.coprod (LinearMap.id.smulRight (B c))
  have hL : Function.Injective L := by
    rw [← ker_eq_bot,ker_eq_bot']
    rintro ⟨x,b⟩ he
    change (x : V) + b • B c = 0 at he
    by_cases hb : b = 0
    · subst b
      simp only [zero_smul,add_zero] at he
      exact Prod.ext (Subtype.ext he) rfl
    · exfalso
      apply hz
      have hx : b • B c ∈ range A := by
        rw [eq_neg_of_add_eq_zero_right he]
        exact (range A).neg_mem x.property
      simpa [hb] using (range A).smul_mem b⁻¹ hx
  let D := (B.comp S).comp (LinearMap.fst F (range A) F)
  obtain ⟨t,ht⟩ := pencil L D hL
  have inc : range (D - t • L) ≤ range (B - t • A) := by
    rintro _ ⟨⟨x,b⟩,rfl⟩
    refine ⟨S x - (t*b) • c, ?_⟩
    change B _ - t • A _ = B (S x) - t • ((x : V) + b • B c)
    rw [map_sub,map_sub,map_smul,map_smul,hc,hs,smul_zero,sub_zero,smul_add,smul_smul]
    abel
  have h := (Submodule.finrank_mono inc).trans (hm t)
  rw [finrank_range_of_inj ht, Module.finrank_prod, Module.finrank_self] at h
  omega

omit [FiniteDimensional F U] [FiniteDimensional F V] in
private theorem selectInfinite [Infinite F] (E : U →ₗ[F] C →ₗ[F] V)
    (h : ∀ c : C, c ≠ 0 → finrank F C ≤ finrank F (range (E.flip c))) :
    ∃ v, Function.Injective (E v) := by
  classical
  let P (n : ℕ) := ∃ v, finrank F (range (E v)) = n
  obtain ⟨v,hv⟩ : P (Nat.findGreatest P (finrank F C)) :=
    Nat.findGreatest_spec (E 0).finrank_range_le ⟨0,rfl⟩
  have hm (w : U) : finrank F (range (E w)) ≤ finrank F (range (E v)) := by
    rw [hv]
    exact Nat.le_findGreatest (E w).finrank_range_le ⟨w,rfl⟩
  refine ⟨v, ker_eq_bot.mp (ker_eq_bot'.mpr ?_)⟩
  intro c hc
  by_contra hn
  have inc : range (E.flip c) ≤ range (E v) := by
    rintro _ ⟨w,rfl⟩
    apply pencil_range (E v) (E w) c hc
    intro t
    rw [← map_smul, ← map_sub]
    exact hm _
  have hh := (h c hn).trans (Submodule.finrank_mono inc)
  have hd := (E v).finrank_range_add_finrank_ker
  have hk : 0 < finrank F (ker (E v)) :=
    Nat.pos_of_ne_zero (fun he => hn (ker_eq_bot'.mp (Submodule.finrank_eq_zero.mp he) c hc))
  omega

omit [FiniteDimensional F V] in
private theorem selectFinite [Finite F] (E : U →ₗ[F] C →ₗ[F] V)
    (h : ∀ c : C, c ≠ 0 → finrank F C ≤ finrank F (range (E.flip c))) :
    ∃ v, Function.Injective (E v) := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofEquiv _ (Module.finBasis F U).equivFun.toEquiv.symm
  let := Fintype.ofEquiv _ (Module.finBasis F C).equivFun.toEquiv.symm
  let I := {c : C // c ≠ 0}
  let K := fun c : I => ker (E.flip c.val)
  let (c : I) : Fintype (K c) := Fintype.ofFinite _
  by_contra! hbad
  let f : (Σ c : I, K c) → U := fun p => p.2.val
  have hf : Function.Surjective f := by
    intro u
    obtain ⟨c, hc, hn⟩ : ∃ c : C, E u c = 0 ∧ c ≠ 0 := by
      simpa only [← ker_eq_bot,ker_eq_bot',not_forall,not_imp,exists_prop] using hbad u
    exact ⟨⟨⟨c,hn⟩,u,hc⟩,rfl⟩
  have hc : Fintype.card I < Fintype.card C := Fintype.card_subtype_lt (x := 0) (by simp)
  have hb (c : I) : Fintype.card (K c) * Fintype.card C ≤ Fintype.card U := by
    rw [Module.card_eq_pow_finrank (K:=F),Module.card_eq_pow_finrank (K:=F) (V:=C),
      Module.card_eq_pow_finrank (K:=F) (V:=U),← pow_add]
    apply Nat.pow_le_pow_right Fintype.card_pos
    have := (E.flip c.val).finrank_range_add_finrank_ker
    have hh := h c.val c.property
    dsimp [K]
    omega
  have hle := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_sigma] at hle
  have he := Nat.mul_le_mul_right (Fintype.card C) hle
  rw [Finset.sum_mul] at he
  have hd := he.trans (Finset.sum_le_sum (fun c _ => hb c))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hd
  exact (not_lt_of_ge hd) (by rw [mul_comm (Fintype.card I)]; exact Nat.mul_lt_mul_of_pos_left hc Fintype.card_pos)

omit [FiniteDimensional F V] in
theorem selectLinear (E : U →ₗ[F] C →ₗ[F] V)
    (h : ∀ c : C, c ≠ 0 → finrank F C ≤ finrank F (range (E.flip c))) :
    ∃ v, Function.Injective (E v) := by
  cases finite_or_infinite F with
  | inl hf => exact selectFinite E h
  | inr hi => exact selectInfinite E h
end RankRepair
