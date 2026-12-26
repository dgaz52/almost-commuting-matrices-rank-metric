/-
Copyright (c) 2026 David Ganz. All rights reserved.
-/
module
public import Repair.ProjectionFlags
public import Repair.RectangleClosure

@[expose] public section
noncomputable section
namespace RankRepair.Projection

open Module LinearMap

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- The complementary compression is defined on the kernel of the projection. -/
def compress (E : Module.End F V) (he : E*E=E) (A : Module.End F V) :
    Module.End F (ker E) :=
  (((1-E)*A).domRestrict (ker E)).codRestrict (ker E) (by
    intro x
    change E (A x - E (A x)) = 0
    rw [map_sub,show E (E (A x)) = E (A x) from DFunLike.congr_fun he _,sub_self])

theorem compress_apply (E : Module.End F V) (he : E*E=E) (A : Module.End F V) (x : ker E) :
    (compress E he A x).val = A x - E (A x) := rfl

theorem error_apply (E : Module.End F V) (he : E*E=E) (A : Module.End F V) (x : ker E) :
    (compress E he A x).val = A x - br E A x := by
  rw [compress_apply]
  change _ = A x - (E (A x) - A (E x))
  rw [show E x = 0 from x.property,map_zero,sub_zero]

variable [FiniteDimensional F V]

def defect (A B : Module.End F V) (p q : Bool) : ℕ :=
  rk (br A B) + flagLoss A p + flagLoss B q

theorem loss_pre (U : Submodule F V) (T : Module.End F V) :
    loss (ker (T.domRestrict U)) ≤ rk T := by
  have h := (T.domRestrict U).finrank_range_add_finrank_ker
  have h' : finrank F (LinearMap.range (T.domRestrict U)) ≤ rk T :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range U.subtype T)
  unfold loss
  omega

theorem dim_pre (U : Submodule F V) (T : Module.End F V) :
    finrank F (ker (T.domRestrict U)) ≤ finrank F (ker T) := by
  rw [← Submodule.finrank_map_subtype_eq U]
  apply Submodule.finrank_mono
  rintro _ ⟨v,hv,rfl⟩
  exact hv

theorem br_compress (A B E : Module.End F V) (he : E*E=E) :
    rk (br (compress E he A) (compress E he B)) ≤
      rk (br A B) + rk (br E A) + rk (br E B) := by
  let R := ker E
  let D := ker ((br A B).domRestrict R)
  let X := ker ((br E A).domRestrict R)
  let Y := ker ((br E B).domRestrict R)
  let C := br (compress E he A) (compress E he B)
  have hk : (D ⊓ X) ⊓ Y ≤ ker C := by
    intro x hx
    have ha : br E A x = 0 := hx.1.2
    have hb : br E B x = 0 := hx.2
    have hc : A (B x) = B (A x) := sub_eq_zero.mp (show A (B x) - B (A x) = 0 from hx.1.1)
    apply sub_eq_zero.mpr
    apply Subtype.ext
    change (compress E he A (compress E he B x)).val =
      (compress E he B (compress E he A x)).val
    rw [compress_apply E he A (compress E he B x),compress_apply E he B (compress E he A x),
      error_apply E he B x,error_apply E he A x,
      ha,hb,sub_zero,sub_zero,hc]
  have hh : loss (ker C) ≤ loss ((D ⊓ X) ⊓ Y) :=
    Nat.sub_le_sub_left (Submodule.finrank_mono hk) _
  rw [loss_ker] at hh
  exact hh.trans ((loss_inf _ _).trans (Nat.add_le_add
    ((loss_inf _ _).trans (Nat.add_le_add (loss_pre _ _) (loss_pre _ _))) (loss_pre _ _)))

theorem dim_charge (U W : Submodule F V) :
    finrank F U ≤ finrank F (U ⊓ W : Submodule F V) + loss W := by
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h₄ := Submodule.finrank_le (U ⊔ W : Submodule F V)
  unfold loss
  omega

theorem flag_compress (A E : Module.End F V) (he : E*E=E) (p : Bool) :
    flagLoss (compress E he A) p ≤ flagLoss A p + rk (br E A) := by
  cases p with
  | false => simp [flagLoss]
  | true =>
    simp only [flagLoss,ite_true]
    let R := ker E
    let U := ker (compress E he A)
    let W := ker ((br E A).domRestrict R)
    have hk : U ⊓ W ≤ ker (A.domRestrict R) := by
      intro x hx
      have ha : br E A x = 0 := hx.2
      have hz : compress E he A x = 0 := hx.1
      have h := error_apply E he A x
      rw [hz,ha,sub_zero] at h
      exact h.symm
    have h₁ := (Submodule.finrank_mono hk).trans (dim_pre R A)
    have h₂ : loss W ≤ rk (br E A) := loss_pre R _
    exact (dim_charge U W).trans (Nat.add_le_add h₁ h₂)

theorem compression_bound (A B E : Module.End F V) (he : E*E=E) (p q : Bool)
    {l : ℕ} (hA : rk (br E A) ≤ l) (hB : rk (br E B) ≤ l) :
    defect (compress E he A) (compress E he B) p q ≤ defect A B p q + 4*l := by
  have h₁ := br_compress A B E he
  have h₂ := flag_compress A E he p
  have h₃ := flag_compress B E he q
  unfold defect
  omega

variable {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]

abbrev localErr (A : Module.End F V) (φ : W →ₗ[F] V) (X : Module.End F W) :=
  finrank F (LinearMap.range (A.comp φ - φ.comp X))

omit [FiniteDimensional F V] [FiniteDimensional F W] in
theorem glue_injective (E : Module.End F V) (he : E*E=E) (φ : W →ₗ[F] V)
    (hinj : Function.Injective φ) (hr : LinearMap.range φ ≤ LinearMap.range E) :
    Function.Injective (φ.coprod (ker E).subtype) := by
  have hφ (x : W) : E (φ x) = φ x := by
    obtain ⟨y,hy⟩ := hr (show φ x ∈ LinearMap.range φ from ⟨x,rfl⟩)
    rw [← hy]
    exact DFunLike.congr_fun he _
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  change φ x + u.val = φ y + v.val at h
  have hx := congrArg E h
  rw [map_add,map_add,hφ,hφ,show E u = 0 from u.property,
    show E v = 0 from v.property,add_zero,add_zero] at hx
  obtain rfl := hinj hx
  exact Prod.ext rfl (Subtype.ext (add_left_cancel h))

omit [FiniteDimensional F W] in
theorem unit_prodMap {U : Type} [AddCommGroup U] [Module F U]
    {X : Module.End F W} {Y : Module.End F U} (hx : IsUnit X) (hy : IsUnit Y) :
    IsUnit (X.prodMap Y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  refine ⟨⟨LinearMap.prodMap (↑x) (↑y), LinearMap.prodMap (↑x⁻¹) (↑y⁻¹), ?_, ?_⟩,rfl⟩
  · rw [LinearMap.prodMap_mul,Units.mul_inv,Units.mul_inv,LinearMap.prodMap_one]
  · rw [LinearMap.prodMap_mul,Units.inv_mul,Units.inv_mul,LinearMap.prodMap_one]

omit [FiniteDimensional F W] in
theorem glue_cost (A E : Module.End F V) (he : E*E=E) (φ : W →ₗ[F] V)
    (X : Module.End F W) (U : Module.End F (ker E)) :
    localErr A (φ.coprod (ker E).subtype) (X.prodMap U) ≤
      localErr A φ X + rk (compress E he A - U) + rk (br E A) := by
  let Z := A.comp (ker E).subtype - (ker E).subtype.comp U
  have hz : finrank F (LinearMap.range Z) ≤ rk (compress E he A - U) + rk (br E A) := by
    let D := compress E he A - U
    have hi : LinearMap.range Z ≤ (LinearMap.range D).map (ker E).subtype ⊔
        LinearMap.range (br E A) := by
      rintro _ ⟨x,rfl⟩
      have hx : Z x = (D x).val + br E A x := by
        change A x - (U x).val = ((compress E he A x).val - (U x).val) + br E A x
        rw [error_apply]
        abel
      rw [hx]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨D x,⟨x,rfl⟩,rfl⟩)
        (Submodule.mem_sup_right ⟨x.val,rfl⟩)
    refine (Submodule.finrank_mono hi).trans ((dim_sup _ _).trans ?_)
    rw [Submodule.finrank_map_subtype_eq]
  have hmap : A.comp (φ.coprod (ker E).subtype) -
      (φ.coprod (ker E).subtype).comp (X.prodMap U) = (A.comp φ - φ.comp X).coprod Z := by
    apply LinearMap.ext
    intro x
    simp only [Z,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.coprod_apply,
      LinearMap.prodMap_apply,map_add]
    abel
  unfold localErr
  rw [hmap,LinearMap.range_coprod,Nat.add_assoc]
  exact (dim_sup _ _).trans (Nat.add_le_add_left hz _)

/-- Addition of costs with a full repair on the compressed remainder.
Only the omitted local dimension and one off-diagonal rank are charged. -/
theorem glue (A B E : Module.End F V) (he : E*E=E) (p q : Bool)
    {l : ℕ} (hA : rk (br E A) ≤ l) (hB : rk (br E B) ≤ l)
    (φ : W →ₗ[F] V) (hinj : Function.Injective φ) (hr : LinearMap.range φ ≤ LinearMap.range E)
    (X Y : Module.End F W) (hc : Commute X Y)
    (hX : p = true → IsUnit X) (hY : q = true → IsUnit Y)
    (A' B' : Module.End F (ker E)) (hc' : Commute A' B')
    (hX' : p = true → IsUnit A') (hY' : q = true → IsUnit B') :
    ∃ U V' : Module.End F V, Commute U V' ∧ (p = true → IsUnit U) ∧ (q = true → IsUnit V') ∧
      max (rk (A-U)) (rk (B-V')) ≤
        (rk E - finrank F W) + max (localErr A φ X) (localErr B φ Y) +
        max (rk (compress E he A-A')) (rk (compress E he B-B')) + l := by
  have hcomm : Commute (X.prodMap A') (Y.prodMap B') := by
    show X.prodMap A' * Y.prodMap B' = Y.prodMap B' * X.prodMap A'
    rw [LinearMap.prodMap_mul,LinearMap.prodMap_mul,hc.eq,hc'.eq]
  obtain ⟨U,V',hUV,_,_,hu,hv,ha,hb⟩ := RankRepair.rect_extend _
    (glue_injective E he φ hinj hr) _ _ hcomm A B
  refine ⟨U,V',hUV,fun hp => hu (unit_prodMap (hX hp) (hX' hp)),
    fun hq => hv (unit_prodMap (hY hq) (hY' hq)),?_⟩
  rw [Module.finrank_prod] at ha hb
  have h₁ := glue_cost A E he φ X A'
  have h₂ := glue_cost B E he φ Y B'
  have h₃ := E.finrank_range_add_finrank_ker
  unfold localErr rk at *
  omega

end RankRepair.Projection

