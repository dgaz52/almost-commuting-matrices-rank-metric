module
public import Repair.RectangleDomain
public import Repair.RectangleModel

/-!
# Rank cost of closing disjoint rectangular arrays

The estimates compare maps into the full ambient space. No projection of
the original operator onto a rectangle enters the comparison.
-/

@[expose] public section
noncomputable section
namespace RankRepair
open Module LinearMap

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {a b k : ℕ} {A B : Module.End F V}

private theorem rect_rank_bound {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (D : (I → F) →ₗ[F] V) (e : J → I) (hinj : Function.Injective e)
    (h : ∀ j, D (Pi.single (e j) 1) = 0) :
    finrank F (LinearMap.range D) + Fintype.card J ≤ Fintype.card I := by
  let u : J → LinearMap.ker D := fun j => ⟨Pi.single (e j) 1, h j⟩
  have hlin : LinearIndependent F u :=
    LinearIndependent.of_comp (LinearMap.ker D).subtype
      ((Pi.linearIndependent_single_one I F).comp e hinj)
  have hj := hlin.fintype_card_le_finrank
  have hd := D.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hd
  omega

/-- Vectors in the arrays, with the generator index first. -/
def rectVectors (v : Fin k → rectDomain (a+1) (b+1) A B) (i : Fin k × RectIndex a b) :=
  rectRestricted (a+1) (b+1) A B i.2 (v i.1)

/-- The linear map sending the monomial bases of all copies to the arrays. -/
def rectMap (v : Fin k → rectDomain (a+1) (b+1) A B) :
    (Fin k × RectIndex a b → F) →ₗ[F] V :=
  Fintype.linearCombination F (rectVectors v)

theorem rectMap_single (v : Fin k → rectDomain (a+1) (b+1) A B)
    (t : Fin k) (i : Fin (a+1)) (j : Fin (b+1)) :
    rectMap v (Pi.single (t, i, j) 1) = (A ^ i.val) ((B ^ j.val) (v t).val) := by
  rw [rectMap, Fintype.linearCombination_apply_single, one_smul]
  rfl

theorem rect_cost_x (R : RectModel F a b)
    (v : Fin k → rectDomain (a+1) (b+1) A B) :
    finrank F (LinearMap.range (A.comp (rectMap v) -
      (rectMap v).comp (rectCopies k R.X))) ≤ k * (b+1) := by
  let e : Fin k × Fin a × Fin (b+1) → Fin k × RectIndex a b :=
    fun t => (t.1, t.2.1.castSucc, t.2.2)
  have he : Function.Injective e := by
    rintro ⟨s,i,j⟩ ⟨t,l,m⟩ h
    simpa [e] using h
  have h := rect_rank_bound (A.comp (rectMap v) -
    (rectMap v).comp (rectCopies k R.X)) e he (by
      rintro ⟨s,i,j⟩
      simp only [e, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [rectCopies_single R.X s _ _ (R.xstep i j), rectMap_single, rectMap_single]
      simp [pow_succ'])
  simp only [RectIndex, Fintype.card_prod, Fintype.card_fin] at h
  rw [Nat.add_mul a, one_mul, Nat.mul_add k] at h
  omega

theorem rect_cost_y (R : RectModel F a b)
    (v : Fin k → rectDomain (a+1) (b+1) A B) :
    finrank F (LinearMap.range (B.comp (rectMap v) -
      (rectMap v).comp (rectCopies k R.Y))) ≤ k * (a+1) := by
  let e : Fin k × Fin (a+1) × Fin b → Fin k × RectIndex a b :=
    fun t => (t.1, t.2.1, t.2.2.castSucc)
  have he : Function.Injective e := by
    rintro ⟨s,i,j⟩ ⟨t,l,m⟩ h
    simpa [e] using h
  have h := rect_rank_bound (B.comp (rectMap v) -
    (rectMap v).comp (rectCopies k R.Y)) e he (by
      rintro ⟨s,i,j⟩
      simp only [e, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [rectCopies_single R.Y s _ _ (R.ystep i j), rectMap_single, rectMap_single]
      exact sub_eq_zero.mpr (rect_reorder _ _ A B (v s) i.val j.val i.isLt (by omega)))
  simp only [RectIndex, Fintype.card_prod, Fintype.card_fin] at h
  rw [Nat.mul_add (a+1) b, mul_one, Nat.mul_add k] at h
  omega

variable [FiniteDimensional F V]

/-- Extending an exact model by the identity on a complement charges only its codimension. -/
theorem rect_extend {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (E : U →ₗ[F] V) (hinj : Function.Injective E) (X Y : Module.End F U)
    (hXY : Commute X Y) (A B : Module.End F V) :
    ∃ A' B' : Module.End F V, Commute A' B' ∧
      A'.comp E = E.comp X ∧ B'.comp E = E.comp Y ∧
      (IsUnit X → IsUnit A') ∧ (IsUnit Y → IsUnit B') ∧
      finrank F (LinearMap.range (A - A')) + finrank F U ≤
        finrank F V + finrank F (LinearMap.range (A.comp E - E.comp X)) ∧
      finrank F (LinearMap.range (B - B')) + finrank F U ≤
        finrank F V + finrank F (LinearMap.range (B.comp E - E.comp Y)) := by
  obtain ⟨P, hp⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hp' : ∀ x, P (E x) = x := fun x => LinearMap.congr_fun hp x
  let lift (Z : Module.End F U) := (E.comp Z).comp P + (LinearMap.id - E.comp P)
  have hlift (Z W : Module.End F U) : lift (Z * W) = lift Z * lift W := by
    apply LinearMap.ext
    intro x
    simp [lift, hp']
  have hlift_one : lift 1 = 1 := by
    apply LinearMap.ext
    intro x
    simp [lift]
  have hunit (Z : Module.End F U) (h : IsUnit Z) : IsUnit (lift Z) := by
    obtain ⟨u, rfl⟩ := h
    refine ⟨⟨_, lift (↑u⁻¹), ?_, ?_⟩, rfl⟩
    · rw [← hlift, Units.mul_inv, hlift_one]
    · rw [← hlift, Units.inv_mul, hlift_one]
  have hcomp (Z : Module.End F U) : (lift Z).comp E = E.comp Z := by
    ext x
    simp [lift, hp']
  have hcost (T : Module.End F V) (Z : Module.End F U) :
      finrank F (LinearMap.range (T - lift Z)) + finrank F U ≤
        finrank F V + finrank F (LinearMap.range (T.comp E - E.comp Z)) := by
    let S := LinearMap.ker (T.comp E - E.comp Z)
    have hmap : ∀ x : S, E x.val ∈ LinearMap.ker (T - lift Z) := by
      intro x
      change (T - lift Z) (E x.val) = 0
      rw [LinearMap.sub_apply, ← LinearMap.comp_apply (lift Z) E, hcomp]
      exact x.property
    let g : S →ₗ[F] LinearMap.ker (T - lift Z) := (E.comp S.subtype).codRestrict _ hmap
    have hg : Function.Injective g := by
      intro x y h
      exact Subtype.ext (hinj (congrArg (fun z : LinearMap.ker (T - lift Z) => z.val) h))
    have hh := LinearMap.finrank_le_finrank_of_injective hg
    dsimp [S] at hh
    have h₁ := (T - lift Z).finrank_range_add_finrank_ker
    have h₂ := (T.comp E - E.comp Z).finrank_range_add_finrank_ker
    omega
  refine ⟨lift X, lift Y, ?_, hcomp X, hcomp Y, hunit X, hunit Y, hcost A X, hcost B Y⟩
  exact show lift X * lift Y = lift Y * lift X by rw [← hlift, ← hlift, hXY.eq]

end RankRepair
