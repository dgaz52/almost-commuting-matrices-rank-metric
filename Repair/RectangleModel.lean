module
public import Mathlib

/-!
# Rectangular shift models

A model on a rectangle of side lengths a + 1 and b + 1 only prescribes
the two interior actions. This includes cyclic shifts and arbitrary
commuting boundary conditions from a rectangular quotient.
-/

@[expose] public section
noncomputable section
namespace RankRepair
open Module LinearMap

abbrev RectIndex (a b : ℕ) := Fin (a + 1) × Fin (b + 1)

structure RectModel (F : Type) [Field F] (a b : ℕ) where
  X : Module.End F (RectIndex a b → F)
  Y : Module.End F (RectIndex a b → F)
  comm : Commute X Y
  xstep : ∀ i : Fin a, ∀ j : Fin (b + 1),
    X (Pi.single (i.castSucc, j) 1) = Pi.single (i.succ, j) 1
  ystep : ∀ i : Fin (a + 1), ∀ j : Fin b,
    Y (Pi.single (i, j.castSucc) 1) = Pi.single (i, j.succ) 1

variable {F : Type} [Field F] {a b k : ℕ}

/-- A concrete model for every pair of positive side lengths over every field. -/
def cyclicRect (F : Type) [Field F] (a b : ℕ) : RectModel F a b where
  X := LinearMap.pi fun i => LinearMap.proj (i.1 - 1, i.2)
  Y := LinearMap.pi fun i => LinearMap.proj (i.1, i.2 - 1)
  comm := by rfl
  xstep := by
    intro i j
    ext ⟨r, s⟩
    change (Pi.single (i.castSucc, j) 1 : RectIndex a b → F) (r - 1, s) = _
    simp [Pi.single_apply, sub_eq_iff_eq_add]
  ystep := by
    intro i j
    ext ⟨r, s⟩
    change (Pi.single (i, j.castSucc) 1 : RectIndex a b → F) (r, s - 1) = _
    simp [Pi.single_apply, sub_eq_iff_eq_add]

/-- Apply the same operator independently on each copy. -/
def rectCopies (k : ℕ) {I : Type} (T : Module.End F (I → F)) :
    Module.End F (Fin k × I → F) where
  toFun f n := T (fun i => f (n.1, i)) n.2
  map_add' f g := by
    funext n
    change T ((fun i => f (n.1, i)) + (fun i => g (n.1, i))) n.2 = _
    rw [map_add]
    rfl
  map_smul' r f := by
    funext n
    change T (r • fun i => f (n.1, i)) n.2 = _
    rw [map_smul]
    rfl

theorem rectCopies_commute {I : Type} {X Y : Module.End F (I → F)} (h : Commute X Y) :
    Commute (rectCopies k X) (rectCopies k Y) := by
  apply LinearMap.ext
  intro v
  funext n
  exact congrFun (LinearMap.congr_fun h.eq (fun i => v (n.1, i))) n.2

theorem rectCopies_single {I : Type} [DecidableEq I] (T : Module.End F (I → F))
    (t : Fin k) (i j : I) (h : T (Pi.single i 1) = Pi.single j 1) :
    rectCopies k T (Pi.single (t, i) 1) = Pi.single (t, j) 1 := by
  funext ⟨s, l⟩
  change T (fun r => (Pi.single (t, i) 1 : Fin k × I → F) (s, r)) l = _
  by_cases hs : s = t
  · subst s
    have he : (fun r => (Pi.single (t, i) 1 : Fin k × I → F) (t, r)) = Pi.single i 1 := by
      funext r
      simp [Pi.single_apply]
    rw [he, h]
    simp [Pi.single_apply]
  · have he : (fun r => (Pi.single (t, i) 1 : Fin k × I → F) (s, r)) = 0 := by
      funext r
      simp [hs]
    rw [he, map_zero]
    simp [hs]

/-- Direct sums preserve every polynomial relation and every unit. -/
def rectCopiesHom (F : Type) [Field F] (k : ℕ) (I : Type) :
    Module.End F (I → F) →ₐ[F] Module.End F (Fin k × I → F) where
  toFun := rectCopies k
  map_one' := by rfl
  map_zero' := by rfl
  map_add' _ _ := by rfl
  map_mul' _ _ := by rfl
  commutes' _ := by rfl

theorem rectCopies_unit {I : Type} {T : Module.End F (I → F)} (h : IsUnit T) :
    IsUnit (rectCopies k T) := h.map (rectCopiesHom F k I)

theorem cyclicRect_X_unit (F : Type) [Field F] (a b : ℕ) :
    IsUnit (cyclicRect F a b).X := by
  let S : Module.End F (RectIndex a b → F) :=
    LinearMap.pi fun i => LinearMap.proj (i.1 + 1, i.2)
  refine ⟨⟨_, S, ?_, ?_⟩, rfl⟩
  · apply LinearMap.ext
    intro f
    funext ⟨i,j⟩
    change f (i - 1 + 1, j) = f (i, j)
    rw [sub_add_cancel]
  · apply LinearMap.ext
    intro f
    funext ⟨i,j⟩
    change f (i + 1 - 1, j) = f (i, j)
    rw [add_sub_cancel_right]

theorem cyclicRect_Y_unit (F : Type) [Field F] (a b : ℕ) :
    IsUnit (cyclicRect F a b).Y := by
  let S : Module.End F (RectIndex a b → F) :=
    LinearMap.pi fun i => LinearMap.proj (i.1, i.2 + 1)
  refine ⟨⟨_, S, ?_, ?_⟩, rfl⟩
  · apply LinearMap.ext
    intro f
    funext ⟨i,j⟩
    change f (i, j - 1 + 1) = f (i, j)
    rw [sub_add_cancel]
  · apply LinearMap.ext
    intro f
    funext ⟨i,j⟩
    change f (i, j + 1 - 1) = f (i, j)
    rw [add_sub_cancel_right]

end RankRepair
