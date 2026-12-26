module

public import Repair.CurveFiber
public import Repair.CurvePacking
public import Repair.RectangleMove

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

open Polynomial
open scoped Polynomial.Bivariate

def curveWidth (J H L : ℕ) := J*H + L + H + 2

/-- Reindex towers as columns of a free module over the coefficient algebra. -/
def curveIndexEquiv {γ : Type} (height : γ → ℕ) (L d : ℕ) :
    (Fin L × (CurveLevels height × Fin d)) ≃ CurveIndices height (Fin L × Fin d) where
  toFun i := ⟨(i.2.1.1, i.1, i.2.2),i.2.1.2⟩
  invFun i := (i.1.2.1, ⟨i.1.1,i.2⟩, i.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [FiniteDimensional F V]

set_option maxHeartbeats 650000 in
/-- Local repair on the kernel of a polynomial power, after bounding the
intersections with the kernels of lower-degree combinations. -/
theorem curve_repair (A B : End F V) (p : F[X][Y]) (J H L l : ℕ)
    (hd : 0 < p.natDegree) (hH : rectWeight p ≤ H) (hL : 2*H < L)
    (hker : ∀ c : Fin L × Fin p.natDegree → F, c ≠ 0 →
      finrank F (ker (ordered A B p) ⊓ ker (∑ i, c i • (A ^ i.1.val * B ^ i.2.val)) :
        Submodule F V) ≤ l) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module F M) (_ : FiniteDimensional F M)
      (φ : M →ₗ[F] V) (A' B' : End F M),
      Function.Injective φ ∧ range φ ≤ ker (ordered A B p ^ J) ∧
      Commute A' B' ∧ IsUnit A' ∧ (p.coeff 0 ≠ 0 → IsUnit B') ∧
      finrank F (ker (ordered A B p ^ J)) ≤ finrank F M +
        J * (l + (curveWidth J H L)^2 * finrank F (range (A * B - B * A)) +
          L * p.natDegree) ∧
      finrank F (range (A.comp φ - φ.comp A')) * L ≤ H * finrank F M ∧
      finrank F (range (B.comp φ - φ.comp B')) * L ≤ H * finrank F M := by
  classical
  let N := curveWidth J H L
  let W : Fin L × Fin p.natDegree → End F V := fun i => A ^ i.1.val * B ^ i.2.val
  let Z := rectDomain N N A B
  let P := ordered A B p
  let _ : NeZero L := ⟨by omega⟩
  let _ : NeZero p.natDegree := ⟨by omega⟩
  have hB : ∀ (k i j : ℕ), k ≤ J → i < L → j < p.natDegree →
      k * rectWeight p + i + j + 1 < N := by
    intro k i j hk hi hj
    have h := Nat.mul_le_mul hk hH
    unfold rectWeight at hH
    dsimp [N,curveWidth]
    omega
  have hm (x : V) (hx : x ∈ Z) (i : Fin L × Fin p.natDegree) (k : ℕ) (hk : k ≤ J) :
      (P ^ k) (W i x) = W i ((P ^ k) x) :=
    ordered_pow_move A B (⟨x,hx⟩ : rectDomain N N A B) p k _ _
      (Nat.lt_of_succ_lt (hB _ _ _ hk i.1.isLt i.2.isLt))
  obtain ⟨γ,inst,height,v,hv,hli,hsub,hsize⟩ :=
    curve_pack P Z W J l _ (rect_domain_loss N N A B) hker hm
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hd
  have hs : (Bivariate.swap p).natDegree ≤ H := by unfold rectWeight at hH; omega
  have hpos : 0 < H := by unfold rectWeight at hH; omega
  obtain ⟨g,hg,hgL,hx,hu,hc⟩ := curve_coefficient_modulus (p.coeff p.natDegree)
    (p.coeff 0) L (by simpa using hp) (by
      have := coeff_natDegree_le_swap p p.natDegree
      have := coeff_natDegree_le_swap p 0
      omega)
  obtain ⟨b,hb⟩ := curve_coefficient_basis g hg L hgL
  let R := AdjoinRoot g
  let I := CurveLevels height × Fin p.natDegree
  let M := I → R
  let e : Basis I R M := Pi.basisFun R I
  let r := b.smulTower e
  let _ : FiniteDimensional F M := Module.Finite.of_basis r
  let E := curveIndexEquiv height L p.natDegree
  let cell := curveCells P W height v
  let φ := r.constr F (cell ∘ E)
  have hφ : Function.Injective φ :=
    r.injective_constr_of_linearIndependent (hli.comp E E.injective)
  have hr : range φ = Submodule.span F (Set.range cell) := by
    rw [show φ = r.constr F (cell ∘ E) from rfl, Basis.constr_range,
      Set.range_comp, E.surjective.range_eq, Set.image_univ]
  have hcell (i : CurveLevels height) (j : Fin p.natDegree) (a : ℕ) (ha : a < L) :
      φ ((AdjoinRoot.root g) ^ a • e (i,j)) =
        (A ^ a) ((B ^ j.val) (levelVector P v i)) := by
    have hh : r (⟨a,ha⟩,i,j) = (AdjoinRoot.root g)^a • e (i,j) := by
      rw [show r = b.smulTower e from rfl, Basis.smulTower_apply, hb]
    rw [← hh]
    exact r.constr_basis F (cell ∘ E) _
  have hstep (i : CurveLevels height) (j : Fin p.natDegree) (a : ℕ) (ha : a < L) :
      B ((A ^ a) ((B ^ j.val) (levelVector P v i))) =
        (A ^ a) ((B ^ (j.val+1)) (levelVector P v i)) := by
    have hh := (hv i.1).2.1
    exact ordered_pow_step A B (⟨v i.1, (hv i.1).2.2.1⟩ : rectDomain N N A B) p
      (height i.1 - 1 - i.2.val) a j.val (hB _ _ _ (by omega) ha j.isLt)
  obtain ⟨A',B',hcomm,hunit,hcond,ha,hb'⟩ :=
    curve_companion_model A B p hd hs hpos (AdjoinRoot.root g) b hb hx
      (by rw [AdjoinRoot.aeval_eq]; exact hu) (fun h => by rw [AdjoinRoot.aeval_eq]; exact hc h)
      e φ v (fun i => (hv i).2.2.2) hcell hstep
  refine ⟨M, inferInstance, inferInstance, inferInstance, φ, A', B', hφ, hr.le.trans hsub,
    hcomm,hunit,hcond,?_,ha,hb'⟩
  have hdim : finrank F M = finrank F (Submodule.span F (Set.range cell)) := by
    rw [← hr]
    exact (LinearEquiv.ofInjective φ hφ).finrank_eq
  rw [hdim, pow_two]
  simpa only [Fintype.card_prod, Fintype.card_fin] using hsize

end RankRepair
