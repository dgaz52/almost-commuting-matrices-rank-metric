module
public import Repair.Elimination
public import Repair.RectangleProduct
@[expose] public section
noncomputable section
namespace RankRepair
open Polynomial Polynomial.Bivariate Module LinearMap
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def JointTest (A B : End F V) (d l : ℕ) : Prop :=
  ∀ f g : F[X], f ≠ 0 → g ≠ 0 → f.natDegree ≤ d → g.natDegree ≤ d →
    finrank F (ker (aeval A f) ⊓ ker (aeval B g) : Submodule F V) ≤ l

def elimWidth (D : ℕ) := elimSize D + 4*D + 1

theorem joint_eliminate (A B : End F V) (p q : F[X][Y]) (hp : Irreducible p)
    (hq : ¬ p ∣ q) (D : ℕ) (hp₁ : p.natDegree ≤ D) (hp₂ : (swap p).natDegree ≤ D)
    (hq₁ : q.natDegree ≤ D) (hq₂ : (swap q).natDegree ≤ D)
    (l : ℕ) (hjoint : JointTest A B (elimSize D + D) l) :
    finrank F (ker (ordered A B p) ⊓ ker (ordered A B q) : Submodule F V) ≤
      l + (elimWidth D)^2 * finrank F (range (A * B - B * A)) := by
  obtain ⟨f,a,b,hf,hfd,ef,ha,ha',hb,hb'⟩ := eliminateY p q hp hq D hp₁ hp₂ hq₁ hq₂
  have hp' : Irreducible (swap p) := (MulEquiv.irreducible_iff swap.toMulEquiv).mpr hp
  have hq' : ¬ swap p ∣ swap q := by
    intro h
    apply hq
    simpa only [swap_swap_apply] using map_dvd swap h
  obtain ⟨g,u,v,hg,hgd,eg,hu,hu',hv,hv'⟩ := eliminateY (swap p) (swap q) hp' hq' D
    hp₂ (by simpa only [swap_swap_apply]) hq₂ (by simpa only [swap_swap_apply])
  have eg' := congrArg swap eg
  simp only [swap_C,map_add,map_mul,swap_swap_apply] at eg'
  let W := ker (ordered A B p) ⊓ ker (ordered A B q)
  let Z := rectDomain (elimWidth D) (elimWidth D) A B
  have inc : W ⊓ Z ≤ ker (aeval A f) ⊓ ker (aeval B g) := by
    intro x hx
    let z : Z := ⟨x,hx.2⟩
    have e (r s : F[X][Y]) (hr : rectWeight r ≤ elimSize D + D)
        (hs : rectWeight s ≤ elimSize D + D) : ordered A B (r * p + s * q) x = 0 := by
      have ep : rectWeight p ≤ D+D := Nat.add_le_add hp₁ hp₂
      have eq : rectWeight q ≤ D+D := Nat.add_le_add hq₁ hq₂
      rw [ordered_add, LinearMap.add_apply]
      change ordered A B (r*p) z.val + ordered A B (s*q) z.val = 0
      rw [ordered_mul_on A B z r p (by unfold elimWidth; omega),
        ordered_mul_on A B z s q (by unfold elimWidth; omega)]
      rw [show ordered A B p z.val = 0 from hx.1.1, show ordered A B q z.val = 0 from hx.1.2]
      simp
    constructor
    · change aeval A f x = 0
      rw [← ordered_C A B,ef]
      exact e a b (by unfold rectWeight; omega) (by unfold rectWeight; omega)
    · change aeval B g x = 0
      rw [← ordered_map_C A B,eg']
      exact e (swap u) (swap v) (by unfold rectWeight; rw [swap_swap_apply]; omega)
        (by unfold rectWeight; rw [swap_swap_apply]; omega)
  have hl := (Submodule.finrank_mono inc).trans (hjoint f g hf hg hfd hgd)
  have hZ := rect_domain_loss (elimWidth D) (elimWidth D) A B
  have he := Submodule.finrank_sup_add_finrank_inf_eq W Z
  have hV := (W ⊔ Z : Submodule F V).finrank_le
  change finrank F W ≤ _
  rw [pow_two]
  change finrank F V ≤ finrank F Z + _ at hZ
  omega

theorem curve_joint (A B : End F V) (p : F[X][Y]) (hp : Irreducible p)
    (L D : ℕ) (hL : L ≤ D) (hp' : rectWeight p ≤ D)
    (l : ℕ) (hjoint : JointTest A B (elimSize D + D) l)
    (c : Fin L × Fin p.natDegree → F) (hc : c ≠ 0) :
    finrank F (ker (ordered A B p) ⊓ ker (∑ i, c i • (A ^ i.1.val * B ^ i.2.val)) :
      Submodule F V) ≤ l + (elimWidth D)^2 * finrank F (range (A * B - B * A)) := by
  obtain ⟨q,hq,h₁,h₂,e⟩ := rect_poly A B c hc
  rw [← e]
  unfold rectWeight at hp'
  exact joint_eliminate A B p q hp (fun h => (not_lt_of_ge (natDegree_le_of_dvd h hq)) h₁)
    D (by omega) (by omega) (by omega) (by omega) l hjoint

end RankRepair
