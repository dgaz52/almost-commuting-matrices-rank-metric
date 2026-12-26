module
public import Repair.RectangleAlternative

/-!
# Uniform constants for the free phase
-/

@[expose] public section
noncomputable section
namespace RankRepair
open Module Polynomial LinearMap
open scoped Polynomial.Bivariate

private theorem free_budget (L : ℕ) (E D t r m w n : ℝ) (hL : 0 < (L : ℝ))
    (hE : 2 ≤ E * L) (ht : 0 < t)
    (hD : (2*L*(1+(2*L)*(2*L)) + L*L : ℝ)*D = E/2)
    (hn : n ≤ t) (hr : r+1 ≤ D*t) (hm : m ≤ D*t)
    (hw : w * L < (2*L*(m + (2*L)*(2*L)*r) + L*L*r + L*L) * L + n) :
    w ≤ E*t := by
  have h₁ : 2*L*(m + (2*L)*(2*L)*r) + L*L*r + L*L ≤ E/2 * t := by
    calc
      _ = 2*L*(m + (2*L)*(2*L)*r) + L*L*(r+1) := by ring
      _ ≤ 2*L*(D*t + (2*L)*(2*L)*(D*t)) + L*L*(D*t) := by
        gcongr
        linarith
      _ = (2*L*(1+(2*L)*(2*L)) + L*L : ℝ)*D*t := by ring
      _ = _ := by rw [hD]
  apply le_of_mul_le_mul_right _ hL
  linarith [mul_le_mul_of_nonneg_right h₁ hL.le, mul_le_mul_of_nonneg_right hE ht.le]

/-- The same constants work over every field. At the chosen scale either repair
is complete, or a bounded irreducible equation has a large kernel. -/
theorem free_phase (ε : ℝ) (he : 0 < ε) :
    ∃ (γ δ : ℝ) (H : ℕ), 0 < γ ∧ 0 < δ ∧
      ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (A B : Module.End F V) (t : ℝ), 0 < t → (finrank F V : ℝ) ≤ t →
        (finrank F (LinearMap.range (A*B-B*A)) : ℝ) + 1 ≤ δ*t →
        (∃ S T : Module.End F V, Commute S T ∧ IsUnit S ∧ IsUnit T ∧
          ((max (finrank F (LinearMap.range (A-S))) (finrank F (LinearMap.range (B-T))) : ℕ) : ℝ)
            ≤ ε*t) ∨
        ∃ p : F[X][Y], Irreducible p ∧ 0 < p.natDegree ∧ rectWeight p ≤ H ∧
          (γ*t ≤ (finrank F (ker (ordered A B p)) : ℝ) ∨
           γ*t ≤ (finrank F (ker (ordered B A p)) : ℝ)) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2/ε)
  have hl : 0 < (L : ℝ) := lt_trans (by positivity) hL
  let M : ℝ := 2*L*(1+(2*L)*(2*L)) + L*L
  have hM : 0 < M := by unfold M; positivity
  let D := (ε/2)/M
  have hd : 0 < D := by unfold D; positivity
  have heL : 2 ≤ ε * L := by linarith [(div_lt_iff₀ he).mp hL]
  refine ⟨D,D,2*L,hd,hd,?_⟩
  intro F V _ _ _ _ A B t ht hn hr
  rcases rectangle_alternative A B L ⌊D*t⌋₊ (by exact_mod_cast hl) with h | h
  · left
    obtain ⟨S,T,hc,hs,ht',hw⟩ := h
    refine ⟨S,T,hc,hs,ht',?_⟩
    apply free_budget L ε D t (finrank F (LinearMap.range (A*B-B*A)))
      (⌊D*t⌋₊ : ℝ) _ (finrank F V) hl heL ht _ hn hr (Nat.floor_le (by positivity))
    · exact_mod_cast hw
    · exact mul_div_cancel₀ _ hM.ne'
  · right
    obtain ⟨p,hp,hy,hw,hk⟩ := h
    refine ⟨p,hp,hy,hw,?_⟩
    exact hk.imp (fun h => (Nat.lt_of_floor_lt h).le) (fun h => (Nat.lt_of_floor_lt h).le)

end RankRepair
