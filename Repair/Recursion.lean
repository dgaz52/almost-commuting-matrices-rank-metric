module
public import Repair.PointPhase
@[expose] public section
namespace RankRepair
open Module LinearMap Projection
def Bound (ε s : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (A B : End F V) (p q : Bool) (t : ℝ), 0 < t → (finrank F V : ℝ) ≤ t →
      (finrank F V : ℝ) ≤ s*t → SmallPair δ t A B p q → Good ε t A B p q

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {A B : End F V} {p q : Bool} {ε δ β γ t s : ℝ}

theorem SmallPair.mono (h : SmallPair δ t A B p q) (ht : 0 < t) (hδ : δ ≤ β) :
    SmallPair β t A B p q := LE.le.trans h (mul_le_mul_of_nonneg_right hδ ht.le)

theorem good_zero (he : 0 < ε) (ht : 0 < t) (hn : (finrank F V : ℝ) ≤ 0) :
    Good ε t A B p q := by
  refine ⟨1,1,Commute.refl _,fun _ => isUnit_one,fun _ => isUnit_one,?_⟩
  have h : max (rk (A-1)) (rk (B-1)) ≤ finrank F V :=
    max_le (A-1).finrank_range_le (B-1).finrank_range_le
  exact (Nat.cast_le.mpr h).trans (hn.trans (by positivity))

theorem step_use (h : Step ε γ β t A B p q) (hn : (finrank F V : ℝ) ≤ t)
    (hd : (finrank F V : ℝ) ≤ (s+γ)*t)
    (ih : ∀ (W : Type) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      (X Y : End F W), (finrank F W : ℝ) ≤ t → (finrank F W : ℝ) ≤ s*t →
      (finrank F W : ℝ) ≤ finrank F V →
      SmallPair β t X Y p q → Good ε t X Y p q) : Good ε t A B p q := by
  obtain ⟨E,he,hg,hs,hg'⟩ := h
  have dim : (rk E : ℝ) + finrank F (ker E) = finrank F V := by
    exact_mod_cast E.finrank_range_add_finrank_ker
  have hk : (finrank F (ker E) : ℝ) ≤ finrank F V := Nat.cast_le.mpr (ker E).finrank_le
  exact hg' (ih _ _ _ (hk.trans hn) (by rw [add_mul] at hd; linarith) hk hs)

theorem iterate_steps (he : 0 < ε) (hg : 0 < γ) (s : ℝ)
    (one : ∀ β : ℝ, 0 < β → ∃ δ : ℝ, 0 < δ ∧
      ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (A B : End F V) (p q : Bool) (t : ℝ), 0 < t → (finrank F V : ℝ) ≤ t →
        (finrank F V : ℝ) ≤ s*t → SmallPair δ t A B p q →
        Good ε t A B p q ∨ Step ε γ β t A B p q) :
    Bound ε s := by
  have go (k : ℕ) : Bound ε (min s (k*γ)) := by
    induction k with
    | zero =>
      refine ⟨1,one_pos,?_⟩
      intro F V _ _ _ _ A B p q t ht _ hd _
      apply good_zero he ht
      exact hd.trans (by simpa using
        mul_le_mul_of_nonneg_right (min_le_right s ((↑(0:ℕ):ℝ)*γ)) ht.le)
    | succ k ih =>
      obtain ⟨β,hβ,ih⟩ := ih
      obtain ⟨δ,hδ,hs⟩ := one β hβ
      refine ⟨δ,hδ,?_⟩
      intro F V _ _ _ _ A B p q t ht hn hd h
      have hd₁ := hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
      have hd₂ := hd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)
      rw [Nat.cast_succ,add_mul,one_mul] at hd₂
      rcases hs F V A B p q t ht hn hd₁ h with done|step
      · exact done
      refine step_use step hn hd₂ ?_
      intro W _ _ _ X Y hw hw' hw'' hsmall
      exact ih F W X Y p q t ht hw (by
        rcases le_total s (k*γ) with hle|hle
        · rw [min_eq_left hle]
          exact hw''.trans hd₁
        · rwa [min_eq_right hle]) hsmall
  obtain ⟨k,hk⟩ := exists_nat_gt (s/γ)
  simpa only [min_eq_left (le_of_lt ((div_lt_iff₀ hg).mp hk))] using go k

theorem handle_points (he : 0 < ε) {τ : ℝ} (hτ : 0 < τ) (d : ℕ) (s : ℝ)
    (hδ : 0 < δ)
    (stop : ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (A B : End F V) (p q : Bool) (t : ℝ), 0 < t → (finrank F V : ℝ) ≤ t →
        (finrank F V : ℝ) ≤ s*t → SmallPair δ t A B p q →
        Regular d τ t A B → Good ε t A B p q) :
    Bound ε s := by
  apply iterate_steps he hτ
  intro β hb
  obtain ⟨a,ha,hstep⟩ := point_phase ε τ β he hτ hb d
  refine ⟨min δ a,lt_min hδ ha,?_⟩
  intro F V _ _ _ _ A B p q t ht hn hd h
  by_cases hreg : Regular d τ t A B
  · exact Or.inl (stop F V A B p q t ht hn hd (h.mono ht (min_le_left _ _)) hreg)
  · exact Or.inr (hstep F V A B p q t ht hn (h.mono ht (min_le_right _ _)) hreg)
end RankRepair
