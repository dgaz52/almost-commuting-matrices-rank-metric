module

public import Mathlib

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- Bottom vectors of chains of length at least k + 1. -/
def chainBottom (P : End F V) (k : ℕ) : Submodule F V :=
  (ker (P ^ (k+1))).map (P ^ k)

theorem chainBottom_eq (P : End F V) (k : ℕ) :
    chainBottom P k = range (P ^ k) ⊓ ker P := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v,rfl⟩, by simpa [mem_ker, pow_succ', mul_apply_eq_comp] using hv⟩
  · rintro ⟨⟨v, rfl⟩, hv⟩
    exact ⟨v, by simpa [mem_ker, pow_succ', mul_apply_eq_comp] using hv, rfl⟩

theorem chainBottom_anti (P : End F V) : Antitone (chainBottom P) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [chainBottom_eq, chainBottom_eq]
  apply inf_le_inf_right
  rintro x ⟨v, rfl⟩
  exact ⟨P v, by rw [pow_succ, mul_apply_eq_comp]⟩

/-- Once a vector is killed, every higher power kills it as well. -/
theorem chain_zero (P : End F V) (x : V) {m n : ℕ}
    (hm : (P ^ m) x = 0) (hle : m ≤ n) : (P ^ n) x = 0 := by
  rw [← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp, hm, map_zero]

/-- Joint lifting of chains of different lengths, indexed upwards from their bottoms. -/
theorem joint_chain_lift {ι : Type} [Fintype ι]
    (P : End F V) (height : ι → ℕ) (b : ι → V)
    (v : (Σ i, Fin (height i)) → V)
    (hb : LinearIndependent F b) (hz : ∀ i, P (b i) = 0)
    (hv : ∀ i k, (P ^ k.val) (v ⟨i,k⟩) = b i) :
    LinearIndependent F v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have step (m : ℕ) (higher : ∀ i (k : Fin (height i)), m < k.val → c ⟨i,k⟩ = 0) :
      ∀ i (k : Fin (height i)), m ≤ k.val → c ⟨i,k⟩ = 0 := by
    let d (i : ι) := if h : m < height i then c ⟨i,⟨m,h⟩⟩ else 0
    have hd : ∑ i, d i • b i = 0 := by
      have eq := congrArg (fun w => (P ^ m) w) hc
      simp only [map_sum, map_smul, map_zero, Fintype.sum_sigma] at eq
      rw [← eq]
      apply Finset.sum_congr rfl
      intro i _
      have aux (k : Fin (height i)) (hk : k.val ≠ m) :
          c ⟨i,k⟩ • (P ^ m) (v ⟨i,k⟩) = 0 := by
        rcases lt_or_gt_of_ne hk with lt | gt
        · have zk : (P ^ (k.val+1)) (v ⟨i,k⟩) = 0 := by
            rw [pow_succ', mul_apply_eq_comp, hv i k, hz]
          rw [chain_zero P _ zk lt, smul_zero]
        · rw [higher i k gt, zero_smul]
      by_cases h : m < height i
      · rw [Finset.sum_eq_single_of_mem (⟨m,h⟩ : Fin (height i)) (Finset.mem_univ _)
            (fun k _ ne => aux k (fun e => ne (Fin.ext e)))]
        simp only [d, dite_eq_left h]
        rw [hv i ⟨m,h⟩]
      · rw [Finset.sum_eq_zero (fun k _ => aux k (by omega))]
        simp [d, h]
    intro i k hk
    rcases eq_or_lt_of_le hk with he | hl
    · subst m
      simpa only [d, dite_eq_left k.isLt] using Fintype.linearIndependent_iff.mp hb d hd i
    · exact higher i k hl
  have down (n : ℕ) : ∀ i (k : Fin (height i)),
      (Finset.univ.sup height) ≤ n + k.val → c ⟨i,k⟩ = 0 := by
    induction n with
    | zero =>
      intro i k hk
      have := Finset.le_sup (f := height) (Finset.mem_univ i)
      omega
    | succ n ih =>
      intro i k hk
      exact step k.val (fun i' k' h => ih i' k' (by omega)) i k le_rfl
  rintro ⟨i,k⟩
  exact down (Finset.univ.sup height) i k (by omega)

variable [FiniteDimensional F V]


theorem curve_dim_map (P : End F V) (S : Submodule F V) :
    finrank F (S.map P) + finrank F (S ⊓ ker P : Submodule F V) = finrank F S := by
  have h := finrank_range_add_finrank_ker (P.domRestrict S)
  rw [range_domRestrict, ker_domRestrict,
    (S.equivSubtypeMap _).finrank_eq, Submodule.map_comap_subtype] at h
  exact h

theorem chainBottom_finrank (P : End F V) (k : ℕ) :
    finrank F (chainBottom P k) + finrank F (ker (P ^ k)) =
      finrank F (ker (P ^ (k+1))) := by
  have hle : ker (P ^ k) ≤ ker (P ^ (k+1)) :=
    fun x hx => chain_zero P x hx (Nat.le_add_right _ _)
  have eq := curve_dim_map (P ^ k) (ker (P ^ (k+1)))
  rw [inf_eq_right.mpr hle] at eq
  exact eq

theorem chainBottom_sum (P : End F V) (J : ℕ) :
    (∑ k ∈ Finset.range J, finrank F (chainBottom P k)) =
      finrank F (ker (P ^ J)) := by
  induction J with
  | zero =>
    have hker : ker (P ^ 0) = ⊥ := by rw [pow_zero]; exact LinearMap.ker_id
    rw [hker]; simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, add_comm, chainBottom_finrank]

theorem chainBottom_good (P : End F V) (k : ℕ) (Z : Submodule F V) :
    finrank F (chainBottom P k) + finrank F Z ≤
      finrank F ((ker (P ^ (k+1)) ⊓ Z).map (P ^ k)) + finrank F V := by
  let S := ker (P ^ (k+1))
  have h1 := curve_dim_map (P ^ k) S
  have h2 := curve_dim_map (P ^ k) (S ⊓ Z)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq S Z
  have h4 := Submodule.finrank_le (S ⊔ Z)
  have h5 := Submodule.finrank_mono
    (inf_le_inf_right (c := ker (P ^ k)) (show S ⊓ Z ≤ S from inf_le_left))
  change finrank F (S.map (P ^ k)) + finrank F Z ≤
    finrank F ((S ⊓ Z).map (P ^ k)) + finrank F V
  omega

/-- If the only further losses are joint kernel intersections, they are additive. -/
theorem chainBottom_combination (P Q : End F V) (k : ℕ) (Z : Submodule F V) :
    finrank F (chainBottom P k) + finrank F Z ≤
      finrank F ((ker (P ^ (k+1)) ⊓ Z).map (Q.comp (P ^ k))) +
      finrank F (ker P ⊓ ker Q : Submodule F V) + finrank F V := by
  let S := ker (P ^ (k+1)) ⊓ Z
  have hs : S.map (P ^ k) ≤ ker P :=
    (Submodule.map_mono (show S ≤ ker (P ^ (k+1)) from inf_le_left)).trans
      (show chainBottom P k ≤ ker P by rw [chainBottom_eq]; exact inf_le_right)
  have h := curve_dim_map Q (S.map (P ^ k))
  rw [← Submodule.map_comp] at h
  have hr := Submodule.finrank_mono
    (show S.map (P ^ k) ⊓ ker Q ≤ ker P ⊓ ker Q from inf_le_inf_right _ hs)
  have h0 := chainBottom_good P k Z
  dsimp [S] at h hr
  omega

omit [FiniteDimensional F V] in
/-- The combined loss counts each missing bottom dimension once at each height. -/
theorem joint_chain_estimate {ι : Type} [Fintype ι]
    (P : End F V) (height : ι → ℕ) (b : ι → V)
    (v : (Σ i, Fin (height i)) → V) (J loss : ℕ)
    (hb : LinearIndependent F b) (hz : ∀ i, P (b i) = 0)
    (hv : ∀ i k, (P ^ k.val) (v ⟨i,k⟩) = b i)
    (hJ : ∀ i, height i ≤ J)
    (hloss : finrank F (ker (P ^ J)) ≤ (∑ i, height i) + loss) :
    LinearIndependent F v ∧
      Submodule.span F (Set.range v) ≤ ker (P ^ J) ∧
      finrank F (ker (P ^ J)) ≤ finrank F (Submodule.span F (Set.range v)) + loss := by
  have h := joint_chain_lift P height b v hb hz hv
  refine ⟨h, Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨⟨i,k⟩,rfl⟩
    exact chain_zero P _ (m := k.val+1) (by rw [pow_succ', mul_apply_eq_comp, hv, hz])
      (k.isLt.trans_le (hJ i))
  · simpa only [finrank_span_eq_card h, Fintype.card_sigma, Fintype.card_fin] using hloss

end RankRepair
