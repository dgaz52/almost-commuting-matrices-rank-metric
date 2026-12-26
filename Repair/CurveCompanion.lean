module

public import Repair.CurveClose

@[expose] public section

namespace RankRepair

open Module LinearMap
open scoped BigOperators

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

variable {γ : Type} {height : γ → ℕ} {d : ℕ}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

abbrev CurveLevels (height : γ → ℕ) := Σ i : γ, Fin (height i)

noncomputable def previousLevel (e : Basis (CurveLevels height × Fin d) R M)
    (b : Fin d) (i : CurveLevels height) : M :=
  if i.2.val = 0 then 0 else e (⟨i.1, ⟨i.2.val - 1, by have := i.2.isLt; omega⟩⟩, b)

/-- The companion column for multiplication by the second coordinate, scaled by
the leading coefficient in the last row. Levels are counted from the bottom. -/
noncomputable def curveColumn (e : Basis (CurveLevels height × Fin d) R M)
    (hd : 0 < d) (c : Fin d → R) (i : CurveLevels height × Fin d) : M :=
  if h : i.2.val + 1 < d then e (i.1, ⟨i.2.val + 1, h⟩)
  else previousLevel e ⟨0,hd⟩ i.1 - ∑ b, c b • e (i.1,b)

/-- A unit constant coefficient makes the companion columns span even over a
nonreduced coefficient ring. Successive levels recover the missing first rows. -/
theorem curveColumn_span (e : Basis (CurveLevels height × Fin d) R M)
    (hd : 0 < d) (c : Fin d → R) (hc : IsUnit (c ⟨0,hd⟩)) :
    Submodule.span R (Set.range (curveColumn e hd c)) = ⊤ := by
  let S := Submodule.span R (Set.range (curveColumn e hd c))
  have hs (i) : curveColumn e hd c i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hpos (i : CurveLevels height) (b : Fin d) (hb : b.val ≠ 0) : e (i,b) ∈ S := by
    have ha := hs (i, ⟨b.val-1, by omega⟩)
    have he : b.val-1+1 = b.val := by omega
    simpa [curveColumn, he, b.isLt] using ha
  let b₀ : Fin d := ⟨0,hd⟩
  have rise (i : CurveLevels height) (hprev : previousLevel e b₀ i ∈ S) :
      e (i,b₀) ∈ S := by
    have ha := hs (i, ⟨d-1, by omega⟩)
    have hd' : ¬ d-1+1 < d := by omega
    simp only [curveColumn, hd', dite_false] at ha
    have hsum : ∑ b, c b • e (i,b) ∈ S := by
      have ht := S.sub_mem hprev ha
      rwa [sub_sub_cancel] at ht
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)] at hsum
    have hrest : ∑ b ∈ Finset.univ.erase b₀, c b • e (i,b) ∈ S := by
      exact S.sum_mem fun b hb => S.smul_mem _ (hpos i b (fun h =>
        (Finset.mem_erase.mp hb).1 (Fin.ext h)))
    have h0 : c b₀ • e (i,b₀) ∈ S := by
      simpa only [add_sub_cancel_right] using S.sub_mem hsum hrest
    have hu : IsUnit (c b₀) := hc
    obtain ⟨u,hu⟩ := hu
    rw [← hu] at h0
    simpa [← mul_smul] using S.smul_mem (↑u⁻¹ : R) h0
  have hzero (i : CurveLevels height) : e (i,b₀) ∈ S := by
    obtain ⟨i,⟨m,hm⟩⟩ := i
    induction m with
    | zero =>
      apply rise
      simp [previousLevel]
    | succ m ih =>
      apply rise
      simpa [previousLevel] using ih (by omega)
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,b⟩,rfl⟩
  by_cases h : b.val = 0
  · have : b = b₀ := Fin.ext h
    rw [this]
    exact hzero i
  · exact hpos i b h

end RankRepair
