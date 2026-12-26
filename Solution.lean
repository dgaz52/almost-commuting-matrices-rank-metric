module
public import Repair.Assembly
@[expose] public section

theorem almostCommutingMatrices (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Type) [Field F] (n : ℕ)
      (A B : Matrix (Fin n) (Fin n) F),
      ((A * B - B * A).rank : ℝ) ≤ δ * n →
      ∃ A' B' : Matrix (Fin n) (Fin n) F,
        A' * B' = B' * A' ∧ ((A - A').rank : ℝ) ≤ ε * n ∧
        ((B - B').rank : ℝ) ≤ ε * n ∧ (IsUnit A → IsUnit A') ∧ (IsUnit B → IsUnit B') := by
  exact RankRepair.matrix_transfer RankRepair.uniform_repair ε hε
