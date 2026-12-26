module
public import Repair.Compression
public import Repair.Joint
@[expose] public section
noncomputable section
namespace RankRepair
open Module LinearMap Projection
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def Good (ε t : ℝ) (A B : End F V) (p q : Bool) : Prop :=
  ∃ X Y : End F V, Commute X Y ∧ (p = true → IsUnit X) ∧ (q = true → IsUnit Y) ∧
    (↑(max (rk (A-X)) (rk (B-Y))) : ℝ) ≤ ε * (t + finrank F V)

def SmallPair (δ t : ℝ) (A B : End F V) (p q : Bool) : Prop :=
  (defect A B p q : ℝ) + 1 ≤ δ*t

def Step (ε γ β t : ℝ) (A B : End F V) (p q : Bool) : Prop :=
  ∃ (E : End F V) (he : E*E = E),
    γ*t ≤ (rk E : ℝ) ∧ SmallPair β t (compress E he A) (compress E he B) p q ∧
    (Good ε t (compress E he A) (compress E he B) p q → Good ε t A B p q)

def Regular (d : ℕ) (τ t : ℝ) (A B : End F V) := JointTest A B d ⌊τ*t⌋₊
end RankRepair
