module
public import Repair.RectanglePolynomial
@[expose] public section
namespace RankRepair
open Polynomial Module LinearMap
open scoped Polynomial.Bivariate
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem curve_coeff_ne_zero (A B : End F V) (f : F[X][Y]) (hf : Irreducible f)
    (hne : finrank F (ker B) < finrank F (ker (ordered A B f))) : f.coeff 0 ≠ 0 := by
  intro hz
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr hz
  have hu := (hf.isUnit_or_isUnit hg).resolve_left (not_isUnit_X)
  obtain ⟨c,hc,rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [hg,mul_comm,← pow_one (Y : F[X][Y]),C_mul_X_pow_eq_monomial,ordered_monomial,pow_one] at hne
  have hi : Function.Injective (aeval A c) := by
    obtain ⟨u,hu⟩ := hc.map (aeval A)
    rw [← hu]
    intro x y h
    have he (z : V) : (↑u⁻¹ : End F V) ((↑u : End F V) z) = z :=
      DFunLike.congr_fun u.inv_val z
    exact (he x).symm.trans ((congrArg (↑u⁻¹ : End F V) h).trans (he y))
  exact (not_le_of_gt hne) (Submodule.finrank_mono (by
    intro x hx
    change B x = 0
    apply hi
    rw [map_zero]
    exact hx))
end RankRepair
