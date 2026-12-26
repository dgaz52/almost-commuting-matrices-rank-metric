module
public import Repair.RectanglePolynomial
@[expose] public section
noncomputable section
namespace RankRepair
open Polynomial Polynomial.Bivariate Module
variable {F : Type} [Field F]
def elimSize (D : ℕ) := D * (D + D) + 1
private abbrev Table (F : Type) (n d : ℕ) := Fin n × Fin d → F
private def highRows (p q : F[X][Y]) (n D : ℕ) :
    (Table F n q.natDegree × Table F n p.natDegree) →ₗ[F]
      Table F (n+D) (p.natDegree + q.natDegree - 1) where
  toFun z i := ((p * rectPoly z.1 + q * rectPoly z.2).coeff (i.2.val + 1)).coeff i.1.val
  map_add' := by
    intro u v
    funext i
    simp only [Prod.fst_add, Prod.snd_add, rectPoly_add, mul_add, coeff_add, Pi.add_apply]
    abel
  map_smul' := by
    intro c u
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, rectPoly_smul, mul_smul_comm,
      ← smul_add, Polynomial.coeff_smul, RingHom.id_apply, Pi.smul_apply]

private theorem silentRows (p q : F[X][Y]) (D : ℕ) (hp : p.natDegree ≤ D)
    (hq : q.natDegree ≤ D) (ht : 0 < p.natDegree + q.natDegree) :
    ∃ z, z ≠ 0 ∧ highRows p q (elimSize D) D z = 0 := by
  by_contra! h
  have hinj : Function.Injective (highRows p q (elimSize D) D) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      (fun z hz => by by_contra hn; exact h z hn hz))
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Table, Module.finrank_prod, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin] at hh
  have ha := Nat.mul_le_mul_left D (show p.natDegree + q.natDegree ≤ D+D by omega)
  have he : p.natDegree + q.natDegree - 1 + 1 = p.natDegree + q.natDegree := by omega
  unfold elimSize at hh
  nlinarith [congrArg (fun t => (D*(D+D)+1+D)*t) he]

private theorem tableZero (n d : ℕ) : rectPoly (0 : Table F n d) = 0 := by
  simpa using rectPoly_smul (0 : F) (0 : Table F n d)

private theorem nonzeroElim (p q : F[X][Y]) (hp : Irreducible p) (hq : ¬p ∣ q)
    {n : ℕ} {u : Table F n q.natDegree} {v : Table F n p.natDegree}
    (h : (u,v) ≠ 0) : p * rectPoly u + q * rectPoly v ≠ 0 := by
  intro e
  have hd : p ∣ q * rectPoly v := by
    rw [eq_neg_of_add_eq_zero_right e]
    exact dvd_neg.mpr (dvd_mul_right p (rectPoly u))
  have hv : v = 0 := by
    by_contra hn
    have bad := natDegree_le_of_dvd ((hp.prime.dvd_or_dvd hd).resolve_left hq) (rectPoly_ne_zero v hn)
    exact (not_lt_of_ge bad) (rectPoly_natDegree v hn)
  have hu : u = 0 := by
    by_contra hn
    rw [hv,tableZero,mul_zero,add_zero] at e
    exact mul_ne_zero hp.ne_zero (rectPoly_ne_zero u hn) e
  exact h (Prod.ext hu hv)

private theorem prodTables (p : F[X][Y]) {n d D : ℕ}
    (h : (swap p).natDegree ≤ D) (hn : 0 < n) (ht : 0 < p.natDegree + d)
    (v : Table F n d) :
    (p * rectPoly v).natDegree < p.natDegree + d ∧
    (swap (p * rectPoly v)).natDegree < n+D := by
  by_cases hv : v = 0
  · rw [hv,tableZero,mul_zero,map_zero,natDegree_zero]
    omega
  rw [map_mul]
  constructor
  · exact natDegree_mul_le.trans_lt (Nat.add_lt_add_left (rectPoly_natDegree v hv) _)
  · apply natDegree_mul_le.trans_lt
    have := swap_rectPoly_natDegree v hv
    omega

private theorem tableBound {n d : ℕ} (v : Table F n d) :
    (rectPoly v).natDegree ≤ d ∧ (swap (rectPoly v)).natDegree ≤ n := by
  by_cases hv : v = 0
  · simp [hv,tableZero]
  exact ⟨(rectPoly_natDegree v hv).le,(swap_rectPoly_natDegree v hv).le⟩

/-- Eliminate the outer variable using a kernel of the high-row map. -/
theorem eliminateY (p q : F[X][Y]) (hp : Irreducible p) (hq : ¬p ∣ q)
    (D : ℕ) (hp₁ : p.natDegree ≤ D) (hp₂ : (swap p).natDegree ≤ D)
    (hq₁ : q.natDegree ≤ D) (hq₂ : (swap q).natDegree ≤ D) :
    ∃ (f : F[X]) (a b : F[X][Y]), f ≠ 0 ∧ f.natDegree ≤ elimSize D + D ∧
      C f = a * p + b * q ∧ a.natDegree ≤ D ∧ (swap a).natDegree ≤ elimSize D ∧
      b.natDegree ≤ D ∧ (swap b).natDegree ≤ elimSize D := by
  by_cases ht : p.natDegree + q.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero (p:=p) (by omega)
    have hn : p.coeff 0 ≠ 0 := by
      intro h
      rw [h,map_zero] at e
      exact hp.ne_zero e
    refine ⟨p.coeff 0,1,0,hn,(coeff_natDegree_le_swap p 0).trans (by omega), ?_⟩
    simp [← e]
  have ht' := Nat.pos_of_ne_zero ht
  obtain ⟨⟨u,v⟩,hz,hker⟩ := silentRows p q D hp₁ hq₁ ht'
  have hn : 0 < elimSize D := Nat.zero_lt_succ _
  let R := p * rectPoly u + q * rectPoly v
  have ha := prodTables p hp₂ hn ht' u
  have hb := prodTables q hq₂ hn (by omega : 0 < q.natDegree + p.natDegree) v
  have hr : R.natDegree < p.natDegree + q.natDegree :=
    (natDegree_add_le _ _).trans_lt (max_lt ha.1 (by rw [Nat.add_comm]; exact hb.1))
  have hs : (swap R).natDegree < elimSize D + D := by
    unfold R
    rw [map_add]
    exact (natDegree_add_le _ _).trans_lt (max_lt ha.2 hb.2)
  have he : R.natDegree ≤ 0 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases h : j < p.natDegree + q.natDegree
    · ext i
      by_cases hi : i < elimSize D + D
      · have e := congrFun hker (⟨i,hi⟩,⟨j-1,by omega⟩)
        change (R.coeff (j-1+1)).coeff i = 0 at e
        rwa [Nat.sub_add_cancel hj] at e
      · rw [coeff_eq_zero_of_natDegree_lt ((coeff_natDegree_le_swap R j).trans_lt (by omega)),coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he)
  refine ⟨R.coeff 0,rectPoly u,rectPoly v,?_,(coeff_natDegree_le_swap R 0).trans hs.le,?_,
    (tableBound u).1.trans hq₁,(tableBound u).2,(tableBound v).1.trans hp₁,(tableBound v).2⟩
  · intro h
    rw [h,map_zero] at eq
    exact nonzeroElim p q hp hq hz eq
  · rw [← eq,mul_comm (rectPoly u),mul_comm (rectPoly v)]
end RankRepair
