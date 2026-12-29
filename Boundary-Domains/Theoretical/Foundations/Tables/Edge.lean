import Theoretical.Foundations.Tables.Compactness
import Mathlib.Analysis.Normed.Ring.Units

/-! # The threshold at one and the rank grid -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V : Type*} {E : V → V → Prop} {F : Coeff} {d : ℕ} {z : ℝ}

theorem projection_one (d : ℕ) : IsProjection (1 : Square d) :=
  ⟨by simp, by simp⟩

theorem projection_zero (d : ℕ) : IsProjection (0 : Square d) :=
  ⟨by simp, by simp⟩

theorem admits_one_matrix (F : Coeff) (i j : Fin d) :
    F.admits ((1 : Square d) i j) := by
  rw [one_apply]
  split
  · exact F.one
  · exact F.zero

/-- A rank obstruction valid up to, but excluding, tolerance one. -/
theorem rank_pair {P Q : Square d} (hp : IsProjection P) (hq : IsProjection Q)
    (h : ‖P * Q‖ < 1) : P.rank + Q.rank ≤ d := by
  have hu : IsUnit (1 - P * Q : Square d) := (Units.oneSub (P * Q) h).isUnit
  have hz : (P * (1 - P * Q)) * Q = 0 := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, hp.idem, sub_mul, Matrix.mul_assoc,
      hq.idem, sub_self]
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hu),
    Fintype.card_fin] at hr
  exact hr

theorem Fits.edge_rank {P : Table V d} (h : Fits F E z P) {u v : V} (e : E u v)
    (hz : z < 1) : (P u).rank + (P v).rank ≤ d :=
  rank_pair (h.proj u) (h.proj v) ((h.edge u v e).trans_lt hz)

theorem all_one [Fintype V] (F : Coeff) (E : V → V → Prop) (hd : 0 < d) (hz : 1 ≤ z) :
    optimum F E d z = Fintype.card V := by
  let P : Table V d := fun _ => 1
  have h : Fits F E z P := by
    refine ⟨fun _ => projection_one _, fun _ => admits_one_matrix F, fun _ _ _ => ?_⟩
    simpa only [P, mul_one] using (projection_one d).norm_le_one.trans hz
  have hs : score P = Fintype.card V := by
    have hpos : (d : ℝ) ≠ 0 := by positivity
    simp [P,score,totalRank,hpos]
  obtain ⟨Q,_,hQ⟩ := optimum_attained F E d (zero_le_one.trans hz)
  exact le_antisymm (hQ.symm.le.trans (score_le Q)) (hs.symm.le.trans h.le_optimum)

theorem edgeless [Fintype V] (F : Coeff) (hd : 0 < d) (hz : 0 ≤ z) :
    optimum F (fun _ _ : V => False) d z = Fintype.card V := by
  let P : Table V d := fun _ => 1
  have h : Fits F (fun _ _ => False) z P :=
    ⟨fun _ => projection_one _, fun _ => admits_one_matrix F, fun _ _ e => e.elim⟩
  have hs : score P = Fintype.card V := by
    have hpos : (d : ℝ) ≠ 0 := by positivity
    simp [P,score,totalRank,hpos]
  obtain ⟨Q,_,hQ⟩ := optimum_attained F (fun _ _ : V => False) d hz
  exact le_antisymm (hQ.symm.le.trans (score_le Q)) (hs.symm.le.trans h.le_optimum)

theorem single_edge (F : Coeff) (hd : 0 < d) (hz : 0 ≤ z) (ht : z < 1) :
    optimum F (fun u v : Bool => u ≠ v) d z = 1 := by
  have hd' : 0 < (d : ℝ) := by positivity
  obtain ⟨Q,hq,hQ⟩ := optimum_attained F (fun u v : Bool => u ≠ v) d hz
  have hr : totalRank Q ≤ d := by
    rw [totalRank,Fintype.sum_bool]
    exact hq.edge_rank (u := true) (v := false) (by decide) ht
  have hu : score Q ≤ 1 := (div_le_one hd').mpr (by exact_mod_cast hr)
  let P : Table Bool d := fun v => if v then 1 else 0
  have hp : Fits F (fun u v => u ≠ v) z P := by
    constructor
    · rintro (_|_)
      · exact projection_zero _
      · exact projection_one _
    · rintro (_|_) i j
      · exact F.zero
      · exact admits_one_matrix F i j
    · rintro (_|_) (_|_) e <;> simp [P] at e ⊢ <;> exact hz
  have hs : score P = 1 := by
    simp [P, score, totalRank, hd'.ne']
  exact le_antisymm (hQ.symm.le.trans hu) (hs.symm.le.trans hp.le_optimum)

theorem grid_lock [Fintype V] {q : ℕ} {ε : ℝ} (hd : 0 < d)
    (ht : d * ε < 1) (P : Table V d) (hs : (q : ℝ) - ε ≤ score P) :
    (q : ℝ) ≤ score P := by
  have hd' : 0 < (d : ℝ) := by positivity
  have hi := (le_div_iff₀ hd').mp hs
  have hreal : (q : ℝ) * d < (totalRank P : ℝ) + 1 := by nlinarith
  have hnat : q * d < totalRank P + 1 := by exact_mod_cast hreal
  exact (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.le_of_lt_succ hnat)

end BoundaryDomains
