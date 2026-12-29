import Theoretical.Foundations.Tables.DirectSum
import Paper.Foundations.Resources.Stability

/-! # Padding a physical order, with an optimized remainder -/

noncomputable section
namespace BoundaryDomains.Bounds

variable {V : Type*} [Fintype V] (F : Coeff) (E : V → V → Prop)
  {d m B : ℕ} {z : ℝ}

theorem rank_at_zero (hz : 0 ≤ z) : peakRank F E z 0 = 0 := by
  obtain ⟨P,_,hP⟩ := peakRank_attained F E 0 hz
  have h := totalRank_le P
  simpa [hP] using h

theorem optimum_mul_order (d : ℕ) (hz : 0 ≤ z) :
    (d:ℝ) * optimum F E d z = peakRank F E z d := by
  rw [optimum_eq_peakRank F E d hz]
  by_cases h : d = 0
  · simp [h, rank_at_zero F E hz]
  exact mul_div_cancel₀ _ (by positivity)

theorem padding_rank (m k r : ℕ) (hz : 0 ≤ z) :
    k*peakRank F E z m + peakRank F E z r ≤ peakRank F E z (k*m+r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,add_right_comm _ m r,
      add_right_comm _ (peakRank F E z m) (peakRank F E z r)]
    exact (Nat.add_le_add_right ih _).trans (peakRank_superadditive F E hz _ _)

theorem padding (m k r : ℕ) (hz : 0 ≤ z) :
    (k:ℝ)*m*optimum F E m z + r*optimum F E r z ≤
      ((k:ℝ)*m+r)*optimum F E (k*m+r) z := by
  rw [mul_assoc, optimum_mul_order F E m hz, optimum_mul_order F E r hz,
      ← Nat.cast_mul k m, ← Nat.cast_add (k*m) r, optimum_mul_order F E _ hz]
  exact_mod_cast padding_rank F E m k r hz

theorem order_remainder (m : ℕ) (hd : 0 < d) (hz : 0 ≤ z) :
    optimum F E m z - optimum F E d z ≤
      (Fintype.card V:ℝ) * (d%m : ℕ) / d := by
  have h := padding F E m (d/m) (d%m) hz
  have eq : d/m*m+d%m=d := Nat.div_add_mod' d m
  have hcast : ((d/m : ℕ):ℝ)*m + (d%m : ℕ) = (d:ℝ) := by exact_mod_cast eq
  rw [eq,hcast] at h
  obtain ⟨P,_,hP⟩ := optimum_attained F E m hz
  obtain ⟨Q,_,hQ⟩ := optimum_attained F E (d%m) hz
  have hp : optimum F E m z ≤ Fintype.card V := hP ▸ score_le P
  have hq : 0 ≤ optimum F E (d%m) z := hQ ▸ score_nonneg Q
  have hr : 0 ≤ ((d%m : ℕ):ℝ) := Nat.cast_nonneg _
  apply (le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr
  nlinarith [mul_nonneg hr hq, mul_le_mul_of_nonneg_left hp hr,
    congrArg (fun s => s * optimum F E m z) hcast]

theorem budget_remainder (hB : 0 < B) (hd : 0 < d) (hz : 0 ≤ z) :
    0 ≤ capped F E d z - optimum F E d z ∧
    capped F E B z - optimum F E d z ≤ (Fintype.card V:ℝ)*(B-1:ℝ)/d := by
  refine ⟨sub_nonneg.mpr (optimum_le_capped F E hz hd le_rfl),?_⟩
  apply sub_le_iff_le_add.mpr
  apply capped_le hB
  intro m hm hmb
  apply sub_le_iff_le_add.mp
  apply (order_remainder F E m hd hz).trans
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity)
  apply le_sub_iff_add_le.mpr
  exact_mod_cast (Nat.mod_lt d hm).trans_le hmb

end BoundaryDomains.Bounds
