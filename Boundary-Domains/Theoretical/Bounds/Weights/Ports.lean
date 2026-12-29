import Theoretical.Bounds.Weights.Moment

/-! # From port variances to a dimension lower bound -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {m k r : ℕ} {τ η : ℝ}

theorem energy_diff {n : ℕ} (A B : Block K m n) :
    energy (A-B) = energy A + energy B - 2*pair A B := by
  unfold energy
  rw [pair_sub,pair_comm _ A,pair_comm _ B,pair_sub,pair_sub,pair_comm B A]
  ring

/-- A single actual port realizes at most twice the squared deviation
from any prescribed center. No assumption is made on the center. -/
theorem representative {ι : Type*} (S : Finset ι) (hs : S.Nonempty)
    (P : ι → Block K m m) (A : Block K m m) :
    ∃ i ∈ S, ∑ j ∈ S, energy (P i - P j) ≤ 2 * ∑ j ∈ S, energy (P j-A) := by
  let X := fun i => P i-A
  have he (i j : ι) : energy (P i - P j) = energy (X i) + energy (X j) - 2*pair (X i) (X j) := by
    rw [← energy_diff]
    simp [X]
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun i => ∑ j ∈ S, energy (P i - P j)) hs
  refine ⟨i,hi,?_⟩
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  apply le_of_mul_le_mul_left _ hn
  have h := Finset.sum_le_sum (s := S) hmin
  rw [Finset.sum_const,nsmul_eq_mul] at h
  refine h.trans ?_
  have he' (i : ι) : pair (X i) (∑ j ∈ S, X j) = ∑ j ∈ S, pair (X i) (X j) := pair_sum _ _ _
  have hs' : ∑ i ∈ S, ∑ j ∈ S, pair (X i) (X j) = energy (∑ j ∈ S, X j) := by
    simp_rw [← he']
    rw [energy,pair_sum]
    exact Finset.sum_congr rfl fun _ _ => pair_comm _ _
  simp_rw [he]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_sub_distrib (s := S)
    (f := fun j => energy (X i) + energy (X j)) (g := fun j => 2 * pair (X i) (X j)))]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,hs']
  change _ ≤ (S.card:ℝ) * (2 * ∑ j ∈ S, energy (X j))
  linarith [energy_nonneg (∑ j ∈ S, X j)]

theorem off_rows (f : Fin k × Fin k → ℝ) :
    ∑ e ∈ off k, f e = ∑ i, ∑ j ∈ partners i, f (i,j) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun e _ => ⟨e.1,e.2⟩) (fun e _ => (e.1,e.2)) ?_ ?_ ?_ ?_ ?_
  all_goals simp [off,partners,ne_comm]

/-- A variance bound may be supplied by an internal Poincaré inequality.
The off-diagonal hypotheses concern only actual matched ports. -/
theorem port_bound (P : Fin k → Fin k → Block K m m)
    (A : Fin k → Block K m m) (hk : 2 ≤ k) (hr : 0 < r)
    (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (hp : ∀ i j, i ≠ j → IsProjection (P i j) ∧ (P i j).rank = r)
    (hvar : ∀ i, 2 * ∑ j ∈ partners i, energy (P i j - A i) ≤ (k-1:ℝ)*r*τ)
    (hcross : ∀ i j, i ≠ j → pair (P i j) (P j i) ≤ (r:ℝ)*η) :
    (k:ℝ)*r / (1 + (k-1:ℝ) * (6*τ + 3*η)) ≤ m := by
  have hne (i : Fin k) : (partners i).Nonempty := by
    rw [← Finset.card_pos,partners,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    omega
  choose a ha he using fun i => representative (partners i) (hne i) (P i) (A i)
  let Q := fun i => P i (a i)
  have hq (i) : IsProjection (Q i) ∧ (Q i).rank = r :=
    hp i (a i) (Finset.mem_erase.mp (ha i)).1.symm
  apply moment_bound (Q := Q) (fun i => (hq i).1) (fun i => (hq i).2)
    (by omega) hr (by positivity)
  let f := fun e : Fin k × Fin k => energy (Q e.1 - P e.1 e.2)
  have hf : ∑ e ∈ off k, f e ≤ (k:ℝ) * ((k-1:ℝ)*r*τ) := by
    rw [off_rows]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => (he i).trans (hvar i))
  have hb (e : Fin k × Fin k) (hem : e ∈ off k) :
      pair (Q e.1) (Q e.2) ≤ 3 * (f e + f e.swap + (r:ℝ)*η) := by
    have hn := (Finset.mem_offDiag.mp hem).2.2
    exact (port_overlap (hq e.1).1 (hq e.2).1 (hp _ _ hn).1 (hp _ _ hn.symm).1).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hcross _ _ hn)) (by norm_num))
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,off_swap,
    Finset.sum_const,nsmul_eq_mul,off_card (by omega)]
  linarith

end BoundaryDomains.Bounds
