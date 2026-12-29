import Theoretical.Bounds.Compression.Energy

/-! # A lower bound from the second moment of actual projections -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {m k r : ℕ} {δ : ℝ}

theorem energy_three (A B C : Block K m m) :
    energy (A + B + C) ≤ 3 * (energy A + energy B + energy C) := by
  have h₁ := energy_nonneg (A-B)
  have h₂ := energy_nonneg (B-C)
  have h₃ := energy_nonneg (C-A)
  unfold energy at *
  simp only [pair_add, pair_sub] at *
  rw [pair_comm _ A, pair_comm _ B, pair_sub, pair_sub] at h₁
  rw [pair_comm _ B, pair_comm _ C, pair_sub, pair_sub] at h₂
  rw [pair_comm _ C, pair_comm _ A, pair_sub, pair_sub] at h₃
  rw [pair_comm _ A, pair_comm _ B, pair_comm _ C]
  simp only [pair_add]
  linarith

theorem right_contract (A : Block K m m) {P : Block K m m} (hp : IsProjection P) :
    energy (A*P) ≤ energy A := by
  have he (Q : Block K m m) (hq : IsProjection Q) :
      energy (A*Q) = pair A (A*Q) := by
    unfold energy pair
    rw [conjTranspose_mul,hq.hermitian,Matrix.mul_assoc,trace_mul_comm,
      Matrix.mul_assoc,Matrix.mul_assoc,hq.idem]
  have h := energy_nonneg (A*(1-P))
  rw [he _ (complement hp), Matrix.mul_sub,Matrix.mul_one,pair_sub] at h
  rw [he _ hp]
  exact sub_nonneg.mp h

theorem left_contract (A : Block K m m) {P : Block K m m} (hp : IsProjection P) :
    energy (P*A) ≤ energy A := by
  have he (Q : Block K m m) : energy Qᴴ = energy Q := by
    rw [energy,pair,conjTranspose_conjTranspose,trace_mul_comm]
    rfl
  rw [← he (P*A), ← he A,conjTranspose_mul, hp.hermitian]
  exact right_contract _ hp

/-- A port is charged once at each endpoint of its ordered pair. -/
theorem port_overlap {Q R P T : Block K m m} (hq : IsProjection Q)
    (hr : IsProjection R) (hp : IsProjection P) (ht : IsProjection T) :
    pair Q R ≤ 3 * (energy (Q-P) + energy (R-T) + pair P T) := by
  rw [← overlap hq hr, ← overlap hp ht]
  have he : Q*R = (Q-P)*R + P*(R-T) + P*T := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  exact (energy_three _ _ _).trans (by
    gcongr
    · exact right_contract _ hr
    · exact left_contract _ hp)

/-- Trace Cauchy–Schwarz obtained by subtracting the scalar mean. -/
theorem trace_square_le (A : Block K m m) (hm : 0 < m) :
    pair A 1 ^ 2 ≤ (m : ℝ) * energy A := by
  have hm' : 0 < (m : ℝ) := by positivity
  have h := energy_nonneg (A + (-(pair A 1) / (m:ℝ)) • (1 : Block K m m))
  have h₁ : energy (1 : Block K m m) = m := by simp [energy,pair]
  rw [energy_expand,h₁] at h
  field_simp at h
  nlinarith

theorem off_card (hk : 0 < k) : ((off k).card : ℝ) = k * ((k:ℝ)-1) := by
  simp only [off,Finset.offDiag_card,Fintype.card_fin,Finset.card_univ]
  rw [Nat.cast_sub (Nat.le_mul_of_pos_right k hk)]
  push_cast
  ring

theorem off_swap (f : Fin k × Fin k → ℝ) :
    ∑ e ∈ off k, f e.swap = ∑ e ∈ off k, f e := by
  refine Finset.sum_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ ?_
  all_goals simp [off, ne_comm]

theorem energy_sum (Q : Fin k → Block K m m) (hp : ∀ i, IsProjection (Q i))
    (hr : ∀ i, (Q i).rank = r) :
    energy (∑ i, Q i) = (k:ℝ) * r + ∑ e ∈ off k, pair (Q e.1) (Q e.2) := by
  have h := (Finset.sum_union (Finset.disjoint_diag_offDiag (Finset.univ : Finset (Fin k)))
    (f := fun e => pair (Q e.1) (Q e.2))).symm
  have hd (i : Fin k) : pair (Q i) (Q i) = r := by
    rw [← energy,projection_energy (hp i),hr]
  rw [Finset.diag_union_offDiag,Finset.sum_diag,Finset.sum_product] at h
  simp only [hd, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [off,h,energy,pair_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_comm,pair_sum]

theorem moment_bound {Q : Fin k → Block K m m} (hp : ∀ i, IsProjection (Q i))
    (hr : ∀ i, (Q i).rank = r) (hk : 0 < k) (hr' : 0 < r) (hδ : 0 ≤ δ)
    (h : ∑ e ∈ off k, pair (Q e.1) (Q e.2) ≤ (k:ℝ) * (k-1:ℝ) * r * δ) :
    (k:ℝ) * r / (1 + (k-1:ℝ) * δ) ≤ m := by
  have hm : 0 < m := hr'.trans_le ((hr ⟨0,hk⟩).symm.le.trans (rank_le_card_height _ |>.trans
    (Fintype.card_fin m).le))
  have ht (i : Fin k) : pair 1 (Q i) = r := by
    rw [pair,conjTranspose_one,Matrix.one_mul,(hp i).trace_eq_rank,hr]
    simp
  have he := trace_square_le (∑ i, Q i) hm
  rw [pair_comm,pair_sum,energy_sum Q hp hr] at he
  simp only [ht, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have h1 : 0 ≤ (k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk)
  rw [div_le_iff₀ (by positivity : 0 < 1 + (k-1:ℝ) * δ)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)*r)
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]

end BoundaryDomains.Bounds
