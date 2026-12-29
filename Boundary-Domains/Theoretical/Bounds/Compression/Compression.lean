import Theoretical.Bounds.Compression.Descent

/-! # Simultaneous radial compression of all tested blocks -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {V : Type*} [Fintype V]
  {m d B : ℕ} {r : V → ℕ} {η : ℝ}

/-- The common-frame theorem for real and complex data. One scalar per
tested block works for all entries of that block. -/
theorem common_frames (X : Frames K d r) (hx : Ortho X)
    (S : V → Finset V) (T : Finset (V × V)) (hc : Covers S T)
    (hm : ∀ v, load r S v < m) :
    ∃ (Y : Frames K m r) (θ : Coefficients V), Ortho Y ∧
      ∀ e ∈ T, radialFloor m (load r S e.1) (load r S e.2) ≤ θ e ∧ θ e ≤ 1 ∧
        cross Y e = θ e • cross X e := by
  let l := fun e : V × V => radialFloor m (load r S e.1) (load r S e.2)
  have hl : ∀ e, 0 ≤ l e ∧ l e ≤ 1 := fun e =>
    ⟨le_max_left _ _,radialFloor_le_one (hm e.1)⟩
  have hr (v : V) : r v ≤ m := by
    refine le_trans ?_ (hm v).le
    exact Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (hc.1 v)
  obtain ⟨Y,θ,hy,ht,hmin⟩ := minimizing_frames T X l hl hr
  choose Q hQ hb ho using fun v => free_space Y (S v)
  have hk (v : V) : 0 < (Q v).rank := by
    have hle : m ≤ (Q v).rank + load r S v := hb v
    have := hm v
    omega
  have hadm : Admissible l (fun e => beta (Q e.1) (Q e.2)) := fun e =>
    beta_mem (hQ _) (hQ _) (hm _) (hm _) (hb _) (hb _)
  have hzero := loss_zero hx hy ht Q hQ hk (fun v => ho v v (hc.1 v))
    (fun e he => ⟨ho e.2 _ (hc.2 e he).1,ho e.1 _ (hc.2 e he).2⟩) hadm hmin
  refine ⟨Y,θ,hy,fun e he => ⟨(ht e).1,(ht e).2,?_⟩⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ => energy_nonneg (residual X Y θ e))).mp hzero e he
  exact sub_eq_zero.mp ((energy_zero _).mp hz)

omit [Fintype V] in
theorem cross_contracts {X : Frames K d r} (hx : Ortho X) (e : V × V) :
    ‖cross X e‖ ≤ 1 := by
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ortho_norm (hx _))).trans (ortho_norm (hx _))

theorem radial_error {a b : ℕ} {A B : Block K a b} {t : ℝ}
    (he : B = t • A) (ht : 1-η ≤ t) (hu : t ≤ 1) (ha : ‖A‖ ≤ 1) :
    ‖B - A‖ ≤ η := by
  have hs (u : ℝ) : u • A = (u : K) • A := by
    ext i j
    simp [RCLike.real_smul_eq_coe_mul]
  have eq : t • A - A = (t-1) • A := by rw [sub_smul,one_smul]
  rw [he,eq,hs,norm_smul,RCLike.norm_ofReal,abs_of_nonpos (by linarith)]
  exact (mul_le_of_le_one_right (by linarith) ha).trans (by linarith)

end BoundaryDomains.Bounds
