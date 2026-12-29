import Paper.Bounds.ResourceOrder.AffineResource

/-! # Recovering order bounds at a rescaled window -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X Y : Type*} (A : Experiment X) (B : Experiment Y)
  {z t K L c : ℝ}

theorem eleven_lower
    (move : ∀ x, A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.error y ≤ K*z ∧ t+c ≤ B.score y ∧ B.cost y ≤ 11*A.cost x) :
    B.actual (K*z) (t+c) / ((11:ℝ):EReal) ≤ A.actual z t := by
  have h := A.affine_lower B (z:=z) (t:=t) (w:=K*z) (s:=t+c) (b:=0)
    (c:=11) (by norm_num) (fun x he hs => by simpa using move x he hs)
  simpa using h

theorem square_scale (hi : ∀ y, ∃ d : ℕ, B.cost y = d) (hz : 0 ≤ z) (hL : 0 < L)
    (move : ∀ x, A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.error y ≤ K*z ∧ t+c ≤ B.score y ∧ B.cost y ≤ 11*A.cost x)
    (read : ∀ w s y, 0 ≤ w → B.error y ≤ w → s ≤ B.score y →
      ∃ x, A.error x ≤ L*Real.sqrt w ∧ s-c ≤ A.score x ∧ A.cost x ≤ B.cost y) :
    B.actual (K*z) (t+c) / ((11:ℝ):EReal) ≤ A.actual z t ∧
      A.actual z t ≤ B.actual ((z/L)^2) (t+c) := by
  refine ⟨A.eleven_lower B move,A.read_bound B hi ?_⟩
  intro y he hs
  obtain ⟨x,hx,ht,hc⟩ := read ((z/L)^2) (t+c) y (sq_nonneg _) he hs
  rw [Real.sqrt_sq (div_nonneg hz hL.le),mul_div_cancel₀ _ hL.ne'] at hx
  exact ⟨x,hx,by linarith,hc⟩

theorem linear_scale (hi : ∀ y, ∃ d : ℕ, B.cost y = d) (hz : 0 ≤ z) (hL : 0 < L)
    (move : ∀ x, A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.error y ≤ K*z ∧ t+c ≤ B.score y ∧ B.cost y ≤ 11*A.cost x)
    (read : ∀ w s y, 0 ≤ w → B.error y ≤ w → s ≤ B.score y →
      ∃ x, A.error x ≤ L*w ∧ s-c ≤ A.score x ∧ A.cost x ≤ B.cost y) :
    B.actual (K*z) (t+c) / ((11:ℝ):EReal) ≤ A.actual z t ∧
      A.actual z t ≤ B.actual (z/L) (t+c) := by
  refine ⟨A.eleven_lower B move,A.read_bound B hi ?_⟩
  intro y he hs
  obtain ⟨x,hx,ht,hc⟩ := read (z/L) (t+c) y (div_nonneg hz hL.le) he hs
  rw [mul_div_cancel₀ _ hL.ne'] at hx
  exact ⟨x,hx,by linarith,hc⟩

end BoundaryDomains.Bounds.Experiment
