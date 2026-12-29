import Theoretical.Bounds.Compression.Variation
import Mathlib.Analysis.RCLike.Lemmas

/-! # A joint minimum over frames and interval coefficients -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
variable {K : Type} [RCLike K] {V : Type*} {m d a : ℕ} {r : V → ℕ}

theorem ortho_norm {A : Block K m a} (ha : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have hu : IsProjection (1 : Block K a a) := ⟨by simp,by simp⟩
  have he := l2_opNorm_conjTranspose_mul_self A
  rw [ha] at he
  nlinarith [hu.norm_le_one]

theorem coordinate_frame (K : Type) [RCLike K] (ha : a ≤ m) :
    ∃ A : Block K m a, Aᴴ * A = 1 := by
  let e : Fin a → Fin m := Fin.castLE ha
  refine ⟨(1 : Block K m m).submatrix id e,?_⟩
  rw [conjTranspose_submatrix,conjTranspose_one]
  change (1 : Block K m m).submatrix e (Equiv.refl _) *
    (1 : Block K m m).submatrix (Equiv.refl _) e = 1
  rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one e (Fin.castLE_injective ha)]

theorem loss_continuous (T : Finset (V × V)) (X : Frames K d r) :
    Continuous (fun p : Frames K m r × Coefficients V => loss T X p.1 p.2) := by
  apply continuous_finsetSum
  intro e _
  have hm (v : V) : Continuous (fun p : Frames K m r × Coefficients V => p.1 v) :=
    (continuous_apply v).comp continuous_fst
  have hc : Continuous (fun p : Frames K m r × Coefficients V => cross p.1 e) :=
    (hm e.1).matrix_conjTranspose.matrix_mul (hm e.2)
  have hs : Continuous (fun p : Frames K m r × Coefficients V => p.2 e • cross X e) :=
    ((continuous_apply e).comp continuous_snd).smul continuous_const
  exact energy_continuous.comp (hc.sub hs)

theorem compact_stiefel (K : Type) [RCLike K] (m a : ℕ) :
    IsCompact {A : Block K m a | Aᴴ * A = 1} := by
  have : ProperSpace (Block K m a) := FiniteDimensional.proper_rclike K _
  have hcl : IsClosed {A : Block K m a | Aᴴ * A = 1} :=
    isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const
  apply (isCompact_closedBall (0 : Block K m a) 1).of_isClosed_subset hcl
  intro A hA
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ortho_norm hA

private theorem product_min {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (p : A → Prop) (q : B → Prop) (f : A → B → ℝ) (hp : IsCompact {x | p x})
    (hq : IsCompact {y | q y}) (x : A) (y : B) (hx : p x) (hy : q y)
    (hc : Continuous (fun v : A × B => f v.1 v.2)) :
    ∃ a b, p a ∧ q b ∧ ∀ u v, p u → q v → f a b ≤ f u v := by
  have hn : ({x | p x} ×ˢ {y | q y}).Nonempty := ⟨(x,y),hx,hy⟩
  obtain ⟨⟨u,v⟩,h,hm⟩ := (hp.prod hq).exists_isMinOn hn hc.continuousOn
  exact ⟨u,v,h.1,h.2,fun a b ha hb => hm (a := (a,b)) ⟨ha,hb⟩⟩

theorem minimizing_frames (T : Finset (V × V)) (X : Frames K d r)
    (l : Coefficients V) (hl : ∀ e, 0 ≤ l e ∧ l e ≤ 1) (hr : ∀ v, r v ≤ m) :
    ∃ (Y : Frames K m r) (θ : Coefficients V), Ortho Y ∧ Admissible l θ ∧
      ∀ (Z : Frames K m r) (p : Coefficients V), Ortho Z → Admissible l p →
        loss T X Y θ ≤ loss T X Z p := by
  let A := {Y : Frames K m r | Ortho Y}
  let B := {θ : Coefficients V | Admissible l θ}
  have hA : IsCompact A := isCompact_pi_infinite
    (s := fun v => {Y : Block K m (r v) | Yᴴ * Y = 1}) fun v => compact_stiefel K m (r v)
  have hB : IsCompact B := isCompact_pi_infinite
    (s := fun e => Set.Icc (l e) (1:ℝ)) fun _ => isCompact_Icc
  choose Y hY using fun v => coordinate_frame K (hr v)
  exact product_min Ortho (Admissible l) (loss T X) hA hB Y l hY
    (fun e => ⟨le_rfl,(hl e).2⟩) (loss_continuous T X)

/-- One-sided first variation for a whole finite family of unequal blocks. -/
theorem minimum_variation (T : Finset (V × V))
    (A : ∀ e : V × V, Block K (r e.1) (r e.2))
    (W : ∀ e : V × V, ℝ → Block K (r e.1) (r e.2))
    (hc : ∀ e, ContinuousAt (W e) 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), (∑ e ∈ T, energy (A e)) ≤
      ∑ e ∈ T, energy (A e + s • W e s)) :
    0 ≤ ∑ e ∈ T, pair (A e) (W e 0) := by
  let f := fun s : ℝ => ∑ e ∈ T, (2 * pair (A e) (W e s) + s * energy (W e s))
  have hf : ContinuousAt f 0 := by
    unfold ContinuousAt f
    apply tendsto_finsetSum
    intro e _
    have hc' : Continuous (pair (A e)) := RCLike.continuous_re.comp
      (continuous_const.matrix_mul continuous_id).matrix_trace
    have he := hc'.continuousAt.comp (hc e)
    exact (continuousAt_const.mul he).add
      (continuousAt_id.mul (energy_continuous.continuousAt.comp (hc e)))
  have hn : 0 ≤ f 0 := by
    apply ge_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0))
    filter_upwards [h, self_mem_nhdsWithin] with s hs hp
    simp only [energy_expand] at hs
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hh : 0 ≤ s * f s := (le_add_iff_nonneg_right _).mp hs
    exact nonneg_of_mul_nonneg_right hh (show 0 < s from hp)
  simp only [f,zero_mul,add_zero,← Finset.mul_sum] at hn
  linarith

end BoundaryDomains.Bounds
