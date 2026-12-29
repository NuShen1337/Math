import Paper.Bounds.Frames.SymmetricFrames
import Theoretical.Bounds.Distances.Color

/-! # Uniform estimates for a graph with bounded degree -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {V W : Type*} {d m B R s Δ : ℕ} {r : V → ℕ} {ε : ℝ}

/-- One output works at once for every choice of norms on the block spaces. -/
theorem uniform_error [Fintype V] (X : Frames K d r) (hx : Ortho X)
    (S : V → Finset V) (T : Finset (V × V)) (hc : Covers S T)
    (hb : ∀ v, load r S v ≤ B) (hm : B < m)
    (he : (B : ℝ) / (m-B : ℝ) ≤ ε) :
    ∃ Y : Frames K m r, Ortho Y ∧ ∀ e ∈ T,
      ‖cross Y e - cross X e‖ ≤ ε ∧
      ∀ N : Block K (r e.1) (r e.2) → ℝ, (∀ A, 0 ≤ N A) →
        (∀ (t : ℝ) (A), N (t • A) = |t| * N A) →
        N (cross Y e - cross X e) ≤ ε * N (cross X e) := by
  obtain ⟨Y,θ,hy,hθ⟩ := common_frames X hx S T hc (fun v => (hb v).trans_lt hm)
  refine ⟨Y,hy,fun e h => ?_⟩
  obtain ⟨h₁,h₂,hs⟩ := hθ e h
  have ht : 1-ε ≤ θ e := (sub_le_sub_left he 1).trans
    ((radialFloor_uniform (hb _) (hb _) hm).trans h₁)
  exact ⟨radial_error hs ht h₂ (cross_contracts hx e),radial_relative hs ht h₂⟩

/-- Zero input blocks stay zero for the very frames that meet the error bound. -/
theorem compress [Fintype V]
    {m d B : ℕ} {r : V → ℕ} {η : ℝ} (X : Frames K d r) (hx : Ortho X)
    (S : V → Finset V) (T : Finset (V × V)) (hc : Covers S T)
    (hb : ∀ v, load r S v ≤ B) (hm : B < m)
    (he : (B : ℝ) / (m-B : ℝ) ≤ η) :
    ∃ Y : Frames K m r, Ortho Y ∧ ∀ e ∈ T,
      ‖cross Y e - cross X e‖ ≤ η ∧ (cross X e = 0 → cross Y e = 0) := by
  obtain ⟨Y,hy,hY⟩ := uniform_error X hx S T hc hb hm he
  refine ⟨Y,hy,fun e h => ⟨(hY e h).1,fun hz => ?_⟩⟩
  have scale (t : ℝ) (A : Block K (r e.1) (r e.2)) : ‖t • A‖ = |t| * ‖A‖ := by
    have hs : t • A = (t : K) • A := by
      ext i j
      simp [RCLike.real_smul_eq_coe_mul]
    rw [hs,norm_smul,RCLike.norm_ofReal]
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  simpa only [hz,sub_zero,norm_zero,mul_zero] using
    (hY e h).2 (fun A => ‖A‖) norm_nonneg scale

/-- The prescribed order gives one symmetric scaling and both error estimates,
including at zero load and order zero. -/
theorem error_at_budget [Fintype V] (X : Frames K d r) (hx : Ortho X)
    (S : V → Finset V) (T : Finset (V × V)) (hc : Covers S T)
    (hb : ∀ v, load r S v ≤ B) (he : 0 < ε)
    (hm : (B : ℝ) * (1 + 1 / ε) ≤ m) :
    ∃ (Y : Frames K m r) (θ : Coefficients V), Ortho Y ∧
      (∀ i j, θ (i,j) = θ (j,i)) ∧ ∀ e ∈ T,
      1 - ε ≤ θ e ∧ θ e ≤ 1 ∧ cross Y e = θ e • cross X e ∧
      ‖cross Y e - cross X e‖ ≤ ε ∧
      ∀ N : Block K (r e.1) (r e.2) → ℝ, (∀ A, 0 ≤ N A) →
        (∀ (t : ℝ) (A), N (t • A) = |t| * N A) →
        N (cross Y e - cross X e) ≤ ε * N (cross X e) := by
  obtain ⟨Y,θ,hy,hs,ht⟩ := symmetric_frames X hx S T hc hb he hm
  refine ⟨Y,θ,hy,hs,fun e h => ?_⟩
  obtain ⟨hl,hu,hr⟩ := ht e h
  exact ⟨hl,hu,hr,radial_error hr hl hu (cross_contracts hx e),radial_relative hr hl hu⟩

theorem bounded_frames [Fintype W] (X : Frames K d r) (hx : Ortho X) (hr : ∀ v, r v ≤ R)
    (g : V → W) (C : W → Finset V) (N : V → Finset V) (E : Finset (V × V))
    (hc : ∀ v, v ∈ C (g v)) (hs : ∀ w, (C w).card ≤ s) (hN : ∀ v, (N v).card ≤ Δ)
    (hE : ∀ e ∈ E, e.1 ∈ N e.2 ∧ e.2 ∈ N e.1) (he : 0 < ε) :
    ∃ Y : Frames K ⌈((s*R*(1+s*Δ) : ℕ) : ℝ)*(1+1/ε)⌉₊ r, Ortho Y ∧
      (∀ u v, g u = g v → cross Y (u,v) = cross X (u,v)) ∧
      ∀ e ∈ E, ‖cross Y e - cross X e‖ ≤ ε := by
  obtain ⟨S,T,hc',hS,hT⟩ := group_neighborhoods g C N E hc hs hN hE
  obtain ⟨Y,θ,hy,_,hh,ht⟩ := hard_group_frames X hx g S T hc'
    (group_load (group_rank_le X g C hc hs hr) hS) he
  refine ⟨Y,hy,hh,fun e h => ?_⟩
  obtain ⟨hl,hu,hθ⟩ := ht _ _ (hT e h)
  exact radial_error hθ hl hu (cross_contracts hx e)

end BoundaryDomains.Bounds
