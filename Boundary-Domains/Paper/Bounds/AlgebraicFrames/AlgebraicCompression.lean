import Theoretical.Bounds.AlgebraicFrames.SampleTests
import Theoretical.Bounds.Compression.Compression

/-! # An algebraic common frame with every block in the prescribed interval -/

noncomputable section
namespace BoundaryDomains.Bounds.AlgFrame

open Finset Filter Topology
open scoped Classical ComplexOrder

open FiniteTest Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} {K : Type} [RCLike K] {m d : ℕ} {r : V → ℕ}

variable [Fintype V]

theorem algebraic_witness (X : Frames K d r) (T : Finset (V × V))
    (L U : Coefficients V) (hx : ∀ e ∈ T, ∀ i j, IsAlgebraic ℚ (cross X e i j))
    (hl : ∀ e ∈ T, IsAlgebraic ℚ (L e)) (hu : ∀ e ∈ T, IsAlgebraic ℚ (U e))
    (Y : Frames K m r) (θ : Coefficients V) (ho : Ortho Y)
    (he : ∀ e ∈ T, L e ≤ θ e ∧ θ e ≤ U e ∧ cross Y e = θ e • cross X e) :
    ∃ (Z : Frames K m r) (t : Coefficients V), Ortho Z ∧
      (∀ v i j, IsAlgebraic ℚ (Z v i j)) ∧ (∀ e, IsAlgebraic ℚ (t e)) ∧
      ∀ e ∈ T, L e ≤ t e ∧ t e ≤ U e ∧ cross Z e = t e • cross X e := by
  have hp : ∀ᶠ n in atTop, ∀ e ∈ T, L e ≤ atIndex n (θ e) ∧ atIndex n (θ e) ≤ U e ∧
      cross (atOrder n Y) e = atIndex n (θ e) • cross X e := by
    refine (T.eventually_all).mpr fun e h => ?_
    obtain ⟨h₁,h₂,h₃⟩ := he e h
    filter_upwards [samples_interval (hl e h) (hu e h) ⟨h₁,h₂⟩,samples_radial (hx e h) h₃]
      with n h₄ h₅
    exact ⟨h₄.1,h₄.2,h₅⟩
  obtain ⟨n,hn,hp'⟩ := ((samples_ortho ho).and hp).exists
  exact ⟨atOrder n Y,fun e => atIndex n (θ e),hn,fun _ _ _ => alg_entry n _,
    fun _ => algebraic n _,hp'⟩

theorem algebraic_common_frames (X : Frames K d r) (ho : Ortho X)
    (hx : ∀ v i j, IsAlgebraic ℚ (X v i j))
    (S : V → Finset V) (T : Finset (V × V)) (hc : Covers S T) (hm : ∀ v, load r S v < m) :
    ∃ (Y : Frames K m r) (θ : Coefficients V), Ortho Y ∧
      (∀ v i j, IsAlgebraic ℚ (Y v i j)) ∧ (∀ e, IsAlgebraic ℚ (θ e)) ∧
      ∀ e ∈ T, radialFloor m (load r S e.1) (load r S e.2) ≤ θ e ∧ θ e ≤ 1 ∧
        cross Y e = θ e • cross X e := by
  obtain ⟨Y,θ,hY,ht⟩ := common_frames X ho S T hc hm
  exact algebraic_witness X T (fun e => radialFloor m (load r S e.1) (load r S e.2))
    (fun _ => 1) (fun e _ => algebraic_cross hx e) (fun _ _ => floor_algebraic _ _ _)
    (fun _ _ => isAlgebraic_one) Y θ hY ht

end BoundaryDomains.Bounds.AlgFrame
