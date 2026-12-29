import Paper.Bounds.Flow.MaskFactor
import Theoretical.Bounds.Flow.NearbyFrames
import Theoretical.Foundations.Costs.SupportBasis

/-! # Lifting a near packing to a strict packing in the original space plus one row per column -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Reduction

variable [Fintype V]

theorem lift_table (hL : ∀ v, ¬E v v) (hs : ∀ u v, E u v → E v u)
    (hd : ∀ u, degree E u ≤ Δ) (hz : 0 ≤ z) (hp : Fits F E z P) :
    ∃ Q : Table V (d + totalRank P), Fits .complex E 0 Q ∧
      (∀ v, (Q v).rank = (P v).rank) ∧
      ∀ v, ‖Q v - extend (totalRank P) (P v)‖ ≤ 2*((Δ:ℝ)*z + Real.sqrt (Δ*z)) := by
  let r := fun v => (P v).rank
  let x := (Δ:ℝ)*z
  have hx : 0 ≤ x := by unfold x;positivity
  choose X hi he using fun v => (hp.proj v).basis
  obtain ⟨e⟩ := make_labels r
  let H := (columns e X)ᴴ * columns e X
  have hh : H.IsHermitian := (posSemidef_conjTranspose_mul_self _).isHermitian
  have hb (v u) (hvu : E v u) : ‖block ℂ e v u H‖ ≤ z := by
    unfold H
    rw [block_columns,cross_control (hi v) (hi u),he,he]
    exact hp.edge v u hvu
  obtain ⟨Y,hY,hc⟩ := factor_mask e hL hs hd hh hz hb
  let W := fun v => cover x (X v) (Y v)
  have hw (v) : (W v)ᴴ*W v = 1 := cover_iso hx (hi v) (hY v)
  refine ⟨fun v => W v * (W v)ᴴ,
    ⟨fun v => (frame_projection (hw v)).1,fun _ _ _ => trivial,?_⟩,
    fun v => (frame_projection (hw v)).2,?_⟩
  · intro v u hvu
    have h0 := hc v u hvu
    unfold H at h0
    rw [block_columns] at h0
    have ho : (W v)ᴴ * W u = 0 := cover_orth x h0
    change ‖W v * (W v)ᴴ * (W u * (W u)ᴴ)‖ ≤ 0
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (W v)ᴴ,ho,Matrix.zero_mul,Matrix.mul_zero,norm_zero]
  · intro v
    have hg := cover_projection hx (hi v) (hY v)
    rw [he] at hg
    exact hg

theorem lift_packing (hL : ∀ v, ¬E v v) (hs : ∀ u v, E u v → E v u)
    (hd : ∀ u, degree E u ≤ Δ) (hz : 0 < z) (hp : Fits F E z P) :
    ∃ Q : Table V (d + totalRank P), Fits .complex E 0 Q ∧
      (∀ v, (Q v).rank = (P v).rank) ∧ totalRank Q = totalRank P ∧
      ∀ v, ‖Q v - extend (totalRank P) (P v)‖ ≤ 2*((Δ:ℝ)*z + Real.sqrt (2*Δ*z)) := by
  obtain ⟨Q,hQ,hr,he⟩ := lift_table hL hs hd hz.le hp
  refine ⟨Q,hQ,hr,Finset.sum_congr rfl fun v _ => hr v,fun v => (he v).trans ?_⟩
  have hx : (Δ:ℝ)*z ≤ 2*Δ*z := by nlinarith [show 0 ≤ (Δ:ℝ)*z by positivity]
  gcongr

end BoundaryDomains.Bounds.Flow
