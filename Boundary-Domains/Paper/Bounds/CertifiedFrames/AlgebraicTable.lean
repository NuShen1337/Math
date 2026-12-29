import Paper.Bounds.FrameReconstruction.RankCertificate

/-! # One exact rational table from signed input intervals, with a common budget -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

variable {V : Type} [Fintype V] {E : V → V → Prop} {T : Table V d} {z η : ℝ}

theorem algebraic_table (hd : 0 < d) (hη : 0 < η) (ht : η ≤ 1)
    (hp : Fits .real E z T) (hf : ∀ v u w, RealAlg (T v u w)) :
    ∃ C : V → Fin d → Fin d → Isolator.Data, (∀ v, Input (C v) (T v)) ∧
    ∃ h : ∀ v, Ready (readRank (oracle (C v))) (oracle (C v)),
      let N := ⌈16*(d:ℝ)/η⌉₊
      let Q := fun v => (calculate (C v) (h v) N).map (Rat.castHom ℂ)
      Fits .rational E (z+η/4) Q ∧
      (∀ v, (Q v).rank = (T v).rank) ∧ (∀ v, ‖T v-Q v‖ ≤ η/8) ∧
      ∃ b ≤ JointBudget.allowance (Fintype.card V) d η, Clears b Q := by
  choose c hc using fun v => has_code (hf v)
  let h := fun v => input_ready (hc v) (hp.proj v) (hf v)
  refine ⟨c,hc,h,?_⟩
  intro N Q
  have hn : 0 < N := Nat.ceil_pos.mpr (by positivity)
  choose X M _ _ hx hy he hq using
    fun v => computed_frame (hc v) (hp.proj v) (hf v) hn
  have eq : Q = fun v => columnProjection
      (GridCost.integral (GridCost.rounded N (lift (M v) N))) := funext hq
  rw [eq]
  exact ApproximateFrame.approximate_table hd hη ht hp X
    (fun v => lift (M v) N) hx hy (fun _ => mesh_real _ _) he

end BoundaryDomains.Bounds.FrameCode
