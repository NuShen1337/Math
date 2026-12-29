import Paper.Bounds.FrameReconstruction.ReadingTable
import Theoretical.Inverse.InputCoverage.AlgebraicIntervals

/-! # A uniform conversion of encoded algebraic projections to rational projections -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

theorem encoded_algebraic (hc : Input C P) (u v : Fin d) : RealAlg (P u v) := by
  have ha := Isolator.algebraic_iff_defines.mpr ⟨C u v,(hc u v).2.1⟩
  let f : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ
  have he : IsAlgebraic ℚ (((P u v).re : ℝ) : ℂ) :=
    (isAlgebraic_algHom_iff f f.injective).mpr ha
  rw [real_entry (hc u v).1] at he
  exact ⟨(hc u v).1,he.isIntegral⟩

theorem rank_certificate (hc : Input C P) (hp : IsProjection P) :
    readRank (oracle C) = P.rank ∧
    ∃ h : Ready (readRank (oracle C)) (oracle C),
    ∀ (η : ℝ) (N : ℕ), 0 < η → η ≤ 1 → 0 < N → 16*(d:ℝ) ≤ N*η →
      let Q := (calculate C h N).map (Rat.castHom ℂ)
      IsProjection Q ∧ Entries .rational Q ∧ Q.rank = P.rank ∧ ‖P-Q‖ ≤ η/8 ∧
      ∃ b : ℕ, 0 < b ∧ b ≤ (2*N)^(2*P.rank) ∧
        ∀ i j, ∃ a : ℤ, (b:ℂ)*Q i j = (a:ℂ) := by
  have hf := encoded_algebraic hc
  refine ⟨rank_read (oracle_records hc) hp,input_ready hc hp hf,?_⟩
  intro η N hη ht hn hN
  obtain ⟨X,M,_,_,hx,hy,he,hq⟩ := computed_frame hc hp hf hn
  rw [hq]
  exact ApproximateFrame.certified_plane hη ht hn hN hp hx hy (mesh_real M N) he

end BoundaryDomains.Bounds.FrameCode
