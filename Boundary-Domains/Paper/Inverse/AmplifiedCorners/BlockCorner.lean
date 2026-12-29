import Paper.Inverse.AmplifiedCorners.BlockPacking
import Theoretical.Inverse.Amplification.MatrixFactor
import Paper.Inverse.CornerPayment.LimitingPenalty

/-! # Rank payments in all corners of each finite matrix amplification -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Filter Tracial
open scoped Classical

variable {k n : ℕ} {w : Ultrafilter ℕ} {G : SimpleGraph (Fin n)}

theorem amplified_payment (hk : 0 < k) (hw : (w : Filter ℕ) ≤ atTop) :
    ∃ D : Scale (Matrix (Fin k) (Fin k) (Tracial.Product w)),
      (∀ a, D.tr a = (matrixTrace (Tracial.tau w) (Fin k) a).re) ∧
      (∀ a, CutAt (matrixTrace (Tracial.tau w) (Fin k)) a (D.rs a)) ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (e : Finset (Fin n × Fin n)), Covers G e → 0 < n →
      ∀ P H Z X, IsStarProjection H → Between H H Z →
        IsStarProjection P → H*P=P → star X=X →
        D.rk (paid n P Z X) ≤ soft .complex G.Adj/n * D.tr H + ((n:ℝ)+1)*account D e P Z X := by
  let _ : NeZero k := ⟨hk.ne'⟩
  have hf := (fixed_factor w hw).amplify (Fin k)
  have heq : (fun a b : Fin k => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin k)) := Subsingleton.elim _ _
  rw [heq] at hf
  obtain ⟨D,ht,hs⟩ := factor_model hf
  refine ⟨D,ht,hs,?_⟩
  intro n G e he hn P H Z X hh hz hp hi hx
  obtain ⟨h₀,h₁⟩ := extend_move hh hz
  obtain ⟨ha,hb,hc⟩ := graph_range G .complex
  have hv := corner_payment (closed_all D) he hn hh h₀ h₁ hp hi hx
    (fun _ => Subring.mem_top _) (ha.trans hb) hc
    (fun _ hg hy _ => amplified_soft hk hw ht hp hg hy)
  rwa [extend_post hz hp hi,extend_account hz hp hi] at hv

end BoundaryDomains.Payment
