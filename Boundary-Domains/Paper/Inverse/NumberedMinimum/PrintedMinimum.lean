import Paper.Inverse.GraphMinimum.MinimumGraph
import Paper.Inverse.NumberedMinimum.NumberedCharge
import Paper.Inverse.NumberedMinimum.IsolatedShift

/-! # An effective pointwise minimum preserving the positive-window bound -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Program Short Compiler Compiler.SharpCode
open scoped Classical

variable {V J : Type} {A B : Diagram} {d n : ℕ} {z : ℝ}

theorem Diagram.lower_spec (A B : Diagram) :
    let Z := A.lowerOf B
    let G := Z.1.G
    let K := (Z.2:ℝ)
    (∀ d, 0 < d → optimum .complex G.Adj (11*d) 0 =
      K + min (optimum .complex A.G.Adj d 0) (optimum .complex B.G.Adj d 0)) ∧
    strict .complex G.Adj = K + min (strict .complex A.G.Adj) (strict .complex B.G.Adj) ∧
    soft .complex G.Adj = K + min (soft .complex A.G.Adj) (soft .complex B.G.Adj) ∧
    ∀ d, 0 < d → ∀ z, 0 ≤ z →
      K + min (optimum .complex A.G.Adj d z) (optimum .complex B.G.Adj d z) ≤
        optimum .complex G.Adj (11*d) z := by
  let P := pairInput A B
  let D := P.reserveRows.diagram
  let K := (P.reserveRows.quota:ℝ)
  have h (d : ℕ) (hd : 0 < d) :
      K - optimum .complex D.G.Adj (11*d) 0 =
      (↑(A.n*B.n):ℝ) - min (optimum .complex A.G.Adj d 0) (optimum .complex B.G.Adj d 0) := by
    rw [show K - optimum .complex D.G.Adj (11*d) 0 =
      price .complex (pairedRows A B) d 0 from P.reserve_ledger.1 d hd,pairedRows_eq,
      Minimum.meet_order _ _ hd,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hs : K - strict .complex D.G.Adj =
      (↑(A.n*B.n):ℝ) - min (strict .complex A.G.Adj) (strict .complex B.G.Adj) := by
    rw [show K - strict .complex D.G.Adj =
      best .complex (pairedRows A B) 0 from P.reserve_ledger.2.1,pairedRows_eq,
      Minimum.meet_best,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have ha : K - soft .complex D.G.Adj =
      (↑(A.n*B.n):ℝ) - min (soft .complex A.G.Adj) (soft .complex B.G.Adj) := by
    rw [show K - soft .complex D.G.Adj =
      limiting .complex (pairedRows A B) from P.reserve_ledger.2.2,pairedRows_eq,
      Minimum.meet_limit,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨ha',hb'⟩ := D.extra_endpoints (A.n*B.n)
  dsimp only [lowerOf]
  refine ⟨fun d hd => ?_,?_,?_,fun d hd z hz => ?_⟩
  · rw [extra_order _ _ (by positivity) le_rfl]
    exact (show optimum .complex D.G.Adj (11*d) 0 + ↑(A.n*B.n) =
      K + min (optimum .complex A.G.Adj d 0) (optimum .complex B.G.Adj d 0) by linarith [h d hd])
  · exact ha'.trans (by change _ = K + _; linarith)
  · exact hb'.trans (by change _ = K + _; linarith)
  · have hw : K - optimum .complex D.G.Adj (11*d) z ≤ price .complex (pairedRows A B) d z :=
      P.unchanged_window hd hz
    rw [pairedRows_eq] at hw
    have hw' := hw.trans (Minimum.meet_write _ _ hd hz)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hw'
    rw [extra_order _ _ (by positivity) hz]
    change K + _ ≤ optimum .complex D.G.Adj (11*d) z + _
    linarith

end BoundaryDomains.CodeGraph
