import Statement.Inverse.EffectiveProgram.TapeProgram
import Theoretical.Inverse.Specialize.ParametricContests
import Paper.Inverse.GamesInput.CommonCost
import Paper.Inverse.ContestSeries.CostPattern

/-! # Common costs for all enumerator indices using one finite printer -/

namespace BoundaryDomains.CodeGraph

open Controller Counter Program Effective Discount

theorem common_input (siegel : Factor.SiegelFourSquares)
    {E : ℕ → Prop} {p : Cmd} {T : ℕ → ℕ} {L : ℕ → Contest} {b : ℕ → Bool}
    (he : Lists Zero E) (hr : Run Zero T) (hs : Run Zero (fun i => (L i).slots))
    (hg : GamePrint (printer p) T L) (ht : ∀ i, (i+2)^3*(T i+1) ≤ T (i+1))
    (hb : ∀ i, b i=true ↔ interlace E i) (hd : ∀ i, (L i).Decides (b i)) :
    ∃ (u : ℝ) (W : Weights), Price E u ∧ u=quoted W (interlace E) (discount p false) ∧
      ∀ F, best F (tape p false).expr 0 = u := by
  let := memoryEncoding p
  let := Encodable.decidableEqOfEncodable (CPU p)
  let C := Counter.engine p
  let a := tag p
  let A := emit false a
  let k := speed C A
  obtain ⟨hp,hq,_⟩ := price_ok C A
  obtain ⟨hi,W,_,_,hw⟩ := price_pattern (k:=k) he hg hr hs ht hb hp hq
  exact ⟨_,W,hi,hw,common_cost (C:=C) (a:=a) siegel hg hd⟩

theorem all_inputs (siegel : Factor.SiegelFourSquares) (hm : MIPHalting) :
    ∃ P : Template, ∀ e, ∃ (u : ℝ) (W : Weights), Price (listed e) u ∧
      u=quoted W (interlace (listed e)) (discount (P.atIndex e) false) ∧
      ∀ F, best F (tape (P.atIndex e) false).expr 0 = u := by
  obtain ⟨P,hP⟩ := contest_indices hm
  refine ⟨P,fun e => ?_⟩
  obtain ⟨T,L,b,hr,hs,hg,ht,hb,hd⟩ := hP e
  exact common_input siegel (listed_at e) hr hs hg ht hb hd

end BoundaryDomains.CodeGraph
