import Paper.Foundations.ChainEndpoints.QuantumComparison
import Paper.Foundations.Dedicated.PentagonGain
import Theoretical.Foundations.ChainEndpoints.PentagonSet
import Theoretical.Foundations.SingleCharge.EdgeOrientation

/-! # All five-cycle packing values and the dedicated reward margin -/

noncomputable section
namespace BoundaryDomains.Cycle

open Matrix Finset Real
open scoped Classical Matrix Matrix.Norms.L2Operator

theorem five_parameters (F : Coeff) {N : ℕ} (hn : 5 ≤ N) :
    pentagonGraph.indepNum = 2 ∧ Flips.quantumNumber F pentagonGraph = 2 ∧
    strict F pentagonGraph.Adj = 2 ∧ soft F pentagonGraph.Adj = 2 ∧
    2 < beta (edges 2) 2 ∧
    Dedicated.success (edges 2) (plane 2) (N-5) -
      (1-1/(N:ℝ) + 2/(N:ℝ)^2) = (5*Real.sqrt 5-11)/(8*(N:ℝ)^2) := by
  have he := Pricing.same_envelope (G := pentagonGraph) (E := edges 2) (fun _ _ => Iff.rfl) F
  obtain ⟨hs,ha⟩ := pentagon F
  rw [strict,he] at hs
  rw [soft,he] at ha
  obtain ⟨hc,hq⟩ := Flips.parameter_chain F pentagonGraph
  rw [strict,hs] at hq
  have hu : Flips.quantumNumber F pentagonGraph ≤ 2 := by exact_mod_cast hq
  obtain ⟨_,hx,_,hr,hb⟩ := Dedicated.winning_pentagon hn
  rw [(pentagon .complex).1] at hr
  refine ⟨le_antisymm (hc.trans hu) pentagon_set,le_antisymm hu (pentagon_set.trans hc),
    hs,ha,hr.trans_le hb,?_⟩
  rw [hx]
  have hp : (N:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end BoundaryDomains.Cycle
