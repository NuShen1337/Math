import Theoretical.Inverse.ProcessorPath.JoinWord
import Paper.Inverse.StackClock.UpperProgram

/-! # A program price from independently chosen witnesses at the payment dates -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {Q K : Type} [Fintype Q] [Fintype K] [Fintype V] [DecidableEq Q] [DecidableEq K]
  {C : Machine Q K} {a : Q × Bool → Op V} {T : ℕ → ℕ}

theorem printed_upper (siegel : Factor.SiegelFourSquares)
    (hh : Dated (schedule C a) T) (hu : UnitStream u) (hs : 0 ≤ s)
    (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1) (h : Supplies F (schedule C a) T u s) :
    best F (program (engine C a) p (speed C a)) s ≤ 2+debit p (stream T u) := by
  apply program_upper siegel _ (hu.sparse T) hs hp hp'
  intro n hn r hr
  obtain ⟨d,hd,g,hg⟩ := h.prefix hr n
  exact ⟨d,hd,_,(hh.path hg hs hr.le).window hn hs⟩

end BoundaryDomains.Controller
