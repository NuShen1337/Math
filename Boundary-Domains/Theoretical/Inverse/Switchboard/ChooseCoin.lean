import Theoretical.Inverse.Switchboard.ReadPosition
import Theoretical.Inverse.Switchboard.PositionMap
import Theoretical.Inverse.Switchboard.ExchangePair
import Theoretical.Inverse.Programs.ProgramPrice

/-! # Seven rational controls on one space, independent of the depth of the clock -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem Trajectory.seven (a : Trajectory p q) (F : Coeff) (N : ℕ) :
    ∃ X : Input (8*2^N), Feasible F X ∧
      Clock.reading p q (defect (X 0)) (defect (X 1)) = display (a.values N) ∧
      nextReading p q (defect (X 0)) (defect (X 1)) = display (a.nextValues N) ∧
      X 2 = 1 ∧ X 3 = 1 ∧ X 6 = coins (2^N) ∧
      (∀ v, X 4 * display v * (X 4)ᴴ = display (v ∘ shuffle false)) ∧
      (∀ v, X 5 * display v * (X 5)ᴴ = display (v ∘ shuffle true)) := by
  obtain ⟨U,V,hu,he,hv,hf,hy,hn⟩ := a.controls F N
  obtain ⟨M,hm,hm',hM⟩ := site_permutation F false (2^N)
  obtain ⟨L,hl,hl',hL⟩ := site_permutation F true (2^N)
  refine ⟨![U,V,1,1,M,L,coins (2^N)],?_,hy,hn,rfl,rfl,rfl,hM,hL⟩
  intro i
  fin_cases i
  · exact ⟨hu,he⟩
  · exact ⟨hv,hf⟩
  · exact feasible_identity F (8*2^N) (V:=Controls) 2
  · exact feasible_identity F (8*2^N) (V:=Controls) 3
  · exact ⟨hm,hm'⟩
  · exact ⟨hl,hl'⟩
  · exact coin_admissible F _

end BoundaryDomains.Clock
