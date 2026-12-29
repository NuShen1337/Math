import Theoretical.Inverse.ExactClock.DiagonalControls
import Theoretical.Inverse.ExactClock.SiteShuffle
import Theoretical.Inverse.ExactClock.ComplexCoin

/-! # The seven actual unitaries at a prescribed order -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

open Program

theorem seven_matrices (d : ℕ) :
    ∃ X : Input d, Feasible .complex X ∧
      reading L.p L.q (defect (X 0)) (defect (X 1)) = lines (L.inputValues d) ∧
      nextReading L.p L.q (defect (X 0)) (defect (X 1)) =
        lines (L.slow ∘ L.inputValues d) ∧
      X 2 = 1 ∧ X 3 = 1 ∧ X 6 = parityCoin d ∧
      X 4 * lines (L.inputValues d) * (X 4)ᴴ = lines (L.inputValues d ∘ shuffle false) ∧
      X 5 * lines (L.inputValues d) * (X 5)ᴴ = lines (L.inputValues d ∘ shuffle true) := by
  obtain ⟨M,hm,hM⟩ := site_shuffle false (L.inputValues d)
  obtain ⟨N,hn,hN⟩ := site_shuffle true (L.inputValues d)
  have ha : ∀ i, L.inputValues d i ∈ Set.Icc (0:ℝ) 1 := L.input_mem
  refine ⟨![L.inputPhases (L.inputValues d),-1,1,1,M,N,parityCoin d],?_,
    L.read_phases ha,L.follow_phases ha,rfl,rfl,rfl,hM,hN⟩
  intro i
  refine ⟨?_,fun _ _ => by trivial⟩
  fin_cases i
  · exact L.phases_unitary ha
  · change (-1 : Square d) ∈ unitary _
    constructor <;> simp
  · exact one_mem _
  · exact one_mem _
  · exact hm
  · exact hn
  · exact parity_unitary d

end BoundaryDomains.Clock.Curve
