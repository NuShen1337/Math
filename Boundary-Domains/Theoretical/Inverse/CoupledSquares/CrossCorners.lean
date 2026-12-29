import Theoretical.Inverse.CoupledSquares.CornerEstimates
import Theoretical.Inverse.PauliPairs.PairOrder

/-! # The full family of approximate signed commutation relations -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

variable {T : Family r d}

theorem extracted (h : ∀ q, Resolution 1 (T q)) (hs : Consistent T (656*z)) (hz : 0 ≤ z) :
    Approx partner (30000*z) (extract T) := by
  refine ⟨fun _ => read_sign h _,?_⟩
  rintro ⟨⟨i,s⟩,a⟩ ⟨⟨j,t⟩,b⟩
  by_cases he : i = j
  · subst j
    exact (same_square h hs (by positivity) i (s,a) (t,b)).trans (by linarith)
  simp [partner,Pauli.residual,phase,he,extract]
  exact (between h hs he (s,a) (t,b)).trans (by linarith)

end BoundaryDomains.Coupled
