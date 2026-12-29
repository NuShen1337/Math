import Theoretical.Inverse.PrintedWords.StepRecursive
import Theoretical.Foundations.Oracle.BasicRun

/-! # The end marker has a computable indicator -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Effective

theorem end_computable {Q : Type} [Fintype Q] (C : Machine Q (Fin k)) (a : Q × Bool → Mark) :
    Run Zero (fun i => if (output C a i).endRow then 1 else (0:ℕ)) := by
  let : Primcodable Q := Primcodable.ofEquiv (Fin (Fintype.card Q)) (Fintype.equivFin _)
  exact Run.of_computable (((Primrec.dom_finite
    (fun b => if (a b).endRow then 1 else (0:ℕ))).comp
    ((active_rec C).comp (state_rec C))).to_comp)

end BoundaryDomains.Counter
