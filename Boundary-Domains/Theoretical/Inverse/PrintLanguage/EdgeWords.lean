import Theoretical.Inverse.PrintLanguage.CommonWords
import Theoretical.Inverse.PrintLanguage.SquareWords

/-! # Computable edge words including empty edge sets -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Effective

theorem edge_words {u : ℕ → ℕ} {p : ℕ → ℕ → ℕ → Prop}
    (hu : Run Zero u) (hp : Computes Zero (fun z : ℕ × ℕ × ℕ => p z.1 z.2.1 z.2.2)) :
    Computable (fun a => spell (pairRows (u a) (p a) Request.edge)) := by
  exact compute_pairs (f:=fun _ => Request.edge) hu.computable hp
    (compute_edge (Computable.fst.comp .snd) (Computable.snd.comp .snd))

end BoundaryDomains.Counter
