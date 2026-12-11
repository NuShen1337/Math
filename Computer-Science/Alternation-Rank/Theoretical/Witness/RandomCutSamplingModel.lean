import Paper.FairSamplingModel
import Mathlib.Logic.Equiv.Fin.Basic

namespace NPOracle.RandomCutSampling

open FairSampling

variable {d r b : Nat}

/-- Split consecutive fair bits into fixed-size blocks and stop at the
first accepted label, or report failure after all blocks. -/
def attempt (e : Transcript b ≃ Fin d ⊕ Fin r) (t : Nat) (x : Transcript (t*b)) :
    Option (Fin d) :=
  first (fun i : Fin t => e (fun j => x (finProdFinEquiv (i,j))))

def sample (e : Transcript b ≃ Fin d ⊕ Fin r) (fallback : Fin d) (t : Nat)
    (x : Transcript (t*b)) : Fin d := (attempt e t x).getD fallback

noncomputable def prob {X : Type} [Fintype X] (p : X → Prop) : ℝ :=
  (eventCount X p : ℝ) / Fintype.card X

end NPOracle.RandomCutSampling
