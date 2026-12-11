import Statement
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold

namespace NPOracle

namespace ParallelScore

/-- The first query at a threshold tests feasibility. The remaining queries
are its positive output-bit projections. -/
abbrev Address (bound width : Nat) := Fin (bound + 1) × Option (Fin width)

noncomputable def answer {T : Type} {bound width : Nat}
    (cert : T → Prop) (score : T → Nat) (out : T → Transcript width)
    (addr : Address bound width) : Bool :=
  let trimmed := ∃ t, cert t ∧ addr.1.val ≤ score t ∧
    match addr.2 with
    | none => True
    | some i => out t i = true
  @decide trimmed (Classical.propDecidable _)

def bestCut {bound width : Nat} (a : Address bound width → Bool) : Nat :=
  (Finset.univ : Finset (Fin (bound + 1))).sup fun c => if a (c, none) then c.val else 0

def recover {bound width : Nat} (a : Address bound width → Bool) : Transcript width :=
  if hs : bestCut a < bound + 1 then
    fun i => a (⟨bestCut a, hs⟩, some i)
  else zeroTranscript width

end ParallelScore

end NPOracle
