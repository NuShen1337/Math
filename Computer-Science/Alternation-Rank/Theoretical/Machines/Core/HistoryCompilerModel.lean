import Theoretical.Machines.BitOracle.NPProgramBridgeModel
import Theoretical.Machines.BitOracle.BitQuerySubstitutionModel

namespace NPOracle.BitOracleReplay

open RankTruncation BitEmit BitOracleTime RawSATBatch SATQueryCertificate

abbrev Graphs (c p : Polynomial Nat) :=
  (w : List Bool) → Transcript (c.eval w.length) → SignedDAG (p.eval w.length)

def SignsClock {c p : Polynomial Nat} (G : Graphs c p) : Prop :=
  ∀ {X : Type} {s : X → List Bool} (a : X → Sample c.eval)
    (i : ∀ x, Fin (p.eval (a x).1.length)) (j : ∀ x, Fin (i x).val),
    Writes s (fun x => seed c.eval (a x)) → Counts s (fun x => (i x).val) →
      Counts s (fun x => (j x).val) →
      Checks s (fun x => (G (a x).1 (a x).2).pos (i x) (j x)) ∧
      Checks s (fun x => (G (a x).1 (a x).2).neg (i x) (j x))

/-- Every tick has a position. A halted or ordinary instruction uses
the fixed negative instance of the SAT language. -/
def program (M : Machine) {c p : Polynomial Nat} (G : Graphs c p)
    (S : Generator) : OracleMachine.Inputs c.eval := fun w t =>
  { q := p.eval w.length
    graph := G w t
    output := fun r => report M (replay M (beforeInput w t) (List.ofFn r))
    ask := fun _ h =>
      let cfg := replay M (beforeInput w t) (List.ofFn h)
      if (M.queryAt cfg).isSome then S.generate (query M cfg) else [] }

end NPOracle.BitOracleReplay
