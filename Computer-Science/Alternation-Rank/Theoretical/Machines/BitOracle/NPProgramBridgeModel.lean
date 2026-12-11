import Theoretical.Rank.RankBatchModel
import Theoretical.Machines.SAT.RawSATBatchModel

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks RawSATBatch SATQueryCertificate

structure OracleMachine where
  q : Nat
  graph : SignedDAG q
  output : Transcript q → Bool
  ask : (i : Fin q) → History i → List Bool

namespace OracleMachine

def system (M : OracleMachine) (L : List Bool → Prop) : System M.q :=
  fun i h => L (M.ask i h)

def compile (M : OracleMachine) (S : Generator) (width : Nat) : Program where
  q := M.q
  graph := M.graph
  output := M.output
  size := width
  verify i h y := (paddedCircuit width (S.generate (M.ask i h))).eval y

variable {A : Type} (s : A → List Bool) (M : A → OracleMachine)

structure Timed : Prop where
  q : Counts s (fun a => (M a).q)
  signs : ∀ {X : Type} {t : X → List Bool} (u : X → A)
    (i : ∀ x, Fin (M (u x)).q) (j : ∀ x, Fin (i x).val),
    Writes t (fun x => s (u x)) → Counts t (fun x => (i x).val) →
    Counts t (fun x => (j x).val) →
    Checks t (fun x => (M (u x)).graph.pos (i x) (j x)) ∧
    Checks t (fun x => (M (u x)).graph.neg (i x) (j x))
  output : ∀ {X : Type} {t : X → List Bool} (u : X → A)
    (v : ∀ x, Transcript (M (u x)).q), Writes t (fun x => s (u x)) →
    Writes t (fun x => List.ofFn (v x)) → Tests t (fun x => (M (u x)).output (v x))
  ask : ∀ {X : Type} {t : X → List Bool} (u : X → A) (i : ∀ x, Fin (M (u x)).q)
    (h : ∀ x, History (i x)), Writes t (fun x => s (u x)) →
    Counts t (fun x => (i x).val) → Writes t (fun x => List.ofFn (h x)) →
    Writes t (fun x => (M (u x)).ask (i x) (h x))


noncomputable def answer (D : OracleMachine) (O : List Bool → Prop) :=
  D.output (run (D.system O))

def reaches (D : OracleMachine) (O : List Bool → Prop) :=
  RankAtLeast D.graph D.output (D.system O)

abbrev Inputs (c : Nat → Nat) :=
  (w : List Bool) → Transcript (c w.length) → OracleMachine

def Clock {c : Nat → Nat} (D : Inputs c) :=
  Timed (seed c) (fun z => D z.1 z.2)

def RespectsGraph {c : Nat → Nat} (D : Inputs c) (O : List Bool → Prop) :=
  ∀ w t, Respects (D w t).graph ((D w t).system O)

end OracleMachine
end NPOracle.RankTruncation
