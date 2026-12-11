import Theoretical.Machines.BitOracle.BitWriterIndexModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel
import Theoretical.Rank.RankTruncationModel

namespace NPOracle

namespace BitEmit

/-- A single clocked bit machine recognizes the predicate on all
members of the input family. No decidability oracle is an input. -/
def Checks {A : Type} (s : A → List Bool) (p : A → Prop) : Prop :=
  Tests s (fun a => @decide (p a) (Classical.propDecidable _))

end BitEmit

namespace RankTruncation

open BitEmit AdaptiveSATBlocks

structure Program where
  q : Nat
  size : Nat
  graph : SignedDAG q
  output : Transcript q → Bool
  verify : (i : Fin q) → History i → Transcript size → Bool

namespace Program

variable (D : Program)

def system : System D.q := fun i h => ∃ y, D.verify i h y = true
def Valid := Respects D.graph D.system
noncomputable def answer := D.output (run D.system)
def bottom := D.output (zeroTranscript D.q)
def reaches (k : Nat) := RankAtLeast D.graph D.output D.system k
def bits (k : Nat) := (k+1) * D.q + (k+1) * (D.q * D.size)

def accepts (k : Nat) (e : Transcript (D.bits k)) : Prop :=
  let z := readPair (m := (k+1)*D.q) (n := (k+1)*(D.q*D.size)) e
  let v := @readTable (k+1) D.q z.1
  let y := @readTable (k+1) (D.q*D.size) z.2
  v 0 = zeroTranscript D.q ∧ Alternates D.output v ∧ TranscriptChain D.graph v ∧
    ∀ a i, v a i = true → D.verify i (history (v a) i) (readTable (y a) i) = true

end Program

/-- The four interfaces are polynomial-time computations of the length
parameters, signed incidence, output bit and local NP relation. A
local question sees exactly the earlier answers. -/
structure Uniform {A : Type} (s : A → List Bool) (D : A → Program) : Prop where
  q : Counts s (fun a => (D a).q)
  size : Counts s (fun a => (D a).size)
  signs : ∀ {X : Type} {t : X → List Bool} (u : X → A)
    (i : ∀ x, Fin (D (u x)).q) (j : ∀ x, Fin (i x).val),
    Writes t (fun x => s (u x)) → Counts t (fun x => (i x).val) →
    Counts t (fun x => (j x).val) →
    Checks t (fun x => (D (u x)).graph.pos (i x) (j x)) ∧
    Checks t (fun x => (D (u x)).graph.neg (i x) (j x))
  output : ∀ {X : Type} {t : X → List Bool} (u : X → A)
    (v : ∀ x, Transcript (D (u x)).q), Writes t (fun x => s (u x)) →
    Writes t (fun x => List.ofFn (v x)) → Tests t (fun x => (D (u x)).output (v x))
  verify : ∀ {X : Type} {t : X → List Bool} (u : X → A) (i : ∀ x, Fin (D (u x)).q)
    (h : ∀ x, History (i x)) (y : ∀ x, Transcript (D (u x)).size),
    Writes t (fun x => s (u x)) → Counts t (fun x => (i x).val) →
    Writes t (fun x => List.ofFn (h x)) → Writes t (fun x => List.ofFn (y x)) →
    Tests t (fun x => (D (u x)).verify (i x) (h x) (y x))

end RankTruncation

end NPOracle
