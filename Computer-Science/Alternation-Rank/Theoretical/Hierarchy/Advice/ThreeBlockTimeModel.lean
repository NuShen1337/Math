import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel
import Theoretical.Hierarchy.Advice.BatchAdviceModel

namespace NPOracle.ThreeBlockTime

open Turing StateTransition AdaptiveSATBlocks SATQueryCertificate BatchAdvice

def strings (word a b c : List Bool) : Fin 4 → List Bool
  | 0 => word
  | 1 => a
  | 2 => b
  | _ => c

/-- A deterministic verifier with four disjoint binary input stacks. The
two loading laws specify the entire initial tape bank. -/
structure Verifier where
  tm : FinTM2
  port : Fin 4 → tm.K
  distinct : Function.Injective port
  binary : ∀ i, tm.Γ (port i) = Bool
  output : tm.Γ tm.k₁ = Bool
  load : List Bool → List Bool → List Bool → List Bool → (k : tm.K) → List (tm.Γ k)
  reads : ∀ w a b c i, load w a b c (port i) =
    cast (congrArg List (binary i).symm) (strings w a b c i)
  blank : ∀ w a b c k, (¬ ∃ i, port i = k) → load w a b c k = []

def Verifier.runs (V : Verifier) (clock : Polynomial Nat) (w a b c : List Bool) (bit : Bool) : Prop :=
  ∃ d : V.tm.Cfg, Nonempty (EvalsToInTime V.tm.step
    ⟨some V.tm.main,V.tm.initialState,V.load w a b c⟩ (some d) (clock.eval w.length)) ∧ d.l = none ∧
      d.stk V.tm.k₁ = cast (congrArg List V.output.symm) [bit]

def Prefix (existential : Bool) (l m n : Nat) (accept : List Bool → List Bool → List Bool → Prop) : Prop :=
  if existential then
    ∃ a : Transcript l, ∀ b : Transcript m, ∃ c : Transcript n, accept (List.ofFn a) (List.ofFn b) (List.ofFn c)
  else
    ∀ a : Transcript l, ∃ b : Transcript m, ∀ c : Transcript n, accept (List.ofFn a) (List.ofFn b) (List.ofFn c)

/-- One finite verifier and one polynomial clock must work on every
input, including every assignment of the three prescribed block lengths.
The accepting bit fixes the encoding of the two possible decisions. -/
def Defines (existential : Bool) (L : List Bool → Bool) : Prop :=
  ∃ (V : Verifier) (clock p q r : Polynomial Nat) (accepting : Bool), ∀ w : List Bool,
    let l := p.eval w.length
    let m := q.eval w.length
    let n := r.eval w.length
    (∀ a : Transcript l, ∀ b : Transcript m, ∀ c : Transcript n,
      ∃ bit, V.runs clock w (List.ofFn a) (List.ofFn b) (List.ofFn c) bit) ∧
    (L w = true ↔ Prefix existential l m n (fun a b c => V.runs clock w a b c accepting))

/-- A pair of polynomial-time generators makes adaptive SAT queries and
reports a single bit. Both the coin and query budgets are length polynomials. -/
def GeneratedAdaptiveSAT (L : List Bool → Bool) : Prop :=
  ∃ (G R : Generator) (coins calls : Polynomial Nat), ∀ w : List Bool,
    let s := uniformLayout G coins calls w.length
    let query := uniformQuery G coins calls w
    ∃ out : Output s, (∀ tape a, R.generate (frame (frame w (tapeWord tape)) (List.ofFn a)) = [out tape a]) ∧
      3 * eventCount (Tape s.coins) (fun tape =>
        out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ L w) ≤
        Fintype.card (Tape s.coins)

end NPOracle.ThreeBlockTime
