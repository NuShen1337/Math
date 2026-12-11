import Theoretical.Hierarchy.Toda.TodaScanModel
import Theoretical.Hierarchy.Toda.TodaPrefixCoinsModel

namespace NPOracle.TodaExistential

open ParityIsolation

namespace Network

variable {α β S : Type} {n w : Nat}

abbrev Builder (α β : Type) (w : Nat) := Wires α w → Network α β

abbrev NegAux (β : Type) := StaticAux 1 β Empty
abbrev AmpAux (n : Nat) (β : Type) := StaticAux (2 * rounds n) β (VoteCells (rounds n))
abbrev IsoAux (n : Nat) (β : Type) := StaticAux (Slots n) (HashCells n ⊕ β) Empty
abbrev ExAux (n : Nat) (β : Type) := StaticAux 2 (IsoAux n (AmpAux n β)) Empty

def negate (C : Builder α β w) : Builder α (NegAux β) (StaticParity.arity 1 w) :=
  fun wire => staticRead wire (fun _ => C) (fun t => direct (.neg (.input (t 0))))

def amplify (C : S → Wires α n → Builder α β w) (tapes : AmplifiedSeed S n) (x : Wires α n) :
    Builder α (AmpAux n β) (StaticParity.arity (2 * rounds n) w) :=
  fun wire => staticRead wire (fun i => C (tapes i) x) votes

def isolate (C : Wires α n → Builder α β w) (tape : BatchTape n) :
    Builder α (IsoAux n β) (StaticParity.arity (Slots n) (n + w)) :=
  fun wire => staticRead wire (fun i bits =>
    let (j, m) := (finProdFinEquiv (m := 9) (n := n + 3)).symm i
    let x := fun h : Fin n => bits (h.castAdd w)
    conjunction (hashTest m (tape j m) x) (C x (fun h => bits (h.natAdd n))))
    (fun t => direct (.any fun i => .input (t i)))

def existential (C : S → Wires α n → Builder α β w) (tape : AmplifiedSeed S n × DoubleTape n) :
    Builder α (ExAux n β) (nextWidth n w) :=
  fun wire => staticRead wire
    (fun i => isolate (amplify C tape.1) (if i.val = 0 then tape.2.1 else tape.2.2))
    (fun t => direct (.either (.input (t 0)) (.input (t 1))))

def universal (C : S → Wires α n → Builder α β w) (tape : AmplifiedSeed S n × DoubleTape n) :
    Builder α (NegAux (ExAux n (NegAux β))) (universalWidth n w) :=
  negate (existential (fun s x => negate (C s x)) tape)

end Network

namespace Quantifiers

open Network

def Inputs : Quantifiers → Type
  | .done => Empty
  | .existsBits n rest | .forallBits n rest => Fin n ⊕ Inputs rest

def valuation : (qs : Quantifiers) → Assignments qs → Inputs qs → Bool
  | .done, _ => Empty.elim
  | .existsBits _ rest, (x, xs) | .forallBits _ rest, (x, xs) => Sum.elim x (valuation rest xs)

def matrix (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) (a : Assignments qs) : Bool :=
  p.eval (valuation qs a)

def Aux : Quantifiers → Type
  | .done => Empty
  | .existsBits n rest => ExAux n (Aux rest)
  | .forallBits n rest => NegAux (ExAux n (NegAux (Aux rest)))

/-- Each quantifier binds a block of external wires, and the leaf formula
is copied with its inputs redirected to the chosen witness positions. -/
def network {α : Type} : (qs : Quantifiers) → ((Inputs qs → α) → UnboundedFormula α) →
    Seed qs → Builder α (Aux qs) (witnessWidth qs)
  | .done, p, _, _ => direct (p Empty.elim)
  | .existsBits _ rest, p, tape, wire =>
    existential (fun s x => network rest (fun v => p (Sum.elim x v)) s) tape wire
  | .forallBits _ rest, p, tape, wire =>
    universal (fun s x => network rest (fun v => p (Sum.elim x v)) s) tape wire

def matrixNetwork (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) (s : Seed qs) :
    Network (Fin (witnessWidth qs)) (Aux qs) :=
  network qs p.renameInputs s id

end Quantifiers
end NPOracle.TodaExistential
