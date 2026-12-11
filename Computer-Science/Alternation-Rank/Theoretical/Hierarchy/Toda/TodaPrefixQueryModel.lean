import Theoretical.Hierarchy.Toda.TodaPrefixNetworkModel

namespace NPOracle.TodaExistential

/-- Explicit wire order for the query and for the random input tape. -/
structure Numbering (α : Type) where
  width : Nat
  index : α ≃ Fin width

namespace Numbering

variable {α β : Type}

def empty : Numbering Empty := ⟨0, finZeroEquiv.symm⟩
def fin (n : Nat) : Numbering (Fin n) := ⟨n, Equiv.refl _⟩

def pair (a : Numbering α) (b : Numbering β) : Numbering (α × β) :=
  ⟨a.width * b.width, (a.index.prodCongr b.index).trans finProdFinEquiv⟩

def join (a : Numbering α) (b : Numbering β) : Numbering (α ⊕ β) :=
  ⟨a.width + b.width, (a.index.sumCongr b.index).trans finSumFinEquiv⟩

def batch (q : Nat) (a : Numbering α) (b : Numbering β) : Numbering (Network.StaticAux q α β) :=
  ((fin q).pair a).join b

def neg (a : Numbering α) : Numbering (Network.NegAux α) := batch 1 a empty

def ex (n : Nat) (a : Numbering α) : Numbering (Network.ExAux n α) :=
  let votes := (fin (2 * rounds n + 1)).pair (fin (rounds n + 1))
  let hash := (fin (n + 1)).pair (fin (n + 2))
  let amp := batch (2 * rounds n) a votes
  batch 2 (batch (Slots n) (hash.join amp) empty) empty

def coins (n : Nat) : Numbering (ParityIsolation.Coin n) :=
  let row := (fin n).join ⟨1, finOneEquiv.symm⟩
  let tape := fun m : Fin (n + 3) => (fin m.val).pair row
  (fin 9).pair ⟨∑ m, (tape m).width, (Equiv.sigmaCongrRight fun m => (tape m).index).trans finSigmaFinEquiv⟩

def layer (n : Nat) (a : Numbering α) :
    Numbering ((Fin (2 * rounds n) × α) ⊕ (Bool × ParityIsolation.Coin n)) :=
  ((fin (2 * rounds n)).pair a).join (pair ⟨2, finTwoEquiv.symm⟩ (coins n))

end Numbering

namespace Network

variable {β : Type} {n : Nat}

def formula (C : Network (Fin n) β) (a : Numbering β) : UnboundedFormula (Fin (n + a.width)) :=
  (C.check.both C.output).renameInputs ((Numbering.fin n).join a).index

def circuit (C : Network (Fin n) β) (a : Numbering β) : BooleanCircuit (n + a.width) :=
  BooleanCircuit.ofFormula (C.formula a)

def query (C : Network (Fin n) β) (a : Numbering β) : List Bool :=
  BinaryResidue.encodeParityCircuit ⟨n + a.width, C.circuit a⟩

end Network

namespace Quantifiers

def auxOrder : (qs : Quantifiers) → Numbering (Aux qs)
  | .done => .empty
  | .existsBits n rest => .ex n (auxOrder rest)
  | .forallBits n rest => .neg (.ex n (.neg (auxOrder rest)))

def coinOrder : (qs : Quantifiers) → Numbering (CoinPosition qs)
  | .done => .empty
  | .existsBits n rest | .forallBits n rest => .layer n (coinOrder rest)

def readSeed (qs : Quantifiers) (coins : Transcript (coinOrder qs).width) : Seed qs :=
  decodeSeed qs (coins ∘ (coinOrder qs).index)

def prefixCircuit (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) (s : Seed qs) :
    BooleanCircuit (witnessWidth qs + (auxOrder qs).width) :=
  (matrixNetwork qs p s).circuit (auxOrder qs)

def prefixQuery (qs : Quantifiers) (p : UnboundedFormula (Inputs qs))
    (coins : Transcript (coinOrder qs).width) : List Bool :=
  (matrixNetwork qs p (readSeed qs coins)).query (auxOrder qs)

end Quantifiers
end NPOracle.TodaExistential
