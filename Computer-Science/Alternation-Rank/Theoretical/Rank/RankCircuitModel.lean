import Theoretical.Machines.Core.VerifierModel
import Mathlib.Data.Fintype.Prod

namespace NPOracle

/-- Boolean circuit syntax without sharing. Its size is a gate-occurrence
bound; it can also be read as a straight-line verification circuit. -/
inductive BoolFormula (α : Type) where
  | literal (value : Bool)
  | input (wire : α)
  | neg (term : BoolFormula α)
  | conj (left right : BoolFormula α)
  | disj (left right : BoolFormula α)
  | xor (left right : BoolFormula α)

namespace BoolFormula

variable {α β : Type}

def eval (x : α → Bool) : BoolFormula α → Bool
  | .literal b => b
  | .input a => x a
  | .neg y => !eval x y
  | .conj y z => eval x y && eval x z
  | .disj y z => eval x y || eval x z
  | .xor y z => Bool.xor (eval x y) (eval x z)

def size : BoolFormula α → Nat
  | .literal _ | .input _ => 1
  | .neg y => 1 + y.size
  | .conj y z | .disj y z | .xor y z => 1 + y.size + z.size

def rename (f : α → β) : BoolFormula α → BoolFormula β
  | .literal b => .literal b
  | .input a => .input (f a)
  | .neg y => .neg (rename f y)
  | .conj y z => .conj (rename f y) (rename f z)
  | .disj y z => .disj (rename f y) (rename f z)
  | .xor y z => .xor (rename f y) (rename f z)

def implies (p q : BoolFormula α) : BoolFormula α := .disj (.neg p) q

def all (formulas : List (BoolFormula α)) : BoolFormula α :=
  formulas.foldr .conj (.literal true)

end BoolFormula

namespace RankCircuit

open BoolFormula

variable {n k : Nat}

abbrev CertificateWire (n k : Nat) := Fin (k + 1) × Fin n
abbrev Formula (n k : Nat) := BoolFormula (CertificateWire n k)

private def earlier (i : Fin n) (j : Fin i.val) : Fin n :=
  ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

def localFormula (G : CertificateVerifier.Signs n) (s t : Fin (k + 1)) (i : Fin n) :
    Formula n k :=
  all ((List.finRange i.val).map fun j =>
    .conj
      (implies (.literal (G.positive i j)) (implies (.input (s, earlier i j)) (.input (t, earlier i j))))
      (implies (.literal (G.negative i j)) (implies (.input (t, earlier i j)) (.input (s, earlier i j)))))

def pairFormula (G : CertificateVerifier.Signs n) (s t : Fin (k + 1)) : Formula n k :=
  all ((List.finRange n).map (fun i =>
    implies (.input (s, i)) (implies (localFormula G s t i) (.input (t, i)))))

def priorChecks (G : CertificateVerifier.Signs n) (i : Fin (k + 1)) : Formula n k :=
  all ((List.finRange (k + 1)).map fun j =>
    implies (.literal (decide (i < j))) (pairFormula G i j))

def verifier (G : CertificateVerifier.Signs n) (out legal : BoolFormula (Fin n)) :
    Formula n k :=
  .conj
    (.conj
      (all ((List.finRange n).map fun i => .neg (.input (0, i))))
      (all ((List.finRange k).map fun i =>
        .xor (out.rename (i.castSucc, ·)) (out.rename (i.succ, ·)))))
    (all ((List.finRange (k + 1)).map fun i =>
      .conj (legal.rename (i, ·)) (priorChecks G i)))

def verifierSizeBound (n k out legal : Nat) : Nat :=
  let m := k + 1
  5 + 3 * n + k * (2 + 2 * out) + m * (3 + legal + m * (5 + n * (8 + 16 * n)))

end RankCircuit

end NPOracle
