import Paper.DecisionModel
import Theoretical.Machines.BitOracle.BitOracleRepeatModel

namespace NPOracle.PrefixSearch

open BitOracleTime RawSATBatch SATQueryCertificate ThresholdEncoding

/-- A valid certificate has one answer bit followed by a fixed number
of witness bits. Both answers use the same length and verifier. -/
structure Task where
  witness : Polynomial Nat
  check : List Bool → List Bool → Bool

namespace Task

variable (R : Task)

def width (word : List Bool) := R.witness.eval word.length + 1

def Total (word : List Bool) : Prop :=
  ∃ c : List Bool, c.length = R.width word ∧ R.check word c = true

def Sound (word : List Bool) (b : Bool) : Prop :=
  ∀ c : List Bool, c.length = R.width word → R.check word c = true → c.head? = some b

def Defines (L : List Bool → Prop) : Prop :=
  ∀ word, R.Total word ∧ R.Sound word (characteristic L word)

/-- Grow the certificate from the right. The zero that terminates the
unary field doubles as the proposed next bit. Every request has the
same length independently of earlier answers. -/
def request (word : List Bool) (k : Nat) (suffix : List Bool) :=
  frame word (unary k ++ suffix)

def Extends (word : List Bool) (k : Nat) (suffix : List Bool) : Prop :=
  ∃ front : List Bool, front.length = k ∧ R.check word (front ++ suffix) = true

def extendible (q : List Bool) : Prop :=
  ∃ (word : List Bool) (k : Nat) (suffix : List Bool),
    q = request word k suffix ∧ k + 1 + suffix.length = R.width word ∧
      R.Extends word k (false :: suffix)

def grow (word : List Bool) : Nat → List Bool → OracleDecision (List Bool) (List Bool)
  | 0, suffix => .result suffix
  | k+1, suffix => .ask (request word k suffix) (fun yes => grow word k ((!yes) :: suffix))

def tree (word : List Bool) := grow word (R.width word) []

def trial (word : List Bool) (oracle : List Bool → Bool) : Option Bool :=
  let c := (R.tree word).eval oracle
  if R.check word c then c.head? else none

def size (word : List Bool) := word.length + 1 + word.length + R.width word

end Task

end NPOracle.PrefixSearch
