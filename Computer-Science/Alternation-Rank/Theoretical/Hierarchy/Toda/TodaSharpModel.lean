import Theoretical.Hierarchy.Toda.TodaSharpBitsModel
import Theoretical.Machines.BitOracle.BitOracleTraceModel
import Theoretical.Machines.Core.ThresholdEncodingModel

namespace NPOracle.TodaExistential.Timed

open BitOracleTime ThresholdEncoding

namespace CountAccess

/-- Every invocation replaces the old reply with the complete canonical
binary representation, most significant bit first. -/
def reply (f : List Bool → Nat) (q : List Bool) := encodeNat (f q)

def asked (M : BitValueOracleTime.Machine) (c : M.Config) : Option (List Bool) :=
  c.l.bind fun l =>
    if M.calls l then some ((c.stk M.queryStack).map M.queryAlphabet) else none

/-- The polynomial bounds both the number of transitions and the
length of each query on the true run. Charging their sum changes the
clock by at most a polynomial factor. There are no restrictions on
the sharing of the input, query, answer and output stacks. -/
def Decides (M : BitValueOracleTime.Machine) (f : List Bool → Nat) (time : Polynomial Nat)
    (L : List Bool → Prop) : Prop :=
  ∀ w : List Bool, ∃ (d : M.Config) (qs : List (List Bool)),
    TraceWithin (M.step (reply f)) (asked M)
      (Turing.initList M.toFinTM2 (w.map M.inputAlphabet.symm)) d (time.eval w.length) qs ∧
    (∀ q ∈ qs, q.length ≤ time.eval w.length) ∧ d.l = none ∧
    (d.stk M.k₁).map M.outputAlphabet = [characteristic L w]

/-- The control query asks whether another digit fits in the supplied
polynomial width. It is independent of the value of the oracle. -/
def stream (p : Polynomial Nat) (f : List Bool → Nat) (q : List Bool) :=
  if q.headD false then index q.tail < p.eval (argument q.tail).length else bit f q.tail

end CountAccess

def InPSharpP (L : List Bool → Prop) :=
  ∃ f, InSharpP f ∧ ∃ (M : BitValueOracleTime.Machine) (p : Polynomial Nat),
    CountAccess.Decides M f p L

end NPOracle.TodaExistential.Timed
