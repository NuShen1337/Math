import Theoretical.Machines.BitOracle.BitWriterModel

namespace NPOracle.BitEmit

open ThresholdEncoding

variable {A : Type}

abbrev Rows (n : A → Nat) := Σ a : A, Fin (n a)

def rowInput (s : A → List Bool) (n : A → Nat) (v : Rows n) :=
  unary v.2.val ++ s v.1

end NPOracle.BitEmit
