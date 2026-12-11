import Theoretical.Machines.SAT.SATProgramRawSignsTMModel

namespace NPOracle.SATProgramRawSignsTM

open Turing SATQueryCertificate

noncomputable section

def restoredWidth (G : Generator) : Stack G := .inl (SATProgramAllFieldsTM.arityCounter G true)

def successTapes (G : Generator) (raw : List Bool) (n : Nat) : Tapes G
  | .inl k => (SATProgramAllFieldsTM.success G raw n).stk k
  | .inr _ => []

def success (G : Generator) (raw : List Bool) (n : Nat) : Cfg G :=
  ⟨none,.inr (.inr (.inr (some true))),successTapes G raw n⟩

end

end NPOracle.SATProgramRawSignsTM
