import Theoretical.Machines.SAT.SATProgramAllFieldsTMModel

namespace NPOracle.SATProgramAllFieldsTM

open Turing SATQueryCertificate

noncomputable section

def allClock (G : Generator) (count length field : Nat) : Nat := count*roundClock G length field+1

def success (G : Generator) (raw : List Bool) (n : Nat) : Cfg G := done G (bank G raw [] [] n 0) true

end

end NPOracle.SATProgramAllFieldsTM
