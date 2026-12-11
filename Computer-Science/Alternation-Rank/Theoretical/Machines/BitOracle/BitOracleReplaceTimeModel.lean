import Theoretical.Machines.BitOracle.BitOracleReplaceModel

namespace NPOracle.BitOracleReplace

open Turing StateTransition Polynomial

/-- The only surviving tape after a query is its single encoded answer.
Thus the same finite bank can be reused at every later call. -/
def QueryComputes (Q : Query) (oracle : List Bool → List Bool) (language : List Bool → Prop)
    (time : Polynomial Nat) : Prop :=
  ∀ raw, Nonempty (EvalsToInTime (Q.step oracle)
    (initList Q.toFinTM2 (raw.map Q.inputAlphabet.symm))
    (some (haltList Q.toFinTM2 [Q.outputAlphabet.symm (BitOracleTime.characteristic language raw)]))
    (time.eval raw.length))

noncomputable def pushBound (M : Source) : Nat :=
  let _ := M.base.ΛFin
  max (StackRunSize.machineBound M.base)
    (Finset.univ.sup (fun l : M.base.Λ => max
      (StackRunSize.pushBound (M.resume l false)) (StackRunSize.pushBound (M.resume l true))))

noncomputable def stepClock (queryTime : Polynomial Nat) : Polynomial Nat := C 2 * X + queryTime + C 4

noncomputable def queryCapacity (original : Polynomial Nat) (push : Nat) : Polynomial Nat := X + original * C push

noncomputable def totalClock (original queryTime : Polynomial Nat) (push : Nat) : Polynomial Nat :=
  original * (stepClock queryTime).comp (queryCapacity original push) + C 1

end NPOracle.BitOracleReplace
