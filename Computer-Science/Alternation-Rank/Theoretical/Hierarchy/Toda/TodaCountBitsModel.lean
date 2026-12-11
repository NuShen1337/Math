import Theoretical.Hierarchy.Toda.TodaCountWitnessModel
import Mathlib.Logic.Equiv.Fin.Basic

namespace NPOracle.TodaCountLift

def splitTags {m : Nat} (bits : Transcript (3 + 4 * m)) : Transcript 3 × (Fin 4 → Transcript m) :=
  (fun i => bits (finSumFinEquiv (.inl i)), fun i j => bits (finSumFinEquiv (.inr (finProdFinEquiv (i, j)))))

def joinTags {m : Nat} (parts : Transcript 3 × (Fin 4 → Transcript m)) (position : Fin (3 + 4 * m)) : Bool :=
  match finSumFinEquiv.symm position with
  | .inl i => parts.1 i
  | .inr slot => let (i, j) := finProdFinEquiv.symm slot; parts.2 i j

def branchCheck {m : Nat} (verify : Transcript m → Bool) (tag : Transcript 3) (children : Fin 4 → Transcript m) : Bool :=
  if tag 0 then
    !(tag 1 && tag 2) && (List.ofFn children).all verify
  else
    (List.ofFn fun i : Fin 3 => children i.castSucc).all verify && (List.ofFn (children (Fin.last 3))).all (!·)

/-- A deterministic predicate on the full reserved Boolean witness.
Unused fourth blocks must be zero, and the eighth tag is rejected. -/
def checkReserved {leaf : Nat} (verify : Transcript leaf → Bool) : (levels : Nat) → Transcript (reservedBits leaf levels) → Bool
  | 0, bits => verify bits
  | levels + 1, bits =>
    let (tag, children) := splitTags bits
    branchCheck (checkReserved verify levels) tag children

def outerCheckReserved {outer leaf : Nat} (levels : Nat) (verify : Transcript outer → Transcript leaf → Bool)
    (parts : Transcript outer × Transcript (reservedBits leaf levels)) : Bool :=
  checkReserved (verify parts.1) levels parts.2

end NPOracle.TodaCountLift
