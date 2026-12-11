import Theoretical.Tiling.TilingExecutableModel
import Theoretical.Machines.Core.ThresholdEncodingModel
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.GridTiling.TilingSignWord

inductive Role where
  | address | phase | realMark | key (matching : Matching)
  | uniqueCheck | pairCheck (matching : Matching)
  deriving DecidableEq, Fintype

def featureRole {w : Nat} : Feature w → Role
  | .inl _ => .realMark
  | .inr (m, _) => .key m

def checkRole {d : Nat} : Check d → Role
  | .inl _ => .uniqueCheck
  | .inr (m, _) => .pairCheck m

def clockRole {w : Nat} (pos : Fin (w + w + 1)) : Role :=
  if pos.val < w + w then .address else .phase

def roleAt (w d : Nat) : Fin (queryCount w d) → Role :=
  Fin.addCases clockRole
    (Fin.addCases (fun f => featureRole ((standardLayout w d).feature.symm f))
      (fun r => checkRole ((standardLayout w d).check.symm r)))

def roles (w d : Nat) : List Role := List.ofFn (roleAt w d)

def matchingOrder : List Matching := [(false, false), (false, true), (true, false), (true, true)]

def repeatedMatches (role : Matching → Role) (count : Nat) : List Role :=
  matchingOrder.flatMap fun m => List.replicate count (role m)

def roleBlocks (w d : Nat) : List Role :=
  List.replicate (w + w) .address ++ [.phase, .realMark] ++
    repeatedMatches .key (1 + (w + w)) ++ List.replicate d .uniqueCheck ++ repeatedMatches .pairCheck (d * d)

def clock : Role → Bool
  | .address | .phase => true
  | _ => false

def early : Role → Bool
  | .uniqueCheck | .pairCheck _ => false
  | _ => true

def guarded : Role → Role → Bool
  | .uniqueCheck, col => match col with
    | .address | .realMark => true
    | _ => false
  | .pairCheck m, col => match col with
    | .realMark => true
    | .key n => decide (m = n)
    | _ => false
  | _, _ => false

/-- Called only below the diagonal. A matching label suffices for a key or
pair check, since every bit or tile pair of that group has the same parents. -/
def edge (negative : Bool) (row col : Role) : Bool :=
  guarded row col || (negative && early row && clock col)

def row (negative : Bool) (current : Role) (prior rest : List Role) : List Bool :=
  prior.map (edge negative current) ++ List.replicate (rest.length + 1) false

def planeFrom (negative : Bool) (prior : List Role) : List Role → List Bool
  | [] => []
  | current :: rest => row negative current prior rest ++ planeFrom negative (prior ++ [current]) rest

def planes (word : List Role) : List Bool := planeFrom false [] word ++ planeFrom true [] word

end NPOracle.GridTiling.TilingSignWord
