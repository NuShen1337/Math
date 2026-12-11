import Theoretical.Source.EncodedCoverKernel
import Theoretical.Source.SupportCNFBridgeSeeded
import Theoretical.Transfer.PredicateTemplates

/-! Public bit templates for the single uniform incidence query. Every runtime
bit is a projection of the original key. Modes and row/column numbers are
public constants; their serialization lengths are charged explicitly. -/
set_option maxRecDepth 8000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity NandArithmetic SupportCNFBridge

/-- Symbolic version of the actual self-delimiting binary pair code. -/
def pairSymbols {k : Nat} : List (BitSource k) → List (BitSource k) → List (BitSource k)
  | [],ys => [.constant false,.constant true]++ys
  | x::xs,ys => x::x::pairSymbols xs ys

@[simp] theorem pairSymbols_length {k : Nat} (xs ys : List (BitSource k)) :
    (pairSymbols xs ys).length=2*xs.length+2+ys.length := by
  induction xs with
  | nil => simp [pairSymbols]; omega
  | cons x xs ih => simp [pairSymbols,ih]; omega

theorem pairSymbols_eval {k : Nat} (xs ys : List (BitSource k)) (key : Fin k → Bool) :
    (pairSymbols xs ys).map (BitSource.eval key)=
      pair (xs.map (BitSource.eval key)) (ys.map (BitSource.eval key)) := by
  induction xs with
  | nil => simp [pairSymbols,pair,BitSource.eval]
  | cons x xs ih => simp [pairSymbols,ih,pair_cons_eq]

@[simp] theorem map_constants {k : Nat} (xs : List Bool) (key : Fin k → Bool) :
    (xs.map (BitSource.constant (k:=k))).map (BitSource.eval key)=xs := by
  simp [List.map_map,Function.comp_def,BitSource.eval]

/-- All descriptor numerals are public and are embedded as literal bits. -/
def queryTemplate {k A D t : Nat} (m : Mode A D t) (data : List (BitSource k))
    (numbers : List Nat) : List (BitSource k) :=
  pairSymbols ((List.replicate ((Fintype.equivFin (Mode A D t)) m).val true).map .constant)
    (pairSymbols data ((encodeNumbers numbers).map .constant))

theorem queryTemplate_eval {k A D t : Nat} (m : Mode A D t)
    (data : List (BitSource k)) (numbers : List Nat) (key : Fin k → Bool) :
    (queryTemplate m data numbers).map (BitSource.eval key)=
      pair (List.replicate ((Fintype.equivFin (Mode A D t)) m).val true)
        (pair (data.map (BitSource.eval key)) (encodeNumbers numbers)) := by
  simp only [queryTemplate,pairSymbols_eval,map_constants]

@[simp] theorem encodeNumbers_length (numbers : List Nat) :
    (encodeNumbers numbers).length=2*numbers.sum+2*numbers.length := by
  induction numbers with
  | nil => simp [encodeNumbers]
  | cons n ns ih => simp [encodeNumbers,ih]; omega

theorem encodeNumbers_length_le (numbers : List Nat) (B : Nat)
    (hB : ∀ n∈numbers,n≤B) :
    (encodeNumbers numbers).length≤2*numbers.length*(B+1) := by
  have hs : numbers.sum≤numbers.length*B := List.sum_le_length_nsmul numbers B hB
  rw [encodeNumbers_length]
  nlinarith

theorem queryTemplate_length_le {k A D t : Nat} (m : Mode A D t)
    (data : List (BitSource k)) (numbers : List Nat) (B : Nat)
    (hB : ∀ n∈numbers,n≤B) :
    (queryTemplate m data numbers).length≤
      2*Fintype.card (Mode A D t)+4+2*data.length+2*numbers.length*(B+1) := by
  have hm := ((Fintype.equivFin (Mode A D t)) m).isLt
  have hn := encodeNumbers_length_le numbers B hB
  simp only [queryTemplate,pairSymbols_length,List.length_map,List.length_replicate]
  omega

theorem supportQueryTemplate_eval {r k A D t : Nat} (f : Circuit (1+r) k)
    (m : Mode A D t) (numbers : List Nat) (key : Fin k → Bool) :
    (queryTemplate m (supportTemplate f) numbers).map (BitSource.eval key)=
      pair (List.replicate ((Fintype.equivFin (Mode A D t)) m).val true)
        (pair (SAT.CNF.encode (supportCNF f key)) (encodeNumbers numbers)) := by
  rw [queryTemplate_eval,supportTemplate_eval]

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.queryTemplate_eval
#print axioms NuSeal.Exploration.EncodedCover.queryTemplate_length_le
