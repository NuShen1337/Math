import Theoretical.Rank.KrentelCircuit
import Theoretical.Hierarchy.Advice.RawParityCircuitCheckerModel
import Theoretical.Machines.BitOracle.BitPredicates
import Theoretical.Machines.BitOracle.BitWriterLoop

namespace NPOracle.KrentelCircuit

open BitEmit ThresholdEncoding BinaryResidue
open KrentelLayers (width wire)

variable {A : Type} {s : A → List Bool} {k n : A → Nat}
  {p q : A → List Bool}
private def pairCode (disj : Bool) (u v : List Bool) :=
  [true,false,disj] ++ unary 2 ++ (u ++ (v ++ []))

private def negCode (u : List Bool) := [false,true,true] ++ u

private def inputCode (i : Nat) := [false,true,false] ++ unary i

private theorem pair_writer (b : Bool) (hp : Writes s p) (hq : Writes s q) :
    Writes s (fun a => pairCode b (p a) (q a)) :=
  (Writes.fixed _ ([true,false,b] ++ unary 2)).append (hp.append (hq.append (Writes.fixed _ [])))

private theorem neg_writer (hp : Writes s p) : Writes s (fun a => negCode (p a)) :=
  (Writes.fixed _ [false,true,true]).append hp

private theorem input_writer (hn : Counts s n) : Writes s (fun a => inputCode (n a)) :=
  (Writes.fixed _ [false,true,false]).append hn.unary

private theorem expected_writer (hn : Counts s n)
    (i : ∀ a, Fin (k a)) (t : ∀ a, Fin (width (k a) (n a)))
    (hi : Counts s (fun a => (i a).val)) (ht : Counts s (fun a => (t a).val)) :
    Writes s (fun a => encodeFormula (expected (i a) (t a))) := by
  have zero := Counts.constant s 0
  have two := Counts.constant s 2
  have len := (hn.add (Counts.constant s 1)).mul two
  have row := ht.div len
  have pos := ht.mod len
  have idx := pos.div two
  have side := pos.mod two
  have address := (zero.add (two.mul idx)).add (len.mul hi)
  have rail := Writes.branch (idx.equal zero) (Writes.fixed s [false,false,true])
    (input_writer address)
  have active := Writes.branch (side.equal zero) rail (neg_writer rail)
  have other := (Writes.fixed s [false,false]).append (row.lt hi)
  refine (Writes.branch (row.equal hi) active other).eq fun a => ?_
  have fst {u v : Nat} (j : Fin (u*v)) :
      (finProdFinEquiv.symm j).1.val = j.val / v := rfl
  have snd {u v : Nat} (j : Fin (u*v)) :
      (finProdFinEquiv.symm j).2.val = j.val % v := rfl
  simp only [expected,decide_eq_true_eq,← Fin.val_inj,fst,snd,Fin.val_zero]
  split
  · split <;> split <;> rfl
  · rfl

private theorem row_writer (hk : Counts s k) (hn : Counts s n)
    (i : ∀ a, Fin (k a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => encodeFormula (matchesRow (n := n a) (i a))) := by
  let m := fun a => width (k a) (n a)
  have hm : Counts s m := hk.mul ((hn.add (Counts.constant _ 1)).mul (Counts.constant _ 2))
  have t := Counts.column s m
  have b := expected_writer (hn.row m) (fun z => i z.1) (fun z => z.2) (hi.row m) t
  have a := input_writer t
  have same := pair_writer true (pair_writer false a b)
    (pair_writer false (neg_writer a) (neg_writer b))
  have body := Writes.rows hm (fun a j => encodeFormula
    (UnboundedFormula.agree (.input j) (expected (i a) j))) same
  exact ((Writes.fixed _ [true,false,false]).append hm.unary).append body

theorem emit (hk : Counts s k) (hn : Counts s n)
    (V : ∀ a, Fin (k a) → Formula (k a) (n a))
    (hV : Writes (rowInput s k) (fun z => encodeFormula (V z.1 z.2))) :
    Writes s (fun a => encodeParityCircuit ⟨width (k a) (n a),compile (V a)⟩) := by
  have matchCode := row_writer (hk.row k) (hn.row k) (fun z => z.2) (Counts.column s k)
  have rows := Writes.rows hk (fun a j => encodeFormula
    (UnboundedFormula.both (matchesRow j) (V a j))) (pair_writer false matchCode hV)
  have formula : Writes s (fun a => encodeFormula (combine (V a))) :=
    ((Writes.fixed _ [true,false,true]).append hk.unary).append rows
  have len := (hk.mul ((hn.add (Counts.constant _ 1)).mul (Counts.constant _ 2))).unary
  exact len.append (((Writes.fixed _ (unary 1)).append len).append
    (formula.append (Writes.fixed _ [])))

end NPOracle.KrentelCircuit
