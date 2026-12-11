import Paper.IndependentCircuit
import Paper.EmptyIndependentRaw
import Theoretical.Hierarchy.Advice.RawParityCircuitCheckerModel

namespace NPOracle.IndependentCircuit

open EmptyIndependent BitEmit ThresholdEncoding BinaryResidue

variable {A : Type} {s : A → List Bool} {n : A → Nat}
  {H : ∀ a, Graph (n a)} {p q : A → List Bool}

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

private theorem check_writer (hn : Counts s n)
    (hh : Writes s (fun a => List.ofFn (matrix (H a)))) (k : A → Nat) :
    Writes s (fun a => encodeFormula (check (doubled (H a)) (k a))) := by
  let m := fun a => n a * 2
  let len := fun a => m a * m a
  have hm : Counts s m := hn.mul (Counts.constant _ 2)
  have hl : Counts s len := hm.mul hm
  let pair := fun z : Rows len => (finProdFinEquiv.symm z.2 : Fin (m z.1) × Fin (m z.1))
  have pos := Counts.column s len
  have i : Counts (rowInput s len) (fun z => (pair z).1.val) := pos.div (hm.row len)
  have j : Counts (rowInput s len) (fun z => (pair z).2.val) := pos.mod (hm.row len)
  have two := Counts.constant (rowInput s len) 2
  have edge := Tests.digit (f := fun z : Rows len => matrix (H z.1)) (hh.row len)
    (fun z => finProdFinEquiv (origin (pair z).1, origin (pair z).2))
    ((j.div two).add ((hn.row len).mul (i.div two)))
  have lit : Tests (rowInput s len) (fun z => doubled (H z.1) (pair z).1 (pair z).2) :=
    edge.same fun z => by simp [matrix,doubled]
  have clause := neg_writer (pair_writer false ((Writes.fixed _ [false,false]).append lit)
    (pair_writer false (input_writer i) (input_writer j)))
  have body := Writes.rows hl (fun a t => encodeFormula
    (UnboundedFormula.neg (UnboundedFormula.both
      (.literal (doubled (H a) (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2))
      (.both (.input ((finProdFinEquiv.symm t).1.castAdd (k a)))
        (.input ((finProdFinEquiv.symm t).2.castAdd (k a))))))) clause
  exact ((Writes.fixed _ [true,false,false]).append hl.unary).append body

theorem emit (hn : Counts s n) (hh : Writes s (fun a => List.ofFn (matrix (H a)))) :
    Writes s (fun a => encodeParityCircuit ⟨n a * 2,compile (H a)⟩) := by
  let m := fun a => n a * 2
  let len := fun a => m a + 2
  have hm : Counts s m := hn.mul (Counts.constant _ 2)
  have hl : Counts s len := hm.add (Counts.constant _ 2)
  have idx := Counts.column s len
  have width := hm.row len
  have prev := idx.sub (Counts.constant _ 1)
  have left := input_writer (width.add prev)
  have right := input_writer prev
  have parity := pair_writer true (pair_writer false (neg_writer left) right)
    (pair_writer false left (neg_writer right))
  have checkCode := check_writer (H := fun z : Rows len => H z.1) (hn.row len)
    (hh.row len) (fun z => z.2.val)
  have last := pair_writer false checkCode (input_writer (width.add width))
  have code := Writes.branch (idx.equal (width.add (Counts.constant _ 1))) last
    (Writes.branch (idx.equal (Counts.constant _ 0)) (Writes.fixed _ [false,false,false]) parity)
  have gates : Writes (rowInput s len)
      (fun z => encodeFormula (gate (doubled (H z.1)) z.2)) := by
    refine code.eq fun z => ?_
    simp only [gate, decide_eq_true_eq,m]
    split <;> try rfl
    split <;> rfl
  have table := Writes.rows hl (fun a i => encodeFormula (gate (doubled (H a)) i)) gates
  have output := hm.add (hm.add (Counts.constant _ 1))
  exact hm.unary.append ((hl.unary.append output.unary).append table)

theorem raw_writer :
    Writes id (fun w => encodeParityCircuit
      ⟨(Raw.parse w).size * 2,compile (Raw.parse w).graph⟩) := by
  obtain ⟨hn,_,hh⟩ := Raw.parse_clock (Writes.input (id : List Bool → List Bool))
  exact emit (H := fun w => (Raw.parse w).graph) hn hh

theorem encoded_writer :
    Writes EmptyIndependent.encode (fun a =>
      encodeParityCircuit ⟨a.size * 2,compile a.graph⟩) := by
  refine (raw_writer.reindex EmptyIndependent.encode).eq fun a => ?_
  rw [Raw.parse_encode]

end NPOracle.IndependentCircuit
