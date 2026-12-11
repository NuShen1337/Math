import Theoretical.Hierarchy.H2.H2WireCoverage
import Theoretical.Hierarchy.H2.H2RawGenerator

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Pinned

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks H2Lowness ThresholdEncoding

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {m n d : Nat}

/-- Equality to the coin bit uses both polarities of the wire.
Consequently pure-variable simplification alone cannot read the prefix. -/
def atom (x : Transcript n) (j : Fin n) : UnboundedFormula (Fin n) :=
  UnboundedFormula.agree (.input j) (.literal (x j))

def formula (x : Transcript n) : SATQueryCertificate.Query := ⟨n, .all (atom x)⟩

/-- The unique satisfying prefix is the string compared with the input wires. -/
def pin (x : Transcript n) := SATQueryCertificate.encode (formula x)

theorem pin_le (x : Transcript n) : n ≤ (pin x).length := by
  simp only [pin, SATQueryCertificate.encode, formula, List.length_append, unary_length]
  omega

theorem pin_prefix (x : Transcript n) (i : Fin n) :
    (pin x)[i.val]?.getD false = true := by
  rw [pin, SATQueryCertificate.encode, List.getElem?_append_left (by
    simp [formula, unary_length])]
  simp [formula, unary, i.isLt]

theorem pin_eval (x : Transcript n) (y : Transcript m) (le : n ≤ m) :
    (paddedCircuit m (pin x)).eval y = true ↔ padCoinPrefix le y = x := by
  simp only [pin, paddedCircuit, read_encode, dite_eq_left le, BooleanCircuit.eval_ofFormula,
    UnboundedFormula.rename_inputs_eval, formula, UnboundedFormula.eval_all]
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp [atom, padCoinPrefix]

theorem pin_writer {Z : Type} {s : Z → List Bool} {N : Z → Nat} (hn : Counts s N)
    (x : ∀ z, Transcript (N z)) (hx : Writes s (fun z => List.ofFn (x z))) :
    Writes s (fun z => pin (x z)) := by
  have col := Counts.column s N
  have b := Tests.digit (hx.row N) (fun z => z.2) col
  have input := (Writes.fixed _ [false, true, false]).append col.unary
  have neg := (Writes.fixed _ [false, true, true]).append input
  have lit := (Writes.fixed (rowInput s N) [false,false]).append b
  have notLit := (Writes.fixed _ [false,true,true]).append lit
  have conj := Writes.fixed (rowInput s N) ([true,false,false] ++ unary 2)
  have disj := Writes.fixed (rowInput s N) ([true,false,true] ++ unary 2)
  have ch : Writes (rowInput s N) (fun z => encodeFormula (atom (x z.1) z.2)) := by
    refine ((disj.append ((conj.append input).append lit)).append
      ((conj.append neg).append notLit)).eq fun z => ?_
    simp [atom, UnboundedFormula.agree, UnboundedFormula.either, UnboundedFormula.both,
      encodeFormula, List.finRange_succ, List.append_assoc]
  have body := Writes.rows hn (fun z i => encodeFormula (atom (x z) i)) ch
  exact hn.unary.append (((Writes.fixed _ [true, false, false]).append hn.unary).append body)

def Starts (B : PolynomialSATBatchDecision) : Prop :=
  ∃ fit : ∀ m, m ≤ B.coins.eval m, ∀ w r, (B.batch w r)[0]? =
    some (pin (padCoinPrefix (fit w.length) r))

variable (A : PolynomialSATBatchDecision)

private def coins := X + A.coins

private theorem first (n : Nat) : n ≤ (coins A).eval n := by simp [coins]

private theorem old (n : Nat) : A.coins.eval n ≤ (coins A).eval n := by simp [coins]

private abbrev Inp := Σ w : List Bool, Transcript ((coins A).eval w.length)
private def src (z : Inp A) := beforeInput z.1 z.2
private def seed (z : Inp A) := padCoinPrefix (old A z.1.length) z.2
private def head (z : Inp A) := pin (padCoinPrefix (first A z.1.length) z.2)
private def block (z : Inp A) := query A z.1.length z.1 (seed A z)
private def qs (z : Inp A) := head A z :: List.ofFn (block A z)

private theorem prepare : Writes (src A) (fun z => frameWords (qs A z)) := by
  obtain ⟨hw, hr⟩ := read_frame (s := src A) (w := Sigma.fst) (r := fun z => List.ofFn z.2)
    (Writes.input (src A))
  have hp := pin_writer hw.length _ (prefix_writer hw.length (fun z => first A z.1.length) _ hr)
  have hs := prefix_writer (hw.length.eval A.coins) (fun z => old A z.1.length) _ hr
  let K := fun z : Inp A => slots A z.1.length
  have hk := slots_writer A hw.length
  have hq := query_writer A (hw.length.row K) (hw.row K) (fun z => seed A z.1)
    (hs.row K) (fun z => z.2) (Counts.column (src A) K)
  have many := Writes.rows hk (fun z i => unary (block A z i).length ++ block A z i)
    (hq.length.unary.append hq)
  have len := (hk.add (Counts.constant _ 1)).unary
  refine (len.append ((hp.length.unary.append hp).append many)).eq fun z => ?_
  simp only [frameWords, qs, List.length_cons, List.length_map, List.length_finRange,
    List.flatMap_cons, head, List.ofFn_eq_map, List.flatMap_map]

private abbrev Reply := Σ z : Inp A, Bool × Transcript (slots A z.1.length)
private def packed (p : Reply A) := src A p.1 ++ (p.2.1 :: List.ofFn p.2.2)
private def finish (p : Reply A) :=
  (simulator A p.1.1.length).output p.1.1 (seed A p.1) p.2.2

private theorem after : Tests (packed A) (finish A) := by
  have input : Writes (packed A) (fun p => frame p.1.1
      (List.ofFn p.1.2 ++ (p.2.1 :: List.ofFn p.2.2))) :=
    (Writes.input _).eq fun p => by simp [packed, src, beforeInput, frame, List.append_assoc]
  obtain ⟨hw, tail⟩ := read_frame input
  have hc := hw.length.eval (coins A)
  have r := (tail.take hc).eq (g := fun p => List.ofFn p.1.2) fun _ => List.take_left' List.length_ofFn
  have mask : Writes (packed A) (fun p => List.ofFn p.2.2) :=
    (tail.drop (hc.add (Counts.constant _ 1))).eq fun p => by
      rw [← List.drop_drop, List.drop_left' List.length_ofFn]
      rfl
  have hs := prefix_writer (hw.length.eval A.coins) (fun p => old A p.1.1.length) _ r
  exact simulator_writer A hw.length hw _ hs _ mask

/-- Prepend one SAT instance whose unique satisfying prefix consists
of the first input-length bits of the coins. The original simulator
shares these coins. Its decision never reads the new answer. -/
theorem prepend (ok : Accurate A) :
    ∃ B : PolynomialSATBatchDecision, Accurate B ∧ Starts B := by
  obtain ⟨G, hG⟩ := prepare A
  obtain ⟨H, hH⟩ := after A
  obtain ⟨M, budget, run⟩ := nonadaptive_machine G H
  let inputSize : Polynomial Nat := 2 * X + 1 + coins A
  let B : PolynomialSATBatchDecision :=
    { machine := M
      coins := coins A
      time := budget.comp inputSize
      batch := fun w r => qs A ⟨w, r⟩
      output := fun O w r => A.output O w (seed A ⟨w, r⟩)
      runs := by
        intro O w r
        let z : Inp A := ⟨w, r⟩
        obtain ⟨c, tr, stop, out⟩ := run O (src A z) (qs A z) (hG z)
        have len : (src A z).length = inputSize.eval w.length := by
          simp [inputSize, src, z, beforeInput, frame, unary_length]
          omega
        let v := fun i => O (block A z i)
        have answer : finish A ⟨z, O (head A z), v⟩ = A.output O w (seed A z) := by
          refine (PaddedBatch.response A w.length w le_rfl (seed A z) O).trans ?_
          have same : PaddedBatch.tape A w.length w (seed A z) = seed A z := by
            rw [PaddedBatch.tape, dite_eq_left le_rfl]
            rfl
          rw [same]
        have post := hH ⟨z, O (head A z), v⟩
        dsimp only at post
        rw [answer] at post
        rw [qs, List.map_cons, List.map_ofFn] at out
        refine ⟨c, ?_, stop, out.trans post⟩
        rwa [eval_comp, ← len] }
  refine ⟨B, fun w => ?_, first A, fun _ _ => rfl⟩
  exact RandomQuery.prefix_bound (old A w.length)
    (fun r => A.output answerBit w r ≠ wordCircuitParity w) 3 (ok w)

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Pinned
