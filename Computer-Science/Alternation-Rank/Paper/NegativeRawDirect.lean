import Paper.NegativeRawDirectModel
import Paper.NegativeRaw
import Paper.NegativePulse
import Theoretical.Hierarchy.Toda.TodaGateWriter

namespace NPOracle.NegativeRaw

open BinaryResidue BitEmit TodaExistential.Timed LocalArithmetization
  LocalArithmetization.CoordinateCircuit ThresholdEncoding

theorem uniform0 : NegativeSharp.Uniform D0 where
  width := ((Writes.input id).map (stream indexOnes false)).length
  eval _ x hw hx := RawPorts.check (x := fun z => RawPorts.fit _ (List.ofFn (x z)))
    hw (RawPorts.fit_writer hx hw.length)

theorem sharp0 : InSharpP (NegativeSharp.flips D0) := NegativeSharp.sharp D0 uniform0

theorem arity_of_read {w : List Bool} {q : CircuitQuery} (h : readParityCircuit w = some q) :
    D0.width w = q.1 := by
  rw [← encode_parity_circuit_of_read h]
  simp [D0,arity,encodeParityCircuit,first_ones]

theorem invalid0 {w : List Bool} (h : readParityCircuit w = none) (x : Transcript (D0.width w)) :
    D0.eval w x = false := by simp [D0,rawParityWitness,h]

private theorem padded_eval {w : List Bool} {q : CircuitQuery} (h : readParityCircuit w = some q)
    (x : Transcript q.1) :
    rawParityWitness w (RawPorts.fit w.length (List.ofFn x)) = q.2.eval x := by
  have le := (read_arity_nodes_le h).1
  have e : (fun i : Fin q.1 => RawPorts.fit w.length (List.ofFn x) (i.castLE le)) = x := by
    funext i
    simp [RawPorts.fit,i.isLt]
  have pad : ∀ i : Fin w.length, q.1 ≤ i.val → RawPorts.fit w.length (List.ofFn x) i = false := by
    intro i hi
    simp [RawPorts.fit, Nat.not_lt.mpr hi]
  simp only [rawParityWitness,h,dite_eq_left le,circuitWitnessAtWidth,e,decide_eq_true pad,Bool.and_true]

theorem word0 {w : List Bool} {q : CircuitQuery} (h : readParityCircuit w = some q) (k : Nat) :
    NegativeSharp.word D0 w k = q.2.eval (binaryTranscript q.1 k) := by
  change rawParityWitness w (RawPorts.fit w.length (List.ofFn (binaryTranscript (D0.width w) k))) = _
  rw [arity_of_read h,padded_eval h]

theorem flips0 {w : List Bool} {q : CircuitQuery} (h : readParityCircuit w = some q) :
    NegativeSharp.flips D0 w =
      prefixChanges (fun k => q.2.eval (binaryTranscript q.1 k)) (2^q.1-1) := by
  rw [NegativeSharp.flips,arity_of_read h,funext (word0 h)]

theorem pulse_eval {n : Nat} (f : UnboundedFormula (Fin n)) (x : Transcript (n+2)) :
    (pulse f).eval x = NegativePulse.output (fun y => f.eval y) x := by
  simp only [pulse,UnboundedFormula.eval_both,UnboundedFormula.eval_neg,
    UnboundedFormula.eval_input,UnboundedFormula.rename_inputs_eval]
  rfl

theorem pulse_flips {n : Nat} (f : UnboundedFormula (Fin n)) :
    NegativeSharp.flips D0 (encodePulse f) =
      2 * eventCount (Transcript n) (fun x => f.eval x = true) := by
  rw [encodePulse,flips0 (read_parity_circuit_encode _)]
  simp only [BooleanCircuit.eval_ofFormula,pulse_eval]
  exact NegativePulse.changes _



open TodaExistential.Emit

theorem pulse_writer {A : Type} {s : A → List Bool} {n : A → Nat}
    {f : (a : A) → UnboundedFormula (Fin (n a))} (hn : Counts s n)
    (hf : Writes s (fun a => encodeFormula (f a))) :
    Writes s (fun a => encodePulse (f a)) := by
  have orig : Formula s (fun _ => Fin.val) f := by simpa only [Formula,code_fin] using hf
  let addr := fun a => @Fin.val (n a + 2)
  have body := orig.rename (target := addr) (fun _ i => i.castAdd 2) (fun _ _ => rfl)
  have bit (j : Fin 2) : Formula s addr (fun a => .input (j.natAdd (n a))) :=
    Formula.input _ (hn.add (Counts.constant _ j.val))
  have hp : Formula s addr (fun a => pulse (f a)) := (body.both (bit 0).neg).both (bit 1)
  simp only [Formula,addr,code_fin] at hp
  have size := (hn.add (Counts.constant _ 2)).unary
  simp only [encodePulse,encodeParityCircuit,GridTiling.formula_circuit_code]
  exact size.append (((Writes.fixed _ (unary 1)).append size).append hp)

theorem reduce {f : List Bool → Nat} (h : InSharpP f) :
    ∃ G : SATQueryCertificate.Generator, ∀ w, NegativeSharp.flips D0 (G.generate w) = 2 * f w ∧
      (readParityCircuit (G.generate w)).isSome = true := by
  obtain ⟨P,ht,rfl⟩ := h
  have src : Writes id P.satWord := Writes.from_function P.generators.1 id
  have width : Counts id (fun w => (P.formula w).width) :=
    (src.map (stream indexOnes false)).eq fun w => first_ones _ _
  have body : Writes id (fun w => encodeFormula (P.formula w).formula) :=
    (src.map (stream BitStream.untag false)).eq fun w => drop_index _ _
  obtain ⟨G,hG⟩ := pulse_writer (f := fun w => (P.formula w).formula) width body
  refine ⟨G,fun w => ?_⟩
  specialize hG w
  simp only [id_eq] at hG
  rw [hG,pulse_flips,P.formula_count ht,encodePulse,read_parity_circuit_encode]
  exact ⟨rfl,rfl⟩

theorem raw_sharp : InSharpP rawParityWitnessCount := by
  apply TodaVote.sharp_of_tests Polynomial.X List.length (fun w => Polynomial.eval_X)
    rawParityWitness
  obtain ⟨hw,hx⟩ := read_frame (w := fun z : TodaVote.Inputs List.length => z.1)
    (r := fun z => List.ofFn z.2) (Writes.input (TodaVote.source (n := List.length)))
  exact RawPorts.check (x := fun z => z.2) hw hx

end NPOracle.NegativeRaw
