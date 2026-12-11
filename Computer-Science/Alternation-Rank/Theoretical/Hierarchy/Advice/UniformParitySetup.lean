import Theoretical.Hierarchy.Advice.UniformParityCheck
import Theoretical.Hierarchy.Advice.UniformParityConstraints

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue LocalArithmetization BinarySumCheckField
  BitEmit SATQueryCertificate

open BinaryResidue.Uniform

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

variable {A : Type} {s w : A → List Bool} {n : A → Nat}

theorem rounds (hn : Counts s n) : Counts s (fun a => parityTailWidth (n a)) := by
  have gates := parity_constraints_writer hn
  refine (hn.add (gates.length.sub (Counts.constant s 1))).same fun a => ?_
  simp only [parityConstraints,GateCircuit.constraints,List.length_append,List.length_ofFn,
    List.length_cons,List.length_nil,Nat.add_sub_cancel,parityTailWidth]

theorem parameters (hn : Counts s n) :
    Counts s (fun a => bits (n a)) ∧ Counts s (fun a => 2^bits (n a)) ∧
    Counts s (fun a => coins (n a)) ∧ Counts s (fun a => slots (n a)) ∧
    Writes s (fun a => coeffs (modulus (n a))) := by
  have hd := (parity_constraints_writer hn).degree
  have hr := rounds hn
  obtain ⟨hh,size⟩ := field_size hr hd
  exact ⟨hh,size,hr.mul hh,(hr.mul (hd.add (Counts.constant _ 1))).mul hh,
    selected_modulus hr hd _ (fun a => (field (n a)).1)⟩

theorem bit_writer {h : A → Nat} {v : A → Bool} (hh : Counts s h) (hv : Tests s v) :
    Writes s (fun a => coeffs (encodedBit (h a) (v a))) := by
  refine (Writes.branch hv (one_writer hh) (zero_writer hh)).eq fun a => ?_
  cases value : v a <;> simp [encodedBit]

theorem prefix_writer (hw : Writes s w) :
    Prefix s (fun a => history (w a)) := by
  have hh := (parameters hw.length).1
  let n := fun a => (w a).length
  have read : Tests (rowInput s n) (fun z => (w z.1).get z.2) :=
    ((hw.row n).bit (Counts.column s n)).same fun z => by
      rw [List.getElem?_eq_getElem z.2.isLt]
      rfl
  have written := bit_writer (hh.row n) read
  have data := Prefix.ofFn hw.length (fun a i => encodedBit (bits (n a)) ((w a).get i)) written
  have eq (a : A) :
      List.ofFn (fun i => encodedBit (bits (n a)) ((w a).get i)) = history (w a) := by
    unfold history n
    conv_rhs => arg 2; rw [← List.ofFn_get (w a)]
    rw [List.map_ofFn]
    rfl
  exact funext eq ▸ data

theorem tape_writer (hn : Counts s n) (tapes : ∀ a, Transcript (coins (n a)))
    (ht : Writes s (fun a => List.ofFn (tapes a))) :
    Writes (rowInput s (fun a => parityTailWidth (n a)))
      (fun z => coeffs (tapeEquiv (n z.1) (tapes z.1) z.2)) := by
  let r := fun a => parityTailWidth (n a)
  let k := fun z : Rows r => bits (n z.1)
  have hh := (parameters hn).1
  apply Writes.digits (hh.row r)
  have i := Counts.column (rowInput s r) k
  have j := (Counts.column s r).row k
  have slot := i.add (((hh.row r).row k).mul j)
  have b := Tests.digit (f := fun z : Rows k => tapes z.1.1) ((ht.row r).row k)
    (fun z => finProdFinEquiv (z.1.2,z.2)) slot
  refine b.same fun z => ?_
  exact congrFun ((vectorCode (bits (n z.1.1))).apply_symm_apply
    (fun i => tapes z.1.1 (finProdFinEquiv (z.1.2,i)))).symm z.2

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
