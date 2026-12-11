import Theoretical.Hierarchy.Advice.UniformParityPacking
import Theoretical.Hierarchy.Advice.UniformParitySetup

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue LocalArithmetization BinarySumCheckField
  BitEmit SATQueryCertificate

open BinaryResidue.Uniform

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

variable {A : Type} {s w : A → List Bool} {n : A → Nat}

variable {r h : A → Nat} {cs : A → List Constraint}
    {p : ∀ a, Coefficients (h a)} {hist : ∀ a, List (Coefficients (h a))}

private theorem query_aux (hr : Counts s r) (hh : Counts s h) (card : Counts s (fun a => 2^h a))
    (pos : ∀ a, 0 < h a) (hp : Writes s (fun a => coeffs (p a))) (gates : GateRows s cs)
    (old : Prefix s hist)
    (pts : ∀ a, Fin (degreeBound (cs a)+1) → Coefficients (h a))
    (hpts : Writes (rowInput s (fun a => degreeBound (cs a)+1)) (fun z => coeffs (pts z.1 z.2)))
    (rand : ∀ a, Fin (r a) → Coefficients (h a))
    (ht : Writes (rowInput s r) (fun z => coeffs (rand z.1 z.2))) :
    Writes (rowInput s (fun a => r a * (degreeBound (cs a)+1) * h a))
      (fun z =>
        let idx := finProdFinEquiv.symm z.2
        let ij := finProdFinEquiv.symm idx.1
        Rounds.question (p z.1) (cs z.1) (pts z.1) (hist z.1) (rand z.1) ij.1 ij.2 idx.2) :=
  flatten (r := r) (gates.degree.add (Counts.constant _ 1)) hh
    (fun a => Rounds.question (p a) (cs a) (pts a) (hist a) (rand a))
    (Rounds.questions_writer hr hh card pos hp gates old pts hpts rand ht)

private theorem output_aux (hr : Counts s r) (hh : Counts s h) (card : Counts s (fun a => 2^h a))
    (pos : ∀ a, 0 < h a) (hp : Writes s (fun a => coeffs (p a))) (gates : GateRows s cs)
    (old : Prefix s hist)
    (pts : ∀ a, Fin (degreeBound (cs a)+1) → Coefficients (h a))
    (hpts : Writes (rowInput s (fun a => degreeBound (cs a)+1)) (fun z => coeffs (pts z.1 z.2)))
    (rand : ∀ a, Fin (r a) → Coefficients (h a))
    (ht : Writes (rowInput s r) (fun z => coeffs (rand z.1 z.2)))
    (claim : ∀ a, Coefficients (h a)) (hc : Writes s (fun a => coeffs (claim a)))
    (answers : ∀ a, Transcript (r a * (degreeBound (cs a)+1) * h a))
    (ha : Writes s (fun a => List.ofFn (answers a))) :
    Tests s (fun a => Rounds.verify (p a) (cs a) (pts a) (hist a) (rand a)
      (Rounds.answer fun i j k => answers a (finProdFinEquiv (finProdFinEquiv (i,j),k))) (claim a)) :=
  Rounds.verify_writer hr hh card pos hp gates old pts hpts rand ht
    (fun a i j k => answers a (finProdFinEquiv (finProdFinEquiv (i,j),k)))
    (unpack_bits (r := r) (gates.degree.add (Counts.constant _ 1)) hh answers ha) hc

private theorem points (hn : Counts s n) :
    Writes (rowInput s (fun a => degreeBound (parityConstraints (n a))+1))
      (fun z => coeffs (nodes (n z.1) z.2)) := by
  have f := selected_nodes (rounds hn) (parity_constraints_writer hn).degree
  exact f

theorem queries (hw : Writes s w)
    (tapes : ∀ a, Transcript (coins (w a).length))
    (ht : Writes s (fun a => List.ofFn (tapes a))) :
    Writes (rowInput s (fun a => slots (w a).length))
      (fun z => query (w z.1) (tapes z.1) z.2) := by
  have hr := rounds hw.length
  have gates := parity_constraints_writer hw.length
  obtain ⟨hh,card,_,_,hp⟩ := parameters hw.length
  exact query_aux (h := fun a => bits (w a).length) (p := fun a => modulus (w a).length)
    hr hh card (fun a => width_pos (parityTailWidth (w a).length) (degreeBound (parityConstraints (w a).length)))
    hp gates (prefix_writer hw)
    (fun a => nodes (w a).length) (points hw.length)
    (fun a => tapeEquiv (w a).length (tapes a)) (tape_writer hw.length tapes ht)

theorem responses (hw : Writes s w)
    (tapes : ∀ a, Transcript (coins (w a).length))
    (ht : Writes s (fun a => List.ofFn (tapes a))) {claim : A → Bool} (hc : Tests s claim)
    (replies : ∀ a, Transcript (slots (w a).length))
    (ha : Writes s (fun a => List.ofFn (replies a))) :
    Tests s (fun a => post (w a) (tapes a) (claim a) (replies a)) := by
  have hr := rounds hw.length
  have gates := parity_constraints_writer hw.length
  obtain ⟨hh,card,_,_,hp⟩ := parameters hw.length
  exact output_aux (h := fun a => bits (w a).length) (p := fun a => modulus (w a).length)
    hr hh card (fun a => width_pos (parityTailWidth (w a).length) (degreeBound (parityConstraints (w a).length)))
    hp gates (prefix_writer hw)
    (fun a => nodes (w a).length) (points hw.length)
    (fun a => tapeEquiv (w a).length (tapes a)) (tape_writer hw.length tapes ht)
    (fun a => encodedBit (bits (w a).length) (claim a)) (bit_writer hh hc) replies ha

private theorem size_fields :
    Counts (id : List Bool → List Bool) (fun w => coins w.length) ∧
    Counts (id : List Bool → List Bool) (fun w => slots w.length) := by
  have h := parameters (Writes.input (id : List Bool → List Bool)).length
  exact ⟨h.2.2.1,h.2.2.2.1⟩

private theorem queries_on_input :
    Writes (rowInput seed count) (fun z => query z.1.1 z.1.2 z.2) := by
  have data := TodaExistential.Timed.read_frame (s := seed) (w := Sigma.fst)
    (r := fun z => List.ofFn z.2) (Writes.input seed)
  have h := queries data.1 (fun z => z.2) data.2
  exact h

private theorem split_reply (f g : A → List Bool) (b : A → Bool)
    (h : Writes s (fun a => frame (f a) (b a :: g a))) :
    Writes s f ∧ Tests s b ∧ Writes s g := by
  have data := TodaExistential.Timed.read_frame (w := f) (r := fun a => b a :: g a) h
  exact ⟨data.1,data.2.head,data.2.drop (Counts.constant _ 1)⟩

private theorem reply_fields :
    Writes reply (fun z => seed z.1) ∧ Tests reply (fun z => z.2.1) ∧
    Writes reply (fun z => List.ofFn z.2.2) :=
  split_reply (s := reply) (fun z => seed z.1) (fun z => List.ofFn z.2.2)
    (fun z => z.2.1) (Writes.input reply)

private theorem responses_on_output : Tests reply (fun z => post z.1.1 z.1.2 z.2.1 z.2.2) := by
  have hw := TodaExistential.Timed.read_frame (s := reply) (w := fun z => z.1.1)
    (r := fun z => List.ofFn z.1.2) reply_fields.1
  have h := responses hw.1 (fun z => z.1.2) hw.2 (claim := fun z => z.2.1)
    reply_fields.2.1 (fun z => z.2.2) reply_fields.2.2
  exact h

theorem timed : Timed :=
  ⟨size_fields.1,size_fields.2,queries_on_input,responses_on_output⟩

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
