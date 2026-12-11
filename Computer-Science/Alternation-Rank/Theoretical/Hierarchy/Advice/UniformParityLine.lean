import Theoretical.Hierarchy.Advice.UniformParityLineModel
import Theoretical.Hierarchy.Advice.UniformParityConstraints
import Theoretical.Hierarchy.Field.ResidueUniformLine
import Theoretical.Hierarchy.Advice.RawParityConstructedAffine
import Theoretical.Hierarchy.Advice.RawParityAffineMarginal

namespace NPOracle.RawParityWitnessVerifierTM.UniformLine

open BinaryResidue BinaryResidue.Uniform BitEmit SATQueryCertificate
  LocalArithmetization LocalArithmetization.BinarySumCheckField

attribute [local irreducible] parityGateCircuit parityCircuit parityConstraints parityTailWidth

theorem found (n : Nat) : selectedParityModulus n = some (modulus n) := by
  obtain ⟨m,hm,_⟩ := selected_parity_field n
  rw [modulus,hm]
  rfl

variable {A : Type} {s : A → List Bool} {n : A → Nat}

theorem parameters (hn : Counts s n) :
    Counts s (fun a => selectedParityFieldWidth (n a)) ∧
    Counts s (fun a => 2^selectedParityFieldWidth (n a)) ∧
    Counts s (fun a => coins (n a)) ∧ Counts s (fun a => slots (n a)) ∧
    Writes s (fun a => coeffs (modulus (n a))) := by
  have hd := (parity_constraints_writer hn).degree
  obtain ⟨hh,size⟩ := field_size hn hd
  exact ⟨hh,size,hn.mul hh,(hd.add (Counts.constant _ 1)).mul hh,
    selected_modulus hn hd _ (fun a => found (n a))⟩

theorem read_direction (hn : Counts s n) (bits : ∀ a, Transcript (coins (n a)))
    (hb : Writes s (fun a => List.ofFn (bits a))) :
    Writes (rowInput s n) (fun z => coeffs (direction (n z.1) (bits z.1) z.2)) := by
  have hh := (parameters hn).1
  let k := fun z : Rows n => selectedParityFieldWidth (n z.1)
  apply Writes.digits (hh.row n)
  have i := Counts.column (rowInput s n) k
  have j := (Counts.column s n).row k
  have slot := i.add (((hh.row n).row k).mul j)
  have b := Tests.digit (f := fun z : Rows k => bits z.1.1) ((hb.row n).row k)
    (fun z => finProdFinEquiv (z.1.2,z.2)) slot
  refine b.same fun z => ?_
  simp only [direction,Equiv.coe_fn_mk,Equiv.apply_symm_apply]

theorem questions (hn : Counts s n) (source : ∀ a, Transcript (n a))
    (hs : Writes s (fun a => List.ofFn (source a))) (bits : ∀ a, Transcript (coins (n a)))
    (hb : Writes s (fun a => List.ofFn (bits a))) :
    Writes (rowInput s (fun a => slots (n a))) (fun z =>
      query (n z.1) (source z.1) (bits z.1) z.2) := by
  obtain ⟨hh,size,_,_,hp⟩ := parameters hn
  have gates := parity_constraints_writer hn
  exact parity_queries hn hh size (fun _ => width_pos _ _) hp gates (fun a => selectedParityNodes (n a))
    (selected_nodes hn gates.degree) source hs (fun a => direction (n a) (bits a)) (read_direction hn bits hb)

theorem decode (hn : Counts s n) (ans : ∀ a, Transcript (slots (n a)))
    (ha : Writes s (fun a => List.ofFn (ans a))) :
    Tests s (fun a => output (n a) (ans a)) := by
  obtain ⟨hh,size,_,_,hp⟩ := parameters hn
  have hd := (parity_constraints_writer hn).degree
  exact affine_output hh size (fun _ => width_pos _ _) hp hd (fun a => selectedParityNodes (n a))
    (selected_nodes hn hd) ans ha

theorem timed : Timed := by
  obtain ⟨_,_,coins,slots,_⟩ := parameters (Writes.input (id : List Bool → List Bool)).length
  refine ⟨coins,slots,?_,?_⟩
  · obtain ⟨hw,hb⟩ := TodaExistential.Timed.read_frame (s := seed) (w := Sigma.fst)
      (r := fun z => List.ofFn z.2) (Writes.input seed)
    exact questions hw.length (fun z => z.1.get) (hw.eq fun z => by simp) (fun z => z.2) hb
  · obtain ⟨hw,ha⟩ := TodaExistential.Timed.read_frame (s := reply) (w := Sigma.fst)
      (r := fun z => List.ofFn z.2) (Writes.input reply)
    exact decode hw.length (fun z => z.2) ha

open BinaryIrreducible

theorem correct (w : List Bool) (tape : Transcript (coins w.length)) :
    output w.length (fun j => wordCircuitParity (query w.length w.get tape j)) = wordCircuitParity w := by
  obtain ⟨m,hm,hirr,hnode,_⟩ := selected_parity_field w.length
  have e := Option.some.inj (hm.symm.trans (found _))
  subst m
  let : Fact (Irreducible (monicCandidate _ (modulus w.length))) := ⟨hirr⟩
  let : DecidableEq (Residue (modulus w.length)) := Classical.decEq _
  obtain ⟨f,c,hf,hc⟩ := quotient_coordinates_exist (modulus w.length)
  exact parity_affine_exact (modulus w.length) (width_pos _ _) f hf c hc w (selectedParityNodes w.length)
    hnode (direction w.length tape)

private theorem transport {U V T Q : Type} [Fintype U] [Fintype V] [Fintype T]
    (e : U ≃ V) (q : V → List Bool) (observe : List Bool → T → Q) (event : Q → Prop) :
    eventCount (U × T) (fun s => event (observe (q (e s.1)) s.2)) =
      eventCount (V × T) (fun s => event (observe (q s.1) s.2)) := by
  let E := Equiv.prodCongr e (Equiv.refl T)
  rw [eventCount_card,eventCount_card]
  exact Nat.card_congr (E.subtypeEquiv
    (p := fun s => event (observe (q (e s.1)) s.2))
    (q := fun s => event (observe (q s.1) s.2)) (fun _ => Iff.rfl))

theorem marginal {Tape Q : Type} [Fintype Tape] (n : Nat) (x y : Transcript n) (j : Fin (slots n))
    (observe : List Bool → Tape → Q) (event : Q → Prop) :
    eventCount (Transcript (coins n) × Tape) (fun s => event (observe (query n x s.1 j) s.2)) =
      eventCount (Transcript (coins n) × Tape) (fun s => event (observe (query n y s.1 j) s.2)) := by
  obtain ⟨m,hm,hirr,_,nodes⟩ := selected_parity_field n
  have e := Option.some.inj (hm.symm.trans (found _))
  subst m
  let : Fact (Irreducible (monicCandidate _ (modulus n))) := ⟨hirr⟩
  let : DecidableEq (Residue (modulus n)) := Classical.decEq _
  obtain ⟨f,_,hf,_⟩ := quotient_coordinates_exist (modulus n)
  have nz (i) : f (selectedParityNodes n i) ≠ 0 := (hf _).symm ▸ nodes i
  have same := parity_affine_slot_marginal n (modulus n) (width_pos _ _) f hf
    (selectedParityNodes n) nz x y j observe event
  have law (v : Transcript n) := transport (direction n)
    (fun d => parityAffineQueries n (modulus n) (selectedParityNodes n) v d j) observe event
  exact (law x).trans (same.trans (law y).symm)

end NPOracle.RawParityWitnessVerifierTM.UniformLine
