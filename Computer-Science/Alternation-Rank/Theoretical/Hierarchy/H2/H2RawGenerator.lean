import Theoretical.Hierarchy.H2.H2DynamicExact

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound slots width adviceTapeCount

noncomputable section

open BinaryResidue.Uniform BinarySumCheckField

namespace Family

variable (A : PolynomialSATBatchDecision) {n : Nat}

def node (k : Fin (positions A n)) : Coefficients (arity n) :=
  let ji := (finProdFinEquiv.symm k : Fin (degree n + 1) × Fin (arity n * block A n))
  selectedParityNodes n ji.1

/-- Reconstruct the whole direction for the all-ones reference word.
At affine node a the inverse is d = a⁻¹ (point - 1). -/
def restore (k : Fin (positions A n)) (v : Sample A n) : Sample A n :=
  let p := UniformLine.modulus n
  (fun i => multiply p (inverse p (node A k)) (subtract (v.1 i) (oneCoeffs _)), v.2)

private theorem inverse_coordinate {w : Nat} (hw : 0 < w) (p a d : Coefficients w)
    [Fact (Irreducible (monicCandidate w p))] (nz : quotientValue p a ≠ 0) :
    multiply p (inverse p a) (subtract (add (oneCoeffs w) (multiply p a d)) (oneCoeffs w)) = d := by
  obtain ⟨e, _, he, _⟩ := quotient_coordinates_exist p
  apply e.injective
  have mul (x y : Coefficients w) : quotientValue p (multiply p x y) =
      quotientValue p x * quotientValue p y := quotient_multiply hw p x y
  simp only [he, mul, quotient_inverse hw, quotient_subtract, quotient_add]
  exact (congrArg ((quotientValue p a)⁻¹ * ·) (add_sub_cancel_left _ _)).trans
    (inv_mul_cancel_left₀ nz _)

theorem restore_reference (k : Fin (positions A n)) (u : Sample A n) :
    restore A k (view A (fun _ => true) u k) = u := by
  obtain ⟨p, eq, irr, _, nz⟩ := selected_parity_field n
  have same := Option.some.inj (eq.symm.trans (UniformLine.found n))
  subst p
  let : Fact (Irreducible (monicCandidate _ (UniformLine.modulus n))) := ⟨irr⟩
  let ji := (finProdFinEquiv.symm k : Fin (degree n + 1) × Fin (arity n * block A n))
  have hw : 0 < arity n := width_pos _ _
  have hnode : quotientValue (UniformLine.modulus n) (node A k) ≠ 0 := nz ji.1
  have pt (d) : view A (fun _ => true) d k =
      ((fun i => add (oneCoeffs _) (multiply (UniformLine.modulus n) (node A k) (d.1 i))), d.2) := by
    unfold view affinePointCode node
    rfl
  rw [pt, restore]
  exact Prod.ext (funext fun i => inverse_coordinate hw _ _ (u.1 i) hnode) rfl

theorem view_restore (k : Fin (positions A n)) (v : Sample A n) :
    view A (fun _ => true) (restore A k v) k = v := by
  obtain ⟨e, he⟩ := view_equiv A (fun _ => true) k
  obtain ⟨u, hu⟩ := e.surjective v
  rw [he] at hu
  rw [← hu, restore_reference]

theorem restored_occurrence (x : Transcript n) (u : Sample A n) (k : Fin (positions A n)) :
    occurrence A n (fun _ => true) (restore A k (view A x u k)) k = occurrence A n x u k := by
  let ji := (finProdFinEquiv.symm k : Fin (degree n + 1) × Fin (arity n * block A n))
  let ir := (finProdFinEquiv.symm ji.2 : Fin (arity n) × Fin (block A n))
  let rs := (finProdFinEquiv.symm ir.2 : Fin (copies n) × Fin (slots A (limit n)))
  let f := fun v : Sample A n =>
    query A (limit n) (parityPointQuery n (UniformLine.modulus n) v.1 ir.1) (v.2 rs.1) rs.2
  have read (x : Transcript n) (u : Sample A n) : occurrence A n x u k = f (view A x u k) := by
    unfold f occurrence coordinate view
    rfl
  rw [read, read, view_restore]

variable {Z : Type} {s : Z → List Bool} {N : Z → Nat}

theorem restore_writer (hn : Counts s N)
    (k : ∀ z, Fin (positions A (N z))) (hk : Counts s (fun z => (k z).val))
    (u : ∀ z, Sample A (N z)) (hu : Writes s (fun z => tape A (u z))) :
    Writes s (fun z => tape A (restore A (k z) (u z))) := by
  let ji := fun z => (finProdFinEquiv.symm (k z) :
    Fin (degree (N z) + 1) × Fin (arity (N z) * block A (N z)))
  obtain ⟨hh, size, coins, _, hp⟩ := UniformLine.parameters hn
  have loc := hk.div (hh.mul ((repeats_writer hn).mul (slots_writer A (limit_writer hn))))
  have nodes := selected_nodes hn (parity_constraints_writer hn).degree
  have nodeBits := nodes.pull (fun z => ⟨z, (ji z).1⟩) (loc.unary.append (Writes.input s))
  have pos (z) : 0 < selectedParityFieldWidth (N z) := width_pos _ _
  have inv := inverse_writer (x := fun z => node A (k z)) hh size pos hp nodeBits
  let v := fun z => tableEquiv (N z) (arity (N z)) (fun i => vectorCode _ ((u z).1 i))
  have points : Writes s (fun z => List.ofFn (v z)) :=
    (hu.take coins).eq fun z => List.take_left' List.length_ofFn
  have rnd : Writes s (fun z => List.ofFn (tableEquiv _ _ (u z).2)) :=
    (hu.drop coins).eq fun z => List.drop_left' List.length_ofFn
  have subrow := Writes.subrow (hh.row N) (bits := fun z => v z.1) (points.row N)
    (fun z => z.2) (Counts.column s N)
  have point : Writes (rowInput s N) (fun z => BinaryResidue.Uniform.coeffs ((u z.1).1 z.2)) := by
    refine subrow.eq fun z => ?_
    rw [show v z.1 = tableEquiv _ _ (fun j => vectorCode _ ((u z.1).1 j)) from rfl, readTable_tableEquiv]
    rfl
  have shifted := subtract_writer (hh.row N) point (one_writer (hh.row N))
  have d := multiply_writer (hh.row N) (size.row N) (fun z => pos z.1) (hp.row N) (inv.row N) shifted
  let dir := fun z j => multiply (UniformLine.modulus (N z))
    (inverse (UniformLine.modulus (N z)) (node A (k z))) (subtract ((u z).1 j) (oneCoeffs _))
  have flat := flat_timed hn hh (fun z j => vectorCode _ (dir z j)) d
  refine (flat.append rnd).eq fun z => ?_
  unfold tape restore dir
  rfl

/-- An ordinary bit machine sees the length, key, slot, actual SAT word
and the entire original sample in a length-delimited encoding. -/
def input {b : Nat} (a : Transcript b) (k : Fin (positions A n)) (q : List Bool)
    (v : Sample A n) : List Bool :=
  frame (List.replicate n true) (frame (List.ofFn a)
    (frame (List.replicate k.val true) (frame q (tape A v))))

def output {b : Nat} (M : Generator) (a : Transcript b) (k : Fin (positions A n))
    (q : List Bool) (v : Sample A n) : Assignment A n :=
  fun j => (M.generate (input A a k q v))[j.val]?.getD false

def ofProgram (P : Polynomial Nat) (M : Generator) : Family A where
  bits := P.eval
  length hn := hn.eval P
  generate _ a k q v := output A M a k q (restore A k v)
  timed := by
    intro X s N hn x hx r hr i hi k hk a ha
    have hq := occurrence_writer A hn x hx r hr i hi k hk
    have hview := tape_writer A hn x hx r hr i hi k hk
    have t := restore_writer A hn k hk _ hview
    have len : Writes s (fun z => List.replicate (N z) true) := hn
    have slot : Writes s (fun z => List.replicate (k z).val true) := hk
    have word := (len.length.unary.append len).append
      ((ha.length.unary.append ha).append
        ((slot.length.unary.append slot).append ((hq.length.unary.append hq).append t)))
    have out := word.map (show Computes M.generate from ⟨M, rfl⟩)
    let w := fun z => width A (limit (N z))
    apply Writes.digits (width_writer A (limit_writer hn))
    exact (out.row w).bit (Counts.column s w)

theorem program_reference (P : Polynomial Nat) (M : Generator) (a : Transcript (P.eval n))
    (u : Sample A n) (k : Fin (positions A n)) :
    (ofProgram A P M).propose (fun _ => true) u k a =
      output A M a k (occurrence A n (fun _ => true) u k) u := by
  simp only [propose, ofProgram, restore_reference]

/-- No unidentified extra state is needed for correlated queries. The
program can use one raw sample for all slots of the reference input. -/
theorem program_covers (P : Polynomial Nat) (M : Generator) (a : Transcript (P.eval n))
    (z : Index A n) :
    (ofProgram A P M).covers a z ↔ valid A z
      (output A M a z.2 (occurrence A n (fun _ => true) z.1 z.2) z.1) := by
  simp only [covers, program_reference]

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search
