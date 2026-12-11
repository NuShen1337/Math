import Theoretical.Hierarchy.Field.ResidueUniformField
import Theoretical.Hierarchy.Field.ResidueUniformInterpolation
import Theoretical.Hierarchy.Advice.RawParityConstructedAffineModel

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization LocalArithmetization.BinarySumCheckField RawParityWitnessVerifierTM

variable {A : Type} {s : A → List Bool} {n h r d : A → Nat}
  {p v x : ∀ a, Coefficients (h a)}

theorem selected_modulus (hr : Counts s r) (hd : Counts s d)
    (modulus : ∀ a, Coefficients (width (r a) (d a)))
    (chosen : ∀ a, checkerModulus (r a) (d a) = some (modulus a)) :
    Writes s (fun a => coeffs (modulus a)) := by
  obtain ⟨hh,size⟩ := field_size hr hd
  refine (choose_modulus hh size).eq fun a => ?_
  change ((checkerModulus (r a) (d a)).map coeffs).getD [] = _
  rw [chosen]
  rfl

theorem selected_nodes (hr : Counts s r) (hd : Counts s d) :
    Writes (rowInput s (fun a => d a+1)) (fun z =>
      coeffs (selectNonzeroNodes (width (r z.1) (d z.1)) (d z.1) z.2)) := by
  obtain ⟨hh,size⟩ := field_size hr hd
  let m := fun a => d a+1
  have j := (Counts.column s m).add (Counts.constant _ 1)
  exact (entry_writer (hh.row m) (size.row m) j).eq fun z => by rw [point_eq]

theorem affine_point (hh : Counts s h) (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (x : ∀ a, Transcript (n a))
    (hx : Writes s (fun a => List.ofFn (x a))) (hv : Writes s (fun a => coeffs (v a)))
    (direction : ∀ a, Fin (n a) → Coefficients (h a))
    (hd : Writes (rowInput s n) (fun z => coeffs (direction z.1 z.2))) :
    Writes (rowInput s n) (fun z =>
      coeffs (affinePointCode (p z.1) (x z.1) (v z.1) (direction z.1) z.2)) := by
  have b := Tests.digit (f := fun z : Rows n => x z.1) (hx.row n) (fun z => z.2) (Counts.column s n)
  have bit : Writes (rowInput s n) (fun z => coeffs (encodedBit (h z.1) (x z.1 z.2))) :=
    (Writes.branch b (one_writer (hh.row n)) (zero_writer (hh.row n))).eq fun z => by
      cases x z.1 z.2 <;> simp [encodedBit]
  exact add_writer (hh.row n) bit
    (multiply_writer (hh.row n) (size.row n) (fun z => pos z.1) (hp.row n) (hv.row n) hd)

theorem unpack_samples (hh : Counts s h)
    (answers : ∀ a, Transcript ((d a + 1) * h a))
    (ha : Writes s (fun a => List.ofFn (answers a))) :
    Writes (rowInput s (fun a => d a+1)) (fun z =>
      coeffs (unpackParityPoint (fun i : Fin (h z.1) => answers z.1 (finProdFinEquiv (z.2,i))))) := by
  let m := fun a => d a+1
  let k := fun z : Rows m => h z.1
  apply Writes.digits (hh.row m)
  have j := (Counts.column s m).row k
  have i := Counts.column (rowInput s m) k
  have slot : Counts (rowInput (rowInput s m) k)
      (fun z => (finProdFinEquiv (z.1.2,z.2)).val) := by
    refine ((j.mul ((hh.row m).row k)).add i).same fun z => ?_
    simp only [finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm]
    rfl
  have b := Tests.digit (f := fun z : Rows k => answers z.1.1) ((ha.row m).row k)
    (fun z => finProdFinEquiv (z.1.2,z.2)) slot
  refine b.same fun z => ?_
  exact (coefficientCode.apply_symm_apply _).symm

theorem affine_bit (hh : Counts s h) (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (hd : Counts s (fun a => d a))
    (nodes : ∀ a, Fin (d a + 1) → Coefficients (h a))
    (hnodes : Writes (rowInput s (fun a => d a+1))
      (fun z => coeffs (nodes z.1 z.2)))
    (answers : ∀ a, Transcript ((d a + 1) * h a))
    (ha : Writes s (fun a => List.ofFn (answers a))) :
    Tests s (fun a => if t : 0 < h a then
      coefficientBit ((interpolateValue (p a) (nodes a) (fun j => unpackParityPoint
        (fun i => answers a (finProdFinEquiv (j, i)))) (fun _ => 0)) ⟨0,t⟩) else false) := by
  have samples := unpack_samples (d := fun a => d a) hh answers ha
  have value := interpolation_writer hh size pos hp hd nodes
    (fun a j => unpackParityPoint (fun i => answers a (finProdFinEquiv (j,i)))) hnodes samples (zero_writer hh)
  refine (read_low value (Counts.constant _ 0)).same fun a => ?_
  rw [dite_eq_left (pos a),lowerCoeff,dite_eq_left (pos a)]
  rfl

theorem affine_output (hh : Counts s h) (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (hd : Counts s (fun a => degreeBound (parityConstraints (n a))))
    (nodes : ∀ a, Fin (degreeBound (parityConstraints (n a)) + 1) → Coefficients (h a))
    (hnodes : Writes (rowInput s (fun a => degreeBound (parityConstraints (n a))+1))
      (fun z => coeffs (nodes z.1 z.2)))
    (answers : ∀ a, Transcript ((degreeBound (parityConstraints (n a)) + 1) * h a))
    (ha : Writes s (fun a => List.ofFn (answers a))) :
    Tests s (fun a => parityAffineOutput (n a) (p a) (nodes a) (answers a)) :=
  affine_bit (d := fun a => degreeBound (parityConstraints (n a))) hh size pos hp hd nodes hnodes answers ha

end NPOracle.BinaryResidue.Uniform
