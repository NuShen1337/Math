import Theoretical.Hierarchy.Field.ResidueUniformInverse
import Theoretical.Machines.BitOracle.BitWriterFold

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

variable {A : Type} {s : A → List Bool} {n k d : A → Nat}
  {p x : ∀ a, Coefficients (n a)}

theorem sum_codes_writer (hn : Counts s n) (hk : Counts s k)
    (f : ∀ a, Fin (k a) → Coefficients (n a))
    (hf : Writes (rowInput s k) (fun z => coeffs (f z.1 z.2))) :
    Writes s (fun a => coeffs (sumCodes (List.ofFn (f a)))) := by
  refine Writes.foldRight (V := fun a => Coefficients (n a)) hk (fun _ => coeffs)
    (by intros; simp [coeffs]) (fun _ => add) (fun _ _ => 0) f (zero_writer hn) hf ?_
  intro u x y src hx hy
  exact add_writer (hn.pull Sigma.fst src) hx hy

theorem product_codes_writer (hn : Counts s n) (size : Counts s (fun a => 2^n a)) (pos : ∀ a, 0 < n a)
    (hp : Writes s (fun a => coeffs (p a))) (hk : Counts s k)
    (f : ∀ a, Fin (k a) → Coefficients (n a))
    (hf : Writes (rowInput s k) (fun z => coeffs (f z.1 z.2))) :
    Writes s (fun a => coeffs (productCodes (p a) (List.ofFn (f a)))) := by
  refine Writes.foldRight (V := fun a => Coefficients (n a)) hk (fun _ => coeffs)
    (by intros; simp [coeffs]) (fun a => multiply (p a)) (fun a => oneCoeffs (n a))
    f (one_writer hn) hf ?_
  intro u x y src hx hy
  exact multiply_writer (hn.pull Sigma.fst src) (size.pull Sigma.fst src) (fun z => pos z.1)
    (hp.pull Sigma.fst src) hx hy

/-- Compute every Lagrange factor, including the unit at the diagonal,
then fold the resulting rows using the same modulus throughout. -/
theorem interpolation_writer (hn : Counts s n) (size : Counts s (fun a => 2^n a)) (pos : ∀ a, 0 < n a)
    (hp : Writes s (fun a => coeffs (p a))) (hd : Counts s d)
    (nodes samples : ∀ a, Fin (d a+1) → Coefficients (n a))
    (hnodes : Writes (rowInput s (fun a => d a+1)) (fun z => coeffs (nodes z.1 z.2)))
    (hsamples : Writes (rowInput s (fun a => d a+1)) (fun z => coeffs (samples z.1 z.2)))
    (hx : Writes s (fun a => coeffs (x a))) :
    Writes s (fun a => coeffs (interpolateValue (p a) (nodes a) (samples a) (x a))) := by
  let m := fun a => d a+1
  let k := fun z : Rows m => m z.1
  have hm := hd.add (Counts.constant s 1)
  have pos' : ∀ z : Rows m, 0 < n z.1 := fun z => pos z.1
  unfold interpolateValue
  apply sum_codes_writer hn hm
  apply multiply_writer (hn.row m) (size.row m) pos' (hp.row m) hsamples
  apply product_codes_writer (hn.row m) (size.row m) pos' (hp.row m) (hm.row m)
  have i := (Counts.column s m).row k
  have j := Counts.column (rowInput s m) k
  have rowj := hnodes.pull (fun z : Rows k => ⟨z.1.1,z.2⟩)
    (j.unary.append (((Writes.input s).row m).row k))
  have width := (hn.row m).row k
  have card := (size.row m).row k
  have hp' := (hp.row m).row k
  have pos'' : ∀ z : Rows k, 0 < n z.1.1 := fun z => pos z.1.1
  have inv := inverse_writer width card pos'' hp' (subtract_writer width (hnodes.row k) rowj)
  have term := multiply_writer width card pos'' hp' inv (subtract_writer width ((hx.row m).row k) rowj)
  refine (Writes.branch (j.equal i) (one_writer width) term).eq fun z => ?_
  simp only [decide_eq_true_eq,Fin.val_inj,apply_ite coeffs]

end NPOracle.BinaryResidue.Uniform
