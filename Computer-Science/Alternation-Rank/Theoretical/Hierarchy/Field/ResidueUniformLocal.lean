import Theoretical.Hierarchy.Field.ResidueUniformInput

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization LocalArithmetization.CoordinateCircuit ThresholdEncoding

variable {A : Type} {s : A → List Bool} {h w g n : A → Nat}
  {p x : ∀ a, Coefficients (h a)}

variable {k : Nat}

private theorem fixed_product (hh : Counts s h) (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (f : ∀ a, Fin k → Coefficients (h a))
    (hf : ∀ i, Writes s (fun a => coeffs (f a i))) (xs : List (Fin k)) :
    Writes s (fun a => coeffs (productCodes (p a) (xs.map (f a)))) := by
  induction xs with
  | nil => exact one_writer hh
  | cons i rest ih => exact multiply_writer hh size pos hp (hf i) ih

private theorem fixed_sum (hh : Counts s h) (f : ∀ a, (Fin k → Bool) → Coefficients (h a))
    (hf : ∀ b, Writes s (fun a => coeffs (f a b))) :
    Writes s (fun a => coeffs (sumBooleanCodes k (f a))) := by
  induction k with
  | zero => exact hf Fin.elim0
  | succ k ih =>
    simp only [sumBooleanCodes]
    exact add_writer hh
      (ih (fun a b => f a (Fin.cons false b)) (fun b => hf (Fin.cons false b)))
      (ih (fun a b => f a (Fin.cons true b)) (fun b => hf (Fin.cons true b)))

theorem local_writer (hh : Counts s h) (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (valid : A → (Fin k → Bool) → Bool)
    (hv : ∀ b, Tests s (fun a => valid a b)) (args : ∀ a, Fin k → Coefficients (h a))
    (ha : ∀ i, Writes s (fun a => coeffs (args a i))) :
    Writes s (fun a => coeffs (localValueCode (p a) (valid a) (args a))) := by
  unfold localValueCode
  apply fixed_sum hh
  intro b
  let f := fun a (i : Fin k) => if b i then args a i else subtract (oneCoeffs (h a)) (args a i)
  have factors (i : Fin k) : Writes s (fun a => coeffs (f a i)) := by
    unfold f
    cases b i
    · exact subtract_writer hh (one_writer hh) (ha i)
    · exact ha i
  have prod := fixed_product hh size pos hp f factors (List.finRange k)
  refine (Writes.branch (hv b) prod (zero_writer hh)).eq fun a => ?_
  rw [List.ofFn_eq_map,apply_ite coeffs]

/-- Emit a nested field enumeration in tuple order. The number of
nesting levels is fixed, while the width and the field elements vary. -/
theorem over_tuples (hh : Counts s h) (size : Counts s (fun a => 2^h a))
    (f : ∀ a, (Fin k → Coefficients (h a)) → List Bool)
    (emit : ∀ (B : Type) (t : B → List Bool) (u : B → A), Writes t (fun b => s (u b)) →
      ∀ (v : ∀ b, Fin k → Coefficients (h (u b))), (∀ i, Writes t (fun b => coeffs (v b i))) →
        Writes t (fun b => f (u b) (v b))) :
    Writes s (fun a => (tuples (coefficientVectors (h a)) k).flatMap (f a)) := by
  induction k generalizing A with
  | zero =>
    simp only [tuples,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact emit A s id (Writes.input s) (fun _ => Fin.elim0) (fun i => i.elim0)
  | succ k ih =>
    let m := fun a => 2^h a
    simp only [tuples,List.flatMap_assoc,List.flatMap_map]
    apply over_field size
    have head := entry_writer (hh.row m) (size.row m) (Counts.column s m)
    refine ih (hh.row m) (size.row m)
      (fun z v => f z.1 (Fin.cons (entry (h z.1) z.2.val) v)) ?_
    intro B t u src v hv
    apply emit B t (fun b => (u b).1) (((Writes.input s).row m).pull u src)
      (fun b => Fin.cons (entry (h (u b).1) (u b).2.val) (v b))
    intro i
    induction i using Fin.cases with
    | zero => exact head.pull u src
    | succ i => exact hv i

end NPOracle.BinaryResidue.Uniform
