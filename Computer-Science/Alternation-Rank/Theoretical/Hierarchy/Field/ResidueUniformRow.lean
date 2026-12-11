import Theoretical.Hierarchy.Field.ResidueUniformLocal

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization LocalArithmetization.CoordinateCircuit ThresholdEncoding

variable {A : Type} {s : A → List Bool} {h w g n : A → Nat}
  {p x : ∀ a, Coefficients (h a)}

variable {history : ∀ a, List (Coefficients (h a))} {k : Nat}

private theorem fixed_all (f : ∀ a, Fin k → UnboundedFormula (Fin (n a)))
    (hf : ∀ i, Writes s (fun a => encodeFormula (f a i))) :
    Writes s (fun a => encodeFormula (.all (f a))) := by
  have body (xs : List (Fin k)) : Writes s (fun a => xs.flatMap (fun i => encodeFormula (f a i))) := by
    induction xs with
    | nil => exact Writes.fixed _ []
    | cons i xs ih => exact (hf i).append ih
  exact (Writes.fixed s ([true,false,false] ++ unary k)).append (body (List.finRange k))

theorem term_writer (hw : Counts s w) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (hist : Prefix s history)
    (j : ∀ a, Fin (g a)) (hj : Counts s (fun a => (j a).val))
    (wire : A → Fin k → Nat) (hwires : ∀ i, Counts s (fun a => wire a i))
    (valid : A → (Fin k → Bool) → Bool) (hv : ∀ b, Tests s (fun a => valid a b))
    (hx : Writes s (fun a => coeffs (x a)))
    (args : ∀ a, Fin k → Coefficients (h a)) (ha : ∀ i, Writes s (fun a => coeffs (args a i))) :
    Writes s (fun a => encodeFormula (residueRowTerm (w := w a) (p a) (history a)
      ⟨k,wire a,valid a⟩ (j a) (x a) (args a))) := by
  have value := local_writer hh size pos hp valid hv args ha
  have y := multiply_writer hh size pos hp hx value
  unfold residueRowTerm
  apply serialized_both
  · apply fixed_all
    intro i
    exact input_writer g hw hh hist (hwires i) (ha i)
  · exact serialized_both (code_writer hw hh (fun a => (j a).castSucc) hj hx)
      (code_writer hw hh (fun a => (j a).succ) (hj.add (Counts.constant s 1)) y)

private theorem flat_length {X Y : Type} (xs : List X) (f : X → List Y) (m : Nat)
    (eq : ∀ x, (f x).length = m) : (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons i xs ih => rw [List.flatMap_cons,List.length_append,eq,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem tuple_length {X : Type} (xs : List X) (k : Nat) :
    (tuples xs k).length = xs.length ^ k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples,flat_length _ _ (xs.length ^ k) (fun _ => by rw [List.length_map,ih]),pow_succ,Nat.mul_comm]

private theorem fixed_power (hn : Counts s n) (k : Nat) : Counts s (fun a => (n a)^k) := by
  induction k with
  | zero => exact (Counts.constant s 1).same fun _ => (pow_zero _).symm
  | succ k ih => exact (ih.mul hn).same fun _ => (pow_succ _ _).symm

theorem row_writer (hw : Counts s w) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (hist : Prefix s history)
    (j : ∀ a, Fin (g a)) (hj : Counts s (fun a => (j a).val))
    (wire : A → Fin k → Nat) (hwires : ∀ i, Counts s (fun a => wire a i))
    (valid : A → (Fin k → Bool) → Bool) (hv : ∀ b, Tests s (fun a => valid a b)) :
    Writes s (fun a => encodeFormula (residueRowFormula (w := w a) (p a) (history a)
      ⟨k,wire a,valid a⟩ (j a))) := by
  unfold residueRowFormula
  apply serialized_any
  · refine (size.mul (fixed_power size k)).same fun a => ?_
    rw [flat_length _ _ ((coefficientVectors (h a)).length ^ k)
      (fun _ => by rw [List.length_map,tuple_length])]
    simp [order]
  let m := fun a => 2^h a
  simp only [List.flatMap_assoc,List.flatMap_map]
  apply over_field size
  have prev := entry_writer (hh.row m) (size.row m) (Counts.column s m)
  apply over_tuples (k := k) (hh.row m) (size.row m)
  intro B t u src v hv'
  let π := fun b => (u b).1
  have input := ((Writes.input s).row m).pull u src
  exact term_writer (hw.pull π input) (hh.pull π input) (size.pull π input) (fun b => pos (π b))
    (hp.pull π input) (hist.pull π input) (fun b => j (π b)) (hj.pull π input)
    (fun b => wire (π b)) (fun i => (hwires i).pull π input)
    (fun b => valid (π b)) (fun i => (hv i).pull π input) (prev.pull u src) v hv'

end NPOracle.BinaryResidue.Uniform
