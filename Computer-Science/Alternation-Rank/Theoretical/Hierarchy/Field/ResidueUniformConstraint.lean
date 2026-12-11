import Theoretical.Hierarchy.Field.ResidueUniformRow

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization LocalArithmetization.CoordinateCircuit ThresholdEncoding

variable {A : Type} {s : A → List Bool} {h w g n : A → Nat}
  {p x : ∀ a, Coefficients (h a)}

variable {c : A → Constraint} {cs : A → List Constraint}
  {history : ∀ a, List (Coefficients (h a))} {B : Type} {t : B → List Bool}

theorem Readable.pull (hc : Readable s c) (u : B → A) (hu : Writes t (fun b => s (u b))) :
    Readable t (fun b => c (u b)) :=
  ⟨hc.arity.pull u hu, fun i => (hc.wire i).pull u hu, fun v => (hc.valid v).pull u hu⟩

theorem GateRows.pull (hc : GateRows s cs) (u : B → A) (hu : Writes t (fun b => s (u b))) :
    GateRows t (fun b => cs (u b)) := by
  let m := fun b => (cs (u b)).length
  exact ⟨hc.length.pull u hu,fun b => hc.bound (u b),
    hc.read.pull (fun z : Rows m => ⟨u z.1,z.2⟩) ((Counts.column t m).unary.append (hu.row m))⟩

theorem GateRows.degree (hc : GateRows s cs) : Counts s (fun a => degreeBound (cs a)) := by
  refine (Counts.sum hc.length (fun a i => ((cs a).get i).arity) hc.read.arity).same fun a => ?_
  rw [← List.sum_ofFn, degreeBound]
  change (List.ofFn (Constraint.arity ∘ (cs a).get)).sum = _
  rw [← List.map_ofFn]
  simp

private theorem fixed_row (hw : Counts s w) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (hist : Prefix s history)
    (j : ∀ a, Fin (g a)) (hj : Counts s (fun a => (j a).val))
    (hc : Readable s c) (k : Nat) (eq : ∀ a, (c a).arity = k) :
    Writes s (fun a => encodeFormula (residueRowFormula (w := w a) (p a) (history a) (c a) (j a))) := by
  let wire := fun a (i : Fin k) => (c a).wire (Fin.cast (eq a).symm i)
  let valid := fun a (b : Fin k → Bool) => (c a).valid (fun i => b (Fin.cast (eq a) i))
  have hwires (i : Fin k) : Counts s (fun a => wire a i) := by
    refine (hc.wire i.val).same fun a => ?_
    rw [dite_eq_left (show i.val < (c a).arity by rw [eq]; exact i.isLt)]
    rfl
  have hv (b : Fin k → Bool) : Tests s (fun a => valid a b) := by
    refine (hc.valid (fun i => if z : i < k then b ⟨i,z⟩ else false)).same fun a => ?_
    apply congrArg (c a).valid
    funext i
    rw [dite_eq_left (show i.val < k by rw [← eq a]; exact i.isLt)]
    rfl
  refine (row_writer hw hh size pos hp hist j hj wire hwires valid hv).eq fun a => ?_
  have same : (⟨k,wire a,valid a⟩ : Constraint) = c a := by
    unfold wire valid
    generalize eq a = e
    subst k
    rfl
  rw [same]

theorem constraint_writer (hw : Counts s w) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (hist : Prefix s history)
    (j : ∀ a, Fin (g a)) (hj : Counts s (fun a => (j a).val))
    (hc : Readable s c) (k : Nat) (bound : ∀ a, (c a).arity ≤ k) :
    Writes s (fun a => encodeFormula (residueRowFormula (w := w a) (p a) (history a) (c a) (j a))) := by
  induction k generalizing A with
  | zero => exact fixed_row hw hh size pos hp hist j hj hc 0 (fun a => Nat.eq_zero_of_le_zero (bound a))
  | succ k ih =>
    apply Writes.decideCases (hc.arity.equal (Counts.constant s (k+1)))
    · let u := fun a : {a // (c a).arity = k+1} => a.val
      have src := (Writes.input s).reindex u
      exact fixed_row (hw.reindex u) (hh.reindex u) (size.reindex u) (fun b => pos (u b))
        (hp.reindex u) (hist.pull u src) (fun b => j (u b)) (hj.reindex u) (hc.pull u src) (k+1)
        (fun b => b.property)
    · let u := fun a : {a // ¬ (c a).arity = k+1} => a.val
      have src := (Writes.input s).reindex u
      exact ih (hw.reindex u) (hh.reindex u) (size.reindex u) (fun b => pos (u b))
        (hp.reindex u) (hist.pull u src) (fun b => j (u b)) (hj.reindex u) (hc.pull u src)
        (fun b => Nat.le_of_lt_succ (lt_of_le_of_ne (bound (u b)) b.property))

end NPOracle.BinaryResidue.Uniform
