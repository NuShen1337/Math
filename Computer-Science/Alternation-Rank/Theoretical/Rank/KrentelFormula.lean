import Theoretical.Rank.KrentelFormulaRename
import Theoretical.Rank.KrentelLayersModel
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.Krentel

open BitEmit ThresholdEncoding TodaExistential.Timed KrentelLayers

private theorem sat (P : WitnessProblem) (hP : P.Total) (w : List Bool) :
    (∃ y, (P.formula w).formula.eval y = true) ↔ P.language w := by
  rw [← P.sat_exact hP,SATQueryCertificate.sat_iff_read,WitnessProblem.satWord,
    SATQueryCertificate.read_encode]
  constructor
  · exact fun h => ⟨_,rfl,h⟩
  · rintro ⟨q,eq,h⟩
    cases eq
    exact h

private theorem pad {a b : Nat} (le : a ≤ b) (q : UnboundedFormula (Fin a)) :
    (∃ y : Transcript b, q.eval (fun j => y (j.castLE le)) = true) ↔
      ∃ x, q.eval x = true := by
  constructor
  · exact fun ⟨_,h⟩ => ⟨_,h⟩
  · rintro ⟨x,h⟩
    let y : Transcript b := fun i => if lt : i.val < a then x ⟨i.val,lt⟩ else false
    have eq : (fun j : Fin a => y (j.castLE le)) = x := by
      funext j
      simp [y]
    exact ⟨y,by rw [eq,h]⟩

/-- Use a common certificate width across a batch. Each row reads only
its own prefix, so no padding convention is needed for the NP language. -/
theorem formula_array {A : Type} {s : A → List Bool} {k : A → Nat} {K : List Bool → Prop}
    (hK : InNP K) (hk : Counts s k) (u : ∀ a, Fin (k a) → List Bool)
    (hu : Writes (rowInput s k) (fun z => u z.1 z.2)) :
    ∃ (n : A → Nat) (V : ∀ a, KrentelLayers.Tests (k a) (n a))
      (F : ∀ a, Fin (k a) → UnboundedFormula (Fin (width (k a) (n a)))),
      Counts s n ∧ Writes (rowInput s k) (fun z => encodeFormula (F z.1 z.2)) ∧
      (∀ a i x, (F a i).eval x = V a i (read x i)) ∧
      ∀ a i, (∃ y, V a i y = true) ↔ K (u a i) := by
  obtain ⟨P,hP,rfl⟩ := hK
  let q := fun (z : Rows k) => P.formula (u z.1 z.2)
  have raw : Writes (rowInput s k) (fun z => SATQueryCertificate.encode (q z)) :=
    hu.after (Writes.from_function P.generators.1 _)
  have size : Counts (rowInput s k) (fun z => (q z).width) :=
    raw.ones.same fun z => by rw [SATQueryCertificate.encode,first_ones,List.length_replicate]
  have code : Writes (rowInput s k) (fun z => encodeFormula (q z).formula) := by
    refine (raw.drop size.unary.length).eq fun z => ?_
    rw [SATQueryCertificate.encode,List.drop_append_length]
  obtain ⟨p,bound⟩ := size.bound
  let n := fun a => p.eval (k a + (s a).length)
  have hn : Counts s n := (hk.add (Writes.input s).length).eval p
  have fit (z : Rows k) : (q z).width ≤ n z.1 := by
    refine (bound z).trans (RawSATBatch.nat_polynomial_eval_monotone p ?_)
    simp only [rowInput,List.length_append,unary_length]
    exact Nat.add_le_add_right z.2.isLt _
  let V := fun a (i : Fin (k a)) (y : Transcript (n a)) =>
    (q ⟨a,i⟩).formula.eval (fun j => y (j.castLE (fit ⟨a,i⟩)))
  let f := fun (z : Rows k) (j : Fin (q z).width) => wire z.2 (j.castLE (fit z)).succ 0
  let F := fun a (i : Fin (k a)) => (q ⟨a,i⟩).formula.renameInputs (f ⟨a,i⟩)
  refine ⟨n,V,F,hn,?_,?_,?_⟩
  · have block := ((hn.add (Counts.constant s 1)).mul (Counts.constant s 2)).row k
    have base := (Counts.constant _ 2).add (block.mul (Counts.column s k))
    refine rename_writer (fun z => (q z).formula) f ?_ base code
    intro z j
    simp [f,wire,finProdFinEquiv]
    omega
  · intro a i x
    exact UnboundedFormula.rename_inputs_eval _ _ _
  · intro a i
    exact (pad (fit ⟨a,i⟩) (q ⟨a,i⟩).formula).trans (sat P hP (u a i))

end NPOracle.Krentel
