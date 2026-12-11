import Theoretical.Hierarchy.Field.ResidueRoundBatchModel
import Theoretical.Hierarchy.Field.ResidueRoundClock

namespace NPOracle.BinaryResidue.Rounds

open BinaryResidue.Uniform BitEmit LocalArithmetization

variable {A : Type} {s : A → List Bool} {h r d : A → Nat}
  {p x last : ∀ a, Coefficients (h a)}

variable {history : ∀ a, List (Coefficients (h a))} {cs : A → List Constraint}

theorem verify_writer (hr : Counts s r) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (gates : GateRows s cs)
    (hist : Prefix s history) (nodes : ∀ a, Fin (degreeBound (cs a)+1) → Coefficients (h a))
    (hnodes : Writes (rowInput s (fun a => degreeBound (cs a)+1)) (fun z => coeffs (nodes z.1 z.2)))
    (tape : ∀ a, Fin (r a) → Coefficients (h a))
    (htape : Writes (rowInput s r) (fun z => coeffs (tape z.1 z.2)))
    (replies : ∀ a, Fin (r a) → Fin (degreeBound (cs a)+1) → Fin (h a) → Bool)
    (hs : Writes (rowInput (rowInput s r) (fun z => degreeBound (cs z.1)+1))
      (fun z => List.ofFn (replies z.1.1 z.1.2 z.2)))
    (hx : Writes s (fun a => coeffs (x a))) :
    Tests s (fun a => verify (p a) (cs a) (nodes a) (history a) (tape a) (answer (replies a)) (x a)) := by
  have endVal := trace_writer hh size pos hp gates (hist.append (Prefix.ofFn hr tape htape))
  refine edges_writer hr hh size pos hp gates.degree nodes hnodes tape htape
    (fun a => answer (replies a)) ?_ hx endVal
  exact hs.eq fun z => by simp only [answer,coeffs,Equiv.apply_symm_apply]

private theorem take_prefix (hist : Prefix s history) (hd : Counts s d)
    (le : ∀ a, d a ≤ (history a).length) :
    Prefix s (fun a => (history a).take (d a)) := by
  let n := fun a => ((history a).take (d a)).length
  have hn (a) : n a = d a := by simp [n, Nat.min_eq_left (le a)]
  refine ⟨hd.same (fun a => (hn a).symm),?_⟩
  have lt (z : Rows n) : z.2.val < (history z.1).length :=
    z.2.isLt.trans_le ((hn _).le.trans (le _))
  have y := hist.read.pull (fun z : Rows n => ⟨z.1,z.2.val,lt z⟩)
    ((Counts.column s n).unary.append ((Writes.input s).row n))
  exact y.eq fun z => by rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_take]

private theorem one_prefix (hx : Writes s (fun a => coeffs (x a))) :
    Prefix s (fun a => [x a]) := by
  refine ⟨Counts.constant s 1,(hx.row (fun _ => 1)).eq fun z => ?_⟩
  have e : z.2 = 0 := Fin.eq_zero _
  rw [e]
  rfl

theorem questions_writer (hr : Counts s r) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (gates : GateRows s cs)
    (hist : Prefix s history) (nodes : ∀ a, Fin (degreeBound (cs a)+1) → Coefficients (h a))
    (hnodes : Writes (rowInput s (fun a => degreeBound (cs a)+1)) (fun z => coeffs (nodes z.1 z.2)))
    (tape : ∀ a, Fin (r a) → Coefficients (h a))
    (htape : Writes (rowInput s r) (fun z => coeffs (tape z.1 z.2))) :
    Writes (rowInput (rowInput (rowInput s r) (fun z => degreeBound (cs z.1)+1)) (fun z => h z.1.1))
      (fun z => question (p z.1.1.1) (cs z.1.1.1) (nodes z.1.1.1) (history z.1.1.1)
        (tape z.1.1.1) z.1.1.2 z.1.2 z.2) := by
  let k := fun z : Rows r => degreeBound (cs z.1)+1
  let m := fun z : Rows k => h z.1.1
  have src := (Writes.input s).row r
  have i := Counts.column s r
  have prev := (hist.pull Sigma.fst src).append
    (take_prefix ((Prefix.ofFn hr tape htape).pull Sigma.fst src) i
      (fun z => by rw [List.length_ofFn]; exact z.2.isLt.le))
  have node := hnodes.pull (fun z : Rows k => ⟨z.1.1,z.2⟩)
    ((Counts.column (rowInput s r) k).unary.append (src.row k))
  have fixed := (prev.pull Sigma.fst ((Writes.input (rowInput s r)).row k)).append (one_prefix node)
  have rem := (hr.row r).sub (i.add (Counts.constant _ 1))
  let idx := rowInput (rowInput s r) k
  have header := (Writes.input idx).row m
  have data := (src.row k).row m
  exact raw_query_writer ((rem.row k).row m) (((hh.row r).row k).row m)
    (((size.row r).row k).row m) (fun z => pos z.1.1.1) (((hp.row r).row k).row m)
    (fixed.pull Sigma.fst header) (gates.pull (fun z => z.1.1.1) data)
    (fun z => z.2) (Counts.column idx m)

/-- Honest or dishonest, the same oracle supplies every slot of the
precomputed batch. The comparison includes the zero-round case. -/
theorem eval_batch {h r : Nat} (p : Coefficients h) (cs : List Constraint)
    (nodes : Fin (degreeBound cs+1) → Coefficients h) (history : List (Coefficients h))
    (tape : Fin r → Coefficients h) (claim : Coefficients h) (candidate : List Bool → Bool) :
    verify p cs nodes history tape (answer (fun i j k =>
      candidate (question p cs nodes history tape i j k))) claim =
    passesSamples p cs nodes (fun prev remaining j =>
      queryResidueSample p cs (wordParityOracle candidate) prev remaining (nodes j)) history tape claim :=
  by
    rw [← verify_eq]
    apply congrArg (fun samples => verify p cs nodes history tape samples claim)
    funext i j b
    rfl

end NPOracle.BinaryResidue.Rounds
