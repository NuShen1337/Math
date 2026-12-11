import Theoretical.Hierarchy.Field.ResidueUniformProduct

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

variable {A : Type} {s : A → List Bool} {m n k : A → Nat}
  {u : ∀ a, Coefficients (n a)} {v : ∀ a, Coefficients (m a)}

theorem pair_test {l : A → Nat} (hn : Counts s n)
    (hu : Writes s (fun a => coeffs (u a))) (hm : Counts s m) (hl : Counts s l)
    (pm : Counts s (fun a => 2^m a)) (pl : Counts s (fun a => 2^l a)) :
    Tests s (fun a => (coefficientVectors (m a)).all (fun x =>
      (coefficientVectors (l a)).all (fun y => !(matchesProduct (u a) x y)))) := by
  let r := fun a => 2^m a
  let v := fun z : Rows r => 2^l z.1
  have x := entry_writer (hm.row r) (pm.row r) (Counts.column s r)
  have y := entry_writer ((hl.row r).row v) ((pl.row r).row v) (Counts.column (rowInput s r) v)
  apply all_coeffs pm
  apply all_coeffs (pl.row r)
  exact (matches_writer ((hn.row r).row v) ((hu.row r).row v) ((hm.row r).row v)
    (x.row v) ((hl.row r).row v) y).not

theorem factors (hn : Counts s n) (size : Counts s (fun a => 2^n a))
    (hu : Writes s (fun a => coeffs (u a))) :
    Tests s (fun a => passesFactorTest (u a)) := by
  let r := fun a => n a - 1
  have m := (Counts.column s r).add (Counts.constant _ 1)
  have l := (hn.row r).sub m
  have pm := m.binaryPower (size.row r) (by
    intro z
    have hi : z.2.val < n z.1 - 1 := z.2.isLt
    exact Nat.pow_le_pow_right (by decide) (by omega))
  have pl := l.binaryPower (size.row r) (fun z => Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  apply all_range (hn.sub (Counts.constant _ 1))
  exact pair_test (hn.row r) (hu.row r) m l pm pl

variable {d : Nat}

private theorem first (xs : List (Coefficients d)) (f : Coefficients d → Bool) :
    (xs.flatMap fun x => if f x then coeffs x else []).take d =
      ((xs.find? f).map coeffs).getD [] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases e : f x with
    | false => simp [e,ih]
    | true =>
      simp only [List.flatMap_cons,e,ite_true,List.find?_cons,Option.map_some,Option.getD_some]
      exact List.take_left' (by simp [coeffs])

theorem find_first (hn : Counts s n) (size : Counts s (fun a => 2^n a))
    (test : ∀ a, Coefficients (n a) → Bool)
    (ht : Tests (rowInput s (fun a => 2^n a)) (fun v => test v.1 (entry _ v.2.val))) :
    Writes s (fun a => (((coefficientVectors (n a)).find? (test a)).map coeffs).getD []) := by
  let r := fun a => 2^n a
  have x := entry_writer (hn.row r) (size.row r) (Counts.column s r)
  have out := Writes.branch ht x (Writes.fixed _ [])
  have scan := Writes.rows size (fun a i =>
    if test a (entry (n a) i.val) then coeffs (entry (n a) i.val) else []) out
  refine (scan.take hn).eq fun a => ?_
  rw [← first,order,List.flatMap_map,← BitEmit.map_range,List.flatMap_map]

theorem choose_modulus (hn : Counts s n) (size : Counts s (fun a => 2^n a)) :
    Writes s (fun a => ((findMonicIrreducible (n a)).map coeffs).getD []) := by
  let r := fun a => 2^n a
  have x := entry_writer (hn.row r) (size.row r) (Counts.column s r)
  have good := factors (hn.row r) (size.row r) x
  have scan := find_first hn size (fun _ => passesFactorTest) good
  refine (Writes.branch (hn.equal (Counts.constant _ 0)) (Writes.fixed _ []) scan).eq fun a => ?_
  by_cases h : n a = 0 <;> simp [findMonicIrreducible,h]

end NPOracle.BinaryResidue.Uniform
