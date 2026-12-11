import Theoretical.Hierarchy.Field.ResidueRound
import Theoretical.Hierarchy.Field.ResidueUniformTrace

namespace NPOracle.BinaryResidue.Rounds

open BinaryResidue.Uniform BitEmit LocalArithmetization

variable {A : Type} {s : A → List Bool} {h r d : A → Nat}
  {p x last : ∀ a, Coefficients (h a)}

def stateCode {m : Nat} (v : Bool × Coefficients m) : List Bool := v.1 :: coeffs v.2

theorem read_state {v : ∀ a, Bool × Coefficients (h a)}
    (hv : Writes s (fun a => stateCode (v a))) :
    Tests s (fun a => (v a).1) ∧ Writes s (fun a => coeffs (v a).2) :=
  ⟨hv.head, hv.drop (Counts.constant s 1)⟩

theorem check_writer (hr : Counts s r) (hh : Counts s h)
    (steps : ∀ a, Fin (r a) → Edge (h a))
    (starts : Writes (rowInput s r) (fun z => coeffs (steps z.1 z.2).incoming))
    (ends : Writes (rowInput s r) (fun z => coeffs (steps z.1 z.2).outgoing))
    (hx : Writes s (fun a => coeffs (x a))) (hlast : Writes s (fun a => coeffs (last a))) :
    Tests s (fun a => check (List.ofFn (steps a)) (x a) (last a)) := by
  let acc := fun a i => ((List.ofFn (steps a)).take i).foldl advance (true,x a)
  let v := fun a i => stateCode (acc a i)
  have init : Writes s (fun a => v a 0) := (Writes.fixed s [true]).append hx
  have len (a i) (_ : i ≤ r a) : (v a i).length ≤ h a + 1 := by
    simp [v,stateCode,coeffs]
  have result : Writes s (fun a => v a (r a)) := by
    refine Writes.boundedSteps hr (hh.add (Counts.constant s 1)) v init ?_ len
    intro u src index old
    have row : Writes u (rowInput s r) := index.unary.append src
    obtain ⟨flag,claim⟩ := read_state (v := fun z : Rows r => acc z.1 z.2.val) old
    have valid := flag.and (equal_writer (hh.pull Sigma.fst src) (row.after starts) claim)
    refine (Writes.append valid (row.after ends)).eq fun z => ?_
    have lt : z.2.val < (List.ofFn (steps z.1)).length := by simp
    unfold v acc
    rw [List.take_succ_eq_append_getElem lt,List.getElem_ofFn,List.foldl_append]
    rfl
  have done : Writes s (fun a => stateCode ((List.ofFn (steps a)).foldl advance (true,x a))) :=
    result.eq fun a => by
      simp only [v,acc,List.take_of_length_le (show (List.ofFn (steps a)).length ≤ r a by simp)]
  obtain ⟨ok,final⟩ := read_state done
  exact ok.and (equal_writer hh final hlast)

theorem edges_writer (hr : Counts s r) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (hd : Counts s d)
    (nodes : ∀ a, Fin (d a+1) → Coefficients (h a))
    (hnodes : Writes (rowInput s (fun a => d a+1)) (fun z => coeffs (nodes z.1 z.2)))
    (tape : ∀ a, Fin (r a) → Coefficients (h a))
    (htape : Writes (rowInput s r) (fun z => coeffs (tape z.1 z.2)))
    (samples : ∀ a, Fin (r a) → Fin (d a+1) → Coefficients (h a))
    (hs : Writes (rowInput (rowInput s r) (fun z => d z.1+1))
      (fun z => coeffs (samples z.1.1 z.1.2 z.2)))
    (hx : Writes s (fun a => coeffs (x a))) (hlast : Writes s (fun a => coeffs (last a))) :
    Tests s (fun a => check (edges (p a) (nodes a) (tape a) (samples a)) (x a) (last a)) := by
  let k := fun z : Rows r => d z.1 + 1
  have nodes' := hnodes.pull (fun z : Rows k => ⟨z.1.1,z.2⟩)
    ((Counts.column (rowInput s r) k).unary.append (((Writes.input s).row r).row k))
  have vals (v : ∀ z : Rows r, Coefficients (h z.1))
      (hv : Writes (rowInput s r) (fun z => coeffs (v z))) :=
    interpolation_writer (x := v) (hh.row r) (size.row r) (fun z => pos z.1) (hp.row r) (hd.row r)
      (fun z => nodes z.1) (fun z => samples z.1 z.2) nodes' hs hv
  have u := vals _ (one_writer (hh.row r))
  have z := vals _ (zero_writer (hh.row r))
  have next := vals (fun z => tape z.1 z.2) htape
  exact check_writer hr hh
    (fun a i => edge (p a) (nodes a) (samples a i) (tape a i))
    (add_writer (hh.row r) z u) next hx hlast

end NPOracle.BinaryResidue.Rounds
