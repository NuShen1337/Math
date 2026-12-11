import Theoretical.Hierarchy.Field.ResidueUniformLine
import Theoretical.Hierarchy.Advice.UniformLowerGroup

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization LocalArithmetization.CoordinateCircuit ThresholdEncoding

variable {A : Type} {s : A → List Bool} {h w g n : A → Nat}
  {p x : ∀ a, Coefficients (h a)}

variable {history : ∀ a, List (Coefficients (h a))} {cs : A → List Constraint}

theorem Prefix.get (hist : Prefix s history) (hh : Counts s h) (hn : Counts s n) :
    Writes s (fun a => coeffs ((history a)[n a]?.getD (fun _ => 0))) := by
  apply Writes.decideCases (hn.lt hist.length)
  · let u := fun b : {a // n a < (history a).length} => b.val
    have y := hist.read.pull (fun b => ⟨u b,n (u b),b.property⟩)
      ((hn.unary.append (Writes.input s)).reindex u)
    refine y.eq fun b => ?_
    rw [List.getElem?_eq_getElem b.property]
    rfl
  · refine ((zero_writer hh).reindex Subtype.val).eq fun b => ?_
    rw [List.getElem?_eq_none (Nat.le_of_not_gt b.property)]
    rfl

theorem Prefix.append {tail : ∀ a, List (Coefficients (h a))}
    (hist : Prefix s history) (ht : Prefix s tail) :
    Prefix s (fun a => history a ++ tail a) := by
  let n := fun a => (history a ++ tail a).length
  refine ⟨(hist.length.add ht.length).same (fun _ => List.length_append.symm),?_⟩
  have i := Counts.column s n
  have src := (Writes.input s).row n
  apply Writes.decideCases (i.lt (hist.length.row n))
  · let u := fun b : {z : Rows n // z.2.val < (history z.1).length} => b.val
    have y := hist.read.pull (fun b => ⟨(u b).1,(u b).2.val,b.property⟩) ((i.unary.append src).reindex u)
    refine y.eq fun b => ?_
    rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_append_left b.property]
  · let u := fun b : {z : Rows n // ¬ z.2.val < (history z.1).length} => b.val
    have lt (z : Rows n) : z.2.val - (history z.1).length < (tail z.1).length ∨
        z.2.val < (history z.1).length := by
      have l := z.2.isLt
      simp only [n,List.length_append] at l
      omega
    have y := ht.read.pull
      (fun b => ⟨(u b).1,(u b).2.val - (history (u b).1).length,(lt (u b)).resolve_right b.property⟩)
      ((((i.sub (hist.length.row n)).unary).append src).reindex u)
    refine y.eq fun b => ?_
    rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_append_right (Nat.le_of_not_gt b.property)]

private theorem value_at {c : A → Constraint} (hh : Counts s h) (size : Counts s (fun a => 2^h a))
    (pos : ∀ a, 0 < h a) (hp : Writes s (fun a => coeffs (p a))) (hist : Prefix s history)
    (hc : Readable s c) (k : Nat) (eq : ∀ a, (c a).arity = k) :
    Writes s (fun a => coeffs (localValueCode (p a) (c a).valid
      (fun j => (history a)[(c a).wire j]?.getD (fun _ => 0)))) := by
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
  refine (local_writer hh size pos hp valid hv
    (fun a j => (history a)[wire a j]?.getD (fun _ => 0)) (fun i => hist.get hh (hwires i))).eq fun a => ?_
  unfold wire valid
  generalize eq a = e
  subst k
  rfl

theorem trace_writer (hh : Counts s h) (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (gates : GateRows s cs) (hist : Prefix s history) :
    Writes s (fun a => coeffs (traceCode (p a) (cs a) (history a))) := by
  let n := fun a => (cs a).length

  let values := fun a (j : Fin (n a)) => localValueCode (p a) ((cs a).get j).valid
    (fun i => (history a)[((cs a).get j).wire i]?.getD (fun _ => 0))
  have hv : Writes (rowInput s n) (fun z => coeffs (values z.1 z.2)) := by
    apply UniformLower.split_bound gates.read.arity 3 (fun z => gates.bound z.1 _ (List.get_mem _ _))
    intro B u i _ eq
    have src := (Writes.input (rowInput s n)).reindex u
    have orig := ((Writes.input s).row n).reindex u
    let v := fun b => (u b).1
    exact value_at (hh.pull v orig) (size.pull v orig) (fun b => pos (v b)) (hp.pull v orig)
      (hist.pull v orig) (gates.read.pull u src) i eq
  refine (product_codes_writer hh size pos hp gates.length values hv).eq fun a => ?_
  have eq : List.ofFn (values a) = (cs a).map (fun c => localValueCode (p a) c.valid
      (fun i => (history a)[c.wire i]?.getD (fun _ => 0))) := by
    conv_rhs => rw [← List.ofFn_get (cs a),List.map_ofFn]
    rfl
  rw [eq]
  rfl

end NPOracle.BinaryResidue.Uniform
