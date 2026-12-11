import Theoretical.Rank.RankProgramLocal
import Theoretical.Machines.BitOracle.BitWriterState
import Paper.TreeModel

namespace NPOracle.RankTruncation.Uniform

open BitEmit SignedTree

private theorem last_edge {n : Nat} (G : SignedDAG n) (i j : Fin n) :
    Reaches G i j ↔ i.val = j.val ∨ ∃ l : Fin j.val,
      Reaches G i (Fin.castLT l (l.isLt.trans j.isLt)) ∧ (G.pos j l ∨ G.neg j l) := by
  constructor
  · intro path
    cases path with
    | refl => exact Or.inl rfl
    | tail prev edge =>
      obtain ⟨h,sign⟩ := edge
      exact Or.inr ⟨⟨_,h⟩,prev,sign⟩
  · rintro (eq|⟨l,prev,sign⟩)
    · obtain rfl := Fin.ext eq
      exact .refl
    · exact prev.tail ⟨l.isLt,sign⟩

private noncomputable def flags {n : Nat} (G : SignedDAG n) (i : Fin n) : Transcript n :=
  fun j => @decide (Reaches G i j) (Classical.propDecidable _)

variable {A X : Type} {s : A → List Bool} {D : A → Program} (M : Uniform s D)
  {t : X → List Bool} (u : X → A) (src : Writes t (fun x => s (u x)))
  (i j : ∀ x, Fin (D (u x)).q)
  (hi : Counts t (fun x => (i x).val)) (hj : Counts t (fun x => (j x).val))

include M src hi hj

private theorem next_flag (old : Writes t (fun x =>
    (List.ofFn (flags (D (u x)).graph (i x))).take (j x).val)) :
    Tests t (fun x => flags (D (u x)).graph (i x) (j x)) := by
  classical
  let m := fun x => (j x).val
  have col := Counts.column t m
  obtain ⟨pos,neg⟩ := M.signs (fun z : Rows m => u z.1) (fun z => j z.1)
    (fun z => z.2) (src.row m) (hj.row m) col
  have prev : Tests (rowInput t m) (fun z => flags (D (u z.1)).graph (i z.1)
      (Fin.castLT z.2 (z.2.isLt.trans (j z.1).isLt))) := by
    refine ((old.row m).bit col).same fun z => ?_
    have h : z.2.val < (j z.1).val := z.2.isLt
    have lt : z.2.val < ((List.ofFn (flags (D (u z.1)).graph (i z.1))).take (j z.1).val).length := by
      simp only [List.length_take,List.length_ofFn,lt_min_iff]
      exact ⟨h,h.trans (j z.1).isLt⟩
    rw [List.getElem?_eq_getElem lt,List.getElem_take,List.getElem_ofFn]
    rfl
  unfold Checks at pos neg
  have bit := prev.and (pos.or neg)
  have anyEdge := Tests.some hj (fun x l =>
    flags (D (u x)).graph (i x) (Fin.castLT l (l.isLt.trans (j x).isLt)) &&
    (decide ((D (u x)).graph.pos (j x) l) || decide ((D (u x)).graph.neg (j x) l))) bit
  refine ((hi.equal hj).or anyEdge).same fun x => Bool.eq_iff_iff.mpr ?_
  simp only [flags,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]
  exact (last_edge _ _ _).symm

/-- Scan the DAG in topological order. The state is the already computed
prefix of the reachability row starting at i. -/
theorem reaches_check :
    Checks t (fun x => Reaches (D (u x)).graph (i x) (j x)) := by
  let q := fun x => (D (u x)).q
  let f := fun x => flags (D (u x)).graph (i x)
  let v := fun x r => (List.ofFn (f x)).take r
  have len := M.q.pull u src
  have out : Writes t (fun x => List.ofFn (f x)) := by
    suffices Writes t (fun x => v x (q x)) from this.eq fun x =>
      List.take_of_length_le (by simp [q,f])
    refine Writes.boundedSteps len len v (Writes.fixed t []) ?_
      (fun x r _ => by simp [v,f])
    intro a back idx old
    have step := next_flag M (fun z : Rows q => u z.1) (src.pull Sigma.fst back)
      (fun z => i z.1) (fun z => z.2) (hi.pull Sigma.fst back) idx old
    refine (old.append step).eq fun z => ?_
    unfold v
    rw [List.take_succ_eq_append_getElem (by simp [f]), List.getElem_ofFn]
  exact Tests.digit (f := f) out j hj

omit hi hj in
/-- Write the reflexive ancestor mask of the coordinates selected by J. -/
theorem ancestor_mask (J : ∀ x, Transcript (D (u x)).q)
    (w : Writes t (fun x => List.ofFn (J x))) :
    Writes t (fun x => List.ofFn (fun v : Fin (D (u x)).q =>
      @decide (∃ k, J x k = true ∧ Reaches (D (u x)).graph v k)
        (Classical.propDecidable _))) := by
  classical
  let q := fun x => (D (u x)).q
  have len := M.q.pull u src
  refine Writes.digits len _ ?_
  let m := fun z : Rows q => q z.1
  have col := Counts.column (rowInput t q) m
  have reach := M.reaches_check (fun z : Rows m => u z.1.1) ((src.row q).row m)
    (fun z => z.1.2) (fun z => z.2) ((Counts.column t q).row m) col
  have bit := Tests.digit (f := fun z : Rows m => J z.1.1)
    ((w.row q).row m) (fun z => z.2) col
  unfold Checks at reach
  refine (Tests.some (len.row q) (fun z k => J z.1 k &&
    decide (Reaches (D (u z.1)).graph z.2 k)) (bit.and reach)).same fun z =>
      Bool.eq_iff_iff.mpr ?_
  simp

end NPOracle.RankTruncation.Uniform
