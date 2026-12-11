import Paper.AncestorInvariantModel
import Theoretical.Machines.Core.FiniteSums

namespace NPOracle.Ancestor

variable {n m : Nat} {G : SignedDAG n} {H : SignedDAG m}
  {A : Transcript n} {B : Transcript m} {e : Kept A ≃ Kept B}

theorem Matches.symm (h : Matches G H A B e) : Matches H G B A e.symm where
  left := h.right
  right := h.left
  pos i j := by simpa using (h.pos (e.symm i) (e.symm j)).symm
  neg i j := by simpa using (h.neg (e.symm i) (e.symm j)).symm

private theorem transport (h : Matches G H A B e) {i j : Fin n}
    (p : PositivePath (induced G A) i j) (hi : A i = true) :
    ∃ hj : A j = true, PositivePath (induced H B) (e ⟨i,hi⟩).val (e ⟨j,hj⟩).val := by
  induction p with
  | nil => exact ⟨hi,.nil _⟩
  | @snoc j k lt _ edge ih =>
    obtain ⟨hj,path⟩ := ih
    obtain ⟨lt',edge'⟩ := (h.pos ⟨j,hj⟩ ⟨k,edge.1⟩).mp ⟨lt,edge.2⟩
    exact ⟨edge.1,.snoc lt' path ⟨(e ⟨k,edge.1⟩).property,edge'⟩⟩

private theorem forward (h : Matches G H A B e) (i j : Kept A)
    (d : Derived (induced G A) i.val j.val) :
    Derived (induced H B) (e i).val (e j).val := by
  obtain ⟨k,lt,edge,p⟩ := d
  obtain ⟨lt',edge'⟩ := (h.neg i ⟨k,edge.1⟩).mp ⟨lt,edge.2⟩
  obtain ⟨_,path⟩ := transport h p edge.1
  exact ⟨_,lt',⟨(e ⟨k,edge.1⟩).property,edge'⟩,path⟩

private theorem sum_kept (A : Transcript n) (f : Fin n → Nat)
    (z : ∀ i, A i ≠ true → f i = 0) : total f = ∑ i : Kept A, f i.val := by
  rw [total_eq_sum, ← Fintype.sum_subtype_add_sum_subtype (fun i => A i = true)]
  have zero : (∑ i : {i // ¬ A i = true}, f i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => z i.val i.property
  rw [zero, Nat.add_zero]

private theorem kept_target {i j : Fin n} (d : Derived (induced G A) i j) : A j = true := by
  obtain ⟨k,_,edge,p⟩ := d
  cases p with
  | nil => exact edge.1
  | snoc _ _ a => exact a.1

theorem weight (h : Matches G H A B e) (i : Kept A) :
    pathWeight (induced G A) i.val = pathWeight (induced H B) (e i).val := by
  rw [pathWeight_equation, pathWeight_equation (induced H B),
    sum_kept A _ (fun _ hn => indicator_false (fun d => hn (kept_target d))),
    sum_kept B _ (fun _ hn => indicator_false (fun d => hn (kept_target d)))]
  congr 1
  apply Fintype.sum_equiv e
  intro j
  by_cases d : Derived (induced G A) i.val j.val
  · rw [indicator_true d,indicator_true (forward h i j d)]
    exact weight h j
  · rw [indicator_false d,indicator_false]
    intro d'
    apply d
    simpa using forward h.symm (e i) (e j) d'
termination_by n - i.val.val
decreasing_by have := derived_lt d; omega

theorem invariant (h : Matches G H A B e) : cost G A = cost H B := by
  unfold cost
  rw [sum_kept A _ (fun _ hn => indicator_false hn),sum_kept B _ (fun _ hn => indicator_false hn)]
  apply Fintype.sum_equiv e
  intro i
  rw [indicator_true i.property,indicator_true (e i).property,weight h i]

end NPOracle.Ancestor
