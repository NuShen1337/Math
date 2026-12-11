import Theoretical.Hierarchy.Toda.TodaRawWriter
import Theoretical.Hierarchy.Toda.TodaVoteCount

namespace NPOracle.TodaVote

open BitEmit

variable {A : Type} {s : A → List Bool} {p q : A → Bool} {m n : A → Nat}

theorem both (hp : Tests s p) (hq : Tests s q) : Tests s (fun a => p a && q a) := by
  refine (Writes.branch hp hq (Writes.fixed _ [false])).eq fun a => ?_
  cases e : p a <;> simp [e]

theorem either (hp : Tests s p) (hq : Tests s q) : Tests s (fun a => p a || q a) := by
  refine (Writes.branch hp (Writes.fixed _ [true]) hq).eq fun a => ?_
  cases e : p a <;> simp [e]

theorem count (hp : Tests s p) : Counts s (fun a => (p a).toNat) := by
  refine (Writes.branch hp (Writes.fixed _ [true]) (Writes.fixed _ [])).eq fun a => ?_
  cases e : p a <;> simp [e]

theorem forall_test (hn : Counts s n) (p : (a : A) → Fin (n a) → Bool)
    (hp : Tests (rowInput s n) (fun r => p r.1 r.2)) :
    Tests s (fun a => decide (∀ i, p a i = true)) := by
  have cnt := Counts.sum hn (fun a i => (!p a i).toNat) (count hp.not)
  refine (cnt.le (Counts.constant _ 0)).same fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Nat.le_zero]
  constructor
  · intro h i
    have le := Finset.single_le_sum (f := fun j => (!p a j).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [h] at le
    cases e : p a i <;> simp [e] at le ⊢
  · exact fun h => Finset.sum_eq_zero fun i _ => by simp [h i]

theorem blank {x : (a : A) → Transcript (n a)} (hn : Counts s n)
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Tests s (fun a => decide (x a = fun _ => false)) := by
  have hv : Tests (rowInput s n) (fun r => x r.1 r.2) := by
    refine ((hx.row n).bit (Counts.column s n)).same fun r => ?_
    simp [r.2.isLt]
  refine (forall_test hn (fun a i => !x a i) hv.not).same fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp [funext_iff]

theorem blank_list {v : A → List Bool} (hv : Writes s v) :
    Tests s (fun a => (v a).all (!·)) := by
  have el := blank (x := fun a => (v a).get) hv.length
    (hv.eq fun a => (List.ofFn_get _).symm)
  refine el.same fun a => ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro h b hb
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    rw [h]
    rfl
  · intro h
    funext i
    simpa using h _ (List.get_mem _ i)

def split (m n : Nat) : Transcript (m+n) ≃ Transcript m × Transcript n where
  toFun x := (fun i => x (i.castAdd n),fun i => x (i.natAdd m))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by funext i; refine Fin.addCases ?_ ?_ i <;> simp
  right_inv p := by apply Prod.ext <;> funext i <;> simp

theorem split_list {m n : Nat} (x : Transcript (m+n)) :
    List.ofFn x = List.ofFn (split m n x).1 ++ List.ofFn (split m n x).2 := by
  rw [List.ofFn_add]
  rfl

theorem separate {x : (a : A) → Transcript (m a+n a)} (hm : Counts s m)
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Writes s (fun a => List.ofFn (split (m a) (n a) (x a)).1) ∧
    Writes s (fun a => List.ofFn (split (m a) (n a) (x a)).2) := by
  constructor
  · refine (hx.take hm).eq fun a => ?_
    rw [split_list (x a),List.take_left' List.length_ofFn]
  · refine (hx.drop hm).eq fun a => ?_
    rw [split_list (x a),List.drop_left' List.length_ofFn]

end NPOracle.TodaVote
