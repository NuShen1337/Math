import Theoretical.Machines.BitOracle.BitWriterIterate

namespace NPOracle.BitEmit

open SATQueryCertificate ThresholdEncoding TodaExistential.Timed

variable {A : Type} {s f g : A → List Bool} {n m : A → Nat}

theorem Writes.pair (hf : Writes s f) (hg : Writes s g) :
    Writes s (fun a => frame (f a) (g a)) := (hf.length.unary.append hf).append hg

/-- A variable-length state can grow between steps. Padding its frame to
a common capacity keeps the physical word at the same length throughout. -/
theorem Writes.boundedSteps (hn : Counts s n) (hm : Counts s m) (v : A → Nat → List Bool)
    (start : Writes s (fun a => v a 0))
    (step : ∀ (u : Rows n → List Bool), Writes u (fun z => s z.1) →
      Counts u (fun z => z.2.val) → Writes u (fun z => v z.1 z.2.val) →
      Writes u (fun z => v z.1 (z.2.val+1)))
    (bound : ∀ a i, i ≤ n a → (v a i).length ≤ m a) :
    Writes s (fun a => v a (n a)) := by
  let pad := fun a i => List.replicate (2 * (m a - (v a i).length)) true
  let data := fun a i => frame (v a i) (pad a i)
  have len (a i) (hi : i ≤ n a) : (data a i).length = 2*m a + 1 := by
    have := bound a i hi
    simp only [data,pad,frame,List.length_append,unary_length,List.length_replicate]
    omega
  have init : Writes s (fun a => data a 0) :=
    start.pair ((Counts.constant s 2).mul (hm.sub start.length))
  suffices Writes s (fun a => data a (n a)) from
    (read_frame (w := fun a => v a (n a)) (r := fun a => pad a (n a)) this).1
  refine Writes.countdown hn data init ?_ (fun a i hi => by rw [len _ _ hi,len _ _ (Nat.le_of_lt hi)])
  intro u src left old
  have state := (read_frame (s := u) (w := fun z => v z.1 z.2.val) (r := fun z => pad z.1 z.2.val) old).1
  have index : Counts u (fun z => z.2.val) :=
    (((hn.pull Sigma.fst src).sub left).sub (Counts.constant _ 1)).same
      fun z => by have := z.2.isLt; omega
  have result := step u src index state
  exact result.pair ((Counts.constant u 2).mul ((hm.pull Sigma.fst src).sub result.length))

/-- A table of self-delimiting rows. -/
def table (xs : List (List Bool)) := xs.flatMap (fun w => frame w [])

theorem table_cons (x : List Bool) (xs : List (List Bool)) :
    table (x :: xs) = frame x (table xs) := by
  simp [table,frame]

theorem Writes.lookupFrame {xs : A → List (List Bool)} (ht : Writes s (fun a => table (xs a)))
    (hn : Counts s n) (lt : ∀ a, n a < (xs a).length) :
    Writes s (fun a => (xs a)[n a]'(lt a)) := by
  let v := fun a i => table ((xs a).drop i)
  let head := fun z : Rows n => (xs z.1)[z.2.val]'(z.2.isLt.trans (lt z.1))
  have decomp (a i) (hi : i < (xs a).length) :
      v a i = frame ((xs a)[i]'hi) (v a (i+1)) := by
    unfold v
    rw [List.drop_eq_getElem_cons hi,table_cons]
  have step : Writes (fun z : Rows n => v z.1 z.2.val) (fun z => v z.1 (z.2.val+1)) := by
    have src := Writes.input (fun z : Rows n => v z.1 z.2.val)
    exact (read_frame (w := head) (r := fun z => v z.1 (z.2.val+1))
      (src.eq fun z => decomp _ _ (z.2.isLt.trans (lt z.1)))).2
  have h := Writes.iterate hn v (ht.eq (fun _ => by simp [v])) step (fun a i hi => by
    rw [decomp a i (hi.trans (lt a)), frame, List.length_append]; omega)
  exact (read_frame (w := fun a => (xs a)[n a]'(lt a)) (r := fun a => v a (n a+1))
    (h.eq fun a => decomp _ _ (lt a))).1

theorem Writes.lookupFn {k : A → Nat} {xs : ∀ a, Fin (k a) → List Bool}
    (ht : Writes s (fun a => table (List.ofFn (xs a))))
    (i : ∀ a, Fin (k a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => xs a (i a)) := by
  refine (ht.lookupFrame hi (by intro a; simp)).eq fun a => ?_
  rw [List.getElem_ofFn]

end NPOracle.BitEmit
