import Theoretical.Machines.BitOracle.BitWriterLoop
import Theoretical.Machines.BitOracle.BitWriterIndexModel

namespace NPOracle.BitEmit

open ThresholdEncoding

variable {A B : Type} {s : A → List Bool} {t : B → List Bool} {n : A → Nat}

theorem Writes.pull {f : A → List Bool} (h : Writes s f) (u : B → A)
    (hu : Writes t (fun b => s (u b))) : Writes t (fun b => f (u b)) := hu.after (h.reindex u)

theorem Counts.pull {f : A → Nat} (h : Counts s f) (u : B → A)
    (hu : Writes t (fun b => s (u b))) : Counts t (fun b => f (u b)) :=
  Writes.pull h u hu

theorem Writes.row {f : A → List Bool} (h : Writes s f) (n : A → Nat) :
    Writes (rowInput s n) (fun v => f v.1) :=
  h.liftIndex.reindex (fun v : Rows n => (v.1,v.2.val))

theorem Counts.row {f : A → Nat} (h : Counts s f) (n : A → Nat) :
    Counts (rowInput s n) (fun v => f v.1) := Writes.row h n

theorem Counts.column (s : A → List Bool) (n : A → Nat) :
    Counts (rowInput s n) (fun v => v.2.val) :=
  (Counts.index s).reindex (fun v : Rows n => (v.1,v.2.val))

theorem Counts.same {f g : A → Nat} (h : Counts s f) (eq : ∀ a, f a = g a) : Counts s g :=
  funext eq ▸ h

theorem Tests.same {f g : A → Bool} (h : Tests s f) (eq : ∀ a, f a = g a) : Tests s g :=
  funext eq ▸ h

theorem Writes.rows (hn : Counts s n) (f : (a : A) → Fin (n a) → List Bool)
    (h : Writes (rowInput s n) (fun v => f v.1 v.2)) :
    Writes s (fun a => (List.finRange (n a)).flatMap (f a)) := by
  obtain ⟨G,hG⟩ := h
  have hw : Writes (indexedWord s) (fun v => G.generate (indexedWord s v)) := ⟨G, fun _ => rfl⟩
  refine (Writes.loop hn (f := fun a i => G.generate (unary i ++ s a)) hw).eq fun a => ?_
  rw [← map_range, List.flatMap_map]
  exact congrArg (fun k => (List.finRange (n a)).flatMap k) (funext fun i => hG ⟨a,i⟩)

theorem Counts.sum (hn : Counts s n) (f : (a : A) → Fin (n a) → Nat)
    (h : Counts (rowInput s n) (fun v => f v.1 v.2)) :
    Counts s (fun a => ∑ j, f a j) := by
  refine (Writes.rows hn (fun a i => List.replicate (f a i) true) h).eq fun a => ?_
  have add (xs : List (Fin (n a))) : (xs.flatMap (fun i => List.replicate (f a i) true)) =
      List.replicate ((xs.map (f a)).sum) true := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ih]
  rw [add, ← List.ofFn_eq_map, List.sum_ofFn]

theorem Writes.take {f : A → List Bool} (hf : Writes s f) (hn : Counts s n) :
    Writes s (fun a => (f a).take (n a)) := by
  refine (((hf.map reverse).drop (hf.length.sub hn)).map reverse).eq fun a => ?_
  rw [← List.reverse_take, List.reverse_reverse]

theorem Writes.ones {f : A → List Bool} (hf : Writes s f) :
    Counts s (fun a => (indexOnes.apply false (f a)).length) :=
  (hf.map (stream indexOnes false)).length

theorem Writes.decideCases {p : A → Prop} [∀ a, Decidable (p a)] {f : A → List Bool}
    (hp : Tests s (fun a => decide (p a)))
    (yes : Writes (fun a : Subtype p => s a.val) (fun a => f a.val))
    (no : Writes (fun a : {a // ¬p a} => s a.val) (fun a => f a.val)) :
    Writes s f := by
  obtain ⟨Y,hy⟩ := yes
  obtain ⟨N,hn⟩ := no
  have y : Writes s (fun a => Y.generate (s a)) := ⟨Y,fun _ => rfl⟩
  have z : Writes s (fun a => N.generate (s a)) := ⟨N,fun _ => rfl⟩
  refine (Writes.branch hp y z).eq fun a => ?_
  by_cases h : p a
  · simpa only [h, decide_true, ite_true] using hy ⟨a,h⟩
  · simpa only [h, decide_false, Bool.false_eq_true, ite_false] using hn ⟨a,h⟩

end NPOracle.BitEmit
