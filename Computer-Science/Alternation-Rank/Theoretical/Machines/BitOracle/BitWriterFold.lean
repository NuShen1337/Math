import Theoretical.Machines.BitOracle.BitWriterIterate

namespace NPOracle.BitEmit

variable {A : Type} {s : A → List Bool} {n : A → Nat} {V : A → Type}

/-- Compile a right fold on a variable number of rows with a fixed-width
accumulator. No algebraic properties of the operation are required. -/
theorem Writes.foldRight (hn : Counts s n) (enc : ∀ a, V a → List Bool)
    (width : ∀ a x y, (enc a x).length = (enc a y).length)
    (op : ∀ a, V a → V a → V a) (seed : ∀ a, V a) (f : ∀ a, Fin (n a) → V a)
    (init : Writes s (fun a => enc a (seed a)))
    (read : Writes (rowInput s n) (fun z => enc z.1 (f z.1 z.2)))
    (combine : ∀ (u : Rows n → List Bool) (x y : ∀ z : Rows n, V z.1),
      Writes u (fun z => s z.1) → Writes u (fun z => enc z.1 (x z)) →
      Writes u (fun z => enc z.1 (y z)) → Writes u (fun z => enc z.1 (op z.1 (x z) (y z)))) :
    Writes s (fun a => enc a ((List.ofFn (f a)).foldr (op a) (seed a))) := by
  let acc := fun a i => ((List.ofFn (f a)).drop (n a - i)).foldr (op a) (seed a)
  let v := fun a i => enc a (acc a i)
  have base : Writes s (fun a => v a 0) := by
    refine init.eq fun a => ?_
    simp [v,acc,List.drop_eq_nil_of_le]
  have len : ∀ a i, i < n a → (v a (i+1)).length ≤ (v a i).length :=
    fun a _ _ => (width a _ _).le
  suffices Writes s (fun a => v a (n a)) from this.eq fun a => by simp [v,acc]
  refine Writes.countdown hn v base ?_ len
  intro u src j old
  let idx := fun z : Rows n => (⟨n z.1 - (z.2.val+1),by have := z.2.isLt; omega⟩ : Fin (n z.1))
  have entry := read.pull (fun z : Rows n => ⟨z.1,idx z⟩) (j.unary.append src)
  refine (combine u (fun z => f z.1 (idx z)) (fun z => acc z.1 z.2.val) src entry old).eq fun z => ?_
  have lt : n z.1 - (z.2.val+1) < (List.ofFn (f z.1)).length := by
    rw [List.length_ofFn]
    exact (idx z).isLt
  have eq : n z.1 - (z.2.val+1) + 1 = n z.1 - z.2.val := by have := z.2.isLt; omega
  unfold v acc
  rw [List.drop_eq_getElem_cons lt, List.foldr_cons, eq, List.getElem_ofFn]

end NPOracle.BitEmit
