import Theoretical.Machines.BitOracle.BitWriter

namespace NPOracle.BitEmit

variable {A : Type} {s : A → List Bool} {m n : A → Nat}

theorem Counts.bound (hm : Counts s m) : ∃ p : Polynomial Nat, ∀ a, m a ≤ p.eval (s a).length := by
  obtain ⟨G,hG⟩ := hm
  refine ⟨G.queryClock, fun a => ?_⟩
  have h := IndexedGenerator.output_length G (s a)
  simpa only [hG, List.length_replicate] using h

private theorem cut (n t : Nat) (ht : n ≤ t) (g : Nat → List Bool) :
    ((List.range t).flatMap fun i => if i < n then g i else []) =
    (List.range n).flatMap g := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    exact ite_eq_left (List.mem_range.mp hi)
  | succ j hj ih =>
    simp only [List.range_succ, List.flatMap_append, ih, List.flatMap_cons,
      ite_eq_right (Nat.not_lt.mpr hj), List.flatMap_nil, List.append_nil]

/-- The number of iterations may depend on the data. The outer loop
uses the output bound of the machine writing the counter. -/
theorem Writes.loop (hn : Counts s n) {f : A → Nat → List Bool}
    (hf : Writes (indexedWord s) (fun v => f v.1 v.2)) :
    Writes s (fun a => (List.range (n a)).flatMap (f a)) := by
  obtain ⟨p,hp⟩ := hn.bound
  have test := (Counts.index s).lt hn.liftIndex
  obtain ⟨G, hG⟩ := Writes.branch test hf (Writes.fixed _ [])
  refine (Writes.from_function (BitEmit.loop p (show Computes G.generate from ⟨G,rfl⟩)) s).eq fun a => ?_
  unfold indexed
  rw [← cut (n a) _ (hp a) (f a)]
  apply congrArg (fun k => (List.range (p.eval (s a).length)).flatMap k)
  funext i
  simpa only [indexedWord, decide_eq_true_eq] using hG (a,i)

private theorem repeat_ones (m n : Nat) :
    ((List.range m).flatMap fun _ => List.replicate n true) = List.replicate (m*n) true := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, ih, Nat.succ_mul]

theorem Counts.mul (hm : Counts s m) (hn : Counts s n) : Counts s (fun a => m a * n a) :=
  (Writes.loop hm (f := fun a _ => List.replicate (n a) true) hn.liftIndex).eq fun _ => repeat_ones _ _

private theorem quotient (x y : Nat) :
    ((List.range x).flatMap fun i => if 0 < y ∧ (i+1)*y ≤ x then [true] else []) =
    List.replicate (x/y) true := by
  have cond (i : Nat) : (0 < y ∧ (i+1)*y ≤ x) ↔ i < x/y := by
    by_cases h : 0 < y
    · rw [and_iff_right h, ← Nat.le_div_iff_mul_le h]
      rfl
    · simp [show y = 0 by omega]
  simp only [cond]
  rw [cut (x/y) x (Nat.div_le_self x y) (fun _ => [true])]
  simpa using repeat_ones (x/y) 1

theorem Counts.div (hm : Counts s m) (hn : Counts s n) : Counts s (fun a => m a / n a) := by
  have prod := ((Counts.index s).add (Counts.constant _ 1)).mul hn.liftIndex
  have pos := (Counts.constant s 0).lt hn
  have choose := Writes.branch pos.liftIndex
    (Writes.branch (prod.le hm.liftIndex) (Writes.fixed _ [true]) (Writes.fixed _ [])) (Writes.fixed _ [])
  refine (Writes.loop hm (f := fun a i => if 0 < n a ∧ (i+1)*n a ≤ m a then [true] else [])
    (choose.eq ?_)).eq fun _ => quotient _ _
  intro v
  simp only [decide_eq_true_eq, ite_and]

theorem Counts.mod (hm : Counts s m) (hn : Counts s n) : Counts s (fun a => m a % n a) :=
  (hm.sub (hn.mul (hm.div hn))).eq fun a => by
    have h := Nat.mod_add_div (m a) (n a)
    change List.replicate (m a - n a * (m a/n a)) true = List.replicate (m a % n a) true
    congr 1
    omega

end NPOracle.BitEmit
