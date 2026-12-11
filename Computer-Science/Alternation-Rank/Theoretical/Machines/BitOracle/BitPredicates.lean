import Theoretical.Machines.BitOracle.BitWriterIndex

namespace NPOracle.BitEmit

variable {A : Type} {s : A → List Bool} {m n : A → Nat} {p q : A → Bool}

theorem Tests.fixed (s : A → List Bool) (b : Bool) : Tests s (fun _ => b) :=
  Writes.fixed s [b]

theorem Tests.cond (hp : Tests s p) (hq : Tests s q) {r : A → Bool} (hr : Tests s r) :
    Tests s (fun a => if p a then q a else r a) :=
  (Writes.branch hp hq hr).eq fun a => by cases e : p a <;> simp [e]

theorem Tests.and (hp : Tests s p) (hq : Tests s q) : Tests s (fun a => p a && q a) :=
  (hp.cond hq (Tests.fixed _ false)).same fun a => by cases p a <;> rfl

theorem Tests.or (hp : Tests s p) (hq : Tests s q) : Tests s (fun a => p a || q a) :=
  (hp.cond (Tests.fixed _ true) hq).same fun a => by cases p a <;> rfl

theorem Tests.xor (hp : Tests s p) (hq : Tests s q) : Tests s (fun a => Bool.xor (p a) (q a)) :=
  (hp.cond hq.not hq).same fun a => by cases p a <;> cases q a <;> rfl

theorem Tests.weight (hp : Tests s p) (hm : Counts s m) :
    Counts s (fun a => if p a then m a else 0) :=
  (Writes.branch hp hm (Writes.fixed _ [])).eq fun a => by cases e : p a <;> simp [e]

theorem Counts.equal (hm : Counts s m) (hn : Counts s n) :
    Tests s (fun a => decide (m a = n a)) := by
  refine ((hm.le hn).and (hn.le hm)).same fun a => Bool.eq_iff_iff.mpr ?_
  simp [le_antisymm_iff]

theorem Counts.filter (hn : Counts s n) (test : ∀ a, Fin (n a) → Bool)
    (ht : Tests (rowInput s n) (fun v => test v.1 v.2)) :
    Counts s (fun a => ∑ i : Fin (n a), if test a i then 1 else 0) :=
  Counts.sum hn (fun a i => if test a i then 1 else 0) (ht.weight (Counts.constant _ 1))

theorem Tests.every (hn : Counts s n) (test : ∀ a, Fin (n a) → Bool)
    (ht : Tests (rowInput s n) (fun v => test v.1 v.2)) :
    Tests s (fun a => decide (∀ i, test a i = true)) := by
  let bad := hn.filter (fun a i => !test a i) ht.not
  refine (bad.equal (Counts.constant _ 0)).same fun a => Bool.eq_iff_iff.mpr ?_
  simp

theorem Tests.some (hn : Counts s n) (test : ∀ a, Fin (n a) → Bool)
    (ht : Tests (rowInput s n) (fun v => test v.1 v.2)) :
    Tests s (fun a => decide (∃ i, test a i = true)) := by
  refine (Tests.every hn (fun a i => !test a i) ht.not).not.same fun a => Bool.eq_iff_iff.mpr ?_
  simp

end NPOracle.BitEmit
