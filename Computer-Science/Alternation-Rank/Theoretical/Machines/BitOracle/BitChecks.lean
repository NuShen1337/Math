import Theoretical.Rank.RankProgramModel
import Theoretical.Machines.BitOracle.BitBlockRows

namespace NPOracle.BitEmit

variable {A X : Type} {s : A → List Bool} {t : X → List Bool} {p q : A → Prop}
  {m n : A → Nat} {b c : A → Bool}

theorem Tests.check (h : Tests s b) (e : ∀ a, b a = true ↔ p a) : Checks s p := by
  classical
  unfold Checks
  exact h.same fun a => Bool.eq_iff_iff.mpr ((e a).trans decide_eq_true_iff.symm)

theorem Tests.isTrue (h : Tests s b) : Checks s (fun a => b a = true) :=
  h.check fun _ => Iff.rfl

theorem Tests.differs (h : Tests s b) (g : Tests s c) : Checks s (fun a => b a ≠ c a) :=
  (h.beq g).not.check fun _ => by simp

theorem Checks.congr (h : Checks s p) (eq : ∀ a, p a ↔ q a) : Checks s q := funext
  (fun a => propext (eq a)) ▸ h

theorem Checks.and (h : Checks s p) (g : Checks s q) : Checks s (fun a => p a ∧ q a) := by
  unfold Checks at h g
  exact (h.and g).check fun _ => by simp

theorem Checks.imp (h : Checks s p) (g : Checks s q) : Checks s (fun a => p a → q a) := by
  unfold Checks at h g
  exact (h.not.or g).check fun _ => by simp [imp_iff_not_or]

theorem Counts.check_lt (h : Counts s m) (g : Counts s n) : Checks s (fun a => m a < n a) :=
  (h.lt g).check fun _ => decide_eq_true_iff

theorem Checks.all (hn : Counts s n) (p : ∀ a, Fin (n a) → Prop)
    (hp : Checks (rowInput s n) (fun z => p z.1 z.2)) :
    Checks s (fun a => ∀ i, p a i) := by
  classical
  unfold Checks at hp
  exact (Tests.every hn (fun a i => decide (p a i)) hp).check fun _ => by simp

theorem Writes.history {v : ∀ a, Transcript (n a)}
    (hv : Writes s (fun a => List.ofFn (v a)))
    (i : ∀ a, Fin (n a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => List.ofFn (NPOracle.history (v a) (i a))) := by
  refine (hv.take hi).eq fun a => ?_
  apply List.ext_getElem
  · simp
  · intro j hx hy
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    rfl

end NPOracle.BitEmit
