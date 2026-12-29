import Theoretical.Foundations.FiniteTestLoops.LoopSelect

/-! # Quantifiers over computed intervals -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem Quick.ex_lt {r : A × ℕ → Prop} (hn : Quick S n) (hr : Test (extend S) r) :
    Test S (fun a => ∃ i < n a, r (a,i)) := by
  apply (hn.sum hr.asNat).nz.ext
  intro a
  simp only [Ne,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),Finset.mem_range]
  push Not
  simp [marker]

theorem Quick.all_lt {r : A × ℕ → Prop} (hn : Quick S n) (hr : Test (extend S) r) :
    Test S (fun a => ∀ i < n a, r (a,i)) := by
  apply (hn.ex_lt hr.not).not.ext
  intro a
  simp

theorem Quick.ex_le {r : A × ℕ → Prop} (hn : Quick S n) (hr : Test (extend S) r) :
    Test S (fun a => ∃ i ≤ n a, r (a,i)) :=
  (hn.succ.ex_lt hr).ext (fun _ => by simp [Nat.lt_succ_iff])

theorem Quick.all_le {r : A × ℕ → Prop} (hn : Quick S n) (hr : Test (extend S) r) :
    Test S (fun a => ∀ i ≤ n a, r (a,i)) :=
  (hn.succ.all_lt hr).ext (fun _ => by simp [Nat.lt_succ_iff])

end BoundaryDomains.Bounded
