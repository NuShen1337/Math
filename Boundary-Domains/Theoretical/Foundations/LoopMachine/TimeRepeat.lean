import Theoretical.Foundations.LoopMachine.RunBounds

/-! # Summing the guard and body costs of a bounded loop -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

open Polynomial

theorem run_suffix (i n b : ℕ) (c : Command) (v : ℕ → Store)
    (last : v n i = []) (active : ∀ j < n, v j i ≠ [])
    (step : ∀ j < n, ∃ k, k ≤ b ∧ Runs c (v j) (v (j+1)) k)
    (r j : ℕ) (h : j+r=n) :
    ∃ k, k ≤ r*(1+b)+1 ∧ Runs (.loop i c) (v j) (v n) k := by
  induction r generalizing j with
  | zero =>
    rw [Nat.add_zero] at h
    subst j
    exact ⟨1,by simp,.done last⟩
  | succ r ih =>
    have hj : j < n := by omega
    obtain ⟨k,hk,hc⟩ := step j hj
    obtain ⟨l,hl,ht⟩ := ih (j+1) (by omega)
    refine ⟨_,?_,.next (active j hj) hc ht⟩
    rw [Nat.succ_mul]
    omega

theorem Can.repeat_until {A : Type} {m n : A → ℕ} (i : ℕ) (v : A → ℕ → Store)
    (hn : Small m n) (last : ∀ x, v x (n x) i = [])
    (active : ∀ x j, j < n x → v x j i ≠ [])
    (step : Can (fun y : Σ x, Fin (n x) => m y.1)
      (fun y => v y.1 y.2.val) (fun y => v y.1 (y.2.val+1))) :
    Can m (fun x => v x 0) (fun x => v x (n x)) := by
  obtain ⟨c,p,hp⟩ := step
  have hb : Small m (fun x => n x*(1+p.eval (m x))+1) :=
    (hn.mul ((Small.const 1).add ⟨p,fun _ => le_rfl⟩)).add (Small.const 1)
  apply Can.of_bound (.loop i c) hb
  intro x
  exact run_suffix i (n x) (p.eval (m x)) c (v x) (last x) (active x)
    (fun j hj => hp ⟨x,j,hj⟩) _ 0 (zero_add _)

end BoundaryDomains.Bounded.Stack
