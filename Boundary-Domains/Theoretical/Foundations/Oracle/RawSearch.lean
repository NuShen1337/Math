import Theoretical.Foundations.Oracle.BasicRun

/-! # Minimization of a total decidable relation -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Raw.first {u v : ℕ → ℕ} (hu : Raw X u)
    (huv : ∀ a, u (Nat.pair a (v a)) = 0)
    (hmin : ∀ a n, n < v a → u (Nat.pair a n) ≠ 0) : Raw X v := by
  refine (Nat.RecursiveIn.rfind hu).of_eq_tot (fun a => Nat.mem_rfind.mpr ⟨?_,?_⟩)
  · simp [huv]
  · intro n hn
    simp [hmin a n hn]

theorem Computes.first {r : A × ℕ → Prop}
    (hr : Computes X r) (h : ∀ a, ∃ n : ℕ, r (a,n)) :
    Run X (fun a => Nat.find (h a)) := by
  obtain ⟨u,hu,su⟩ := hr
  have hu' (i n : ℕ) : u (Nat.pair i n) = 0 ↔ r (read i,n) := by
    have hpair : (read (Nat.pair i n) : A × ℕ) = (read i,n) := by
      change (read (Nat.pair i n).unpair.1,(Nat.pair i n).unpair.2) = _
      rw [Nat.unpair_pair]
    have eq : u (Nat.pair i n) = flag r (read (Nat.pair i n)) := su _
    rw [eq, hpair]
    simp [flag]
  refine ⟨(fun i => Nat.find (h (read i))), hu.first ?_ ?_, fun _ => rfl⟩
  · intro a
    exact (hu' _ _).mpr (Nat.find_spec (h (read a)))
  · intro a n hn e
    exact Nat.find_min (h (read a)) hn ((hu' _ _).mp e)

end BoundaryDomains.Effective
