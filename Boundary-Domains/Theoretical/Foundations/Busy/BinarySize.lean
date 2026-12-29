import Statement.Foundations.Busy.StepData
import Theoretical.Foundations.Oracle.OracleLoop
import Theoretical.Foundations.Oracle.OracleSearch

/-! # Binary lengths and finite program ranges -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem length_le {e k : ℕ} : length e ≤ k ↔ e < 2^k := by
  exact Nat.size_le

theorem length_run : Run Zero length := by
  have h : Computes Zero (fun p : ℕ × ℕ =>
      p.1 < 2^p.2 ∧ ∀ j < p.2, ¬p.1 < 2^j) :=
    (Run.fst.nlt ((Run.const 2).npow Run.snd)).and
      ((Run.fst.left.nlt ((Run.const 2).npow Run.snd)).not.all_lt Run.snd)
  refine Run.of_graph h ?_
  intro e k
  simp only [← length_le]
  exact ⟨fun ⟨h,h'⟩ => le_antisymm h (le_of_not_gt fun hn => h' _ hn le_rfl),
    fun he => ⟨he.le,fun _ hj => not_le_of_gt (hj.trans_eq he.symm)⟩⟩

theorem short_constant (c : ℕ) :
    ∀ k ≥ max 6 (c+1), length (Nat.pair c k) ≤ k := by
  intro k hk
  have h : k*k+k < 2^k := by
    have le : 6 ≤ k := le_of_max_le_left hk
    clear hk
    induction k,le using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith
  rw [length_le, Nat.pair,ite_eq_left (show c < k by omega)]
  omega

theorem elapsed_le_BB {e k : ℕ} (h : length e ≤ k) : elapsed e ≤ BB k := by
  exact le_trans (Finset.le_sup (f:=elapsed) (Finset.mem_range.mpr (length_le.mp h)))
    (le_max_right _ _)

theorem BB_bound {k u : ℕ} (hu : 1 ≤ u)
    (he : ∀ e, length e ≤ k → elapsed e ≤ u) : BB k ≤ u := by
  exact max_le hu (Finset.sup_le (fun e h => he _ (length_le.mpr (Finset.mem_range.mp h))))

theorem BB_mono : Monotone BB := by
  intro i j h
  exact BB_bound (le_max_left _ _) fun _ he => elapsed_le_BB (he.trans h)

end BoundaryDomains.Effective
