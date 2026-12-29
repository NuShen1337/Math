import Paper.Foundations.Safe.UniformBounds
import Statement.Foundations.Safe.SafeClass

/-! # Selecting a common safe index by strict semidecision -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem uniform_window (q : Computes Zero query) (hx : Run X jump) (ha : Measures X Graph.a) :
    ∃ j : ℕ → ℕ, Run X j ∧ ∀ n T, Graph.n T = n → T.B (dyadic (j n)) - T.a < 1/2 := by
  have hdiff := (measure_dyadic q hx).sub (ha.comp Run.fst)
  have ht := hdiff.lt (Measures.const (1/2:ℚ))
  have he : Lists X (fun p : (ℕ × ℕ) × ℕ =>
      (fromBits p.1.1 p.2).B (dyadic p.1.2) - (fromBits p.1.1 p.2).a < 1/2) := by
    apply (ht.comp ((Run.fst.left.fromBits Run.snd).pair Run.fst.right)).ext
    intro p
    push_cast
    rfl
  have hb : Run X (fun p : ℕ × ℕ => 2^(Nat.pair p.1 p.1)) :=
    (Run.const 2).npow (Run.fst.npair Run.fst)
  obtain ⟨j,hj,h⟩ := (he.all_lt hb).select
    (fun n => all_graphs_shrink n (by norm_num : (0:ℝ) < 1/2))
  refine ⟨j,hj,fun n T hn => ?_⟩
  subst n
  obtain ⟨m,hm,ht⟩ := T.numbered
  exact ht ▸ h T.n m hm

theorem Measures.safe {U : UnitGraph} (ha : Measures X Graph.a)
    (q : Computes Zero query) (hx : Run X jump) : Safe U X := by
  obtain ⟨j,hj,h⟩ := uniform_window q hx ha
  exact ⟨j,hj,fun n T hn _ => le_trans (h n T hn).le (by norm_num)⟩

end BoundaryDomains.Effective
