import Paper.Foundations.RealInput.RealOrder
import Theoretical.Foundations.Attained.PairGraph
import Theoretical.Foundations.Attained.PaddingValue
import Theoretical.Foundations.FiniteTest.EncodeOrder

/-! # Recursive enumeration of attained projective alternation thresholds -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem test_reaches (h : RealInput.Ordinary) :
    Computes Zero (fun p : Board × ℕ => reaches p.1 p.2) := by
  have hx : Run Zero (@Prod.fst Board ℕ) := Run.fst
  have hd : Run Zero (@Prod.snd Board ℕ) := Run.snd
  have hi := check_inhabited.comp hx
  have ht := cut_run.comp hx
  have hq := (RealInput.finite_order h).comp
    ((all_pairs_run.comp hx).pair (hd.pair ((Run.const 0).pair ht)))
  have he := ((Run.const 0).nlt hd).and (ht.qle (Run.const 0))
  refine ((hi.and hq).or (hi.not.and he)).ext ?_
  rintro ⟨a,d⟩
  change (inhabitedPairs a ∧ FiniteTest.query (allPairs a,d,0,cut a)) ∨
    (¬inhabitedPairs a ∧ 0 < d ∧ cut a ≤ 0) ↔ reaches a d
  rw [reaches_cut]
  by_cases ha : inhabitedPairs a
  · simp [ha,FiniteTest.query,Graph.S,pair_optimum ha]
  · simp [ha,no_pair_value ha]

theorem enumerable (h : RealInput.Ordinary) : Lists Zero attained :=
  ⟨_,test_reaches h,fun _ => Iff.rfl⟩

theorem bounded_decider (h : RealInput.Ordinary) {f : Board → ℕ} (hf : Run Zero f)
    (hb : ∀ a, attained a → ∃ d ≤ f a, reaches a d) : Computes Zero attained :=
  ((test_reaches h).ex_le hf).ext fun a =>
    ⟨fun ⟨d,_,hd⟩ => ⟨d,hd⟩,hb a⟩

end BoundaryDomains.Attained
