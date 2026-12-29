import Statement.Foundations.FiniteTestLoops.WordCascade
import Theoretical.Foundations.FiniteTestLoops.WordPair

/-! # Locating the block that contains an output bit -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem block_tail (n : ℕ) (b : ℕ → List Bool) :
    blocks (n+1) b = blocks n b ++ b n := by
  unfold blocks
  rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append]
  simp

theorem block_size (n : ℕ) (b : ℕ → List Bool) :
    (blocks n b).length = ∑ i ∈ Finset.range n, (b i).length := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [block_tail,List.length_append,ih,Finset.sum_range_succ]

theorem block_hit (n j : ℕ) (b : ℕ → List Bool) :
    (blocks n b)[j]? = some true ↔
      ∃ i < n, (blocks i b).length ≤ j ∧ (b i)[j-(blocks i b).length]? = some true := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [block_tail,append_bit,ih]
    constructor
    · rintro (⟨i,hi,he⟩ | he)
      · exact ⟨i,hi.trans (Nat.lt_succ_self _),he⟩
      · exact ⟨n,Nat.lt_succ_self _,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact Or.inl ⟨i,h,he⟩
      · exact Or.inr he

end BoundaryDomains.Bounded
