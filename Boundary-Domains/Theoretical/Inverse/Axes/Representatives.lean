import Statement.Inverse.Compiler.OccurrenceData
import Theoretical.Foundations.Tables.Edge

/-! # One simultaneous choice of representatives across all equations -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}

variable {E : V → V → Prop} {f : W → V}

theorem largest_copy (f : W → V) (T : Table W d) (v : V) :
    ∃ P ∈ byName f T v, ∀ w, f w = v → (T w).rank ≤ P.rank := by
  let R (n : ℕ) := ∃ P ∈ byName f T v, P.rank = n
  have hz : R 0 := ⟨0,Or.inl rfl,rank_zero⟩
  obtain ⟨P,hp,he⟩ := Nat.findGreatest_spec (Nat.zero_le d) hz
  refine ⟨P,hp,fun w hw => ?_⟩
  rw [he]
  exact Nat.le_findGreatest (by simpa using (T w).rank_le_card_width)
    (show R (T w).rank from ⟨T w,Or.inr ⟨w,hw,rfl⟩,rfl⟩)

theorem copy_fits {P : Table V d} (h : Fits F E z P) (f : W → V) :
    Fits F (byOccurrence E f) z (P ∘ f) := by
  exact ⟨fun _ => h.proj _,fun _ => h.coeff _,fun _ _ he => h.edge _ _ he⟩

theorem representative_fits {T : Table W d} {P : Table V d} (hz : 0 ≤ z)
    (h : Fits F (byOccurrence E f) z T) (hp : ∀ v, P v ∈ byName f T v) :
    Fits F E z P := by
  constructor
  · intro v
    rcases hp v with he|⟨w,-,he⟩
    · rw [he]
      exact projection_zero d
    · rw [← he]
      exact h.proj w
  · intro v i j
    rcases hp v with he|⟨w,-,he⟩
    · rw [he]
      exact F.zero
    · rw [← he]
      exact h.coeff w i j
  · intro v u he
    rcases hp v with e|⟨w,rfl,e⟩
    · simpa [e] using hz
    rcases hp u with b|⟨a,rfl,b⟩
    · simpa [b] using hz
    rw [← e,← b]
    exact h.edge w a he

variable [Fintype W]

theorem representatives {T : Table W d} (hz : 0 ≤ z) (h : Fits F (byOccurrence E f) z T) :
    ∃ P : Table V d, Fits F E z P ∧ (∀ w, (T w).rank ≤ (P (f w)).rank) ∧
      score T ≤ score (P ∘ f) := by
  choose P hp he using largest_copy f T
  have ht (w) := he (f w) w rfl
  refine ⟨P,representative_fits hz h hp,ht,?_⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.sum_le_sum fun w _ => ht w))
    (Nat.cast_nonneg _)

theorem weighted_optimum (F : Coeff) (E : V → V → Prop) (f : W → V) (d : ℕ) (hz : 0 ≤ z) :
    ∃ P : Table V d, Fits F E z P ∧ score (P ∘ f) = optimum F (byOccurrence E f) d z := by
  obtain ⟨T,ht,he⟩ := optimum_attained F (byOccurrence E f) d hz
  obtain ⟨P,hp,-,hs⟩ := representatives hz ht
  exact ⟨P,hp,le_antisymm (copy_fits hp f).le_optimum (he.symm.le.trans hs)⟩

end BoundaryDomains.Compiler
