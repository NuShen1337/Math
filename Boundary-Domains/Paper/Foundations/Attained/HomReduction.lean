import Paper.Foundations.Attained.ClockReduction
import Theoretical.Foundations.Attained.GameCopies
import Theoretical.Foundations.Attained.GameIndices
import Theoretical.Foundations.Alternation.RowBound

/-! # The homomorphism reduction preserves attainment, including the empty question graph -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem game_comparison (X Y : Graph) (hd : 0 < d) :
    (∃ P : Table (Fin X.n × Fin Y.n) d, QuantumMap .complex X.G Y.G P) ↔
      ((2*X.n : ℕ):ℝ) ≤ 2 * (gameGraph X Y).S d 0 := by
  rw [game_threshold .complex X.G Y.G hd,game_order,Fintype.card_fin]
  push_cast
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).symm

theorem hom_reduction (Y : Graph) :
    ∃ f : Graph → Board, Run Zero f ∧
      (∀ X, ∃ p r b, Pattern (gameGraph X Y) p r b ∧
        f X = compiled (gameGraph X Y) p r b (2*X.n)) ∧
      ∀ X, maps Y X ↔ attained (f X) := by
  obtain ⟨g,hg,hp,he⟩ := build_clocks
  have h := hg.comp ((game_run Y).pair ((Run.const 2).nmul Run.id.order))
  refine ⟨_,h,fun X => hp _ _,fun X => exists_congr fun d => ?_⟩
  rw [he]
  exact and_congr_right fun hd => game_comparison X Y hd

theorem reduce_maps (Y : Graph) : ManyOne (maps Y) attained := by
  obtain ⟨f,hf,_,he⟩ := hom_reduction Y
  exact ⟨f,hf,he⟩

end BoundaryDomains.Attained
