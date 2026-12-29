import Paper.Foundations.Alternation.GraphEmbedding
import Theoretical.Foundations.Alternation.RowBound
import Theoretical.Foundations.Alternation.ReindexGame

/-! # From homomorphism witnesses to an attained alternation threshold -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable [Fintype V] [Fintype W]

theorem game_at_order (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) (hd : 0 < d) :
    (∃ P : Table (V × W) d, QuantumMap F G H P) ↔
    2 * (Fintype.card V:ℝ) ≤ projective F (rules (Fintype.card (V × W)))
      (fun x => (recognizer (labelGraph (game G H))).eval x) d := by
  let X := labelGraph (game G H)
  rw [game_threshold F G H hd, show (fun x => (recognizer (labelGraph (game G H))).eval x) =
    output X from funext (circuit_correct X)]
  have hs : optimum F (encoded X).Adj d 0 = optimum F X.Adj d 0 :=
    (exact_embedding X).2.2.2.2.2.2.2.2 F d
  change optimum F (conflict (rules _) (output X)).Adj d 0 = _ at hs
  rw [projective, (endpoint_bits X).1, (endpoint_bits X).2, ite_eq_left rfl,add_zero,
    mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
  refine iff_of_eq (congrArg (fun a : ℝ => (Fintype.card V:ℝ) ≤ a) ?_)
  refine (label_optimum F (game G H) d).symm.trans (hs.symm.trans ?_)
  congr 1

theorem game_threshold_reduction (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) :
    (∃ d : ℕ, 0 < d ∧ ∃ P : Table (V × W) d, QuantumMap F G H P) ↔
    ∃ d : ℕ, 0 < d ∧ 2 * (Fintype.card V:ℝ) ≤
      projective F (rules (Fintype.card (V × W)))
        (fun x => (recognizer (labelGraph (game G H))).eval x) d := by
  exact exists_congr fun _ => and_congr_right fun hd => game_at_order F G H hd

theorem game_value (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) (hd : 0 < d) :
    (∃ P : Table (V × W) d, QuantumMap F G H P) ↔
      optimum F (game G H).Adj d 0 = (Fintype.card V:ℝ) := by
  rw [game_threshold F G H hd]
  obtain ⟨P,hp,he⟩ := optimum_attained F (game G H).Adj d le_rfl
  have hcap : score P ≤ (Fintype.card V:ℝ) := by
    rw [score,div_le_iff₀ (by positivity)]
    exact_mod_cast game_cap hp
  exact ⟨fun h => le_antisymm (he.symm.le.trans hcap) h,fun h => h.ge⟩

end BoundaryDomains.Flips
