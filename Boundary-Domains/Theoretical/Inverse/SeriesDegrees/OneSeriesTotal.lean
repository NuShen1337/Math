import Theoretical.Inverse.SeriesDegrees.ReadDifference
import Theoretical.Foundations.Tables.Endpoints
import Theoretical.Foundations.Clipping.IndependentValues

/-! # Strict and soft graph readings lie between zero and the vertex count -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem strict_range (G : Graph) : 0 ≤ G.A ∧ G.A ≤ G.n := by
  refine ⟨?_,?_⟩
  · obtain ⟨P,hp,he⟩ := optimum_attained .complex G.G.Adj 1 (le_refl (0:ℝ))
    exact (score_nonneg P).trans (hp.le_envelope Nat.one_pos)
  · simpa only [Graph.A,Fintype.card_fin] using Clip.strict_size .complex G.G

theorem soft_range (G : Graph) : 0 ≤ G.a ∧ G.a ≤ G.n := by
  refine ⟨(strict_range G).1.trans (strict_le_soft _ _),?_⟩
  apply (soft_le_envelope _ _ zero_lt_one).trans
  exact envelope_le zero_le_one fun _ _ P _ => by simpa using score_le P

end BoundaryDomains.Effective
