import Theoretical.Foundations.Attained.ClockRun

/-! # Producing all three masks uniformly from a numbered graph -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem patterns :
    ∃ p r b : Graph → ℕ, Run Zero p ∧ Run Zero r ∧ Run Zero b ∧
      ∀ T, Pattern T (p T) (r T) (b T) := by
  have ht : Run Zero (@Prod.fst Graph (ℕ × ℕ)) := Run.fst
  have hn := ht.order
  have hu : Run Zero (fun T : Graph => T.n) := Run.id.order
  have hq := length_run.comp hu
  have hi : Run Zero (fun p : Graph × ℕ × ℕ => p.2.1) := Run.snd.left
  have hj : Run Zero (fun p : Graph × ℕ × ℕ => p.2.2) := Run.snd.right
  obtain ⟨p,hp,hp'⟩ := produce_mask (r := fun T => forwardArc T.n) hq hq
    (forward_run hn hi hj)
  obtain ⟨r,hr,hr'⟩ := produce_mask (r := fun T => reverseArc T.n) hq hq
    (reverse_run hn hi hj)
  obtain ⟨b,hb,hb'⟩ := produce_mask (r := startBit) hu hq (start_run ht hi hj)
  exact ⟨p,r,b,hp,hr,hb,fun T => ⟨hp' T,hr' T,hb' T⟩⟩

end BoundaryDomains.Attained
