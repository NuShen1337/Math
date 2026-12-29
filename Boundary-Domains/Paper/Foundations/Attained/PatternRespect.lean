import Theoretical.Foundations.Attained.PatternOutput
import Theoretical.Foundations.Attained.PairTransport
import Paper.Foundations.Alternation.GraphEmbedding

/-! # The exact doubled value of the encoded signed instance -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {T : Graph} {p r b : ℕ}

theorem Pattern.projective (h : Pattern T p r b) (k d : ℕ) :
    Flips.projective .complex (signed (compiled T p r b k)) (response (compiled T p r b k)) d =
      2 * T.S d 0 := by
  let e : Slot T.n ≃o Fin (length T.n) :=
    { slotCode T.n with map_rel_iff' := (slot_mono T.n).le_iff_le }
  have ha : Aligned e (rules T.n) (signed (compiled T p r b k))
      (Flips.output T.G) (response (compiled T p r b k)) :=
    ⟨h.positive k,h.negative k,h.output k⟩
  have hv := (exact_embedding T.G).2.2.2.2.2.2.2.2 .complex d
  refine (ha.projective_eq .complex d).symm.trans ?_
  rw [Flips.projective,(endpoint_bits T.G).1,(endpoint_bits T.G).2,
    ite_eq_left rfl,add_zero]
  exact congrArg (fun v : ℝ => 2*v) hv

end BoundaryDomains.Attained
