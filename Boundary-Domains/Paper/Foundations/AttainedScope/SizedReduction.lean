import Theoretical.Foundations.AttainedScope.IntegerReduction
import Theoretical.Foundations.AttainedScope.MatrixBounds
import Paper.Foundations.Attained.HomReduction

/-! # Bounded signed descriptions and exact witnessing orders for every fixed target -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {T : Graph} {m n i j p r b d : ℕ}

theorem short_hom (Y : Graph) :
    ∃ f : Graph → Board × ℕ, Run Zero f ∧
      (∀ X, let T := gameGraph X Y
        let c := 2^((3*(X.n*Y.n)+2)^2)
        ∃ p r b, p < c ∧ r < c ∧ b < c ∧ Pattern T p r b ∧
          f X = (compiled T p r b (2*X.n),0)) ∧
      (∀ X d, integerReaches (f X) d ↔
        0 < d ∧ ∃ P : Table (Fin X.n × Fin Y.n) d, QuantumMap .complex X.G Y.G P) ∧
      ∀ X, maps Y X ↔ integerAttained (f X) := by
  obtain ⟨p,r,b,hp,hr,hb,hs⟩ := short_patterns
  let T (X : Graph) := gameGraph X Y
  let f (X : Graph) := compiled (T X) (p (T X)) (r (T X)) (b (T X)) (2*X.n)
  have ht := game_run Y
  have hq := length_run.comp ht.order
  have ha := (hp.comp ht).pair (hr.comp ht)
  have hg := (Run.const 0).pair ((Run.const 0).pair
    (ht.order.pair ((Run.const 0).pair (hb.comp ht))))
  have hf : Run Zero f :=
    hq.pair (ha.pair (hg.pair ((Run.const 2).nmul Run.id.order)))
  have he (X : Graph) (d : ℕ) : integerReaches (f X,0) d ↔
      0 < d ∧ ∃ P : Table (Fin X.n × Fin Y.n) d, QuantumMap .complex X.G Y.G P := by
    rw [natural_order]
    refine and_congr_right fun hd => ?_
    rw [(hs (T X)).1.projective]
    exact (game_comparison X Y hd).symm
  refine ⟨_,hf.pair (Run.const 0),fun X => ?_,he,fun X => ?_⟩
  · obtain ⟨hw,h₁,h₂,h₃⟩ := hs (T X)
    exact ⟨_,_,_,h₁,h₂,h₃,hw,rfl⟩
  · exact (exists_congr (he X)).symm

end BoundaryDomains.Attained
