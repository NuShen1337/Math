import Theoretical.Foundations.Attained.PatternRun
import Paper.Foundations.Attained.PatternRespect

/-! # An effective reduction using the clock construction at each order -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem build_clocks :
    ∃ f : Graph × ℕ → Board, Run Zero f ∧
      (∀ T k, ∃ p r b, Pattern T p r b ∧ f (T,k) = compiled T p r b k) ∧
      ∀ T k d, reaches (f (T,k)) d ↔ 0 < d ∧ (k:ℝ) ≤ 2 * T.S d 0 := by
  obtain ⟨p,r,b,hp,hr,hb,hm⟩ := patterns
  have ht : Run Zero (@Prod.fst Graph ℕ) := Run.fst
  have hq := length_run.comp ht.order
  have ha := (hp.comp ht).pair (hr.comp ht)
  have hg := (Run.const 0).pair ((Run.const 0).pair
    (ht.order.pair ((Run.const 0).pair (hb.comp ht))))
  refine ⟨fun a => compiled a.1 (p a.1) (r a.1) (b a.1) a.2,
    hq.pair (ha.pair (hg.pair Run.snd)),fun T _ => ⟨_,_,_,hm T,rfl⟩,
    fun T k d => ?_⟩
  exact and_congr_right fun _ => by rw [(hm T).projective]; rfl

end BoundaryDomains.Attained
