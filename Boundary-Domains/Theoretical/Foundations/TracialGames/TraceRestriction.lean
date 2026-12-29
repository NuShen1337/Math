import Theoretical.Foundations.TracialGames.TracialBudget
import Theoretical.Foundations.TracialGames.TraceSelection
import Statement.Foundations.TaggedGames.RepeatedTests

/-! # Restricting projective measurements to a central block -/

noncomputable section
namespace BoundaryDomains.Effective

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

open Saturation

variable {m n d k : ℕ} {A : StarSubalgebra ℂ (Square d)} {G : Arena m n}

theorem finitePlay.extract {o : Bool} {t : ℝ} (h : finitePlay G o t) :
    ∃ k, 0 < k ∧ ∃ M : Strategy m n k, Measurement M ∧
      (o = true → ∀ x y, (∃ a b, G.bad x y a b = true) → ∀ i j, Commute (M x i) (M y j)) ∧
      G.loss M ≤ t := by
  obtain ⟨d,hd,B,τ,M,hm,hi,hc,hy,hl⟩ := h
  obtain ⟨P,hp,hk,hz,hb⟩ := τ.choose_projection ⟨rejection G M,hy⟩
  obtain ⟨U,hu,he⟩ := hp.basis
  have hs (x a) : U*Uᴴ*(M x a*U) = M x a*U := by
    have hu' : U*Uᴴ*U = U := by rw [Matrix.mul_assoc,hu,Matrix.mul_one]
    rw [he] at hu'
    have hc' : P*M x a = M x a*P := hz ⟨M x a,hi x a⟩
    rw [he,← Matrix.mul_assoc,hc',Matrix.mul_assoc,hu']
  refine ⟨P.rank,hk,fun x a => Uᴴ*M x a*U,compress_rows hm hu hs,?_,?_⟩
  · intro ho x y hr i j
    show Uᴴ*M x i*U * (Uᴴ*M y j*U) = Uᴴ*M y j*U * (Uᴴ*M x i*U)
    rw [preserves_product (hs y j),preserves_product (hs x i),(hc ho x y hr i j).eq]
  · rw [← rejection_trace,rejection_restrict hs,trace_mul_cycle,he,
      div_le_iff₀ (by exact_mod_cast hk : 0 < (P.rank:ℝ)),mul_comm t]
    exact hb.trans (mul_le_mul_of_nonneg_left hl (by positivity))

theorem finitePlay.mixture {t : ℝ} (h : finitePlay G true t) : mixedPlay G t := by
  obtain ⟨d,hd,M,hm,hc,hl⟩ := h.extract
  refine ⟨1,fun _ => d,fun _ => M,fun _ => 1,fun _ => hd,fun _ => hm,
    fun _ => hc rfl,fun _ => zero_le_one,by simp,?_⟩
  simpa using hl

end BoundaryDomains.Effective
