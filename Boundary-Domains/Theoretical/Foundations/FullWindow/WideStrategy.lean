import Theoretical.Foundations.FullWindow.WideCross
import Theoretical.Foundations.FullWindow.WideDiagonal

/-! # The same loss estimate for every positive order -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

theorem retained_strategy (h : Fits F G.graph.Adj z L) (hd : 0 < d) (hz : 0 ≤ z)
    (hb : 0 < b) (ht : ((b:ℝ)-1)*z < 1)
    (hn : ∀ x, (s x).Nonempty) (hs : ∀ x, (s x).card ≤ b)
    (ho : ∀ x a, a ∉ s x → answers L x a = 0) :
    ∃ M : Strategy m n d, Measurement M ∧ (∀ x a, a ∉ s x → M x a = 0) ∧
      G.loss M ≤ ((m+1:ℕ):ℝ)-score L + (b:ℝ)^2*(4*b-3)^2*z^2 := by
  obtain ⟨N,hr,he,hN⟩ := repair_rows h hz hb ht hs ho
  obtain ⟨M,K,hf,hM⟩ := fill_survivors hr.row hn hN
  refine ⟨M,hf.output,hM,G.average_le ?_⟩
  intro x y hw
  have hc : (∑ a, ∑ c, G.cost M x y a c) ≤ missing L + (b:ℝ)^2*(4*b-3)^2*z^2*d := by
    by_cases hxy : x = y
    · subst y
      exact wide_diagonal h hr hf hs hN hM he hz hb hw
    · exact wide_cross h hr hf hs hN he hxy hw
  rw [Arena.lossAt,score,div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  refine hc.trans_eq ?_
  rw [missing,add_mul,sub_mul,div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]

theorem table_strategy_full (h : Fits F G.graph.Adj z L) (hd : 0 < d) (hz : 0 ≤ z)
    (ht : ((n:ℝ)-1)*z < 1) :
    ∃ M : Strategy m n d, Measurement M ∧
      G.loss M ≤ ((m+1:ℕ):ℝ)-score L + (n:ℝ)^2*(4*n-3)^2*z^2 := by
  have hn (x : Fin m) : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,G.answers⟩,mem_univ _⟩
  obtain ⟨M,hm,_,hl⟩ := retained_strategy (s := fun _ => univ) h hd hz G.answers ht hn
    (fun _ => by simp) (by simp)
  exact ⟨M,hm,hl⟩

end BoundaryDomains.Saturation
