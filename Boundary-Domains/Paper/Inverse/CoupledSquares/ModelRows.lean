import Paper.Inverse.CoupledSquares.InputSquare
import Paper.Inverse.CoupledSquares.ScoreRows
import Theoretical.Foundations.Reader.ReaderSign
import Theoretical.Foundations.Reader.ReaderBlock
import Theoretical.Foundations.Reader.CliqueRank
import Theoretical.Foundations.Tables.Amplification

/-! # An exact packing from the signed permutation representation -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

variable {X : Generators r d} {T : Family r d}

theorem fits_draw (hx : ∀ i, Symmetry 1 (X i)) (h : ∀ i, FixedAt partner X i)
    (hf : ∀ i, Entries F (X i)) (hz : 0 ≤ z) :
    Fits F (graph r).Adj z (joinRows (draw X)) := by
  have hr := draw_res hx h
  refine ⟨fun v => (hr v.1).proj v.2,fun v => draw_entries hf v.1 v.2,?_⟩
  rintro ⟨q,a⟩ ⟨p,b⟩ ⟨hne,he|⟨v,c,e,s,t,u,hxv,hyv,ha,hb⟩⟩
  · change q = p at he
    subst p
    have hn : a ≠ b := fun hab => hne (by rw [hab])
    change ‖draw X q a * draw X q b‖ ≤ z
    rwa [(hr q).orth a b hn,norm_zero]
  change a = _ at ha
  change b = _ at hb
  have he := (draw_agrees hx h hxv).trans (draw_agrees hx h hyv).symm
  have hl := link_of_sign (hr q) (hr p) he s t u
  change ‖draw X q a * draw X p b‖ ≤ z
  rwa [ha,hb,hl,norm_zero]

theorem complete_score (h : ∀ q, Resolution 1 (T q)) (hd : 0 < d) :
    score (joinRows T) = quota r := by
  have hh (q) : totalRank (splitRows (joinRows T) q) = d := by
    have hc : Clique (T q) := ⟨(h q).proj,(h q).orth⟩
    exact hc.full_iff.mpr ((sum_answers _).trans (h q).full)
  rw [score,sum_rows]
  simp only [hh,sum_const,card_univ,smul_eq_mul,count_contexts,Nat.cast_mul]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem model (F : Coeff) (r : ℕ) (hz : 0 ≤ z) :
    Reaches F (graph r).Adj z (quota r) (4^r) := by
  rw [← square_dimension r]
  have hd : 0 < size (Fin r × Bool) := by rw [square_dimension]; positivity
  have hf := fits_draw (r := r) generators_sign generators_exact (generators_entries F) hz
  exact ⟨hd,_,hf,le_of_eq (complete_score (draw_res generators_sign generators_exact) hd).symm⟩

theorem sufficient_order (F : Coeff) (hd : 0 < d) (hz : 0 ≤ z) (he : 4^r ∣ d) :
    Reaches F (graph r).Adj z (quota r) d :=
  (model F r hz).multiple hd he

end BoundaryDomains.Coupled
