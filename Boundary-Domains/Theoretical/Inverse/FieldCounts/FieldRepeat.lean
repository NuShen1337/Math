import Theoretical.Inverse.Division.CycleTuple
import Theoretical.Inverse.Forms.CommonGram
import Theoretical.Inverse.Programs.ProgramPrice
import Statement.Inverse.GraphScore.LightData

/-! # Normalization of the strict rank cost under amplification -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Program Factor

variable [Fintype J]

theorem numerator_repeat (f : J → Expr V) (Y : Table V m) (k : ℕ) :
    numerator f 0 (fun v => amplify k (Y v)) = numerator f 0 Y * k := by
  simp only [numerator,amplified_eval,badCount_at_zero,Finset.sum_mul]
  simp only [← repeat_eq,repeat_rank]

theorem field_numerator (L : J → Row V) (f : J → Expr V)
    (h : ∀ j, ∀ Y : Table V (m*k), (L j).value Y = eval Y (f j))
    (hm : 0 < m) (hk : 0 < k) (F : Coeff) :
    ∃ Y : Table V (m*k), Feasible F Y ∧
      ((∑ j, ((L j).value Y).rank : ℕ) : ℝ)/(m*k:ℕ) = price F f m 0 := by
  obtain ⟨X,hx,he⟩ := price_attained F f m 0
  refine ⟨_,hx.amplify k,?_⟩
  rw [← he]
  have hn := numerator_repeat f X k
  simp only [numerator,badCount_at_zero] at hn
  simp only [h,numerator,badCount_at_zero,hn]
  push_cast
  field_simp

omit [Fintype J] in
theorem field_score {E : V → V → Prop} [Fintype V] {T : Table V (11*m)}
    {c Q : ℕ} (hp : Fits F E 0 T) (hm : 0 < m)
    (he : totalRank T + 11*c = Q*(11*m)) :
    (Q:ℝ) - optimum F E (11*m) 0 ≤ (c:ℝ)/m := by
  apply le_trans (sub_le_sub_left hp.le_optimum _)
  have ht : (totalRank T : ℝ) + 11 * (c : ℝ) = (Q:ℝ)*(11*m) := by
    exact_mod_cast he
  rw [score,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

end BoundaryDomains.Compiler
