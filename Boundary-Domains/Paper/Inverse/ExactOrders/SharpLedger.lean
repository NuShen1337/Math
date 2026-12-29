import Paper.Inverse.Continuity.SharpEndpoints
import Paper.Inverse.FieldList.FieldEnd

/-! # One sharp graph for all the orders and all the fields -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Factor Short
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {J V : Type} [Fintype J]

theorem sharp_joint_short (L : J → Row V) (f : J → Expr V)
    (h : ∀ j, ∀ {m : ℕ} (Y : Table V m), (L j).value Y = eval Y (f j)) :
    let Q := (quota L (2^240) : ℝ)
    ∃ H : SimpleGraph (Sharp L (2^240)),
      (∀ F d z, optimum F H.Adj d z = optimum F (sharpGraph L (2^240)) d z) ∧
      (∀ m, 0 < m → ∀ z, 0 ≤ z → z ≤ 1/2^102 →
        price .complex f m (2^107*z) ≤ Q - optimum .complex H.Adj (11*m) z ∧
        Q - optimum .complex H.Adj (11*m) z ≤ price .complex f m z) ∧
      ∀ F, (∀ m, 0 < m →
        price F f (m*copies F) 0 ≤ Q - optimum F H.Adj (11*m) 0 ∧
        Q - optimum F H.Adj (11*(m*copies F)) 0 ≤ price F f m 0) ∧
        Q - strict F H.Adj = best F f 0 := by
  obtain ⟨H,he⟩ := sharp_simple L (2^240)
  refine ⟨H,he,fun m hm z hz ht => ?_,fun F => ?_⟩
  · rw [he]
    exact sharp_comparison f (fun j => h j) hm hz ht
  · have hF (m) (hm : 0 < m) :
        price F f (m*copies F) 0 ≤ (quota L (2^240):ℝ) - optimum F H.Adj (11*m) 0 ∧
        (quota L (2^240):ℝ) - optimum F H.Adj (11*(m*copies F)) 0 ≤ price F f m 0 := by
      rw [he,he]
      exact sharp_field_comparison f (fun j => h j) hm
    exact ⟨hF,strict_of_comparisons _ _ f (copies_pos F) (copies_pos F)
      (fun m hm => (hF m hm).1) (fun m hm => (hF m hm).2)⟩

theorem sharp_joint_long (siegel : SiegelFourSquares) (f : J → Expr V) :
    ∃ L : Fin (rows f).length → Row (Wires f), ∃ H : SimpleGraph (Sharp L (2^240)),
      let Q := (quota L (2^240) : ℝ)
      let K := factor f * 2^107
      (∀ j, ∀ {m : ℕ} (Y : Table (Wires f) m), (L j).value Y = eval Y (shorten f j)) ∧
      (∀ F d z, optimum F H.Adj d z = optimum F (sharpGraph L (2^240)) d z) ∧
      (∀ m, 0 < m → ∀ z, 0 ≤ z → z ≤ 1/2^102 →
        price .complex (shorten f) m (2^107*z) ≤ Q - optimum .complex H.Adj (11*m) z ∧
        Q - optimum .complex H.Adj (11*m) z ≤ price .complex (shorten f) m z) ∧
      (∀ m, 0 < m → ∀ z, 0 ≤ z → z ≤ 1/2^102 →
        price .complex f m (K*z) ≤ Q - optimum .complex H.Adj (11*m) z ∧
        Q - optimum .complex H.Adj (11*m) z ≤ price .complex f m (z/K)) ∧
      (∀ F, (∀ m, 0 < m → price F f (m*copies F) 0 ≤ Q - optimum F H.Adj (11*m) 0) ∧
        (∀ m, 0 < m → Q - optimum F H.Adj (11*(m*multiplier F)) 0 ≤ price F f m 0) ∧
        Q - strict F H.Adj = best F f 0) ∧
      (∀ m, 0 < m → Q - optimum .complex H.Adj (11*m) 0 = price .complex f m 0) ∧
      Q - strict .complex H.Adj = best .complex f 0 ∧
      Q - soft .complex H.Adj = limiting .complex f ∧
      soft .complex H.Adj - strict .complex H.Adj = best .complex f 0 - limiting .complex f := by
  obtain ⟨L,h⟩ := short_rows f
  obtain ⟨H,he,hs,_⟩ := sharp_joint_short L (shorten f) h
  have hc (m : ℕ) (hm : 0 < m) (z : ℝ) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
      price .complex f m (factor f*2^107*z) ≤
        (quota L (2^240):ℝ) - optimum .complex H.Adj (11*m) z ∧
      (quota L (2^240):ℝ) - optimum .complex H.Adj (11*m) z ≤
        price .complex f m (z/(factor f*2^107)) := by
    rw [he]
    exact compile_complex f L (fun j => h j) hm hz ht
  exact ⟨L,H,h,he,hs,hc,strict_long siegel f L h H he,
    cost_endpoints (by decide) (zero_lt_one.trans_le (compiler_factor f))
      (by norm_num : (0:ℝ) < 1/2^102) hc⟩

end BoundaryDomains.Compiler
