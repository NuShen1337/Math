import Theoretical.Inverse.KnownAmount.JoinLabel
import Paper.Inverse.NumberedMinimum.ConstantQuota
import Paper.Inverse.EffectiveProgram.DegreeCompiler
import Paper.Inverse.CostSwitching.ComplementaryProgram
import Paper.Inverse.EffectiveProgram.IndependentInput

/-! # One computed branch cap works at each rational order -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Program Joint Counter Discount Effective
open scoped Classical

theorem Input.pair_values (siegel : Factor.SiegelFourSquares) (A : Input)
    {u : ℝ} (hu : ∀ F, best F A.expr 0 = u) (h₂ : 2 ≤ u) (h₃ : u < 3) (r : ℕ) :
    let Z := A.pairOutput r
    Z.1.G.Connected ∧ Z.1.G.IsRegularOfDegree 3 ∧ r ≤ Z.1.G.girth ∧
      (∀ d : ℕ, 0 < d → optimum .rational Z.1.G.Adj d 0 = Z.2) ∧
      strict .complex Z.1.G.Adj = Z.2+4-u ∧ soft .complex Z.1.G.Adj = Z.2+4 := by
  let B := fromExpr (ones 4)
  let L : Clock.Curve := ⟨2,1,one_pos,by decide⟩
  have hb (F : Coeff) : best F B.expr 0 = 4 := by
    change best F (ones 4) 0 = 4
    rw [(ones_value F _).1]
    norm_num
  obtain ⟨_,_,hB⟩ := (B.arithmetic.build_spec siegel).1
  obtain ⟨_,_,hA⟩ := (A.limiting.build_spec siegel).1
  have hx := (B.arithmetic_layer L hb hB).add (A.limiting_layer L hu hA)
  simp only [zero_add,add_zero] at hx
  obtain ⟨hr,hc,ht⟩ := complementary_branch hx h₂ h₃
  let m := B.arithmetic.quota+A.limiting.quota-4
  let D := B.arithmetic.diagram.onBranch A.limiting.diagram m
  obtain ⟨hc',hd,hg,⟨_,_,hf⟩,hw⟩ := D.cubic_spec r
  obtain ⟨ha,hb'⟩ := Compiler.same_endpoints
    (branch_value B.arithmetic.diagram A.limiting.diagram m .complex)
  change (D.cubic r).1.G.Connected ∧ (D.cubic r).1.G.IsRegularOfDegree 3 ∧
    r ≤ (D.cubic r).1.G.girth ∧
    (∀ d : ℕ, 0 < d → optimum .rational (D.cubic r).1.G.Adj d 0 = ↑(m+(D.cubic r).2)) ∧
    strict .complex (D.cubic r).1.G.Adj = ↑(m+(D.cubic r).2)+4-u ∧
    soft .complex (D.cubic r).1.G.Adj = ↑(m+(D.cubic r).2)+4
  refine ⟨hc',hd,hg,?_,?_,?_⟩
  · intro d hd'
    have hv : optimum .rational D.G.Adj d 0 = m :=
      (branch_value _ _ _ _ _ _).trans (hr d hd')
    rw [hw _ _ hd',hv,Nat.cast_add,add_comm]
  · have hv : strict .complex D.G.Adj = m+4-u := ha.trans hc
    rw [hf.strict_eq,hv,Nat.cast_add]
    ring
  · have hv : soft .complex D.G.Adj = m+4 := hb'.trans ht
    rw [hf.soft_eq,hv,Nat.cast_add]
    ring

end BoundaryDomains.CodeGraph
