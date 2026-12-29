import Theoretical.Inverse.Matchings.MatchLift
import Theoretical.Inverse.Matchings.MatchScalar
import Theoretical.Inverse.Shared.SharedEval

/-! # The two residual groups vanish on the same rational tuple -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open Forms

theorem polynomial_rat (g : Polynomial ℚ) (q : ℚ) :
    Polynomial.aeval (q:ℝ) g = (Polynomial.aeval q g : ℚ) := by
  simpa using Polynomial.aeval_algebraMap_apply ℝ q g

theorem scalar_sign (a : IntervalTest) (ha : Isolates a x) {q : ℚ}
    (hl : x ≤ q) (hr : q ≤ a.hi) :
    0 ≤ Polynomial.aeval q a.poly ∧ Polynomial.aeval q a.poly ≤ 1 := by
  have h := ha.pos q hl (by exact_mod_cast hr)
  rw [polynomial_rat,Set.mem_Icc] at h
  exact_mod_cast h

theorem rational_sites (F : Coeff) (a : IntervalTest) (ha : Isolates a x)
    [NeZero n] {q : ℚ} (hl : x ≤ q) (hr : q ≤ a.hi) (h₀ : 2 ≤ q) (h₃ : q ≤ 3)
    (hi : ∃ k : ℤ, n*(q-2) = k) :
    ∃ X : Table SharedVar (8*n), Feasible F X ∧
      (numerator (shared a) 0 X : ℝ) = q * (↑(8*n) : ℝ) := by
  have hs : a.lo < q := by exact_mod_cast ha.inside.1.trans_le hl
  have hh : 0 < a.hi - a.lo := sub_pos.mpr (hs.trans_le hr)
  have hb := scalar_sign a ha hl hr
  obtain ⟨Y,hY,hp,hS⟩ := reflected_sites F hi (sub_nonneg.mpr h₀) (by linarith)
  rw [show 2+(q-2) = q by ring] at hS
  obtain ⟨V₀,hv,hv',he⟩ := rational_defect F
    (div_nonneg (sub_nonneg.mpr hs.le) hh.le)
    ((div_le_one hh).mpr (by linarith)) n
  obtain ⟨W,hw,hw',hf⟩ := rational_defect F hb.1 hb.2 n
  let X : Table SharedVar (8*n) := Sum.elim Y (fun b => if b then W else V₀)
  have hx : Feasible F X := by
    rintro (i|b)
    · exact hY i
    · cases b
      · exact ⟨hv,hv'⟩
      · exact ⟨hw,hw'⟩
  have hc : eval X (centralTest a) = (q:ℂ) • (1 : Square (8*n)) := by
    rw [central_value,show X (.inr false) = V₀ from rfl,he,smul_smul,← add_smul]
    congr 1
    exact_mod_cast (show a.lo + (a.hi-a.lo) * ((q-a.lo)/(a.hi-a.lo)) = q by
      field_simp; ring)
  have hg : eval X (plug a.poly (centralTest a)) = defect (X (.inr true)) := by
    have h' : eval X (centralTest a) = resolve 1 (fun _ => q) := by
      rw [hc,resolve_const]; simp
    rw [eval_plug _ _ _ _ _ h',resolve_const,polynomial_rat,show X (.inr true) = W from rfl,hf]
    simp
  refine ⟨X,hx,?_⟩
  have hsum : (∑ i : Fin 5, defect (X (.inl i))) = eval X (centralTest a) := hS.trans hc.symm
  rw [shared_charge,hg,hsum,sub_self,sub_self,rank_zero]
  simpa only [X,Sum.elim_inl,Nat.mul_zero,Nat.add_zero] using ranks_of_sites hp hS

end BoundaryDomains.Program
