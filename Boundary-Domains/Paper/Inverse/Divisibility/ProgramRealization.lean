import Paper.Inverse.Divisibility.OrderDivides
import Statement.Inverse.Realization.OrderData

/-! # One graph realizes the strict prices and the exact set of full orders up to rescaling -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Factor Short
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable [Fintype J]

theorem program_realization (siegel : SiegelFourSquares) (f : J → Expr V) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (q : ℕ) (K ρ : ℝ),
      Compiled f G q K ρ := by
  obtain ⟨p,hp⟩ := short_rows f
  obtain ⟨G,he⟩ := sharp_simple p (2^240)
  have hs := strict_long siegel f p hp G he
  refine ⟨Sharp p (2^240),inferInstance,G,quota p (2^240),factor f*2^107,1/2^102,
    compiler_factor f,by norm_num,?_,fun F => (hs F).2.2,fun F => (hs F).2.1,?_,?_⟩
  · intro z hz ht
    refine envelope_le hz fun d hd P h => h.le_optimum.trans ?_
    rw [he]
    exact sharp_cap _ _ _ (by decide) hd hz (by linarith)
  · intro z D hz ht h
    have hv := (reaches_iff h.1 hz).mp h
    rw [he] at hv
    have hd := h.1
    obtain ⟨d,rfl⟩ := order_divides ⟨0,rows_nonempty f⟩ hd hz ht hv
    have hd' := Nat.pos_of_mul_pos_left hd
    refine ⟨d,hd',rfl,le_antisymm ?_ (price_nonneg _ _ _ _)⟩
    exact (compile_complex f p (fun j => hp j) hd' hz ht).1.trans (sub_nonpos.mpr hv)
  intro z d hz ht hd h
  apply (reaches_iff (by positivity) hz).mpr
  rw [he]
  exact sub_nonpos.mp ((compile_complex f p (fun j => hp j) hd hz ht).2.trans_eq h)

end BoundaryDomains.Compiler
