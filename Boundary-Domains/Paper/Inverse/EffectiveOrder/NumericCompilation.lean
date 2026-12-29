import Paper.Inverse.EffectiveOrder.NumberedBounds
import Paper.Inverse.Divisibility.OrderDivides
import Statement.Inverse.Realization.OrderData

/-! # Order-sensitive correctness for a labelled output graph -/

namespace BoundaryDomains.Compiler

open Program Factor Short

variable {V J W : Type} [Fintype J] [IndexOrder J] [Fintype W]
  {f : J → Expr V} {p : Fin (rows f).length → Row (Wires f)}
  {G : SimpleGraph W}

theorem numbered_compiled (siegel : SiegelFourSquares)
    (h : ∀ j, ∀ {d} (X : Table (Wires f) d), (p j).value X = eval X (shorten f j))
    (he : ∀ F d z, optimum F G.Adj d z = optimum F (sharpGraph p (2^240)) d z) :
    Compiled f G (quota p (2^240)) (factor f * 2^107) (1/2^102) := by
  have hs := numbered_strict siegel h he
  refine ⟨compiler_factor f, by norm_num, ?_, fun F => (hs F).1, fun F => (hs F).2, ?_, ?_⟩
  · intro z hz ht
    refine envelope_le hz fun d hd P hf => hf.le_optimum.trans ?_
    rw [he]
    exact sharp_cap _ _ _ (by decide) hd hz (by linarith)
  · intro z D hz ht hh
    have hv := (reaches_iff hh.1 hz).mp hh
    rw [he] at hv
    have hd := hh.1
    obtain ⟨d,rfl⟩ := order_divides ⟨0,rows_nonempty f⟩ hd hz ht hv
    have hd' := Nat.pos_of_mul_pos_left hd
    refine ⟨d,hd',rfl,le_antisymm ?_ (price_nonneg _ _ _ _)⟩
    exact (compile_complex f p (fun j => h j) hd' hz ht).1.trans (sub_nonpos.mpr hv)
  intro z d hz ht hd hh
  apply (reaches_iff (by positivity) hz).mpr
  rw [he]
  exact sub_nonpos.mp ((compile_complex f p (fun j => h j) hd hz ht).2.trans_eq hh)

end BoundaryDomains.Compiler
