import Paper.Inverse.EffectiveOrder.GateRecords
import Paper.Inverse.FieldList.FieldEnd

/-! # The two rank inequalities on any numbering of the compiled graph -/

namespace BoundaryDomains.Compiler

open Program Factor Short

variable {V J W : Type} [Fintype J] [IndexOrder J] [Fintype W]
  {F : Coeff} {m : ℕ}
  {f : J → Expr V} {p : Fin (rows f).length → Row (Wires f)}
  {G : SimpleGraph W}

theorem numbered_strict (siegel : SiegelFourSquares)
    (h : ∀ j, ∀ {d} (X : Table (Wires f) d), (p j).value X = eval X (shorten f j))
    (he : ∀ F d z, optimum F G.Adj d z = optimum F (sharpGraph p (2^240)) d z)
    (F : Coeff) :
    (quota p (2^240):ℝ) - strict F G.Adj = best F f 0 ∧
    ∀ m, 0 < m → (quota p (2^240):ℝ) - optimum F G.Adj (11*(m*multiplier F)) 0 ≤
      price F f m 0 := by
  have hw (m) (hm : 0 < m) :
      (quota p (2^240):ℝ) - optimum F G.Adj (11*(m*multiplier F)) 0 ≤ price F f m 0 := by
    rw [he]
    exact original_strict_write siegel f p (fun j => h j) hm
  refine ⟨strict_of_comparisons _ _ f (copies_pos F) (multiplier_positive F) ?_ hw, hw⟩
  intro m hm
  rw [he]
  exact original_strict_read f p (fun j => h j) hm

theorem numbered_values (siegel : SiegelFourSquares)
    (h : ∀ j, ∀ {d} (X : Table (Wires f) d), (p j).value X = eval X (shorten f j))
    (he : ∀ F d z, optimum F G.Adj d z = optimum F (sharpGraph p (2^240)) d z) :
    Readings G (quota p (2^240) - best .rational f 0)
      (quota p (2^240) - best .complex f 0)
      (quota p (2^240) - limiting .complex f) := by
  obtain ⟨hs,hw⟩ := numbered_strict siegel h he .rational
  refine (order_accounting (L:=f) (G:=G) (zero_lt_one.trans_le (compiler_factor f))
    (by norm_num : (0:ℝ) < 1/2^102) ?_ ?_ ?_).1
  · intro m hm z hz ht
    rw [he]
    exact compile_complex f p (fun j => h j) hm hz ht
  · linarith
  · intro m hm
    rw [show 88*m = 11*(m*multiplier .rational) by rw [multiplier]; omega]
    exact hw m hm

end BoundaryDomains.Compiler
