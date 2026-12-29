import Theoretical.Inverse.EffectiveSharp.SharpArithmetic
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences

/-! # The executable graph has the stated quota and the same finite score sets -/

namespace BoundaryDomains.Compiler.SharpCode

variable {V J : Type} {n m : ℕ}
  (eV : V ≃ Fin n) (eJ : J ≃ Fin m) (L : J → Row V) (B : ℕ)

theorem budget_eq [Fintype J] : budget eV eJ L B = quota L B := by
  rw [budget,stamps_eq,quota,Fintype.card_congr eJ,Fintype.card_fin]

theorem order_eq : (output eV eJ L B).n = 11 * budget eV eJ L B := by
  change size eV eJ L B = _
  unfold size budget
  ring

theorem output_iso :
    ∃ e : Fin (output eV eJ L B).n ≃ Sharp L B,
      ∀ i j, (output eV eJ L B).G.Adj i j ↔
        sharpGraph L B (e i) (e j) ∨ sharpGraph L B (e j) (e i) := by
  exact ⟨decode eV eJ L B,output_adj eV eJ L B⟩

theorem output_scores [Fintype J] (F : Coeff) (d : ℕ) (z : ℝ) :
    scores F (output eV eJ L B).G.Adj d z = scores F (sharpGraph L B) d z := by
  have h := Effective.iso_equal (G := (output eV eJ L B).G)
    (H := undirected (sharpGraph L B) (sharp_no_loop L B))
    (decode eV eJ L B) (output_adj eV eJ L B) F d z
  simpa only [scores,undirected_fits] using h

theorem output_optimum [Fintype J] (F : Coeff) (d : ℕ) (z : ℝ) :
    optimum F (output eV eJ L B).G.Adj d z = optimum F (sharpGraph L B) d z := by
  exact congrArg sSup (output_scores eV eJ L B F d z)

end BoundaryDomains.Compiler.SharpCode
