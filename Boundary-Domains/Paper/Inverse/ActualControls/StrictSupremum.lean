import Paper.Inverse.ExactOrders.LightLedger
import Paper.Inverse.Programs.RankModels
import Paper.Inverse.Neutral.NeutralProgram

/-! # An unattained cap on the first, unreinforced graph -/

noncomputable section
namespace BoundaryDomains.Compiler

open Program Short
open scoped Classical

variable {J V : Type} [Fintype J] [Fintype V]

theorem light_unattained (f : J → Expr V) (hr : best .complex f 0 = 0)
    (hs : ∀ d, 0 < d → 0 < price .complex f d 0) :
    ∃ p : Fin (rows f).length → Row (Wires f), ∃ H : SimpleGraph (Light p),
      (∀ j, ∀ {d : ℕ} (X : Table (Wires f) d), (p j).value X = eval X (shorten f j)) ∧
      (∀ F d z, optimum F H.Adj d z = optimum F (lightGraph p) d z) ∧
      strict .complex H.Adj = amount p ∧
      ∀ d, 0 < d → optimum .complex H.Adj d 0 < amount p := by
  obtain ⟨p,H,hv,_,_,he,hc,_,ho⟩ := light_joint f
  refine ⟨p,H,hv,he,hc.mpr ((strict_iff_rank _ _).mp hr),fun d hd => ?_⟩
  have ht := (ho d hd).1
  have hn := div_pos (hs d hd) (by positivity : (0:ℝ) < 2^200)
  have hu := optimum_multiple .complex H.Adj (le_refl (0:ℝ)) hd
    (show 0 < 11*d by omega) (dvd_mul_left d 11)
  exact hu.trans_lt (sub_pos.mp (hn.trans_le ht))

theorem light_example :
    ∃ p q : ℕ, ∃ r : Fin (rows (Clock.neutral p q)).length → Row (Wires (Clock.neutral p q)),
      ∃ H : SimpleGraph (Light r),
        (∀ j, ∀ {d : ℕ} (X : Table (Wires (Clock.neutral p q)) d),
          (r j).value X = eval X (shorten (Clock.neutral p q) j)) ∧
        (∀ F d z, optimum F H.Adj d z = optimum F (lightGraph r) d z) ∧
        strict .complex H.Adj = amount r ∧
        ∀ d, 0 < d → optimum .complex H.Adj d 0 < amount r := by
  obtain ⟨p,q,_,_,_,_,h,_,he⟩ := Clock.neutral_program
    (show (0:ℚ) < 1/2 by norm_num) (by norm_num)
  exact ⟨p,q,light_unattained _ (he .complex).1 h⟩

end BoundaryDomains.Compiler
