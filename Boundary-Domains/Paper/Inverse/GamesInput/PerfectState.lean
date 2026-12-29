import Theoretical.Inverse.GamesInput.AcceptingRows
import Paper.Inverse.SoftRegisters.JointReward

/-! # Affirmative and negative inputs have witnesses over the rationals -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {q m l i j : ℕ} {G : Game n q} {f : ℕ → Mark} {T : ℕ → ℕ}
  {P Z W : Square d} {g : Core → Square d} {y : ℝ} {b : Bool} {C : Contest}

theorem Contest.orders (h : C.Decides b) :
    ∃ a : ℕ, 0 < a ∧ ∀ d : ℕ, 0 < d → a ∣ d →
      ∃ P Z W : Square d, Registers .rational P Z W ∧ C.game.ranks P Z W=0 ∧
        C.reward b=(P.rank:ℝ)/d := by
  obtain ⟨_,hy,hn⟩ := rational_reward C.game C.nonempty b h.sound h.perfect
  cases b with
  | false =>
    refine ⟨1,one_pos,fun d _ _ => ?_⟩
    obtain ⟨P,Z,W,hf,hp,ha⟩ := hn d
    exact ⟨P,Z,W,hf,ha,by simp [Contest.reward,hp]⟩
  | true =>
    obtain ⟨a,ha,hall⟩ := hy rfl
    refine ⟨a,ha,fun d hd hv => ?_⟩
    obtain ⟨P,Z,W,hf,hb,he⟩ := hall d hv
    refine ⟨P,Z,W,hf,hb,?_⟩
    have hs := C.game.len_pos C.nonempty
    simp only [Contest.reward,↓reduceIte,Contest.slots]
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul]
    exact_mod_cast he.symm

theorem perfect_segment (hw : Spelling f m l 0 (gameRows G))
    (h : Registers F P Z W) (hz : G.ranks P Z W=0) (hr : 0 ≤ r) :
    Realizes F (convert false f) m l 0 r ((P.rank:ℝ)/d) (basis P Z W) := by
  apply hw.realizes h le_rfl
  · intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [pool,range_zero,sum_empty]
    exact InBox.zero _
  · intro a ha
    rw [accepts hz a ha,norm_zero]
  · rw [earned_choice]
    exact h.fieldP
  · rw [earned_choice]
    exact h.proj
  · rw [earned_choice]
    exact sub_le_self _ hr

end BoundaryDomains.Controller
