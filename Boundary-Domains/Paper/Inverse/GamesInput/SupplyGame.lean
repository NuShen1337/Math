import Paper.Inverse.GamesInput.PerfectState

/-! # Supplies for a whole game tape with the same witnesses in every field -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {q m l i j : ℕ} {G : Game n q} {f : ℕ → Mark} {T : ℕ → ℕ}
  {P Z W : Square d} {g : Core → Square d} {y : ℝ} {b : Bool} {L : ℕ → Contest} {b' : ℕ → Bool}

theorem GamePrint.supply (h : GamePrint f T L) (hc : ∀ i, (L i).Decides (b' i)) (F : Coeff) :
    Supplies F (convert false f) T (payments L b') 0 := by
  intro i r hr
  obtain ⟨a,ha,hall⟩ := Contest.orders (hc i)
  refine ⟨a,ha,fun d hd hv => ?_⟩
  obtain ⟨P,Z,W,hP,he,hz⟩ := hall d hd hv
  refine ⟨basis P Z W,?_⟩
  rw [payments,hz]
  exact perfect_segment (h.words i) (change_field F hP) he hr.le

end BoundaryDomains.Controller
