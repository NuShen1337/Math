import Theoretical.Inverse.Processor.StartBus
import Theoretical.Inverse.Processor.Speed

/-! # Following one choice of witnesses to the payment instruction -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable [Algebra ℂ R] {f : ℕ → Op V} {g : Core → R} {Z' : ℕ → Bus V → R}

theorem Costs.follow_segment (h : Costs D f x Z') (hx : 0 ≤ x) (hk : Tallies f k)
    (hh : Segment f n l)
    (hi : ∀ i, D.Close (growth n*x) (dataAt (Z' n) i) (walk f n g 0 i))
    (ht : t ≤ l) (i : Cell V) :
    D.Close ((k:ℝ)^(n+t+1)*x) (dataAt (Z' (n+t)) i) (walk f n g t i) := by
  induction t generalizing i with
  | zero => exact (hi i).weak (look_ahead hk.1 hx n)
  | succ t ih =>
    have he := h (n+t) (.inr (.inr (.inl i)))
    rw [eval_move _ _ _ _ (hh.live t ht)] at he
    exact compare_formula hk.1 hx ((hk.2 (n+t)).2.2 i)
      (ih (by omega)) he

theorem Costs.single_test (h : Costs D f x Z') (hx : 0 ≤ x) (hk : Tallies f k)
    (hh : Segment f n l)
    (hi : ∀ i, D.Close (growth n*x) (dataAt (Z' n) i) (walk f n g 0 i))
    (ht : t ≤ l) :
    D.rk (computed f n g t) ≤ (k:ℝ)^(n+l+2)*x := by
  have he := h (n+t) (.inr (.inr (.inr false)))
  rw [eval_test] at he
  have hv := compare_formula hk.1 hx (hk.2 (n+t)).1
    (h.follow_segment hx hk hh hi ht) (Scale.of_zero he).symm
  apply hv.symm.zero.trans
  apply mul_le_mul_of_nonneg_right _ hx
  apply pow_le_pow_right₀ _ (by omega)
  exact_mod_cast (show 1 ≤ k by have := hk.1; omega)

theorem Costs.earn (h : Costs D f x Z') (hx : 0 ≤ x) (hk : Tallies f k)
    (hh : Segment f n l)
    (hi : ∀ i, D.Close (growth n*x) (dataAt (Z' n) i) (walk f n g 0 i)) :
    D.Close ((k:ℝ)^(n+l+2)*x) (Z' (n+l) none) (earned f n g l) := by
  have he := h (n+l) (.inr (.inr (.inr true)))
  rw [eval_reward] at he
  have hv := compare_formula (A:=Z' (n+l) none) hk.1 hx (hk.2 (n+l)).2.1
    (h.follow_segment hx hk hh hi le_rfl) he
  simp only [Op.give,hh.last,↓reduceIte] at hv
  exact hv

end BoundaryDomains.Controller
