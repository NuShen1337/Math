import Theoretical.Foundations.FiniteImages.ImageLetters
import Mathlib.Tactic.FinCases

/-! # The diagonal words in the six-row representation -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix

variable {A : Type} [Ring A]

theorem turn_formula (x y : A) (h : x*y=1) (k : y*x=1) :
    turn x y = single 0 1 x + single 1 0 (-y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn,Matrix.mul_apply,Fin.sum_univ_two,h,k]

theorem turn_diagonal (x y : A) (h : x*y=1) (k : y*x=1) :
    turn x y * turn (-1) (-1) = twoSigns x y := by
  rw [turn_formula x y h k,turn_formula _ _ (by simp) (by simp)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoSigns,Matrix.mul_apply,Fin.sum_univ_two]

theorem all_three (x y : A) :
    placed 0 (twoSigns x y) * placed 1 (twoSigns x y) * placed 2 (twoSigns x y) =
      repeatedSigns x y := by
  unfold placed repeatedSigns
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext j
  fin_cases j <;> simp

theorem signs_product (x y u v : A) :
    repeatedSigns x y * repeatedSigns u v = repeatedSigns (x*u) (y*v) := by
  unfold repeatedSigns twoSigns
  simp only [diagonal_mul_diagonal]
  congr 1
  funext j
  congr 1
  funext i
  split <;> rfl

variable {p : ℕ} [Algebra (ZMod p) A] (D : Fin 5 → A)
variable (X : Fin 3 → Root p → (SixRows A)ˣ)
variable (hx : ∀ a x, (X a x).val = rootValue D a x) (h0 : D 0 = 1)

include hx h0 in
theorem image_swap (a : Fin 3) (k l : Fin 5) (r s : ZMod p) :
    (readWord X (swapWord a k l r s)).val = placed a (turn (r • D k) (s • D l)) := by
  unfold swapWord
  rw [read_append,read_append,Units.val_mul,Units.val_mul,
    image_internal D X hx h0 _ _ _ _ _ (by decide),
    image_internal D X hx h0 _ _ _ _ _ (by decide),
    neg_smul,placed_mul,placed_mul]
  rfl

include hx h0 in
theorem image_pair (a : Fin 3) (k l : Fin 5) (h : D k * D l = 1) (h' : D l * D k = 1) :
    (readWord X (pairWord p a k l)).val = placed a (twoSigns (D k) (D l)) := by
  unfold pairWord
  rw [read_append,Units.val_mul,image_swap D X hx h0,image_swap D X hx h0,placed_mul]
  simp only [h0,neg_smul,one_smul,turn_diagonal _ _ h h']

include hx h0 in
theorem image_diagonal (k l : Fin 5) (h : D k * D l = 1) (h' : D l * D k = 1) :
    (readWord X (diagonalWord p k l)).val = repeatedSigns (D k) (D l) := by
  simp only [diagonalWord,read_append,Units.val_mul,image_pair D X hx h0 _ k l h h',all_three]

end BoundaryDomains.RootTable
