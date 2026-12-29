import Theoretical.Foundations.FiniteImages.TableImage
import Theoretical.Foundations.FiniteImages.WordImage

/-! # Internal elementary matrices from a word on the shared labels -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix

variable {p : ℕ} {A : Type} [Ring A] [Algebra (ZMod p) A] (D : Fin 5 → A)
variable (X : Fin 3 → Root p → (SixRows A)ˣ)
variable (hx : ∀ a x, (X a x).val = rootValue D a x) (h0 : D 0 = 1)

include hx in
theorem image_singleton (a : Fin 3) (u v : Fin 2) (k : Fin 5) (r : ZMod p) :
    (readWord X (singletonWord a u v k r)).val =
      1 + single a (a+1) (single u v (r • D k)) := by
  rw [read_single,hx]
  exact congrArg (fun M : PairBlock A => 1 + single a (a+1) M) (slot_single D u v k r)

include hx h0 in
theorem image_two (a : Fin 3) (u : Fin 2) (k : Fin 5) (r : ZMod p) :
    (readWord X (commWord (singletonWord a u 0 k r)
      (singletonWord (a+1) 0 0 0 1))).val =
        1 + single a (a+2) (single u 0 (r • D k)) := by
  have he : a+1+1 = a+2 := by revert a; decide
  have hn : a+2 ≠ a := by revert a; decide
  have hm : a+2 ≠ a+1 := by revert a; decide
  have h := read_transvection X _ _ _ _
    (image_singleton D X hx a u 0 k r) (image_singleton D X hx (a+1) 0 0 0 1)
  rw [he] at h
  specialize h (single_mul_single_of_ne _ _ _ _ hn _) (single_mul_single_of_ne _ _ _ _ hm _)
  simpa only [h0,one_smul,single_mul_single_same,mul_one] using h

include hx h0 in
theorem image_internal (a : Fin 3) (u v : Fin 2) (k : Fin 5) (r : ZMod p) (hn : v ≠ u) :
    (readWord X (internalWord a u v k r)).val =
      placed a (1 + single u v (r • D k)) := by
  have he : a+2+1 = a := by revert a; decide
  have hm : a ≠ a+2 := by revert a; decide
  have h := read_transvection X _ _ _ _ (image_two D X hx h0 a u k r)
    (image_singleton D X hx (a+2) 0 v 0 1)
  rw [he] at h
  specialize h (by rw [single_mul_single_same,single_mul_single_of_ne _ _ _ _ hn,single_zero])
    (single_mul_single_of_ne _ _ _ _ hm _)
  unfold internalWord
  simpa only [h0,one_smul,single_mul_single_same,mul_one,diagonal_placed] using h

end BoundaryDomains.RootTable
