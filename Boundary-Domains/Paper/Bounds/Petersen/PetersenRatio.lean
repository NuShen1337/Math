import Paper.Bounds.Petersen.PetersenPorts

/-! # Exact ratio between the required dimension and the best support clique bound -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Matrix Finset Worst Weighted
open scoped Matrix Classical

variable {q l : ℕ} {w : Fin (10^q) → Fin (10^q) → ℕ}

theorem realized_ratio (hl : 0 < l) (q : ℕ) :
    ((l*5^q:ℕ):ℝ) / (((l*2^q:ℕ):ℝ)*((2^q:ℕ):ℝ)) = ((5:ℝ)/4)^q := by
  push_cast
  rw [mul_assoc,← mul_pow,mul_div_mul_left _ _ (by positivity),div_pow]
  norm_num

theorem clique_gap (hq : 0 < q) :
    IsGreatest {n | ∃ A : Finset (Fin (10^q)), A.card = n ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 < tensor q i j} (2^q) ∧
    ∃ (w : Fin (10^q) → Fin (10^q) → ℕ)
      (T : Fin (10^q) → Finset (CopyIndex (10^q) × CopyIndex (10^q)))
      (G : Test (↥(labels w)) 2 21),
      (∀ i j, (w i j:ℝ) = tensor q i j - (if i = j then tensor q i i else 0)) ∧
      (∀ i, Expansion (copies w i) (T i) (1/10) 20) ∧
      (∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val) ∧
      (∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val) ∧
      Fintype.card ↥(labels w) = 10^q * (5^q - 2^q) ∧
      ∀ (K : Type) [RCLike K] (l : ℕ), 0 < l →
        ∃ X : Fin (10^q) → Block K (l*5^q) (l*2^q), (∀ i, (X i)ᴴ * X i = 1) ∧
          (∀ i j, i ≠ j → 0 < tensor q i j → (X i)ᴴ * X j = 0) ∧
          (let Z : Frames K (l*5^q) (fun _ : ↥(labels w) => l*2^q) := fun v => X v.val.1
           gramCost G Z 0 = l * 5^q ∧
           (gramCost G Z 0:ℝ) / (((l*2^q:ℕ):ℝ)*((2^q:ℕ):ℝ)) = ((5:ℝ)/4)^q ∧
           1 < (gramCost G Z 0:ℝ) / (((l*2^q:ℕ):ℝ)*((2^q:ℕ):ℝ))) := by
  obtain ⟨w,T,G,hw,hx,hG,hf,hsize,h⟩ := tensor_ports hq
  refine ⟨clique_max q,w,T,G,hw,hx,hG,hf,hsize,?_⟩
  intro K _ l hl
  obtain ⟨X,hX,ho,hz,_⟩ := h K l hl
  refine ⟨X,hX,ho,hz,?_,?_⟩
  · rw [hz,realized_ratio hl q]
  rw [hz,realized_ratio hl q]
  exact one_lt_pow₀ (by norm_num) hq.ne'

end BoundaryDomains.Bounds.Petersen
