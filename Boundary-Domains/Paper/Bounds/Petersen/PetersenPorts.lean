import Paper.Bounds.Petersen.TestOrder

/-! # A single port graph for every number of copies and every precision -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Matrix Finset Worst Weighted
open scoped Matrix Classical

variable {q l : ℕ} {w : Fin (10^q) → Fin (10^q) → ℕ}

theorem tensor_ports (hq : 0 < q) :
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
           ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
             ((l*2^q:ℕ):ℝ)*window (((5:ℝ)/2)^q) e/(1+24*4000*20) ≤ (gramCost G Z e:ℝ) ∧
               (gramCost G Z e:ℝ) ≤ 174*((l*2^q:ℕ):ℝ)*window (((5:ℝ)/2)^q) e) := by
  obtain ⟨w,T,G,hw,_,hx,hG,hf,_,_,_,_,_,_,_,_,h⟩ :=
    graph_parameters (by positivity : 0 < (10:ℕ)^q) (tensor_positive q) (tensor_integer q)
      tensor_sum (by positivity) (tensor_parameter q)
  refine ⟨w,T,G,hw,hx,hG,hf,port_order hq hw,?_⟩
  intro K _ l hl
  obtain ⟨X,hX,ho⟩ := tensor_frames K q l
  obtain ⟨hz,hp⟩ := h K _ _ (by positivity : 0 < l*2^q) X hX ho
  refine ⟨X,hX,ho,hz (order_witness q l),?_⟩
  have he := hp 1 (by norm_num) (by rw [one_mul,order_witness])
  rw [show (1:ℝ)+173 = 174 by norm_num] at he
  exact he

end BoundaryDomains.Bounds.Petersen
