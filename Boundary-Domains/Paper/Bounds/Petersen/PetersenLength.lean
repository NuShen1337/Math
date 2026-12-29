import Paper.Bounds.PortCounting.ColumnParameters
import Paper.Bounds.Petersen.TestOrder

/-! # A single metric instance with transition at the reciprocal tensor parameter -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Matrix Finset Worst Anchor Bridge Weighted Port
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

theorem tensor_metric {Φ : ℝ} {q : ℕ} (hq : 0 < q) (hΦ : 1 < Φ) :
    ∃ (w : Fin (10^q) → Fin (10^q) → ℕ)
      (T : Fin (10^q) → Finset (CopyIndex (10^q) × CopyIndex (10^q)))
      (F : Test (↥(labels w)) 2 21)
      (J : Test (↥(labels w) × Fin (2^q)) (2*2^q) (2*2^q-1+20))
      (X : Fin (10^q) → Block ℝ (5^q) (2^q)),
      (∀ i j, (w i j:ℝ) = tensor q i j - (if i = j then tensor q i i else 0)) ∧
      (∀ i, Expansion (copies w i) (T i) (1/10) 20) ∧
      (∀ x y, y ∈ F.adj x ↔ y.val ∈ adjacent T x.val) ∧
      (∀ x y, F.fixed x y = true ↔ matched x.val = matched y.val) ∧
      Fintype.card ↥(labels w) = 10^q * (5^q - 2^q) ∧
      (∀ i, (X i)ᴴ * X i = 1) ∧
      (∀ i j, i ≠ j → 0 < tensor q i j → (X i)ᴴ * X j = 0) ∧
      let Y : ↥(labels w) → Block ℝ (5^q) (2^q) := fun u => X u.val.1
      lifts F J ∧ (∀ u, (Bridge.soft J u).card ≤ 20) ∧
      (∀ u, (neighbors J (width Φ) u).card ≤ 2*width Φ*(2*(2^q)-1+20+1)-1) ∧
      (∃ (b : ℕ) (Z : (↥(labels w) × Fin (2^q)) → Bridge.Label (width Φ) → Space b),
        (∀ u i j, ‖Z u i-Z u j‖^2 = within (width Φ) (height Φ) i j) ∧
        (∀ u v, u ≠ v → ∀ i j, ‖Z u i-Z v j‖^2 =
          between (height Φ) (targetGram (splitFrame Y) u v) i.1 j.1) ∧
        ∀ u v i j, (u,i) ≠ (v,j) → 1 ≤ ‖Z u i-Z v j‖^2 ∧ ‖Z u i-Z v j‖^2 ≤ Φ^2) ∧
      ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
        let D := dimSet J Y Φ e
        let a := factor (width Φ) 20 (height Φ)
        let c := if e ≤ ((2:ℝ)/5)^q then (5:ℝ)^q else ((2:ℝ)^q)/e
        sInf D ∈ D ∧ c / ((12/height Φ)*(1+24*4000*20)) ≤ (sInf D:ℕ) ∧
          (sInf D:ℕ) ≤ (174/a+(2*(width Φ:ℝ)+40)*22)*c := by
  obtain ⟨X,hX,ho⟩ := coordinate_frames ℝ (column q) column_injective
  have hm (i j) (he : i ≠ j) (hp : 0 < tensor q i j) : (X i)ᴴ * X j = 0 :=
    ho i j (separate_column he hp)
  have ht : ((5^q:ℕ):ℝ) ≤ 1*((2^q:ℕ):ℝ)*((5:ℝ)/2)^q := by
    simpa using (order_witness q 1).le
  obtain ⟨w,T,F,J,hw,_,hx,hG,hf,_,_,_,_,hl,hs,hn,hZ,hu⟩ :=
    fixed_weighted_columns (by positivity : 0 < (10:ℕ)^q) (by positivity : 0 < (2:ℕ)^q)
      (tensor_positive q) (tensor_integer q) tensor_sum (by positivity)
      (tensor_parameter q) X hX hm (by norm_num) ht hΦ
  refine ⟨w,T,F,J,X,hw,hx,hG,hf,port_order hq hw,hX,hm,hl,hs,hn,hZ,?_⟩
  intro e he he'
  obtain ⟨hi,hlo,hup⟩ := hu e he he'
  rw [precise_threshold q he] at hlo
  rw [mul_assoc _ _ (window _ _),precise_threshold q he,show (1:ℝ)+173 = 174 by norm_num] at hup
  exact ⟨hi,hlo,hup⟩

end BoundaryDomains.Bounds.Petersen
