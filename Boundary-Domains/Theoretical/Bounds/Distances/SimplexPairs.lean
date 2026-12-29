import Theoretical.Bounds.Distances.SimplexGram

/-! # Inner products, radii and barycenters of the encoded points -/

noncomputable section
namespace BoundaryDomains.Bounds.Simplex

open Matrix Finset
open scoped Classical

variable {p d m n : ℕ} {γ Φ ε : ℝ} {V : Type} [Fintype V]

omit [Fintype V] in
theorem bary_encode (hp : 0 < p) (hg : 0 < γ)
    (e : Space d p V ≃ Fin n) (u : V → Block ℝ d 1) (a : V) :
    bary (signedWeights p γ) (encode e γ u a) = base e (u a) := by
  have he : encode e γ u a = Sum.elim
      (fun j => (Real.sqrt γ/2) • base e (u a) + offset e (a,true) j)
      (fun j => (-(Real.sqrt γ/2)) • base e (u a) + offset e (a,false) j) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact bary_signed hp hg _ _ _ (centered _ _) (centered _ _)

theorem recovered (hp : 0 < p) (hg : 0 < γ)
    (e : Space d p V ≃ Fin n) (u : V → Block ℝ d 1) (a b : V) :
    pair (bary (signedWeights p γ) (encode e γ u a))
      (bary (signedWeights p γ) (encode e γ u b)) = pair (u a) (u b) := by
  rw [bary_encode hp hg,bary_encode hp hg,base_gram]

theorem displacement_sq (hg : 0 ≤ γ) (s : Bool) :
    displacement γ s ^ 2 = γ/4 := by
  cases s <;> simp [displacement,div_pow,Real.sq_sqrt hg] <;> ring

theorem simplex_gram (hp : 1 < p) (e : Space d p V ≃ Fin n) (γ : ℝ)
    (u : V → Block ℝ d 1) (a b : V) (i j : Labels p) :
    pair (encode e γ u a i) (encode e γ u b j) =
      displacement γ (side i) * displacement γ (side j) * pair (u a) (u b) +
      (if (a,side i)=(b,side j) then
        (if vertex i=vertex j then 1/2 else -(1/(2*((p:ℝ)-1)))) else 0) := by
  unfold encode
  rw [pair_add,pair_smul,pair_comm _ (base e (u b)),pair_add,pair_smul,
    base_orthogonal,pair_comm (base e (u b)),base_gram,pair_comm _ (offset e (b,side j) _),
    pair_add,pair_smul,pair_comm (offset e (b,side j) _) (base _ _),base_orthogonal,
    pair_comm (offset e (b,side j) _),offset_gram hp]
  ring

theorem radius (hp : 1 < p) (hg : 0 ≤ γ) (e : Space d p V ≃ Fin n)
    (u : V → Block ℝ d 1) (hu : ∀ a, pair (u a) (u a) = 1) (a : V) (i : Labels p) :
    energy (encode e γ u a i) = 1/2+γ/4 := by
  rw [energy,simplex_gram hp,hu,← sq,displacement_sq hg]
  simp [add_comm]

theorem unit_pair {x y : Block ℝ d 1} (hx : pair x x = 1) (hy : pair y y = 1) :
    |pair x y| ≤ 1 := by
  have h₁ := energy_nonneg (x-y)
  rw [energy_diff,energy,energy,hx,hy] at h₁
  have h₂ := energy_nonneg (x+(1:ℝ) • y)
  rw [energy_expand,energy,energy,hx,hy] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end BoundaryDomains.Bounds.Simplex
