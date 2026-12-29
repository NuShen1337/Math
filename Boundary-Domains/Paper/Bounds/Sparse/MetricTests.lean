import Theoretical.Bounds.Weights.MetricLinks
import Paper.Bounds.Sparse.PortLinks
import Paper.Bounds.Sparse.SignedSimplex

/-! # All the tested distances in the sparse metric input -/

noncomputable section
namespace BoundaryDomains.Bounds.Sparse

open Matrix Simplex Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {k p d m r : ℕ} {K : Type} [RCLike K] {Φ γ ε : ℝ}
  {T : Fin k → Finset (Fin k × Fin k)} {a b : Fin k × Fin k}

theorem label_unit (k : ℕ) (a b : Fin k × Fin k) :
    pair (standardFrame ℝ 1 a.1) (standardFrame ℝ 1 b.1) =
      if a.1=b.1 then (1:ℝ) else 0 := by
  rw [pair,standardFrame_cross]
  split <;> simp

theorem port_simplex (k : ℕ) (hΦ : 1 < Φ) (hγ : γ = min 1 (Φ^2-1))
    (hp : p = 1 + ⌈1/γ⌉₊) :
    ∃ (d : ℕ) (X : Fin k × Fin k → Labels p → Block ℝ d 1),
      (∀ a i, energy (X a i) = 1/2+γ/4) ∧
      (∀ a b i j, (a,i) ≠ (b,j) → 1 ≤ energy (X a i-X b j) ∧
        energy (X a i-X b j) ≤ min (Φ^2) 2) ∧
      (∀ a b, pair (bary (signedWeights p γ) (X a))
        (bary (signedWeights p γ) (X b)) = if a.1=b.1 then (1:ℝ) else 0) := by
  let u := fun a : Fin k × Fin k => standardFrame ℝ 1 a.1
  have hu (a) : pair (u a) (u a) = 1 := (label_unit k a a).trans (ite_eq_left rfl)
  obtain ⟨d,X,hn,hd,he,_⟩ := signed_simplex hΦ hγ hp u hu
  exact ⟨d,X,hn,hd,fun a b => (he a b).trans (label_unit k a b)⟩

theorem internal_link (hT : ClusterTests T 4000 20)
    (ht : ∀ i e, e ∈ T i → e.1 < e.2)
    (i : Fin k) {e : Fin k × Fin k} (he : e ∈ T i) (x y : Labels p) :
    (i,e.1) ∈ off k ∧ ((i,e.2),y) ∈ metricLinks T (i,e.1) x ∧
      ((i,e.2),y) ∉ hardGroup (i,e.1) p := by
  obtain ⟨ha,hb⟩ := hT.endpoints i e he
  have hne : e.1 ≠ e.2 := (ht i e he).ne
  have hm : (i,e.2) ∈ neighbors T (i,e.1) := port_iff.mpr (Or.inr ⟨rfl,Or.inl he⟩)
  refine ⟨by simp [off,ha],?_,?_⟩
  · simp [metricLinks,hm,hne.symm]
  · simp [hardGroup,hne.symm,ha]

theorem metric_witness (hT : ClusterTests T 4000 20)
    (ht : ∀ i e, e ∈ T i → e.1 < e.2)
    (hp : 0 < p) (hγ : 0 < γ) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (X : Fin k × Fin k → Labels p → Block ℝ d 1)
    (Y : Fin k × Fin k → Labels p → Block ℝ m 1)
    (hX : ∀ a b, pair (bary (signedWeights p γ) (X a))
      (bary (signedWeights p γ) (X b)) = if a.1=b.1 then (1:ℝ) else 0)
    (hh : ∀ a ∈ off k, ∀ x b y, (b,y) ∈ hardGroup a p →
      energy (Y a x-Y b y) = energy (X a x-X b y))
    (hs : ∀ a ∈ off k, ∀ x b y, (b,y) ∈ metricLinks T a x → (b,y) ∉ hardGroup a p →
      energy (X a x-X b y) ≤ 2 ∧ energy (X a x-X b y) ≤ energy (Y a x-Y b y) ∧
      energy (Y a x-Y b y) ≤ (1+ε)^2 * energy (X a x-X b y)) :
    (k:ℝ) / (1 + (k-1:ℝ) * (288*4000*20*ε/γ)) ≤ m := by
  apply hT.metric_lower hp hγ he he' (fun i j => X (i,j)) (fun i j => Y (i,j))
  · intro i j _
    simp [hX]
  · intro i e _
    simp [hX]
  · intro i j hij
    simp [hX,hij]
  · intro i j hij x y
    exact hh (i,j) (by simp [off,hij]) x _ y (by simp [hardGroup])
  · intro i j hij x y
    exact hh (i,j) (by simp [off,hij]) x _ y (by simp [hardGroup])
  · intro i e he x y
    obtain ⟨h₁,h₂,h₃⟩ := internal_link hT ht i he x y
    exact hs (i,e.1) h₁ x (i,e.2) y h₂ h₃

end BoundaryDomains.Bounds.Sparse
