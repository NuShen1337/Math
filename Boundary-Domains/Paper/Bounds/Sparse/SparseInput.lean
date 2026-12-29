import Paper.Bounds.Sparse.MetricTests

/-! # Fixed input tables and lower bounds for every window on those same tables -/

noncomputable section
namespace BoundaryDomains.Bounds.Sparse

open Matrix Simplex Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {k p d m r : ℕ} {K : Type} [RCLike K] {Φ γ ε : ℝ}
  {T : Fin k → Finset (Fin k × Fin k)} {a b : Fin k × Fin k}

theorem metric_obstruction (hk : 2 ≤ k) (hΦ : 1 < Φ) (hγ : γ = min 1 (Φ^2-1))
    (hp : p = 1 + ⌈1/γ⌉₊) :
    ∃ (T : Fin k → Finset (Fin k × Fin k)) (d : ℕ)
      (X : Fin k × Fin k → Labels p → Block ℝ d 1),
      (∀ i e, e ∈ T i → e.1 < e.2) ∧
      (∀ i, Expansion (partners i) (T i) (1/10) 20) ∧ ClusterTests T 4000 20 ∧
      (metricLabels k p).card = 2*p*k*(k-1) ∧
      (∀ a ∈ off k, (hardGroup a p).card = 4*p) ∧
      (∀ a ∈ off k, ∀ i : Labels p, (metricLinks T a i).card ≤ 44*p-1) ∧
      (∀ a i, energy (X a i) = 1/2 + γ/4) ∧
      (∀ a b i j, (a,i) ≠ (b,j) → 1 ≤ energy (X a i-X b j) ∧
        energy (X a i-X b j) ≤ min (Φ^2) 2) ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ (m : ℕ) (Y : Fin k × Fin k → Labels p → Block ℝ m 1),
        (∀ a ∈ off k, ∀ x b y, (b,y) ∈ hardGroup a p →
          energy (Y a x-Y b y) = energy (X a x-X b y)) →
        (∀ a ∈ off k, ∀ x b y, (b,y) ∈ metricLinks T a x → (b,y) ∉ hardGroup a p →
          energy (X a x-X b y) ≤ energy (Y a x-Y b y) ∧
          energy (Y a x-Y b y) ≤ (1+ε)^2 * energy (X a x-X b y)) →
        (k:ℝ) / (1 + (k-1:ℝ) * (288*4000*20*ε/γ)) ≤ m := by
  obtain ⟨T,ht,hx,hT⟩ := Expanders.clusters hk
  obtain ⟨d,X,hR,hD,he⟩ := port_simplex k hΦ hγ hp
  have hg : 0 < γ := by rw [hγ]; exact lt_min zero_lt_one (by nlinarith)
  have hpos : 0 < p := by omega
  refine ⟨T,d,X,ht,hx,hT,metric_count _ _,fun _ ha => hard_size ha _,
    fun _ ha => metric_degree (port_degree hx ha),hR,hD,?_⟩
  intro ε hε hε' m Y hh hs
  apply metric_witness hT ht hpos hg hε hε' X Y he hh
  intro a ha x b y hl hn
  have hne : (a,x) ≠ (b,y) := (mem_erase.mp hl).1.symm
  exact ⟨(hD a b x y hne).2.trans (min_le_right _ _),hs a ha x b y hl hn⟩

theorem gram_obstruction (K : Type) [RCLike K] (hk : 2 ≤ k) (hr : 0 < r) :
    ∃ (T : Fin k → Finset (Fin k × Fin k)) (X : Fin k × Fin k → Block K (k*r) r),
      ClusterTests T 4000 20 ∧
      (off k).card = k*(k-1) ∧
      (∀ a ∈ off k, (neighbors T a).card ≤ 21) ∧
      (∀ a ∈ off k, ∀ b ∈ neighbors T a, b ∈ off k ∧ a ≠ b ∧ a ∈ neighbors T b) ∧
      (∀ a ∈ off k, (X a)ᴴ*X a = 1 ∧ (X a)ᴴ*X a.swap = 0) ∧
      (∀ i e, e ∈ T i → (X (i,e.1))ᴴ * X (i,e.2) = 1) ∧
      ∀ (ε : ℝ), 0 ≤ ε → ∀ (m : ℕ) (Y : Fin k × Fin k → Block K m r),
        (∀ a ∈ off k, (Y a)ᴴ*Y a = 1 ∧ (Y a)ᴴ*Y a.swap = (X a)ᴴ*X a.swap) →
        (∀ i e, e ∈ T i → ‖(Y (i,e.1))ᴴ * Y (i,e.2) - (X (i,e.1))ᴴ * X (i,e.2)‖ ≤ ε) →
        (k:ℝ)*r / (1 + (k-1:ℝ) * (24*4000*20*ε)) ≤ m := by
  obtain ⟨T,ht,hx,hT⟩ := Expanders.clusters hk
  let X := fun a : Fin k × Fin k => standardFrame K r a.1
  have hm (a) (ha : a ∈ off k) : (X a)ᴴ*X a = 1 ∧ (X a)ᴴ*X a.swap = 0 := by
    have hn : a.1 ≠ a.2 := by simpa [off] using ha
    simp [X,standardFrame_cross,hn]
  have hi (i e) (_ : e ∈ T i) : (X (i,e.1))ᴴ * X (i,e.2) = 1 := by
    simp [X,standardFrame_cross]
  refine ⟨T,X,hT,port_count _,fun _ ha => port_degree hx ha,?_,hm,hi,?_⟩
  · intro a ha b hb
    exact ⟨(port_valid hT ht ha hb).1,(port_valid hT ht ha hb).2,port_symm hb⟩
  · intro ε hε m Y hh hs
    apply hT.gram_lower (fun i j => Y (i,j)) hr hε
    · exact fun i j hij => (hh (i,j) (by simp [off,hij])).1
    · intro i e he
      simpa only [hi _ _ he] using hs i e he
    · intro i j hij
      have ha : (i,j) ∈ off k := by simp [off,hij]
      exact (hh _ ha).2.trans (hm _ ha).2

end BoundaryDomains.Bounds.Sparse
