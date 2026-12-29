import Theoretical.Bounds.WorstCase.Enlargement
import Paper.Bounds.Sparse.SparseInput

/-! # Placing the signed simplex obstruction in the metric input class -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

open Sparse Simplex

variable {γ : ℝ} {T : Fin k → Finset (Fin k × Fin k)} {a b : Fin k × Fin k} {x y : Labels p}

theorem reverse_link (h : (b,y) ∈ metricLinks T a x) : (a,x) ∈ metricLinks T b y := by
  obtain ⟨hn,hm⟩ := mem_erase.mp h
  have hb := mem_insert.mp (mem_product.mp hm).1
  apply mem_erase.mpr
  refine ⟨hn.symm,mem_product.mpr ⟨mem_insert.mpr ?_,mem_univ _⟩⟩
  exact hb.imp Eq.symm port_symm

theorem link_member (hT : ClusterTests T 4000 20) (ht : ∀ i e, e ∈ T i → e.1 < e.2)
    (ha : a ∈ off k) (h : (b,y) ∈ metricLinks T a x) : b ∈ off k := by
  rcases mem_insert.mp (mem_product.mp (mem_erase.mp h).2).1 with rfl|hb
  · exact ha
  · exact (port_valid hT ht ha hb).1

theorem hard_link (T : Fin k → Finset (Fin k × Fin k)) (h : (b,y) ∈ hardGroup a p)
    (hne : (b,y) ≠ (a,x)) : (b,y) ∈ metricLinks T a x := by
  apply mem_erase.mpr
  refine ⟨hne,mem_product.mpr ⟨mem_insert.mpr ?_,mem_univ _⟩⟩
  rcases mem_insert.mp (mem_product.mp h).1 with ha|hb
  · exact .inl ha
  · exact .inr (port_iff.mpr (.inl (mem_singleton.mp hb)))

theorem metric_witness_large (hk : 2 ≤ k) (hΦ : 1 < Φ) (hγ : γ = min 1 (Φ^2-1))
    (hp : p = 1 + ⌈1/γ⌉₊) (hc : 2*p*k*(k-1) ≤ n)
    (hs : 4*p ≤ s) (hΔ : 44*p-1 ≤ Δ) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ∃ m ∈ metricValues s Δ n Φ ε,
      (k:ℝ) / (1 + (k-1:ℝ) * (288*4000*20*ε/γ)) ≤ (m:ℝ) := by
  obtain ⟨T,d,X,ht,-,hT,hL,hG,hD,hr,hx,h⟩ := metric_obstruction hk hΦ hγ hp
  let L := metricLabels k p
  let N := fun u : (Fin k × Fin k) × Labels p => metricLinks T u.1 u.2
  let G := fun u : (Fin k × Fin k) × Labels p => hardGroup u.1 p
  have hv (a : Fin k × Fin k) (ha : a ∈ off k) (x : Labels p) : (a,x) ∈ L :=
    mem_product.mpr ⟨ha,mem_univ _⟩
  obtain ⟨A,hA,hf⟩ := active_test L N G
    (fun u _ => notMem_erase _ _) (fun _ _ _ _ h => reverse_link h)
    (fun u hu => (hD _ (mem_product.mp hu).1 _).trans hΔ)
    (fun u _ => by simp [G,hardGroup])
    (fun u hu => (hG _ (mem_product.mp hu).1).le.trans hs)
  let Z : ↥L → Block ℝ d 1 := fun u => X u.val.1 u.val.2
  have hZ : Aspect Z Φ := by
    intro u v hn
    have hh := hx u.val.1 v.val.1 u.val.2 v.val.2 (fun e => hn (Subtype.ext e))
    exact ⟨hh.1,hh.2.trans (min_le_left _ _)⟩
  have hz (u) : 1 ≤ energy (Z u)+1/2 ∧ energy (Z u)+1/2 ≤ Φ^2 := by
    unfold Z
    rw [hr,hγ]
    constructor
    · linarith [show 0 < min 1 (Φ^2-1) from lt_min zero_lt_one (by nlinarith)]
    · nlinarith [min_le_right (1:ℝ) (Φ^2-1)]
  obtain ⟨m,hm,hc'⟩ := metric_enlargement (n := n) A Z hZ hz hΦ
    (by rw [Fintype.card_coe]; exact hL.le.trans hc) (by omega) he
  obtain ⟨Y,hY⟩ := metric_attained A Z he
  let W := fun a x => if ha : a ∈ off k then Y ⟨(a,x),hv _ ha x⟩ else 0
  have hw (a) (ha : a ∈ off k) (x) : W a x = Y ⟨_,hv _ ha x⟩ := by simp [W,ha]
  refine ⟨m,hm,le_trans (h ε he he' _ W ?_ ?_) (Nat.cast_le.mpr hc')⟩
  · intro a ha x b y hy
    by_cases hne : (b,y) = (a,x)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hne
      simp [energy,pair]
    have hl := hard_link T hy hne
    have hb := link_member hT ht ha hl
    rw [hw _ ha,hw _ hb]
    exact (hY ⟨_,hv _ ha x⟩ ⟨_,hv _ hb y⟩ ((hA _ _).mpr hl)).1
      ((hf _ _).mpr (hard_same hy).symm)
  · intro a ha x b y hl _
    have hb := link_member hT ht ha hl
    rw [hw _ ha,hw _ hb]
    exact (hY ⟨_,hv _ ha x⟩ ⟨_,hv _ hb y⟩ ((hA _ _).mpr hl)).2

end BoundaryDomains.Bounds.Worst
