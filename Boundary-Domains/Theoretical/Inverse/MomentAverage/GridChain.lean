import Theoretical.Inverse.MomentAverage.RefineChain
import Statement.Inverse.MomentAverage.TraceGrid

/-! # Choosing all equal-trace boundaries compatible with a finite chain -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem FiniteFactor.grid_chain (F : FiniteFactor τ) (hn : 0 < n)
    (s : Finset R) (hp : ∀ P ∈ s, IsStarProjection P)
    (hc : ∀ P ∈ s, ∀ Q ∈ s, P ≤ Q ∨ Q ≤ P) :
    ∃ D : TraceGrid τ n, ∀ P ∈ s, ∀ i ≤ n, P ≤ D.level i ∨ D.level i ≤ P := by
  let u := insert 0 (insert 1 s)
  have hpu : ∀ P ∈ u, IsStarProjection P := by
    simp only [u,forall_mem_insert]
    exact ⟨.zero _,.one _,hp⟩
  have hcu : ∀ P ∈ u, ∀ Q ∈ u, P ≤ Q ∨ Q ≤ P := by
    intro P hP Q hQ
    have p := hpu _ hP
    have q := hpu _ hQ
    simp only [u,mem_insert] at hP hQ
    rcases hP with rfl|rfl|hP
    · exact .inl q.nonneg
    · exact .inr q.le_one
    rcases hQ with rfl|rfl|hQ
    · exact .inr p.nonneg
    · exact .inl p.le_one
    exact hc _ hP _ hQ
  let T := (range (n+1)).image (fun i : ℕ => (i:ℝ)/(n:ℝ))
  have ht : ∀ t ∈ T, 0 ≤ t ∧ t ≤ 1 := by
    intro t h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    refine ⟨by positivity,(div_le_one (by positivity : 0 < (n:ℝ))).mpr ?_⟩
    exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨v,hv,hp',hc',he⟩ := F.refine_chain u (by simp [u]) (by simp [u]) hpu hcu T ht
  have hQ : ∀ i : ℕ, ∃ X, i ≤ n → X ∈ v ∧ (τ X).re = i/(n:ℝ) := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨X,hX⟩ := he _ (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
      exact ⟨X,fun _ => hX⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose Q hQ using hQ
  have pr (i) (h : i ≤ n) := hp' _ (hQ i h).1
  refine ⟨⟨Q,pr,fun i h => (hQ i h).2,?_,?_,?_⟩,?_⟩
  · intro i j hij hj
    have hi := hij.trans hj
    apply F.trace_order (pr _ hi) (pr _ hj) (hc' _ (hQ _ hi).1 _ (hQ _ hj).1)
    rw [(hQ _ hi).2,(hQ _ hj).2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  · have p := pr 0 (by omega)
    apply Eq.symm
    apply F.trace_proj_eq (.zero _) p p.nonneg
    rw [(hQ _ (by omega : 0 ≤ n)).2]
    have z : τ 0 = 0 := by simpa using F.normalized 0
    simp [z]
  · have p := pr n le_rfl
    apply F.trace_proj_eq p (.one _) p.le_one
    have h1 : τ 1 = 1 := by simpa using F.normalized 1
    rw [h1,(hQ n le_rfl).2,div_self (by positivity : (n:ℝ) ≠ 0),Complex.one_re]
  · intro P hP i hi
    exact hc' _ (hv (mem_insert_of_mem (mem_insert_of_mem hP))) _ (hQ i hi).1

end BoundaryDomains.Tracial
