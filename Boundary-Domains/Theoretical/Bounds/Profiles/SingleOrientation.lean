import Statement.Bounds.Spectra.LossData
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # One charge for each undirected edge -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Matrix Plateau
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} {G : SimpleGraph V} {E : V → V → Prop}

theorem single_orientation [Fintype V] (G : SimpleGraph V) :
    ∃ E : V → V → Prop, (∀ u v, G.Adj u v ↔ E u v ∨ E v u) ∧
      ∀ u v, E u v → ¬ E v u := by
  let i := Fintype.equivFin V
  refine ⟨fun u v => G.Adj u v ∧ i u < i v,fun u v => ?_,fun _ _ h h' => ?_⟩
  · constructor
    · intro h
      rcases lt_or_gt_of_ne (i.injective.ne h.ne) with huv|hvu
      · exact Or.inl ⟨h,huv⟩
      · exact Or.inr ⟨h.symm,hvu⟩
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact h
      · exact h.symm
  · exact lt_asymm h.2 h'.2

theorem edge_count_once [Fintype V] (h : ∀ u v, G.Adj u v ↔ E u v ∨ E v u)
    (ha : ∀ u v, E u v → ¬ E v u) :
    (edges E).card = G.edgeFinset.card := by
  have he (u v : V) : (u,v) ∈ edges E ↔ E u v := by simp [edges]
  apply Finset.card_bij (fun e _ => s(e.1,e.2))
  · rintro ⟨u,v⟩ hu
    exact SimpleGraph.mem_edgeFinset.mpr ((h u v).mpr (Or.inl ((he u v).mp hu)))
  · rintro ⟨u,v⟩ hu ⟨w,y⟩ hw hxy
    change s(u,v) = s(w,y) at hxy
    rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact (ha u v ((he u v).mp hu) ((he v u).mp hw)).elim
  · intro e
    induction e using Sym2.inductionOn with
    | hf u v =>
      intro huv
      rcases (h u v).mp (SimpleGraph.mem_edgeFinset.mp huv) with huv|hvu
      · exact ⟨(u,v),(he u v).mpr huv,rfl⟩
      · exact ⟨(v,u),(he v u).mpr hvu,Sym2.eq_swap⟩

theorem single_fits (h : ∀ u v, G.Adj u v ↔ E u v ∨ E v u) (F : Coeff)
    {d : ℕ} (P : Table V d) (z : ℝ) : Fits F E z P ↔ Fits F G.Adj z P := by
  constructor
  · intro hp
    refine ⟨hp.proj,hp.coeff,fun u v huv => ?_⟩
    rcases (h u v).mp huv with he|he
    · exact hp.edge _ _ he
    · rw [← l2_opNorm_conjTranspose,conjTranspose_mul,(hp.proj u).hermitian,
        (hp.proj v).hermitian]
      exact hp.edge _ _ he
  · intro hp
    exact ⟨hp.proj,hp.coeff,fun u v huv => hp.edge u v ((h u v).mpr (.inl huv))⟩

theorem single_scores [Fintype V] (h : ∀ u v, G.Adj u v ↔ E u v ∨ E v u)
    (F : Coeff) (d : ℕ) (z : ℝ) : scores F E d z = scores F G.Adj d z := by
  simp only [scores,single_fits h]

theorem single_endpoints [Fintype V] (h : ∀ u v, G.Adj u v ↔ E u v ∨ E v u)
    (F : Coeff) : strict F E = strict F G.Adj ∧ soft F E = soft F G.Adj := by
  simp only [strict,soft,envelope,spectrum,single_scores h,and_self]

end BoundaryDomains.Bounds.Loss
