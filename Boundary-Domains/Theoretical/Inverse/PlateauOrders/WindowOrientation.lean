import Statement.Inverse.Construction.SlopeData
import Statement.Inverse.Programs.ProgramData
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Count each undirected edge once in the quadratic window -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} {G : SimpleGraph V} {E : V → V → Prop} {i : Aggregation}
  {d n l : ℕ} {P : Table V d} {Q : Table V n} {x z q δ a b t : ℝ}

theorem overlap_hs (hp : ∀ v, IsProjection (P v)) (u v : V) :
    overlap P (u,v) = Program.hsSquare (P u * P v) := by
  rw [overlap,Program.hsSquare,conjTranspose_mul,(hp u).hermitian,(hp v).hermitian,
    ← Matrix.mul_assoc,Matrix.mul_assoc (P v) (P u) (P u),(hp u).idem,
    trace_mul_comm (P v * P u) (P v),← Matrix.mul_assoc,(hp v).idem,trace_mul_comm]

theorem orientation_count [Fintype V] (G : SimpleGraph V) :
    ∃ E : V → V → Prop, (∀ u v, G.Adj u v ↔ E u v ∨ E v u) ∧
      (∀ u v, E u v → ¬ E v u) ∧ (edges E).card = G.edgeFinset.card := by
  let f := Fintype.equivFin V
  let r := fun u v => G.Adj u v ∧ f u < f v
  have split (u v : V) : G.Adj u v ↔ r u v ∨ r v u := by
    constructor
    · intro h
      rcases lt_or_gt_of_ne (f.injective.ne h.ne) with huv|hvu
      · exact Or.inl ⟨h,huv⟩
      · exact Or.inr ⟨h.symm,hvu⟩
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact h
      · exact h.symm
  have once (u v : V) (h : r u v) (h' : r v u) : False := lt_asymm h.2 h'.2
  refine ⟨r,split,once,?_⟩
  have he (u v : V) : (u,v) ∈ edges r ↔ r u v := by simp [edges]
  apply Finset.card_bij (fun e _ => s(e.1,e.2))
  · rintro ⟨u,v⟩ hu
    exact SimpleGraph.mem_edgeFinset.mpr ((he u v).mp hu).1
  · rintro ⟨u,v⟩ hu ⟨w,y⟩ hw hxy
    change s(u,v) = s(w,y) at hxy
    rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact (once u v ((he u v).mp hu) ((he v u).mp hw)).elim
  · intro e
    induction e using Sym2.inductionOn with
    | hf u v =>
      intro huv
      rcases (split u v).mp (SimpleGraph.mem_edgeFinset.mp huv) with huv|hvu
      · exact ⟨(u,v),(he u v).mpr huv,rfl⟩
      · exact ⟨(v,u),(he v u).mpr hvu,Sym2.eq_swap⟩

theorem orientation_scores [Fintype V] (h : ∀ u v, G.Adj u v ↔ E u v ∨ E v u)
    (F : Coeff) (d : ℕ) (z : ℝ) : scores F E d z = scores F G.Adj d z := by
  have hf (m : ℕ) (A : Table V m) : Fits F E z A ↔ Fits F G.Adj z A := by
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
  simp only [scores,hf]

theorem orientation_spectrum [Fintype V] (h : ∀ u v, G.Adj u v ↔ E u v ∨ E v u)
    (F : Coeff) (z : ℝ) : spectrum F E z = spectrum F G.Adj z := by
  simp only [spectrum,orientation_scores h]

theorem orientation_optimum [Fintype V] (h : ∀ u v, G.Adj u v ↔ E u v ∨ E v u)
    (F : Coeff) (d : ℕ) (z : ℝ) : optimum F E d z = optimum F G.Adj d z := by
  rw [optimum,orientation_scores h]
  rfl

end BoundaryDomains.Plateau
