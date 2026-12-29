import Statement.Inverse.Cubic.ThreadGraph
import Theoretical.Inverse.Segments.TubeExtend

/-! # Extending a projection table without enlarging the tolerance -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

variable {slot : V → Fin (n+1)} {L : Table V d}

theorem thread_extend (slot : V → Fin (n+1)) (h : Fits F G.Adj z L) (hz : 0 ≤ z) :
    Fits F (thread G slot).Adj z (fun p => fillPath n (L p.1) p.2) := by
  have hl (x : V) := fill_fits (h.proj x) (h.coeff x) hz n
  refine ⟨fun x => (hl x.1).proj _,fun x => (hl x.1).coeff _,?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ (⟨e,a⟩|⟨g,f,b⟩)
  · change x = y at e
    subst y
    exact (hl x).edge i j a
  · change i = evenSite (slot y) at f
    change j = evenSite (slot x) at b
    subst i j
    exact h.edge x y g

theorem thread_restrict {L : Table (V × Site n) d}
    (h : Fits F (thread G slot).Adj z L) (x : V) :
    Fits F (chain n).Adj z (fun i => L (x,i)) :=
  ⟨fun _ => h.proj _,fun _ => h.coeff _,fun i j e => h.edge (x,i) (x,j) (.inl ⟨rfl,e⟩)⟩

theorem thread_rank [Fintype V] (h : ∀ v, IsProjection (L v)) (n : ℕ) :
    totalRank (fun p : V × Site n => fillPath n (L p.1) p.2) =
      totalRank L + (Fintype.card V*n)*d := by
  rw [totalRank,Fintype.sum_prod_type]
  change ∑ v, totalRank (fillPath n (L v)) = _
  simp only [fun v => fill_rank (h v) n,sum_add_distrib,sum_const,card_univ,smul_eq_mul,
    mul_assoc]
  rfl

end BoundaryDomains.Cubic
