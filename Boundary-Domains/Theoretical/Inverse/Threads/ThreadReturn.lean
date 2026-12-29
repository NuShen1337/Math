import Theoretical.Inverse.Threads.ThreadTables
import Theoretical.Inverse.Segments.PrefixMove
import Theoretical.Inverse.Segments.TubeRead

/-! # Reading the same subspace at every incident edge -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

theorem thread_return [Fintype V] {slot : V → Fin (n+1)} {L : Table (V × Site n) d}
    (h : Fits F (thread G slot).Adj z L) (hz : 0 ≤ z) (hw : z ≤ width n) :
    ∃ M : Table V d, Fits F G.Adj (penalty n*z) M ∧
      totalRank L ≤ totalRank M+(Fintype.card V*n)*d := by
  choose M hp hc hr ht using fun v => chain_read (thread_restrict h v) hz hw
  refine ⟨M,⟨hp,hc,?_⟩,?_⟩
  · intro x y e
    obtain ⟨U,hu,h₁⟩ := ht x (slot y)
    obtain ⟨X,hx,h₂⟩ := ht y (slot x)
    exact pull_edge (h.proj _) (h.proj _) (hp x) (hp y) hu hx h₁ h₂
      (h.edge (x,evenSite (slot y)) (y,evenSite (slot x)) (.inr ⟨e,rfl,rfl⟩)) hz
  have hh := sum_le_sum (s:=univ) fun v _ => hr v
  simpa only [totalRank,Fintype.sum_prod_type,sum_add_distrib,sum_const,card_univ,
    smul_eq_mul,mul_assoc] using hh

end BoundaryDomains.Cubic
