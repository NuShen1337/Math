import Theoretical.Inverse.Joining.JoinedTable

/-! # The contribution of the completing copies is additive -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

variable [Fintype V] {M : Pairs n}

theorem joined_rank (L : Table (Completion G (Site n)) d) :
    totalRank L = totalRank (fun v => L (.inl v)) +
      ∑ s : Socket G, totalRank (fun i => L (.inr (s,i))) := by
  simp only [totalRank,Fintype.sum_sum_type,Fintype.sum_prod_type]

theorem ports_rank (G : SimpleGraph V) (L : Table V d) (n : ℕ) :
    totalRank (Sum.elim L (fun x : Socket G × Site n => Cycle.independent n d x.2)) =
      totalRank L+(Fintype.card (Socket G)*n)*d := by
  have h := (port_assignment (∅ : Pairs n) .complex d (le_refl (0:ℝ))).2.2
  rw [joined_rank (G:=G)]
  simp only [Sum.elim_inl,Sum.elim_inr,h,sum_const,card_univ,smul_eq_mul,mul_assoc]

theorem ports_bound {L : Table (Completion G (Site n)) d} (hn : 0 < n)
    (h : Fits F (joinPorts G (withPairs M) (port n)).Adj z L) (hz : z < Cycle.jump n) :
    totalRank L ≤ totalRank (fun v => L (.inl v))+(Fintype.card (Socket G)*n)*d := by
  rw [joined_rank]
  apply Nat.add_le_add_left
  have hh := sum_le_sum (s:=univ) fun s _ => port_cap hn (at_socket h s) hz
  simpa only [sum_const,card_univ,smul_eq_mul,mul_assoc] using hh

end BoundaryDomains.Cubic
