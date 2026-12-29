import Statement.Inverse.Cubic.JoinedCubic
import Theoretical.Inverse.Port.PortTable

/-! # Reading and extending tables at the bridge ports -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

variable [Fintype V] {M : Pairs n}

theorem at_base {L : Table (Completion G (Site n)) d}
    (h : Fits F (joinPorts G (withPairs M) (port n)).Adj z L) :
    Fits F G.Adj z (fun v => L (.inl v)) :=
  ⟨fun _ => h.proj _,fun _ => h.coeff _,fun x y e => h.edge (.inl x) (.inl y) e⟩

theorem at_socket {L : Table (Completion G (Site n)) d}
    (h : Fits F (joinPorts G (withPairs M) (port n)).Adj z L) (s : Socket G) :
    Fits F (withPairs M).Adj z (fun v => L (.inr (s,v))) :=
  ⟨fun _ => h.proj _,fun _ => h.coeff _,
    fun x y e => h.edge (.inr (s,x)) (.inr (s,y)) ⟨rfl,e⟩⟩

theorem fill_ports (M : Pairs n) {L : Table V d} (h : Fits F G.Adj z L) (hz : 0 ≤ z) :
    Fits F (joinPorts G (withPairs M) (port n)).Adj z
      (Sum.elim L (fun x => Cycle.independent n d x.2)) := by
  obtain ⟨hp,he,_⟩ := port_assignment M F d hz
  constructor
  · rintro (i|i)
    · exact h.proj _
    exact hp.proj _
  · rintro (i|i)
    · exact h.coeff _
    exact hp.coeff _
  rintro (x|x) (y|y) e
  · exact h.edge x y e
  · simpa only [Sum.elim_inl,Sum.elim_inr,e.2,he,mul_zero,norm_zero] using hz
  · simpa only [Sum.elim_inl,Sum.elim_inr,e.2,he,zero_mul,norm_zero] using hz
  exact hp.edge _ _ e.2

end BoundaryDomains.Cubic
