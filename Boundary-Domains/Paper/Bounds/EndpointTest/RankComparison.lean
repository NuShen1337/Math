import Paper.Bounds.EndpointTest.LowerMoney
import Paper.Bounds.EndpointTest.UpperMoney
import Theoretical.Bounds.Placement.FieldMask

/-! # The two infima governed by the strict endpoint -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem rank_comparison [Fintype V] (h : Setup G b k n t) (hb : 0 < b) (hk : 0 < k)
    (F : Coeff) (p : ℕ) :
    sInf (rankSet F G b k n t p) = benchmark F G b k t ∧
    sInf (coordSet F G b k n t p) = benchmark F G b k t := by
  obtain ⟨d,P,ha,hp⟩ := measured_nonempty h hb hk F p
  constructor
  · have hn : (rankSet F G b k n t p).Nonempty := ⟨_,d,P,ha,rfl⟩
    apply IsGLB.csInf_eq _ hn
    constructor
    · rintro _ ⟨_,_,hu,rfl⟩
      exact lower_rank h hb hk hu
    · intro y hy
      exact coord_upper (p := p) h hb hk (fun m Q hq _ => hy ⟨m,Q,hq,rfl⟩)
  · have hn : (coordSet F G b k n t p).Nonempty := ⟨_,d,P,ha,hp,rfl⟩
    apply IsGLB.csInf_eq _ hn
    constructor
    · rintro _ ⟨_,_,hu,hc,rfl⟩
      rw [coordinate_mass hc]
      exact lower_rank h hb hk hu
    · intro y hy
      exact coord_upper (p := p) h hb hk (fun m Q hq hc => hy ⟨m,Q,hq,hc,(coordinate_mass hc).symm⟩)

end BoundaryDomains.Bounds.Capacity
