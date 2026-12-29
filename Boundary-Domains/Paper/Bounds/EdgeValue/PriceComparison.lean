import Theoretical.Bounds.EdgeValue.PriceGraph
import Paper.Bounds.EndpointTest.RankComparison

/-! # Both price functions have the same infimum as normalized rank -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

variable [Fintype V] {H : Tariff G b k n}

theorem squeeze_price (hs : Setup G b k n t) (hb : 0 < b) (hk : 0 < k)
    (hh : Priced F G b k n t p H) {f : ℝ → ℝ → ℝ}
    (hx : ∀ d (T : Table (Board G b k n) d), Valid F G b k n t p T →
      rankValue (reading G b k n t T) ≤ f (mass (reading G b k n t T)) (H d T) ∧
      f (mass (reading G b k n t T)) (H d T) ≤ mass (reading G b k n t T) + H d T) :
    sInf (amounts F G b k n t p H f) = benchmark F G b k t := by
  obtain ⟨d,P,ha,_⟩ := measured_nonempty hs hb hk F p
  obtain ⟨T,hv,_⟩ := ha.lift
  have hn : (amounts F G b k n t p H f).Nonempty := ⟨_,d,T,hv,rfl⟩
  apply IsGLB.csInf_eq _ hn
  constructor
  · rintro _ ⟨_,U,hu,rfl⟩
    exact (lower_rank hs hb hk hu.measured).trans (hx _ U hu).1
  · intro z hz
    apply coord_upper (p := p) hs hb hk
    intro m Q hm hc
    obtain ⟨U,hu,rfl⟩ := hm.lift
    have h₀ := (hh _ U hu).2 hc
    apply le_trans (hz ⟨m,U,hu,rfl⟩)
    exact (hx _ U hu).2.trans (by rw [h₀,add_zero,coordinate_mass hc])

theorem price_comparison (hs : Setup G b k n t) (hb : 0 < b) (hk : 0 < k)
    (hp : p.Prime) (hh : Priced F G b k n t p H) :
    sInf (amounts F G b k n t p H adjusted) = benchmark F G b k t ∧
    sInf (amounts F G b k n t p H (·+·)) = benchmark F G b k t := by
  refine ⟨squeeze_price hs hb hk hh (fun _ _ hv => hh.consequences hp hv),?_⟩
  apply squeeze_price hs hb hk hh
  intro d T hv
  have h := hh.consequences hp hv
  exact ⟨h.1.trans h.2,le_rfl⟩

end BoundaryDomains.Bounds.Capacity
