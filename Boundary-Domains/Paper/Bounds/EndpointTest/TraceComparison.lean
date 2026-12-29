import Paper.Bounds.EndpointTest.SpectralRatio
import Paper.Bounds.EndpointTest.SoftPrice
import Paper.Bounds.EndpointTest.UpperMoney

/-! # Vanishing trace detects the approximate endpoint -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem trace_nonnegative [Fintype V] (h : Setup G b k n t) (hk : 0 < k)
    (hm : Measured F G b k n t p P) : 0 ≤ mass P := by
  obtain ⟨s,Z,_,_,_,_,he⟩ := decode_compression h hk hm
  rw [he]
  exact div_nonneg (hs_nonneg _) (by positivity)

theorem soft_trace [Fintype V] (h : Setup G b k n t) (hb : 0 < b)
    (hk : 0 < k) (hp : p.Prime) (ha : (k : ℝ)/b ≤ soft .complex G)
    (hc : ∀ d (P : Square d), Measured F G b k n t p P → y ≤ mass P) :
    y ≤ 0 := by
  let u (x : ℝ) := (2*((Fintype.card (Edge G) : ℝ)*b^2*k^2*x^2)^2 +
    2*((k : ℝ)^2*(x/((k : ℝ)/b)))) / ((t+2 : ℝ)*k^2)
  have hu : Continuous u := by unfold u; fun_prop
  have hu' : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := hu.continuousWithinAt.tendsto
  rw [show u 0 = 0 by simp [u]] at hu'
  apply ge_of_tendsto hu'
  exact eventually_mem_nhdsWithin.mono (fun _ hx => soft_mass_bound h hb hk hp ha hc hx)

theorem trace_comparison [Fintype V] [Nonempty V] (h : Setup G b k n t) (hb : 0 < b)
    (hk : 0 < k) (hp : p.Prime) (F : Coeff) :
    sInf (traceSet F G b k n t p) = 0 ↔ (k : ℝ)/b ≤ soft .complex G := by
  obtain ⟨d,P,ha,_⟩ := measured_nonempty h hb hk F p
  have hn : (traceSet F G b k n t p).Nonempty := ⟨_,d,P,ha,rfl⟩
  refine ⟨recover_soft h hb hk hn,fun hz => IsGLB.csInf_eq ?_ hn⟩
  constructor
  · rintro _ ⟨_,_,hu,rfl⟩
    exact trace_nonnegative h hk hu
  · intro y hy
    exact soft_trace (F := F) h hb hk hp hz (fun m Q hq => hy ⟨m,Q,hq,rfl⟩)

end BoundaryDomains.Bounds.Capacity
