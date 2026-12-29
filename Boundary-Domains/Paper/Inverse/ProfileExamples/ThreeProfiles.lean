import Theoretical.Inverse.ProfileExamples.LargeHeight
import Theoretical.Inverse.ProfileExamples.PowerDepth
import Theoretical.Inverse.ProfileExamples.OddOrders
import Paper.Inverse.OrderWindow.WindowTerms

/-! # The actual threshold on three infinite families of physical orders -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Clock
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {L : Curve}
  {F : Coeff} {z c C : ℝ} {d j Q : ℕ}

theorem dyadic_orders (h : ProfileLaw L G Q c C) (F : Coeff) (hj : 0 < j) :
    L.depthCost j < L.heightCost (2^j) ∧
    c*L.heightCost (2^j) ≤ threshold F G Q (11*2^j) ∧
    threshold F G Q (11*2^j) ≤ C*L.heightCost (2^j) ∧
    Reaches F G.Adj (C*L.heightCost (2^j)) Q (11*2^j) := by
  refine ⟨power_height L hj,?_⟩
  have hs := fixed_threshold h F (by positivity : 0 < 11*2^j)
  rwa [power_profile] at hs

theorem sparse_orders (h : ProfileLaw L G Q c C) (F : Coeff) (hj : 8 ≤ j) :
    let d := 2^j * (2^(j^3)+1)
    L.heightCost d < L.depthCost j ∧
    c*L.depthCost j ≤ threshold F G Q (11*d) ∧
    threshold F G Q (11*d) ≤ C*L.depthCost j ∧
    Reaches F G.Adj (C*L.depthCost j) Q (11*d) := by
  refine ⟨sparse_height L hj,?_⟩
  have hs := fixed_threshold h F (by positivity : 0 < 11*(2^j * (2^(j^3)+1)))
  rwa [sparse_profile L hj] at hs

theorem odd_orders (h : ProfileLaw L G Q c C) (F : Coeff) (hd : 0 < d)
    (ho : ¬2 ∣ d) :
    c ≤ threshold F G Q (11*d) ∧
    ∀ z : ℝ, 0 ≤ z → z < c → ¬Reaches F G.Adj z Q (11*d) := by
  have hl := (fixed_threshold h F (by positivity : 0 < 11*d)).1
  rw [odd_profile L hd ho,mul_one] at hl
  refine ⟨hl,fun z hz ht hr => ?_⟩
  have hm := h.lower hz hr
  rw [odd_profile L hd ho,mul_one] at hm
  exact ht.not_ge hm

end BoundaryDomains.Joint
