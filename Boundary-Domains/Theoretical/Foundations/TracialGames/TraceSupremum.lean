import Theoretical.Foundations.TracialGames.TraceRestriction

/-! # Normalized matrix strategies and the synchronous supremum -/

noncomputable section
namespace BoundaryDomains.Effective

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

open Saturation

variable {m n d k : ℕ} {A : StarSubalgebra ℂ (Square d)} {G : Arena m n}

/-- The full matrix algebra with its normalized trace is one admissible choice. -/
def matrixState {d : ℕ} (hd : 0 < d) :
    FiniteTrace (⊤ : StarSubalgebra ℂ (Square d)) where
  value :=
    { toFun := fun X => X.val.trace / (d:ℂ)
      map_add' := fun X Y => by
        change (X.val+Y.val).trace / (d:ℂ) = _
        rw [trace_add,add_div]
      map_smul' := fun c X => by
        change (c • X.val).trace / (d:ℂ) = c • (X.val.trace / (d:ℂ))
        rw [trace_smul,smul_eq_mul,smul_eq_mul,mul_div_assoc] }
  unit := by
    change (1 : Square d).trace / (d:ℂ) = 1
    simp [hd.ne']
  cyclic := fun X Y => by
    change (X.val * Y.val).trace / (d:ℂ) = (Y.val * X.val).trace / (d:ℂ)
    rw [trace_mul_comm]
  adjoint := fun X => by
    change X.valᴴ.trace / (d:ℂ) = star (X.val.trace / (d:ℂ))
    rw [trace_conjTranspose,star_div₀,star_natCast]
  positive := fun X => by
    change 0 ≤ ((X.valᴴ * X.val).trace / (d:ℂ)).re
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
    exact div_nonneg (Bounds.energy_nonneg X.val) (by positivity)

theorem finitePlay_of_measurement {M : Strategy m n d} {o : Bool} (hd : 0 < d)
    (hm : Measurement M) (G : Arena m n)
    (hc : o = true → ∀ x y, (∃ a b, G.bad x y a b = true) →
      ∀ i j, Commute (M x i) (M y j)) :
    finitePlay G o (G.loss M) := by
  refine ⟨d,hd,⊤,matrixState hd,M,hm,fun _ _ => trivial,hc,trivial,?_⟩
  change ((rejection G M).trace / (d:ℂ)).re ≤ _
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,rejection_trace]

theorem finitePlay_of_table {M : Strategy m n d} (hd : 0 < d) (hm : Measurement M)
    (G : Arena m n) : finitePlay G false (G.loss M) :=
  finitePlay_of_measurement hd hm G (by simp)

theorem finitePlay.mono {o : Bool} {s t : ℝ} (h : finitePlay G o s) (hst : s ≤ t) :
    finitePlay G o t := by
  obtain ⟨d,hd,B,τ,M,hm,hi,hc,hy,hl⟩ := h
  exact ⟨d,hd,B,τ,M,hm,hi,hc,hy,hl.trans hst⟩

theorem not_fullSync_iff (G : Arena m n) :
    ¬fullSync G ↔ ∃ ε : ℝ, 0 < ε ∧ G.sound ε := by
  rw [fullSync_iff]
  constructor
  · intro h
    push Not at h
    obtain ⟨t,ht,hn⟩ := h
    refine ⟨t,ht,fun d hd M hm => le_of_not_gt fun hlt => ?_⟩
    exact hn ((finitePlay_of_table hd hm G).mono hlt.le)
  · rintro ⟨ε,he,hs⟩ h
    obtain ⟨d,hd,M,hm,_,ht⟩ := (h _ (half_pos he)).extract
    exact not_lt.mpr (hs d hd M hm) (ht.trans_lt (half_lt_self he))

end BoundaryDomains.Effective
