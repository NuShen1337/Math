import Theoretical.Inverse.FactorDimension.FactorModel
import Paper.Inverse.Transfer.PolynomialMap
import Paper.Inverse.TraceAlgebra.SupportFormula
import Theoretical.Inverse.SimultaneousTests.TestOptimization

/-! # One factor and one simultaneous family of compressed tests -/

noncomputable section
namespace BoundaryDomains.Simultaneous

open Finset Filter Topology
open scoped Classical ComplexOrder

open Free Program RankRing
variable {I J V : Type} {d : ℕ}

open Tracial

theorem product_costs [Fintype J] (L : J → Expr V) (w : Ultrafilter ℕ)
    (D : Scale (Product w)) (ht : ∀ X, D.tr X = (tau w X).re) :
    chargesAt D L = traceValues w L := by
  have hsup (Y : Product w) : Supports Y (D.rs Y) :=
    ⟨sa (D.proj _),sq (D.proj _),D.fixed _,D.kills _⟩
  ext t
  constructor
  · rintro ⟨X,hx,rfl⟩
    refine ⟨X,fun j => D.rs (polynomial X (L j)),hx,(fun j => hsup _),?_⟩
    simp only [source_value,Scale.rk,ht]
  · rintro ⟨X,P,hx,hp,rfl⟩
    refine ⟨X,hx,sum_congr rfl fun j _ => ?_⟩
    rw [source_value,Scale.rk,ht,(hsup _).unique (hp j)]

theorem limiting_value [Fintype I] [Fintype J] (l r : J → I) (M : J → Expr V)
    (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop) :
    IsGreatest (rewards (fun X => (tau w X).re) l r M)
      ((Fintype.card I:ℝ) - limiting .complex (coupled l r M)) := by
  obtain ⟨D,ht,_⟩ := factor_model (fixed_factor w hw)
  have hl := support_formula (coupled l r M) w hw
  rw [← product_costs _ _ D ht] at hl
  rw [← funext ht]
  exact optimum_tests D hl

end BoundaryDomains.Simultaneous
