import Paper.Inverse.EffectiveProgram.CodedEndpoints

/-! # All costs on the computed graph at a common cutoff -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open scoped Classical

open Compiler.SharpCode Compiler Short Program Factor

variable {V J : Type} [Fintype V] [Fintype J] [Encodable V] [Encodable J]
  [IndexOrder J]

theorem describe_bounds (f : J → Expr V)
    (S : J → Network V) (hS : S = equations f) (c : ∀ j, Encodable (S j).Aux)
    {m : ℕ} {z : ℝ} (hm : 0 < m) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
    let p := describe S c
    let K := factor f * 2^107
    price .complex f m (K*z) ≤
        (p.countValue:ℝ) - optimum .complex p.diagram.G.Adj (11*m) z ∧
      (p.countValue:ℝ) - optimum .complex p.diagram.G.Adj (11*m) z ≤
        price .complex f m (z/K) := by
  subst S
  let p := describe (equations f) c
  have hq : p.countValue = Compiler.quota p.table (2^240) :=
    budget_eq p.index (Equiv.refl _) p.table _
  have he : optimum .complex p.diagram.G.Adj (11*m) z =
      optimum .complex (sharpGraph p.table (2^240)) (11*m) z :=
    output_optimum p.index (Equiv.refl _) p.table _ _ _ _
  dsimp only
  rw [hq,he]
  exact compile_complex f p.table (fun j => numbered_row f j) hm hz ht

theorem Input.window_bounds (A : Input) :
    A.diagram.n = 11*A.quota ∧ 1 ≤ factor A.expr * 2^107 ∧
      ∀ m : ℕ, 0 < m → ∀ z : ℝ, 0 ≤ z → z ≤ 1/2^102 →
        price .complex A.expr m (factor A.expr*2^107*z) ≤
          (A.quota:ℝ) - optimum .complex A.diagram.G.Adj (11*m) z ∧
        (A.quota:ℝ) - optimum .complex A.diagram.G.Adj (11*m) z ≤
          price .complex A.expr m (z/(factor A.expr*2^107)) := by
  refine ⟨order_eq A.shorten.index (Equiv.refl _) A.shorten.table _,
    compiler_factor A.expr,fun _ hm _ hz ht => ?_⟩
  let := byCode A.J
  let := Encodable.decidableEqOfEncodable A.V
  exact describe_bounds A.expr _ (circuits_eq A.expr)
    (fun j => rowCircuitCode (A.expr j)) hm hz ht

theorem Input.compilation_estimates (siegel : SiegelFourSquares) (A : Input) :
    let K := factor A.expr * 2^107
    A.diagram.n = 11*A.quota ∧ 1 ≤ K ∧
    (∀ m : ℕ, 0 < m → ∀ z : ℝ, 0 ≤ z → z ≤ 1/2^102 →
      price .complex A.expr m (K*z) ≤
        (A.quota:ℝ) - optimum .complex A.diagram.G.Adj (11*m) z ∧
      (A.quota:ℝ) - optimum .complex A.diagram.G.Adj (11*m) z ≤
        price .complex A.expr m (z/K)) ∧
    strict .rational A.diagram.G.Adj ≤ (A.quota:ℝ) - best .rational A.expr 0 ∧
    ∀ m : ℕ, 0 < m → (A.quota:ℝ) - optimum .rational A.diagram.G.Adj (88*m) 0 ≤
      price .rational A.expr m 0 := by
  obtain ⟨hn,hk,hc⟩ := A.window_bounds
  obtain ⟨_,_,hc'⟩ := (A.build_spec siegel).1
  refine ⟨hn,hk,hc,?_,fun m hm => ?_⟩
  · linarith [hc'.strictValue .rational]
  rw [show 88*m = 11*(m*multiplier .rational) by rw [multiplier]; omega]
  exact hc'.strictWrite _ m hm

end BoundaryDomains.CodeGraph
