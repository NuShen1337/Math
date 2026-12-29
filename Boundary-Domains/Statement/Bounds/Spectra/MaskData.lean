import Statement.Bounds.Spectra.SpectralData

/-! # A common shift for all the blocks on tested pairs -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

def cell (e : (Σ v, Fin (r v)) ≃ Fin n) (v : V) :=
  insertBlock e v * (insertBlock e v)ᴴ

def masked [Fintype V] (E : V → V → Prop)
    (e : (Σ v, Fin (r v)) ≃ Fin n) (H : Square n) :=
  ∑ v, ∑ u, if E v u then cell e v * H * cell e u else 0

def clean [Fintype V] (E : V → V → Prop)
    (e : (Σ v, Fin (r v)) ≃ Fin n) (H : Square n) (x : ℝ) :=
  (1 + x)⁻¹ • (H + (x • (1 : Square n) - masked E e H))

def degree [Fintype V] (E : V → V → Prop) (v : V) :=
  (Finset.univ.filter fun u => E v u).card

end BoundaryDomains.Bounds.Spectral
