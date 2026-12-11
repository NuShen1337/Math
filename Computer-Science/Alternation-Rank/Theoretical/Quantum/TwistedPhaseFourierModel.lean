import Theoretical.Quantum.TwistedPhaseGramModel
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open scoped BigOperators ComplexConjugate

namespace NPOracle.PhaseGram

variable {a : Nat}

/-- The Fourier angles of the periodic or antiperiodic shift. -/
noncomputable def twistedAngle (m : Nat) (j : Fin (a + 1)) : ℝ :=
  (2 * Real.pi * j.val + Real.pi * (m % 2 : ℕ)) / (a + 1)

noncomputable def twistedRoot (m : Nat) (j : Fin (a + 1)) : ℂ :=
  Complex.exp ((twistedAngle m j : ℂ) * Complex.I)

noncomputable def twistedTone (m : Nat) (j k : Fin (a + 1)) : ℂ :=
  twistedRoot m j ^ k.val

/-- The entries of a Gram matrix in the normalized twisted Fourier basis. -/
noncomputable def fourierEntry (m : Nat) (j k : Fin (a + 1)) :
    (Fin (a + 1) → Fin (a + 1) → ℂ) →ₗ[ℂ] ℂ where
  toFun G := (↑((a + 1 : ℕ)) : ℂ)⁻¹ *
    ∑ i, ∑ l, conj (twistedTone m j i) * G i l * twistedTone m k l
  map_add' X Y := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [show ∀ i l : Fin (a + 1), conj (twistedTone m j i) * (c * X i l) * twistedTone m k l =
      c * (conj (twistedTone m j i) * X i l * twistedTone m k l) from fun i l => by ring,
      ← Finset.mul_sum]
    ring

noncomputable def wordSpectrum (m : Nat) (w : Fin (a + 1) → Bool) (j : Fin (a + 1)) : ℝ :=
  ‖∑ i, conj (twistedTone m j i) * (sign (w i) : ℂ)‖ ^ 2 / (a + 1)

/-- The normalized coordinate vector of one twisted Fourier frequency. -/
noncomputable def fourierVector (m : Nat) (j : Fin (a + 1)) : EuclideanSpace ℂ (Fin (a + 1)) :=
  WithLp.toLp 2 fun i => ((Real.sqrt (a + 1))⁻¹ : ℝ) * twistedTone m j i

end NPOracle.PhaseGram
