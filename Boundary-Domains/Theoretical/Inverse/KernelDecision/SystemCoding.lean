import Theoretical.Inverse.KernelDecision.LetterCoding

/-! # Encoding rational systems without increasing the word-length bound -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem spell_term (l : ℕ) (q : ℚ) (w : Wrd (Fin k)) (hw : w.length ≤ l) :
    ∃ b, ∀ j m p i a, lookup (lookup p i) a = b →
      coeff (k,l,j,m,p) i a = q ∧ prefixWord (k,l,j,m,p) i a l = w := by
  obtain ⟨f,hf⟩ := spell_word l w hw
  obtain ⟨u,hu⟩ := Alphabet.onto q
  obtain ⟨b,hb⟩ := lookup_onto l f
  refine ⟨Nat.pair u b,?_⟩
  intro j m p i a he
  constructor
  · simp only [coeff,get,he,lookup,Nat.unpair_pair,hu]
  · apply hf
    intro s hs
    simp only [get,he,lookup,Nat.unpair_pair,hb s hs]

theorem encode_system (l : ℕ) (q : Fin j → Fin m → ℚ) (w : Fin j → Fin m → Wrd (Fin k))
    (hw : ∀ i a, (w i a).length ≤ l) :
    ∃ p, ∀ i : Fin j, system (k,l,j,m,p) i =
      List.ofFn fun a : Fin m => ((q i a : ℂ),w i a) := by
  choose b hb using fun i a => spell_term l (q i a) (w i a) (hw i a)
  choose c hc using fun i => lookup_finite (b i)
  obtain ⟨p,hp⟩ := lookup_finite c
  refine ⟨p,?_⟩
  intro i
  apply congrArg List.ofFn
  funext a
  obtain ⟨hf,hw'⟩ := hb i a j m p i a (by rw [hp,hc])
  exact Prod.ext (congrArg (fun r : ℚ => (r:ℂ)) hf) hw'

end BoundaryDomains.KernelDecision
