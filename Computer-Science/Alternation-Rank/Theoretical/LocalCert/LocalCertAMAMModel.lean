import Theoretical.Hierarchy.H2.H2LownessModel

open scoped BigOperators

namespace NPOracle.LocalCert

open Polynomial SATQueryCertificate RawSATBatch H2Lowness

/-- Uniform clocked 4-message public-coin (`AMAM`) protocol:
1. Arthur sends `a₁ : Transcript (r₁ |w|)`.
2. Merlin sends `y₁ : Transcript (m₁ |w|)`.
3. Arthur sends `a₂ : Transcript (r₂ |w|)`.
4. Merlin sends `y₂ : Transcript (m₂ |w|)`.
5. Verifier `V` deterministically outputs `[true]` or `[false]`. -/
structure AMAMProtocol where
  r₁ : Polynomial Nat
  m₁ : Polynomial Nat
  r₂ : Polynomial Nat
  m₂ : Polynomial Nat
  V : Generator

/-- Framed input passed to the 4-message verifier `P.V`. -/
def amamWord (P : AMAMProtocol) (w : List Bool)
    (a₁ : Transcript (P.r₁.eval w.length)) (y₁ : Transcript (P.m₁.eval w.length))
    (a₂ : Transcript (P.r₂.eval w.length)) (y₂ : Transcript (P.m₂.eval w.length)) : List Bool :=
  frame w (frame (List.ofFn a₁) (frame (List.ofFn y₁) (frame (List.ofFn a₂) (List.ofFn y₂))))

/-- Inner existential acceptance event after Arthur's second message `a₂`. -/
def amamInnerAccepts (P : AMAMProtocol) (w : List Bool)
    (a₁ : Transcript (P.r₁.eval w.length)) (y₁ : Transcript (P.m₁.eval w.length))
    (a₂ : Transcript (P.r₂.eval w.length)) : Prop :=
  ∃ y₂ : Transcript (P.m₂.eval w.length), P.V.generate (amamWord P w a₁ y₁ a₂ y₂) = [true]

/-- Real-valued inner acceptance probability `Pr_{a₂}[∃ y₂, V(w, a₁, y₁, a₂, y₂) = true]`. -/
noncomputable def amamInnerProb (P : AMAMProtocol) (w : List Bool)
    (a₁ : Transcript (P.r₁.eval w.length)) (y₁ : Transcript (P.m₁.eval w.length)) : ℝ :=
  (eventCount (Transcript (P.r₂.eval w.length)) (amamInnerAccepts P w a₁ y₁) : ℝ) /
    (Fintype.card (Transcript (P.r₂.eval w.length)) : ℝ)

/-- Optimal Merlin value after Arthur's first message `a₁`:
`sup_{y₁} Pr_{a₂}[∃ y₂, V(w, a₁, y₁, a₂, y₂) = true]`. -/
noncomputable def amamBestInner (P : AMAMProtocol) (w : List Bool)
    (a₁ : Transcript (P.r₁.eval w.length)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y₁ => amamInnerProb P w a₁ y₁)

/-- Overall optimal acceptance probability of the 4-message protocol `P` on input `w`:
`E_{a₁}[max_{y₁} Pr_{a₂}[∃ y₂, V(w, a₁, y₁, a₂, y₂) = true]]`. -/
noncomputable def amamValue (P : AMAMProtocol) (w : List Bool) : ℝ :=
  (∑ a₁ : Transcript (P.r₁.eval w.length), amamBestInner P w a₁) /
    (Fintype.card (Transcript (P.r₁.eval w.length)) : ℝ)

/-- Language accepted by an `AMAM` protocol with outer error `≤ eNum / eDen`
and inner error `≤ 1/3` (standard completeness/soundness gap whenever `2 * eNum < eDen`). -/
def InAMAMGap (eNum eDen : Nat) (L : List Bool → Prop) : Prop :=
  ∃ P : AMAMProtocol, ∀ w : List Bool,
    (L w →
      eDen * eventCount (Transcript (P.r₁.eval w.length)) (fun a₁ =>
        ¬ ∃ y₁, 3 * eventCount (Transcript (P.r₂.eval w.length))
          (fun a₂ => ¬ amamInnerAccepts P w a₁ y₁ a₂) ≤
          Fintype.card (Transcript (P.r₂.eval w.length))) ≤
        eNum * Fintype.card (Transcript (P.r₁.eval w.length))) ∧
    (¬ L w →
      eDen * eventCount (Transcript (P.r₁.eval w.length)) (fun a₁ =>
        ∃ y₁, Fintype.card (Transcript (P.r₂.eval w.length)) <
          3 * eventCount (Transcript (P.r₂.eval w.length))
            (amamInnerAccepts P w a₁ y₁)) ≤
        eNum * Fintype.card (Transcript (P.r₁.eval w.length)))

/-- Standard uniform clocked `AMAM` (`eNum = 1, eDen = 3`). -/
def InAMAM (L : List Bool → Prop) : Prop :=
  InAMAMGap 1 3 L

/-- Language accepted by an `AMAM` protocol with expected acceptance value
`≥ 1 - eNum / eDen` on YES inputs and `≤ eNum / eDen` on NO inputs. -/
def InAMAMValue (eNum eDen : Nat) (L : List Bool → Prop) : Prop :=
  ∃ P : AMAMProtocol, ∀ w : List Bool,
    (L w → 1 - (eNum : ℝ) / (eDen : ℝ) ≤ amamValue P w) ∧
    (¬ L w → amamValue P w ≤ (eNum : ℝ) / (eDen : ℝ))

end NPOracle.LocalCert
