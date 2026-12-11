import Theoretical.Rank.RankProgramModel
import Theoretical.Witness.ProbabilityModel

namespace NPOracle.Baseline

open BitEmit Polynomial

section
variable {Ω W : Type} [Fintype Ω]
noncomputable def rate (R : Ω → W → Prop) : ℝ :=
  (eventCount Ω (fun z => ∃ w, R z w) : ℝ) / Fintype.card Ω
end

/-- The same verifier checks both claims. The prover sees all public bits
before selecting a certificate. -/
def PublicCoin (truth : List Bool → Bool) : Prop :=
  ∃ (coins cert : Nat → Nat) (V : (w : List Bool) → Bool →
      Transcript (coins w.length) → Transcript (cert w.length) → Prop),
    (∃ p : Polynomial Nat, coins = p.eval) ∧ (∃ q : Polynomial Nat, cert = q.eval) ∧
    (∀ {X : Type} {s : X → List Bool} (w : X → List Bool) (b : X → Bool)
      (t : ∀ x, Transcript (coins (w x).length)) (e : ∀ x, Transcript (cert (w x).length)),
      Writes s w → Tests s b → Writes s (fun x => List.ofFn (t x)) →
      Writes s (fun x => List.ofFn (e x)) → Checks s (fun x => V (w x) (b x) (t x) (e x))) ∧
    ∀ w : List Bool,
      3 * eventCount (Transcript (coins w.length)) (fun t => ¬∃ e, V w (truth w) t e) ≤
        Fintype.card (Transcript (coins w.length)) ∧
      3 * eventCount (Transcript (coins w.length)) (fun t => ∃ e, V w (!(truth w)) t e) ≤
        Fintype.card (Transcript (coins w.length))

variable {n l : Polynomial Nat}
  (R : (w : List Bool) → Bool → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)

def Clocked : Prop :=
  ∀ {X : Type} {s : X → List Bool} (w : X → List Bool) (b : X → Bool)
    (x : ∀ i, Transcript (n.eval (w i).length)) (y : ∀ i, Transcript (l.eval (w i).length)),
    Writes s w → Tests s b → Writes s (fun i => List.ofFn (x i)) →
    Writes s (fun i => List.ofFn (y i)) → Checks s (fun i => R (w i) (b i) (x i) (y i))


def AdvisedCoin (truth : List Bool → Bool) : Prop :=
  ∃ (a : Polynomial Nat) (coins cert : Nat → Nat)
    (V : (w : List Bool) → List Bool → Bool →
      Transcript (coins w.length) → Transcript (cert w.length) → Prop),
    (∃ p : Polynomial Nat, coins = p.eval) ∧ (∃ q : Polynomial Nat, cert = q.eval) ∧
    (∀ {X : Type} {s : X → List Bool} (w row : X → List Bool) (b : X → Bool)
      (t : ∀ x, Transcript (coins (w x).length)) (e : ∀ x, Transcript (cert (w x).length)),
      Writes s w → Writes s row → Tests s b → Writes s (fun x => List.ofFn (t x)) →
      Writes s (fun x => List.ofFn (e x)) → Checks s (fun x => V (w x) (row x) (b x) (t x) (e x))) ∧
    ∀ i, ∃ row : List Bool, row.length ≤ a.eval i ∧ ∀ w : List Bool, w.length = i →
      3 * eventCount (Transcript (coins w.length)) (fun t => ¬∃ e, V w row (truth w) t e) ≤
        Fintype.card (Transcript (coins w.length)) ∧
      3 * eventCount (Transcript (coins w.length)) (fun t => ∃ e, V w row (!(truth w)) t e) ≤
        Fintype.card (Transcript (coins w.length))

end NPOracle.Baseline
