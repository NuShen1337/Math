import Statement.Inverse.DiagramInput.GraphJob
import Statement.Inverse.SoftReward.LabelAllocation

/-! # The ordered tests and the slot count of a game -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {q m l i j : ℕ} {G : Game n q} {f : ℕ → Mark} {T : ℕ → ℕ}
  {P Z W : Square d} {g : Core → Square d} {y : ℝ} {b : Bool}

def questionList (G : Game n q) (j : Fin q) :=
  ((G.answers j).sort (· ≤ ·)).map Fin.val

def certRow (G : Game n q) (a : G.cross) : Request :=
  .certify a.val.1.val a.val.2.val (G.check a).val (2*(n+2))

def gameRows (G : Game n q) : Request → Prop
  | .shift j => j ∈ (range G.len).erase 0
  | .square i => i < n
  | .question l => ∃ j, questionList G j=l
  | .edge i j => ∃ a ∈ G.inner, a.1.val=i ∧ a.2.val=j
  | .certify i j k h => ∃ a : G.cross, a.val.1.val=i ∧ a.val.2.val=j ∧
    (G.check a).val=k ∧ 2*(n+2)=h
  | .skip => False

structure Contest where
  labels : ℕ
  questions : ℕ
  game : Game labels questions
  nonempty : 0 < labels

def Contest.slots (C : Contest) := C.game.len

def Contest.reward (C : Contest) (b : Bool) : ℝ := if b then 1/(C.slots:ℝ) else 0

structure Contest.Decides (C : Contest) (b : Bool) : Prop where
  sound : b=false → C.game.soundMatrix
  perfect : b=true → ∃ d : ℕ, 0<d ∧ ∃ g : Fin C.labels → Square d, Perfect C.game g

structure GamePrint (f : ℕ → Mark) (T : ℕ → ℕ) (L : ℕ → Contest) : Prop where
  dates : Printed f T
  slots : ∀ i, (L i).slots ≤ T i+1
  questions : ∀ i, (L i).questions ≤ T i+1
  words : ∀ i, Spelling f (start T i) (duration T i) 0 (gameRows (L i).game)

def payments (L : ℕ → Contest) (b : ℕ → Bool) (i : ℕ) := (L i).reward (b i)

end BoundaryDomains.Controller
