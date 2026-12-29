import Statement.Inverse.DiagramInput.GameJob
import Theoretical.Inverse.Printer.KeptCount
import Theoretical.Inverse.Printer.SensorScalar

/-! # Exact values of the averaged question and auxiliary-slot tests -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

open Payment
variable {q m l i j : ℕ} {G : Game n q} {f : ℕ → Mark} {T : ℕ → ℕ}
  {P Z W : Square d} {g : Core → Square d} {y : ℝ} {b : Bool}

theorem list_value (G : Game n q) (j : Fin q) (g : Core → Square d) :
    sumOf g (questionList G j)=∑ i ∈ G.answers j, answersAt (g keyP) (g keyZ) (g keyV) i := by
  unfold questionList sumOf
  rw [List.map_map,← List.sum_toFinset _ (sort_nodup _ _),sort_toFinset]
  simp only [Function.comp_def,look,answersAt,lens_sensor]

theorem tau_dyad (n : ℕ) :
    ((dyad (2*(n+2)):ℚ):ℂ)=((((tau n:ℚ):ℝ):ℂ)^2) := by
  rw [dyad,tau,mul_comm,pow_mul,div_pow,one_pow]
  push_cast
  rfl

theorem checked_value (G : Game n q) (a : G.cross) (g : Core → Square d) :
    inspect g (certRow G a)=
      errorPair (tau n) (g keyP) (G.cert (g keyP) (g keyZ) (g keyV) a.val)
        (answersAt (g keyP) (g keyZ) (g keyV) a.val.1 *
         answersAt (g keyP) (g keyZ) (g keyV) a.val.2) := by
  simp only [certRow,inspect,Game.cert,a.property,↓reduceDIte,errorPair,
    look,answersAt,lens_sensor,Controller.scalar_smul,tau_dyad]
  rfl

theorem marked_cert (G : Game n q) (a : G.cross) : gameRows G (certRow G a) :=
  ⟨a,rfl,rfl,rfl,rfl⟩

end BoundaryDomains.Controller
