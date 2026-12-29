import Theoretical.Inverse.FreeFrame.OrbitOrder
import Theoretical.Inverse.FreeFrame.PartialUnitary

/-! # Transferring the tested words and their complex linear combinations -/

noncomputable section
namespace BoundaryDomains.Orbit

open Module Short
open scoped InnerProductSpace Classical

variable {V I : Type} {l : ℕ}
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]

variable {U : Operators V E} {A : Operators V D} {x : E} {y : D}

theorem transfer_poly (T : D →ₗ[ℂ] E)
    (h : ∀ w : Wrd V, w.length ≤ l → T (applyWord A y w) = applyWord U x w)
    (p : Poly V) (hp : ∀ t ∈ p, t.2.length ≤ l) : T (evaluate A y p) = evaluate U x p := by
  induction p with
  | nil => simp [evaluate]
  | cons a p ih =>
    simp only [evaluate,List.map_cons,List.sum_cons,map_add,map_smul]
    exact congrArg₂ (· + ·) (congrArg (fun z => a.1 • z) (h a.2 (hp _ (by simp))))
      (ih fun t ht => hp t (List.mem_cons_of_mem _ ht))

theorem compressed_words (U : Operators V E) (x : E) (l : ℕ) [Fintype V] :
    ∃ A : Operators V (space U x l), ∀ w : Wrd V, w.length ≤ l →
      (applyWord A (⟨x,base_mem U x l⟩ : space U x l) w).val = applyWord U x w := by
  let K := space U x l
  have : FiniteDimensional ℂ K := space_finite U x l
  obtain ⟨A,hA⟩ := extend_all K U
  refine ⟨A,?_⟩
  intro w hw
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hh := ih (Nat.le_trans (by simp : w.length ≤ (a::w).length) hw)
    rw [applyWord,applyWord]
    refine (hA _ _ ?_).trans (congrArg (step U a) hh)
    rw [hh]
    exact mem_space U x (w := a::w) hw

theorem carry_words (U : Operators V E) (x : E) (T : E ≃ₗᵢ[ℂ] D) :
    ∃ A : Operators V D, ∀ w, T (applyWord U x w) = applyWord A (T x) w := by
  let A : Operators V D := fun v => (T.symm.trans (U v)).trans T
  refine ⟨A,?_⟩
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [applyWord,applyWord,← ih]
    rcases a with ⟨v,b⟩
    cases b <;> simp [step,A]

end BoundaryDomains.Orbit
