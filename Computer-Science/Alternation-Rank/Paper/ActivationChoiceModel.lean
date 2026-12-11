import Statement

namespace NPOracle.ActivationChoice

variable {n : Nat}

structure Result (n : Nat) where
  index : Option (Fin n)
  value : Nat
  visits : Nat

/-- Ties favor the earliest eligible index, including zero-valued moves. -/
def scan (x : Transcript n) (score : Fin n → Nat) : List (Fin n) → Result n
  | [] => ⟨none, 0, 0⟩
  | i :: is =>
    let r := scan x score is
    if x i = false ∧ r.value ≤ score i then
      ⟨some i, score i, r.visits + 1⟩
    else { r with visits := r.visits + 1 }

def Optimal (x : Transcript n) (score : Fin n → Nat) (is : List (Fin n))
    (r : Result n) : Prop :=
  r.visits = is.length ∧
  (∀ i ∈ is, x i = false → score i ≤ r.value) ∧
  (∀ i, r.index = some i → i ∈ is ∧ x i = false ∧ r.value = score i) ∧
  (r.index = none → r.value = 0 ∧ ∀ i ∈ is, x i ≠ false)

noncomputable def candidate (G : SignedDAG n) (g : Transcript n → Bool)
    (V : System n → Nat) (F : System n) (i : Fin n) : Nat :=
  let J := Activate G F (run F) i
  OutputChange g F J + V J

end NPOracle.ActivationChoice
