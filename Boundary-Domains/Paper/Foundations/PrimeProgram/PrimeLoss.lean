import Theoretical.Foundations.PrimeProgram.PrimeOccurrence
import Paper.Foundations.Groups.RootWord
import Theoretical.Inverse.Programs.ProgramPrice

/-! # An exact unit loss at every order above the prime threshold -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

theorem prime_letters (T : PrimeEntry p d) :
    Forms.Alphabet (T 1) (T 0) (T 2)
      (fun a => (evaluate (fun i x => T i (left p x)) a).val) := by
  rintro ⟨⟨i,x⟩,b⟩
  have h (k : Fin 3) :
      occurs (T k) (if b then (T k (left p x))⁻¹ else T k (left p x)).val := by
    cases b
    · exact ⟨_,Or.inl rfl⟩
    exact ⟨_,Or.inr rfl⟩
  fin_cases i
  · exact Or.inr (Or.inl (h 0))
  · exact Or.inl (h 1)
  exact Or.inr (Or.inr (h 2))

theorem prime_phase_val (T : PrimeEntry p d) :
    primePhase T =
      ((mainWord p).map (fun a => (evaluate (fun i x => T i (left p x)) a).val)).prod := by
  unfold primePhase readWord
  generalize mainWord p = w
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,Units.val_mul,ih,List.map_cons,List.prod_cons]

variable [Fact p.Prime]

theorem prime_loss [NeZero d] (hb : 46080^2 < p)
    {X : BoundaryDomains.Table (PrimeKey p) d} (hx : Feasible .complex X) :
    d ≤ numerator (primeList p) 0 X := by
  let T := primeRead hx
  have hl (i : Fin 3) := prime_read_link hx i
  have hp : p.Prime := Fact.out
  have h := (central_pair (p:=p)).weighted_loss hp root_count hb.le
    (T:=T 1) (U:=T 0) (V:=T 2)
    (fun x => (hl 0 x).symm) (fun x => (hl 2 x).symm) (fun x => (hl 1 x).symm)
    (prime_read_one hx 1) (prime_read_one hx 0) (prime_read_one hx 2)
    (D:=evaluate (fun i x => T i (left p x))) (prime_letters T)
    (mainWord p) (by rw [main_length]; decide) (hx none).1
  rw [main_length,add_comm (mass (T 1)) (mass (T 0))] at h
  rw [prime_numerator hx,primeCost,prime_phase_val]
  exact h

theorem prime_exact_price (hb : 46080^2 < p) (hd : 0 < d) :
    price .complex (primeList p) d 0 = 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  have hd' : (0:ℝ) < d := by positivity
  have h1 : (1 : Sq d) ∈ unitary (Sq d) := (unitary _).one_mem
  let T : PrimeEntry p d := fun _ _ => 1
  have hx : Feasible .complex (primeWrite T 1) :=
    prime_write_feasible (fun _ _ => h1) h1
  apply le_antisymm
  · refine (price_le _ _ hx).trans ?_
    rw [prime_numerator hx,prime_read_write (fun _ => rfl) (fun _ _ => rfl)]
    change (primeCost T 1:ℝ)/d ≤ 1
    rw [prime_constant_cost,div_self hd'.ne']
  obtain ⟨X,hx,he⟩ := price_attained .complex (primeList p) d 0
  rw [← he,le_div_iff₀ hd',one_mul,Nat.cast_le]
  exact prime_loss hb hx

end BoundaryDomains.RootTable
