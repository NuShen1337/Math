import Statement.Foundations.Groups.ImageData

/-! # Evaluating signed root words and their nested elementary commutators -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix

variable {p : ℕ} {G : Type} [Group G] (F : Fin 3 → Root p → G)

theorem read_append (x y : List (Symbol p)) :
    readWord F (x++y) = readWord F x * readWord F y := by
  simp [readWord]

theorem read_reverse (x : List (Symbol p)) :
    readWord F (revWord x) = (readWord F x)⁻¹ := by
  unfold readWord revWord
  rw [List.prod_inv_reverse,List.map_map,List.map_reverse,List.map_map]
  congr 3
  funext a
  rcases a with ⟨⟨i,u⟩,b⟩
  cases b <;> simp [evaluate]

theorem read_comm (x y : List (Symbol p)) :
    readWord F (commWord x y) =
      readWord F x * readWord F y * (readWord F x)⁻¹ * (readWord F y)⁻¹ := by
  simp only [commWord,read_append,read_reverse]

theorem read_single (a : Fin 3) (u v : Fin 2) (k : Fin 5) (r : ZMod p) :
    readWord F (singletonWord a u v k r) = F a (Multiplicative.ofAdd (Pi.single (u,v,k) r)) := by
  simp [singletonWord,readWord,evaluate]

variable {A : Type} [Ring A]

theorem read_comm_eq (X : Fin 3 → Root p → Aˣ) (u v : List (Symbol p)) (M : A)
    (he : (readWord X u).val * (readWord X v).val =
      M * ((readWord X v).val * (readWord X u).val)) :
    (readWord X (commWord u v)).val = M := by
  rw [read_comm]
  simp only [Units.val_mul,he]
  rw [mul_assoc M, mul_assoc _ (readWord X u).val, Units.mul_inv, mul_one,
    mul_assoc M,Units.mul_inv,mul_one]

theorem read_transvection (X : Fin 3 → Root p → Aˣ) (u v : List (Symbol p)) (M N : A)
    (hu : (readWord X u).val = 1+M) (hv : (readWord X v).val = 1+N)
    (h₁ : N*M = 0) (h₂ : N*N = 0) :
    (readWord X (commWord u v)).val = 1+M*N := by
  apply read_comm_eq
  rw [hu,hv]
  simp only [add_mul,mul_add,mul_one,one_mul,mul_assoc,h₁,h₂,mul_zero,add_zero]
  abel

theorem diagonal_placed (a : Fin 3) (M : PairBlock A) :
    1 + single a a M = placed a (1+M) := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases h' : i = a
    · subst i
      simp [placed]
    simp [placed,h',Ne.symm h']
  have hn : ¬(a = i ∧ a = j) := by rintro ⟨rfl,rfl⟩; contradiction
  simp [placed,hn,h]

theorem placed_mul (a : Fin 3) (M N : PairBlock A) :
    placed a M * placed a N = placed a (M*N) := by
  unfold placed
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i=a <;> simp [h]

end BoundaryDomains.RootTable
