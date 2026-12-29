import Paper.Foundations.Groups.RootGenerators
import Paper.Foundations.Groups.ChosenPrime

/-! # The commutator and the exact constants for the two rank tests -/

noncomputable section
namespace BoundaryDomains.RootTable

open Finset
open Forms LocalRepair RankCost

variable {p : ℕ}

theorem comm_length (u v : List (Symbol p)) :
    (commWord u v).length = 2*(u.length+v.length) := by
  simp only [commWord,revWord,List.length_append,List.length_map,List.length_reverse]
  omega

theorem internal_length (a : Fin 3) (u v : Fin 2) (q : Fin 5) (r : ZMod p) :
    (internalWord a u v q r).length = 10 := by
  simp [internalWord,comm_length,singletonWord]

theorem pair_length (p : ℕ) (a : Fin 3) (q t : Fin 5) :
    (pairWord p a q t).length = 60 := by
  simp [pairWord,swapWord,internal_length]

theorem main_length (p : ℕ) : (mainWord p).length = 720 := by
  simp [mainWord,comm_length,diagonalWord,pair_length]

variable {d : ℕ}

theorem signed_occurs (T : Table d) (x : Root Order) (b : Bool) :
    occurs T (if b then (T (left Order x))⁻¹ else T (left Order x)).val := by
  cases b
  · exact ⟨_,Or.inl rfl⟩
  · exact ⟨_,Or.inr rfl⟩

theorem main_alphabet (T U V : Table d) :
    Alphabet T U V (fun a => (evaluate (readRoots T U V) a).val) := by
  rintro ⟨⟨a,x⟩,b⟩
  simp only [evaluate,readRoots]
  by_cases h : a = 0
  · simp only [ite_eq_left h]
    exact Or.inr (Or.inl (signed_occurs U x b))
  simp only [ite_eq_right h]
  by_cases k : a = 1
  · simp only [ite_eq_left k]
    exact Or.inl (signed_occurs T x b)
  simp only [ite_eq_right k]
  exact Or.inr (Or.inr (signed_occurs V x b))

variable {T U V : Table d} [NeZero d]

theorem unit_loss (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    {Z : Sq d} (hZ : Z ∈ unitary (Sq d)) : d ≤ unitLoss T U V Z := by
  have hm := (central_pair (p:=Order)).weighted_loss characteristic_prime root_count
    characteristic_bound h.1 h.2.1 h.2.2 hT hU hV (D:=evaluate (readRoots T U V))
    (main_alphabet T U V) (mainWord Order) (by rw [main_length]; decide) hZ
  rw [main_length] at hm
  exact hm

theorem first_loss (h : Links T U V) {Z : Sq d} (hZ : Z ∈ unitary (Sq d)) :
    d ≤ 2*firstLoss T U V Z := by
  have hj : 242*wordConstant (mainWord Order).length ≤ Fintype.card (LocalTable Order) := by
    rw [main_length,table_count]
    exact word_size_bound
  have hG : 2 ≤ Fintype.card (LocalTable Order) := by
    rw [table_count]
    unfold Order characteristic
    decide
  exact (central_pair (p:=Order)).original_loss characteristic_prime root_count
    characteristic_bound h.1 h.2.1 h.2.2 (letter Order) forty_generators mark_count.le hG
    (D:=evaluate (readRoots T U V)) (main_alphabet T U V) (mainWord Order)
    (by rw [main_length]; decide) hj hZ

omit [NeZero d] in
theorem constant_word (w : List (Symbol Order)) :
    (w.map fun a => (evaluate (readRoots (1 : Table d) 1 1) a).val).prod = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,ih,mul_one]
    simp [evaluate,readRoots]

omit [NeZero d] in
theorem constant_cost :
    unitLoss (1 : Table d) 1 1 1 = d := by
  unfold unitLoss phase
  rw [constant_word]
  have hf : quartic (1 : Sq d) = -1 := by
    simp only [quartic,one_pow]
    abel
  simp [errorSum,mass,charge,gap,hf]
  rw [Matrix.rank_of_isUnit (-1 : Sq d) (isUnit_one.neg),Fintype.card_fin]

theorem exact_minimum :
    ∃ (T U V : Table d) (Z : Sq d), Links T U V ∧ T 1 = 1 ∧ U 1 = 1 ∧ V 1 = 1 ∧
      (∀ g, (T g).val ∈ unitary (Sq d) ∧ (U g).val ∈ unitary (Sq d) ∧
        (V g).val ∈ unitary (Sq d)) ∧ Z ∈ unitary (Sq d) ∧ unitLoss T U V Z = d ∧
      ∀ (T' U' V' : Table d) (Z' : Sq d), Links T' U' V' →
        T' 1 = 1 → U' 1 = 1 → V' 1 = 1 → Z' ∈ unitary (Sq d) →
        unitLoss T U V Z ≤ unitLoss T' U' V' Z' := by
  refine ⟨1,1,1,1,⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,rfl,rfl,rfl,?_,
    (unitary (Sq d)).one_mem,constant_cost,?_⟩
  · intro g
    exact ⟨(unitary _).one_mem,(unitary _).one_mem,(unitary _).one_mem⟩
  · intro T' U' V' Z' h ht hu hv hz
    rw [constant_cost]
    exact unit_loss h ht hu hv hz

end BoundaryDomains.RootTable
