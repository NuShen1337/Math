import Paper.ExactFamiliesModel
import Paper.CompleteNegative
import Paper.TreeStructure
import Theoretical.Machines.Core.FiniteSums

namespace NPOracle.ExactFamilies

open SignedTree
variable {n : Nat}

theorem positive (G : SignedDAG n) (h : ∀ i j, ¬ G.neg i j) (r : Fin n) :
    IsRank G (fun x => x r) (topSystem _) 1 := by
  let rec mono {x y : Transcript n} (hc : Compatible G x y) (i : Fin n)
      (hx : x i = true) : y i = true := by
    apply hc i hx
    intro j
    exact ⟨fun _ => mono hc ⟨j.val,j.isLt.trans i.isLt⟩, fun e => (h i j e).elim⟩
  termination_by i.val
  decreasing_by exact j.isLt
  constructor
  · apply (rank_certificate _ _ _ (fun _ _ _ _ _ => trivial) _).mpr
    refine ⟨fun k _ => decide (k.val = 1),rfl,?_,?_,fun _ _ _ _ => trivial⟩
    · intro j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp
    · intro a b hab i hi
      simp at hi
      omega
  · intro k hk
    obtain ⟨v,hz,ha,hc,_⟩ := (rank_certificate _ _ _ (fun _ _ _ _ _ => trivial) _).mp hk
    by_contra! hk
    have ne := ha ⟨0,by omega⟩
    have ne' := ha ⟨1,by omega⟩
    change v 0 r ≠ v ⟨1,by omega⟩ r at ne
    rw [hz] at ne
    have yes : v ⟨1,by omega⟩ r = true := by simpa [zeroTranscript] using ne
    exact ne' (yes.trans (mono (hc ⟨1,by omega⟩ ⟨2,by omega⟩ (by simp)) r yes).symm)

theorem signed_path (n : Nat) (s : Nat → Bool) :
    IsRank (path n s) (fun x => x (Fin.last n)) (topSystem _) (2*negatives n s + 1) := by
  have forest : SingleSignedForest (path n s) := by
    constructor
    · rintro a b c ⟨_,h⟩ ⟨_,g⟩
      apply Fin.ext
      simp [path] at h g
      grind
    · intro i j p q
      exact Bool.noConfusion (p.2.symm.trans q.2)
  let rec reach (i : Fin (n+1)) : Reaches (path n s) i (Fin.last n) := by
    by_cases e : i.val = n
    · rw [show i = Fin.last n from Fin.ext e]
    · let j : Fin (n+1) := ⟨i.val+1,by omega⟩
      apply (reach j).head
      exact ⟨by unfold j; simp,by simp [path,j]⟩
  termination_by n-i.val
  decreasing_by omega
  have eq : negativeSources (path n s) (Fin.last n) =
      (Finset.univ.filter fun i : Fin n => s i.val = true).image Fin.castSucc := by
    ext i
    simp only [negativeSources,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨j,⟨lt,_,hs⟩,_⟩
      exact ⟨⟨i.val,by omega⟩,hs,rfl⟩
    · rintro ⟨j,hs,rfl⟩
      exact ⟨j.succ,⟨by simp,rfl,hs⟩,reach _⟩
  have hr := in_tree_alt_exact forest (Fin.last n)
  rw [eq,Finset.card_image_of_injective _ (Fin.castSucc_injective n)] at hr
  exact hr

theorem complete_rank (n : Nat) :
    IsRank (CompleteNegative (n+1)) (fun x => x (Fin.last n)) (topSystem _) (2^(n+1)-1) := by
  have hr := complete_negative_change_count (n+1) (fun x => x (Fin.last n))
  simp_rw [binaryTranscript_last,prefixChanges_parity] at hr
  exact hr

private theorem complete_derived (i j : Fin n) :
    Derived (CompleteNegative n) i j ↔ i.val < j.val :=
  ⟨derived_lt,fun h => ⟨j,h,trivial,.nil _⟩⟩

theorem complete_weight (n : Nat) : total (pathWeight (CompleteNegative n)) = 2^n-1 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    let w := pathWeight (CompleteNegative (n+1))
    have eq : (fun i : Fin n => w i.succ) = pathWeight (CompleteNegative n) := by
      apply weight_unique _ (pathWeight_equation _)
      intro i
      have h := pathWeight_equation (CompleteNegative (n+1)) i.succ
      rw [total_succ,indicator_false (fun e => by have := derived_lt e; simp at this),zero_add] at h
      simpa only [complete_derived,Fin.val_succ,Nat.succ_lt_succ_iff,w] using h
    have head := pathWeight_equation (CompleteNegative (n+1)) 0
    rw [total_succ,indicator_false (fun e => (Nat.lt_irrefl _ (derived_lt e))),zero_add] at head
    have z (j : Fin n) : Derived (CompleteNegative (n+1)) 0 j.succ :=
      (complete_derived _ _).mpr (by simp)
    simp_rw [indicator_true (z _)] at head
    change w 0 = 1 + total (fun i : Fin n => w i.succ) at head
    change total w = _
    rw [total_succ,head,eq,ih,pow_succ]
    have := Nat.two_pow_pos n
    omega

private theorem chain_derived (i j : Fin (n+1)) :
    Derived (path n (fun _ => true)) i j ↔ i.val+1 = j.val := by
  constructor
  · rintro ⟨k,_,h,p⟩
    cases p with
    | nil => exact h.1
    | snoc _ _ e => cases e.2
  · exact fun h => ⟨j,by omega,⟨h,rfl⟩,.nil _⟩

theorem negative_path (n : Nat) :
    IsRank (path n (fun _ => true)) (fun x => x (Fin.last n)) (topSystem _) (2*n+1) ∧
    total (pathWeight (path n (fun _ => true))) = (n+1)*(n+2)/2 := by
  refine ⟨by simpa [negatives] using signed_path n (fun _ => true),?_⟩
  have eq : pathWeight (path n (fun _ => true)) = (fun i => n+1-i.val) := by
    apply weight_unique (pathWeight_equation _)
    intro i
    rw [total_eq_sum]
    by_cases hi : i.val < n
    · let k : Fin (n+1) := ⟨i.val+1,by omega⟩
      rw [Finset.sum_eq_single k,indicator_true ((chain_derived i k).mpr rfl)]
      · unfold k; simp; omega
      · exact fun j _ e => indicator_false (fun h => e (Fin.ext ((chain_derived i j).mp h).symm))
      · simp
    · rw [Finset.sum_eq_zero (fun j _ => indicator_false (fun h => by
        have := derived_lt h; omega))]
      simp [show i.val = n by omega]
  rw [eq]
  clear eq
  suffices 2 * total (fun i : Fin (n+1) => n+1-i.val) = (n+1)*(n+2) by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_succ,Nat.mul_add]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub] at *
    rw [ih,Nat.mul_succ (n+2) (n+2),Nat.succ_mul (n+1) (n+2)]
    omega

end NPOracle.ExactFamilies
