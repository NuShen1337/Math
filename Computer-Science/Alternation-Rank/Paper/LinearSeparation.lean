import Paper.LinearSeparationModel
import Paper.ActivationCount
import Theoretical.Machines.Core.FiniteSums
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace NPOracle.LinearSeparation

variable {n : Nat} {G : SignedDAG (n+1)}

private abbrev Cells (G : SignedDAG (n+1)) := Σ i : Fin n, Parent G i.castSucc → Bool

private noncomputable def used (G : SignedDAG (n+1)) (F : System (n+1)) :
    Finset (Cells G) := by
  classical
  exact Finset.univ.filter fun c => F c.1.castSucc (cellHistory (G := G) ⟨c.1.castSucc,c.2⟩)

private theorem step {F H : System (n+1)} (h : Activation G F H) (hf : Respects G F) :
    (used G F).card ≤ (used G H).card ∧
      (run F (Fin.last n) = true → (used G F).card < (used G H).card) := by
  classical
  have sub : used G F ⊆ used G H := by
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,activation_extends h _ _
      (Finset.mem_filter.mp hc).2⟩
  refine ⟨Finset.card_le_card sub,fun ht => Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)⟩
  obtain ⟨x,i,hx,hi,rfl⟩ := h
  have lt : i.val < n := by
    by_contra! hge
    rw [runs_unique (run_spec F) hx,show Fin.last n = i from Fin.ext (by simp; omega)] at ht
    simp [hi] at ht
  let j : Fin n := ⟨i.val,lt⟩
  let c : Cells G := ⟨j,fun k => history x i k.val⟩
  let p := cellHistory (G := G) ⟨i,c.2⟩
  have eq (k : Fin i.val) (e : G.pos i k ∨ G.neg i k) : p k = history x i k := by
    unfold p cellHistory
    rw [dite_eq_left e]
  have mem : c ∈ used G (Activate G F x i) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Or.inr ⟨rfl,?_⟩⟩
    change LocalLE G i (history x i) p
    exact fun k => ⟨fun e => by rw [eq k (.inl e)]; exact id,
      fun e => by rw [eq k (.inr e)]; exact id⟩
  intro he
  rw [← he] at mem
  have old : F i p := (Finset.mem_filter.mp mem).2
  have yes := (hx i).mpr (hf i p _ (fun k => ⟨fun e => by rw [eq k (.inl e)]; exact id,
    fun e => by rw [eq k (.inr e)]; exact id⟩) old)
  simp [hi] at yes

private theorem charge {F H : System (n+1)} {k : Nat}
    (h : CountedActivation G (fun x => x (Fin.last n)) F H k) (hf : Respects G F) :
    2*(used G F).card + (run F (Fin.last n)).toNat + k ≤
    2*(used G H).card + (run H (Fin.last n)).toNat := by
  induction h with
  | refl => simp
  | @cons F J H k hs _ ih =>
    have hi := ih (activation_respects_step hf hs)
    obtain ⟨sub,strict⟩ := step hs hf
    cases a : run F (Fin.last n) <;> cases b : run J (Fin.last n) <;>
      simp [OutputChange,a,b] at strict hi ⊢ <;> omega

variable {L : Nat}

theorem all_ancestors (L : Nat) (i : Fin (2*L+1)) :
    SignedTree.Reaches (graph L) i (Fin.last (2*L)) := by
  by_cases e : i = Fin.last (2*L)
  · rw [e]
  have ne : i.val ≠ 2*L := fun h => e (Fin.ext h)
  exact .single ⟨by simp; omega,Or.inl rfl⟩

theorem terminal_parents (L : Nat) :
    Fintype.card (Parent (graph L) (Fin.last (2*L))) = 2*L := by
  let e : Parent (graph L) (Fin.last (2*L)) ≃ Fin (2*L) :=
    ⟨Subtype.val,fun j => ⟨j,Or.inl rfl⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

private theorem pair_card (i : Fin (2*L)) :
    Fintype.card (Parent (graph L) i.castSucc) = if i.val < 2 then 0 else 2 := by
  have spec (j : Parent (graph L) i.castSucc) : j.val.val / 2 + 1 = i.val / 2 := by
    have h := j.property
    simp [graph, i.isLt, Nat.ne_of_lt i.isLt] at h
    exact h
  split
  · apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun j => by have := spec j; omega⟩
  · let base := 2*(i.val/2-1)
    let e : Parent (graph L) i.castSucc ≃ Fin 2 := {
      toFun j := ⟨j.val.val-base, by have := spec j; unfold base; omega⟩
      invFun k := ⟨⟨base+k.val,by simp; unfold base; omega⟩,
        Or.inr ⟨i.isLt,by simp; unfold base; omega⟩⟩
      left_inv j := by
        apply Subtype.ext
        apply Fin.ext
        change base + (j.val.val - base) = j.val.val
        have := spec j
        unfold base
        omega
      right_inv k := by
        apply Fin.ext
        exact Nat.add_sub_cancel_left base k.val }
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)

private theorem prefix_count (hl : 0 < L) : Fintype.card (Cells (graph L)) = 8*L-6 := by
  classical
  simp only [Cells,Fintype.card_sigma,Fintype.card_fun,Fintype.card_bool,pair_card]
  rw [← total_eq_sum]
  let f : Fin (2*L) → Nat := fun i => 2 ^ (if i.val < 2 then 0 else 2 : Nat)
  have e : total f + total (fun i : Fin (2*L) => if i.val < 2 then 3 else 0) = 2*L*4 := by
    rw [← total_add,← total_const (n := 2*L)]
    congr 1
    funext i
    unfold f
    split <;> decide
  rw [total_initial] at e
  change total f = _
  omega

theorem rank_linear (hl : 0 < L) {a : Nat}
    (hr : IsRank (graph L) (fun x => x (Fin.last (2*L))) (topSystem _) a) :
    a ≤ 16*L-11 := by
  obtain ⟨H,_,hp⟩ := (activation_bottom_rank hr).1
  have hc := charge hp bottom_respects
  have hu := (used (graph L) H).card_le_univ
  rw [prefix_count hl] at hu
  cases e : run H (Fin.last (2*L)) <;> simp [e] at hc <;> omega

private theorem pair_le_total {m : Nat} (f : Fin m → Nat) (i j : Fin m) (h : i ≠ j) :
    f i + f j ≤ total f := by
  rw [total_eq_sum,← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem weight_pair (d : Nat) (i : Fin (2*L+1)) (h : i.val/2 + d + 1 = L) :
    2^d ≤ pathWeight (graph L) i := by
  induction d generalizing i with
  | zero => rw [pathWeight_equation (graph L) i]; simp
  | succ d ih =>
    let j : Fin (2*L+1) := ⟨2*(i.val/2+1),by omega⟩
    let k : Fin (2*L+1) := ⟨2*(i.val/2+1)+1,by omega⟩
    have edge (v : Fin (2*L+1)) (hv : v.val/2 = i.val/2+1) :
        Derived (graph L) i v :=
      ⟨v,by omega,⟨by omega,hv.symm⟩,.nil _⟩
    have ej := edge j (by unfold j; simp)
    have ek := edge k (by unfold k; simp; omega)
    have s := pair_le_total (fun v => indicator (Derived (graph L) i v)
      (pathWeight (graph L) v)) j k (by unfold j k; simp)
    rw [indicator_true ej,indicator_true ek] at s
    have hj := ih j (by unfold j; simp; omega)
    have hk := ih k (by unfold k; simp; omega)
    rw [pathWeight_equation (graph L) i,pow_succ]
    omega

theorem weight_exponential (hl : 0 < L) :
    2^L ≤ total (pathWeight (graph L)) := by
  let i : Fin (2*L+1) := ⟨0,by omega⟩
  let j : Fin (2*L+1) := ⟨1,by omega⟩
  have hi := weight_pair (L-1) i (by unfold i; simp; omega)
  have hj := weight_pair (L-1) j (by unfold j; simp; omega)
  have hs := pair_le_total (pathWeight (graph L)) i j (by unfold i j; simp)
  have e : 2^L = 2^(L-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hl]
  omega

/-- Section 6.4. Both exponential bounds persist on the full output cone. -/
theorem separation (L : Nat) (hl : 0 < L) :
    (∀ i, SignedTree.Reaches (graph L) i (Fin.last (2*L))) ∧
    2^L ≤ total (pathWeight (graph L)) ∧
    2^(2*L) ≤ ∑ i, 2 ^ Fintype.card (Parent (graph L) i) ∧
    ∃ a, IsRank (graph L) (fun x => x (Fin.last (2*L))) (topSystem _) a ∧
      a ≤ 16*L-11 := by
  refine ⟨all_ancestors L,weight_exponential hl,?_,?_⟩
  · rw [← total_eq_sum]
    have h := term_le_total (fun i => 2 ^ Fintype.card (Parent (graph L) i)) (Fin.last (2*L))
    rwa [terminal_parents] at h
  · obtain ⟨a,ha⟩ := rank_exists (graph L) (fun x => x (Fin.last (2*L))) (topSystem _)
      (fun _ _ _ _ _ => trivial)
    exact ⟨a,ha,rank_linear hl ha⟩

end NPOracle.LinearSeparation
