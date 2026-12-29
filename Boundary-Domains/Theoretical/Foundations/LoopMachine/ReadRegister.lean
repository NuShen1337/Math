import Theoretical.Foundations.LoopMachine.SplitBits
import Theoretical.Foundations.LoopMachine.RefillStack
import Theoretical.Foundations.LoopMachine.NextScope

/-! # Reading preserves the original word and clears the temporary stack -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {m : A → ℕ} {s : A → Store} {i j k : ℕ} {B : Frame A}

theorem Can.copy (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hj : ∀ x, s x j = []) (hk : ∀ x, s x k = [])
    (hu : Small m (fun x => (s x i).length)) :
    Can m s (fun x => put (s x) j (s x i)) := by
  let t := fun x => put (put (s x) i []) k (s x i).reverse
  have hb : Small m (fun x => (t x k).length) := by
    simpa only [t,put_here,List.length_reverse] using hu
  apply (Can.reverse ik hk hu).thenDo
  apply (Can.split_bits ik.symm jk.symm ij hb).finish
  intro x
  simp only [t,put_here,put_there ik,put_there jk,put_there ij.symm,
    hj,List.append_nil,List.reverse_reverse]
  funext l
  by_cases hl : l = k
  · subst l
    simp [put,hk,jk.symm]
  by_cases hl' : l = i
  · subst l
    simp [put,ij,ik]
  simp [put,hl,hl']

theorem WordProgram.register (hi : i < B.top)
    (hu : Small B.mass (fun x => (B.bank x i).length)) :
    WordProgram B (fun x => B.bank x i) := by
  refine ⟨hu, Can.copy (j := B.top) (k := B.top+1) hi.ne (by omega) (by omega)
    (fun x => B.clear x _ le_rfl) (fun x => B.clear x _ (by omega)) hu⟩

theorem WordProgram.last {w : A → Bits} (h : Small B.mass (fun x => (w x).length)) :
    WordProgram (B.extend w) w := by
  have hb : Small (B.extend w).mass (fun x => ((B.extend w).bank x B.top).length) := by
    simpa only [Frame.extend,Frame.assign,put_here] using h
  exact (WordProgram.register (B := B.extend w) (i := B.top) (Nat.lt_succ_self _) hb).ext
    (fun x => put_here _ _ _)

theorem NumberProgram.last {u : A → ℕ} (h : Small B.mass u) :
    NumberProgram (B.extend (fun x => unary (u x))) u := by
  exact WordProgram.last (h.mono (fun _ => (unary_length _).le))

end BoundaryDomains.Bounded.Stack
