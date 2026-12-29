import Theoretical.Foundations.FiniteDecision.PrefixCode

/-! # The adjacency matrix determines the labelled graph -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem flatten_blocks {f g : Fin n → List Bool}
    (hf : ∀ i, (f i).length = m) (hg : ∀ i, (g i).length = m)
    (h : (List.ofFn f).flatten = (List.ofFn g).flatten) : f = g := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons] at h
    obtain ⟨ha,hb⟩ := List.append_inj h ((hf 0).trans (hg 0).symm)
    have he := ih (f := fun i => f i.succ) (g := fun i => g i.succ)
      (fun _ => hf _) (fun _ => hg _) hb
    funext i
    exact Fin.cases ha (fun j => congrFun he j) i

theorem graph_injective : Function.Injective graphCode := by
  rintro ⟨n,G⟩ ⟨m,H⟩ h
  simp only [graphCode,unit_prefix] at h
  obtain ⟨rfl,h⟩ := h
  have hu := flatten_blocks (m := n) (fun _ => List.length_ofFn)
    (fun _ => List.length_ofFn) h
  congr 1
  ext i j
  simpa using congrFun (List.ofFn_inj.mp (congrFun hu i)) j

theorem flattened_length (f : Fin n → List Bool)
    (h : ∀ i, (f i).length = m) : (List.ofFn f).flatten.length = n*m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,h,ih _ (fun _ => h _),
      Nat.succ_mul,add_comm]

theorem graph_length (T : Graph) : (graphCode T).length = T.n+1 + T.n*T.n := by
  rw [graphCode,List.length_append,unit_length,flattened_length _ (fun _ => List.length_ofFn)]

end BoundaryDomains.FiniteTest
