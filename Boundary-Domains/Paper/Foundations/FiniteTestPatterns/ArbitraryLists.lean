import Statement.Foundations.FiniteTestPatterns.EquationList
import Theoretical.Foundations.FiniteDecision.GraphCode
import Theoretical.Inverse.Division.DivisionEval
import Paper.Foundations.FiniteTape.NonzeroSolution

/-! # The eleven-axis compiler with empty lists and unused variables -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective Filter
open FiniteTest hiding Test
open scoped Classical

variable {I W : Type}

theorem EquationList.pad_injective : Function.Injective (EquationList.pad (I := I) (W := W)) := by
  rintro ⟨n,m,a,x⟩ ⟨n',m',b,y⟩ h
  have hv := congrArg BoundedList.vars h
  have hc := congrArg BoundedList.count h
  change m+1 = m'+1 at hv
  change n+(m+1) = n'+(m'+1) at hc
  have hm : m = m' := by omega
  have hn : n = n' := by omega
  subst m' n'
  rw [EquationList.pad,EquationList.pad,BoundedList.mk.injEq] at h
  simp only [heq_eq_eq,true_and] at h
  obtain ⟨ha,hx⟩ := h
  have ea : a = b := by
    funext j
    have ht := congrFun ha (Fin.castAdd (m+1) j)
    simpa [Fin.append_left] using ht
  have ex : x = y := by
    funext j w
    have ht := congrFun (congrFun hx (Fin.castAdd (m+1) j)) (some w)
    simpa [Fin.append_left] using ht
  subst b y
  rfl

theorem EquationList.input_length [Fintype I] [Fintype W] (p : EquationList I W) :
    p.tape.length = (p.count+(p.vars+1)+1) + (p.vars+2) +
      (p.count+(p.vars+1)) * (Fintype.card I+1 + (Fintype.card W+1)*(p.vars+1)) := by
  rw [EquationList.tape,BoundedList.size]
  simp [BoundedList.width,EquationList.pad]

variable (p : EquationList I W) (L : I → Expr W)

theorem EquationList.original_row (j : Fin p.count) :
    p.pad.apply (fun i => Program.rename some (L i)) (Fin.castAdd (p.vars+1) j) =
      Program.rename Fin.succ (p.apply L j) := by
  simp only [BoundedList.apply,requested,BoundedList.rows,pad,Fin.append_left,apply]
  induction L (p.kind j) <;> simp_all [Program.rename]

theorem EquationList.inactive_row (v : Fin (p.vars+1)) :
    p.pad.apply (fun i => Program.rename some (L i)) (Fin.natAdd p.count v) = .const 0 := by
  simp [BoundedList.apply,requested,pad,Fin.append_right]

theorem EquationList.model_iff (F : Coeff) (m : ℕ) :
    HasModel F (p.pad.apply (fun i => Program.rename some (L i))) m ↔
      HasModel F (p.apply L) m := by
  constructor
  · rintro ⟨X,hX,h⟩
    refine ⟨X ∘ Fin.succ,fun v => hX v.succ,fun j => ?_⟩
    erw [← Program.eval_rename,← p.original_row L j]
    exact h _
  · rintro ⟨X,hX,h⟩
    let Y : Table (Fin (p.vars+1)) m := Fin.cons 1 X
    refine ⟨Y,?_,?_⟩
    · intro v
      cases v using Fin.cases with
      | zero => simpa [Y,Entries] using
          (show (1 : Square m) ∈ unitary (Square m) ∧ Entries F (1 : Square m) from
            ⟨one_mem _,admits_one_matrix _⟩)
      | succ v => simpa [Y] using hX v
    · change ∀ j : Fin (p.count+(p.vars+1)), _
      intro j
      cases j using Fin.addCases with
      | left j =>
        erw [p.original_row L,Program.eval_rename]
        have hy : Y ∘ Fin.succ = X := by funext i; simp [Y]
        erw [hy,h]
      | right v => rw [p.inactive_row L]; simp [eval]

theorem quotient_rename {V A : Type} {w : Ultrafilter ℕ} (X : V → Tracial.Product w)
    (e : A → V) (f : Expr A) :
    Tracial.polynomial X (Program.rename e f) = Tracial.polynomial (X ∘ e) f := by
  induction f <;> simp_all [Program.rename,Tracial.polynomial]

theorem EquationList.quotient_iff (w : Ultrafilter ℕ) :
    (∃ X : Fin p.pad.vars → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
      ∀ j, Tracial.polynomial X (p.pad.apply (fun i => Program.rename some (L i)) j) = 0) ↔
    ∃ X : Fin p.vars → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
      ∀ j, Tracial.polynomial X (p.apply L j) = 0 := by
  constructor
  · rintro ⟨X,hX,h⟩
    refine ⟨X ∘ Fin.succ,fun v => hX v.succ,fun j => ?_⟩
    erw [← quotient_rename,← p.original_row L j]
    exact h _
  · rintro ⟨X,hX,h⟩
    let Y : Fin (p.vars+1) → Tracial.Product w := Fin.cons 1 X
    refine ⟨Y,?_,?_⟩
    · intro v
      cases v using Fin.cases with
      | zero => simp [Y]
      | succ v => simpa [Y] using hX v
    · change ∀ j : Fin (p.count+(p.vars+1)), _
      intro j
      cases j using Fin.addCases with
      | left j =>
        erw [p.original_row L,quotient_rename]
        have hy : Y ∘ Fin.succ = X := by funext i; simp [Y]
        erw [hy,h]
      | right v => rw [p.inactive_row L]; simp [Tracial.polynomial]

theorem arbitrary_lists [Fintype I] [Fintype W] (L : I → Expr W) :
    Function.Injective (fun p : EquationList I W => p.tape) ∧
    ∃ g : EquationList I W → Graph, BinaryMachine (fun p => p.tape) graphCode g ∧
      ∀ p, ∃ q : ℕ, (g p).n = 11*q ∧
        (∀ F d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/32768 → optimum F (g p).G.Adj d z ≤ q) ∧
        (∀ m, 0 < m → HasModel .complex (p.apply L) m →
          optimum .complex (g p).G.Adj (11*m) 0 = q) ∧
        (∀ F, F = .real ∨ F = .complex → ∀ d, 0 < d → q ≤ optimum F (g p).G.Adj d 0 →
          ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F (p.apply L) m) ∧
        (q ≤ soft .complex (g p).G.Adj → ∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
          (1 : Tracial.Product w) ≠ 0 ∧ Tracial.tau w 1 = 1 ∧
          ∃ X : Fin p.vars → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
            ∀ j, Tracial.polynomial X (p.apply L j) = 0) := by
  obtain ⟨hi,g,⟨P,b,hb,hP⟩,he⟩ := bounded_compiler (fun i => Program.rename some (L i))
  refine ⟨hi.comp EquationList.pad_injective,fun p => g p.pad,?_,fun p => ?_⟩
  · apply Transduces.finite_alphabet
    exact ⟨P,b,hb,fun p => hP p.pad⟩
  obtain ⟨q,hq,hc,hl,hr,hm⟩ := he p.pad
  refine ⟨q,hq,hc,fun m hd hs => hl m hd ((p.model_iff L _ _).mpr hs),?_,?_⟩
  · intro F hF d hd hs
    obtain ⟨m,hp,hdiv,hn⟩ := hr F hF d hd hs
    exact ⟨m,hp,hdiv,(p.model_iff L _ _).mp hn⟩
  · intro hs w hw
    exact ⟨(nonzero_tracial w hw).1,(nonzero_tracial w hw).2,
      (p.quotient_iff L w).mp (hm hs w hw)⟩

end BoundaryDomains.Bounded
