import Theoretical.Inverse.FreeFrame.ColumnSplit

/-! # Volume II, Lemma 22.2. One rational polynomial column for all orders -/

noncomputable section
namespace BoundaryDomains.Column

open Matrix Program
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {b d : ℕ} {Y : Table (Fin b) d} {P Q : Square d}

theorem universal (b : ℕ) (hb : 0 < b) :
    ∃ (V : Type) (_ : Fintype V) (p : Fin b → Expr V),
      Fintype.card V = 2*b-1 ∧
      (∀ d (X : Table V d), Feasible .complex X →
        ∑ i, (eval X (p i))ᴴ * eval X (p i) = 1) ∧
      ∀ d (Y : Table (Fin b) d), (∑ i, (Y i)ᴴ * Y i = 1) →
        ∃ X : Table V d, Feasible .complex X ∧ ∀ i, eval X (p i) = Y i := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : b = 0
    · subst b
      refine ⟨Unit,inferInstance,fun _ => .var (),by simp,?_,?_⟩
      · intro d X hx
        simpa [eval] using (show (X ())ᴴ * X () = 1 from (hx ()).1.1)
      · intro d Y hY
        have he : (Y 0)ᴴ * Y 0 = 1 := by simpa using hY
        refine ⟨fun _ => Y 0,fun _ => ⟨⟨he,mul_eq_one_comm.mp he⟩,fun _ _ => trivial⟩,?_⟩
        intro i
        rw [show i = 0 by omega]
        rfl
    have hb' : 0 < b := Nat.pos_of_ne_zero h
    obtain ⟨V,inst,p,hv,hp,hs⟩ := ih hb'
    refine ⟨Bool ⊕ V,inferInstance,extend p,?_,?_,?_⟩
    · rw [Fintype.card_sum,Fintype.card_bool,hv]
      omega
    · intro d X hx
      exact assemble p X hx (hp _ _ (fun v => hx (.inr v)))
    · intro d Y hY
      obtain ⟨P,Q,Z,hz,hf,hr⟩ := split hb' Y hY
      obtain ⟨A,ha,he⟩ := hs d Z hz
      let X : Table (Bool ⊕ V) d := Sum.elim (fun b => if b then Q.val else P.val) A
      refine ⟨X,?_,?_⟩
      · rintro (b|v)
        · cases b
          · exact ⟨P.property,fun _ _ => trivial⟩
          · exact ⟨Q.property,fun _ _ => trivial⟩
        · exact ha v
      · intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · rw [eval_zero]
          exact hf
        · rw [eval_succ]
          change eval A (p k) * halfDiff P.val Q.val = Y k.succ
          rw [he,hr]

end BoundaryDomains.Column
