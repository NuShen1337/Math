import Statement.Inverse.CounterCode.Alphabet
import Theoretical.Inverse.PrimitiveCompiler.UnaryBinary

/-! # Printing one prescribed symbol or remaining silent -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {W : ℕ → List Action} {x y : Action}

theorem testAt_computable (h : Computable W) (x : Action) : Computable (testAt W x) := by
  have he := Computable.list_getElem?.comp (h.comp Computable.fst) Computable.snd
  apply (Computable.cond (Primrec.eq.decide.to_comp.comp he (.const (some x)))
    (.const 1) (.const 0)).of_eq
  intro z
  by_cases hx : (W z.1)[z.2]? = some x <;> simp [testAt,hx]

theorem sing_one (hr : s r=1) (x : Action) :
    Exec (sing r x) s (modifyAt s r .dec) 3 (letters x) := by
  have hz : modifyAt s r .dec r=0 := by rw [modifyAt,here,hr]; rfl
  simpa [sing] using Exec.more (by omega : s r≠0) (Exec.atom s r .dec x) (Exec.done hz)

theorem one_letter (hw : Computable W) (x : Action) :
    ∃ p, ∀ (s : File) (y : Action), (W (s 0))[s 2]?=some y →
      ∃ t n, Exec p s t n (if y=x then letters y else []) ∧ Keeps 3 s t := by
  obtain ⟨p,hp⟩ := binary (testAt_computable hw x) (by decide : 0 < 3) (by decide : 2 < 3)
  refine ⟨.seq p (sing 3 x),fun s y hy => ?_⟩
  obtain ⟨u,⟨n,hu⟩,hk,hr⟩ := hp s
  by_cases e : y=x
  · subst y
    simp [testAt,hy] at hr
    refine ⟨_,n+3,?_,hk.written le_rfl (Motion.dec.perform (u 3))⟩
    simpa [modifyAt] using hu.seq (sing_one hr x)
  simp [testAt,hy,e] at hr
  refine ⟨u,n+1,?_,hk⟩
  simpa [sing,e] using hu.seq (Exec.done (p:=.act 3 .dec x) hr)

end BoundaryDomains.Counter
