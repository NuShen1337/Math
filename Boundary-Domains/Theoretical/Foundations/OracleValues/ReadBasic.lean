import Theoretical.Foundations.Oracle.RatRules

/-! # Evaluation by rational error intervals -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u v : A → ℝ} {x : ℝ}

theorem Measures.ext (h : Measures X u) (e : ∀ a, u a = v a) : Measures X v := by
  rw [← funext e]
  exact h

theorem Measures.comp {v : B → ℝ} (h : Measures X v) (hf : Run X f) :
    Measures X (fun a => v (f a)) := by
  obtain ⟨w,hw,ew⟩ := h
  exact ⟨_,hw.comp ((hf.comp Run.fst).pair Run.snd),fun a j => ew (f a) j⟩

theorem Measures.swap (h : Measures Y u) (hy : Run X Y) : Measures X u := by
  obtain ⟨w,hw,ew⟩ := h
  exact ⟨w,hw.swap hy,ew⟩

theorem Measures.lift (h : Measures Zero u) : Measures X u := by
  exact h.swap (.const 0)

theorem Measures.at_input (h : Measures X u) (a : A) : Reads X (u a) := by
  exact h.comp (Run.const a)

theorem Reads.measure (h : Reads X x) : Measures X (fun _ : A => x) := by
  exact Measures.comp h (Run.const 0)

theorem Reads.name : Reads X x ↔
    ∃ q : ℕ → ℚ, Run X q ∧ ∀ k, |(q k : ℝ) - x| ≤ (1/2:ℝ)^k := by
  constructor
  · rintro ⟨w,hw,ew⟩
    exact ⟨_,hw.comp ((Run.const 0).pair Run.id),ew 0⟩
  · rintro ⟨w,hw,ew⟩
    exact ⟨_,hw.comp Run.snd,fun _ => ew⟩

theorem Run.measure {r : A → ℚ} (hr : Run X r) :
    Measures X (fun a => (r a : ℝ)) := by
  refine ⟨_,hr.comp Run.fst,fun _ _ => ?_⟩
  simp only [sub_self,abs_zero]
  positivity

theorem Measures.const (q : ℚ) : Measures X (fun _ : A => (q : ℝ)) := by
  exact (Run.const q).measure

theorem Measures.neg (h : Measures X u) : Measures X (fun a => -u a) := by
  obtain ⟨w,hw,ew⟩ := h
  refine ⟨_,hw.qneg,fun a i => ?_⟩
  simpa only [Rat.cast_neg,neg_sub_neg,abs_sub_comm (u a)] using ew a i

theorem Measures.add (h : Measures X u) (g : Measures X v) :
    Measures X (fun a => u a + v a) := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨w,hw,ew⟩ := g
  refine ⟨_,(hf.qadd hw).comp (Run.fst.pair Run.snd.succ),fun a k => ?_⟩
  have he := abs_add_le ((f (a,k+1) : ℝ)-u a) ((w (a,k+1) : ℝ)-v a)
  have hu := ef a (k+1)
  have hv := ew a (k+1)
  rw [pow_succ] at hu hv
  change |((f (a,k+1)+w (a,k+1) : ℚ) : ℝ) - (u a+v a)| ≤ _
  rw [Rat.cast_add, add_sub_add_comm]
  linarith

theorem Measures.sub (h : Measures X u) (g : Measures X v) :
    Measures X (fun a => u a - v a) := by
  exact (h.add g.neg).ext (fun _ => (sub_eq_add_neg _ _).symm)

end BoundaryDomains.Effective
