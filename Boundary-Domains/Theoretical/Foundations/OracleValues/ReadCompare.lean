import Theoretical.Foundations.OracleValues.ReadBasic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Strict comparisons of computable reals -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u v : A → ℝ}

theorem Measures.positive (h : Measures X u) : Lists X (fun a => 0 < u a) := by
  obtain ⟨w,hw,ew⟩ := h
  refine ⟨_,((Run.const (1/2:ℚ)).qpow Run.snd).qlt hw,fun a => ?_⟩
  constructor
  · intro hu
    obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < u a/2 by linarith)
      (show (1/2:ℝ) < 1 by norm_num)
    refine ⟨j, ?_⟩
    have he : (1/2:ℝ)^j < (w (a,j) : ℝ) := by linarith [(abs_le.mp (ew a j)).1]
    rw [← Rat.cast_lt (K:=ℝ)]
    push_cast
    exact he
  · rintro ⟨j,hj⟩
    rw [← Rat.cast_lt (K:=ℝ)] at hj
    push_cast at hj
    have he : (1/2:ℝ)^j < (w (a,j) : ℝ) := hj
    linarith [(abs_le.mp (ew a j)).2]

theorem Measures.lt (h : Measures X u) (g : Measures X v) :
    Lists X (fun a => u a < v a) := by
  exact (g.sub h).positive.ext (fun _ => sub_pos)

theorem Measures.ne (h : Measures X u) (g : Measures X v) :
    Lists X (fun a => u a ≠ v a) := by
  exact ((h.lt g).or (g.lt h)).ext (fun _ => ne_iff_lt_or_gt.symm)

theorem Measures.lower (h : Measures X u) :
    Lists X (fun p : A × ℚ => (p.2 : ℝ) < u p.1) := by
  exact Run.snd.measure.lt (h.comp Run.fst)

theorem Measures.upper (h : Measures X u) :
    Lists X (fun p : A × ℚ => u p.1 < (p.2 : ℝ)) := by
  exact (h.comp Run.fst).lt Run.snd.measure

end BoundaryDomains.Effective
