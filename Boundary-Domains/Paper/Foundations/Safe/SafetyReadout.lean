import Paper.Foundations.Safe.MeasureEnvelope
import Paper.Foundations.Safe.MultipleCopy

/-! # Recovering a soft score from a uniformly safe window -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem unit_read {T : Graph} {d j : ℕ} (hd : 0 < d)
    (h₁ : T.B (dyadic j) - T.a ≤ 1)
    (h₂ : T.B ((1/2:ℚ)^j : ℚ) - (↑(1:ℚ):ℝ) ≤
      capped .complex T.G.Adj d ((1/2:ℚ)^j : ℚ)) :
    |(cap (T,d,(1/2:ℚ)^j):ℝ) - T.a| ≤ 1 := by
  rw [cap_eq _ hd (by positivity)]
  push_cast at h₂ ⊢
  change T.B (dyadic j) - 1 ≤ capped .complex T.G.Adj d (dyadic j) at h₂
  have hu : capped .complex T.G.Adj d (dyadic j) ≤ T.B (dyadic j) :=
    capped_le_envelope _ _ (dyadic_pos j).le hd
  have hl : T.a ≤ T.B (dyadic j) := soft_le_envelope _ _ (dyadic_pos j)
  change |capped .complex T.G.Adj d (dyadic j) - T.a| ≤ 1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Safe.measure {U : UnitGraph} (h : Safe U X)
    (q : Computes Zero query) (hx : Run X jump) : Measures X Graph.a := by
  obtain ⟨j,hj,hs⟩ := h
  have hT : Run X (fun p : Graph × ℕ => p.1.copies (2^p.2)) :=
    Run.fst.copies ((Run.const 2).npow Run.snd)
  have hY := hT.raise (.const 0) U
  have hM := hT.mass (.const 0) U
  have hz := (Run.const (1/2:ℚ)).qpow (hj.comp hY.order)
  obtain ⟨D,hD,he⟩ := cap_selection q hx hY hz (.const 1)
    (fun _ => by positivity) (fun _ => by norm_num)
  have hq := hY.finite_cap hD hz q
  refine ⟨_,(hq.qsub hM.toRat).qdiv ((Run.const (2:ℚ)).qpow Run.snd),fun T k => ?_⟩
  let Y := U.raise (T.copies (2^k)) 0
  obtain ⟨hd,hb⟩ := he (T,k)
  have h₁ := hs Y.n Y rfl (U.in_zone _ _)
  have h₂ := unit_read hd h₁ hb
  have h₃ := U.amplified T (2^k)
  push_cast at h₃ ⊢
  exact division_error h₃ h₂

end BoundaryDomains.Effective
