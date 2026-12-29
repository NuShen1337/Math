import Paper.Inverse.TraceAlgebra.QuotientSupport

/-! # The support formula inside the quotient, Volume II, Proposition 19.4 -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

variable [Fintype J]

theorem total_trace (w : Ultrafilter ℕ) (P : J → SeqMat)
    (hp : ∀ i n, IsProjection ((P i).val n)) :
    Tendsto (fun n => supportMass (fun i => (P i).val n)) (w : Filter ℕ)
      (𝓝 (∑ i, (tau w (quotient w (P i))).re)) := by
  exact tendsto_finsetSum Finset.univ fun i _ => rank_limit w _ (hp i)

theorem support_representatives (w : Ultrafilter ℕ) (L : J → Expr V) :
    traceValues w L = supportCosts w L := by
  ext s
  constructor
  · rintro ⟨X,P,hx,hp,rfl⟩
    obtain ⟨A,rfl,ha⟩ := unitary_tuple hx
    choose Q hq hproj using fun i => projection_lift (hp i).1 (hp i).2.1
    refine ⟨(fun n v => (A v).val n),(fun n i => (Q i).val n),ha,?_,?_⟩
    · intro i
      have hi := hp i
      rw [polynomial_image,← hq i,support_iff _ _ (hproj i)] at hi
      have he : (evaluate A (L i)).val =
          (fun n => Program.eval (fun v => (A v).val n) (L i)) :=
        funext fun n => evaluate_at A _ n
      rwa [he] at hi
    · have ht := total_trace w Q hproj
      simp_rw [hq] at ht
      exact ht
  · rintro ⟨X,P,hx,hp,ht⟩
    let A (v : V) : SeqMat := ⟨fun n => X n v,1,fun n => (hx n).norm v⟩
    let Q (i : J) : SeqMat := ⟨fun n => P n i,1,fun n => ((hp i).projection n).norm_le_one⟩
    have hQ (i : J) (n : ℕ) : IsProjection ((Q i).val n) := (hp i).projection n
    refine ⟨fun v => quotient w (A v),fun i => quotient w (Q i),
      fun v => unitary_image w (fun n => (hx n v).1),?_,tendsto_nhds_unique (total_trace w Q hQ) ht⟩
    intro i
    rw [polynomial_image,support_iff _ _ (hQ i)]
    have he : (evaluate A (L i)).val = (fun n => Program.eval (X n) (L i)) :=
      funext fun n => evaluate_at A _ n
    rw [he]
    exact hp i

theorem support_formula (L : J → Expr V) (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop) :
    IsLeast (traceValues w L) (limiting .complex L) := by
  rw [support_representatives]
  exact support_minimum L hw

end BoundaryDomains.Tracial
