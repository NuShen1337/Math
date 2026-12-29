import Theoretical.Inverse.Obstruction.FinitePins
import Theoretical.Foundations.Tables.Endpoints

/-! # A single finite quota vector works at arbitrarily small windows -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem arbitrarily_often [Finite I] (f : ℕ → I) :
    ∃ i : I, ∀ m : ℕ, ∃ n ≥ m, f n = i := by
  by_contra! h
  have he : ∀ᶠ n in atTop, ∀ i, f n ≠ i := by
    apply eventually_all.mpr
    intro i
    obtain ⟨m,hm⟩ := h i
    exact eventually_atTop.mpr ⟨m,hm⟩
  obtain ⟨n,hn⟩ := he.exists
  exact hn (f n) rfl

theorem repeated_quota [Fintype I] (G : I → I → Prop)
    (hk : 0 < k) (hu : x + (Fintype.card I:ℝ)/k < soft .complex G) :
    ∃ q : I → Fin (k+1), x < (∑ v, ((q v).val:ℝ)/k) ∧
      ∀ t : ℝ, 0 < t → ∃ d, 0 < d ∧ ∃ P : Table I d, Fits .complex G t P ∧
        ∀ v, (q v).val*d ≤ k*(P v).rank := by
  obtain ⟨y,hy,hy'⟩ := exists_between hu
  obtain ⟨u,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have h (n : ℕ) : ∃ q : I → Fin (k+1), x < (∑ v, ((q v).val:ℝ)/k) ∧
      ∃ d, 0 < d ∧ ∃ P : Table I d, Fits .complex G (u n) P ∧
        ∀ v, (q v).val*d ≤ k*(P v).rank := by
    obtain ⟨d,hd,P,hp',he⟩ := below_soft (hp n) hy'
    obtain ⟨q,hq,hv⟩ := finite_quota hk hd P hp'.proj
    exact ⟨q,by linarith,d,hd,P,hp',hq⟩
  choose q hq he using h
  obtain ⟨a,ha⟩ := arbitrarily_often q
  obtain ⟨n,_,hn⟩ := ha 0
  refine ⟨a,hn ▸ hq n,fun t ht' => ?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually_lt_const ht')
  obtain ⟨N,hN,heq⟩ := ha m
  obtain ⟨d,hd,P,hf,hr⟩ := he N
  exact ⟨d,hd,P,⟨hf.proj,hf.coeff,fun i j hij => (hf.edge i j hij).trans (hm N hN).le⟩,
    heq ▸ hr⟩

end BoundaryDomains.RankRing
