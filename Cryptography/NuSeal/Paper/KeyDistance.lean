module

public import Paper.ColumnClipping
public import Paper.NativeProfile

@[expose] public section
namespace NuSeal.OriginalScalar
open FiniteLaw BatchCCA
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

private def sample (w : ColumnTape) : ScalarColumn := fun i =>
  (sampleColumn (k := 12) (w := 1044) 1600 w.1.toFin (mainColumn w.2.1) (fun i => (w.2.2 i).toFin) i : ℤ)
private def rawRes (w : MainTape) : ScalarColumn := fun i => (mainColumn w i : ℤ)
private noncomputable def rawSyn (a : ScalarMatrix) := (rawSecretLaw.iid (Fin m)).push (hashColumn a)
private noncomputable def nativeSyn (a : ScalarMatrix) :=
  (uniform : FiniteLaw ColumnTape).push (fun c => hashColumn a (sample c))

private theorem avg_deviation {I : Type} [Fintype I] (p : FiniteLaw I) (f g b : I → ℝ)
    (h : ∀ i, |f i-g i| ≤ b i) : |p.avg f - p.avg g| ≤ p.avg b := by
  unfold avg; rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro i _; rw [abs_mul,abs_of_nonneg (p.nonneg i)]
  exact mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

private theorem middle {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty C]
    (f : B → ℝ) : (mean fun w : A × B × C => f w.2.1) = mean f :=
  (mean_snd (A := A) (fun w : B × C => f w.1)).trans (mean_fst (B := C) f)

private theorem raw_mean (a : ScalarMatrix) (f : ScalarSyndrome → ℝ) :
    (rawSyn a).avg f = mean (fun w : ColumnTape => f (hashColumn a (rawRes w.2.1))) := by
  have raw : (uniform : FiniteLaw MainTape).push rawRes = rawSecretLaw.iid (Fin m) := by
    rw [← iid_uniform (I := Fin m) (J := Word 1069)]
    exact iid_push (I := Fin m) (uniform : FiniteLaw (Word 1069)) (fun w => (secretValue w : ZMod q))
  rw [rawSyn,avg_push,← raw,avg_push,avg_uniform]; exact (middle (fun w : MainTape => f (hashColumn a (rawRes w)))).symm

private theorem per_column (a : ScalarMatrix) :
    (nativeSyn a).tv uniform ≤ 1/(2:ℝ)^1044 + clipProbability + (rawSyn a).tv uniform := by
  apply tv_le_of_tests; intro f hf
  apply (abs_sub_le ((nativeSyn a).avg f) ((rawSyn a).avg f) (uniform.avg f)).trans
  apply add_le_add _ (test_le_tv _ _ _ hf)
  rw [raw_mean,nativeSyn,avg_push]
  let d (w : ColumnTape) : ℝ := if w.1=0 then 1 else 0
  let b (w : ColumnTape) : ℝ := if 1600^2 < coeffNormSq (mainColumn w.2.1) then 1 else 0
  rw [← avg_uniform (f := fun w : ColumnTape => f (hashColumn a (rawRes w.2.1)))]
  apply (avg_deviation uniform _ _ (fun w => d w+b w) (by
    intro w
    have h₁ := hf (hashColumn a (sample w))
    have h₂ := hf (hashColumn a (rawRes w.2.1))
    have close : |f (hashColumn a (sample w))-f (hashColumn a (rawRes w.2.1))| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩
    by_cases z : w.1=0
    · dsimp only [d,b]; rw [ite_eq_left z]; split <;> linarith only [close]
    · dsimp only [d,b]; rw [ite_eq_right z,zero_add]
      split
      · exact close
      · rename_i small
        have nw : w.1.toFin.val ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
        have eqn : sample w = rawRes w.2.1 := by
          funext i; simp only [sample,sampleColumn,rawRes,ite_eq_right nw,clipColumn,Nat.cast_ofNat,ite_eq_left (le_of_not_gt small)]
        rw [eqn,sub_self,abs_zero])).trans_eq
  rw [avg_uniform,mean_add]
  have ds : mean d = 1/(2:ℝ)^1044 := by
    unfold d; rw [mean_fst (B := MainTape × (Fin m → Word 12)) (fun s : Word 1044 => if s=0 then (1:ℝ) else 0)]
    simpa only [indicator,decide_eq_true_eq] using mean_eq_bit (0 : Word 1044)
  have bs : mean b = clipProbability := middle (fun w : MainTape => if 1600^2 < coeffNormSq (mainColumn w) then (1:ℝ) else 0)
  rw [ds,bs]

private abbrev MatTape := Fin n → Fin m → Word 1109
private def mat (w : MatTape) : ScalarMatrix := fun i j => residueWord (NeZero.pos q) (w i j).toFin
private abbrev Columns := Fin bits → ScalarSyndrome
private def pack (a : ScalarMatrix) (v : Columns) : PublicKey := (a,fun i j => v j i)

private theorem unpack_key (w : KeyTape) : (keygen w).1 =
    pack (mat w.1) (fun j => hashColumn (mat w.1) (sample (w.2 j))) := by
  refine Prod.ext rfl ?_; funext i j
  have h := (keygen_legal w).2 i j
  have cast (v : Fin q) : (v.val : ZMod q) = v := ZMod.natCast_zmod_val (n := q) (show ZMod q from v)
  simp only [pack]
  rw [← cast ((keygen w).1.2 i j), h]
  unfold hashColumn; apply Finset.sum_congr rfl; intro k _
  rw [cast ((keygen w).1.1 i k)]; simp only [keygen,mat,sample]
  rw [show mainColumn (w.2 j).2.1 = (fun idx => secretValue ((w.2 j).2.1 idx)) from rfl]

private theorem key_test (f : PublicKey → ℝ) : keyLaw.avg f =
    ((uniform : FiniteLaw MatTape).push mat).avg (fun a => ((nativeSyn a).iid (Fin bits)).avg (fun v => f (pack a v))) := by
  simp only [keyLaw,avg_push,avg_uniform,mean_prod,unpack_key]
  apply mean_congr; intro w
  dsimp only [nativeSyn]; rw [← iid_push,iid_uniform,avg_push,avg_uniform]

private theorem uniform_test (f : PublicKey → ℝ) : uniform.avg f =
    (uniform : FiniteLaw ScalarMatrix).avg (fun a => (uniform : FiniteLaw Columns).avg fun v => f (pack a v)) := by
  simp only [avg_uniform,mean_prod]; apply mean_congr; intro a
  let e : Columns ≃ (Fin n → Fin bits → Fin q) :=
    ⟨fun v i j => v j i,fun v j i => v i j,fun _ => rfl,fun _ => rfl⟩
  exact (mean_equiv e (fun v => f (a,v))).symm

/-- Statistical distance of the original joint (A,AX) public key, with one matrix shared by every column. -/
theorem full_public_key_bias : keyLaw.tv uniform ≤ 385/(2:ℝ)^1044 := by
  apply tv_le_of_tests; intro f hf
  let p (a : ScalarMatrix) := (nativeSyn a).iid (Fin bits)
  let test (a : ScalarMatrix) (v : Columns) := f (pack a v)
  let u : FiniteLaw Columns := uniform
  let v (a : ScalarMatrix) := (p a).avg (test a)
  let t (a : ScalarMatrix) := u.avg (test a)
  let P := (uniform : FiniteLaw MatTape).push mat
  rw [key_test,uniform_test]; change |P.avg v-uniform.avg t| ≤ _
  apply (abs_sub_le (P.avg v) (uniform.avg v) (uniform.avg t)).trans
  have mDist : P.tv uniform < 1/(2:ℝ)^1044 := matrix_bias
  have matBound := (test_le_tv P uniform v (fun a => avg_range _ (fun b => hf (pack a b)))).trans mDist.le
  let b (a : ScalarMatrix) := (bits:ℝ)*(1/(2:ℝ)^1044 + clipProbability+(rawSyn a).tv uniform)
  have col (a : ScalarMatrix) : |v a-t a| ≤ b a := by
    have h := test_le_tv (p a) u (test a) (fun y => hf (pack a y))
    apply h.trans; dsimp only [p,u]
    rw [← iid_uniform (I := Fin bits) (J := ScalarSyndrome)]
    exact (iid_tv _ _).trans (by rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_left (per_column a) (Nat.cast_nonneg _))
  have cb := avg_deviation uniform v t b col
  have lift : uniform.avg b = (bits:ℝ)*(1/(2:ℝ)^1044+clipProbability + (mean fun a => (rawSyn a).tv uniform)) := by
    dsimp only [b]; rw [avg_scalar,avg_plus,avg_const,avg_uniform]
  rw [lift] at cb
  have h : (mean fun a => (rawSyn a).tv uniform) < 1/(4*(2:ℝ)^1044) := hash_one_column rawSecretLaw secret_peak
  norm_num only [bits,Nat.cast_ofNat] at cb
  linarith only [matBound,cb,clipping_bias,h]

theorem _root_.Solution.scalar_chosen_cpa_774 : ChosenCPA774 := by
  intro R _ _ p; change _ ≤ 2*lweGap (chosenTest p)+_
  linarith only [native_chosen_cpa p, full_public_key_bias]

theorem _root_.Solution.scalar_cca2_774 : ConcreteCCA2 := by
  intro R _ _ Q D adv; change _ ≤ 2*lweGap (lweTest adv)+_+_+_
  linarith only [Solution.native_scalar_cca2 adv,full_public_key_bias]

end NuSeal.OriginalScalar
