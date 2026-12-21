import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter8.RieszFischer
import TratadoIntegracion.Chapter7.LinearLebesgue

/-!
# Capítulo 8, Sección 8.4 — Densidad, aproximación continua, traslaciones y separabilidad

Certificación en nivel `lean-structural` sobre `ℝ` de los cuatro resultados de §8.4 de
`TINT-C08 v1.0.0` (100 % libre de `AC` pleno, sin atajos externos y sin referencias a Vitali):

- `TINT-PRO-00040` (`choice-use: none`): Densidad de las funciones simples integrables
  `𝒮_int(μ)` en `L^p(μ)` para todo `1 ≤ p < ∞`.
- `TINT-DEF-00036` (`choice-use: none`): Soporte, espacio `C_c(ℝⁿ)`, funciones escalonadas,
  escalonadas racionales, operador de traslación `τ_h` y separabilidad de espacios normados.
- `TINT-THM-00044` (`choice-use: AC_omega`): Para `n ≥ 1` y `1 ≤ p < ∞`: densidad de
  escalonadas racionales, densidad de `C_c(ℝⁿ)`, continuidad en `L^p` de las traslaciones y
  separabilidad de `L^p(ℝⁿ, λ_n)`.
- `TINT-CEX-00021` (`choice-use: AC_omega`): Fracaso en `L^∞(ℝ, λ₁)` de la continuidad de las
  traslaciones, de la densidad de continuas y de la separabilidad (vía intervalos encajados).
-/

namespace TratadoIntegracion.Chapter8.DensitySeparability

open Filter
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter7.LinearLebesgue
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter8.RieszFischer

/-! ### Auxiliares locales de uso compartido en `Chapter8` -/

lemma ofReal_mono_c8 {a b : ℝ} (h : a ≤ b) : ofReal a ≤ ofReal b :=
  max_le_max h le_rfl

lemma rpow_pos_c8 {x : ℝ} (hx : 0 < x) (p : ℝ) : 0 < TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow; rw [if_pos hx]; exact TINT_LEM_00011_exp_pos _

lemma rpow_nonneg_c8 (x p : ℝ) : 0 ≤ TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow
  split_ifs
  · exact le_of_lt (TINT_LEM_00011_exp_pos _)
  · exact le_rfl

lemma rpow_one_right_c8 {x : ℝ} (hx : 0 ≤ x) : TINT_LEM_00011_rpow x 1 = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]
  · unfold TINT_LEM_00011_rpow; rw [if_pos hpos, one_mul, TINT_LEM_00011_ln_properties.1 x hpos]

lemma rpow_one_left_c8 (_p : ℝ) : TINT_LEM_00011_rpow 1 _p = 1 := by
  unfold TINT_LEM_00011_rpow
  rw [if_pos zero_lt_one, TINT_LEM_00011_ln_properties.2.2.1, mul_zero]
  have h0 := TINT_LEM_00011_exp_add 0 0
  rw [add_zero] at h0
  nlinarith [TINT_LEM_00011_exp_pos 0]

lemma rpow_mul_c8 {x p q : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hq : 0 < q) :
    TINT_LEM_00011_rpow (TINT_LEM_00011_rpow x p) q = TINT_LEM_00011_rpow x (p * q) :=
  TINT_LEM_00011_rpow_properties.2.2.2.2.1 x p q hx hp hq

lemma rpow_add_c8 {x : ℝ} (hx : 0 < x) (p q : ℝ) :
    TINT_LEM_00011_rpow x (p + q) = TINT_LEM_00011_rpow x p * TINT_LEM_00011_rpow x q := by
  unfold TINT_LEM_00011_rpow
  rw [if_pos hx, if_pos hx, if_pos hx, add_mul, TINT_LEM_00011_exp_add]

lemma rpow_mono_c8 {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) (hxy : x ≤ y) :
    TINT_LEM_00011_rpow x p ≤ TINT_LEM_00011_rpow y p :=
  (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 p hp).monotoneOn
    (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hxy

lemma rpow_mul_base_c8 {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (_hp : 0 < p) :
    TINT_LEM_00011_rpow (x * y) p = TINT_LEM_00011_rpow x p * TINT_LEM_00011_rpow y p := by
  rcases eq_or_lt_of_le hx with rfl | hxp
  · rw [zero_mul, show TINT_LEM_00011_rpow 0 p = 0 by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)], zero_mul]
  · rcases eq_or_lt_of_le hy with rfl | hyp
    · rw [mul_zero, show TINT_LEM_00011_rpow 0 p = 0 by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)], mul_zero]
    · unfold TINT_LEM_00011_rpow
      rw [if_pos (mul_pos hxp hyp), if_pos hxp, if_pos hyp,
        TINT_LEM_00011_ln_properties.2.2.2.1 x y hxp hyp, mul_add, TINT_LEM_00011_exp_add]

lemma rpow_to_nat_c8 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    TINT_LEM_00011_rpow x (n : ℝ) = x ^ n := by
  have h := TINT_LEM_00011_rpow_properties.1 x n hx hn
  norm_cast at h

lemma ofReal_zero_c8 : ofReal 0 = 0 := by
  rw [ofReal_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]; rfl

lemma ofReal_one_c8 : ofReal 1 = 1 := by
  rw [ofReal_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]; rfl

lemma ofReal_add_c8 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal (a + b) = ofReal a + ofReal b := by
  rw [ofReal_of_nonneg ha, ofReal_of_nonneg hb, ofReal_of_nonneg (add_nonneg ha hb),
    finite_add_finite]

lemma ofReal_mul_c8 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal (a * b) = ofReal a * ofReal b := by
  rw [ofReal_of_nonneg ha, ofReal_of_nonneg hb, ofReal_of_nonneg (mul_nonneg ha hb),
    finite_mul_finite]

private noncomputable def simpleIndicatorC8 {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    {E : Set X} (hE : E ∈ M.sets) : TINT_DEF_00024_SimpleNNFun M where
  toFun := TINT_DEF_00024_indicator E
  nonneg := indicator_nonneg E
  measurable := realMeasurable_indicator hE
  finite_range := (({0, 1} : Set ℝ).toFinite).subset fun _ ⟨x, hx⟩ => by
    subst hx; unfold TINT_DEF_00024_indicator; split_ifs <;> simp

lemma nnIntegral_indicator_c8 {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator E) = μ E := by
  let hs := simpleIndicatorC8 M hE
  have hcons := TINT_PRO_00032_consistent_simple μ hs
  have heq : hs.toNNFun = TINT_DEF_00024_nnIndicator E := by
    funext x
    unfold TINT_DEF_00024_SimpleNNFun.toNNFun TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ E
    · rw [if_pos hx]; change finite (TINT_DEF_00024_indicator E x) _ = 1
      apply ext_finite; show TINT_DEF_00024_indicator E x = 1; exact if_pos hx
    · rw [if_neg hx]; change finite (TINT_DEF_00024_indicator E x) _ = 0
      apply ext_finite; show TINT_DEF_00024_indicator E x = 0; exact if_neg hx
  rw [← heq, hcons]
  have hrepr := TINT_PRO_00031_repr_independent μ hs ({0} : Finset ℕ) (fun _ => 1)
    (fun _ => E) (fun _ _ => zero_le_one) (fun _ _ => hE) fun x => by
    simp only [Finset.sum_singleton, one_mul]; rfl
  rw [hrepr, Finset.sum_singleton, ofReal_one_c8, one_mul]

lemma normed_add_neg_cancel_c8 {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u : V) :
    N.add u (N.neg u) = N.zero := by
  rw [N.add_comm, N.neg_add_cancel]

lemma normed_norm_sub_comm_c8 {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u v : V) :
    N.norm (N.add u (N.neg v)) = N.norm (N.add v (N.neg u)) := by
  have hzs : N.smul 0 u = N.zero := (N.norm_eq_zero_iff _).mp (by rw [N.norm_smul, abs_zero, zero_mul])
  have hneg : ∀ w : V, N.neg w = N.smul (-1) w := fun w => by
    have h1 : N.add w (N.smul (-1) w) = N.zero := by
      calc N.add w (N.smul (-1) w)
          = N.add (N.smul 1 w) (N.smul (-1) w) := by rw [N.one_smul]
        _ = N.smul (1 + (-1)) w := (N.add_smul 1 (-1) w).symm
        _ = N.smul 0 w := by norm_num
        _ = N.zero := (N.norm_eq_zero_iff _).mp (by rw [N.norm_smul, abs_zero, zero_mul])
    calc N.neg w
        = N.add (N.neg w) N.zero := by rw [N.add_comm, N.zero_add]
      _ = N.add (N.neg w) (N.add w (N.smul (-1) w)) := by rw [h1]
      _ = N.add (N.add (N.neg w) w) (N.smul (-1) w) := (N.add_assoc _ _ _).symm
      _ = N.add N.zero (N.smul (-1) w) := by rw [N.neg_add_cancel]
      _ = N.smul (-1) w := N.zero_add _
  have heq : N.neg (N.add u (N.neg v)) = N.add v (N.neg u) := by
    rw [hneg (N.add u (N.neg v)), N.smul_add, ← hneg u, hneg v, ← N.mul_smul,
      show (-1 : ℝ) * (-1) = 1 by norm_num, N.one_smul, N.add_comm]
  have hn : N.norm (N.neg (N.add u (N.neg v))) = N.norm (N.add u (N.neg v)) := by
    rw [hneg, N.norm_smul]; norm_num
  rw [← hn, heq]

lemma realMeasurable_of_continuous_c8 {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) g := fun c =>
  TINT_THM_00025_borel_subset_lebesgue n fun _ hM' => hM' (by
    have hopen : IsOpen { x : Fin n → ℝ | c < g x } := isOpen_lt continuous_const hg
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    refine ⟨r, hr, fun y hy => hball ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; simpa [Real.dist_eq] using hy i)

lemma realMeasurable_of_continuous1D_c8 {g : ℝ → ℝ} (hg : Continuous g) :
    TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D g := fun c =>
  borelR_subset_lebesgue1D fun _ hM' => hM' (by
    change IsOpen { x : ℝ | c < g x }
    exact isOpen_lt continuous_const hg)

lemma lpNorm_fin_indicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp : 1 ≤ p)
    {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (TINT_DEF_00024_indicator E)) =
      TINT_DEF_00034_nnPow (μ E) (1 / p) (div_pos one_pos (by linarith)) := by
  have hp0 : 0 < p := by linarith
  dsimp only [TINT_DEF_00034_lpNorm]
  congr 1
  have heq : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_DEF_00024_indicator E) x)) p hp0) =
      TINT_DEF_00024_nnIndicator E := by
    funext x
    change TINT_DEF_00034_nnPow (extAbs (.finite (TINT_DEF_00024_indicator E x))) p hp0 = _
    rw [extAbs_fin]
    unfold TINT_DEF_00024_indicator TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ E
    · rw [if_pos hx, if_pos hx, abs_one, ofReal_one_c8, nnPow_one hp0]
    · rw [if_neg hx, if_neg hx, abs_zero, ofReal_zero_c8, nnPow_zero hp0]
  rw [heq, nnIntegral_indicator_c8 μ hE]

lemma lpNorm_fin_pow_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp : 1 ≤ p)
    (f : X → TINT_DEF_00015_ExtReal) :
    TINT_DEF_00034_nnPow (TINT_DEF_00034_lpNorm μ (.fin p hp) f) p (by linarith) =
      TINT_DEF_00026_nnIntegral μ
        (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p (by linarith)) := by
  have hp0 : 0 < p := by linarith
  dsimp only [TINT_DEF_00034_lpNorm]
  exact nnPow_inv_cancel _ hp0

lemma realMeasurable_const_c8 {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) (c : ℝ) :
    TINT_DEF_00023_RealMeasurable M (fun _ => c) :=
  extMeasurable_const M (.finite c)

lemma realMeasurable_finset_sum {X ι : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (s : Finset ι) (F : ι → X → ℝ) (hF : ∀ i ∈ s, TINT_DEF_00023_RealMeasurable M (F i)) :
    TINT_DEF_00023_RealMeasurable M (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using realMeasurable_const_c8 M 0
  | @insert i₀ s hi₀ ih =>
    have heq : (fun x => ∑ i ∈ insert i₀ s, F i x) = fun x => F i₀ x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert hi₀
    rw [heq]
    exact realMeasurable_add (hF i₀ (Finset.mem_insert_self i₀ s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma lpQuot_norm_mk {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    (f : X → ℝ) (hf : TINT_DEF_00034_InLp μ e (ofRealFun f)) :
    TINT_PRO_00038_lpQuot_norm μ e (Quotient.mk (lpSetoid μ e) ⟨ofRealFun f, hf⟩) =
      (TINT_DEF_00034_lpNorm μ e (ofRealFun f)).toReal := rfl

lemma lpQuot_sub_norm_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    (f g : X → ℝ) (hf : TINT_DEF_00034_InLp μ e (ofRealFun f))
    (hg : TINT_DEF_00034_InLp μ e (ofRealFun g)) :
    (TINT_PRO_00038_lpQuot_normedSpace μ e).norm
      ((TINT_PRO_00038_lpQuot_normedSpace μ e).add
        (Quotient.mk (lpSetoid μ e) ⟨ofRealFun f, hf⟩)
        ((TINT_PRO_00038_lpQuot_normedSpace μ e).neg
          (Quotient.mk (lpSetoid μ e) ⟨ofRealFun g, hg⟩))) =
      (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => f x - g x))).toReal := by
  dsimp only [TINT_PRO_00038_lpQuot_normedSpace, TINT_PRO_00038_lpQuot_norm,
    TINT_PRO_00038_lpQuot_add, TINT_PRO_00038_lpQuot_neg, TINT_PRO_00038_lpQuot_smul]
  rw [Quotient.lift_mk, Quotient.lift₂_mk, Quotient.lift_mk]
  congr 2; funext x
  dsimp only [TINT_THM_00042_lpAdd, ofRealFun, TINT_PRO_00037_realRep, extToReal]
  congr 1; ring

lemma lpDiff_inLp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    {f g : X → ℝ} (hf : TINT_DEF_00034_InLp μ e (ofRealFun f))
    (hg : TINT_DEF_00034_InLp μ e (ofRealFun g)) :
    TINT_DEF_00034_InLp μ e (ofRealFun (fun x => f x - g x)) := by
  have hneg := ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.2 (-1) g hg).1
  have hsum := ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.1 f (fun x => (-1) * g x) hf hneg).1
  have heq : (fun x => f x + (-1) * g x) = fun x => f x - g x := by funext x; ring
  rwa [heq] at hsum

lemma lpNorm_finset_sum_le_c8 {X ι : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    (I : Finset ι) (F : ι → X → ℝ) (hF : ∀ i ∈ I, TINT_DEF_00034_InLp μ e (ofRealFun (F i))) :
    TINT_DEF_00034_InLp μ e (ofRealFun (fun x => ∑ i ∈ I, F i x)) ∧
    (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => ∑ i ∈ I, F i x))).toReal ≤
      ∑ i ∈ I, (TINT_DEF_00034_lpNorm μ e (ofRealFun (F i))).toReal := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := (TINT_THM_00042_lpReal_vector_seminorm μ e).1
    have hn0 : TINT_DEF_00034_lpNorm μ e (ofRealFun (fun _ : X => (0 : ℝ))) = 0 :=
      (TINT_PRO_00037_homog_ae_zero μ e).2.2 _ h0.1 |>.mpr ⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩
    exact ⟨h0, by rw [hn0]; rfl⟩
  | @insert i₀ I hi₀ ih =>
    have ih' := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum := (TINT_THM_00042_lpReal_vector_seminorm μ e).2.1
      (F i₀) (fun x => ∑ i ∈ I, F i x) (hF i₀ (Finset.mem_insert_self i₀ I)) ih'.1
    have heq : (fun x => F i₀ x + ∑ i ∈ I, F i x) = fun x => ∑ i ∈ insert i₀ I, F i x := by
      funext x; exact (Finset.sum_insert (f := fun i => F i x) hi₀).symm
    rw [heq] at hsum
    refine ⟨hsum.1, ?_⟩
    rw [Finset.sum_insert hi₀]
    exact le_trans hsum.2 (add_le_add le_rfl ih'.2)

lemma measure_biUnion_finset_le {X ι : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (I : Finset ι) (E : ι → Set X)
    (hE : ∀ i ∈ I, E i ∈ M.sets) :
    μ (⋃ i ∈ I, E i) ≤ ∑ i ∈ I, μ (E i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using le_of_eq μ.empty
  | @insert i₀ I hi₀ ih =>
    have hU : (⋃ i ∈ insert i₀ I, E i) = E i₀ ∪ ⋃ i ∈ I, E i := by ext x; simp
    have h1 := measure_union_le μ (hE i₀ (Finset.mem_insert_self i₀ I))
      (M.biUnion_finset_mem I E fun i hi => hE i (Finset.mem_insert_of_mem hi))
    rw [hU, Finset.sum_insert hi₀]
    exact le_trans h1 (nn_add_le_add le_rfl (ih fun i hi => hE i (Finset.mem_insert_of_mem hi)))

lemma real_lpNorm_le_of_bound {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp : 1 ≤ p)
    {f : X → ℝ} (hf : TINT_DEF_00023_RealMeasurable M f)
    {E : Set X} (hE : E ∈ M.sets) (hEfin : μ E < posInf)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * TINT_DEF_00024_indicator E x) :
    TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun f) ∧
    (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun f)).toReal ≤
      C * TINT_LEM_00011_rpow (μ E).toReal (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hle : ∀ x, TINT_DEF_00034_nnPow (extAbs (ofRealFun f x)) p hp0 ≤
      ofReal (TINT_LEM_00011_rpow C p) * TINT_DEF_00024_nnIndicator E x := fun x => by
    change TINT_DEF_00034_nnPow (extAbs (.finite (f x))) p hp0 ≤ _
    rw [extAbs_fin]
    have hbx := hb x
    by_cases hx : x ∈ E
    · simp only [TINT_DEF_00024_indicator, if_pos hx, mul_one] at hbx
      simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
      rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 C p)]
      exact rpow_mono_c8 (abs_nonneg _) hC hp0 hbx
    · simp only [TINT_DEF_00024_indicator, if_neg hx, mul_zero] at hbx
      simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
      have hf0 : |f x| = 0 := le_antisymm hbx (abs_nonneg _)
      rw [hf0, ofReal_zero_c8, nnPow_zero hp0]
  have hint : TINT_DEF_00026_nnIntegral μ
      (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun f x)) p hp0) ≤
      ofReal (TINT_LEM_00011_rpow C p) * μ E := by
    calc TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun f x)) p hp0)
        ≤ TINT_DEF_00026_nnIntegral μ (fun x => ofReal (TINT_LEM_00011_rpow C p) * TINT_DEF_00024_nnIndicator E x) :=
          (TINT_PRO_00032_mono_homog_null μ _ _).1 hle
      _ = ofReal (TINT_LEM_00011_rpow C p) * TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator E) :=
          (TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator E) (TINT_DEF_00024_nnIndicator E)).2.2.1
            (TINT_LEM_00011_rpow C p) (rpow_nonneg_c8 C p)
      _ = ofReal (TINT_LEM_00011_rpow C p) * μ E := by rw [nnIntegral_indicator_c8 μ hE]
  obtain ⟨mE, hmE0, hmEeq⟩ := (lt_posInf_iff_exists_finite _).mp hEfin
  have hnorm_le : TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun f) ≤
      ofReal (C * TINT_LEM_00011_rpow mE (1 / p)) := by
    dsimp only [TINT_DEF_00034_lpNorm]
    calc TINT_DEF_00034_nnPow
            (TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun f x)) p hp0))
            (1 / p) (by positivity)
        ≤ TINT_DEF_00034_nnPow (ofReal (TINT_LEM_00011_rpow C p) * μ E) (1 / p) (by positivity) :=
          nnPow_mono (by positivity) hint
      _ = ofReal (C * TINT_LEM_00011_rpow mE (1 / p)) := by
          rw [hmEeq, ofReal_of_nonneg (rpow_nonneg_c8 C p),
            ofReal_of_nonneg (mul_nonneg hC (rpow_nonneg_c8 mE (1 / p))), finite_mul_finite]
          apply ext_finite
          show TINT_LEM_00011_rpow (TINT_LEM_00011_rpow C p * mE) (1 / p) =
            C * TINT_LEM_00011_rpow mE (1 / p)
          rw [rpow_mul_base_c8 (rpow_nonneg_c8 C p) hmE0 (by positivity),
            rpow_mul_c8 hC hp0 (by positivity), mul_one_div_cancel (ne_of_gt hp0),
            rpow_one_right_c8 hC]
  have hfin_rhs : ofReal (C * TINT_LEM_00011_rpow mE (1 / p)) < posInf := by
    rw [ofReal_of_nonneg (mul_nonneg hC (rpow_nonneg_c8 mE (1 / p)))]; trivial
  have hmem : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun f) :=
    ⟨hf, lt_of_le_of_lt hnorm_le hfin_rhs⟩
  have hto : (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun f)).toReal ≤
      C * TINT_LEM_00011_rpow (μ E).toReal (1 / p) := by
    have h := toReal_le_toReal hfin_rhs hnorm_le
    rw [toReal_ofReal_of_nonneg (mul_nonneg hC (rpow_nonneg_c8 mE (1 / p)))] at h
    rw [hmEeq]; exact h
  exact ⟨hmem, hto⟩

lemma nnIntegral_le_ofReal_bound {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_NNExtReal}
    {E : Set X} (hE : E ∈ M.sets) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, f x ≤ ofReal C * TINT_DEF_00024_nnIndicator E x) :
    TINT_DEF_00026_nnIntegral μ f ≤ ofReal C * μ E := by
  calc TINT_DEF_00026_nnIntegral μ f
      ≤ TINT_DEF_00026_nnIntegral μ (fun x => ofReal C * TINT_DEF_00024_nnIndicator E x) :=
        (TINT_PRO_00032_mono_homog_null μ _ _).1 hb
    _ = ofReal C * TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator E) :=
        (TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator E) (TINT_DEF_00024_nnIndicator E)).2.2.1 C hC
    _ = ofReal C * μ E := by rw [nnIntegral_indicator_c8 μ hE]

/-! ### `TINT-PRO-00040` (§8.4.1): Densidad de las funciones simples integrables en `L^p(μ)` -/

/-- `TINT-PRO-00040`: Subespacio `𝒮_int(μ)` de funciones simples reales medibles de soporte de
medida finita: `s(x) = ∑_{j < m} c_j · 1_{E_j}(x)` con `E_j ∈ ℳ` y `μ(E_j) < +∞`. -/
def TINT_PRO_00040_IsIntegrableSimple {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (s : X → ℝ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (E : Fin m → Set X),
    (∀ j, E j ∈ M.sets) ∧
    (∀ j, μ (E j) < posInf) ∧
    ∀ x, s x = ∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x

/-- Auxiliar: toda diferencia de dos funciones simples no negativas de soporte finito pertenece a `𝒮_int(μ)`. -/
private lemma isIntegrableSimple_of_simpleNN_sub {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (sp sn : TINT_DEF_00024_SimpleNNFun M)
    (hsp : ∀ c ∈ sp.canonicalValues, 0 < c → μ (sp.fiber c) < posInf)
    (hsn : ∀ c ∈ sn.canonicalValues, 0 < c → μ (sn.fiber c) < posInf) :
    TINT_PRO_00040_IsIntegrableSimple μ (fun x => sp.toFun x - sn.toFun x) := by
  classical
  let Pp : Finset ℝ := sp.canonicalValues.filter (fun c => 0 < c)
  let Pn : Finset ℝ := sn.canonicalValues.filter (fun c => 0 < c)
  let ep := Pp.equivFin
  let en := Pn.equivFin
  refine ⟨Pp.card + Pn.card,
    fun j => Fin.addCases (fun i => (ep.symm i).1) (fun i => -(en.symm i).1) j,
    fun j => Fin.addCases (fun i => sp.fiber (ep.symm i).1) (fun i => sn.fiber (en.symm i).1) j,
    ?_, ?_, ?_⟩
  · intro j
    cases j using Fin.addCases with
    | left i => simp only [Fin.addCases_left]; exact sp.fiber_measurable _
    | right i => simp only [Fin.addCases_right]; exact sn.fiber_measurable _
  · intro j
    cases j using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      have hm := Finset.mem_filter.mp (ep.symm i).2
      exact hsp _ hm.1 hm.2
    | right i =>
      simp only [Fin.addCases_right]
      have hm := Finset.mem_filter.mp (en.symm i).2
      exact hsn _ hm.1 hm.2
  · intro x
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib]
    have h1 : ∑ i : Fin Pp.card, (ep.symm i).1 * TINT_DEF_00024_indicator (sp.fiber (ep.symm i).1) x =
        sp.toFun x := by
      have hs := Fintype.sum_equiv ep.symm
        (fun i => (ep.symm i).1 * TINT_DEF_00024_indicator (sp.fiber (ep.symm i).1) x)
        (fun c : { r // r ∈ Pp } => c.1 * TINT_DEF_00024_indicator (sp.fiber c.1) x)
        (fun _ => rfl)
      rw [hs, Finset.sum_coe_sort Pp (fun c => c * TINT_DEF_00024_indicator (sp.fiber c) x)]
      have hcan := sp.canonical_repr x
      rw [hcan]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot => ?_
      have h0 : c = 0 := by
        have hnn := sp.mem_canonicalValues_nonneg hc
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hc, lt_of_le_of_ne hnn (Ne.symm hne)⟩)
      simp [h0]
    have h2 : ∑ i : Fin Pn.card, (en.symm i).1 * TINT_DEF_00024_indicator (sn.fiber (en.symm i).1) x =
        sn.toFun x := by
      have hs := Fintype.sum_equiv en.symm
        (fun i => (en.symm i).1 * TINT_DEF_00024_indicator (sn.fiber (en.symm i).1) x)
        (fun c : { r // r ∈ Pn } => c.1 * TINT_DEF_00024_indicator (sn.fiber c.1) x)
        (fun _ => rfl)
      rw [hs, Finset.sum_coe_sort Pn (fun c => c * TINT_DEF_00024_indicator (sn.fiber c) x)]
      have hcan := sn.canonical_repr x
      rw [hcan]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot => ?_
      have h0 : c = 0 := by
        have hnn := sn.mem_canonicalValues_nonneg hc
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hc, lt_of_le_of_ne hnn (Ne.symm hne)⟩)
      simp [h0]
    rw [h1, h2]; ring

/-- `TINT-PRO-00040`: Inclusión `𝒮_int(μ) ⊆ ℒ^p(μ)` para `1 ≤ p < ∞`. -/
theorem TINT_PRO_00040_integrableSimple_subset_Lp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp : 1 ≤ p)
    {s : X → ℝ} (hs : TINT_PRO_00040_IsIntegrableSimple μ s) :
    TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun s) := by
  obtain ⟨m, c, E, hEm, hEfin, heq⟩ := hs
  have hs_eq : s = fun x => ∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x := funext heq
  rw [hs_eq]
  refine (lpNorm_finset_sum_le_c8 μ (.fin p hp) Finset.univ
    (fun j x => c j * TINT_DEF_00024_indicator (E j) x) fun j _ => ?_).1
  have hterm := (real_lpNorm_le_of_bound μ hp
    (realMeasurable_mul (realMeasurable_const_c8 M (c j)) (realMeasurable_indicator (hEm j)))
    (hEm j) (hEfin j) (abs_nonneg (c j)) fun x => by
      rw [abs_mul, abs_of_nonneg (indicator_nonneg _ x)]).1
  exact hterm

/-- `TINT-PRO-00040`: Aproximación puntual y en norma `L^p` (`1 ≤ p < ∞`) por `s_k ∈ 𝒮_int(μ)`. -/
theorem TINT_PRO_00040_simple_approx_Lp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp : 1 ≤ p)
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00034_InLp μ (.fin p hp) f) :
    ∃ s : ℕ → X → ℝ,
      (∀ k, TINT_PRO_00040_IsIntegrableSimple μ (s k)) ∧
      (∀ k x, ofReal |s k x| ≤ extAbs (f x)) ∧
      (∀ x, Tendsto (fun k => s k x) atTop (nhds (TINT_PRO_00037_realRep f x))) ∧
      Tendsto (fun k => (TINT_DEF_00034_lpNorm μ (.fin p hp)
        (ofRealFun (fun x => s k x - TINT_PRO_00037_realRep f x))).toReal) atTop (nhds 0) := by
  have hp0 : 0 < p := by linarith
  let fr : X → ℝ := TINT_PRO_00037_realRep f
  have hfr_spec := TINT_PRO_00037_finite_ae_and_realRep μ hf
  have hfr_m : TINT_DEF_00023_RealMeasurable M fr := hfr_spec.2.1
  let fp : X → TINT_DEF_00015_NNExtReal := fun x => ofReal (max (fr x) 0)
  let fn : X → TINT_DEF_00015_NNExtReal := fun x => ofReal (max (-fr x) 0)
  have hfp_m : TINT_DEF_00023_NNMeasurable M fp :=
    nnMeasurable_congr (TINT_PRO_00030_algebra M hfr_m hfr_m).2.2.2.2.1 fun x => by
      change extPosPart (.finite (fr x)) = ofReal (max (fr x) 0)
      rw [ofReal_of_nonneg (le_max_right _ _)]; rfl
  have hfn_m : TINT_DEF_00023_NNMeasurable M fn :=
    nnMeasurable_congr (TINT_PRO_00030_algebra M hfr_m hfr_m).2.2.2.2.2.1 fun x => by
      change extNegPart (.finite (fr x)) = ofReal (max (-fr x) 0)
      rw [ofReal_of_nonneg (le_max_right _ _)]; rfl
  let sp : ℕ → TINT_DEF_00024_SimpleNNFun M := TINT_THM_00028_dyadicApprox fp hfp_m
  let sn : ℕ → TINT_DEF_00024_SimpleNNFun M := TINT_THM_00028_dyadicApprox fn hfn_m
  have hsp_prop := TINT_THM_00028_simple_approximation fp hfp_m
  have hsn_prop := TINT_THM_00028_simple_approximation fn hfn_m
  let s : ℕ → X → ℝ := fun k x => (sp k).toFun x - (sn k).toFun x
  have hdisj : ∀ k x, (sp k).toFun x = 0 ∨ (sn k).toFun x = 0 := fun k x => by
    by_cases hx : 0 ≤ fr x
    · right
      have h0 : fn x = 0 := by
        dsimp only [fn]; rw [max_eq_right (by linarith : -fr x ≤ 0), ofReal_zero_c8]
      have hle := hsn_prop.2.2.1 k x
      rw [h0] at hle
      exact le_antisymm hle ((sn k).nonneg x)
    · left
      have h0 : fp x = 0 := by
        dsimp only [fp]; rw [max_eq_right (by linarith : fr x ≤ 0), ofReal_zero_c8]
      have hle := hsp_prop.2.2.1 k x
      rw [h0] at hle
      exact le_antisymm hle ((sp k).nonneg x)
  have hfr_abs_int : TINT_DEF_00026_nnIntegral μ
      (fun x => TINT_DEF_00034_nnPow (ofReal |fr x|) p hp0) < posInf := by
    have h := hf.2
    rw [← hfr_spec.2.2.2] at h
    dsimp only [TINT_DEF_00034_lpNorm] at h
    rw [nnPow_lt_posInf_iff] at h
    convert h using 2; funext x
    change TINT_DEF_00034_nnPow (ofReal |fr x|) p hp0 =
      TINT_DEF_00034_nnPow (extAbs (.finite (fr x))) p hp0
    rw [extAbs_fin]
  have hfib_fin : ∀ (q : X → TINT_DEF_00015_NNExtReal) (hqm : TINT_DEF_00023_NNMeasurable M q)
      (hq_le : ∀ x, q x ≤ ofReal |fr x|) (k : ℕ) (c : ℝ),
      c ∈ (TINT_THM_00028_dyadicApprox q hqm k).canonicalValues → 0 < c →
      μ ((TINT_THM_00028_dyadicApprox q hqm k).fiber c) < posInf := fun q hqm hq_le k c _ hcpos => by
    let sk := TINT_THM_00028_dyadicApprox q hqm k
    have hsk_le := (TINT_THM_00028_simple_approximation q hqm).2.2.1 k
    have hsub : sk.fiber c ⊆
        { x : X | ofReal (TINT_LEM_00011_rpow c p) ≤ TINT_DEF_00034_nnPow (ofReal |fr x|) p hp0 } := by
      intro x hx
      have hxc : sk.toFun x = c := hx
      have h1 : ofReal c ≤ ofReal |fr x| := by
        have hnn := hsk_le x
        unfold TINT_DEF_00024_SimpleNNFun.toNNFun at hnn
        rw [ofReal_of_nonneg (le_of_lt hcpos)]
        exact le_trans (le_of_eq (ext_finite hxc.symm)) (le_trans hnn (hq_le x))
      have h2 := nnPow_mono hp0 h1
      have hl : TINT_DEF_00034_nnPow (ofReal c) p hp0 = ofReal (TINT_LEM_00011_rpow c p) := by
        rw [ofReal_of_nonneg (le_of_lt hcpos), ofReal_of_nonneg (rpow_nonneg_c8 c p)]; rfl
      rwa [hl] at h2
    have hmarkov := (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x =>
      show ofReal (TINT_LEM_00011_rpow c p) * TINT_DEF_00024_nnIndicator (sk.fiber c) x ≤
        TINT_DEF_00034_nnPow (ofReal |fr x|) p hp0 by
        by_cases hx : x ∈ sk.fiber c
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]; exact hsub hx
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; exact zero_le _
    rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator (sk.fiber c))
      (TINT_DEF_00024_nnIndicator (sk.fiber c))).2.2.1 _ (rpow_nonneg_c8 c p),
      nnIntegral_indicator_c8 μ (sk.fiber_measurable c)] at hmarkov
    have hlt := lt_of_le_of_lt hmarkov hfr_abs_int
    by_contra hinf
    have heq_inf : μ (sk.fiber c) = posInf := by
      cases hμ : μ (sk.fiber c) with
      | posInf => rfl
      | finite _ _ => exfalso; exact hinf (by rw [hμ]; trivial)
    rw [heq_inf, ofReal_of_nonneg (rpow_nonneg_c8 c p),
      finite_mul_posInf_of_pos (rpow_pos_c8 hcpos p)] at hlt
    exact lt_irrefl _ hlt
  have hs_int : ∀ k, TINT_PRO_00040_IsIntegrableSimple μ (s k) := fun k =>
    isIntegrableSimple_of_simpleNN_sub μ (sp k) (sn k)
      (hfib_fin fp hfp_m (fun x => ofReal_mono_c8 (max_le (le_abs_self _) (abs_nonneg _))) k)
      (hfib_fin fn hfn_m (fun x => ofReal_mono_c8 (max_le (neg_le_abs _) (abs_nonneg _))) k)
  have hs_le_fr : ∀ k x, |s k x| ≤ |fr x| := fun k x => by
    have hp_le : (sp k).toFun x ≤ max (fr x) 0 := by
      have h := hsp_prop.2.2.1 k x
      dsimp only [fp] at h
      rw [ofReal_of_nonneg (le_max_right _ _)] at h
      exact h
    have hn_le : (sn k).toFun x ≤ max (-fr x) 0 := by
      have h := hsn_prop.2.2.1 k x
      dsimp only [fn] at h
      rw [ofReal_of_nonneg (le_max_right _ _)] at h
      exact h
    dsimp only [s]
    rcases hdisj k x with h0 | h0
    · rw [h0, zero_sub, abs_neg, abs_of_nonneg ((sn k).nonneg x)]
      exact le_trans hn_le (max_le (neg_le_abs _) (abs_nonneg _))
    · rw [h0, sub_zero, abs_of_nonneg ((sp k).nonneg x)]
      exact le_trans hp_le (max_le (le_abs_self _) (abs_nonneg _))
  have hs_le_f : ∀ k x, ofReal |s k x| ≤ extAbs (f x) := fun k x => by
    cases hfx : f x with
    | posInf => simp [extAbs]
    | negInf => simp [extAbs]
    | finite r =>
      have hfrx : fr x = r := by dsimp only [fr, TINT_PRO_00037_realRep, extToReal]; rw [hfx]
      show ofReal |s k x| ≤ extAbs (.finite r)
      rw [extAbs_fin, ← hfrx]
      exact ofReal_mono_c8 (hs_le_fr k x)
  have hs_lim : ∀ x, Tendsto (fun k => s k x) atTop (nhds (fr x)) := fun x => by
    have hp_lim := hsp_prop.2.2.2.2.1 x (max (fr x) 0) (le_max_right _ _)
      (ofReal_of_nonneg (le_max_right _ _))
    have hn_lim := hsn_prop.2.2.2.2.1 x (max (-fr x) 0) (le_max_right _ _)
      (ofReal_of_nonneg (le_max_right _ _))
    have hdiff := hp_lim.sub hn_lim
    have heq : max (fr x) 0 - max (-fr x) 0 = fr x := by
      by_cases hx : 0 ≤ fr x
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rwa [heq] at hdiff
  -- Convergencia en `L^p` por CD (`TINT-THM-00031`)
  let hseq : ℕ → X → ℝ := fun k x => TINT_LEM_00011_rpow |s k x - fr x| p
  have hs_m : ∀ k, TINT_DEF_00023_RealMeasurable M (s k) := fun k =>
    realMeasurable_sub (sp k).measurable (sn k).measurable
  have hhseq_m : ∀ k, TINT_DEF_00023_RealMeasurable M (hseq k) := fun k c => by
    by_cases hc : c < 0
    · have : { x | TINT_DEF_00015_ExtReal.finite c < .finite (hseq k x) } = Set.univ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        show c < hseq k x
        exact lt_of_lt_of_le hc (rpow_nonneg_c8 _ _)
      rw [this]; exact M.univ_mem
    · push Not at hc
      have hnn_m : TINT_DEF_00023_NNMeasurable M (fun x => ofReal (hseq k x)) :=
        nnMeasurable_congr (nnMeasurable_extAbs_pow (realMeasurable_sub (hs_m k) hfr_m) hp0) fun x => by
          change TINT_DEF_00034_nnPow (extAbs (.finite (s k x - fr x))) p hp0 =
            ofReal (TINT_LEM_00011_rpow |s k x - fr x| p)
          rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
      have heq : { x | TINT_DEF_00015_ExtReal.finite c < .finite (hseq k x) } =
          { x | finite c hc < ofReal (hseq k x) } := by
        ext x; simp only [Set.mem_setOf_eq]
        rw [ofReal_of_nonneg (rpow_nonneg_c8 _ _)]
        exact ⟨fun h => h, fun h => h⟩
      rw [heq]; exact hnn_m c
  let dom : X → TINT_DEF_00015_NNExtReal := fun x =>
    ofReal (TINT_LEM_00011_rpow 2 p) * TINT_DEF_00034_nnPow (ofReal |fr x|) p hp0
  have hdom_m : TINT_DEF_00023_NNMeasurable M dom :=
    nnMeasurable_mul (nnMeasurable_const M _) (nnMeasurable_nnPow (nnMeasurable_congr (nnMeasurable_extAbs hfr_m)
      fun x => extAbs_fin _) hp0)
  have hdom_fin : TINT_DEF_00026_nnIntegral μ dom < posInf := by
    dsimp only [dom]
    have hlin := (TINT_PRO_00032_mono_homog_null μ
      (fun x => TINT_DEF_00034_nnPow (ofReal |fr x|) p hp0)
      (fun x => TINT_DEF_00034_nnPow (ofReal |fr x|) p hp0)).2.2.1
      (TINT_LEM_00011_rpow 2 p) (rpow_nonneg_c8 2 p)
    rw [hlin, ofReal_of_nonneg (rpow_nonneg_c8 2 p)]
    obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hfr_abs_int
    rw [hIeq, finite_mul_finite]; trivial
  have hdom_le : ∀ k, TINT_DEF_00027_AlmostEverywhere μ (fun x => ofReal |hseq k x| ≤ dom x) := fun k =>
    ae_of_all μ fun x => by
      dsimp only [hseq, dom]
      rw [abs_of_nonneg (rpow_nonneg_c8 _ _), ofReal_of_nonneg (rpow_nonneg_c8 _ _),
        ofReal_of_nonneg (rpow_nonneg_c8 2 p), ofReal_of_nonneg (abs_nonneg _)]
      have htri : |s k x - fr x| ≤ 2 * |fr x| := by
        calc |s k x - fr x| ≤ |s k x| + |fr x| := abs_sub _ _
          _ ≤ |fr x| + |fr x| := add_le_add (hs_le_fr k x) le_rfl
          _ = 2 * |fr x| := by ring
      show TINT_LEM_00011_rpow |s k x - fr x| p ≤
        TINT_LEM_00011_rpow 2 p * TINT_LEM_00011_rpow |fr x| p
      rw [← rpow_mul_base_c8 (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg _) hp0]
      exact rpow_mono_c8 (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)) hp0 htri
  have hlim_ae : TINT_DEF_00027_AlmostEverywhere μ (fun x => Tendsto (fun k => hseq k x) atTop (nhds 0)) :=
    ae_of_all μ fun x => by
      have hc := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.1 p hp0).continuousWithinAt
        (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
      have ht := ((hs_lim x).sub (tendsto_const_nhds (x := fr x))).abs
      rw [sub_self, abs_zero] at ht
      have hcomp := hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
        (Eventually.of_forall fun _ => Set.mem_Ici.mpr (abs_nonneg _)))
      have h0 : TINT_LEM_00011_rpow 0 p = 0 := by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]
      simpa only [Function.comp_def, h0] using hcomp
  have hdct := TINT_THM_00031_dominated_convergence_real μ hseq (fun _ => 0) dom
    hhseq_m (realMeasurable_const_c8 M 0) hdom_m hdom_fin hlim_ae hdom_le
  have hconv_pow : Tendsto (fun k =>
      (TINT_DEF_00026_nnIntegral μ (fun x => ofReal (hseq k x))).toReal) atTop (nhds 0) := by
    have heq : (fun k => (TINT_DEF_00026_nnIntegral μ (fun x => ofReal |hseq k x - 0|)).toReal) =
        fun k => (TINT_DEF_00026_nnIntegral μ (fun x => ofReal (hseq k x))).toReal := by
      funext k; congr 2; funext x; rw [sub_zero, abs_of_nonneg (rpow_nonneg_c8 _ _)]
    rw [← heq]; exact hdct.2.2.1
  have hconv : Tendsto (fun k => (TINT_DEF_00034_lpNorm μ (.fin p hp)
      (ofRealFun (fun x => s k x - fr x))).toReal) atTop (nhds 0) := by
    have hnorm_eq : ∀ k, (TINT_DEF_00034_lpNorm μ (.fin p hp)
        (ofRealFun (fun x => s k x - fr x))).toReal =
        TINT_LEM_00011_rpow (TINT_DEF_00026_nnIntegral μ (fun x => ofReal (hseq k x))).toReal (1 / p) := by
      intro k
      have hpow : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => s k y - fr y) x)) p hp0) =
          fun x => ofReal (hseq k x) := by
        funext x
        change TINT_DEF_00034_nnPow (extAbs (.finite (s k x - fr x))) p hp0 = _
        rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
      change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (by positivity)).toReal = _
      rw [hpow]
      have hfin_k : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (hseq k x)) < posInf := by
        have h1 := ((TINT_DEF_00028_l1Integrable_iff_abs μ _).mp (hdct.1 k)).2
        have ha : (fun x => extAbs (ofRealFun (hseq k) x)) = fun x => ofReal (hseq k x) := by
          funext x; change extAbs (.finite (hseq k x)) = _
          rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
        rwa [ha] at h1
      obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_k
      rw [hIeq]; rfl
    simp_rw [hnorm_eq]
    have hc := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.1 (1 / p) (by positivity)).continuousWithinAt
      (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
    have hcomp := hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconv_pow
      (Eventually.of_forall fun k => Set.mem_Ici.mpr (TINT_DEF_00015_NNExtReal.toReal_nonneg _)))
    rw [show TINT_LEM_00011_rpow 0 (1 / p) = 0 by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]] at hcomp
    exact hcomp
  exact ⟨s, hs_int, hs_le_f, hs_lim, hconv⟩

/-- `TINT-PRO-00040`: Densidad del subespacio `{[s] : s ∈ 𝒮_int(μ)}` en `L^p(μ)` (`1 ≤ p < ∞`). -/
theorem TINT_PRO_00040_simple_dense_Lp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp : 1 ≤ p) :
    TINT_DEF_00035_IsDenseSet (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp))
      { F | ∃ (s : X → ℝ) (hs : TINT_PRO_00040_IsIntegrableSimple μ s),
        F = Quotient.mk (lpSetoid μ (.fin p hp))
          ⟨ofRealFun s, TINT_PRO_00040_integrableSimple_subset_Lp μ hp hs⟩ } := by
  intro F ε hε
  induction F using Quotient.inductionOn with | h f =>
  obtain ⟨s, hs_int, _, _, hconv⟩ := TINT_PRO_00040_simple_approx_Lp μ hp f.2
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hconv) ε hε
  refine ⟨Quotient.mk (lpSetoid μ (.fin p hp))
    ⟨ofRealFun (s k), TINT_PRO_00040_integrableSimple_subset_Lp μ hp (hs_int k)⟩,
    ⟨s k, hs_int k, rfl⟩, ?_⟩
  have hdk := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _)] at hdk
  have hFk : Quotient.mk (lpSetoid μ (.fin p hp)) f =
      Quotient.mk (lpSetoid μ (.fin p hp))
        ⟨ofRealFun (TINT_PRO_00037_realRep f.1),
          ⟨(TINT_PRO_00037_finite_ae_and_realRep μ f.2).2.1,
            by rw [(TINT_PRO_00037_finite_ae_and_realRep μ f.2).2.2.2]; exact f.2.2⟩⟩ :=
    Quotient.sound (ae_mono (TINT_PRO_00037_finite_ae_and_realRep μ f.2).2.2.1 fun x hx => by
      unfold ofRealFun TINT_PRO_00037_realRep; exact hx.symm)
  rw [hFk]
  have hsub := lpQuot_sub_norm_eq μ (.fin p hp) (s k) (TINT_PRO_00037_realRep f.1)
    (TINT_PRO_00040_integrableSimple_subset_Lp μ hp (hs_int k))
    ⟨(TINT_PRO_00037_finite_ae_and_realRep μ f.2).2.1,
      by rw [(TINT_PRO_00037_finite_ae_and_realRep μ f.2).2.2.2]; exact f.2.2⟩
  rw [normed_norm_sub_comm_c8 (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp))]
  rwa [hsub]

/-! ### `TINT-DEF-00036` (§8.4.2): Soporte, `C_c(ℝⁿ)`, escalonadas, traslaciones y separabilidad -/

/-- `TINT-DEF-00036` (1a): Soporte `sop(g) = closure { x | g x ≠ 0 }` en `(ℝⁿ, 𝒯_n)`. -/
def TINT_DEF_00036_supportN {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  ⋂ (F : Set (Fin n → ℝ)) (_ : TINT_DEF_00018_IsClosedN F) (_ : { x | g x ≠ 0 } ⊆ F), F

/-- `TINT-DEF-00036` (1b): Espacio `C_c(ℝⁿ)` de funciones continuas de soporte compacto. -/
def TINT_DEF_00036_IsCcRn {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous g ∧ TINT_DEF_00018_IsCompactN (TINT_DEF_00036_supportN g)

/-- `TINT-DEF-00036` (2a): Función escalonada en `ℝⁿ`: combinación lineal finita de cajas cerradas
no degeneradas `∏ [a_{l,i}, b_{l,i}]`. -/
def TINT_DEF_00036_IsStepFunRn {n : ℕ} (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (a b : Fin r → Fin n → ℝ),
    (∀ l i, a l i < b l i) ∧
    ∀ x, u x = ∑ l : Fin r, c l * TINT_DEF_00024_indicator (TINT_DEF_00018_closedBox (a l) (b l)) x

/-- `TINT-DEF-00036` (2b): Función escalonada racional en `ℝⁿ` (coeficientes y extremos en `ℚ`). -/
def TINT_DEF_00036_IsRatStepFunRn {n : ℕ} (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℚ) (a b : Fin r → Fin n → ℚ),
    (∀ l i, a l i < b l i) ∧
    ∀ x, u x = ∑ l : Fin r, (c l : ℝ) *
      TINT_DEF_00024_indicator
        (TINT_DEF_00018_closedBox (fun i => (a l i : ℝ)) (fun i => (b l i : ℝ))) x

/-- `TINT-DEF-00036` (3): Operador de traslación `(τ_h f)(x) := f(x - h)`. -/
def TINT_DEF_00036_translateFun {n : ℕ} (h : Fin n → ℝ) {α : Type*}
    (f : (Fin n → ℝ) → α) (x : Fin n → ℝ) : α :=
  f (fun i => x i - h i)

/-- `TINT-DEF-00036` (4): Espacio normado separable (subconjunto denso a lo sumo numerable). -/
def TINT_DEF_00036_IsSeparableNormedSpace {V : Type*}
    (N : TINT_DEF_00035_RealNormedSpace V) : Prop :=
  ∃ D : Set V, D.Countable ∧ TINT_DEF_00035_IsDenseSet N D

/-- Caracterización de `C_c(ℝⁿ)` mediante acotación de soporte en `[-R, R]^n`. -/
lemma isCcRn_iff_exists_box {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    TINT_DEF_00036_IsCcRn g ↔
      Continuous g ∧ ∃ R : ℝ, 0 < R ∧
        ∀ x : Fin n → ℝ, x ∉ TINT_DEF_00018_closedBox (fun _ => -R) (fun _ => R) → g x = 0 := by
  constructor
  · rintro ⟨hcont, hcomp⟩
    obtain ⟨_, hbd⟩ := (TINT_THM_00023_heine_borel (TINT_DEF_00036_supportN g)).mp hcomp
    obtain ⟨M, hM0, hM⟩ := hbd
    refine ⟨hcont, max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx => ?_⟩
    by_contra hne
    have hmem : x ∈ TINT_DEF_00036_supportN g :=
      Set.mem_iInter.mpr fun F => Set.mem_iInter.mpr fun _ => Set.mem_iInter.mpr fun hsub => hsub hne
    apply hx; intro i
    have hi := hM x hmem i
    have hle : max M 1 ≥ M := le_max_left _ _
    have := abs_le.mp hi
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hcont, R, hR, hzero⟩
    refine ⟨hcont, (TINT_THM_00023_heine_borel _).mpr ⟨?_, R, hR, ?_⟩⟩
    · intro x hx
      have hx' : x ∉ TINT_DEF_00036_supportN g := hx
      simp only [TINT_DEF_00036_supportN, Set.mem_iInter, not_forall] at hx'
      obtain ⟨F, hFcl, hFsub, hxF⟩ := hx'
      obtain ⟨r, hr, hball⟩ := hFcl x hxF
      refine ⟨r, hr, fun y hy hyS =>
        hball hy (by
          have h1 : ∀ G : Set (Fin n → ℝ), TINT_DEF_00018_IsClosedN G →
              { z | g z ≠ 0 } ⊆ G → y ∈ G := fun G hG hGs =>
            Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hyS G) hG) hGs
          exact h1 F hFcl hFsub)⟩
    · intro x hx i
      have hcl : @TINT_DEF_00018_IsClosedN n (TINT_DEF_00018_closedBox (n := n) (fun _ => -R) (fun _ => R)) := by
        intro y hy
        have hnot : ∃ j, y j < -R ∨ R < y j := by
          by_contra hall; push Not at hall; exact hy fun j => hall j
        obtain ⟨j, hj⟩ := hnot
        rcases hj with hlt | hgt
        · exact ⟨-R - y j, by linarith, fun z hz hzb => by
            have := abs_lt.mp (hz j); linarith [(hzb j).1]⟩
        · exact ⟨y j - R, by linarith, fun z hz hzb => by
            have := abs_lt.mp (hz j); linarith [(hzb j).2]⟩
      have hsub : { y | g y ≠ 0 } ⊆ TINT_DEF_00018_closedBox (fun _ => -R) (fun _ => R) :=
        fun y hy => by by_contra hno; exact hy (hzero y hno)
      have hb := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx _) hcl) hsub i
      exact abs_le.mpr hb

/-! ### `TINT-THM-00044` (§8.4.3): Densidad, `C_c(ℝⁿ)`, traslaciones y separabilidad en `L^p(ℝⁿ, λ_n)` -/

/-- Auxiliar: inclusión `TINT_DEF_00018_closedBox a b ∈ ℒ(ℝⁿ)` y medida = volumen. -/
lemma closedBox_mem_lebesgue {n : ℕ} (a b : Fin n → ℝ) :
    TINT_DEF_00018_closedBox a b ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
  have hcl : TINT_DEF_00018_IsClosedN (TINT_DEF_00018_closedBox a b) := by
    intro y hy
    have hnot : ∃ j, y j < a j ∨ b j < y j := by
      by_contra hall; push Not at hall; exact hy fun j => hall j
    obtain ⟨j, hj⟩ := hnot
    rcases hj with hlt | hgt
    · exact ⟨a j - y j, by linarith, fun z hz hzb => by
        have := abs_lt.mp (hz j); linarith [(hzb j).1]⟩
    · exact ⟨y j - b j, by linarith, fun z hz hzb => by
        have := abs_lt.mp (hz j); linarith [(hzb j).2]⟩
  exact TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel hcl)

lemma closedBox_measure_eq {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) :
    TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00018_closedBox a b) =
      ofReal (∏ i : Fin n, (b i - a i)) :=
  TINT_THM_00025_box_vol.1 a b hab

lemma openBox_measure_eq {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
    TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00018_openBox a b) =
      ofReal (∏ i : Fin n, (b i - a i)) :=
  TINT_THM_00025_box_vol.2.1 a b hab

lemma openBox_mem_lebesgue {n : ℕ} (a b : Fin n → ℝ) :
    TINT_DEF_00018_openBox a b ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
  TINT_THM_00025_borel_subset_lebesgue n fun _ hM =>
    hM (TINT_THM_00023_open_basic n a b (fun _ => 0) 0 ∅ Set.univ ∅).2.2.2.2.2.1

/-- Auxiliar: estimación telescópica para ensanchar una caja abierta a una caja racional. -/
private lemma exists_rational_enclosing_box {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Fin n → ℚ,
      (∀ i, (p i : ℝ) < a i ∧ b i < (q i : ℝ)) ∧
      (∀ i, p i < q i) ∧
      ∏ i : Fin n, ((q i : ℝ) - (p i : ℝ)) < (∏ i : Fin n, (b i - a i)) + ε := by
  have hcont : Continuous (fun ρ : ℝ => ∏ i : Fin n, (b i - a i + 2 * ρ)) := by
    apply continuous_finsetProd; intro i _; continuity
  have h0 : (∏ i : Fin n, (b i - a i + 2 * (0 : ℝ))) = ∏ i : Fin n, (b i - a i) := by simp
  obtain ⟨δ, hδ, hδspec⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  let ρ := δ / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have hdist : dist ρ 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hρ]; dsimp only [ρ]; linarith
  have hlt_prod : ∏ i : Fin n, (b i - a i + 2 * ρ) < (∏ i : Fin n, (b i - a i)) + ε := by
    have hd := hδspec hdist; rw [h0, Real.dist_eq, abs_lt] at hd; linarith
  have hex : ∀ i : Fin n, ∃ p q : ℚ,
      (a i - ρ < (p : ℝ) ∧ (p : ℝ) < a i) ∧ (b i < (q : ℝ) ∧ (q : ℝ) < b i + ρ) := fun i => by
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show a i - ρ < a i by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show b i < b i + ρ by linarith)
    exact ⟨p, q, ⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
  choose p q hp hq using hex
  refine ⟨p, q, fun i => ⟨(hp i).2, (hq i).1⟩, fun i => ?_, ?_⟩
  · exact_mod_cast (lt_of_lt_of_le (hp i).2 (le_trans (hab i) (le_of_lt (hq i).1)))
  · refine lt_of_le_of_lt (Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)) hlt_prod
    · linarith [(hp i).2, (hq i).1, hab i]
    · linarith [(hp i).1, (hq i).2]

/-- Auxiliar: inclusión de toda función escalonada racional en `𝒮_int(λ_n)`. -/
lemma ratStep_subset_Lp {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {u : (Fin n → ℝ) → ℝ}
    (hu : TINT_DEF_00036_IsRatStepFunRn u) :
    TINT_DEF_00034_InLp (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp) (ofRealFun u) := by
  obtain ⟨r, c, a, b, hab, heq⟩ := hu
  refine TINT_PRO_00040_integrableSimple_subset_Lp (TINT_DEF_00022_lebesgueMeasure n) hp
    ⟨r, fun l => (c l : ℝ), fun l => TINT_DEF_00018_closedBox (fun i => (a l i : ℝ)) (fun i => (b l i : ℝ)),
      fun l => closedBox_mem_lebesgue _ _, fun l => by
        rw [closedBox_measure_eq _ _ (fun i => le_of_lt (by exact_mod_cast hab l i))]
        rw [ofReal_of_nonneg (Finset.prod_nonneg fun i _ => by linarith [show (a l i : ℝ) < (b l i : ℝ) by exact_mod_cast hab l i])]
        trivial, heq⟩

/-- Auxiliar: `∑_{∅ ≠ I ⊆ range N} (-1)^{|I|-1} 1_{⋂_{k ∈ I} R_k} = 1_{⋃_{k < N} R_k}`. -/
private lemma incl_excl_indicator {α : Type*} (N : ℕ) (R : Fin N → Set α) (x : α) :
    TINT_DEF_00024_indicator (⋃ k : Fin N, R k) x =
      ∑ I ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.Nonempty),
        (-1 : ℝ) ^ (I.card - 1) * TINT_DEF_00024_indicator (⋂ k ∈ I, R k) x := by
  classical
  have hprod : 1 - TINT_DEF_00024_indicator (⋃ k : Fin N, R k) x =
      ∏ k : Fin N, (1 - TINT_DEF_00024_indicator (R k) x) := by
    by_cases hx : x ∈ ⋃ k : Fin N, R k
    · rw [TINT_DEF_00024_indicator, if_pos hx, sub_self]
      obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hx
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [TINT_DEF_00024_indicator, hk₀])
    · rw [TINT_DEF_00024_indicator, if_neg hx, sub_zero]
      symm
      exact Finset.prod_eq_one fun k _ => by
        have hk : x ∉ R k := fun h => hx (Set.mem_iUnion.mpr ⟨k, h⟩)
        simp [TINT_DEF_00024_indicator, hk]
  have hexp : ∏ k : Fin N, (1 - TINT_DEF_00024_indicator (R k) x) =
      ∑ I ∈ (Finset.univ : Finset (Fin N)).powerset,
        ∏ k ∈ I, (-TINT_DEF_00024_indicator (R k) x) := by
    simpa [sub_eq_add_neg, add_comm] using
      (Finset.prod_add (s := (Finset.univ : Finset (Fin N)))
        (f := fun k => -TINT_DEF_00024_indicator (R k) x) (g := fun _ => (1 : ℝ)))
  have hterm : ∀ I : Finset (Fin N),
      ∏ k ∈ I, (-TINT_DEF_00024_indicator (R k) x) =
        (-1 : ℝ) ^ I.card * TINT_DEF_00024_indicator (⋂ k ∈ I, R k) x := fun I => by
    have hmul : ∏ k ∈ I, (-TINT_DEF_00024_indicator (R k) x) =
        (-1 : ℝ) ^ I.card * ∏ k ∈ I, TINT_DEF_00024_indicator (R k) x := by
      have : ∀ k, -TINT_DEF_00024_indicator (R k) x = (-1 : ℝ) * TINT_DEF_00024_indicator (R k) x :=
        fun _ => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hmul]; congr 1
    by_cases hx : x ∈ ⋂ k ∈ I, R k
    · rw [TINT_DEF_00024_indicator, if_pos hx]
      exact Finset.prod_eq_one fun k hk => by
        have := Set.mem_iInter.mp (Set.mem_iInter.mp hx k) hk
        simp [TINT_DEF_00024_indicator, this]
    · rw [TINT_DEF_00024_indicator, if_neg hx]
      have hex : ∃ k ∈ I, x ∉ R k := by
        by_contra hall; push Not at hall
        exact hx (Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun hk => hall k hk)
      obtain ⟨k₀, hk₀, hnot⟩ := hex
      exact Finset.prod_eq_zero hk₀ (by simp [TINT_DEF_00024_indicator, hnot])
  rw [hexp] at hprod
  simp_rw [hterm] at hprod
  have hsplit : ∑ I ∈ (Finset.univ : Finset (Fin N)).powerset,
      (-1 : ℝ) ^ I.card * TINT_DEF_00024_indicator (⋂ k ∈ I, R k) x =
      1 + ∑ I ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.Nonempty),
        (-1 : ℝ) ^ I.card * TINT_DEF_00024_indicator (⋂ k ∈ I, R k) x := by
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N)).powerset
      (fun I => I.Nonempty)
      (fun I => (-1 : ℝ) ^ I.card * TINT_DEF_00024_indicator (⋂ k ∈ I, R k) x)).symm
    rw [h, add_comm]; congr 1
    have hfilt : (Finset.univ : Finset (Fin N)).powerset.filter (fun I => ¬ I.Nonempty) = {∅} := by
      ext I; simp [Finset.not_nonempty_iff_eq_empty]
    rw [hfilt, Finset.sum_singleton]; simp [TINT_DEF_00024_indicator]
  rw [hsplit] at hprod
  have hneg : ∀ I ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.Nonempty),
      -((-1 : ℝ) ^ I.card * TINT_DEF_00024_indicator (⋂ k ∈ I, R k) x) =
        (-1 : ℝ) ^ (I.card - 1) * TINT_DEF_00024_indicator (⋂ k ∈ I, R k) x := fun I hI => by
    have hpos : 1 ≤ I.card := Finset.card_pos.mpr (Finset.mem_filter.mp hI).2
    have heq : (-1 : ℝ) ^ I.card = -((-1 : ℝ) ^ (I.card - 1)) := by
      conv_lhs => rw [show I.card = (I.card - 1) + 1 by omega, pow_succ]
      ring
    rw [heq]; ring
  calc TINT_DEF_00024_indicator (⋃ k : Fin N, R k) x
      = -(∑ I ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.Nonempty),
          (-1 : ℝ) ^ I.card * TINT_DEF_00024_indicator (⋂ k ∈ I, R k) x) := by linarith
    _ = ∑ I ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.Nonempty),
          -((-1 : ℝ) ^ I.card * TINT_DEF_00024_indicator (⋂ k ∈ I, R k) x) := by
          rw [Finset.sum_neg_distrib]
    _ = ∑ I ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun I => I.Nonempty),
          (-1 : ℝ) ^ (I.card - 1) * TINT_DEF_00024_indicator (⋂ k ∈ I, R k) x :=
          Finset.sum_congr rfl hneg

/-- Auxiliar: la función trapecio 1D continua `φ_{a, b, δ}`. -/
private noncomputable def trap1D (a b δ t : ℝ) : ℝ :=
  if t < a - δ then 0
  else if t < a then (t - (a - δ)) / δ
  else if t ≤ b then 1
  else if t ≤ b + δ then (b + δ - t) / δ
  else 0

private lemma trap1D_continuous {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    Continuous (trap1D a b δ) := by
  have heq : trap1D a b δ = fun t => max 0 (min 1 (min ((t - (a - δ)) / δ) ((b + δ - t) / δ))) := by
    funext t; unfold trap1D
    split_ifs with h1 h2 h3 h4
    · have hlt : (t - (a - δ)) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
      have hmin : min 1 (min ((t - (a - δ)) / δ) ((b + δ - t) / δ)) ≤ 0 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_of_lt hlt))
      exact (max_eq_left hmin).symm
    · have h0 : 0 ≤ (t - (a - δ)) / δ := div_nonneg (by linarith) (le_of_lt hδ)
      have h1' : (t - (a - δ)) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
      have h2' : 1 ≤ (b + δ - t) / δ := (one_le_div hδ).mpr (by linarith)
      rw [min_eq_left (le_trans h1' h2'), min_eq_right h1', max_eq_right h0]
    · have h1' : 1 ≤ (t - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
      have h2' : 1 ≤ (b + δ - t) / δ := (one_le_div hδ).mpr (by linarith)
      rw [min_eq_left (le_min h1' h2'), max_eq_right zero_le_one]
    · have h0 : 0 ≤ (b + δ - t) / δ := div_nonneg (by linarith) (le_of_lt hδ)
      have h1' : (b + δ - t) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
      have h2' : 1 ≤ (t - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith)
      rw [min_eq_right (le_trans h1' h2'), min_eq_right h1', max_eq_right h0]
    · have hlt : (b + δ - t) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
      have hmin : min 1 (min ((t - (a - δ)) / δ) ((b + δ - t) / δ)) ≤ 0 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_of_lt hlt))
      exact (max_eq_left hmin).symm
  rw [heq]; fun_prop

private lemma trap1D_bounds {a b δ t : ℝ} (hδ : 0 < δ) :
    0 ≤ trap1D a b δ t ∧ trap1D a b δ t ≤ 1 := by
  unfold trap1D
  split_ifs with h1 h2 h3 h4
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (by linarith) (le_of_lt hδ), (div_le_one hδ).mpr (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨div_nonneg (by linarith) (le_of_lt hδ), (div_le_one hδ).mpr (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma trap1D_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc a b) :
    trap1D a b δ t = 1 := by
  unfold trap1D
  rw [if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]), if_pos ht.2]

private lemma trap1D_eq_zero {a b δ t : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (ht : t ∉ Set.Icc (a - δ) (b + δ)) :
    trap1D a b δ t = 0 := by
  unfold trap1D
  by_cases h1 : t < a - δ
  · rw [if_pos h1]
  · have h2 : b + δ < t := by
      by_contra hle; exact ht ⟨not_lt.mp h1, not_lt.mp hle⟩
    rw [if_neg h1, if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr h2)]

/-- `TINT-THM-00044` (Parte 1): Densidad de las funciones escalonadas racionales (y por tanto
de las escalonadas) en `L^p(ℝⁿ, λ_n)` para `n ≥ 1` y `1 ≤ p < ∞`. -/
theorem TINT_THM_00044_ratStep_dense_Lp {n : ℕ} (_hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    TINT_DEF_00035_IsDenseSet
      (TINT_PRO_00038_lpQuot_normedSpace (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp))
      { F | ∃ (u : (Fin n → ℝ) → ℝ) (hu : TINT_DEF_00036_IsRatStepFunRn u),
        F = Quotient.mk (lpSetoid (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp))
          ⟨ofRealFun u, ratStep_subset_Lp hp hu⟩ } := by
  classical
  let μ := TINT_DEF_00022_lebesgueMeasure n
  let e : TINT_DEF_00034_Exponent := .fin p hp
  have hp0 : 0 < p := by linarith
  -- Paso clave: para todo `E ∈ ℒ(ℝⁿ)` con `λ_n(E) < +∞` y todo `η > 0`, existe escalonada racional `u`
  -- con `‖1_E - u‖_p < η`.
  have happrox_ind : ∀ (E : Set (Fin n → ℝ)) (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets)
      (hEfin : μ E < posInf) (η : ℝ) (hη : 0 < η),
      ∃ (u : (Fin n → ℝ) → ℝ) (hu : TINT_DEF_00036_IsRatStepFunRn u),
        (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => TINT_DEF_00024_indicator E x - u x))).toReal < η := by
    intro E hE hEfin η hη
    let δ : ℝ := TINT_LEM_00011_rpow η p / 2
    have hδ : 0 < δ := by dsimp only [δ]; exact div_pos (rpow_pos_c8 hη p) (by norm_num)
    obtain ⟨mE, hmE0, hmEeq⟩ := (lt_posInf_iff_exists_finite _).mp hEfin
    -- Cubrimiento por cajas abiertas con suma de volúmenes < `λ_n(E) + δ / 4`
    have hlt_outer : TINT_PRO_00027_lebesgueOuter n E < ofReal (mE + δ / 4) := by
      change μ E < _
      rw [hmEeq, ofReal_of_nonneg (by linarith)]; show mE < mE + δ / 4; linarith
    obtain ⟨_, ⟨Q, hQcov, rfl⟩, hQlt⟩ := exists_lt_of_nnInf_lt hlt_outer
    have hQsum_fin : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (Q k)) < ofReal (mE + δ / 4) := hQlt
    let qvol : ℕ → ℝ := fun k => (TINT_DEF_00022_boxVol (Q k)).toReal
    have hqvol_eq : ∀ k, TINT_DEF_00022_boxVol (Q k) = ofReal (qvol k) := fun k => by
      cases hQ : Q k with
      | none =>
        simp only [TINT_DEF_00022_boxVol, qvol, hQ]
        exact ofReal_zero_c8.symm
      | some R =>
        simp only [TINT_DEF_00022_boxVol, qvol, hQ]
        rw [ofReal_of_nonneg (show 0 ≤ (TINT_DEF_00015_NNExtReal.finite R.vol (le_of_lt R.vol_pos)).toReal from
          TINT_DEF_00015_NNExtReal.toReal_nonneg _)]
        rfl
    -- Ensanchar cada caja abierta `Q k` a una caja abierta racional `Q̃ k` con `+ δ / 2^(k+3)`
    have hex_rat : ∀ k : ℕ, ∃ (pk qk : Fin n → ℚ),
        (∀ i, pk i < qk i) ∧
        TINT_DEF_00022_boxSet (Q k) ⊆ TINT_DEF_00018_openBox (fun i => (pk i : ℝ)) (fun i => (qk i : ℝ)) ∧
        ∏ i : Fin n, ((qk i : ℝ) - (pk i : ℝ)) <
          qvol k + δ / ((2 : ℝ) ^ (k + 3)) := fun k => by
      cases hQ : Q k with
      | none =>
        have hεk : 0 < δ / (2 : ℝ) ^ (k + 3) := by positivity
        obtain ⟨pk, qk, _, hlt2, hvol⟩ := exists_rational_enclosing_box (fun _ : Fin n => (0 : ℝ)) (fun _ => 0)
          (fun _ => le_rfl) hεk
        refine ⟨pk, qk, hlt2, Set.empty_subset _, ?_⟩
        have hprod0 : (∏ i : Fin n, ((0 : ℝ) - 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (sub_self 0)
        rw [hprod0, zero_add] at hvol
        have hq0 : qvol k = 0 := by simp only [qvol, hQ, TINT_DEF_00022_boxVol]; rfl
        rw [hq0, zero_add]; exact hvol
      | some R =>
        obtain ⟨pk, qk, hlt1, hlt2, hvol⟩ := exists_rational_enclosing_box R.lower R.upper (fun i => le_of_lt (R.lt i))
          (show 0 < δ / (2 : ℝ) ^ (k + 3) by positivity)
        refine ⟨pk, qk, hlt2, fun x hx i => ⟨lt_trans (hlt1 i).1 (hx i).1, lt_trans (hx i).2 (hlt1 i).2⟩, ?_⟩
        have hveq : qvol k = ∏ i : Fin n, (R.upper i - R.lower i) := by
          simp only [qvol, hQ, TINT_DEF_00022_boxVol]; rfl
        rw [hveq]; exact hvol
    choose pk qk hpk_lt hQsub hQvol using hex_rat
    let Rk : ℕ → Set (Fin n → ℝ) := fun k => TINT_DEF_00018_closedBox (fun i => (pk k i : ℝ)) (fun i => (qk k i : ℝ))
    let Uk : ℕ → Set (Fin n → ℝ) := fun k => TINT_DEF_00018_openBox (fun i => (pk k i : ℝ)) (fun i => (qk k i : ℝ))
    have hRk_m : ∀ k, Rk k ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun k => closedBox_mem_lebesgue _ _
    have hUk_m : ∀ k, Uk k ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun k => openBox_mem_lebesgue _ _
    have hE_cov : E ⊆ ⋃ k : ℕ, Uk k := fun x hx => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hQcov hx)
      exact Set.mem_iUnion.mpr ⟨k, hQsub k hk⟩
    have hQsum_fin' : TINT_DEF_00016_extSeries (fun k => ofReal (qvol k)) < ofReal (mE + δ / 4) := by
      convert hQsum_fin using 2; funext k; exact (hqvol_eq k).symm
    have hQsum_r : Summable qvol ∧ ∑' k, qvol k < mE + δ / 4 := by
      have hps_eq : ∀ N, TINT_DEF_00016_partialSum (fun k => ofReal (qvol k)) N =
          ofReal (∑ k ∈ Finset.range (N + 1), qvol k) := fun N => by
        have hsum_ofR : ∀ M : ℕ, ∑ k ∈ Finset.range M, ofReal (qvol k) =
            ofReal (∑ k ∈ Finset.range M, qvol k) := fun M => by
          induction M with
          | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]; exact ofReal_zero_c8.symm
          | succ M ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
              ofReal_add_c8 (Finset.sum_nonneg fun _ _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _)
                (TINT_DEF_00015_NNExtReal.toReal_nonneg _)]
        exact hsum_ofR (N + 1)
      have hbd : ∀ N, ∑ k ∈ Finset.range N, qvol k ≤ mE + δ / 4 := fun N => by
        cases N with
        | zero => rw [Finset.range_zero, Finset.sum_empty]; linarith
        | succ N =>
          have hle : ofReal (∑ k ∈ Finset.range (N + 1), qvol k) ≤
              TINT_DEF_00016_extSeries (fun k => ofReal (qvol k)) := by
            rw [← hps_eq N]; exact le_nnSup ⟨N, rfl⟩
          have hle' := le_trans hle (le_of_lt hQsum_fin')
          rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _),
            ofReal_of_nonneg (by linarith)] at hle'
          exact hle'
      have hsm := summable_of_sum_range_le (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) hbd
      have hts_lt : ∑' k, qvol k < mE + δ / 4 := by
        have hle_ser : ofReal (∑' k, qvol k) ≤
            TINT_DEF_00016_extSeries (fun k => ofReal (qvol k)) := by
          have : ∀ N, ofReal (∑ k ∈ Finset.range N, qvol k) ≤
              TINT_DEF_00016_extSeries (fun k => ofReal (qvol k)) := fun N => by
            cases N with
            | zero => rw [Finset.range_zero, Finset.sum_empty, ofReal_zero_c8]; exact zero_le _
            | succ N => rw [← hps_eq N]; exact le_nnSup ⟨N, rfl⟩
          by_contra hnot
          have hlt := lt_of_not_ge hnot
          obtain ⟨s, hs0, hseq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt (by rw [ofReal_of_nonneg (tsum_nonneg fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _)]; trivial))
          rw [hseq, ofReal_of_nonneg (tsum_nonneg fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _)] at hlt
          have hlt_r : s < ∑' k, qvol k := hlt
          let ε' : ℝ := (∑' k, qvol k) - s
          have hε' : 0 < ε' := sub_pos.mpr hlt_r
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsm.hasSum.tendsto_sum_nat) (ε' / 2) (by linarith)
          have hd := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hd
          have hleN := this N; rw [hseq, ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _)] at hleN
          have : ∑ k ∈ Finset.range N, qvol k ≤ s := hleN
          dsimp only [ε'] at hd; linarith
        have hlt' := lt_of_le_of_lt hle_ser hQsum_fin'
        rw [ofReal_of_nonneg (tsum_nonneg fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _),
          ofReal_of_nonneg (by linarith)] at hlt'
        exact hlt'
      exact ⟨hsm, hts_lt⟩
    let vk : ℕ → ℝ := fun k => ∏ i : Fin n, ((qk k i : ℝ) - (pk k i : ℝ))
    have hvk_nn : ∀ k, 0 ≤ vk k := fun k => Finset.prod_nonneg fun i _ => by
      linarith [show (pk k i : ℝ) < (qk k i : ℝ) by exact_mod_cast hpk_lt k i]
    have hgeom_sm : Summable (fun k : ℕ => δ / (2 : ℝ) ^ (k + 3)) := by
      have h : (fun k : ℕ => δ / (2 : ℝ) ^ (k + 3)) = fun k => (δ / 8) * (1 / 2 : ℝ) ^ k := by
        funext k; rw [pow_add, one_div_pow]; norm_num; ring
      rw [h]; exact summable_geometric_two.mul_left (δ / 8)
    have hgeom_val : ∑' k : ℕ, δ / (2 : ℝ) ^ (k + 3) = δ / 4 := by
      have h : (fun k : ℕ => δ / (2 : ℝ) ^ (k + 3)) = fun k => (δ / 8) * (1 / 2 : ℝ) ^ k := by
        funext k; rw [pow_add, one_div_pow]; norm_num; ring
      rw [h, tsum_mul_left, tsum_geometric_two]; ring
    have hvk_sm : Summable vk :=
      Summable.of_nonneg_of_le hvk_nn (fun k => le_of_lt (hQvol k)) (hQsum_r.1.add hgeom_sm)
    have hvk_tsum : ∑' k, vk k < mE + δ / 2 := by
      have h1 : ∑' k, vk k ≤ ∑' k, (qvol k + δ / (2 : ℝ) ^ (k + 3)) :=
        hvk_sm.tsum_le_tsum (fun k => le_of_lt (hQvol k)) (hQsum_r.1.add hgeom_sm)
      rw [hQsum_r.1.tsum_add hgeom_sm, hgeom_val] at h1
      linarith [hQsum_r.2]
    -- Cola de la serie < `δ / 2`
    have htail_ex : ∃ N : ℕ, ∑' j, vk (N + j) < δ / 2 := by
      have ht := hvk_sm.hasSum.tendsto_sum_nat
      have hε' : 0 < δ / 2 := by linarith
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) (δ / 2) hε'
      refine ⟨N, ?_⟩
      have hd := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hd
      have hsplit := hvk_sm.sum_add_tsum_nat_add N
      have heq_t : ∑' j, vk (N + j) = ∑' j, vk (j + N) := tsum_congr fun j => by rw [add_comm]
      rw [heq_t]; linarith
    obtain ⟨N, hN_tail⟩ := htail_ex
    let W : Set (Fin n → ℝ) := ⋃ k : Fin N, Rk k.1
    have hW_m : W ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
      have heq : W = ⋃ k : ℕ, if k < N then Rk k else ∅ := by
        ext x; simp only [W, Set.mem_iUnion]
        exact ⟨fun ⟨k, hk⟩ => ⟨k.1, by rw [if_pos k.2]; exact hk⟩,
          fun ⟨k, hk⟩ => by
            by_cases h : k < N
            · rw [if_pos h] at hk; exact ⟨⟨k, h⟩, hk⟩
            · rw [if_neg h] at hk; exact False.elim hk⟩
      rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun k => by
        by_cases h : k < N
        · rw [if_pos h]; exact hRk_m k
        · rw [if_neg h]; exact (TINT_DEF_00022_lebesgueSigma n).empty_mem
    -- `μ(E \ W) ≤ δ / 2`
    have hEW_le : μ (E \ W) ≤ ofReal (δ / 2) := by
      have hsub : E \ W ⊆ ⋃ j : ℕ, Uk (N + j) := fun x ⟨hxE, hxW⟩ => by
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hE_cov hxE)
        have hge : N ≤ k := by
          by_contra hlt
          exact hxW (Set.mem_iUnion.mpr ⟨⟨k, not_le.mp hlt⟩, fun i => ⟨le_of_lt (hk i).1, le_of_lt (hk i).2⟩⟩)
        exact Set.mem_iUnion.mpr ⟨k - N, by rwa [show N + (k - N) = k by omega]⟩
      have h1 := (TINT_PRO_00026_mono_and_sdiff μ
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hW_m)
        ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun j => hUk_m (N + j)) hsub).2.1
      have h2 := TINT_PRO_00026_countable_subadditivity μ (fun j => Uk (N + j)) (fun j => hUk_m (N + j))
      have hser_le : TINT_DEF_00016_extSeries (fun j => μ (Uk (N + j))) ≤ ofReal (δ / 2) := by
        refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
        have hsum_eq : ∀ M : ℕ, ∑ j ∈ Finset.range M, μ (Uk (N + j)) =
            ofReal (∑ j ∈ Finset.range M, vk (N + j)) := fun M => by
          induction M with
          | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]; exact ofReal_zero_c8.symm
          | succ M ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
              openBox_measure_eq _ _ (fun i => by exact_mod_cast hpk_lt (N + M) i),
              ofReal_add_c8 (Finset.sum_nonneg fun _ _ => hvk_nn _) (hvk_nn _)]
        change ∑ j ∈ Finset.range (K + 1), μ (Uk (N + j)) ≤ ofReal (δ / 2)
        rw [hsum_eq (K + 1)]
        have hsm_t : Summable (fun j => vk (N + j)) := hvk_sm.comp_injective (fun _ _ h => by omega)
        exact ofReal_mono_c8 (le_trans (hsm_t.sum_le_tsum (Finset.range (K + 1)) fun _ _ => hvk_nn _)
          (le_of_lt hN_tail))
      exact le_trans h1 (le_trans h2 hser_le)
    -- `μ(W) ≤ mE + δ / 2`
    have hW_le : μ W ≤ ofReal (mE + δ / 2) := by
      have h1 := measure_biUnion_finset_le μ Finset.univ (fun k : Fin N => Rk k.1) fun k _ => hRk_m k.1
      have hU_eq : (⋃ k ∈ (Finset.univ : Finset (Fin N)), Rk k.1) = W := by ext x; simp [W]
      rw [hU_eq] at h1
      have hsum_eq : ∑ k : Fin N, μ (Rk k.1) = ofReal (∑ k ∈ Finset.range N, vk k) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => μ (Rk k)) N]
        have hsum_r : ∀ M : ℕ, ∑ k ∈ Finset.range M, μ (Rk k) =
            ofReal (∑ k ∈ Finset.range M, vk k) := fun M => by
          induction M with
          | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]; exact ofReal_zero_c8.symm
          | succ M ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
              closedBox_measure_eq _ _ (fun i => le_of_lt (by exact_mod_cast hpk_lt M i)),
              ofReal_add_c8 (Finset.sum_nonneg fun _ _ => hvk_nn _) (hvk_nn _)]
        exact hsum_r N
      rw [hsum_eq] at h1
      exact le_trans h1 (ofReal_mono_c8 (le_trans (hvk_sm.sum_le_tsum (Finset.range N) fun _ _ => hvk_nn _)
        (le_of_lt hvk_tsum)))
    -- `μ(E △ W) < 2 δ = η^p`
    have hsym_lt : μ ((E \ W) ∪ (W \ E)) < ofReal (TINT_LEM_00011_rpow η p) := by
      have hE_split := (TINT_PRO_00026_mono_and_sdiff μ
        ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hW_m) hE Set.inter_subset_left).2.2
        (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hW_m) hE Set.inter_subset_left).2.1 hEfin)
      have hEW_eq : E \ (E ∩ W) = E \ W := by ext x; simp
      rw [hEW_eq] at hE_split
      obtain ⟨ew, hew0, heweq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hEW_le (by rw [ofReal_of_nonneg (by linarith)]; trivial))
      have hEW_r : ew ≤ δ / 2 := by
        rw [heweq, ofReal_of_nonneg (by linarith)] at hEW_le; exact hEW_le
      obtain ⟨eiw, heiw0, heiweq⟩ := (lt_posInf_iff_exists_finite _).mp
        (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hW_m) hE Set.inter_subset_left).2.1 hEfin)
      have hsub_r : ew = mE - eiw := by
        rw [heweq, hmEeq, heiweq] at hE_split
        have hle' : eiw ≤ mE := by
          have := (TINT_PRO_00026_mono_and_sdiff μ
            ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hW_m) hE Set.inter_subset_left).2.1
          rw [heiweq, hmEeq] at this; exact this
        have : ew = max (mE - eiw) 0 := congrArg TINT_DEF_00015_NNExtReal.toReal hE_split
        rw [max_eq_left (by linarith)] at this; exact this
      have hW_split := (TINT_PRO_00026_mono_and_sdiff μ
        ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hW_m) hW_m Set.inter_subset_right).2.2
        (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hW_m) hE Set.inter_subset_left).2.1 hEfin)
      have hWE_eq : W \ (E ∩ W) = W \ E := by ext x; simp
      rw [hWE_eq] at hW_split
      obtain ⟨w, hw0, hweq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hW_le (by rw [ofReal_of_nonneg (by linarith)]; trivial))
      have hw_r : w ≤ mE + δ / 2 := by
        rw [hweq, ofReal_of_nonneg (by linarith)] at hW_le; exact hW_le
      have hWE_le : μ (W \ E) ≤ ofReal δ := by
        rw [hweq, heiweq] at hW_split
        rw [hW_split, ofReal_of_nonneg (by linarith)]
        show max (w - eiw) 0 ≤ δ
        exact max_le (by linarith) (by linarith)
      have hun := measure_union_le μ
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hW_m)
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hW_m hE)
      have hsum_le : μ ((E \ W) ∪ (W \ E)) ≤ ofReal (δ / 2 + δ) := by
        calc μ ((E \ W) ∪ (W \ E))
            ≤ μ (E \ W) + μ (W \ E) := hun
          _ ≤ ofReal (δ / 2) + ofReal δ := nn_add_le_add hEW_le hWE_le
          _ = ofReal (δ / 2 + δ) := (ofReal_add_c8 (by linarith) (by linarith)).symm
      refine lt_of_le_of_lt hsum_le ?_
      rw [ofReal_of_nonneg (by linarith), ofReal_of_nonneg (rpow_nonneg_c8 η p)]
      show δ / 2 + δ < TINT_LEM_00011_rpow η p
      have hrp : 0 < TINT_LEM_00011_rpow η p := rpow_pos_c8 hη p
      dsimp only [δ]; linarith
    -- Construir escalonada racional `u` igual a `1_W` `λ_n`-c.t.p. vía inclusión–exclusión
    let goodI : Finset (Finset (Fin N)) :=
      (Finset.univ : Finset (Fin N)).powerset.filter fun I =>
        ∃ hI : I.Nonempty, ∀ i : Fin n,
          I.sup' hI (fun k => pk k.1 i) < I.inf' hI (fun k => qk k.1 i)
    let eI := goodI.equivFin
    let lo : Fin goodI.card → Fin n → ℚ := fun m i =>
      let I := eI.symm m
      let hI : I.1.Nonempty := (Finset.mem_filter.mp I.2).2.1
      I.1.sup' hI (fun k => pk k.1 i)
    let hi : Fin goodI.card → Fin n → ℚ := fun m i =>
      let I := eI.symm m
      let hI : I.1.Nonempty := (Finset.mem_filter.mp I.2).2.1
      I.1.inf' hI (fun k => qk k.1 i)
    let u : (Fin n → ℝ) → ℝ := fun x =>
      ∑ m : Fin goodI.card, ((-1 : ℚ) ^ ((eI.symm m).1.card - 1) : ℝ) *
        TINT_DEF_00024_indicator
          (TINT_DEF_00018_closedBox (fun i => (lo m i : ℝ)) (fun i => (hi m i : ℝ))) x
    have hu_rat : TINT_DEF_00036_IsRatStepFunRn u :=
      ⟨goodI.card, fun m => (-1 : ℚ) ^ ((eI.symm m).1.card - 1), lo, hi,
        fun m i => (Finset.mem_filter.mp (eI.symm m).2).2.2 i,
        fun x => by
          dsimp only [u]; refine Finset.sum_congr rfl fun m _ => ?_
          push_cast; rfl⟩
    -- Los conjuntos `⋂_{k ∈ I} R_k` con `I ∉ goodI` tienen medida `λ_n = 0`
    let badI : Finset (Finset (Fin N)) :=
      ((Finset.univ : Finset (Fin N)).powerset.filter fun I => I.Nonempty).filter (fun I => I ∉ goodI)
    let Nbad : Set (Fin n → ℝ) := ⋃ I ∈ badI, ⋂ k ∈ I, Rk k.1
    have hNbad_m : Nbad ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_DEF_00022_lebesgueSigma n).biUnion_finset_mem badI (fun I => ⋂ k ∈ I, Rk k.1) fun I hI =>
        (TINT_DEF_00022_lebesgueSigma n).biInter_finset_mem I (fun k => Rk k.1) fun k _ => hRk_m k.1
    have hNbad_0 : μ Nbad = 0 := by
      have hle := measure_biUnion_finset_le μ badI (fun I => ⋂ k ∈ I, Rk k.1) fun I _ =>
        (TINT_DEF_00022_lebesgueSigma n).biInter_finset_mem I (fun k => Rk k.1) fun k _ => hRk_m k.1
      have heach : ∀ I ∈ badI, μ (⋂ k ∈ I, Rk k.1) = 0 := fun I hI => by
        have hIne : I.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
        have hnotg : I ∉ goodI := (Finset.mem_filter.mp hI).2
        have hdeg : ∃ i : Fin n, I.inf' hIne (fun k => qk k.1 i) ≤ I.sup' hIne (fun k => pk k.1 i) := by
          by_contra hall; push Not at hall
          exact hnotg (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1, hIne, hall⟩)
        obtain ⟨i₀, hi₀⟩ := hdeg
        have hcast_sup : ∀ (i : Fin n),
            (I.sup' hIne (fun k => (pk k.1 i : ℝ))) = ((I.sup' hIne (fun k => pk k.1 i) : ℚ) : ℝ) := fun i => by
          apply le_antisymm
          · exact Finset.sup'_le _ _ fun k hk => by exact_mod_cast Finset.le_sup' (fun k : Fin N => pk k.1 i) hk
          · obtain ⟨k1, hk1, h1eq⟩ := Finset.exists_mem_eq_sup' hIne (fun k : Fin N => pk k.1 i)
            rw [h1eq]; exact Finset.le_sup' (fun k : Fin N => (pk k.1 i : ℝ)) hk1
        have hcast_inf : ∀ (i : Fin n),
            (I.inf' hIne (fun k => (qk k.1 i : ℝ))) = ((I.inf' hIne (fun k => qk k.1 i) : ℚ) : ℝ) := fun i => by
          apply le_antisymm
          · obtain ⟨k2, hk2, h2eq⟩ := Finset.exists_mem_eq_inf' hIne (fun k : Fin N => qk k.1 i)
            rw [h2eq]; exact Finset.inf'_le (fun k : Fin N => (qk k.1 i : ℝ)) hk2
          · exact Finset.le_inf' _ _ fun k hk => by exact_mod_cast Finset.inf'_le (fun k : Fin N => qk k.1 i) hk
        by_cases hlt : I.inf' hIne (fun k => qk k.1 i₀) < I.sup' hIne (fun k => pk k.1 i₀)
        · have hemp : (⋂ k ∈ I, Rk k.1) = ∅ := by
            ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
            intro hx
            obtain ⟨k1, hk1, h1eq⟩ := Finset.exists_mem_eq_sup' hIne (fun k => pk k.1 i₀)
            obtain ⟨k2, hk2, h2eq⟩ := Finset.exists_mem_eq_inf' hIne (fun k => qk k.1 i₀)
            have ha1 := (hx k1 hk1 i₀).1
            have hb2 := (hx k2 hk2 i₀).2
            have hle_q : ((I.sup' hIne (fun k => pk k.1 i₀) : ℚ) : ℝ) ≤ ((I.inf' hIne (fun k => qk k.1 i₀) : ℚ) : ℝ) := by
              rw [h1eq, h2eq]; exact le_trans ha1 hb2
            have hlt_q : ((I.inf' hIne (fun k => qk k.1 i₀) : ℚ) : ℝ) < ((I.sup' hIne (fun k => pk k.1 i₀) : ℚ) : ℝ) :=
              Rat.cast_lt.mpr hlt
            linarith
          rw [hemp]; exact μ.empty
        · have heq_coord : I.inf' hIne (fun k => qk k.1 i₀) = I.sup' hIne (fun k => pk k.1 i₀) :=
            le_antisymm hi₀ (not_lt.mp hlt)
          have hbox_eq : (⋂ k ∈ I, Rk k.1) =
              TINT_DEF_00018_closedBox
                (fun i => (I.sup' hIne (fun k => pk k.1 i) : ℝ))
                (fun i => (I.inf' hIne (fun k => qk k.1 i) : ℝ)) := by
            ext x; simp only [Set.mem_iInter, TINT_DEF_00018_closedBox, Rk]
            constructor
            · intro hx i
              obtain ⟨k1, hk1, h1eq⟩ := Finset.exists_mem_eq_sup' hIne (fun k => pk k.1 i)
              obtain ⟨k2, hk2, h2eq⟩ := Finset.exists_mem_eq_inf' hIne (fun k => qk k.1 i)
              exact ⟨by rw [hcast_sup i, h1eq]; exact (hx k1 hk1 i).1,
                by rw [hcast_inf i, h2eq]; exact (hx k2 hk2 i).2⟩
            · intro hx k hk i
              have h1 : (pk k.1 i : ℝ) ≤ (I.sup' hIne (fun k => (pk k.1 i : ℝ))) :=
                Finset.le_sup' (fun k : Fin N => (pk k.1 i : ℝ)) hk
              have h2 : (I.inf' hIne (fun k => (qk k.1 i : ℝ))) ≤ (qk k.1 i : ℝ) :=
                Finset.inf'_le (fun k : Fin N => (qk k.1 i : ℝ)) hk
              exact ⟨le_trans h1 (hx i).1, le_trans (hx i).2 h2⟩
          by_cases hab : ∀ i : Fin n,
              (I.sup' hIne (fun k => pk k.1 i) : ℝ) ≤ (I.inf' hIne (fun k => qk k.1 i) : ℝ)
          · rw [hbox_eq, closedBox_measure_eq _ _ hab]
            have hz : ∏ i : Fin n, ((I.inf' hIne (fun k => qk k.1 i) : ℝ) - (I.sup' hIne (fun k => pk k.1 i) : ℝ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by
                rw [hcast_inf i₀, hcast_sup i₀, heq_coord, sub_self])
            rw [hz, ofReal_zero_c8]
          · push Not at hab; obtain ⟨j, hj⟩ := hab
            have hemp : (⋂ k ∈ I, Rk k.1) = ∅ := by
              rw [hbox_eq]; ext x; simp only [TINT_DEF_00018_closedBox, Set.mem_empty_iff_false, iff_false]
              intro hx; linarith [(hx j).1, (hx j).2]
            rw [hemp]; exact μ.empty
      have hsum0 : ∑ I ∈ badI, μ (⋂ k ∈ I, Rk k.1) = 0 :=
        Finset.sum_eq_zero fun I hI => heach I hI
      rw [hsum0] at hle
      exact le_antisymm hle (zero_le _)
    have hu_eq_W_ae : ∀ x ∉ Nbad, u x = TINT_DEF_00024_indicator W x := fun x hx => by
      have hie := incl_excl_indicator N (fun k : Fin N => Rk k.1) x
      rw [hie]
      have hsplit := (Finset.sum_filter_add_sum_filter_not
        ((Finset.univ : Finset (Fin N)).powerset.filter fun I => I.Nonempty)
        (fun I => I ∈ goodI)
        (fun I => (-1 : ℝ) ^ (I.card - 1) * TINT_DEF_00024_indicator (⋂ k ∈ I, Rk k.1) x)).symm
      rw [hsplit]
      have hbad0 : ∑ I ∈ badI, (-1 : ℝ) ^ (I.card - 1) * TINT_DEF_00024_indicator (⋂ k ∈ I, Rk k.1) x = 0 :=
        Finset.sum_eq_zero fun I hI => by
          have hnot : x ∉ ⋂ k ∈ I, Rk k.1 := fun h => hx (Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion.mpr ⟨hI, h⟩⟩)
          simp [TINT_DEF_00024_indicator, hnot]
      rw [show ((Finset.univ : Finset (Fin N)).powerset.filter fun I => I.Nonempty).filter (fun I => I ∉ goodI) = badI from rfl,
        hbad0, add_zero]
      have hfg : ((Finset.univ : Finset (Fin N)).powerset.filter fun I => I.Nonempty).filter (fun I => I ∈ goodI) = goodI := by
        ext I; simp only [Finset.mem_filter, goodI, and_iff_right_iff_imp]; intro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      rw [hfg]
      dsimp only [u]
      have hs := Fintype.sum_equiv eI.symm
        (fun m => ((-1 : ℚ) ^ ((eI.symm m).1.card - 1) : ℝ) *
          TINT_DEF_00024_indicator (TINT_DEF_00018_closedBox (fun i => (lo m i : ℝ)) (fun i => (hi m i : ℝ))) x)
        (fun I : { S // S ∈ goodI } => (-1 : ℝ) ^ (I.1.card - 1) *
          TINT_DEF_00024_indicator (⋂ k ∈ I.1, Rk k.1) x)
        (fun m => by
          have hIne : (eI.symm m).1.Nonempty := (Finset.mem_filter.mp (eI.symm m).2).2.1
          have hbox_eq : TINT_DEF_00018_closedBox (fun i => (lo m i : ℝ)) (fun i => (hi m i : ℝ)) =
              ⋂ k ∈ (eI.symm m).1, Rk k.1 := by
            ext y; simp only [TINT_DEF_00018_closedBox, Set.mem_iInter, Rk, lo, hi]
            constructor
            · intro hy k hk i
              exact ⟨le_trans (by exact_mod_cast Finset.le_sup' (fun k : Fin N => pk k.1 i) hk) (hy i).1,
                le_trans (hy i).2 (by exact_mod_cast Finset.inf'_le (fun k : Fin N => qk k.1 i) hk)⟩
            · intro hy i
              obtain ⟨k1, hk1, h1eq⟩ := Finset.exists_mem_eq_sup' hIne (fun k => pk k.1 i)
              obtain ⟨k2, hk2, h2eq⟩ := Finset.exists_mem_eq_inf' hIne (fun k => qk k.1 i)
              exact ⟨by rw [h1eq]; exact (hy k1 hk1 i).1, by rw [h2eq]; exact (hy k2 hk2 i).2⟩
          rw [hbox_eq]; norm_cast)
      rw [hs]
      exact Finset.sum_coe_sort goodI (fun I => (-1 : ℝ) ^ (I.card - 1) *
        TINT_DEF_00024_indicator (⋂ k ∈ I, Rk k.1) x)
    -- `‖1_E - u‖_p^p = λ_n(E △ W) < η^p`
    have hint_eq : TINT_DEF_00026_nnIntegral μ
        (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_DEF_00024_indicator E y - u y) x)) p hp0) =
        μ ((E \ W) ∪ (W \ E)) := by
      rw [← nnIntegral_indicator_c8 μ
        ((TINT_DEF_00022_lebesgueSigma n).union_mem
          ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hW_m)
          ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hW_m hE))]
      refine (TINT_PRO_00032_ae_invariance μ).2 ⟨Nbad, hNbad_m, hNbad_0, fun x hx => ?_⟩
      change TINT_DEF_00034_nnPow (extAbs (.finite (TINT_DEF_00024_indicator E x - u x))) p hp0 = _
      rw [hu_eq_W_ae x hx, extAbs_fin]
      have hnn0 : TINT_DEF_00034_nnPow (ofReal 0) p hp0 = 0 := by
        rw [ofReal_zero_c8]; apply ext_finite
        show TINT_LEM_00011_rpow 0 p = 0; unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]
      have hnn1 : TINT_DEF_00034_nnPow (ofReal 1) p hp0 = 1 := by
        rw [ofReal_one_c8]; apply ext_finite
        show TINT_LEM_00011_rpow 1 p = 1
        unfold TINT_LEM_00011_rpow; rw [if_pos one_pos, TINT_LEM_00011_ln_properties.2.2.1, mul_zero]
        have h00 := TINT_LEM_00011_exp_add 0 0; rw [add_zero] at h00
        nlinarith [TINT_LEM_00011_exp_pos 0]
      by_cases h1 : x ∈ E <;> by_cases h2 : x ∈ W
      · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos h1, if_pos h2,
          sub_self, abs_zero, if_neg (show x ∉ (E \ W) ∪ (W \ E) by simp [h1, h2])]; exact hnn0
      · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos h1, if_neg h2,
          sub_zero, abs_one, if_pos (show x ∈ (E \ W) ∪ (W \ E) by simp [h1, h2])]; exact hnn1
      · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg h1, if_pos h2,
          zero_sub, abs_neg, abs_one, if_pos (show x ∈ (E \ W) ∪ (W \ E) by simp [h1, h2])]; exact hnn1
      · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg h1, if_neg h2,
          sub_self, abs_zero, if_neg (show x ∉ (E \ W) ∪ (W \ E) by simp [h1, h2])]; exact hnn0
    refine ⟨u, hu_rat, ?_⟩
    have hlt_pow : TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => TINT_DEF_00024_indicator E x - u x)) <
        ofReal η := by
      dsimp only [e, TINT_DEF_00034_lpNorm]
      rw [hint_eq]
      have h1 : TINT_DEF_00034_nnPow (μ ((E \ W) ∪ (W \ E))) (1 / p) (by positivity) <
          TINT_DEF_00034_nnPow (ofReal (TINT_LEM_00011_rpow η p)) (1 / p) (by positivity) := by
        obtain ⟨s, hs0, hseq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hsym_lt (by rw [ofReal_of_nonneg (rpow_nonneg_c8 η p)]; trivial))
        rw [hseq, ofReal_of_nonneg (rpow_nonneg_c8 η p)] at hsym_lt ⊢
        exact (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (1 / p) (by positivity))
          (Set.mem_Ici.mpr hs0) (Set.mem_Ici.mpr (rpow_nonneg_c8 η p)) hsym_lt
      have hr : TINT_DEF_00034_nnPow (ofReal (TINT_LEM_00011_rpow η p)) (1 / p) (by positivity) = ofReal η := by
        rw [ofReal_of_nonneg (rpow_nonneg_c8 η p), ofReal_of_nonneg (le_of_lt hη)]
        apply ext_finite
        show TINT_LEM_00011_rpow (TINT_LEM_00011_rpow η p) (1 / p) = η
        rw [rpow_mul_c8 (le_of_lt hη) hp0 (by positivity), mul_one_div_cancel (ne_of_gt hp0),
          rpow_one_right_c8 (le_of_lt hη)]
      rwa [hr] at h1
    obtain ⟨t, ht0, hteq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt_pow (by rw [ofReal_of_nonneg (le_of_lt hη)]; trivial))
    rw [hteq, ofReal_of_nonneg (le_of_lt hη)] at hlt_pow
    rw [hteq]; exact hlt_pow
  -- Densidad general vía `TINT-PRO-00040`
  intro F ε hε
  obtain ⟨S, ⟨s, ⟨m, c, E, hEm, hEfin, heq⟩, rfl⟩, hFS⟩ :=
    TINT_PRO_00040_simple_dense_Lp μ hp F (ε / 2) (by linarith)
  by_cases hm0 : m = 0
  · refine ⟨Quotient.mk (lpSetoid μ e) ⟨ofRealFun (fun _ => 0), ratStep_subset_Lp hp ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun l => Fin.elim0 l, fun _ => by simp⟩⟩,
      ⟨fun _ => 0, ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun l => Fin.elim0 l, fun _ => by simp⟩, rfl⟩, ?_⟩
    have hs0 : s = fun _ => 0 := by funext x; rw [heq x]; subst hm0; simp
    have hS0 : Quotient.mk (lpSetoid μ e) ⟨ofRealFun s, TINT_PRO_00040_integrableSimple_subset_Lp μ hp ⟨m, c, E, hEm, hEfin, heq⟩⟩ =
        Quotient.mk (lpSetoid μ e) ⟨ofRealFun (fun _ => 0), ratStep_subset_Lp hp ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun l => Fin.elim0 l, fun _ => by simp⟩⟩ :=
      Quotient.sound (ae_of_all μ fun x => by
        show TINT_DEF_00015_ExtReal.finite (s x) = .finite 0; rw [hs0])
    rw [← hS0]; linarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hex_each : ∀ j : Fin m, ∃ (qj : ℚ) (uj : (Fin n → ℝ) → ℝ),
        TINT_DEF_00036_IsRatStepFunRn uj ∧
        |c j - (qj : ℝ)| * TINT_LEM_00011_rpow (μ (E j)).toReal (1 / p) < ε / (4 * (m : ℝ)) ∧
        |(qj : ℝ)| * (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => TINT_DEF_00024_indicator (E j) x - uj x))).toReal <
          ε / (4 * (m : ℝ)) := fun j => by
      let bnd := TINT_LEM_00011_rpow (μ (E j)).toReal (1 / p) + 1
      have hbnd : 0 < bnd := by dsimp only [bnd]; linarith [rpow_nonneg_c8 (μ (E j)).toReal (1 / p)]
      let r := ε / (4 * (m : ℝ) * bnd)
      have hr : 0 < r := div_pos hε (by positivity)
      obtain ⟨qj, hq1, hq2⟩ := exists_rat_btwn (show c j - r < c j + r by linarith)
      have hcq : |c j - (qj : ℝ)| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h1 : |c j - (qj : ℝ)| * TINT_LEM_00011_rpow (μ (E j)).toReal (1 / p) < ε / (4 * (m : ℝ)) := by
        calc |c j - (qj : ℝ)| * TINT_LEM_00011_rpow (μ (E j)).toReal (1 / p)
            ≤ |c j - (qj : ℝ)| * bnd := mul_le_mul_of_nonneg_left (by dsimp only [bnd]; linarith) (abs_nonneg _)
          _ < r * bnd := mul_lt_mul_of_pos_right hcq hbnd
          _ = ε / (4 * (m : ℝ)) := by dsimp only [r]; field_simp [ne_of_gt hbnd, ne_of_gt hm_pos]
      obtain ⟨uj, huj, hdu⟩ := happrox_ind (E j) (hEm j) (hEfin j)
        (ε / (4 * (m : ℝ) * (|(qj : ℝ)| + 1))) (div_pos hε (by positivity))
      have h2 : |(qj : ℝ)| * (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => TINT_DEF_00024_indicator (E j) x - uj x))).toReal <
          ε / (4 * (m : ℝ)) := by
        calc |(qj : ℝ)| * (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => TINT_DEF_00024_indicator (E j) x - uj x))).toReal
            ≤ (|(qj : ℝ)| + 1) * (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => TINT_DEF_00024_indicator (E j) x - uj x))).toReal :=
              mul_le_mul_of_nonneg_right (by linarith) (TINT_DEF_00015_NNExtReal.toReal_nonneg _)
          _ < (|(qj : ℝ)| + 1) * (ε / (4 * (m : ℝ) * (|(qj : ℝ)| + 1))) :=
              mul_lt_mul_of_pos_left hdu (by linarith [abs_nonneg (qj : ℝ)])
          _ = ε / (4 * (m : ℝ)) := by field_simp [ne_of_gt hm_pos, show |(qj : ℝ)| + 1 ≠ 0 by linarith [abs_nonneg (qj : ℝ)]]
      exact ⟨qj, uj, huj, h1, h2⟩
    choose qj uj huj h1j h2j using hex_each
    let u : (Fin n → ℝ) → ℝ := fun x => ∑ j : Fin m, (qj j : ℝ) * uj j x
    have hu_rat : TINT_DEF_00036_IsRatStepFunRn u := by
      choose rj cj aj bj habj heqj using huj
      let idx := Σ j : Fin m, Fin (rj j)
      let eIdx := Fintype.equivFin idx
      refine ⟨Fintype.card idx, fun t => qj (eIdx.symm t).1 * cj (eIdx.symm t).1 (eIdx.symm t).2,
        fun t => aj (eIdx.symm t).1 (eIdx.symm t).2, fun t => bj (eIdx.symm t).1 (eIdx.symm t).2,
        fun t i => habj _ _ i, fun x => ?_⟩
      dsimp only [u]
      have hs := Fintype.sum_equiv eIdx.symm
        (fun t => ((qj (eIdx.symm t).1 * cj (eIdx.symm t).1 (eIdx.symm t).2 : ℚ) : ℝ) *
          TINT_DEF_00024_indicator (TINT_DEF_00018_closedBox
            (fun i => (aj (eIdx.symm t).1 (eIdx.symm t).2 i : ℝ))
            (fun i => (bj (eIdx.symm t).1 (eIdx.symm t).2 i : ℝ))) x)
        (fun p : idx => (qj p.1 : ℝ) * ((cj p.1 p.2 : ℝ) *
          TINT_DEF_00024_indicator (TINT_DEF_00018_closedBox
            (fun i => (aj p.1 p.2 i : ℝ)) (fun i => (bj p.1 p.2 i : ℝ))) x))
        (fun _ => by push_cast; ring)
      rw [hs, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [heqj j x, Finset.mul_sum]
    have hsu_le : (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => s x - u x))).toReal < ε / 2 := by
      have hdiff_eq : (fun x => s x - u x) = fun x =>
          ∑ j : Fin m, ((c j - (qj j : ℝ)) * TINT_DEF_00024_indicator (E j) x +
            (qj j : ℝ) * (TINT_DEF_00024_indicator (E j) x - uj j x)) := by
        funext x; rw [heq x]; dsimp only [u]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff_eq]
      have hterm_lp : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          TINT_DEF_00034_InLp μ e (ofRealFun fun x =>
            (c j - (qj j : ℝ)) * TINT_DEF_00024_indicator (E j) x +
              (qj j : ℝ) * (TINT_DEF_00024_indicator (E j) x - uj j x)) := fun j _ => by
        have ht1 := (real_lpNorm_le_of_bound μ hp (E := E j) (C := |c j - (qj j : ℝ)|)
          (realMeasurable_mul (realMeasurable_const_c8 _ _) (realMeasurable_indicator (hEm j)))
          (hEm j) (hEfin j) (abs_nonneg _) fun x => by
            rw [abs_mul, abs_of_nonneg (indicator_nonneg _ x)]).1
        have hind_lp := (real_lpNorm_le_of_bound μ hp (E := E j) (realMeasurable_indicator (hEm j))
          (hEm j) (hEfin j) zero_le_one fun x => by
            rw [one_mul, abs_of_nonneg (indicator_nonneg _ x)]).1
        have ht2 := ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.2 (qj j : ℝ)
          (fun x => TINT_DEF_00024_indicator (E j) x - uj j x)
          (lpDiff_inLp μ e hind_lp (ratStep_subset_Lp hp (huj j)))).1
        exact ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.1
          (fun x => (c j - (qj j : ℝ)) * TINT_DEF_00024_indicator (E j) x)
          (fun x => (qj j : ℝ) * (TINT_DEF_00024_indicator (E j) x - uj j x)) ht1 ht2).1
      have hmink := (lpNorm_finset_sum_le_c8 μ e Finset.univ
        (fun j x => (c j - (qj j : ℝ)) * TINT_DEF_00024_indicator (E j) x +
          (qj j : ℝ) * (TINT_DEF_00024_indicator (E j) x - uj j x)) hterm_lp).2
      refine lt_of_le_of_lt hmink ?_
      have hsum_lt : ∑ j : Fin m, (TINT_DEF_00034_lpNorm μ e (ofRealFun fun x =>
          (c j - (qj j : ℝ)) * TINT_DEF_00024_indicator (E j) x +
          (qj j : ℝ) * (TINT_DEF_00024_indicator (E j) x - uj j x))).toReal <
          ∑ _j : Fin m, (ε / (2 * (m : ℝ))) := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩) fun j _ => ?_
        have ht1 := real_lpNorm_le_of_bound μ hp (E := E j) (C := |c j - (qj j : ℝ)|)
          (realMeasurable_mul (realMeasurable_const_c8 _ (c j - (qj j : ℝ))) (realMeasurable_indicator (hEm j)))
          (hEm j) (hEfin j) (abs_nonneg _) fun x => by
            rw [abs_mul, abs_of_nonneg (indicator_nonneg _ x)]
        have hind_lp := (real_lpNorm_le_of_bound μ hp (E := E j) (realMeasurable_indicator (hEm j))
          (hEm j) (hEfin j) zero_le_one fun x => by
            rw [one_mul, abs_of_nonneg (indicator_nonneg _ x)]).1
        have hdiff_lp := lpDiff_inLp μ e hind_lp (ratStep_subset_Lp hp (huj j))
        have ht2 := (TINT_THM_00042_lpReal_vector_seminorm μ e).2.2 (qj j : ℝ) _ hdiff_lp
        have htri := ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.1 _ _ ht1.1 ht2.1).2
        have hsum_j := add_lt_add (lt_of_le_of_lt ht1.2 (h1j j)) (lt_of_eq_of_lt ht2.2 (h2j j))
        have hhalf : ε / (4 * (m : ℝ)) + ε / (4 * (m : ℝ)) = ε / (2 * (m : ℝ)) := by ring
        have hsum_j' : (TINT_DEF_00034_lpNorm μ e (ofRealFun fun x =>
            (c j - (qj j : ℝ)) * TINT_DEF_00024_indicator (E j) x)).toReal +
            (TINT_DEF_00034_lpNorm μ e (ofRealFun fun x =>
              (qj j : ℝ) * (TINT_DEF_00024_indicator (E j) x - uj j x))).toReal <
            ε / (2 * (m : ℝ)) := hhalf ▸ hsum_j
        linarith
      have heq_rhs : ∑ _j : Fin m, (ε / (2 * (m : ℝ))) = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hm_pos]
      rwa [heq_rhs] at hsum_lt
    let N := TINT_PRO_00038_lpQuot_normedSpace μ e
    let U := Quotient.mk (lpSetoid μ e) ⟨ofRealFun u, ratStep_subset_Lp hp hu_rat⟩
    let S' := Quotient.mk (lpSetoid μ e) ⟨ofRealFun s, TINT_PRO_00040_integrableSimple_subset_Lp μ hp ⟨m, c, E, hEm, hEfin, heq⟩⟩
    refine ⟨U, ⟨u, hu_rat, rfl⟩, ?_⟩
    have htri : N.norm (N.add F (N.neg U)) ≤ N.norm (N.add F (N.neg S')) + N.norm (N.add S' (N.neg U)) := by
      have hdecomp : N.add F (N.neg U) = N.add (N.add F (N.neg S')) (N.add S' (N.neg U)) := by
        rw [N.add_assoc, ← N.add_assoc (N.neg S') S' (N.neg U), N.neg_add_cancel, N.zero_add]
      rw [hdecomp]; exact N.norm_add_le _ _
    have hSU : N.norm (N.add S' (N.neg U)) = (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => s x - u x))).toReal :=
      lpQuot_sub_norm_eq μ e s u (TINT_PRO_00040_integrableSimple_subset_Lp μ hp ⟨m, c, E, hEm, hEfin, heq⟩)
        (ratStep_subset_Lp hp hu_rat)
    linarith

/-- `TINT-THM-00044` (Parte 2): `C_c(ℝⁿ) ⊆ ℒ^p(ℝⁿ, λ_n)` y densidad en `L^p(ℝⁿ, λ_n)` (`1 ≤ p < ∞`). -/
theorem TINT_THM_00044_Cc_subset_and_dense_Lp {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    (∀ g : (Fin n → ℝ) → ℝ, TINT_DEF_00036_IsCcRn g →
      TINT_DEF_00034_InLp (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp) (ofRealFun g)) ∧
    TINT_DEF_00035_IsDenseSet
      (TINT_PRO_00038_lpQuot_normedSpace (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp))
      { F | ∃ (g : (Fin n → ℝ) → ℝ) (hg : TINT_DEF_00036_IsCcRn g),
        F = Quotient.mk (lpSetoid (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp))
          ⟨ofRealFun g, (by
            obtain ⟨hcont, R, hR, hzero⟩ := (isCcRn_iff_exists_box g).mp hg
            have hB_comp : IsCompact (TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R)) := by
              have hc : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (-R) R) :=
                isCompact_univ_pi fun _ => isCompact_Icc
              have heq : TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R) =
                  Set.univ.pi fun _ : Fin n => Set.Icc (-R) R := by
                ext x; simp [TINT_DEF_00018_closedBox, Pi.le_def]; exact forall_and
              rwa [heq]
            obtain ⟨M, hM⟩ := hB_comp.exists_bound_of_continuousOn hcont.continuousOn
            have hgm : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) g :=
              realMeasurable_of_continuous_c8 hcont
            exact (real_lpNorm_le_of_bound (TINT_DEF_00022_lebesgueMeasure n) hp
              (E := TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R)) hgm
              (closedBox_mem_lebesgue _ _)
              (by rw [closedBox_measure_eq _ _ (fun _ => by linarith)]; rw [ofReal_of_nonneg (Finset.prod_nonneg fun _ _ => by linarith)]; trivial)
              (le_max_right M 0) fun x => by
                by_cases hx : x ∈ TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R)
                · rw [TINT_DEF_00024_indicator, if_pos hx, mul_one]; exact le_trans (hM x hx) (le_max_left _ _)
                · rw [TINT_DEF_00024_indicator, if_neg hx, mul_zero, hzero x hx, abs_zero]).1)⟩ } := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  let e : TINT_DEF_00034_Exponent := .fin p hp
  have hp0 : 0 < p := by linarith
  have hsub : ∀ g : (Fin n → ℝ) → ℝ, TINT_DEF_00036_IsCcRn g →
      TINT_DEF_00034_InLp μ e (ofRealFun g) := fun g hg => by
    obtain ⟨hcont, R, hR, hzero⟩ := (isCcRn_iff_exists_box g).mp hg
    have hB_comp : IsCompact (TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R)) := by
      have hc : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (-R) R) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have heq : TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R) =
          Set.univ.pi fun _ : Fin n => Set.Icc (-R) R := by
        ext x; simp [TINT_DEF_00018_closedBox, Pi.le_def]; exact forall_and
      rwa [heq]
    obtain ⟨M, hM⟩ := hB_comp.exists_bound_of_continuousOn hcont.continuousOn
    have hgm : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) g :=
      realMeasurable_of_continuous_c8 hcont
    exact (real_lpNorm_le_of_bound μ hp
      (E := TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R)) hgm (closedBox_mem_lebesgue _ _)
      (by rw [closedBox_measure_eq _ _ (fun _ => by linarith)]; rw [ofReal_of_nonneg (Finset.prod_nonneg fun _ _ => by linarith)]; trivial)
      (le_max_right M 0) fun x => by
        by_cases hx : x ∈ TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R)
        · rw [TINT_DEF_00024_indicator, if_pos hx, mul_one]; exact le_trans (hM x hx) (le_max_left _ _)
        · rw [TINT_DEF_00024_indicator, if_neg hx, mul_zero, hzero x hx, abs_zero]).1
  refine ⟨hsub, ?_⟩
  -- Aproximación de la indicatriz de una caja cerrada por `ψ_{R, δ} ∈ C_c(ℝⁿ)`
  have hbox_approx : ∀ (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) (η : ℝ) (hη : 0 < η),
      ∃ (g : (Fin n → ℝ) → ℝ) (hg : TINT_DEF_00036_IsCcRn g),
        (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => TINT_DEF_00024_indicator (TINT_DEF_00018_closedBox a b) x - g x))).toReal < η := by
    intro a b hab η hη
    let vol0 := ∏ i : Fin n, (b i - a i)
    have hcont_v : Continuous (fun δ : ℝ => (∏ i : Fin n, (b i - a i + 2 * δ)) - vol0) :=
      (continuous_finsetProd _ fun _ _ => by continuity).sub continuous_const
    have h0_v : (∏ i : Fin n, (b i - a i + 2 * (0 : ℝ))) - vol0 = 0 := by simp [vol0]
    obtain ⟨ρ, hρ, hρspec⟩ := Metric.continuousAt_iff.mp hcont_v.continuousAt (TINT_LEM_00011_rpow η p) (rpow_pos_c8 hη p)
    let δ := ρ / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hv_lt : (∏ i : Fin n, (b i - a i + 2 * δ)) - vol0 < TINT_LEM_00011_rpow η p := by
      have hd := hρspec (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; dsimp only [δ]; linarith)
      rw [h0_v, Real.dist_eq, sub_zero, abs_lt] at hd; linarith
    let g : (Fin n → ℝ) → ℝ := fun x => ∏ i : Fin n, trap1D (a i) (b i) δ (x i)
    have hg_cont : Continuous g :=
      continuous_finsetProd _ fun i _ => (trap1D_continuous (le_of_lt (hab i)) hδ).comp (continuous_apply i)
    let R := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin n => max |a i - δ| |b i + δ|) + 1
    have hR_pos : 0 < R := by
      have h0 : 0 ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin n => max |a i - δ| |b i + δ|) :=
        le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (Finset.le_sup' (fun i : Fin n => max |a i - δ| |b i + δ|) (Finset.mem_univ ⟨0, by omega⟩)))
      dsimp only [R]; linarith
    have hg_zero : ∀ x : Fin n → ℝ, x ∉ TINT_DEF_00018_closedBox (fun _ => -R) (fun _ => R) → g x = 0 := by
      intro x hx
      have hex : ∃ i : Fin n, x i < -R ∨ R < x i := by
        by_contra hall; push Not at hall; exact hx fun i => hall i
      obtain ⟨i₀, hi₀⟩ := hex
      have hbound_i : max |a i₀ - δ| |b i₀ + δ| ≤ R - 1 := by
        dsimp only [R]; linarith [Finset.le_sup' (fun i : Fin n => max |a i - δ| |b i + δ|) (Finset.mem_univ i₀)]
      have hnot_i : x i₀ ∉ Set.Icc (a i₀ - δ) (b i₀ + δ) := fun hmem => by
        have h1 := abs_le.mp (le_trans (le_max_left _ _) hbound_i)
        have h2 := abs_le.mp (le_trans (le_max_right _ _) hbound_i)
        rcases hi₀ with hlt | hgt <;> linarith [hmem.1, hmem.2]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (trap1D_eq_zero (le_of_lt (hab i₀)) hδ hnot_i)
    have hg_cc : TINT_DEF_00036_IsCcRn g := (isCcRn_iff_exists_box g).mpr ⟨hg_cont, R, hR_pos, hg_zero⟩
    let R0 := TINT_DEF_00018_closedBox a b
    let Rδ := TINT_DEF_00018_closedBox (fun i => a i - δ) (fun i => b i + δ)
    have hR0_sub : R0 ⊆ Rδ := fun x hx i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    have hdiff_le : ∀ x, |TINT_DEF_00024_indicator R0 x - g x| ≤ TINT_DEF_00024_indicator (Rδ \ R0) x := by
      intro x
      by_cases h0 : x ∈ R0
      · have hg1 : g x = 1 := Finset.prod_eq_one fun i _ => trap1D_eq_one hδ (h0 i)
        simp [TINT_DEF_00024_indicator, h0, hg1]
      · by_cases hδx : x ∈ Rδ
        · have hg0 : 0 ≤ g x := Finset.prod_nonneg fun i _ => (trap1D_bounds hδ).1
          have hg1 : g x ≤ 1 := Finset.prod_le_one (fun i _ => (trap1D_bounds hδ).1) (fun i _ => (trap1D_bounds hδ).2)
          simp only [TINT_DEF_00024_indicator, if_neg h0, zero_sub, abs_neg, abs_of_nonneg hg0,
            if_pos (show x ∈ Rδ \ R0 from ⟨hδx, h0⟩)]; exact hg1
        · have hex : ∃ i, x i ∉ Set.Icc (a i - δ) (b i + δ) := by
            by_contra hall; push Not at hall; exact hδx hall
          obtain ⟨i₀, hi₀⟩ := hex
          have hgx0 : g x = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) (trap1D_eq_zero (le_of_lt (hab i₀)) hδ hi₀)
          simp [TINT_DEF_00024_indicator, h0, hgx0, show x ∉ Rδ \ R0 from fun h => hδx h.1]
    have hms := (TINT_PRO_00026_mono_and_sdiff μ (closedBox_mem_lebesgue a b)
      (closedBox_mem_lebesgue (fun i => a i - δ) (fun i => b i + δ)) hR0_sub).2.2
      (by rw [closedBox_measure_eq a b (fun i => le_of_lt (hab i)),
        ofReal_of_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (sub_pos.mpr (hab i)))]; trivial)
    have hvol_diff : μ (Rδ \ R0) = ofReal ((∏ i : Fin n, (b i - a i + 2 * δ)) - vol0) := by
      rw [closedBox_measure_eq _ _ (fun i => by linarith [hab i]),
        closedBox_measure_eq a b (fun i => le_of_lt (hab i)),
        ofReal_of_nonneg (Finset.prod_nonneg fun i _ => by linarith [hab i]),
        ofReal_of_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (sub_pos.mpr (hab i)))] at hms
      rw [hms]
      have hrew : (∏ i : Fin n, (b i + δ - (a i - δ))) = ∏ i : Fin n, (b i - a i + 2 * δ) :=
        Finset.prod_congr rfl fun i _ => by ring
      have hge : vol0 ≤ ∏ i : Fin n, (b i - a i + 2 * δ) :=
        Finset.prod_le_prod (fun i _ => le_of_lt (sub_pos.mpr (hab i))) (fun i _ => by linarith)
      rw [ofReal_of_nonneg (sub_nonneg.mpr hge)]
      apply ext_finite; show max ((∏ i : Fin n, (b i + δ - (a i - δ))) - vol0) 0 = _
      rw [hrew, max_eq_left (sub_nonneg.mpr hge)]
    have hdiff_m : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n)
        (fun x => TINT_DEF_00024_indicator R0 x - g x) :=
      realMeasurable_sub (realMeasurable_indicator (closedBox_mem_lebesgue a b))
        ((hsub g hg_cc).1)
    have hbd := real_lpNorm_le_of_bound μ hp hdiff_m
      ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem (closedBox_mem_lebesgue _ _) (closedBox_mem_lebesgue _ _))
      (by rw [hvol_diff, ofReal_of_nonneg (by
        have hge : vol0 ≤ ∏ i : Fin n, (b i - a i + 2 * δ) :=
          Finset.prod_le_prod (fun i _ => le_of_lt (sub_pos.mpr (hab i))) (fun i _ => by linarith)
        linarith)]; trivial)
      zero_le_one (fun x => by rw [one_mul]; exact hdiff_le x)
    refine ⟨g, hg_cc, lt_of_le_of_lt hbd.2 ?_⟩
    rw [one_mul, hvol_diff, toReal_ofReal_of_nonneg (by
      have hge : vol0 ≤ ∏ i : Fin n, (b i - a i + 2 * δ) :=
        Finset.prod_le_prod (fun i _ => le_of_lt (sub_pos.mpr (hab i))) (fun i _ => by linarith)
      linarith)]
    have hge : vol0 ≤ ∏ i : Fin n, (b i - a i + 2 * δ) :=
      Finset.prod_le_prod (fun i _ => le_of_lt (sub_pos.mpr (hab i))) (fun i _ => by linarith)
    have h := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (1 / p) (by positivity))
      (Set.mem_Ici.mpr (sub_nonneg.mpr hge)) (Set.mem_Ici.mpr (rpow_nonneg_c8 η p)) hv_lt
    dsimp only at h
    rwa [rpow_mul_c8 (le_of_lt hη) hp0 (by positivity), mul_one_div_cancel (ne_of_gt hp0),
      rpow_one_right_c8 (le_of_lt hη)] at h
  -- Combinar con `TINT_THM_00044_ratStep_dense_Lp`
  intro F ε hε
  obtain ⟨U, ⟨u, ⟨r, c, a, b, hab, heq⟩, rfl⟩, hFU⟩ :=
    TINT_THM_00044_ratStep_dense_Lp hn hp F (ε / 2) (by linarith)
  by_cases hr0 : r = 0
  · refine ⟨Quotient.mk (lpSetoid μ e) ⟨ofRealFun (fun _ => 0), hsub _ ((isCcRn_iff_exists_box _).mpr ⟨continuous_const, 1, zero_lt_one, fun _ _ => rfl⟩)⟩,
      ⟨fun _ => 0, (isCcRn_iff_exists_box _).mpr ⟨continuous_const, 1, zero_lt_one, fun _ _ => rfl⟩, rfl⟩, ?_⟩
    have hu0 : u = fun _ => 0 := by funext x; rw [heq x]; subst hr0; simp
    have hU0 : Quotient.mk (lpSetoid μ e) ⟨ofRealFun u, ratStep_subset_Lp hp ⟨r, c, a, b, hab, heq⟩⟩ =
        Quotient.mk (lpSetoid μ e) ⟨ofRealFun (fun _ => 0), hsub _ ((isCcRn_iff_exists_box _).mpr ⟨continuous_const, 1, zero_lt_one, fun _ _ => rfl⟩)⟩ :=
      Quotient.sound (ae_of_all μ fun x => by
        show TINT_DEF_00015_ExtReal.finite (u x) = .finite 0; rw [hu0])
    rw [← hU0]; linarith
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hex_g : ∀ l : Fin r, ∃ (gl : (Fin n → ℝ) → ℝ), TINT_DEF_00036_IsCcRn gl ∧
        |(c l : ℝ)| * (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x =>
          TINT_DEF_00024_indicator (TINT_DEF_00018_closedBox (fun i => (a l i : ℝ)) (fun i => (b l i : ℝ))) x - gl x))).toReal <
          ε / (2 * (r : ℝ)) := fun l => by
      obtain ⟨gl, hgl, hd⟩ := hbox_approx (fun i => (a l i : ℝ)) (fun i => (b l i : ℝ))
        (fun i => by exact_mod_cast hab l i)
        (ε / (2 * (r : ℝ) * (|(c l : ℝ)| + 1))) (div_pos hε (by positivity))
      refine ⟨gl, hgl, ?_⟩
      calc |(c l : ℝ)| * (TINT_DEF_00034_lpNorm μ e _).toReal
          ≤ (|(c l : ℝ)| + 1) * (TINT_DEF_00034_lpNorm μ e _).toReal :=
            mul_le_mul_of_nonneg_right (by linarith) (TINT_DEF_00015_NNExtReal.toReal_nonneg _)
        _ < (|(c l : ℝ)| + 1) * (ε / (2 * (r : ℝ) * (|(c l : ℝ)| + 1))) :=
            mul_lt_mul_of_pos_left hd (by linarith [abs_nonneg (c l : ℝ)])
        _ = ε / (2 * (r : ℝ)) := by field_simp [ne_of_gt hr_pos, show |(c l : ℝ)| + 1 ≠ 0 by linarith [abs_nonneg (c l : ℝ)]]
    choose gl hgl hdl using hex_g
    let g : (Fin n → ℝ) → ℝ := fun x => ∑ l : Fin r, (c l : ℝ) * gl l x
    have hg_cc : TINT_DEF_00036_IsCcRn g := by
      have hcont : Continuous g := continuous_finsetSum _ fun l _ => continuous_const.mul ((isCcRn_iff_exists_box _).mp (hgl l)).1
      choose Rl hRl hzl using fun l => ((isCcRn_iff_exists_box _).mp (hgl l)).2
      let R := Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hr0⟩, Finset.mem_univ _⟩ Rl
      refine (isCcRn_iff_exists_box g).mpr ⟨hcont, R,
        lt_of_lt_of_le (hRl ⟨0, Nat.pos_of_ne_zero hr0⟩) (Finset.le_sup' Rl (Finset.mem_univ _)),
        fun x hx => Finset.sum_eq_zero fun l _ => ?_⟩
      have hnot : x ∉ TINT_DEF_00018_closedBox (fun _ => -Rl l) (fun _ => Rl l) := fun hm =>
        hx fun i => by
          have hle := Finset.le_sup' Rl (Finset.mem_univ l)
          exact ⟨by linarith [(hm i).1], by linarith [(hm i).2]⟩
      rw [hzl l x hnot, mul_zero]
    have hbl : ∀ l : Fin r, TINT_DEF_00034_InLp μ e
        (ofRealFun (TINT_DEF_00024_indicator
          (TINT_DEF_00018_closedBox (fun i => (a l i : ℝ)) (fun i => (b l i : ℝ))))) := fun l =>
      (real_lpNorm_le_of_bound μ hp (realMeasurable_indicator (closedBox_mem_lebesgue _ _))
        (closedBox_mem_lebesgue _ _)
        (by rw [closedBox_measure_eq _ _ (fun i => le_of_lt (show (a l i : ℝ) < (b l i : ℝ) by exact_mod_cast hab l i))]
            rw [ofReal_of_nonneg (Finset.prod_nonneg fun i _ => by linarith [show (a l i : ℝ) < (b l i : ℝ) by exact_mod_cast hab l i])]; trivial)
        zero_le_one fun x => by rw [one_mul, abs_of_nonneg (indicator_nonneg _ x)]).1
    have hug_lt : (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => u x - g x))).toReal < ε / 2 := by
      have hdeq : (fun x => u x - g x) = fun x => ∑ l : Fin r,
          (c l : ℝ) * (TINT_DEF_00024_indicator
            (TINT_DEF_00018_closedBox (fun i => (a l i : ℝ)) (fun i => (b l i : ℝ))) x - gl l x) := by
        funext x; rw [heq x]; dsimp only [g]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hdeq]
      have hmink := (lpNorm_finset_sum_le_c8 μ e Finset.univ
        (fun l x => (c l : ℝ) * (TINT_DEF_00024_indicator
          (TINT_DEF_00018_closedBox (fun i => (a l i : ℝ)) (fun i => (b l i : ℝ))) x - gl l x))
        fun l _ => ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.2 (c l : ℝ)
          (fun x => TINT_DEF_00024_indicator
            (TINT_DEF_00018_closedBox (fun i => (a l i : ℝ)) (fun i => (b l i : ℝ))) x - gl l x)
          (lpDiff_inLp μ e (hbl l) (hsub (gl l) (hgl l)))).1).2
      refine lt_of_le_of_lt hmink ?_
      have hsum_lt : ∑ l : Fin r, (TINT_DEF_00034_lpNorm μ e (ofRealFun fun x =>
          (c l : ℝ) * (TINT_DEF_00024_indicator
            (TINT_DEF_00018_closedBox (fun i => (a l i : ℝ)) (fun i => (b l i : ℝ))) x - gl l x))).toReal <
          ∑ _l : Fin r, (ε / (2 * (r : ℝ))) := by
        refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hr0⟩, Finset.mem_univ _⟩ fun l _ => ?_
        rw [((TINT_THM_00042_lpReal_vector_seminorm μ e).2.2 (c l : ℝ) _
          (lpDiff_inLp μ e (hbl l) (hsub (gl l) (hgl l)))).2]
        exact hdl l
      have heq_r : ∑ _l : Fin r, (ε / (2 * (r : ℝ))) = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hr_pos]
      rwa [heq_r] at hsum_lt
    let N := TINT_PRO_00038_lpQuot_normedSpace μ e
    let G := Quotient.mk (lpSetoid μ e) ⟨ofRealFun g, hsub g hg_cc⟩
    let U := Quotient.mk (lpSetoid μ e) ⟨ofRealFun u, ratStep_subset_Lp hp ⟨r, c, a, b, hab, heq⟩⟩
    refine ⟨G, ⟨g, hg_cc, rfl⟩, ?_⟩
    have htri : N.norm (N.add F (N.neg G)) ≤ N.norm (N.add F (N.neg U)) + N.norm (N.add U (N.neg G)) := by
      have hdecomp : N.add F (N.neg G) = N.add (N.add F (N.neg U)) (N.add U (N.neg G)) := by
        rw [N.add_assoc, ← N.add_assoc (N.neg U) U (N.neg G), N.neg_add_cancel, N.zero_add]
      rw [hdecomp]; exact N.norm_add_le _ _
    have hUG := lpQuot_sub_norm_eq μ e u g (ratStep_subset_Lp hp ⟨r, c, a, b, hab, heq⟩) (hsub g hg_cc)
    linarith

/-- `TINT-THM-00044` (Parte 3): Invariancia y continuidad en `L^p(ℝⁿ, λ_n)` (`1 ≤ p < ∞`)
del operador de traslación `τ_h`. -/
theorem TINT_THM_00044_translation_continuous_Lp {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00034_InLp (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp) f) :
    (∀ h : Fin n → ℝ,
      TINT_DEF_00034_InLp (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp)
        (TINT_DEF_00036_translateFun h f) ∧
      TINT_DEF_00034_lpNorm (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp)
        (TINT_DEF_00036_translateFun h f) =
        TINT_DEF_00034_lpNorm (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp) f) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ h : Fin n → ℝ,
      (∀ i, |h i| < δ) →
      (TINT_DEF_00034_lpNorm (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp)
        (ofRealFun (fun x =>
          TINT_DEF_00036_translateFun h (TINT_PRO_00037_realRep f) x -
          TINT_PRO_00037_realRep f x))).toReal < ε) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  let e : TINT_DEF_00034_Exponent := .fin p hp
  have hp0 : 0 < p := by linarith
  have hQid : TINT_DEF_00032_IsOrthogonalMat (TINT_DEF_00032_matId n) := by
    funext i j; simp [TINT_DEF_00032_matMul, TINT_DEF_00032_matTranspose, TINT_DEF_00032_matId,
      eq_comm]
  have htr_inv : ∀ (h : Fin n → ℝ) (g : (Fin n → ℝ) → TINT_DEF_00015_ExtReal),
      TINT_DEF_00034_InLp μ e g →
      TINT_DEF_00034_InLp μ e (TINT_DEF_00036_translateFun h g) ∧
      TINT_DEF_00034_lpNorm μ e (TINT_DEF_00036_translateFun h g) =
        TINT_DEF_00034_lpNorm μ e g := fun h g hg => by
    have hcor := TINT_COR_00012_orthogonal_isometry_invariance (TINT_DEF_00032_matId n) hQid (fun i => -h i)
    have hS_eq : ∀ x, (fun i => TINT_DEF_00032_matApply (TINT_DEF_00032_matId n) x i + (-h i)) =
        fun i => x i - h i := fun x => by
      funext i; simp [TINT_DEF_00032_matApply, TINT_DEF_00032_matId, sub_eq_add_neg]
    have htr_m : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma n)
        (TINT_DEF_00036_translateFun h g) := fun c => by
      have hcor_pos := TINT_COR_00012_orthogonal_isometry_invariance (TINT_DEF_00032_matId n) hQid h
      have heq' : { x | TINT_DEF_00015_ExtReal.finite c < g (fun i => x i - h i) } =
          (fun x i => TINT_DEF_00032_matApply (TINT_DEF_00032_matId n) x i + h i) ''
            { y | TINT_DEF_00015_ExtReal.finite c < g y } := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · intro hx; exact ⟨fun i => x i - h i, hx, by funext i; simp [TINT_DEF_00032_matApply, TINT_DEF_00032_matId]⟩
        · rintro ⟨y, hy, rfl⟩
          have hsub_y : (fun i => (TINT_DEF_00032_matApply (TINT_DEF_00032_matId n) y i + h i) - h i) = y := by
            funext i; simp [TINT_DEF_00032_matApply, TINT_DEF_00032_matId]
          rwa [hsub_y]
      change { x : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite c < g (fun i => x i - h i) } ∈ _
      rw [heq']; exact (hcor_pos.1 _ (hg.1 c)).1
    have hnorm_eq : TINT_DEF_00034_lpNorm μ e (TINT_DEF_00036_translateFun h g) =
        TINT_DEF_00034_lpNorm μ e g := by
      dsimp only [e, TINT_DEF_00034_lpNorm]; congr 1
      have hnn := (hcor.2.1 (fun y => TINT_DEF_00034_nnPow (extAbs (g y)) p hp0)
        (nnMeasurable_extAbs_pow hg.1 hp0)).2
      rw [hnn]; congr 1; funext x; dsimp only [TINT_DEF_00036_translateFun]; rw [hS_eq x]
    exact ⟨⟨htr_m, by rw [hnorm_eq]; exact hg.2⟩, hnorm_eq⟩
  refine ⟨fun h => htr_inv h f hf, fun ε hε => ?_⟩
  let fr := TINT_PRO_00037_realRep f
  have hfr_lp : TINT_DEF_00034_InLp μ e (ofRealFun fr) :=
    ⟨(TINT_PRO_00037_finite_ae_and_realRep μ hf).2.1,
      by rw [(TINT_PRO_00037_finite_ae_and_realRep μ hf).2.2.2]; exact hf.2⟩
  obtain ⟨G, ⟨g, hg_cc, rfl⟩, hFG⟩ := (TINT_THM_00044_Cc_subset_and_dense_Lp hn hp).2
    (Quotient.mk (lpSetoid μ e) ⟨ofRealFun fr, hfr_lp⟩) (ε / 3) (by linarith)
  have hg_lp := (TINT_THM_00044_Cc_subset_and_dense_Lp hn hp).1 g hg_cc
  have hfg_lt : (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => fr x - g x))).toReal < ε / 3 := by
    rwa [← lpQuot_sub_norm_eq μ e fr g hfr_lp hg_lp]
  obtain ⟨hcont_g, R, hR, hzero_g⟩ := (isCcRn_iff_exists_box g).mp hg_cc
  let B := TINT_DEF_00018_closedBox (fun _ : Fin n => -(R + 1)) (fun _ => R + 1)
  have hB_comp : IsCompact B := by
    have hc : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (-(R + 1)) (R + 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have heq : B = Set.univ.pi fun _ : Fin n => Set.Icc (-(R + 1)) (R + 1) := by
      ext x; simp [B, TINT_DEF_00018_closedBox, Pi.le_def]
      exact ⟨fun h => ⟨fun i => by linarith [(h i).1], fun i => (h i).2⟩,
        fun ⟨h1, h2⟩ i => ⟨by linarith [h1 i], h2 i⟩⟩
    rwa [heq]
  let volB : ℝ := TINT_LEM_00011_rpow (∏ _i : Fin n, (2 * (R + 1))) (1 / p)
  have hvolB_pos : 0 < volB := rpow_pos_c8 (Finset.prod_pos fun _ _ => by linarith) _
  let η : ℝ := ε / (3 * (volB + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  -- Continuidad uniforme de `g` sobre `B`
  have huc : UniformContinuousOn g B := hB_comp.uniformContinuousOn_of_continuous hcont_g.continuousOn
  obtain ⟨δ₀, hδ₀, hδspec⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  let δ : ℝ := min δ₀ 1
  refine ⟨δ, lt_min hδ₀ zero_lt_one, fun h hh => ?_⟩
  have hh_lt1 : ∀ i, |h i| < 1 := fun i => lt_of_lt_of_le (hh i) (min_le_right _ _)
  have hh_ltδ : ∀ i, |h i| < δ₀ := fun i => lt_of_lt_of_le (hh i) (min_le_left _ _)
  have hgg_lt : (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x =>
      TINT_DEF_00036_translateFun h g x - g x))).toReal < ε / 3 := by
    have htr_m := (htr_inv h (ofRealFun g) hg_lp).1.1
    have hbd := real_lpNorm_le_of_bound μ hp (E := B) (realMeasurable_sub htr_m hg_lp.1)
      (closedBox_mem_lebesgue _ _)
      (by rw [closedBox_measure_eq _ _ (fun _ => by linarith)]; rw [ofReal_of_nonneg (Finset.prod_nonneg fun _ _ => by linarith)]; trivial)
      (le_of_lt hη) fun x => by
        by_cases hxB : x ∈ B
        · have hind : TINT_DEF_00024_indicator B x = 1 := if_pos hxB
          rw [hind, mul_one]
          by_cases hxhB : (fun i => x i - h i) ∈ B
          · have hdist : dist (fun i => x i - h i) x < δ₀ := by
              rw [dist_pi_lt_iff hδ₀]; intro i
              simpa [Real.dist_eq, abs_neg] using hh_ltδ i
            exact le_of_lt (by simpa [Real.dist_eq] using hδspec _ hxhB x hxB hdist)
          · have hx_notR : x ∉ TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R) := by
              intro hxr; apply hxhB; intro i
              have := abs_lt.mp (hh_lt1 i)
              exact ⟨by linarith [(hxr i).1], by linarith [(hxr i).2]⟩
            change |g (fun i => x i - h i) - g x| ≤ η
            rw [hzero_g _ (fun hxr => hxhB fun i => ⟨by linarith [(hxr i).1], by linarith [(hxr i).2]⟩),
              hzero_g x hx_notR, sub_self, abs_zero]
            exact le_of_lt hη
        · have hind : TINT_DEF_00024_indicator B x = 0 := if_neg hxB
          rw [hind, mul_zero]
          have hnot1 : x ∉ TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R) :=
            fun hxr => hxB fun i => ⟨by linarith [(hxr i).1], by linarith [(hxr i).2]⟩
          have hnot2 : (fun i => x i - h i) ∉ TINT_DEF_00018_closedBox (fun _ : Fin n => -R) (fun _ => R) := by
            intro hxr; apply hxB; intro i
            have := abs_lt.mp (hh_lt1 i)
            exact ⟨by linarith [(hxr i).1], by linarith [(hxr i).2]⟩
          change |g (fun i => x i - h i) - g x| ≤ 0
          rw [hzero_g _ hnot2, hzero_g x hnot1, sub_self, abs_zero]
    refine lt_of_le_of_lt hbd.2 ?_
    have hvol_eq : (μ B).toReal = ∏ _i : Fin n, (2 * (R + 1)) := by
      dsimp only [B]; rw [closedBox_measure_eq _ _ (fun _ => by linarith)]
      have hrew : (∏ _i : Fin n, (R + 1 - -(R + 1))) = ∏ _i : Fin n, (2 * (R + 1)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hrew, toReal_ofReal_of_nonneg (Finset.prod_nonneg fun _ _ => by linarith)]
    rw [hvol_eq]
    calc η * volB < η * (volB + 1) := mul_lt_mul_of_pos_left (by linarith) hη
      _ = ε / 3 := by dsimp only [η]; field_simp [show volB + 1 ≠ 0 by linarith]
  have htr_fr := (htr_inv h (ofRealFun fr) hfr_lp).1
  have htr_g := (htr_inv h (ofRealFun g) hg_lp).1
  have htri1 := ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.1
    (fun x => TINT_DEF_00036_translateFun h fr x - TINT_DEF_00036_translateFun h g x)
    (fun x => TINT_DEF_00036_translateFun h g x - g x)
    (lpDiff_inLp μ e htr_fr htr_g) (lpDiff_inLp μ e htr_g hg_lp)).2
  have htri2 := ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.1
    (fun x => (TINT_DEF_00036_translateFun h fr x - TINT_DEF_00036_translateFun h g x) +
      (TINT_DEF_00036_translateFun h g x - g x))
    (fun x => g x - fr x)
    ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.1 _ _ (lpDiff_inLp μ e htr_fr htr_g)
      (lpDiff_inLp μ e htr_g hg_lp)).1
    (lpDiff_inLp μ e hg_lp hfr_lp)).2
  have hsum_eq : (fun x => ((TINT_DEF_00036_translateFun h fr x - TINT_DEF_00036_translateFun h g x) +
      (TINT_DEF_00036_translateFun h g x - g x)) + (g x - fr x)) =
      fun x => TINT_DEF_00036_translateFun h fr x - fr x := by funext x; ring
  rw [hsum_eq] at htri2
  have hnorm_tr : (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x =>
      TINT_DEF_00036_translateFun h fr x - TINT_DEF_00036_translateFun h g x))).toReal =
      (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => fr x - g x))).toReal := by
    have h := (htr_inv h (ofRealFun (fun x => fr x - g x)) (lpDiff_inLp μ e hfr_lp hg_lp)).2
    exact congrArg TINT_DEF_00015_NNExtReal.toReal h
  have hnorm_sym : (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => g x - fr x))).toReal =
      (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => fr x - g x))).toReal := by
    rw [← lpQuot_sub_norm_eq μ e g fr hg_lp hfr_lp,
      ← lpQuot_sub_norm_eq μ e fr g hfr_lp hg_lp,
      normed_norm_sub_comm_c8]
  linarith

/-- `TINT-THM-00044` (Parte 4): Separabilidad de `L^p(ℝⁿ, λ_n)` para `n ≥ 1` y `1 ≤ p < ∞`. -/
theorem TINT_THM_00044_Lp_separable {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    TINT_DEF_00036_IsSeparableNormedSpace
      (TINT_PRO_00038_lpQuot_normedSpace (TINT_DEF_00022_lebesgueMeasure n) (.fin p hp)) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  let e : TINT_DEF_00034_Exponent := .fin p hp
  let D : Set (TINT_DEF_00035_LpQuotient μ e) :=
    { F | ∃ (u : (Fin n → ℝ) → ℝ) (hu : TINT_DEF_00036_IsRatStepFunRn u),
      F = Quotient.mk (lpSetoid μ e) ⟨ofRealFun u, ratStep_subset_Lp hp hu⟩ }
  refine ⟨D, ?_, TINT_THM_00044_ratStep_dense_Lp hn hp⟩
  let Code := Σ r : ℕ, (Fin r → ℚ) × (Fin r → Fin n → ℚ) × (Fin r → Fin n → ℚ)
  let mkFun : Code → (Fin n → ℝ) → ℝ := fun ⟨r, c, a, b⟩ x =>
    ∑ l : Fin r, (c l : ℝ) *
      TINT_DEF_00024_indicator
        (TINT_DEF_00018_closedBox (fun i => (a l i : ℝ)) (fun i => (b l i : ℝ))) x
  let mkCls : Code → TINT_DEF_00035_LpQuotient μ e := fun code =>
    if h : ∀ l i, code.2.2.1 l i < code.2.2.2 l i then
      Quotient.mk (lpSetoid μ e)
        ⟨ofRealFun (mkFun code), ratStep_subset_Lp hp ⟨code.1, code.2.1, code.2.2.1, code.2.2.2, h, fun _ => rfl⟩⟩
    else
      TINT_PRO_00038_lpQuot_zero μ e
  have hsub : D ⊆ Set.range mkCls := by
    rintro _ ⟨u, ⟨r, c, a, b, hab, heq⟩, rfl⟩
    refine ⟨⟨r, c, a, b⟩, ?_⟩
    dsimp only [mkCls]; rw [dif_pos hab]
    exact Quotient.sound (ae_of_all μ fun x => by
      show TINT_DEF_00015_ExtReal.finite (mkFun ⟨r, c, a, b⟩ x) = .finite (u x)
      rw [heq x])
  exact (Set.countable_range mkCls).mono hsub

/-! ### `TINT-CEX-00021` (§8.4.4): Fracaso en `L^∞(ℝ, λ₁)` -/

/-- `TINT-CEX-00021`: Función escalón de Heaviside `H := 1_{[0, +∞)}`. -/
noncomputable def TINT_CEX_00021_heavisideStep (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Auxiliar: `λ₁([a, b)) ≥ b - a` (de hecho `=`) y `λ₁(Ioo a b) = b - a` para `a < b`. -/
private lemma lebesgue1D_Ioo_eq {a b : ℝ} (hab : a < b) :
    TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo a b) = ofReal (b - a) := by
  have hbox := TINT_THM_00025_box_vol.2.1 (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) (fun _ => hab)
  have h1 : TINT_DEF_00022_embed1D '' Set.Ioo a b =
      TINT_DEF_00018_openBox (fun _ : Fin 1 => a) (fun _ => b) := by
    ext v; simp only [Set.mem_image, Set.mem_Ioo, TINT_DEF_00018_openBox]
    constructor
    · rintro ⟨y, hy, rfl⟩ _; exact hy
    · intro hv; exact ⟨v 0, hv 0, by funext i; fin_cases i; rfl⟩
  rw [show TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo a b) =
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Ioo a b) from rfl, h1, hbox,
    Fin.prod_univ_one]

private lemma lebesgue1D_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo a b) := by
  rw [lebesgue1D_Ioo_eq hab, ofReal_of_nonneg (by linarith)]
  show (0 : ℝ) < b - a; linarith

private lemma essSup_indicator_interval_eq_one {a b : ℝ} (hab : a < b) {S : Set ℝ}
    (hSm : S ∈ TINT_DEF_00022_lebesgueSigma1D.sets) (hsub : Set.Ioo a b ⊆ S) :
    TINT_DEF_00034_essSup TINT_DEF_00022_lebesgueMeasure1D
      (ofRealFun (TINT_DEF_00024_indicator S)) = 1 := by
  let lam1 := TINT_DEF_00022_lebesgueMeasure1D
  have hle1 : TINT_DEF_00034_essSup lam1 (ofRealFun (TINT_DEF_00024_indicator S)) ≤ .finite 1 zero_le_one :=
    TINT_PRO_00037_essSup_le_of_ae_bound lam1 (realMeasurable_indicator hSm) zero_le_one
      (ae_of_all lam1 fun x => by
        rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
        unfold TINT_DEF_00024_indicator; split_ifs <;> show _ ≤ (1 : ℝ) <;> norm_num)
  have hge1 : .finite 1 zero_le_one ≤ TINT_DEF_00034_essSup lam1 (ofRealFun (TINT_DEF_00024_indicator S)) := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt trivial)
    rw [hreq] at hlt
    have hr_lt1 : r < 1 := hlt
    have hae := TINT_PRO_00037_essSup_ae_bound lam1 (realMeasurable_indicator hSm)
      (by show TINT_DEF_00034_essSup lam1 (ofRealFun (TINT_DEF_00024_indicator S)) < posInf
          rw [hreq]; trivial)
    obtain ⟨N, hNm, hN0, hNle⟩ := hae
    have hIoo_sub : Set.Ioo a b ⊆ N := fun x hx => by
      by_contra hxN
      have h1 := hNle x hxN
      change extAbs (.finite (TINT_DEF_00024_indicator S x)) ≤
        TINT_DEF_00034_essSup lam1 (ofRealFun (TINT_DEF_00024_indicator S)) at h1
      rw [hreq, extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at h1
      have hxS : x ∈ S := hsub hx
      simp only [TINT_DEF_00024_indicator, if_pos hxS, abs_one] at h1
      linarith [show (1 : ℝ) ≤ r from h1]
    have hIoo_m : Set.Ioo a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
      borelR_subset_lebesgue1D fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioo)
    have hle0 : lam1 (Set.Ioo a b) ≤ 0 := hN0 ▸ (TINT_PRO_00026_mono_and_sdiff lam1 hIoo_m hNm hIoo_sub).2.1
    exact not_lt.mpr hle0 (lebesgue1D_Ioo_pos hab)
  exact le_antisymm hle1 hge1

/-- `TINT-CEX-00021` (Parte 1): `H ∈ ℒ^∞(ℝ, λ₁)`, `‖τ_h H - H‖_∞ = 1` para todo `h ≠ 0`,
y `‖H - g‖_∞ ≥ 1/2` para toda función continua `g : ℝ → ℝ`. -/
theorem TINT_CEX_00021_LInf_translation_and_continuous_failure :
    let lam1 := TINT_DEF_00022_lebesgueMeasure1D
    let H := TINT_CEX_00021_heavisideStep
    TINT_DEF_00034_InLp lam1 .infty (ofRealFun H) ∧
    (∀ h : ℝ, h ≠ 0 →
      (TINT_DEF_00034_lpNorm lam1 .infty
        (ofRealFun (fun x => H (x - h) - H x))).toReal = 1) ∧
    (∀ g : ℝ → ℝ, Continuous g →
      ofReal (1 / 2) ≤ TINT_DEF_00034_lpNorm lam1 .infty (ofRealFun (fun x => H x - g x))) := by
  intro lam1 H
  have hIci_m : ∀ t : ℝ, Set.Ici t ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun t =>
    borelR_subset_lebesgue1D (by
      have hco : (Set.Ici t)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets := by
        rw [Set.compl_Ici]; exact fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Iio)
      simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
  have hH_eq : H = TINT_DEF_00024_indicator (Set.Ici 0) := by
    funext x; dsimp only [H, TINT_CEX_00021_heavisideStep, TINT_DEF_00024_indicator]; rfl
  have hH_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D H := by
    rw [hH_eq]; exact realMeasurable_indicator (hIci_m 0)
  have hH_lp : TINT_DEF_00034_InLp lam1 .infty (ofRealFun H) :=
    ⟨hH_m, lt_of_le_of_lt (TINT_PRO_00037_essSup_le_of_ae_bound lam1 hH_m zero_le_one
      (ae_of_all lam1 fun x => by
        rw [hH_eq]
        rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
        unfold TINT_DEF_00024_indicator; split_ifs <;> show _ ≤ (1 : ℝ) <;> norm_num)) trivial⟩
  refine ⟨hH_lp, ?_, ?_⟩
  · intro h hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : (fun x => |H (x - h) - H x|) = TINT_DEF_00024_indicator (Set.Ico h 0) := by
        funext x; dsimp only [H, TINT_CEX_00021_heavisideStep, TINT_DEF_00024_indicator]
        by_cases h1 : h ≤ x
        · by_cases h2 : x < 0
          · rw [if_pos (by linarith), if_neg (not_le.mpr h2), if_pos ⟨h1, h2⟩]; norm_num
          · rw [if_pos (by linarith), if_pos (not_lt.mp h2), if_neg (fun hm => h2 hm.2)]; norm_num
        · rw [if_neg (by linarith), if_neg (by linarith), if_neg (fun hm => h1 hm.1)]; norm_num
      have hIco_m : Set.Ico h 0 ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
        have : Set.Ico h 0 = Set.Ici h ∩ (Set.Ici 0)ᶜ := by ext x; simp
        rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.inter_mem (hIci_m h)
          (TINT_DEF_00022_lebesgueSigma1D.compl_mem (hIci_m 0))
      have hnorm : TINT_DEF_00034_essSup lam1 (ofRealFun (fun x => H (x - h) - H x)) =
          TINT_DEF_00034_essSup lam1 (ofRealFun (TINT_DEF_00024_indicator (Set.Ico h 0))) := by
        dsimp only [TINT_DEF_00034_essSup]; congr 1; ext M
        refine exists_congr fun hM0 => exists_congr fun hm => and_congr_right fun _ => ?_
        have hs : { x | finite hM0 hm < extAbs (ofRealFun (fun x => H (x - h) - H x) x) } =
            { x | finite hM0 hm < extAbs (ofRealFun (TINT_DEF_00024_indicator (Set.Ico h 0)) x) } := by
          ext x; simp only [Set.mem_setOf_eq]
          rw [ofRealFun, ofRealFun, extAbs_fin, extAbs_fin, congrFun heq x,
            abs_of_nonneg (indicator_nonneg _ x)]
        rw [hs]
      change (TINT_DEF_00034_essSup lam1 _).toReal = 1
      rw [hnorm, essSup_indicator_interval_eq_one hlt hIco_m Set.Ioo_subset_Ico_self]; rfl
    · have heq : (fun x => |H (x - h) - H x|) = TINT_DEF_00024_indicator (Set.Ico 0 h) := by
        funext x; dsimp only [H, TINT_CEX_00021_heavisideStep, TINT_DEF_00024_indicator]
        by_cases h1 : 0 ≤ x
        · by_cases h2 : x < h
          · rw [if_neg (by linarith), if_pos h1, if_pos ⟨h1, h2⟩]; norm_num
          · rw [if_pos (by linarith), if_pos h1, if_neg (fun hm => h2 hm.2)]; norm_num
        · rw [if_neg (by linarith), if_neg h1, if_neg (fun hm => h1 hm.1)]; norm_num
      have hIco_m : Set.Ico 0 h ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
        have : Set.Ico 0 h = Set.Ici 0 ∩ (Set.Ici h)ᶜ := by ext x; simp
        rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.inter_mem (hIci_m 0)
          (TINT_DEF_00022_lebesgueSigma1D.compl_mem (hIci_m h))
      have hnorm : TINT_DEF_00034_essSup lam1 (ofRealFun (fun x => H (x - h) - H x)) =
          TINT_DEF_00034_essSup lam1 (ofRealFun (TINT_DEF_00024_indicator (Set.Ico 0 h))) := by
        dsimp only [TINT_DEF_00034_essSup]; congr 1; ext M
        refine exists_congr fun hM0 => exists_congr fun hm => and_congr_right fun _ => ?_
        have hs : { x | finite hM0 hm < extAbs (ofRealFun (fun x => H (x - h) - H x) x) } =
            { x | finite hM0 hm < extAbs (ofRealFun (TINT_DEF_00024_indicator (Set.Ico 0 h)) x) } := by
          ext x; simp only [Set.mem_setOf_eq]
          rw [ofRealFun, ofRealFun, extAbs_fin, extAbs_fin, congrFun heq x,
            abs_of_nonneg (indicator_nonneg _ x)]
        rw [hs]
      change (TINT_DEF_00034_essSup lam1 _).toReal = 1
      rw [hnorm, essSup_indicator_interval_eq_one hgt hIco_m Set.Ioo_subset_Ico_self]; rfl
  · intro g hg
    by_cases hfin : TINT_DEF_00034_lpNorm lam1 .infty (ofRealFun (fun x => H x - g x)) < posInf
    · obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
      rw [hreq, ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      show (1 / 2 : ℝ) ≤ r
      by_contra hlt_half
      push Not at hlt_half
      let M := (r + 1 / 2) / 2
      have hM_gt : r < M := by dsimp only [M]; linarith
      have hM_lt : M < 1 / 2 := by dsimp only [M]; linarith
      let η := 1 / 2 - M
      have hη : 0 < η := by dsimp only [η]; linarith
      obtain ⟨δ, hδ, hδspec⟩ := Metric.continuousAt_iff.mp hg.continuousAt η hη
      have hgm : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D g :=
        realMeasurable_of_continuous1D_c8 hg
      have hae := TINT_PRO_00037_essSup_ae_bound lam1 (realMeasurable_sub hH_m hgm) hfin
      obtain ⟨N, hNm, hN0, hNle⟩ := hae
      have hcontra : ∀ (a b : ℝ), a < b → (∀ x ∈ Set.Ioo a b, M < |H x - g x|) → False := by
        intro a b hab hgt_M
        have hsub : Set.Ioo a b ⊆ N := fun x hx => by
          by_contra hxN
          have h1 := hNle x hxN
          have h1' : extAbs (.finite (H x - g x)) ≤
              TINT_DEF_00034_lpNorm lam1 .infty (ofRealFun (fun x => H x - g x)) := h1
          rw [hreq, extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at h1'
          linarith [show |H x - g x| ≤ r from h1', hgt_M x hx]
        have hIoo_m : Set.Ioo a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
          borelR_subset_lebesgue1D fun _ hM' => hM' (Set.mem_setOf_eq.mpr isOpen_Ioo)
        exact not_lt.mpr (hN0 ▸ (TINT_PRO_00026_mono_and_sdiff lam1 hIoo_m hNm hsub).2.1) (lebesgue1D_Ioo_pos hab)
      by_cases hg0 : g 0 ≤ 1 / 2
      · exact hcontra 0 δ hδ fun x hx => by
          have hd := hδspec (show dist x 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2)
          rw [Real.dist_eq, abs_lt] at hd
          have hHx : H x = 1 := if_pos (le_of_lt hx.1)
          rw [hHx]; exact lt_of_lt_of_le (by dsimp only [η] at hd; linarith) (le_abs_self _)
      · exact hcontra (-δ) 0 (by linarith) fun x hx => by
          have hd := hδspec (show dist x 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_neg hx.2]; linarith [hx.1])
          rw [Real.dist_eq, abs_lt] at hd
          have hHx : H x = 0 := if_neg (not_le.mpr hx.2)
          rw [hHx, zero_sub, abs_neg]
          exact lt_of_lt_of_le (by dsimp only [η] at hd; linarith) (le_abs_self _)
    · cases hval : TINT_DEF_00034_lpNorm lam1 .infty (ofRealFun (fun x => H x - g x)) with
      | finite r hr => exact absurd (by rw [hval]; trivial) hfin
      | posInf => trivial

/-- `TINT-CEX-00021` (Parte 2): Familia `{[1_{[0, t]}] : t ∈ (0, 1)}` a distancia mutua `1`
y no separabilidad de `L^∞(ℝ, λ₁)` (vía intervalos encajados de Cantor sin elección plena). -/
theorem TINT_CEX_00021_LInf_not_separable :
    let lam1 := TINT_DEF_00022_lebesgueMeasure1D
    (∀ s t : ℝ, 0 < s → s < t → t < 1 →
      (TINT_DEF_00034_lpNorm lam1 .infty
        (ofRealFun (fun x =>
          TINT_DEF_00024_indicator (Set.Icc 0 t) x -
          TINT_DEF_00024_indicator (Set.Icc 0 s) x))).toReal = 1) ∧
    ¬ TINT_DEF_00036_IsSeparableNormedSpace
      (TINT_PRO_00038_lpQuot_normedSpace lam1 .infty) := by
  intro lam1
  have hIcc_m : ∀ t : ℝ, Set.Icc 0 t ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun t =>
    borelR_subset_lebesgue1D (by
      have hco : (Set.Icc (0 : ℝ) t)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
        fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
      simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
  have hdist1 : ∀ s t : ℝ, 0 < s → s < t → t < 1 →
      (TINT_DEF_00034_lpNorm lam1 .infty
        (ofRealFun (fun x =>
          TINT_DEF_00024_indicator (Set.Icc 0 t) x -
          TINT_DEF_00024_indicator (Set.Icc 0 s) x))).toReal = 1 := by
    intro s t hs hst ht
    have heq : (fun x => TINT_DEF_00024_indicator (Set.Icc 0 t) x -
        TINT_DEF_00024_indicator (Set.Icc 0 s) x) = TINT_DEF_00024_indicator (Set.Ioc s t) := by
      funext x; unfold TINT_DEF_00024_indicator
      by_cases h1 : x ∈ Set.Icc 0 s
      · have h2 : x ∈ Set.Icc 0 t := ⟨h1.1, le_trans h1.2 (le_of_lt hst)⟩
        have h3 : x ∉ Set.Ioc s t := fun hm => not_lt.mpr h1.2 hm.1
        rw [if_pos h2, if_pos h1, if_neg h3, sub_self]
      · by_cases h2 : x ∈ Set.Icc 0 t
        · have hgt : s < x := by by_contra hle; exact h1 ⟨h2.1, not_lt.mp hle⟩
          rw [if_pos h2, if_neg h1, if_pos ⟨hgt, h2.2⟩, sub_zero]
        · have h3 : x ∉ Set.Ioc s t := fun hm => h2 ⟨le_trans (le_of_lt hs) (le_of_lt hm.1), hm.2⟩
          rw [if_neg h2, if_neg h1, if_neg h3, sub_self]
    rw [heq]
    have hsm : Set.Ioc s t ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
      have : Set.Ioc s t = Set.Icc 0 t \ Set.Icc 0 s := by
        ext x; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨by linarith, h2⟩, fun h => by linarith [h.2]⟩,
          fun ⟨⟨h1, h2⟩, hnot⟩ => ⟨by by_contra hle; exact hnot ⟨h1, not_lt.mp hle⟩, h2⟩⟩
      rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.sdiff_mem (hIcc_m t) (hIcc_m s)
    change (TINT_DEF_00034_essSup lam1 (ofRealFun (TINT_DEF_00024_indicator (Set.Ioc s t)))).toReal = 1
    rw [essSup_indicator_interval_eq_one hst hsm Set.Ioo_subset_Ioc_self]; rfl
  refine ⟨hdist1, ?_⟩
  rintro ⟨D, hDcnt, hDdense⟩
  have hind_lp : ∀ t : ℝ, TINT_DEF_00034_InLp lam1 .infty (ofRealFun (TINT_DEF_00024_indicator (Set.Icc 0 t))) :=
    fun t => ⟨realMeasurable_indicator (hIcc_m t), lt_of_le_of_lt
      (TINT_PRO_00037_essSup_le_of_ae_bound lam1 (realMeasurable_indicator (hIcc_m t)) zero_le_one
        (ae_of_all lam1 fun x => by
          rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
          unfold TINT_DEF_00024_indicator; split_ifs <;> show _ ≤ (1 : ℝ) <;> norm_num)) trivial⟩
  let N := TINT_PRO_00038_lpQuot_normedSpace lam1 .infty
  let F : ℝ → TINT_DEF_00035_LpQuotient lam1 .infty := fun t =>
    Quotient.mk (lpSetoid lam1 .infty) ⟨ofRealFun (TINT_DEF_00024_indicator (Set.Icc 0 t)), hind_lp t⟩
  have hDne : D.Nonempty := by
    obtain ⟨G, hG, _⟩ := hDdense (F (1 / 2)) (1 / 2) (by norm_num)
    exact ⟨G, hG⟩
  obtain ⟨enum, henum⟩ := hDcnt.exists_eq_range hDne
  have hex_k : ∀ t : ℝ, ∃ k : ℕ, N.norm (N.add (F t) (N.neg (enum k))) < 1 / 2 := fun t => by
    obtain ⟨G, hG, hd⟩ := hDdense (F t) (1 / 2) (by norm_num)
    rw [henum] at hG
    obtain ⟨k, rfl⟩ := hG
    exact ⟨k, hd⟩
  let ψ : ℝ → ℕ := fun t => @Nat.find _ (Classical.decPred _) (hex_k t)
  have hψ_inj : Set.InjOn ψ (Set.Ioo (0 : ℝ) 1) := by
    intro s hs t ht heq
    by_contra hne
    have hds := @Nat.find_spec _ (Classical.decPred _) (hex_k s)
    have hdt := @Nat.find_spec _ (Classical.decPred _) (hex_k t)
    change N.norm (N.add (F s) (N.neg (enum (ψ s)))) < 1 / 2 at hds
    change N.norm (N.add (F t) (N.neg (enum (ψ t)))) < 1 / 2 at hdt
    rw [← heq] at hdt
    have htri : N.norm (N.add (F s) (N.neg (F t))) < 1 := by
      have hdecomp : N.add (F s) (N.neg (F t)) =
          N.add (N.add (F s) (N.neg (enum (ψ s)))) (N.add (enum (ψ s)) (N.neg (F t))) := by
        rw [N.add_assoc, ← N.add_assoc (N.neg _) _ _, N.neg_add_cancel, N.zero_add]
      have hsym : N.norm (N.add (enum (ψ s)) (N.neg (F t))) = N.norm (N.add (F t) (N.neg (enum (ψ s)))) :=
        normed_norm_sub_comm_c8 N _ _
      have := N.norm_add_le (N.add (F s) (N.neg (enum (ψ s)))) (N.add (enum (ψ s)) (N.neg (F t)))
      rw [← hdecomp, hsym] at this
      linarith
    rcases lt_or_gt_of_ne hne with hst | hts
    · have h1 := hdist1 s t hs.1 hst ht.2
      have hnorm_eq := lpQuot_sub_norm_eq lam1 .infty (TINT_DEF_00024_indicator (Set.Icc 0 s))
        (TINT_DEF_00024_indicator (Set.Icc 0 t)) (hind_lp s) (hind_lp t)
      have hsym_abs : (TINT_DEF_00034_lpNorm lam1 .infty (ofRealFun (fun x =>
          TINT_DEF_00024_indicator (Set.Icc 0 s) x - TINT_DEF_00024_indicator (Set.Icc 0 t) x))).toReal =
          (TINT_DEF_00034_lpNorm lam1 .infty (ofRealFun (fun x =>
          TINT_DEF_00024_indicator (Set.Icc 0 t) x - TINT_DEF_00024_indicator (Set.Icc 0 s) x))).toReal := by
        rw [← lpQuot_sub_norm_eq lam1 .infty _ _ (hind_lp s) (hind_lp t),
          ← lpQuot_sub_norm_eq lam1 .infty _ _ (hind_lp t) (hind_lp s),
          normed_norm_sub_comm_c8]
      rw [hnorm_eq, hsym_abs, h1] at htri; linarith
    · have h1 := hdist1 t s ht.1 hts hs.2
      have hnorm_eq := lpQuot_sub_norm_eq lam1 .infty (TINT_DEF_00024_indicator (Set.Icc 0 s))
        (TINT_DEF_00024_indicator (Set.Icc 0 t)) (hind_lp s) (hind_lp t)
      rw [hnorm_eq, h1] at htri; linarith
  -- Enumeración explícita de una sucesión `xseq` que cubre `(0, 1)` vía `ψ` inyectiva
  classical
  let xseq : ℕ → ℝ := fun k =>
    if h : ∃ t ∈ Set.Ioo (0 : ℝ) 1, ψ t = k then Classical.choose h else 1 / 2
  have hcover : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ k : ℕ, xseq k = t := by
    intro t ht
    refine ⟨ψ t, ?_⟩
    dsimp only [xseq]
    have hex : ∃ s ∈ Set.Ioo (0 : ℝ) 1, ψ s = ψ t := ⟨t, ht, rfl⟩
    rw [dif_pos hex]
    obtain ⟨hs, hψs⟩ := Classical.choose_spec hex
    exact hψ_inj hs ht hψs
  -- Intervalos encajados de Cantor `[a k, b k] ⊆ [1/4, 3/4]` evitando `xseq (k - 1)`
  let step : ℝ × ℝ → ℕ → ℝ × ℝ := fun ⟨a, b⟩ k =>
    let third := (b - a) / 3
    if xseq k ≤ a + third then (a + 2 * third, b) else (a, a + third)
  let seq : ℕ → ℝ × ℝ := Nat.rec (1 / 4, 3 / 4) (fun k prev => step prev k)
  let a : ℕ → ℝ := fun k => (seq k).1
  let b : ℕ → ℝ := fun k => (seq k).2
  have hlen : ∀ k : ℕ, b k - a k = (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ k := by
    intro k; induction k with
    | zero => dsimp only [a, b, seq]; norm_num
    | succ k ih =>
      dsimp only [a, b, seq, step]
      split_ifs <;> · rw [pow_succ]; linarith
  have hnest : ∀ k : ℕ, a k ≤ a (k + 1) ∧ b (k + 1) ≤ b k := by
    intro k
    have hpos : 0 < b k - a k := by rw [hlen k]; positivity
    dsimp only [a, b, seq, step]
    split_ifs <;> constructor <;> linarith
  have havoid : ∀ k : ℕ, xseq k < a (k + 1) ∨ b (k + 1) < xseq k := by
    intro k
    have hpos : 0 < b k - a k := by rw [hlen k]; positivity
    dsimp only [a, b, seq, step]
    split_ifs with h
    · left; linarith
    · right; linarith
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k => (hnest k).1
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun k => (hnest k).2
  have ha_le_b : ∀ k : ℕ, a k ≤ b k := fun k => by
    have : 0 ≤ b k - a k := by rw [hlen k]; positivity
    linarith
  have ha_bdd : BddAbove (Set.range a) := ⟨3 / 4, by
    rintro _ ⟨k, rfl⟩
    exact le_trans (ha_le_b k) (by simpa [a, b, seq] using hb_anti (Nat.zero_le k))⟩
  have hb_bdd : BddBelow (Set.range b) := ⟨1 / 4, by
    rintro _ ⟨k, rfl⟩
    exact le_trans (by simpa [a, b, seq] using ha_mono (Nat.zero_le k)) (ha_le_b k)⟩
  let c : ℝ := iSup a
  have hc_ge : ∀ k : ℕ, a k ≤ c := fun k => le_ciSup ha_bdd k
  have hc_le : ∀ k : ℕ, c ≤ b k := fun k => by
    refine ciSup_le fun j => ?_
    rcases le_total j k with hjk | hkj
    · exact le_trans (ha_mono hjk) (ha_le_b k)
    · exact le_trans (ha_le_b j) (hb_anti hkj)
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : (1 / 4 : ℝ) ≤ c := by simpa [a, seq] using hc_ge 0
    have h2 : c ≤ (3 / 4 : ℝ) := by simpa [b, seq] using hc_le 0
    exact ⟨by linarith, by linarith⟩
  obtain ⟨k₀, hk₀⟩ := hcover c hc_mem
  have hbad := havoid k₀
  rw [hk₀] at hbad
  rcases hbad with hlt | hgt
  · linarith [hc_ge (k₀ + 1)]
  · linarith [hc_le (k₀ + 1)]

end TratadoIntegracion.Chapter8.DensitySeparability
