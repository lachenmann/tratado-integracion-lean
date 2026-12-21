import TratadoIntegracion.Chapter2.FTC
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter6.RiemannComparisonVolterra
import TratadoIntegracion.Chapter7.ProductMeasure
import TratadoIntegracion.Chapter7.FubiniTonelli
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter8.DensitySeparability
import TratadoIntegracion.Chapter9.VitaliCovering
import TratadoIntegracion.Chapter9.HardyLittlewoodMaximal

/-!
# Capítulo 9, Sección 9.4 — Teorema de diferenciación de Lebesgue, puntos de Lebesgue
  y familias regularmente encogibles

Certificación en nivel `lean-structural` sobre `ℝ` de los cuatro resultados de §9.4 de
`TINT-C09 v1.0.0` (100 % libre de elección plena y de elección dependiente, sin importar el
conjunto no medible del Capítulo 5 ni atajos externos):

- `TINT-DEF-00041` (`choice-use: none`): Puntos de Lebesgue y familias (continuas y
  secuenciales) que se encogen regularmente.
- `TINT-THM-00051` (`choice-use: AC_omega`): Teorema de diferenciación de Lebesgue (1904, 1910).
- `TINT-COR-00017` (`choice-use: AC_omega`): Diferenciación a lo largo de familias regularmente
  encogibles y diferenciabilidad c.t.p. de la integral indefinida de Lebesgue.
- `TINT-CEX-00025` (`choice-use: AC_omega`): Fracaso del límite sobre rectángulos excéntricos
  en `ℝ²` en un punto de Lebesgue genuino.
-/

namespace TratadoIntegracion.Chapter9.LebesgueDifferentiation

open Function
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.FTC
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter6.RiemannComparisonVolterra
open TratadoIntegracion.Chapter7.ProductMeasure
open TratadoIntegracion.Chapter7.FubiniTonelli
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter8.DensitySeparability
open TratadoIntegracion.Chapter9.VitaliCovering
open TratadoIntegracion.Chapter9.HardyLittlewoodMaximal

/-! ### Auxiliares locales sobre `NNExtReal`, `ExtReal` y `λ_n` -/

private theorem ofReal_zero_eq : ofReal 0 = 0 := by
  rw [ofReal_of_nonneg le_rfl]; rfl

private theorem ofReal_of_nonneg' {r : ℝ} (hr : 0 ≤ r) :
    ofReal r = TINT_DEF_00015_NNExtReal.finite r hr :=
  ofReal_of_nonneg hr

private theorem ofReal_mul_nn' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal a * ofReal b = ofReal (a * b) := by
  rw [ofReal_of_nonneg' ha, ofReal_of_nonneg' hb, ofReal_of_nonneg' (mul_nonneg ha hb)]
  rfl

private theorem ofReal_add_nn' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal a + ofReal b = ofReal (a + b) := by
  rw [ofReal_of_nonneg' ha, ofReal_of_nonneg' hb, ofReal_of_nonneg' (add_nonneg ha hb)]
  rfl

private theorem ofReal_mono_nn' {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ofReal a ≤ ofReal b := by
  rw [ofReal_of_nonneg' ha, ofReal_of_nonneg' (le_trans ha hab)]
  exact hab

private theorem nn_mul_assoc' (a b c : TINT_DEF_00015_NNExtReal) :
    a * b * c = a * (b * c) :=
  TINT_DEF_00015_NNExtReal.mul_assoc' a b c

private theorem nn_mul_mono_right' {a b c : TINT_DEF_00015_NNExtReal} (h : b ≤ c) :
    a * b ≤ a * c :=
  mul_le_mul' le_rfl h

private theorem nn_add_le_add' {a b c d : TINT_DEF_00015_NNExtReal}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  add_le_add' h1 h2

private theorem nn_mul_add_le' (a b c : TINT_DEF_00015_NNExtReal) :
    a * (b + c) ≤ a * b + a * c :=
  le_of_eq (TINT_DEF_00015_NNExtReal.left_distrib' a b c)

private theorem euclidDist_comm' {n : ℕ} (x y : Fin n → ℝ) :
    TINT_DEF_00039_euclidDist x y = TINT_DEF_00039_euclidDist y x := by
  unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring

private theorem euclidDist_triangle' {n : ℕ} (x y z : Fin n → ℝ) :
    TINT_DEF_00039_euclidDist x z ≤
      TINT_DEF_00039_euclidDist x y + TINT_DEF_00039_euclidDist y z := by
  have h := (TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := n)).2.2.2.1
    (fun i => x i - y i) (fun i => y i - z i)
  have heq : (fun i => (x i - y i) + (y i - z i)) = fun i => x i - z i := by
    funext i; ring
  rw [heq] at h; exact h

private theorem euclidDist_zero_eq_norm {n : ℕ} (x : Fin n → ℝ) :
    TINT_DEF_00039_euclidDist x 0 = TINT_DEF_00039_euclidNorm x := by
  unfold TINT_DEF_00039_euclidDist; congr 1; funext i; simp

private theorem nnIntegral_zero_ld {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    TINT_DEF_00026_nnIntegral μ (fun _ => 0) = 0 :=
  ((TINT_PRO_00032_zero_and_finite_ae μ (nnMeasurable_const M 0)).1).mpr
    ⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩

private theorem nnIntegral_nnIndicator_ld {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A : Set X} (hA : A ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator A) = μ A := by
  classical
  have hmeas_ind : TINT_DEF_00023_RealMeasurable M (fun x => if x ∈ A then (1 : ℝ) else 0) := by
    intro a
    by_cases h0 : a < 0
    · have : { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (if x ∈ A then (1 : ℝ) else 0) } = Set.univ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        by_cases hx : x ∈ A
        · simp only [if_pos hx]; show a < 1; exact lt_trans h0 zero_lt_one
        · simp only [if_neg hx]; exact h0
      rw [this]; exact M.univ_mem
    · by_cases h1 : a < 1
      · have : { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (if x ∈ A then (1 : ℝ) else 0) } = A := by
          ext x; simp only [Set.mem_setOf_eq]
          by_cases hx : x ∈ A
          · simp only [if_pos hx]; exact ⟨fun _ => hx, fun _ => h1⟩
          · simp only [if_neg hx]; exact ⟨fun h => (not_lt_of_ge (le_of_not_gt h0) h).elim, fun h => (hx h).elim⟩
        rw [this]; exact hA
      · have : { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (if x ∈ A then (1 : ℝ) else 0) } = ∅ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          by_cases hx : x ∈ A
          · simp only [if_pos hx]; exact not_lt_of_ge (le_of_not_gt h1)
          · simp only [if_neg hx]; exact not_lt_of_ge (by linarith [le_of_not_gt h0, le_of_not_gt h1] : (0 : ℝ) ≤ a)
        rw [this]; exact M.empty_mem
  let s : TINT_DEF_00024_SimpleNNFun M := {
    toFun := fun x => if x ∈ A then 1 else 0
    nonneg := fun x => by by_cases hx : x ∈ A <;> simp [hx]
    measurable := hmeas_ind
    finite_range := (({0, 1} : Set ℝ).toFinite).subset fun y ⟨x, hx⟩ => by
      subst hx; by_cases h : x ∈ A <;> simp [h]
  }
  have hs_eq : s.toNNFun = TINT_DEF_00024_nnIndicator A := funext fun x => by
    unfold TINT_DEF_00024_SimpleNNFun.toNNFun TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ A <;> simp [s, hx] <;> rfl
  rw [← hs_eq, TINT_PRO_00032_consistent_simple μ s]
  unfold TINT_DEF_00025_simpleIntegral
  have hsub : s.canonicalValues ⊆ ({0, 1} : Finset ℝ) := fun c hc => by
    obtain ⟨x, rfl⟩ := s.finite_range.mem_toFinset.mp hc
    by_cases h : x ∈ A <;> simp [s, h]
  have hsum : ∑ c ∈ s.canonicalValues, ofReal c * μ (s.fiber c) =
      ∑ c ∈ ({0, 1} : Finset ℝ), ofReal c * μ (s.fiber c) := by
    refine Finset.sum_subset hsub fun c _ hcnot => ?_
    have hempty : s.fiber c = ∅ := by
      ext x; simp only [TINT_DEF_00024_SimpleNNFun.fiber, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx; exact hcnot (s.finite_range.mem_toFinset.mpr ⟨x, hx⟩)
    rw [hempty, μ.empty, mul_zero]
  rw [hsum, Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1),
      ofReal_of_nonneg le_rfl, ofReal_of_nonneg zero_le_one]
  have hfib1 : s.fiber 1 = A := by
    ext x; simp only [TINT_DEF_00024_SimpleNNFun.fiber, s, Set.mem_setOf_eq]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hfib1]
  have hz : TINT_DEF_00015_NNExtReal.finite 0 le_rfl * μ (s.fiber 0) = 0 := zero_mul _
  rw [hz, zero_add]
  exact one_mul _

private theorem nnIntegralOn_const_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A : Set X} (hA : A ∈ M.sets) {c : ℝ} (hc : 0 ≤ c) :
    TINT_DEF_00026_nnIntegralOn μ A (fun _ => ofReal c) = ofReal c * μ A := by
  unfold TINT_DEF_00026_nnIntegralOn
  rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator A) (fun _ => 0)).2.2.1 c hc,
      nnIntegral_nnIndicator_ld μ hA]

private theorem nnIntegralOn_mono_fun_ld {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (A : Set X) {f g : X → TINT_DEF_00015_NNExtReal}
    (h : ∀ x ∈ A, f x ≤ g x) :
    TINT_DEF_00026_nnIntegralOn μ A f ≤ TINT_DEF_00026_nnIntegralOn μ A g :=
  (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => by
    by_cases hx : x ∈ A
    · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]; exact h x hx
    · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, le_rfl]

private theorem nnMeasurable_nnIndicator_ld {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {A : Set X} (hA : A ∈ M.sets) :
    TINT_DEF_00023_NNMeasurable M (TINT_DEF_00024_nnIndicator A) := fun a => by
  by_cases h1 : a < 0
  · have : { x : X | TINT_DEF_00015_ExtReal.finite a < (TINT_DEF_00024_nnIndicator A x).toExtReal } = Set.univ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, TINT_DEF_00024_nnIndicator]
      by_cases hx : x ∈ A
      · rw [if_pos hx]; change a < 1; linarith
      · rw [if_neg hx]; exact h1
    rw [this]; exact M.univ_mem
  · by_cases h2 : a < 1
    · have : { x : X | TINT_DEF_00015_ExtReal.finite a < (TINT_DEF_00024_nnIndicator A x).toExtReal } = A := by
        ext x; by_cases hx : x ∈ A
        · simp only [Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator, hx, iff_true]; exact h2
        · simp only [Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator, hx, iff_false]
          exact not_lt_of_ge (le_of_not_gt h1)
      rw [this]; exact hA
    · have : { x : X | TINT_DEF_00015_ExtReal.finite a < (TINT_DEF_00024_nnIndicator A x).toExtReal } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, TINT_DEF_00024_nnIndicator]
        by_cases hx : x ∈ A
        · rw [if_pos hx]; change ¬ a < 1; linarith
        · rw [if_neg hx]; exact not_lt_of_ge (le_of_not_gt h1)
      rw [this]; exact M.empty_mem

private theorem extAbs_of_finite (r : ℝ) : extAbs (.finite r) = ofReal |r| :=
  (ofReal_of_nonneg' (abs_nonneg r)).symm

private theorem extAbs_zero_ld : extAbs (.finite 0) = 0 := by
  rw [extAbs_of_finite, abs_zero, ofReal_zero_eq]

private theorem extPosPart_zero_ld : extPosPart (.finite 0) = 0 := by
  unfold extPosPart; exact ofReal_zero_eq

private theorem extNegPart_zero_ld : extNegPart (.finite 0) = 0 := by
  rw [extNegPart_finite, neg_zero, max_self]; exact ofReal_zero_eq


private lemma mulMeasure_one_ld (u : TINT_DEF_00015_ExtReal) :
    TINT_CNV_00002_mulMeasure u (.finite 1) = u := by
  cases u with
  | negInf => dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
  | finite r => dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
  | posInf => dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]

private lemma mulMeasure_zero_ld (u : TINT_DEF_00015_ExtReal) :
    TINT_CNV_00002_mulMeasure u (.finite 0) = .finite 0 := by
  cases u with
  | negInf => exact TINT_CNV_00002_negInf_mul_zero
  | finite r => dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
  | posInf => exact TINT_CNV_00002_posInf_mul_zero

private lemma extSmul_one_ld (u : TINT_DEF_00015_ExtReal) : extSmul 1 u = u := by
  cases u with
  | negInf => dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
  | finite r => dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
  | posInf => dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]

private lemma extSmul_neg_one_finite_ld (r : ℝ) : extSmul (-1) (.finite r) = .finite (-r) := by
  dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp

private lemma extPosPart_le_extAbs (u : TINT_DEF_00015_ExtReal) : extPosPart u ≤ extAbs u := by
  cases u with
  | negInf => simp [extPosPart, extAbs]
  | finite r =>
    rw [extPosPart_finite, extAbs_of_finite]
    exact ofReal_mono_nn' (le_max_right r 0) (max_le (le_abs_self r) (abs_nonneg r))
  | posInf => simp [extPosPart, extAbs]

private lemma extNegPart_le_extAbs (u : TINT_DEF_00015_ExtReal) : extNegPart u ≤ extAbs u := by
  cases u with
  | negInf => simp [extNegPart, extAbs]
  | finite r =>
    rw [extNegPart_finite, extAbs_of_finite]
    exact ofReal_mono_nn' (le_max_right (-r) 0) (max_le (neg_le_abs r) (abs_nonneg r))
  | posInf => simp [extNegPart, extAbs]

private lemma l1Integrable_of_abs_lt {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_ExtReal}
    (hm : TINT_DEF_00023_ExtMeasurable M f)
    (habs : TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f x)) < posInf) :
    TINT_DEF_00028_L1Integrable μ f :=
  ⟨hm,
   lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => extPosPart_le_extAbs (f x)) habs,
   lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => extNegPart_le_extAbs (f x)) habs⟩

private lemma extMeasurable_mul_extIndicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00023_ExtMeasurable M f)
    {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00023_ExtMeasurable M (fun y => TINT_CNV_00002_mulMeasure (f y) (extIndicator E y)) := fun a => by
  by_cases ha : a < 0
  · have heq : { y | TINT_DEF_00015_ExtReal.finite a < TINT_CNV_00002_mulMeasure (f y) (extIndicator E y) } =
        { y | TINT_DEF_00015_ExtReal.finite a < f y } ∪ Eᶜ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
      by_cases hy : y ∈ E
      · have h1 : extIndicator E y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h1, mulMeasure_one_ld]; simp [hy]
      · have h0 : extIndicator E y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h0, mulMeasure_zero_ld]; exact ⟨fun _ => Or.inr hy, fun _ => ha⟩
    rw [heq]; exact M.union_mem (hf a) (M.compl_mem hE)
  · have heq : { y | TINT_DEF_00015_ExtReal.finite a < TINT_CNV_00002_mulMeasure (f y) (extIndicator E y) } =
        { y | TINT_DEF_00015_ExtReal.finite a < f y } ∩ E := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      by_cases hy : y ∈ E
      · have h1 : extIndicator E y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h1, mulMeasure_one_ld]; simp [hy]
      · have h0 : extIndicator E y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h0, mulMeasure_zero_ld]; exact ⟨fun h => (not_lt_of_ge (le_of_not_gt ha) h).elim, fun h => (hy h.2).elim⟩
    rw [heq]; exact M.inter_mem (hf a) hE

private theorem extAbs_eq_realRep_of_ne_inf {x : TINT_DEF_00015_ExtReal}
    (hx : extAbs x < posInf) : x = .finite (extToReal x) := by
  cases x with
  | finite r => rfl
  | posInf => exact (lt_irrefl _ hx).elim
  | negInf => exact (lt_irrefl _ hx).elim

private def extReal_sub_real_abs (v : TINT_DEF_00015_ExtReal) (c : ℝ) :
    TINT_DEF_00015_NNExtReal :=
  extAbs (match v with
    | .finite r => .finite (r - c)
    | .posInf => .posInf
    | .negInf => .negInf)

private theorem extDiffAbs_eq_sub_real {v : TINT_DEF_00015_ExtReal} (c : ℝ)
    (hv : v = .finite (extToReal v)) :
    extReal_sub_real_abs v c = ofReal |extToReal v - c| := by
  rw [hv]; exact extAbs_of_finite (extToReal v - c)

private theorem nnMeasurable_extDiffAbs {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00023_ExtMeasurable M f) (c : ℝ) :
    TINT_DEF_00023_NNMeasurable M (fun y => extReal_sub_real_abs (f y) c) := by
  have hm : TINT_DEF_00023_ExtMeasurable M (fun y => match f y with
      | .finite r => .finite (r - c)
      | .posInf => .posInf
      | .negInf => .negInf) := fun a => by
    have heq : { y | TINT_DEF_00015_ExtReal.finite a < match f y with
        | .finite r => .finite (r - c)
        | .posInf => .posInf
        | .negInf => .negInf } = { y | TINT_DEF_00015_ExtReal.finite (a + c) < f y } := by
      ext y; simp only [Set.mem_setOf_eq]
      cases hfy : f y with
      | finite r => exact ⟨fun h => show a + c < r by linarith [show a < r - c from h],
                           fun h => show a < r - c by linarith [show a + c < r from h]⟩
      | posInf => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | negInf => exact ⟨fun h => False.elim h, fun h => False.elim h⟩
    rw [heq]; exact hf (a + c)
  exact nnMeasurable_extAbs hm

private theorem realMeasurable_of_continuous {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) g := fun a => by
  have hopen : IsOpen { x : Fin n → ℝ | a < g x } := isOpen_Ioi.preimage hg
  have hopenN : TINT_DEF_00018_IsOpenN { x : Fin n → ℝ | a < g x } := fun x hx => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    exact ⟨δ, hδ, fun y hy => hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i; rw [Real.dist_eq]; exact hy i)⟩
  exact TINT_THM_00025_borel_subset_lebesgue n (fun _ hN => hN hopenN)

/-! ### `TINT-DEF-00041` — Puntos de Lebesgue y familias regularmente encogibles -/

/-- `TINT-DEF-00041` (Parte 1): `x ∈ ℝⁿ` es punto de Lebesgue de `f ∈ ℒ¹_loc(ℝⁿ, λ_n)`. -/
def TINT_DEF_00041_IsLebesguePoint {n : ℕ}
    (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) (x : Fin n → ℝ) : Prop :=
  extAbs (f x) < posInf ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < δ →
      TINT_DEF_00040_ballAvgAbs (fun y => match f y with
        | .finite t => .finite (t - extToReal (f x))
        | .posInf => .posInf
        | .negInf => .negInf) x r < ofReal ε

/-- `TINT-DEF-00041` (Parte 2a): Familia continua `(E_r)_{r > 0}` de medibles que se encoge
regularmente hacia `x` con parámetro `γ ∈ (0, 1]`. -/
def TINT_DEF_00041_ShrinksNicely {n : ℕ} (x : Fin n → ℝ) (γ : ℝ)
    (E : ℝ → Set (Fin n → ℝ)) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧
  ∀ r : ℝ, 0 < r →
    E r ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
    E r ⊆ TINT_DEF_00039_euclidBall x r ∧
    ofReal γ * TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00039_euclidBall x r) ≤
      TINT_DEF_00022_lebesgueMeasure n (E r)

/-- `TINT-DEF-00041` (Parte 2b): Sucesión `(E_k)_{k ∈ ℕ}` de medibles que se encoge
regularmente hacia `x` con radios `r_k → 0⁺` y parámetro `γ ∈ (0, 1]`. -/
def TINT_DEF_00041_ShrinksNicelySeq {n : ℕ} (x : Fin n → ℝ) (γ : ℝ)
    (r : ℕ → ℝ) (E : ℕ → Set (Fin n → ℝ)) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧
  (∀ k, 0 < r k) ∧
  (∀ δ > 0, ∃ K : ℕ, ∀ k ≥ K, r k < δ) ∧
  ∀ k,
    E k ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
    E k ⊆ TINT_DEF_00039_euclidBall x (r k) ∧
    ofReal γ * TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00039_euclidBall x (r k)) ≤
      TINT_DEF_00022_lebesgueMeasure n (E k)

/-! ### `TINT-THM-00051` — Teorema de diferenciación de Lebesgue (1904, 1910) -/

/-- Oscilación media superior `T_f(x) = inf_{δ > 0} sup_{0 < r < δ} prom_{B(x, r)} |f̃(y) - f̃(x)|`. -/
private noncomputable def oscLimsup {n : ℕ}
    (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) (x : Fin n → ℝ) :
    TINT_DEF_00015_NNExtReal :=
  let rf := TINT_PRO_00037_realRep f
  TINT_PRO_00023_nnInf
    { u | ∃ δ : ℝ, 0 < δ ∧
      u = TINT_PRO_00023_nnSup { v | ∃ r : ℝ, 0 < r ∧ r < δ ∧
        v = TINT_DEF_00040_ballAvgAbs (fun y => .finite (rf y - rf x)) x r } }

private theorem realMeasurable_sub_local {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → ℝ} (hf : TINT_DEF_00023_RealMeasurable M f)
    (hg : TINT_DEF_00023_RealMeasurable M g) :
    TINT_DEF_00023_RealMeasurable M (fun y => f y - g y) := fun a => by
  have heq : { y | TINT_DEF_00015_ExtReal.finite a < .finite (f y - g y) } =
      ⋃ q : ℚ, ({ y | TINT_DEF_00015_ExtReal.finite (q : ℝ) < .finite (f y) } ∩
                { y | TINT_DEF_00015_ExtReal.finite (a - (q : ℝ)) < .finite (-g y) }) := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      have hlt : a + g y < f y := by change a < f y - g y at h; linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, hq2, by change a - (q : ℝ) < -g y; linarith⟩
    · rintro ⟨q, hq1, hq2⟩
      change a < f y - g y
      change (q : ℝ) < f y at hq1
      change a - (q : ℝ) < -g y at hq2
      linarith
  have hm_neg : TINT_DEF_00023_RealMeasurable M (fun y => -g y) := fun b => by
    have heq_n : { y | TINT_DEF_00015_ExtReal.finite b < .finite (-g y) } =
        { y | TINT_DEF_00015_ExtReal.finite (-b) ≤ .finite (g y) }ᶜ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
      exact ⟨fun h => by change b < -g y at h; change ¬ -b ≤ g y; linarith,
             fun h => by change ¬ -b ≤ g y at h; change b < -g y; linarith⟩
    rw [heq_n]; exact M.compl_mem ((TINT_PRO_00029_ray_equivalences M _).1.mp hg (-b))
  rw [heq]
  obtain ⟨enum, henum⟩ := (Set.countable_univ : (Set.univ : Set ℚ).Countable).exists_eq_range
    ⟨0, Set.mem_univ 0⟩
  have hEq2 : (⋃ q : ℚ, { y | TINT_DEF_00015_ExtReal.finite (q : ℝ) < .finite (f y) } ∩
        { y | TINT_DEF_00015_ExtReal.finite (a - (q : ℝ)) < .finite (-g y) }) =
      ⋃ m : ℕ, { y | TINT_DEF_00015_ExtReal.finite (enum m : ℝ) < .finite (f y) } ∩
        { y | TINT_DEF_00015_ExtReal.finite (a - (enum m : ℝ)) < .finite (-g y) } := by
    ext y; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨q, hq⟩; obtain ⟨m, rfl⟩ := henum ▸ Set.mem_univ q; exact ⟨m, hq⟩
    · rintro ⟨m, hm⟩; exact ⟨enum m, hm⟩
  rw [hEq2]
  exact M.iUnion_mem _ fun m => M.inter_mem (hf (enum m : ℝ)) (hm_neg (a - (enum m : ℝ)))

private theorem ballAvgAbs_sub_le_tri {n : ℕ} (hn : 1 ≤ n)
    (rf g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hrm : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) rf)
    (hgm : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) g) :
    TINT_DEF_00040_ballAvgAbs (fun y => .finite (rf y - rf x)) x r ≤
      TINT_DEF_00040_hlMaximal (fun y => .finite (rf y - g y)) x +
      TINT_DEF_00040_ballAvgAbs (fun y => .finite (g y - g x)) x r +
      ofReal |rf x - g x| := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  have hBm : TINT_DEF_00039_euclidBall x r ∈ (TINT_DEF_00022_lebesgueSigma n).sets := (hb.1 x r).1
  have hωp : 0 < TINT_PRO_00048_omegaN n := hb.2.1.2.2
  have hvol_pos : 0 < TINT_PRO_00048_omegaN n * r ^ n := mul_pos hωp (pow_pos hr n)
  let c := 1 / (TINT_PRO_00048_omegaN n * r ^ n)
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hpt : ∀ y, extAbs (.finite (rf y - rf x)) ≤
      extAbs (.finite (rf y - g y)) + extAbs (.finite (g y - g x)) + ofReal |rf x - g x| := fun y => by
    have htri : |rf y - rf x| ≤ |rf y - g y| + |g y - g x| + |rf x - g x| := by
      have h1 : rf y - rf x = (rf y - g y) + (g y - g x) + (g x - rf x) := by ring
      rw [h1]
      calc |(rf y - g y) + (g y - g x) + (g x - rf x)|
          ≤ |(rf y - g y) + (g y - g x)| + |g x - rf x| := abs_add_le _ _
        _ ≤ |rf y - g y| + |g y - g x| + |g x - rf x| := by linarith [abs_add_le (rf y - g y) (g y - g x)]
        _ = |rf y - g y| + |g y - g x| + |rf x - g x| := by rw [abs_sub_comm (g x) (rf x)]
    rw [extAbs_of_finite, extAbs_of_finite, extAbs_of_finite,
        ofReal_add_nn' (abs_nonneg _) (abs_nonneg _),
        ofReal_add_nn' (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)]
    exact ofReal_mono_nn' (abs_nonneg _) htri
  have hm1 : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
      (fun y => extAbs (.finite (rf y - g y)) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y) := by
    refine nnMeasurable_mul (nnMeasurable_extAbs fun a => ?_) (nnMeasurable_nnIndicator_ld hBm)
    exact realMeasurable_sub_local hrm hgm a
  have hm2 : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
      (fun y => extAbs (.finite (g y - g x)) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y) := by
    refine nnMeasurable_mul (nnMeasurable_extAbs fun a => ?_) (nnMeasurable_nnIndicator_ld hBm)
    have heq : { y | TINT_DEF_00015_ExtReal.finite a < .finite (g y - g x) } =
        { y | TINT_DEF_00015_ExtReal.finite (a + g x) < .finite (g y) } := by
      ext y; simp only [Set.mem_setOf_eq]; show a < g y - g x ↔ a + g x < g y; constructor <;> intro h <;> linarith
    rw [heq]; exact hgm (a + g x)
  have hm3 : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
      (fun y => ofReal |rf x - g x| * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y) :=
    nnMeasurable_mul (nnMeasurable_const _ _) (nnMeasurable_nnIndicator_ld hBm)
  have hint_le : TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r) (fun y => extAbs (.finite (rf y - rf x))) ≤
      TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r) (fun y => extAbs (.finite (rf y - g y))) +
      TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r) (fun y => extAbs (.finite (g y - g x))) +
      ofReal |rf x - g x| * μ (TINT_DEF_00039_euclidBall x r) := by
    have h1 := (TINT_PRO_00032_mono_homog_null μ
      (fun y => extAbs (.finite (rf y - rf x)) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y)
      (fun y => (extAbs (.finite (rf y - g y)) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y +
                 extAbs (.finite (g y - g x)) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y) +
                 ofReal |rf x - g x| * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y)).1 fun y => by
      by_cases hy : y ∈ TINT_DEF_00039_euclidBall x r
      · simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]; exact hpt y
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, add_zero, le_rfl]
    rw [(TINT_COR_00007_add_and_linear μ (nnMeasurable_add hm1 hm2) hm3).1,
        (TINT_COR_00007_add_and_linear μ hm1 hm2).1] at h1
    have hc3 : TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r) (fun _ => ofReal |rf x - g x|) =
        ofReal |rf x - g x| * μ (TINT_DEF_00039_euclidBall x r) :=
      nnIntegralOn_const_eq μ hBm (abs_nonneg _)
    unfold TINT_DEF_00026_nnIntegralOn at hc3 ⊢
    rwa [hc3] at h1
  unfold TINT_DEF_00040_ballAvgAbs
  rw [if_pos hr, if_pos hr]
  have hmul := nn_mul_mono_right' (a := ofReal c) hint_le
  refine le_trans hmul ?_
  rw [TINT_DEF_00015_NNExtReal.left_distrib', TINT_DEF_00015_NNExtReal.left_distrib']
  have hc_vol : ofReal c * (ofReal |rf x - g x| * μ (TINT_DEF_00039_euclidBall x r)) = ofReal |rf x - g x| := by
    rw [hb.2.2.1 x r hr, ← nn_mul_assoc',
        show ofReal c * ofReal |rf x - g x| = ofReal |rf x - g x| * ofReal c from TINT_DEF_00015_NNExtReal.mul_comm' _ _,
        nn_mul_assoc', ofReal_mul_nn' hc_nn (le_of_lt hvol_pos),
        show c * (TINT_PRO_00048_omegaN n * r ^ n) = 1 by dsimp only [c]; field_simp [ne_of_gt hvol_pos],
        ofReal_of_nonneg' zero_le_one]
    exact mul_one _
  rw [hc_vol]
  exact nn_add_le_add' (nn_add_le_add'
    (le_nnSup (A := { v | ∃ r' : ℝ, 0 < r' ∧ v = TINT_DEF_00040_ballAvgAbs (fun y => .finite (rf y - g y)) x r' })
      ⟨r, hr, by unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr]⟩)
    le_rfl) le_rfl

private theorem realRep_measurable_of_ext {n : ℕ}
    {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma n) f) :
    TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) (TINT_PRO_00037_realRep f) := fun a => by
  have hInfP : { y : Fin n → ℝ | f y = .posInf } ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
    have heq : { y : Fin n → ℝ | f y = .posInf } =
        (⋃ m : ℕ, { y | TINT_DEF_00015_ExtReal.finite (m : ℝ) < f y }ᶜ)ᶜ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_not]
      cases f y with
      | posInf => exact ⟨fun _ _ => trivial, fun _ => rfl⟩
      | negInf => exact ⟨fun h => (nomatch h), fun h => (nomatch h 0)⟩
      | finite t =>
        refine ⟨fun h => (nomatch h), fun h => ?_⟩
        obtain ⟨m, hm⟩ := exists_nat_gt t
        exact (not_lt_of_ge (le_of_lt hm) (h m)).elim
    rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).compl_mem
      ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun m => (TINT_DEF_00022_lebesgueSigma n).compl_mem (hf m))
  have hInfN : { y : Fin n → ℝ | f y = .negInf } ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
    have heq : { y : Fin n → ℝ | f y = .negInf } =
        (⋃ m : ℕ, { y | TINT_DEF_00015_ExtReal.finite (-(m : ℝ)) < f y })ᶜ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases f y with
      | negInf => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
      | posInf => exact ⟨fun h => (nomatch h), fun h => (h 0 trivial).elim⟩
      | finite t =>
        refine ⟨fun h => (nomatch h), fun h => ?_⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (-t)
        exact (h m (by show -(m : ℝ) < t; linarith)).elim
    rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).compl_mem
      ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun m => hf (-(m : ℝ)))
  have hpos : { y | TINT_DEF_00015_ExtReal.finite a < .finite (TINT_PRO_00037_realRep f y) } =
      if a < 0 then { y | TINT_DEF_00015_ExtReal.finite a < f y } ∪ { y | f y = .posInf } ∪ { y | f y = .negInf }
      else { y | TINT_DEF_00015_ExtReal.finite a < f y } \ { y | f y = .posInf } := by
    ext y; split_ifs with ha
    · simp only [Set.mem_setOf_eq, Set.mem_union]
      cases hfy : f y with
      | finite t =>
        simp only [TINT_PRO_00037_realRep, hfy]
        exact ⟨fun h => Or.inl (Or.inl h), fun h => by rcases h with (h | h) | h; exact h; cases h; cases h⟩
      | posInf => simp only [TINT_PRO_00037_realRep, hfy, or_true, true_or, iff_true]; exact ha
      | negInf => simp only [TINT_PRO_00037_realRep, hfy, or_true, iff_true]; exact ha
    · simp only [Set.mem_setOf_eq, Set.mem_sdiff]
      cases hfy : f y with
      | finite t =>
        simp only [TINT_PRO_00037_realRep, hfy]
        exact ⟨fun h => ⟨h, fun hc => nomatch hc⟩, fun h => h.1⟩
      | posInf =>
        simp only [TINT_PRO_00037_realRep, hfy, not_true_eq_false, and_false, iff_false]
        exact not_lt_of_ge (le_of_not_gt ha)
      | negInf =>
        simp only [TINT_PRO_00037_realRep, hfy]
        exact ⟨fun h => (not_lt_of_ge (le_of_not_gt ha) h).elim, fun h => (nomatch h.1)⟩
  rw [hpos]; split_ifs
  · exact (TINT_DEF_00022_lebesgueSigma n).union_mem ((TINT_DEF_00022_lebesgueSigma n).union_mem (hf a) hInfP) hInfN
  · exact (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (hf a) hInfP

private theorem lebesgue_null_of_outer_zero {n : ℕ} {E : Set (Fin n → ℝ)}
    (h0 : TINT_PRO_00027_lebesgueOuter n E = 0) :
    E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧ TINT_DEF_00022_lebesgueMeasure n E = 0 := by
  have hcomp : TINT_DEF_00020_IsComplete (TINT_DEF_00022_lebesgueMeasure n) :=
    (TINT_THM_00025_complete_and_sigmaFinite n).1
  have hmeas : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
    intro A
    have hsplit : A = (A ∩ E) ∪ (A \ E) := by ext x; simp
    refine le_antisymm ?_ ?_
    · calc TINT_PRO_00027_lebesgueOuter n A
          = TINT_PRO_00027_lebesgueOuter n ((A ∩ E) ∪ (A \ E)) := congrArg _ hsplit
        _ ≤ TINT_PRO_00027_lebesgueOuter n (A ∩ E) + TINT_PRO_00027_lebesgueOuter n (A \ E) :=
            (TINT_PRO_00027_lebesgueOuter n).union_le (A ∩ E) (A \ E)
    · have h1 : TINT_PRO_00027_lebesgueOuter n (A ∩ E) = 0 :=
        le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter n).mono Set.inter_subset_right) (le_of_eq h0))
          (TINT_DEF_00015_NNExtReal.zero_le _)
      rw [h1, zero_add]
      exact (TINT_PRO_00027_lebesgueOuter n).mono Set.sdiff_subset
  exact ⟨hmeas, h0⟩

/-- Paso 1 del Teorema 9.4.2: caso global `f ∈ ℒ¹(ℝⁿ, λ_n)`. -/
private theorem lebesgue_diff_global {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00034_InLp (TINT_DEF_00022_lebesgueMeasure n) (.fin 1 le_rfl) f) :
    { x | TINT_DEF_00041_IsLebesguePoint f x } ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
    TINT_DEF_00022_lebesgueMeasure n ({ x | TINT_DEF_00041_IsLebesguePoint f x }ᶜ) = 0 := by
  classical
  let μ := TINT_DEF_00022_lebesgueMeasure n
  let rf := TINT_PRO_00037_realRep f
  have hrf_m := realRep_measurable_of_ext hf.1
  let Z0 : Set (Fin n → ℝ) := { x | extAbs (f x) = posInf }
  have hZ0_meas : Z0 ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
    have heq : Z0 = (⋃ m : ℕ, { x | TINT_DEF_00015_ExtReal.finite (m : ℝ) < (extAbs (f x)).toExtReal }ᶜ)ᶜ := by
      ext x; simp only [Z0, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_not]
      cases extAbs (f x) with
      | posInf => exact ⟨fun _ _ => trivial, fun _ => rfl⟩
      | finite t _ =>
        refine ⟨fun h => (nomatch h), fun h => ?_⟩
        obtain ⟨m, hm⟩ := exists_nat_gt t
        exact (not_lt_of_ge (le_of_lt hm) (h m)).elim
    rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).compl_mem
      ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun m =>
        (TINT_DEF_00022_lebesgueSigma n).compl_mem (nnMeasurable_extAbs hf.1 m))
  have hZ0_zero : μ Z0 = 0 := by
    have hfin : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) < posInf := by
      have h := hf.2; unfold TINT_DEF_00034_lpNorm at h
      simpa [nnPow_one_right, one_div_one] using h
    have hae := (TINT_PRO_00032_zero_and_finite_ae μ (nnMeasurable_extAbs hf.1)).2 hfin
    obtain ⟨E, hEm, hE0, hEc⟩ := hae
    have hsub : Z0 ⊆ E := fun x hx => by
      by_contra hxn
      have hlt := hEc x hxn
      change extAbs (f x) < posInf at hlt
      rw [hx] at hlt; exact lt_irrefl _ hlt
    exact le_antisymm (le_trans ((TINT_PRO_00026_mono_and_sdiff μ hZ0_meas hEm hsub).2.1) (le_of_eq hE0))
      (TINT_DEF_00015_NNExtReal.zero_le _)
  -- Para cada `α > 0`, `λ_n*({T_f > α}) = 0`
  have hnull_alpha : ∀ α : ℝ, 0 < α →
      { x | ofReal α < oscLimsup f x } ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
      μ { x | ofReal α < oscLimsup f x } = 0 := fun α hα => by
    have houter : TINT_PRO_00027_lebesgueOuter n { x | ofReal α < oscLimsup f x } = 0 := by
      refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
      have hle_eps : ∀ ε : ℝ, 0 < ε →
          TINT_PRO_00027_lebesgueOuter n { x | ofReal α < oscLimsup f x } ≤
            ofReal (2 * ((3 : ℝ) ^ n + 1) / α * ε) := fun ε hε => by
        -- Densidad de `C_c(ℝⁿ)` en `L¹(ℝⁿ, λ_n)`
        have hdense := (TINT_THM_00044_Cc_subset_and_dense_Lp hn le_rfl).2
        let F : TINT_DEF_00035_LpQuotient μ (.fin 1 le_rfl) :=
          Quotient.mk (lpSetoid μ (.fin 1 le_rfl)) ⟨f, hf⟩
        obtain ⟨G, ⟨g, hg, rfl⟩, hdist⟩ := hdense F ε hε
        have hg_cont : Continuous g := hg.1
        have hg_m : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) g :=
          realMeasurable_of_continuous hg_cont
        have hdiff_L1 : TINT_DEF_00034_InLp μ (.fin 1 le_rfl) (fun y => .finite (rf y - g y)) := by
          have hg_lp : TINT_DEF_00034_InLp μ (.fin 1 le_rfl) (fun y => .finite (g y)) :=
            (TINT_THM_00044_Cc_subset_and_dense_Lp hn le_rfl).1 g hg
          have hrf_lp : TINT_DEF_00034_InLp μ (.fin 1 le_rfl) (fun y => .finite (rf y)) := by
            refine ⟨hrf_m, ?_⟩
            have hae : TINT_DEF_00027_AlmostEverywhere μ (fun y => extAbs (.finite (rf y)) = extAbs (f y)) :=
              ⟨Z0, hZ0_meas, hZ0_zero, fun y hy => by
                have hlt : extAbs (f y) < posInf := by
                  cases hv : extAbs (f y) with
                  | finite _ _ => trivial
                  | posInf => exact (hy hv).elim
                dsimp only [rf, TINT_PRO_00037_realRep]
                rw [extAbs_eq_realRep_of_ne_inf hlt]; rfl⟩
            unfold TINT_DEF_00034_lpNorm; simp only [nnPow_one_right, one_div_one]
            rw [(TINT_PRO_00032_ae_invariance μ).2 hae]
            have h := hf.2; unfold TINT_DEF_00034_lpNorm at h
            simpa [nnPow_one_right, one_div_one] using h
          have hneg : TINT_DEF_00034_InLp μ (.fin 1 le_rfl) (fun y => .finite (-g y)) := by
            refine ⟨fun a => ?_, ?_⟩
            · have heq : { y | TINT_DEF_00015_ExtReal.finite a < .finite (-g y) } =
                  { y | TINT_DEF_00015_ExtReal.finite (-a) ≤ .finite (g y) }ᶜ := by
                ext y; simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
                show a < -g y ↔ ¬ -a ≤ g y; constructor <;> intro h <;> linarith
              rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).compl_mem
                ((TINT_PRO_00029_ray_equivalences _ _).1.mp hg_m (-a))
            · unfold TINT_DEF_00034_lpNorm; simp only [nnPow_one_right, one_div_one]
              have heq_a : (fun y => extAbs (.finite (-g y))) = fun y => extAbs (.finite (g y)) :=
                funext fun y => by simp only [extAbs, abs_neg]
              rw [heq_a]
              have h := hg_lp.2; unfold TINT_DEF_00034_lpNorm at h
              simpa [nnPow_one_right, one_div_one] using h
          have hadd := (TINT_THM_00042_minkowski μ (.fin 1 le_rfl) hrf_lp hneg).1
          have heq_add : TINT_THM_00042_lpAdd (fun y => .finite (rf y)) (fun y => .finite (-g y)) =
              fun y => .finite (rf y - g y) := funext fun y => by
            dsimp only [TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep]
            congr 1
          rwa [heq_add] at hadd
        have hdiff_norm : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (.finite (rf y - g y))) < ofReal ε := by
          have hae : TINT_DEF_00027_AlmostEverywhere μ (fun y =>
              extAbs (.finite (rf y - g y)) = extAbs (TINT_THM_00042_lpAdd f (fun z => .finite (-g z)) y)) :=
            ⟨Z0, hZ0_meas, hZ0_zero, fun y hy => by
              have hlt : extAbs (f y) < posInf := by
                cases hv : extAbs (f y) with
                | finite _ _ => trivial
                | posInf => exact (hy hv).elim
              dsimp only [TINT_THM_00042_lpAdd, rf, TINT_PRO_00037_realRep]
              congr 2⟩
          rw [(TINT_PRO_00032_ae_invariance μ).2 hae]
          have hd' : TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl)
              (TINT_THM_00042_lpAdd f (fun z => .finite (-g z))) =
              ofReal ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).norm
                ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).add F
                  ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).neg
                    ⟦⟨ofRealFun g, (TINT_THM_00044_Cc_subset_and_dense_Lp hn le_rfl).1 g hg⟩⟧))) := by
            have hfin := (TINT_THM_00042_minkowski μ (.fin 1 le_rfl) hf (by
              have hg_lp := (TINT_THM_00044_Cc_subset_and_dense_Lp hn le_rfl).1 g hg
              exact ⟨fun a => by
                have heq : { y | TINT_DEF_00015_ExtReal.finite a < .finite (-g y) } =
                    { y | TINT_DEF_00015_ExtReal.finite (-a) ≤ .finite (g y) }ᶜ := by
                  ext y; simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
                  show a < -g y ↔ ¬ -a ≤ g y; constructor <;> intro h <;> linarith
                rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).compl_mem
                  ((TINT_PRO_00029_ray_equivalences _ _).1.mp hg_m (-a)), by
                unfold TINT_DEF_00034_lpNorm; simp only [nnPow_one_right, one_div_one]
                have heq_a : (fun y => extAbs (.finite (-g y))) = fun y => extAbs (.finite (g y)) :=
                  funext fun y => by simp only [extAbs, abs_neg]
                rw [heq_a]
                have h := hg_lp.2; unfold TINT_DEF_00034_lpNorm at h
                simp only [nnPow_one_right, one_div_one] at h; exact h⟩)).1.2
            obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
            have hr_eq : r = (TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).norm
                ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).add F
                  ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).neg
                    ⟦⟨ofRealFun g, (TINT_THM_00044_Cc_subset_and_dense_Lp hn le_rfl).1 g hg⟩⟧)) := by
              have hfun : TINT_THM_00042_lpAdd f (fun z => .finite (-g z)) =
                  TINT_THM_00042_lpAdd f (ofRealFun (fun z => (-1) * TINT_PRO_00037_realRep (ofRealFun g) z)) := by
                funext z; dsimp only [TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep, ofRealFun]
                congr 1; simp only [extToReal, neg_one_mul]
              have hn_eq : (TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).norm
                  ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).add F
                    ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).neg
                      ⟦⟨ofRealFun g, (TINT_THM_00044_Cc_subset_and_dense_Lp hn le_rfl).1 g hg⟩⟧)) =
                  (TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl)
                    (TINT_THM_00042_lpAdd f (ofRealFun (fun z => (-1) * TINT_PRO_00037_realRep (ofRealFun g) z)))).toReal := rfl
              rw [hn_eq, ← hfun, hreq]; rfl
            rw [hreq, ← ofReal_of_nonneg' hr0, hr_eq]
          have h1 : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (TINT_THM_00042_lpAdd f (fun z => .finite (-g z)) y)) =
              TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) (TINT_THM_00042_lpAdd f (fun z => .finite (-g z))) := by
            unfold TINT_DEF_00034_lpNorm; simp only [nnPow_one_right, one_div_one]
          rw [h1, hd', ofReal_of_nonneg' (le_of_lt hε)]
          have hlt_real : (TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).norm
              ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).add F
                ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).neg _)) < ε := hdist
          rw [ofReal_of_nonneg' (by
            exact (TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).norm_nonneg _)]
          exact hlt_real
        -- Cota puntual `T_f(x) ≤ M(rf - g)(x) + |rf(x) - g(x)|`
        have hTf_le : ∀ x : Fin n → ℝ,
            oscLimsup f x ≤ TINT_DEF_00040_hlMaximal (fun y => .finite (rf y - g y)) x + ofReal |rf x - g x| := fun x => by
          unfold oscLimsup
          -- Para todo `η > 0`, existe `δ > 0` tal que `sup_{0 < r < δ} prom_{B(x,r)} |g - g(x)| ≤ η`
          have hbound : ∀ η : ℝ, 0 < η →
              TINT_PRO_00023_nnInf
                { u | ∃ δ : ℝ, 0 < δ ∧
                  u = TINT_PRO_00023_nnSup { v | ∃ r : ℝ, 0 < r ∧ r < δ ∧
                    v = TINT_DEF_00040_ballAvgAbs (fun y => .finite (rf y - rf x)) x r } } ≤
              TINT_DEF_00040_hlMaximal (fun y => .finite (rf y - g y)) x + ofReal η + ofReal |rf x - g x| := fun η hη => by
            obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := x)) η hη
            refine le_trans (nnInf_le ⟨δ, hδ, rfl⟩) (nnSup_le ?_)
            rintro _ ⟨r, hr, hrδ, rfl⟩
            have htri := ballAvgAbs_sub_le_tri hn rf g x hr hrf_m hg_m
            have havg_g : TINT_DEF_00040_ballAvgAbs (fun y => .finite (g y - g x)) x r ≤ ofReal η := by
              unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr]
              have hb := TINT_PRO_00048_ball_volume_and_doubling hn
              have hBm := (hb.1 x r).1
              have hvol_pos : 0 < TINT_PRO_00048_omegaN n * r ^ n := mul_pos hb.2.1.2.2 (pow_pos hr n)
              have hle_int := nnIntegralOn_mono_fun_ld μ (TINT_DEF_00039_euclidBall x r)
                (f := fun y => extAbs (.finite (g y - g x))) (g := fun _ => ofReal η) fun y hy => by
                  rw [extAbs_of_finite]
                  have hd_lt : dist y x < δ := by
                    rw [dist_pi_lt_iff hδ]; intro i
                    have hcoord : |y i - x i| ≤ TINT_DEF_00039_euclidDist y x := by
                      unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm
                      rw [← Real.sqrt_sq_eq_abs]
                      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (y j - x j)) (Finset.mem_univ i))
                    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using hcoord) (lt_trans hy hrδ)
                  exact ofReal_mono_nn' (abs_nonneg _) (le_of_lt (by simpa [Real.dist_eq] using hδg hd_lt))
              rw [nnIntegralOn_const_eq μ hBm (le_of_lt hη)] at hle_int
              refine le_trans (nn_mul_mono_right' hle_int) ?_
              rw [hb.2.2.1 x r hr, ← nn_mul_assoc',
                  show ofReal (1 / (TINT_PRO_00048_omegaN n * r ^ n)) * ofReal η =
                    ofReal η * ofReal (1 / (TINT_PRO_00048_omegaN n * r ^ n)) from TINT_DEF_00015_NNExtReal.mul_comm' _ _,
                  nn_mul_assoc', ofReal_mul_nn' (by positivity) (le_of_lt hvol_pos),
                  show 1 / (TINT_PRO_00048_omegaN n * r ^ n) * (TINT_PRO_00048_omegaN n * r ^ n) = 1 from
                    one_div_mul_cancel (ne_of_gt hvol_pos),
                  ofReal_of_nonneg' zero_le_one]
              exact le_of_eq (mul_one _)
            exact le_trans htri (nn_add_le_add' (nn_add_le_add' le_rfl havg_g) le_rfl)
          cases hM : TINT_DEF_00040_hlMaximal (fun y => .finite (rf y - g y)) x with
          | posInf => exact le_of_le_of_eq (by exact trivial) rfl
          | finite m hm =>
            cases hT : TINT_PRO_00023_nnInf _ with
            | posInf =>
              have h := hbound 1 zero_lt_one
              rw [hT, hM, ofReal_of_nonneg' zero_le_one, ofReal_of_nonneg' (abs_nonneg _)] at h
              exact False.elim h
            | finite t ht =>
              rw [ofReal_of_nonneg' (abs_nonneg _)]
              show t ≤ m + |rf x - g x|
              by_contra hlt
              have hgap : 0 < t - (m + |rf x - g x|) := by linarith
              have h := hbound ((t - (m + |rf x - g x|)) / 2) (by linarith)
              rw [hT, hM, ofReal_of_nonneg' (by linarith), ofReal_of_nonneg' (abs_nonneg _)] at h
              linarith [show t ≤ m + (t - (m + |rf x - g x|)) / 2 + |rf x - g x| from h]
        -- Inclusión y cota por maximal débil + Markov
        let A1 := { x | ofReal (α / 2) < TINT_DEF_00040_hlMaximal (fun y => .finite (rf y - g y)) x }
        let A2 := { x | finite (α / 2) (by linarith : 0 ≤ α / 2) ≤ extAbs (.finite (rf x - g x)) }
        have hsub : { x | ofReal α < oscLimsup f x } ⊆ A1 ∪ A2 := fun x hx => by
          have h1 := lt_of_lt_of_le hx (hTf_le x)
          by_contra hn
          have hn1 : x ∉ A1 := fun h => hn (Or.inl h)
          have hn2 : x ∉ A2 := fun h => hn (Or.inr h)
          have hm1 : TINT_DEF_00040_hlMaximal (fun y => .finite (rf y - g y)) x ≤ ofReal (α / 2) :=
            le_of_not_gt hn1
          have hm2 : extAbs (.finite (rf x - g x)) ≤ ofReal (α / 2) := by
            rw [ofReal_of_nonneg' (by linarith : 0 ≤ α / 2)]; exact le_of_lt (lt_of_not_ge hn2)
          have hle : TINT_DEF_00040_hlMaximal (fun y => .finite (rf y - g y)) x + ofReal |rf x - g x| ≤ ofReal α := by
            rw [← extAbs_of_finite]
            refine le_trans (nn_add_le_add' hm1 hm2) ?_
            rw [ofReal_add_nn' (by linarith) (by linarith)]; exact ofReal_mono_nn' (by linarith) (by linarith)
          exact not_lt_of_ge hle h1
        have hweak := TINT_THM_00050_weak_1_1_maximal hn hdiff_L1 (show 0 < α / 2 by linarith)
        have hmarkov := (TINT_PRO_00032_markov μ (nnMeasurable_extAbs hdiff_L1.1) (show 0 < α / 2 by linarith)).2.2
        have hA1_m : A1 ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
          TINT_THM_00025_borel_subset_lebesgue n ((TINT_PRO_00044_maximal_open_superlevel_and_borel hn
            ⟨hdiff_L1.1, fun N => lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => by
              by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)
              · simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one, le_rfl]
              · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, TINT_DEF_00015_NNExtReal.zero_le])
              (lt_trans hdiff_norm (by rw [ofReal_of_nonneg' (le_of_lt hε)]; trivial))⟩).2.2.2.1 (α / 2) |> fun h => by
            convert h using 1; ext x; cases hM : TINT_DEF_00040_hlMaximal (fun y => .finite (rf y - g y)) x with
            | posInf =>
              simp only [A1, Set.mem_setOf_eq, hM, ofReal_of_nonneg' (by linarith : 0 ≤ α / 2),
                TINT_DEF_00015_NNExtReal.toExtReal]
              exact ⟨fun _ => trivial, fun _ => trivial⟩
            | finite r _ =>
              simp only [A1, Set.mem_setOf_eq, hM, ofReal_of_nonneg' (by linarith : 0 ≤ α / 2),
                TINT_DEF_00015_NNExtReal.toExtReal]; rfl)
        have hA2_m : A2 ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
          (TINT_PRO_00032_markov μ (nnMeasurable_extAbs hdiff_L1.1) (show 0 < α / 2 by linarith)).1
        calc TINT_PRO_00027_lebesgueOuter n { x | ofReal α < oscLimsup f x }
            ≤ TINT_PRO_00027_lebesgueOuter n (A1 ∪ A2) := (TINT_PRO_00027_lebesgueOuter n).mono hsub
          _ ≤ μ A1 + μ A2 := (TINT_PRO_00027_lebesgueOuter n).union_le A1 A2
          _ ≤ ofReal ((3 : ℝ) ^ n / (α / 2)) * TINT_DEF_00026_nnIntegral μ (fun y => extAbs (.finite (rf y - g y))) +
              ofReal (1 / (α / 2)) * TINT_DEF_00026_nnIntegral μ (fun y => extAbs (.finite (rf y - g y))) :=
              nn_add_le_add' hweak hmarkov
          _ ≤ ofReal ((3 : ℝ) ^ n / (α / 2)) * ofReal ε + ofReal (1 / (α / 2)) * ofReal ε :=
              nn_add_le_add' (nn_mul_mono_right' (le_of_lt hdiff_norm)) (nn_mul_mono_right' (le_of_lt hdiff_norm))
          _ = ofReal (2 * ((3 : ℝ) ^ n + 1) / α * ε) := by
              rw [ofReal_mul_nn' (by positivity) (le_of_lt hε),
                  ofReal_mul_nn' (by positivity) (le_of_lt hε),
                  ofReal_add_nn' (by positivity) (by positivity)]
              congr 1; field_simp [ne_of_gt hα]
      cases hval : TINT_PRO_00027_lebesgueOuter n { x | ofReal α < oscLimsup f x } with
      | posInf =>
        have h := hle_eps 1 zero_lt_one
        rw [hval, ofReal_of_nonneg' (by positivity)] at h
        exact False.elim h
      | finite t ht =>
        have ht0 : t = 0 := by
          by_contra hne
          have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
          let ε := t * α / (4 * ((3 : ℝ) ^ n + 1))
          have hε : 0 < ε := by dsimp only [ε]; positivity
          have h := hle_eps ε hε
          rw [hval, ofReal_of_nonneg' (by positivity)] at h
          have hrhs : 2 * ((3 : ℝ) ^ n + 1) / α * ε = t / 2 := by
            dsimp only [ε]; field_simp [ne_of_gt hα, show (3 : ℝ) ^ n + 1 ≠ 0 by positivity]; ring
          have hle : t ≤ t / 2 := by rw [← hrhs]; exact h
          linarith
        rw [← ofReal_of_nonneg' ht, ht0, ofReal_zero_eq]
    exact lebesgue_null_of_outer_zero houter
  -- Unión numerable sobre `α = 1/(m+1)` y `Z0`
  have hcomp_eq : { x | TINT_DEF_00041_IsLebesguePoint f x }ᶜ =
      Z0 ∪ ⋃ m : ℕ, { x | ofReal (1 / ((m + 1 : ℕ) : ℝ)) < oscLimsup f x } := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, Z0]
    constructor
    · intro hnot
      by_cases hxZ : extAbs (f x) = posInf
      · exact Or.inl hxZ
      · have hxf : extAbs (f x) < posInf := by
          cases hv : extAbs (f x) with
          | finite _ _ => trivial
          | posInf => exact (hxZ hv).elim
        refine Or.inr ?_
        unfold TINT_DEF_00041_IsLebesguePoint at hnot
        have hnot2 : ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ r : ℝ, 0 < r → r < δ →
              TINT_DEF_00040_ballAvgAbs (fun y => match f y with
                | .finite t => .finite (t - extToReal (f x))
                | .posInf => .posInf
                | .negInf => .negInf) x r < ofReal ε := fun h => hnot ⟨hxf, h⟩
        push Not at hnot2
        obtain ⟨ε, hε, hεbad⟩ := hnot2
        obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
        refine ⟨m, ?_⟩
        have hm_lt : 1 / ((m + 1 : ℕ) : ℝ) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 2 / ε < ((m + 1 : ℕ) : ℝ) := lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
          have := (div_lt_iff₀ hε).mp h1; linarith
        have hge : ofReal ε ≤ oscLimsup f x := by
          unfold oscLimsup
          refine le_nnInf ?_
          rintro _ ⟨δ, hδ, rfl⟩
          obtain ⟨r, hr, hrδ, hrb⟩ := hεbad δ hδ
          refine le_trans ?_ (le_nnSup (A := { v | ∃ r' : ℝ, 0 < r' ∧ r' < δ ∧
            v = TINT_DEF_00040_ballAvgAbs (fun y => .finite (rf y - rf x)) x r' }) ⟨r, hr, hrδ, rfl⟩)
          have hae_eq : TINT_DEF_00040_ballAvgAbs (fun y => .finite (rf y - rf x)) x r =
              TINT_DEF_00040_ballAvgAbs (fun y => match f y with
                | .finite t => .finite (t - extToReal (f x))
                | .posInf => .posInf
                | .negInf => .negInf) x r := by
            unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr, if_pos hr]; congr 1
            unfold TINT_DEF_00026_nnIntegralOn
            refine (TINT_PRO_00032_ae_invariance μ).2 ⟨Z0, hZ0_meas, hZ0_zero, fun y hy => ?_⟩
            have hlt : extAbs (f y) < posInf := by
              cases hv : extAbs (f y) with
              | finite _ _ => trivial
              | posInf => exact (hy hv).elim
            have hfy := extAbs_eq_realRep_of_ne_inf hlt
            dsimp only [rf, TINT_PRO_00037_realRep]; rw [hfy]; dsimp only [extToReal]
          rw [hae_eq]; exact hrb
        exact lt_of_lt_of_le (by
          rw [ofReal_of_nonneg' (by positivity), ofReal_of_nonneg' (le_of_lt hε)]; exact hm_lt) hge
    · intro h hleb
      rcases h with hZ | ⟨m, hm⟩
      · exact (lt_irrefl _ (hZ ▸ hleb.1))
      · have hpos_m : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
        obtain ⟨δ, hδ, hδb⟩ := hleb.2 (1 / (2 * ((m + 1 : ℕ) : ℝ))) (by positivity)
        have hle_m : oscLimsup f x ≤ ofReal (1 / (2 * ((m + 1 : ℕ) : ℝ))) := by
          unfold oscLimsup
          refine le_trans (nnInf_le ⟨δ, hδ, rfl⟩) (nnSup_le ?_)
          rintro _ ⟨r, hr, hrδ, rfl⟩
          have hae_eq : TINT_DEF_00040_ballAvgAbs (fun y => .finite (rf y - rf x)) x r =
              TINT_DEF_00040_ballAvgAbs (fun y => match f y with
                | .finite t => .finite (t - extToReal (f x))
                | .posInf => .posInf
                | .negInf => .negInf) x r := by
            unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr, if_pos hr]; congr 1
            unfold TINT_DEF_00026_nnIntegralOn
            refine (TINT_PRO_00032_ae_invariance μ).2 ⟨Z0, hZ0_meas, hZ0_zero, fun y hy => ?_⟩
            have hlt : extAbs (f y) < posInf := by
              cases hv : extAbs (f y) with
              | finite _ _ => trivial
              | posInf => exact (hy hv).elim
            have hfy := extAbs_eq_realRep_of_ne_inf hlt
            dsimp only [rf, TINT_PRO_00037_realRep]; rw [hfy]; dsimp only [extToReal]
          rw [hae_eq]; exact le_of_lt (hδb r hr hrδ)
        have hlt := lt_of_lt_of_le hm hle_m
        rw [ofReal_of_nonneg' (le_of_lt hpos_m), ofReal_of_nonneg' (by positivity)] at hlt
        have : 1 / ((m + 1 : ℕ) : ℝ) < 1 / (2 * ((m + 1 : ℕ) : ℝ)) := hlt
        have hgt : 1 / (2 * ((m + 1 : ℕ) : ℝ)) < 1 / ((m + 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          field_simp; linarith
        linarith
  have hcomp_m : { x | TINT_DEF_00041_IsLebesguePoint f x }ᶜ ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
    rw [hcomp_eq]
    exact (TINT_DEF_00022_lebesgueSigma n).union_mem hZ0_meas
      ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun m => (hnull_alpha _ (by positivity)).1)
  have hcomp_0 : μ ({ x | TINT_DEF_00041_IsLebesguePoint f x }ᶜ) = 0 := by
    rw [hcomp_eq]
    have hU0 : μ (⋃ m : ℕ, { x | ofReal (1 / ((m + 1 : ℕ) : ℝ)) < oscLimsup f x }) = 0 :=
      le_antisymm (le_trans (TINT_PRO_00026_countable_subadditivity μ _ fun m => (hnull_alpha _ (by positivity)).1)
        (nnSup_le (by
          rintro _ ⟨K, rfl⟩
          exact le_of_eq (Finset.sum_eq_zero fun m _ => (hnull_alpha (1 / ((m + 1 : ℕ) : ℝ)) (by positivity)).2))))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    exact le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter n).union_le _ _)
      (by change μ Z0 + μ _ ≤ 0; rw [hZ0_zero, hU0, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _)
  exact ⟨by have h := (TINT_DEF_00022_lebesgueSigma n).compl_mem hcomp_m; rwa [compl_compl] at h, hcomp_0⟩

/-- `TINT-THM-00051`: Teorema de diferenciación de Lebesgue (1904, 1910) para `f ∈ ℒ¹_loc(ℝⁿ, λ_n)`. -/
theorem TINT_THM_00051_lebesgue_differentiation {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00040_InL1Loc f) :
    { x | TINT_DEF_00041_IsLebesguePoint f x } ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
    TINT_DEF_00022_lebesgueMeasure n ({ x | TINT_DEF_00041_IsLebesguePoint f x }ᶜ) = 0 ∧
    (∀ x, TINT_DEF_00041_IsLebesguePoint f x →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ r : ℝ, 0 < r → r < δ →
          |TINT_DEF_00040_ballAvg f x r - extToReal (f x)| < ε) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  let fN : ℕ → (Fin n → ℝ) → TINT_DEF_00015_ExtReal := fun N y =>
    TINT_CNV_00002_mulMeasure (f y) (extIndicator (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) y)
  have hfN_in : ∀ N y, y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ) → fN N y = f y := fun N y hy => by
    have h1 : extIndicator (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) y = .finite 1 := by
      simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hy]
    change TINT_CNV_00002_mulMeasure (f y) (extIndicator _ y) = f y; rw [h1]
    cases f y with
    | finite r => simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one]
    | posInf => simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, one_pos, ↓reduceIte]
    | negInf => simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, one_pos, ↓reduceIte]
  have hfN_out : ∀ N y, y ∉ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ) → fN N y = .finite 0 := fun N y hy => by
    have h0 : extIndicator (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) y = .finite 0 := by
      simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hy]
    change TINT_CNV_00002_mulMeasure (f y) (extIndicator _ y) = .finite 0; rw [h0]
    cases f y with
    | finite r => simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero]
    | posInf => exact TINT_CNV_00002_posInf_mul_zero
    | negInf => exact TINT_CNV_00002_negInf_mul_zero
  have hfN_L1 : ∀ N, TINT_DEF_00034_InLp μ (.fin 1 le_rfl) (fN N) := fun N => by
    have hBm := (hb.1 0 ((N + 1 : ℕ) : ℝ)).1
    refine ⟨fun a => ?_, ?_⟩
    · by_cases ha : a < 0
      · have heq : { y | TINT_DEF_00015_ExtReal.finite a < fN N y } =
            { y | TINT_DEF_00015_ExtReal.finite a < f y } ∪ (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ))ᶜ := by
          ext y; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
          by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)
          · rw [hfN_in N y hy]; simp only [hy, not_true_eq_false, or_false]
          · rw [hfN_out N y hy]; simp only [hy, not_false_eq_true, or_true, iff_true]; exact ha
        rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).union_mem (hf.1 a)
          ((TINT_DEF_00022_lebesgueSigma n).compl_mem hBm)
      · have heq : { y | TINT_DEF_00015_ExtReal.finite a < fN N y } =
            { y | TINT_DEF_00015_ExtReal.finite a < f y } ∩ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ) := by
          ext y; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
          by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)
          · rw [hfN_in N y hy]; simp only [hy, and_true]
          · rw [hfN_out N y hy]; simp only [hy, and_false, iff_false]; exact not_lt_of_ge (le_of_not_gt ha)
        rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).inter_mem (hf.1 a) hBm
    · unfold TINT_DEF_00034_lpNorm; simp only [nnPow_one_right, one_div_one]
      have heq_abs : (fun y => extAbs (fN N y)) =
          fun y => extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) y := by
        funext y; by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)
        · rw [hfN_in N y hy]; simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
        · rw [hfN_out N y hy]; simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, extAbs, abs_zero]; rfl
      rw [heq_abs]; exact hf.2 N
  have hEN : ∀ N, ({ x | TINT_DEF_00041_IsLebesguePoint (fN N) x }ᶜ) ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
      μ ({ x | TINT_DEF_00041_IsLebesguePoint (fN N) x }ᶜ) = 0 := fun N =>
    ⟨(TINT_DEF_00022_lebesgueSigma n).compl_mem (lebesgue_diff_global hn (hfN_L1 N)).1,
     (lebesgue_diff_global hn (hfN_L1 N)).2⟩
  let E := ⋃ N : ℕ, { x | TINT_DEF_00041_IsLebesguePoint (fN N) x }ᶜ
  have hE0 : μ E = 0 := le_antisymm
    (le_trans (TINT_PRO_00026_countable_subadditivity μ _ fun N => (hEN N).1)
      (nnSup_le (by rintro _ ⟨K, rfl⟩; simp [TINT_DEF_00016_partialSum, fun N => (hEN N).2])))
    (TINT_DEF_00015_NNExtReal.zero_le _)
  have hsub : { x | TINT_DEF_00041_IsLebesguePoint f x }ᶜ ⊆ E := fun x hx => by
    obtain ⟨N, hN⟩ := exists_nat_gt (TINT_DEF_00039_euclidNorm x)
    refine Set.mem_iUnion.mpr ⟨N, fun hleb => hx ?_⟩
    have hxB : x ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ) := by
      show TINT_DEF_00039_euclidDist x 0 < ((N + 1 : ℕ) : ℝ)
      rw [euclidDist_zero_eq_norm]
      exact lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
    have hfx : fN N x = f x := hfN_in N x hxB
    refine ⟨hfx ▸ hleb.1, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := hleb.2 ε hε
    let δ' := min δ (((N + 1 : ℕ) : ℝ) - TINT_DEF_00039_euclidNorm x)
    have hδ' : 0 < δ' := lt_min hδ (by
      have hltN : TINT_DEF_00039_euclidNorm x < ((N + 1 : ℕ) : ℝ) :=
        lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
      linarith)
    refine ⟨δ', hδ', fun r hr hrδ => ?_⟩
    have heq_avg : TINT_DEF_00040_ballAvgAbs (fun y => match f y with
        | .finite t => .finite (t - extToReal (f x))
        | .posInf => .posInf
        | .negInf => .negInf) x r =
      TINT_DEF_00040_ballAvgAbs (fun y => match fN N y with
        | .finite t => .finite (t - extToReal (fN N x))
        | .posInf => .posInf
        | .negInf => .negInf) x r := by
      unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr, if_pos hr]; congr 1
      unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext y
      by_cases hy : y ∈ TINT_DEF_00039_euclidBall x r
      · have hyB : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ) := by
          show TINT_DEF_00039_euclidDist y 0 < ((N + 1 : ℕ) : ℝ)
          have htri := euclidDist_triangle' y x 0
          rw [euclidDist_zero_eq_norm x] at htri
          have hle_B : TINT_DEF_00039_euclidDist y x < r := hy
          have hle_r : r < ((N + 1 : ℕ) : ℝ) - TINT_DEF_00039_euclidNorm x :=
            lt_of_lt_of_le hrδ (min_le_right _ _)
          linarith
        dsimp only; rw [hfN_in N y hyB, hfx]
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
    rw [heq_avg]; exact hδb r hr (lt_of_lt_of_le hrδ (min_le_left _ _))
  have hnull := lebesgue_null_of_outer_zero
    (le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter n).mono hsub) (le_of_eq hE0))
      (TINT_DEF_00015_NNExtReal.zero_le _))
  refine ⟨by have h := (TINT_DEF_00022_lebesgueSigma n).compl_mem hnull.1; rwa [compl_compl] at h, hnull.2, ?_⟩
  -- Segunda afirmación: `lim_{r → 0⁺} prom_{B(x, r)}(f) = f(x)` en todo punto de Lebesgue
  intro x hx ε hε
  obtain ⟨δ, hδ, hδb⟩ := hx.2 ε hε
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  have hBm := (hb.1 x r).1
  have hvol_pos : 0 < TINT_PRO_00048_omegaN n * r ^ n := mul_pos hb.2.1.2.2 (pow_pos hr n)
  have hfx := extAbs_eq_realRep_of_ne_inf hx.1
  have hfB_L1 : TINT_DEF_00028_L1Integrable μ (fun y => TINT_CNV_00002_mulMeasure (f y) (extIndicator (TINT_DEF_00039_euclidBall x r) y)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (TINT_DEF_00039_euclidNorm x + r)
    refine l1Integrable_of_abs_lt μ (extMeasurable_mul_extIndicator hf.1 hBm) ?_
    refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ
      (fun y => extAbs (TINT_CNV_00002_mulMeasure (f y) (extIndicator (TINT_DEF_00039_euclidBall x r) y)))
      (fun y => extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) y)).1 fun y => ?_) (hf.2 N)
    by_cases hy : y ∈ TINT_DEF_00039_euclidBall x r
    · have hyB : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ) := by
        show TINT_DEF_00039_euclidDist y 0 < ((N + 1 : ℕ) : ℝ)
        have htri := euclidDist_triangle' y x 0
        rw [euclidDist_zero_eq_norm x] at htri
        have : TINT_DEF_00039_euclidNorm x + r < ((N + 1 : ℕ) : ℝ) :=
          lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
        linarith [show TINT_DEF_00039_euclidDist y x < r from hy]
      have h1 : extIndicator (TINT_DEF_00039_euclidBall x r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
      rw [h1, mulMeasure_one_ld]; simp only [TINT_DEF_00024_nnIndicator, if_pos hyB, mul_one, le_rfl]
    · have h0 : extIndicator (TINT_DEF_00039_euclidBall x r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
      rw [h0, mulMeasure_zero_ld, extAbs_zero_ld]; exact TINT_DEF_00015_NNExtReal.zero_le _
  have hcB_L1 : TINT_DEF_00028_L1Integrable μ (fun y => TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (TINT_DEF_00039_euclidBall x r) y)) := by
    refine l1Integrable_of_abs_lt μ (extMeasurable_mul_extIndicator (fun a => by
      by_cases ha : a < extToReal (f x)
      · have : { y : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (extToReal (f x)) } = Set.univ := by ext y; simp [ha]
        rw [this]; exact (TINT_DEF_00022_lebesgueSigma n).univ_mem
      · have : { y : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (extToReal (f x)) } = ∅ := by ext y; simp [ha]
        rw [this]; exact (TINT_DEF_00022_lebesgueSigma n).empty_mem) hBm) ?_
    have heq : (fun y => extAbs (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (TINT_DEF_00039_euclidBall x r) y))) =
        fun y => ofReal |extToReal (f x)| * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y := funext fun y => by
      by_cases hy : y ∈ TINT_DEF_00039_euclidBall x r
      · have h1 : extIndicator (TINT_DEF_00039_euclidBall x r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h1, mulMeasure_one_ld, extAbs_of_finite]; simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
      · have h0 : extIndicator (TINT_DEF_00039_euclidBall x r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h0, mulMeasure_zero_ld]; simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]; exact extAbs_zero_ld
    rw [heq]; change TINT_DEF_00026_nnIntegralOn μ _ _ < posInf
    rw [nnIntegralOn_const_eq μ hBm (abs_nonneg _), hb.2.2.1 x r hr,
        ofReal_mul_nn' (abs_nonneg _) (le_of_lt hvol_pos), ofReal_of_nonneg' (by positivity)]
    trivial
  have hlin := TINT_PRO_00033_linearity μ hfB_L1 hcB_L1 1 (-1)
  have htri_int := (TINT_PRO_00033_mono_and_triangle μ hlin.1 hlin.1).2
  have hc_int : TINT_DEF_00028_l1Integral μ (fun y => TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (TINT_DEF_00039_euclidBall x r) y)) =
      extToReal (f x) * (TINT_PRO_00048_omegaN n * r ^ n) := by
    change TINT_DEF_00028_l1IntegralOn μ (TINT_DEF_00039_euclidBall x r) (fun _ => .finite (extToReal (f x))) = _
    unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
    have hpos_eq : TINT_DEF_00026_nnIntegral μ (fun y => extPosPart (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (TINT_DEF_00039_euclidBall x r) y))) =
        ofReal (max (extToReal (f x)) 0) * μ (TINT_DEF_00039_euclidBall x r) := by
      have heq : (fun y => extPosPart (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (TINT_DEF_00039_euclidBall x r) y))) =
          fun y => ofReal (max (extToReal (f x)) 0) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y := funext fun y => by
        by_cases hy : y ∈ TINT_DEF_00039_euclidBall x r
        · have h1 : extIndicator (TINT_DEF_00039_euclidBall x r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
          rw [h1, mulMeasure_one_ld]
          simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one, extPosPart_finite]
        · have h0 : extIndicator (TINT_DEF_00039_euclidBall x r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
          rw [h0, mulMeasure_zero_ld]; simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
          exact extPosPart_zero_ld
      rw [heq]; exact nnIntegralOn_const_eq μ hBm (le_max_right _ _)
    have hneg_eq : TINT_DEF_00026_nnIntegral μ (fun y => extNegPart (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (TINT_DEF_00039_euclidBall x r) y))) =
        ofReal (max (-extToReal (f x)) 0) * μ (TINT_DEF_00039_euclidBall x r) := by
      have heq : (fun y => extNegPart (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (TINT_DEF_00039_euclidBall x r) y))) =
          fun y => ofReal (max (-extToReal (f x)) 0) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y := funext fun y => by
        by_cases hy : y ∈ TINT_DEF_00039_euclidBall x r
        · have h1 : extIndicator (TINT_DEF_00039_euclidBall x r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
          rw [h1, mulMeasure_one_ld]
          simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one, extNegPart_finite]
        · have h0 : extIndicator (TINT_DEF_00039_euclidBall x r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
          rw [h0, mulMeasure_zero_ld]; simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
          exact extNegPart_zero_ld
      rw [heq]; exact nnIntegralOn_const_eq μ hBm (le_max_right _ _)
    rw [hpos_eq, hneg_eq, hb.2.2.1 x r hr,
        ofReal_mul_nn' (le_max_right _ _) (le_of_lt hvol_pos),
        ofReal_mul_nn' (le_max_right _ _) (le_of_lt hvol_pos),
        ofReal_of_nonneg' (mul_nonneg (le_max_right _ _) (le_of_lt hvol_pos)),
        ofReal_of_nonneg' (mul_nonneg (le_max_right _ _) (le_of_lt hvol_pos))]
    change max (extToReal (f x)) 0 * (TINT_PRO_00048_omegaN n * r ^ n) -
      max (-extToReal (f x)) 0 * (TINT_PRO_00048_omegaN n * r ^ n) =
      extToReal (f x) * (TINT_PRO_00048_omegaN n * r ^ n)
    rw [← sub_mul]; congr 1
    by_cases hsign : 0 ≤ extToReal (f x)
    · rw [max_eq_left hsign, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right (le_of_not_ge hsign), max_eq_left (by linarith), zero_sub, neg_neg]
  have hsub_eq : TINT_DEF_00040_ballAvg f x r - extToReal (f x) =
      (1 / (TINT_PRO_00048_omegaN n * r ^ n)) *
        TINT_DEF_00028_l1Integral μ (TINT_DEF_00028_l1Add
          (fun y => extSmul 1 (TINT_CNV_00002_mulMeasure (f y) (extIndicator (TINT_DEF_00039_euclidBall x r) y)))
          (fun y => extSmul (-1) (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (TINT_DEF_00039_euclidBall x r) y)))) := by
    rw [hlin.2, hc_int]
    unfold TINT_DEF_00040_ballAvg; rw [if_pos hr]
    unfold TINT_DEF_00028_l1IntegralOn
    have hω_ne : TINT_PRO_00048_omegaN n ≠ 0 := ne_of_gt hb.2.1.2.2
    have hr_ne : r ≠ 0 := ne_of_gt hr
    field_simp [hω_ne, hr_ne]
    ring
  have hdiff_abs_le : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (TINT_DEF_00028_l1Add
        (fun y => extSmul 1 (TINT_CNV_00002_mulMeasure (f y) (extIndicator (TINT_DEF_00039_euclidBall x r) y)))
        (fun y => extSmul (-1) (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (TINT_DEF_00039_euclidBall x r) y))) y)) ≤
      TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r)
        (fun y => extAbs (match f y with
          | .finite t => .finite (t - extToReal (f x))
          | .posInf => .posInf
          | .negInf => .negInf)) := by
    refine (TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => ?_
    by_cases hy : y ∈ TINT_DEF_00039_euclidBall x r
    · have h1 : extIndicator (TINT_DEF_00039_euclidBall x r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
      dsimp only [TINT_DEF_00028_l1Add]
      rw [h1, mulMeasure_one_ld, mulMeasure_one_ld, extSmul_one_ld, extSmul_neg_one_finite_ld]
      simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
      cases hfy : f y with
      | finite t => dsimp only; rw [sub_eq_add_neg]
      | posInf => exact extAbs_zero_ld.symm ▸ TINT_DEF_00015_NNExtReal.zero_le _
      | negInf => exact extAbs_zero_ld.symm ▸ TINT_DEF_00015_NNExtReal.zero_le _
    · have h0 : extIndicator (TINT_DEF_00039_euclidBall x r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
      dsimp only [TINT_DEF_00028_l1Add]
      rw [h0, mulMeasure_zero_ld, mulMeasure_zero_ld, extSmul_one_ld, extSmul_neg_one_finite_ld]
      simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, neg_zero, add_zero]
      exact le_of_eq extAbs_zero_ld
  have hbound_avg := hδb r hr hrδ
  unfold TINT_DEF_00040_ballAvgAbs at hbound_avg; rw [if_pos hr] at hbound_avg
  have hfin_rhs : TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r)
      (fun y => extAbs (match f y with
        | .finite t => .finite (t - extToReal (f x))
        | .posInf => .posInf
        | .negInf => .negInf)) < posInf := by
    by_contra hinf
    let gdev : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal := fun y => extAbs (match f y with
      | .finite t => .finite (t - extToReal (f x))
      | .posInf => .posInf
      | .negInf => .negInf)
    have hinf' : TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r) gdev = posInf := by
      cases hv : TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r) gdev with
      | posInf => rfl
      | finite _ _ => exact (hinf (by rw [hv]; trivial)).elim
    change ofReal (1 / (TINT_PRO_00048_omegaN n * r ^ n)) * TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r) gdev < ofReal ε at hbound_avg
    rw [hinf', ofReal_of_nonneg' (by positivity)] at hbound_avg
    simp [HMul.hMul, Mul.mul, TINT_DEF_00015_NNExtReal.mul] at hbound_avg
    split_ifs at hbound_avg with hz
    · exact absurd hz (ne_of_gt hvol_pos)
    · exact hbound_avg
  obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_rhs
  have hI_lt : (1 / (TINT_PRO_00048_omegaN n * r ^ n)) * I < ε := by
    rw [hIeq, ← ofReal_of_nonneg' hI0, ofReal_mul_nn' (by positivity) hI0,
        ofReal_of_nonneg' (by positivity), ofReal_of_nonneg' (le_of_lt hε)] at hbound_avg
    exact hbound_avg
  rw [hsub_eq, abs_mul, abs_of_pos (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left htri_int (by positivity)) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hI_lt
  obtain ⟨J, hJ0, hJeq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hdiff_abs_le hfin_rhs)
  rw [hJeq] at hdiff_abs_le ⊢
  rw [hIeq] at hdiff_abs_le
  exact hdiff_abs_le

/-! ### `TINT-COR-00017` — Familias regularmente encogibles e integral indefinida -/

/-- `TINT-COR-00017` (Parte 1): En todo punto de Lebesgue de `f`, tanto la desviación media
absoluta como el promedio integral convergen a `0` y `f(x)` sobre cualquier familia (o sucesión)
que se encoja regularmente hacia `x`. -/
theorem TINT_COR_00017_shrinking_nicely_diff {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00040_InL1Loc f)
    {x : Fin n → ℝ} (hx : TINT_DEF_00041_IsLebesguePoint f x)
    {γ : ℝ} {E : ℝ → Set (Fin n → ℝ)} (hE : TINT_DEF_00041_ShrinksNicely x γ E) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ →
        ofReal (1 / (TINT_DEF_00022_lebesgueMeasure n (E r)).toReal) *
          TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (E r)
            (fun y => extAbs (match f y with
              | .finite t => .finite (t - extToReal (f x))
              | .posInf => .posInf
              | .negInf => .negInf)) < ofReal ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ →
        |(1 / (TINT_DEF_00022_lebesgueMeasure n (E r)).toReal) *
          TINT_DEF_00028_l1IntegralOn (TINT_DEF_00022_lebesgueMeasure n) (E r) f -
            extToReal (f x)| < ε) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  have hγp : 0 < γ := hE.1
  have hdev : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ →
        ofReal (1 / (μ (E r)).toReal) *
          TINT_DEF_00026_nnIntegralOn μ (E r)
            (fun y => extAbs (match f y with
              | .finite t => .finite (t - extToReal (f x))
              | .posInf => .posInf
              | .negInf => .negInf)) < ofReal ε := fun ε hε => by
    obtain ⟨δ, hδ, hδb⟩ := hx.2 (γ * ε) (mul_pos hγp hε)
    refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
    obtain ⟨hEm, hEsub, hEvol⟩ := hE.2.2 r hr
    have hvol_B : 0 < TINT_PRO_00048_omegaN n * r ^ n := mul_pos hb.2.1.2.2 (pow_pos hr n)
    have hEfin : μ (E r) < posInf :=
      lt_of_le_of_lt ((TINT_PRO_00026_mono_and_sdiff μ hEm (hb.1 x r).1 hEsub).2.1)
        (by rw [hb.2.2.1 x r hr, ofReal_of_nonneg' (le_of_lt hvol_B)]; trivial)
    obtain ⟨mE, hmE0, hmEeq⟩ := (lt_posInf_iff_exists_finite _).mp hEfin
    have hge : γ * (TINT_PRO_00048_omegaN n * r ^ n) ≤ mE := by
      rw [hb.2.2.1 x r hr, ofReal_mul_nn' (le_of_lt hγp) (le_of_lt hvol_B), hmEeq,
          ofReal_of_nonneg' (mul_nonneg (le_of_lt hγp) (le_of_lt hvol_B))] at hEvol
      exact hEvol
    have hmEp : 0 < mE := lt_of_lt_of_le (mul_pos hγp hvol_B) hge
    have hinv_le : 1 / (μ (E r)).toReal ≤ 1 / (γ * (TINT_PRO_00048_omegaN n * r ^ n)) := by
      rw [hmEeq]; exact one_div_le_one_div_of_le (mul_pos hγp hvol_B) hge
    have hint_mono : TINT_DEF_00026_nnIntegralOn μ (E r)
        (fun y => extAbs (match f y with
          | .finite t => .finite (t - extToReal (f x))
          | .posInf => .posInf
          | .negInf => .negInf)) ≤
        TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r)
        (fun y => extAbs (match f y with
          | .finite t => .finite (t - extToReal (f x))
          | .posInf => .posInf
          | .negInf => .negInf)) :=
      (TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => by
        by_cases hy : y ∈ E r
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hy, if_pos (hEsub hy), mul_one, le_rfl]
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _
    calc ofReal (1 / (μ (E r)).toReal) * TINT_DEF_00026_nnIntegralOn μ (E r) _
        ≤ ofReal (1 / (γ * (TINT_PRO_00048_omegaN n * r ^ n))) *
            TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r) _ :=
          mul_le_mul' (ofReal_mono_nn' (by rw [hmEeq]; positivity) hinv_le) hint_mono
      _ = ofReal (1 / γ) * TINT_DEF_00040_ballAvgAbs (fun y => match f y with
            | .finite t => .finite (t - extToReal (f x))
            | .posInf => .posInf
            | .negInf => .negInf) x r := by
          unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr, ← nn_mul_assoc',
            ofReal_mul_nn' (by positivity) (by positivity)]
          congr 2; field_simp [ne_of_gt hγp, ne_of_gt hvol_B]
      _ < ofReal (1 / γ) * ofReal (γ * ε) := by
          have hb_lt := hδb r hr hrδ
          cases hval : TINT_DEF_00040_ballAvgAbs _ x r with
          | posInf => rw [hval, ofReal_of_nonneg' (by positivity)] at hb_lt; exact False.elim hb_lt
          | finite s hs =>
            rw [hval, ofReal_of_nonneg' (by positivity)] at hb_lt
            rw [ofReal_mul_nn' (by positivity) (by positivity), ← ofReal_of_nonneg' hs,
                ofReal_mul_nn' (by positivity) hs, ofReal_of_nonneg' (by positivity),
                ofReal_of_nonneg' (by positivity)]
            show 1 / γ * s < 1 / γ * (γ * ε)
            exact mul_lt_mul_of_pos_left (by exact hb_lt) (by positivity)
      _ = ofReal ε := by
          rw [ofReal_mul_nn' (by positivity) (by positivity)]
          exact congrArg ofReal (by field_simp [ne_of_gt hγp])
  refine ⟨hdev, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδb⟩ := hdev ε hε
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  obtain ⟨hEm, hEsub, hEvol⟩ := hE.2.2 r hr
  have hvol_B : 0 < TINT_PRO_00048_omegaN n * r ^ n := mul_pos hb.2.1.2.2 (pow_pos hr n)
  have hEfin : μ (E r) < posInf :=
    lt_of_le_of_lt ((TINT_PRO_00026_mono_and_sdiff μ hEm (hb.1 x r).1 hEsub).2.1)
      (by rw [hb.2.2.1 x r hr, ofReal_of_nonneg' (le_of_lt hvol_B)]; trivial)
  obtain ⟨mE, hmE0, hmEeq⟩ := (lt_posInf_iff_exists_finite _).mp hEfin
  have hmEp : 0 < mE := by
    rw [hb.2.2.1 x r hr, ofReal_mul_nn' (le_of_lt hγp) (le_of_lt hvol_B), hmEeq,
        ofReal_of_nonneg' (mul_nonneg (le_of_lt hγp) (le_of_lt hvol_B))] at hEvol
    exact lt_of_lt_of_le (mul_pos hγp hvol_B) hEvol
  have hdev_r := hδb r hr hrδ
  rw [hmEeq] at hdev_r ⊢
  change ofReal (1 / mE) * _ < ofReal ε at hdev_r
  have hfin_I : TINT_DEF_00026_nnIntegralOn μ (E r)
      (fun y => extAbs (match f y with
        | .finite t => .finite (t - extToReal (f x))
        | .posInf => .posInf
        | .negInf => .negInf)) < posInf := by
    by_contra hinf
    let gdev : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal := fun y => extAbs (match f y with
      | .finite t => .finite (t - extToReal (f x))
      | .posInf => .posInf
      | .negInf => .negInf)
    have hinf' : TINT_DEF_00026_nnIntegralOn μ (E r) gdev = posInf := by
      cases hv : TINT_DEF_00026_nnIntegralOn μ (E r) gdev with
      | posInf => rfl
      | finite _ _ => exact (hinf (by rw [hv]; trivial)).elim
    change ofReal (1 / mE) * TINT_DEF_00026_nnIntegralOn μ (E r) gdev < ofReal ε at hdev_r
    rw [hinf', ofReal_of_nonneg' (by positivity)] at hdev_r
    simp [HMul.hMul, Mul.mul, TINT_DEF_00015_NNExtReal.mul, ne_of_gt hmEp] at hdev_r
  obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_I
  have hI_lt : (1 / mE) * I < ε := by
    rw [hIeq, ← ofReal_of_nonneg' hI0, ofReal_mul_nn' (by positivity) hI0,
        ofReal_of_nonneg' (by positivity), ofReal_of_nonneg' (le_of_lt hε)] at hdev_r
    exact hdev_r
  have hfc_L1 : TINT_DEF_00028_L1Integrable μ (fun y => TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (E r) y)) := by
    refine l1Integrable_of_abs_lt μ (extMeasurable_mul_extIndicator (fun a => by
      by_cases ha : a < extToReal (f x)
      · have : { y : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (extToReal (f x)) } = Set.univ := by ext y; simp [ha]
        rw [this]; exact (TINT_DEF_00022_lebesgueSigma n).univ_mem
      · have : { y : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (extToReal (f x)) } = ∅ := by ext y; simp [ha]
        rw [this]; exact (TINT_DEF_00022_lebesgueSigma n).empty_mem) hEm) ?_
    have heq : (fun y => extAbs (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (E r) y))) =
        fun y => ofReal |extToReal (f x)| * TINT_DEF_00024_nnIndicator (E r) y := funext fun y => by
      by_cases hy : y ∈ E r
      · have h1 : extIndicator (E r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h1, mulMeasure_one_ld, extAbs_of_finite]; simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
      · have h0 : extIndicator (E r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h0, mulMeasure_zero_ld]; simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]; exact extAbs_zero_ld
    rw [heq]; change TINT_DEF_00026_nnIntegralOn μ _ _ < posInf
    rw [nnIntegralOn_const_eq μ hEm (abs_nonneg _), hmEeq, ← ofReal_of_nonneg' hmE0,
        ofReal_mul_nn' (abs_nonneg _) hmE0, ofReal_of_nonneg' (by positivity)]
    trivial
  -- `f - f(x)` y `f(x)` integrables sobre `E r`, luego `f` también y aplicamos linealidad + triangular
  let fsub : (Fin n → ℝ) → TINT_DEF_00015_ExtReal := fun y =>
    match f y with
    | .finite t => .finite (t - extToReal (f x))
    | .posInf => .posInf
    | .negInf => .negInf
  have hfsub_m : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma n) fsub := fun a => by
    have heq : { y | TINT_DEF_00015_ExtReal.finite a < fsub y } =
        { y | TINT_DEF_00015_ExtReal.finite (a + extToReal (f x)) < f y } := by
      ext y; simp only [Set.mem_setOf_eq, fsub]
      cases hfy : f y with
      | finite t => exact ⟨fun h => show a + extToReal (f x) < t by linarith [show a < t - extToReal (f x) from h],
                           fun h => show a < t - extToReal (f x) by linarith [show a + extToReal (f x) < t from h]⟩
      | posInf => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | negInf => exact ⟨fun h => False.elim h, fun h => False.elim h⟩
    rw [heq]; exact hf.1 (a + extToReal (f x))
  have hdiff_L1 : TINT_DEF_00028_L1Integrable μ (fun y => TINT_CNV_00002_mulMeasure (fsub y) (extIndicator (E r) y)) := by
    refine l1Integrable_of_abs_lt μ (extMeasurable_mul_extIndicator hfsub_m hEm) ?_
    have heq : (fun y => extAbs (TINT_CNV_00002_mulMeasure (fsub y) (extIndicator (E r) y))) =
        fun y => extAbs (fsub y) * TINT_DEF_00024_nnIndicator (E r) y := funext fun y => by
      by_cases hy : y ∈ E r
      · have h1 : extIndicator (E r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h1, mulMeasure_one_ld]; simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
      · have h0 : extIndicator (E r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h0, mulMeasure_zero_ld]; simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
        exact extAbs_zero_ld
    rw [heq]; exact hfin_I
  have hlin := TINT_PRO_00033_linearity μ hdiff_L1 hfc_L1 1 1
  have hZ_ae := (TINT_PRO_00032_zero_and_finite_ae μ
    (nnMeasurable_mul (nnMeasurable_extAbs hfsub_m) (nnMeasurable_nnIndicator_ld hEm))).2 hfin_I
  have hsum_ae : TINT_DEF_00027_AlmostEverywhere μ (fun y =>
      TINT_CNV_00002_mulMeasure (f y) (extIndicator (E r) y) =
      TINT_DEF_00028_l1Add
        (fun y => extSmul 1 (TINT_CNV_00002_mulMeasure (fsub y) (extIndicator (E r) y)))
        (fun y => extSmul 1 (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (E r) y))) y) := by
    obtain ⟨Z, hZm, hZ0, hZc⟩ := hZ_ae
    refine ⟨Z, hZm, hZ0, fun y hyZ => ?_⟩
    by_cases hy : y ∈ E r
    · have h1 : extIndicator (E r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
      dsimp only [TINT_DEF_00028_l1Add]
      rw [h1, mulMeasure_one_ld, mulMeasure_one_ld, mulMeasure_one_ld, extSmul_one_ld, extSmul_one_ld]
      have hfin_y : extAbs (fsub y) < posInf := by
        have h := hZc y hyZ
        simpa only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one] using h
      cases hfy : f y with
      | finite t => dsimp only [fsub]; rw [hfy]; congr 1; ring
      | posInf => dsimp only [fsub] at hfin_y; rw [hfy] at hfin_y; exact (lt_irrefl _ hfin_y).elim
      | negInf => dsimp only [fsub] at hfin_y; rw [hfy] at hfin_y; exact (lt_irrefl _ hfin_y).elim
    · have h0 : extIndicator (E r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
      dsimp only [TINT_DEF_00028_l1Add]
      rw [h0, mulMeasure_zero_ld, mulMeasure_zero_ld, mulMeasure_zero_ld]
      simp [extSmul_one_ld]
  have hfc_int : TINT_DEF_00028_l1Integral μ (fun y => TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (E r) y)) =
      extToReal (f x) * mE := by
    unfold TINT_DEF_00028_l1Integral
    have hp_eq : TINT_DEF_00026_nnIntegral μ (fun y => extPosPart (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (E r) y))) =
        ofReal (max (extToReal (f x)) 0) * μ (E r) := by
      have heq : (fun y => extPosPart (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (E r) y))) =
          fun y => ofReal (max (extToReal (f x)) 0) * TINT_DEF_00024_nnIndicator (E r) y := funext fun y => by
        by_cases hy : y ∈ E r
        · have h1 : extIndicator (E r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
          rw [h1, mulMeasure_one_ld]
          simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one, extPosPart_finite]
        · have h0 : extIndicator (E r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
          rw [h0, mulMeasure_zero_ld]; simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
          exact extPosPart_zero_ld
      rw [heq]; exact nnIntegralOn_const_eq μ hEm (le_max_right _ _)
    have hn_eq : TINT_DEF_00026_nnIntegral μ (fun y => extNegPart (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (E r) y))) =
        ofReal (max (-extToReal (f x)) 0) * μ (E r) := by
      have heq : (fun y => extNegPart (TINT_CNV_00002_mulMeasure (.finite (extToReal (f x))) (extIndicator (E r) y))) =
          fun y => ofReal (max (-extToReal (f x)) 0) * TINT_DEF_00024_nnIndicator (E r) y := funext fun y => by
        by_cases hy : y ∈ E r
        · have h1 : extIndicator (E r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
          rw [h1, mulMeasure_one_ld]
          simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one, extNegPart_finite]
        · have h0 : extIndicator (E r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
          rw [h0, mulMeasure_zero_ld]; simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
          exact extNegPart_zero_ld
      rw [heq]; exact nnIntegralOn_const_eq μ hEm (le_max_right _ _)
    rw [hp_eq, hn_eq, hmEeq, ← ofReal_of_nonneg' hmE0,
        ofReal_mul_nn' (le_max_right _ _) hmE0,
        ofReal_mul_nn' (le_max_right _ _) hmE0,
        ofReal_of_nonneg' (mul_nonneg (le_max_right _ _) hmE0),
        ofReal_of_nonneg' (mul_nonneg (le_max_right _ _) hmE0)]
    change max (extToReal (f x)) 0 * mE - max (-extToReal (f x)) 0 * mE = extToReal (f x) * mE
    by_cases hs : 0 ≤ extToReal (f x)
    · rw [max_eq_left hs, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge hs), max_eq_left (by linarith)]; ring
  have hf_eq : TINT_DEF_00028_l1IntegralOn μ (E r) f =
      TINT_DEF_00028_l1Integral μ (fun y => TINT_CNV_00002_mulMeasure (fsub y) (extIndicator (E r) y)) + extToReal (f x) * mE := by
    have hinv := (TINT_PRO_00033_ae_invariance μ hlin.1 (extMeasurable_mul_extIndicator hf.1 hEm) hsum_ae).2
    have h := hlin.2
    rw [one_mul, one_mul, hfc_int] at h
    exact hinv.trans h
  have htri_d := (TINT_PRO_00033_mono_and_triangle μ hdiff_L1 hdiff_L1).2
  have hdiff_abs_eq : (TINT_DEF_00026_nnIntegral μ (fun y => extAbs (TINT_CNV_00002_mulMeasure (fsub y) (extIndicator (E r) y)))).toReal = I := by
    have heq : (fun y => extAbs (TINT_CNV_00002_mulMeasure (fsub y) (extIndicator (E r) y))) =
        fun y => extAbs (fsub y) * TINT_DEF_00024_nnIndicator (E r) y := funext fun y => by
      by_cases hy : y ∈ E r
      · have h1 : extIndicator (E r) y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h1, mulMeasure_one_ld]; simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
      · have h0 : extIndicator (E r) y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
        rw [h0, mulMeasure_zero_ld]; simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
        exact extAbs_zero_ld
    rw [heq]; change (TINT_DEF_00026_nnIntegralOn μ (E r) (fun y => extAbs (fsub y))).toReal = I
    rw [hIeq]; rfl
  rw [hdiff_abs_eq] at htri_d
  change |(1 / mE) * TINT_DEF_00028_l1IntegralOn μ (E r) f - extToReal (f x)| < ε
  rw [hf_eq]
  have halg : (1 / mE) * (TINT_DEF_00028_l1Integral μ (fun y => TINT_CNV_00002_mulMeasure (fsub y) (extIndicator (E r) y)) + extToReal (f x) * mE) - extToReal (f x) =
      (1 / mE) * TINT_DEF_00028_l1Integral μ (fun y => TINT_CNV_00002_mulMeasure (fsub y) (extIndicator (E r) y)) := by
    field_simp [ne_of_gt hmEp]; ring
  rw [halg, abs_mul, abs_of_pos (by positivity)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htri_d (by positivity)) hI_lt

/-- `TINT-COR-00017` (Parte 2): Para toda `f ∈ ℒ¹_loc(ℝ, λ₁)` y todo `a ∈ ℝ`, la integral
indefinida `F(x) = ∫_a^x f dλ₁` es derivable con `F'(x) = f(x)` en todo punto de Lebesgue de `f`
(y por tanto `λ₁`-c.t.p.). -/
theorem TINT_COR_00017_indefinite_integral_deriv_ae
    {f : (Fin 1 → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00040_InL1Loc f) (a : ℝ) :
    let F : ℝ → ℝ := fun x =>
      if a ≤ x then TINT_DEF_00028_l1IntegralOn (TINT_DEF_00022_lebesgueMeasure 1)
        { y : Fin 1 → ℝ | a ≤ y 0 ∧ y 0 ≤ x } f
      else -TINT_DEF_00028_l1IntegralOn (TINT_DEF_00022_lebesgueMeasure 1)
        { y : Fin 1 → ℝ | x ≤ y 0 ∧ y 0 ≤ a } f
    (∀ x : ℝ, TINT_DEF_00041_IsLebesguePoint f (fun _ => x) →
      HasDerivAt F (extToReal (f (fun _ => x))) x) ∧
    TINT_DEF_00027_AlmostEverywhere (TINT_DEF_00022_lebesgueMeasure 1)
      (fun x => HasDerivAt F (extToReal (f x)) (x 0)) := by
  intro F
  let μ := TINT_DEF_00022_lebesgueMeasure 1
  have hb := TINT_PRO_00048_ball_volume_and_doubling (n := 1) le_rfl
  have hω1 : TINT_PRO_00048_omegaN 1 = 2 := by
    have hlow := hb.2.1.1; have hup := hb.2.1.2.1; norm_num at hlow hup; linarith
  have hIcc_m : ∀ u v : ℝ, { y : Fin 1 → ℝ | u ≤ y 0 ∧ y 0 ≤ v } ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := fun u v => by
    by_cases huv : u ≤ v
    · have heq : { y : Fin 1 → ℝ | u ≤ y 0 ∧ y 0 ≤ v } = TINT_DEF_00018_closedBox (fun _ => u) (fun _ => v) := by
        ext y; simp [TINT_DEF_00018_closedBox, Fin.forall_fin_one]
      have hcl : TINT_DEF_00018_IsClosedN (TINT_DEF_00018_closedBox (fun _ : Fin 1 => u) (fun _ => v)) := by
        intro y hy
        have hnot : y 0 < u ∨ v < y 0 := by
          by_contra hn; push Not at hn; exact hy (fun i => by fin_cases i; exact hn)
        rcases hnot with h1 | h2
        · exact ⟨u - y 0, by linarith, fun z hz hzb => by have := hzb 0; have := (abs_lt.mp (hz 0)).2; linarith⟩
        · exact ⟨y 0 - v, by linarith, fun z hz hzb => by have := hzb 0; have := (abs_lt.mp (hz 0)).1; linarith⟩
      rw [heq]; exact TINT_THM_00025_borel_subset_lebesgue 1 (by
        rw [← (TINT_PRO_00025_borel_generators_Rn 1).1]; exact fun _ hN => hN hcl)
    · have heq : { y : Fin 1 → ℝ | u ≤ y 0 ∧ y 0 ≤ v } = ∅ := by
        ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩; linarith
      rw [heq]; exact (TINT_DEF_00022_lebesgueSigma 1).empty_mem
  have hsing_0 : ∀ c : ℝ, μ { y : Fin 1 → ℝ | y 0 = c } = 0 := fun c => by
    have heq : { y : Fin 1 → ℝ | y 0 = c } = TINT_DEF_00018_closedBox (fun _ => c) (fun _ => c) := by
      ext y; simp [TINT_DEF_00018_closedBox, Fin.forall_fin_one, le_antisymm_iff, and_comm]
    rw [heq]
    have hvol := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => c) (fun _ => c) (fun _ => le_rfl)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, sub_self, ofReal_zero_eq] at hvol
    exact hvol
  have hIoo_m : ∀ u v : ℝ, { y : Fin 1 → ℝ | u < y 0 ∧ y 0 < v } ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := fun u v => by
    by_cases huv : u < v
    · have heq : { y : Fin 1 → ℝ | u < y 0 ∧ y 0 < v } = TINT_DEF_00018_openBox (fun _ => u) (fun _ => v) := by
        ext y; simp [TINT_DEF_00018_openBox, Fin.forall_fin_one]
      rw [heq]; exact TINT_THM_00025_borel_subset_lebesgue 1 (by
        rw [← (TINT_PRO_00025_borel_generators_Rn 1).2.1]
        exact fun _ hN => hN ⟨_, _, fun _ => huv, rfl⟩)
    · have heq : { y : Fin 1 → ℝ | u < y 0 ∧ y 0 < v } = ∅ := by
        ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩; linarith
      rw [heq]; exact (TINT_DEF_00022_lebesgueSigma 1).empty_mem
  have hIoo_vol : ∀ u v : ℝ, u < v → μ { y : Fin 1 → ℝ | u < y 0 ∧ y 0 < v } = ofReal (v - u) := fun u v huv => by
    have heq : { y : Fin 1 → ℝ | u < y 0 ∧ y 0 < v } = TINT_DEF_00018_openBox (fun _ => u) (fun _ => v) := by
      ext y; simp [TINT_DEF_00018_openBox, Fin.forall_fin_one]
    rw [heq]
    have hvol := (TINT_THM_00025_box_vol (n := 1)).2.1 (fun _ => u) (fun _ => v) (fun _ => huv)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hvol
    exact hvol
  have hfIcc_L1 : ∀ u v : ℝ, TINT_DEF_00028_L1Integrable μ
      (fun y => TINT_CNV_00002_mulMeasure (f y) (extIndicator { y : Fin 1 → ℝ | u ≤ y 0 ∧ y 0 ≤ v } y)) := fun u v => by
    obtain ⟨N, hN⟩ := exists_nat_gt (max |u| |v|)
    refine l1Integrable_of_abs_lt μ (extMeasurable_mul_extIndicator hf.1 (hIcc_m u v)) ?_
    refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ
      (fun y => extAbs (TINT_CNV_00002_mulMeasure (f y) (extIndicator { y : Fin 1 → ℝ | u ≤ y 0 ∧ y 0 ≤ v } y)))
      (fun y => extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) y)).1 fun y => ?_) (hf.2 N)
    by_cases hy : u ≤ y 0 ∧ y 0 ≤ v
    · have hyB : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ) := by
        show TINT_DEF_00039_euclidDist y 0 < ((N + 1 : ℕ) : ℝ)
        rw [euclidDist_zero_eq_norm]
        have hnorm : TINT_DEF_00039_euclidNorm y = |y 0| := by
          unfold TINT_DEF_00039_euclidNorm
          simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
        rw [hnorm]
        have habs : |y 0| ≤ max |u| |v| := by
          rw [abs_le]; constructor <;> [linarith [neg_abs_le u, le_max_left |u| |v|]; linarith [le_abs_self v, le_max_right |u| |v|]]
        linarith [show (N : ℝ) < ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self N]
      have h1 : extIndicator { y : Fin 1 → ℝ | u ≤ y 0 ∧ y 0 ≤ v } y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
      rw [h1, mulMeasure_one_ld]; simp only [TINT_DEF_00024_nnIndicator, if_pos hyB, mul_one, le_rfl]
    · have h0 : extIndicator { y : Fin 1 → ℝ | u ≤ y 0 ∧ y 0 ≤ v } y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hy]
      rw [h0, mulMeasure_zero_ld, extAbs_zero_ld]; exact TINT_DEF_00015_NNExtReal.zero_le _
  have hIcc_add : ∀ u v w : ℝ, u ≤ v → v ≤ w →
      TINT_DEF_00028_l1IntegralOn μ { y | u ≤ y 0 ∧ y 0 ≤ w } f =
      TINT_DEF_00028_l1IntegralOn μ { y | u ≤ y 0 ∧ y 0 ≤ v } f +
      TINT_DEF_00028_l1IntegralOn μ { y | v ≤ y 0 ∧ y 0 ≤ w } f := fun u v w huv hvw => by
    have h1 := TINT_PRO_00033_linearity μ (hfIcc_L1 u v) (hfIcc_L1 v w) 1 1
    have hZ_fin : TINT_DEF_00027_AlmostEverywhere μ (fun y => extAbs (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y)) < posInf) := by
      have hInt := (hfIcc_L1 u w)
      have hmeas : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma 1) (fun y => extAbs (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y))) :=
        (TINT_PRO_00030_algebra _ hInt.1 hInt.1).2.2.2.1
      have hpos_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma 1) (fun y => extPosPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y))) :=
        (TINT_PRO_00030_algebra _ hInt.1 hInt.1).2.2.2.2.1
      have hneg_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma 1) (fun y => extNegPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y))) :=
        (TINT_PRO_00030_algebra _ hInt.1 hInt.1).2.2.2.2.2.1
      have hlt : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y))) < posInf := by
        have h1 : (fun y => extAbs (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y))) =
            fun y => extPosPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y)) +
            extNegPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y)) := funext fun y =>
          (extPosPart_add_extNegPart _).symm
        rw [h1, (TINT_COR_00007_add_and_linear μ hpos_m hneg_m).1]
        cases ha1 : TINT_DEF_00026_nnIntegral μ (fun y => extPosPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y))) with
        | posInf => exact (lt_irrefl _ (ha1 ▸ hInt.2.1)).elim
        | finite r1 hr1 =>
          cases ha2 : TINT_DEF_00026_nnIntegral μ (fun y => extNegPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y))) with
          | posInf => exact (lt_irrefl _ (ha2 ▸ hInt.2.2)).elim
          | finite r2 hr2 => trivial
      exact (TINT_PRO_00032_zero_and_finite_ae μ hmeas).2 hlt
    obtain ⟨Zf, hZfm, hZf0, hZfc⟩ := hZ_fin
    have hae : TINT_DEF_00027_AlmostEverywhere μ (fun y =>
        TINT_DEF_00028_l1Add
          (fun z => extSmul 1 (TINT_CNV_00002_mulMeasure (f z) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ v } z)))
          (fun z => extSmul 1 (TINT_CNV_00002_mulMeasure (f z) (extIndicator { z | v ≤ z 0 ∧ z 0 ≤ w } z))) y =
        TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y)) := by
      refine ⟨{ y : Fin 1 → ℝ | y 0 = v } ∪ Zf,
        (TINT_DEF_00022_lebesgueSigma 1).union_mem
          (by have := hIcc_m v v; convert this using 1; ext z; exact ⟨fun h => ⟨h.symm.le, h.le⟩, fun h => le_antisymm h.2 h.1⟩) hZfm,
        le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _)
          (by change μ _ + μ _ ≤ 0; rw [hsing_0 v, hZf0, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
        fun y hy => ?_⟩
      dsimp only
      have hne : y 0 ≠ v := fun h => hy (Or.inl h)
      have hfin_uw : extAbs (TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y)) < posInf :=
        hZfc y (fun h => hy (Or.inr h))
      by_cases h1y : u ≤ y 0 ∧ y 0 ≤ v
      · have hlt : y 0 < v := lt_of_le_of_ne h1y.2 hne
        have h2y : ¬ (v ≤ y 0 ∧ y 0 ≤ w) := fun h => not_lt_of_ge h.1 hlt
        have h3y : u ≤ y 0 ∧ y 0 ≤ w := ⟨h1y.1, le_trans h1y.2 hvw⟩
        have e1 : extIndicator { z | u ≤ z 0 ∧ z 0 ≤ v } y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, h1y]
        have e2 : extIndicator { z | v ≤ z 0 ∧ z 0 ≤ w } y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, h2y]
        have e3 : extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, h3y]
        rw [e3, mulMeasure_one_ld] at hfin_uw
        dsimp only [TINT_DEF_00028_l1Add]
        rw [e1, e2, e3, mulMeasure_one_ld, mulMeasure_zero_ld]
        simp only [extSmul_one_ld]
        cases hfy : f y with
        | finite r => change TINT_DEF_00015_ExtReal.finite (r + 0) = .finite r; rw [add_zero]
        | posInf => rw [hfy] at hfin_uw; exact False.elim hfin_uw
        | negInf => rw [hfy] at hfin_uw; exact False.elim hfin_uw
      · by_cases h2y : v ≤ y 0 ∧ y 0 ≤ w
        · have h3y : u ≤ y 0 ∧ y 0 ≤ w := ⟨le_trans huv h2y.1, h2y.2⟩
          have e1 : extIndicator { z | u ≤ z 0 ∧ z 0 ≤ v } y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, h1y]
          have e2 : extIndicator { z | v ≤ z 0 ∧ z 0 ≤ w } y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, h2y]
          have e3 : extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, h3y]
          rw [e3, mulMeasure_one_ld] at hfin_uw
          dsimp only [TINT_DEF_00028_l1Add]
          rw [e1, e2, e3, mulMeasure_zero_ld, mulMeasure_one_ld]
          simp only [extSmul_one_ld]
          cases hfy : f y with
          | finite r => change TINT_DEF_00015_ExtReal.finite (0 + r) = .finite r; rw [zero_add]
          | posInf => rw [hfy] at hfin_uw; exact False.elim hfin_uw
          | negInf => rw [hfy] at hfin_uw; exact False.elim hfin_uw
        · have h3y : ¬ (u ≤ y 0 ∧ y 0 ≤ w) := fun h => by
            rcases le_or_gt (y 0) v with hle | hgt
            · exact h1y ⟨h.1, hle⟩
            · exact h2y ⟨le_of_lt hgt, h.2⟩
          have e1 : extIndicator { z | u ≤ z 0 ∧ z 0 ≤ v } y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, h1y]
          have e2 : extIndicator { z | v ≤ z 0 ∧ z 0 ≤ w } y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, h2y]
          have e3 : extIndicator { z | u ≤ z 0 ∧ z 0 ≤ w } y = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, h3y]
          dsimp only [TINT_DEF_00028_l1Add]
          rw [e1, e2, e3, mulMeasure_zero_ld, extSmul_one_ld]
          change TINT_DEF_00015_ExtReal.finite (0 + 0) = .finite 0; rw [add_zero]
    have hinv := (TINT_PRO_00033_ae_invariance μ h1.1 (hfIcc_L1 u w).1 (ae_mono hae fun _ h => h.symm)).2
    have hsum := h1.2; rw [one_mul, one_mul] at hsum
    change TINT_DEF_00028_l1Integral μ _ = TINT_DEF_00028_l1Integral μ _ + TINT_DEF_00028_l1Integral μ _
    rw [hinv, hsum]
  have hF_sub : ∀ u v : ℝ, u ≤ v → F v - F u = TINT_DEF_00028_l1IntegralOn μ { y | u ≤ y 0 ∧ y 0 ≤ v } f := fun u v huv => by
    by_cases hau : a ≤ u
    · dsimp only [F]; rw [if_pos (le_trans hau huv), if_pos hau, hIcc_add a u v hau huv]; ring
    · by_cases hav : a ≤ v
      · dsimp only [F]; rw [if_pos hav, if_neg hau, hIcc_add u a v (le_of_not_ge hau) hav]; ring
      · dsimp only [F]; rw [if_neg hav, if_neg hau, hIcc_add u v a huv (le_of_not_ge hav)]; ring
  have hIcc_eq_Ioo : ∀ u v : ℝ, u < v →
      TINT_DEF_00028_l1IntegralOn μ { y | u ≤ y 0 ∧ y 0 ≤ v } f =
      TINT_DEF_00028_l1IntegralOn μ { y | u < y 0 ∧ y 0 < v } f := fun u v huv => by
    let N := { y : Fin 1 → ℝ | y 0 = u } ∪ { y : Fin 1 → ℝ | y 0 = v }
    have hNm : N ∈ (TINT_DEF_00022_lebesgueSigma 1).sets :=
      (TINT_DEF_00022_lebesgueSigma 1).union_mem
        (by convert hIcc_m u u using 1; ext z; exact ⟨fun h => ⟨h.symm.le, h.le⟩, fun h => le_antisymm h.2 h.1⟩)
        (by convert hIcc_m v v using 1; ext z; exact ⟨fun h => ⟨h.symm.le, h.le⟩, fun h => le_antisymm h.2 h.1⟩)
    have hN0 : μ N = 0 := le_antisymm
      (le_trans ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _)
        (by change μ _ + μ _ ≤ 0; rw [hsing_0 u, hsing_0 v, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _)
    have hae : TINT_DEF_00027_AlmostEverywhere μ (fun y =>
        TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u < z 0 ∧ z 0 < v } y) =
        TINT_CNV_00002_mulMeasure (f y) (extIndicator { z | u ≤ z 0 ∧ z 0 ≤ v } y)) :=
      ⟨N, hNm, hN0, fun y hy => by
        have hne_u : y 0 ≠ u := fun h => hy (Or.inl h)
        have hne_v : y 0 ≠ v := fun h => hy (Or.inr h)
        have hiff : (u < y 0 ∧ y 0 < v) ↔ (u ≤ y 0 ∧ y 0 ≤ v) :=
          ⟨fun h => ⟨le_of_lt h.1, le_of_lt h.2⟩, fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hne_u), lt_of_le_of_ne h.2 hne_v⟩⟩
        have heq_ind : extIndicator { z | u < z 0 ∧ z 0 < v } y = extIndicator { z | u ≤ z 0 ∧ z 0 ≤ v } y := by
          unfold extIndicator TINT_DEF_00024_indicator
          by_cases h : u < y 0 ∧ y 0 < v
          · rw [if_pos (show y ∈ { z | u < z 0 ∧ z 0 < v } from h), if_pos (show y ∈ { z | u ≤ z 0 ∧ z 0 ≤ v } from hiff.mp h)]
          · rw [if_neg (show y ∉ { z | u < z 0 ∧ z 0 < v } from h), if_neg (show y ∉ { z | u ≤ z 0 ∧ z 0 ≤ v } from fun h' => h (hiff.mpr h'))]
        dsimp only; rw [heq_ind]⟩
    exact ((TINT_PRO_00033_ae_invariance μ (hfIcc_L1 u v)
      (extMeasurable_mul_extIndicator hf.1 (hIoo_m u v)) hae).2).symm
  have hderiv : ∀ x : ℝ, TINT_DEF_00041_IsLebesguePoint f (fun _ => x) →
      HasDerivAt F (extToReal (f (fun _ => x))) x := fun x hx => by
    let Epos : ℝ → Set (Fin 1 → ℝ) := fun h => { y | x < y 0 ∧ y 0 < x + h }
    let Eneg : ℝ → Set (Fin 1 → ℝ) := fun h => { y | x - h < y 0 ∧ y 0 < x }
    have hEpos_sn : TINT_DEF_00041_ShrinksNicely (fun _ => x) (1 / 2) Epos := by
      refine ⟨by norm_num, by norm_num, fun h hh => ⟨hIoo_m x (x + h), fun y hy => ?_, ?_⟩⟩
      · show TINT_DEF_00039_euclidDist y (fun _ => x) < h
        have hd : TINT_DEF_00039_euclidDist y (fun _ => x) = |y 0 - x| := by
          unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm
          simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
        rw [hd, abs_of_pos (by linarith [hy.1])]; linarith [hy.2]
      · rw [hb.2.2.1 (fun _ => x) h hh, hω1, pow_one, hIoo_vol x (x + h) (by linarith),
            ofReal_mul_nn' (by norm_num) (by linarith)]
        exact ofReal_mono_nn' (by linarith) (by linarith)
    have hEneg_sn : TINT_DEF_00041_ShrinksNicely (fun _ => x) (1 / 2) Eneg := by
      refine ⟨by norm_num, by norm_num, fun h hh => ⟨hIoo_m (x - h) x, fun y hy => ?_, ?_⟩⟩
      · show TINT_DEF_00039_euclidDist y (fun _ => x) < h
        have hd : TINT_DEF_00039_euclidDist y (fun _ => x) = |y 0 - x| := by
          unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm
          simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
        rw [hd, abs_of_neg (by linarith [hy.2])]; linarith [hy.1]
      · rw [hb.2.2.1 (fun _ => x) h hh, hω1, pow_one, hIoo_vol (x - h) x (by linarith),
            ofReal_mul_nn' (by norm_num) (by linarith)]
        exact ofReal_mono_nn' (by linarith) (by linarith)
    have hp_lim := (TINT_COR_00017_shrinking_nicely_diff (n := 1) le_rfl hf hx hEpos_sn).2
    have hn_lim := (TINT_COR_00017_shrinking_nicely_diff (n := 1) le_rfl hf hx hEneg_sn).2
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁b⟩ := hp_lim ε hε
    obtain ⟨δ₂, hδ₂, hδ₂b⟩ := hn_lim ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hne hhd => ?_⟩
    rw [Real.dist_eq, sub_zero] at hhd
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have ha : 0 < -h := by linarith
      have hlt : -h < δ₂ := lt_of_lt_of_le (by rwa [abs_of_neg hneg] at hhd) (min_le_right _ _)
      have hb2 := hδ₂b (-h) ha hlt
      have hvol : (μ (Eneg (-h))).toReal = -h := by
        rw [hIoo_vol (x - (-h)) x (by linarith), ofReal_of_nonneg' (by linarith)]; change x - (x - (-h)) = -h; ring
      rw [hvol] at hb2
      have hsub_F : F (x + h) - F x = -TINT_DEF_00028_l1IntegralOn μ (Eneg (-h)) f := by
        have h1 := hF_sub (x + h) x (by linarith)
        rw [hIcc_eq_Ioo (x + h) x (by linarith)] at h1
        have hEqE : Eneg (-h) = { y : Fin 1 → ℝ | x + h < y 0 ∧ y 0 < x } := by ext y; simp [Eneg, sub_neg_eq_add]
        rw [hEqE]; linarith
      rw [Real.dist_eq]
      change |h⁻¹ * (F (x + h) - F x) - extToReal (f (fun _ => x))| < ε
      rw [hsub_F, show h⁻¹ * -TINT_DEF_00028_l1IntegralOn μ (Eneg (-h)) f =
        1 / (-h) * TINT_DEF_00028_l1IntegralOn μ (Eneg (-h)) f by field_simp [ne_of_lt hneg]]
      exact hb2
    · have hlt : h < δ₁ := lt_of_lt_of_le (by rwa [abs_of_pos hpos] at hhd) (min_le_left _ _)
      have hb1 := hδ₁b h hpos hlt
      have hvol : (μ (Epos h)).toReal = h := by
        rw [hIoo_vol x (x + h) (by linarith), ofReal_of_nonneg' (by linarith)]; change (x + h) - x = h; ring
      rw [hvol] at hb1
      have hsub_F : F (x + h) - F x = TINT_DEF_00028_l1IntegralOn μ (Epos h) f := by
        have h1 := hF_sub x (x + h) (by linarith)
        rwa [hIcc_eq_Ioo x (x + h) (by linarith)] at h1
      rw [Real.dist_eq]
      change |h⁻¹ * (F (x + h) - F x) - extToReal (f (fun _ => x))| < ε
      rw [hsub_F, show h⁻¹ = 1 / h by exact (one_div h).symm]
      exact hb1
  refine ⟨hderiv, ?_⟩
  have hdiff := TINT_THM_00051_lebesgue_differentiation (n := 1) le_rfl hf
  refine ⟨{ x | TINT_DEF_00041_IsLebesguePoint f x }ᶜ,
    (TINT_DEF_00022_lebesgueSigma 1).compl_mem hdiff.1, hdiff.2.1, fun x hx => ?_⟩
  have hx' : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
  have hleb : TINT_DEF_00041_IsLebesguePoint f (fun _ => x 0) := by
    rw [← hx']; exact not_not.mp hx
  have hd := hderiv (x 0) hleb
  rwa [← hx'] at hd

/-! ### `TINT-CEX-00025` — Necesidad del encogimiento regular en `ℝ²` -/

/-- `TINT-CEX-00025`: Para `E₀ := {(x, y) ∈ [0, 1]² : 0 ≤ y ≤ x³} \ {(0, 0)}` y `f := 1_{E₀}`,
el origen `(0, 0)` es punto de Lebesgue de `f` con `f(0, 0) = 0`, pero sobre los rectángulos
excéntricos `R_k := [0, 1/(k+1)] × [0, 1/(k+1)³]` (que cumplen `R_k ⊆ B(0, 2/(k+1))`) se tiene
`prom_{R_k}(f) = 1/4 ↛ 0` y `λ₂(R_k) / λ₂(B(0, 2/(k+1))) = 1 / (4 ω₂ (k+1)²)`. -/
theorem TINT_CEX_00025_eccentric_rectangles_failure :
    let E₀ : Set (Fin 2 → ℝ) := { z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ (z 0) ^ 3 ∧ z ≠ 0 }
    let f : (Fin 2 → ℝ) → TINT_DEF_00015_ExtReal := extIndicator E₀
    let R : ℕ → Set (Fin 2 → ℝ) := fun k =>
      { z | 0 ≤ z 0 ∧ z 0 ≤ 1 / ((k + 1 : ℕ) : ℝ) ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 3 }
    let μ₂ := TINT_DEF_00022_lebesgueMeasure 2
    E₀ ∈ (TINT_DEF_00019_borelSigma 2).sets ∧
    TINT_DEF_00034_InLp μ₂ (.fin 1 le_rfl) f ∧
    TINT_DEF_00041_IsLebesguePoint f 0 ∧
    (∀ k : ℕ, R k ⊆ TINT_DEF_00039_euclidBall 0 (2 / ((k + 1 : ℕ) : ℝ)) ∧
      μ₂ (R k) = ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ 4) ∧
      (1 / (μ₂ (R k)).toReal) * TINT_DEF_00028_l1IntegralOn μ₂ (R k) f = 1 / 4 ∧
      (μ₂ (R k)).toReal / (μ₂ (TINT_DEF_00039_euclidBall 0 (2 / ((k + 1 : ℕ) : ℝ)))).toReal =
        1 / (4 * TINT_PRO_00048_omegaN 2 * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
  intro E₀ f R μ₂
  let E : Set (Fin 2 → ℝ) := { z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ (z 0) ^ 3 }
  have hE_closed : TINT_DEF_00018_IsClosedN E := by
    have hc : IsClosed E :=
      (isClosed_le continuous_const (continuous_apply 0)).inter
        ((isClosed_le (continuous_apply 0) continuous_const).inter
          ((isClosed_le continuous_const (continuous_apply 1)).inter
            (isClosed_le (continuous_apply 1) ((continuous_apply 0).pow 3))))
    intro z hz
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hz
    exact ⟨δ, hδ, fun y hy => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; simpa [Real.dist_eq] using hy i)⟩
  have hE_borel : E ∈ (TINT_DEF_00019_borelSigma 2).sets := by
    rw [← (TINT_PRO_00025_borel_generators_Rn 2).1]; exact fun _ hN => hN hE_closed
  have h0_borel : ({0} : Set (Fin 2 → ℝ)) ∈ (TINT_DEF_00019_borelSigma 2).sets := by
    rw [← (TINT_PRO_00025_borel_generators_Rn 2).1]
    refine fun _ hN => hN fun z hz => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_singleton.isOpen_compl z hz
    exact ⟨δ, hδ, fun y hy => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; simpa [Real.dist_eq] using hy i)⟩
  have hE0_borel : E₀ ∈ (TINT_DEF_00019_borelSigma 2).sets := by
    have heq : E₀ = E \ {0} := by ext z; simp [E₀, E, and_assoc]
    rw [heq]; exact (TINT_DEF_00019_borelSigma 2).sdiff_mem hE_borel h0_borel
  have hE0_leb : E₀ ∈ (TINT_DEF_00022_lebesgueSigma 2).sets :=
    TINT_THM_00025_borel_subset_lebesgue 2 hE0_borel
  have hf_L1 : TINT_DEF_00034_InLp μ₂ (.fin 1 le_rfl) f := by
    refine ⟨fun a => ?_, ?_⟩
    · have heq : { z | TINT_DEF_00015_ExtReal.finite a < f z } =
          if a < 0 then Set.univ else if a < 1 then E₀ else ∅ := by
        ext z; simp only [Set.mem_setOf_eq]
        by_cases hz : z ∈ E₀
        · have h1 : f z = .finite 1 := by simp [f, extIndicator, TINT_DEF_00024_indicator, hz]
          rw [h1]; by_cases ha0 : a < 0 <;> by_cases ha1 : a < 1 <;> simp [ha0, ha1, hz]
          exact not_lt.mpr (le_trans zero_le_one (le_of_not_gt ha1)) |> fun _ => by linarith
        · have h0 : f z = .finite 0 := by simp [f, extIndicator, TINT_DEF_00024_indicator, hz]
          rw [h0]; by_cases ha0 : a < 0 <;> by_cases ha1 : a < 1 <;> simp [ha0, ha1, hz]
      rw [heq]; split_ifs
      · exact (TINT_DEF_00022_lebesgueSigma 2).univ_mem
      · exact hE0_leb
      · exact (TINT_DEF_00022_lebesgueSigma 2).empty_mem
    · unfold TINT_DEF_00034_lpNorm; simp only [nnPow_one_right, one_div_one]
      have heq_a : (fun z => extAbs (f z)) = TINT_DEF_00024_nnIndicator E₀ := funext fun z => by
        by_cases hz : z ∈ E₀
        · have h1 : f z = .finite 1 := by simp [f, extIndicator, TINT_DEF_00024_indicator, hz]
          rw [h1]; simp only [TINT_DEF_00024_nnIndicator, if_pos hz, TratadoIntegracion.Chapter6.MeasurableFunctions.extAbs_finite]
          change TINT_DEF_00015_NNExtReal.finite |(1 : ℝ)| _ = .finite 1 _; congr 1; exact abs_one
        · have h0 : f z = .finite 0 := by simp [f, extIndicator, TINT_DEF_00024_indicator, hz]
          rw [h0]; simp only [TINT_DEF_00024_nnIndicator, if_neg hz, TratadoIntegracion.Chapter6.MeasurableFunctions.extAbs_finite]
          change TINT_DEF_00015_NNExtReal.finite |(0 : ℝ)| _ = .finite 0 _; congr 1; exact abs_zero
      rw [heq_a, nnIntegral_nnIndicator_ld μ₂ hE0_leb]
      have hsubQ : E₀ ⊆ TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1) := fun z hz i => by
        fin_cases i
        · exact ⟨hz.1, hz.2.1⟩
        · exact ⟨hz.2.2.1, le_trans hz.2.2.2.1 (pow_le_one₀ hz.1 hz.2.1)⟩
      have hQm : TINT_DEF_00018_closedBox (fun _ : Fin 2 => 0) (fun _ => 1) ∈ (TINT_DEF_00022_lebesgueSigma 2).sets :=
        TINT_THM_00025_borel_subset_lebesgue 2 (by
          rw [← (TINT_PRO_00025_borel_generators_Rn 2).1]
          refine fun _ hN => hN fun z hz => ?_
          have hne : ¬ (∀ i : Fin 2, 0 ≤ z i ∧ z i ≤ 1) := hz; push Not at hne; obtain ⟨i, hi⟩ := hne
          by_cases h0 : z i < 0
          · exact ⟨-z i, by linarith, fun y hy hyb => by have := hyb i; have := (abs_lt.mp (hy i)).2; linarith⟩
          · have h1 : 1 < z i := hi (le_of_not_gt h0)
            exact ⟨z i - 1, by linarith, fun y hy hyb => by have := hyb i; have := (abs_lt.mp (hy i)).1; linarith⟩)
      have hQvol : μ₂ (TINT_DEF_00018_closedBox (fun _ : Fin 2 => 0) (fun _ => 1)) = 1 := by
        have h := (TINT_THM_00025_box_vol (n := 2)).1 (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one)
        simp only [sub_zero, Finset.prod_const_one, ofReal_of_nonneg' zero_le_one] at h; exact h
      exact lt_of_le_of_lt ((TINT_PRO_00026_mono_and_sdiff μ₂ hE0_leb hQm hsubQ).2.1) (by rw [hQvol]; trivial)
  -- `μ₂(E₀ ∩ ([0, s] × [0, 1])) = s⁴ / 4` vía `TINT-PRO-00036`, Tonelli y TFC II para `x³`
  have hslice_vol : ∀ s : ℝ, 0 < s → s ≤ 1 →
      μ₂ (E₀ ∩ { z | 0 ≤ z 0 ∧ z 0 ≤ s ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 }) = ofReal (s ^ 4 / 4) := fun s hs hs1 => by
    let e := TINT_PRO_00036_prodEquiv 1 1
    let S_pair : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
      { p | 0 < p.1 0 ∧ p.1 0 ≤ s ∧ 0 ≤ p.2 0 ∧ p.2 0 ≤ (p.1 0) ^ 3 }
    have himg : e '' S_pair = E₀ ∩ { z | 0 ≤ z 0 ∧ z 0 ≤ s ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 } := by
      ext z; constructor
      · rintro ⟨p, hp, rfl⟩
        have h0 : e p 0 = p.1 0 := rfl
        have hcube_le : (p.1 0) ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hp.1) (le_trans hp.2.1 hs1)
        refine ⟨⟨le_of_lt hp.1, le_trans hp.2.1 hs1, hp.2.2.1, hp.2.2.2, ?_⟩,
          ⟨le_of_lt hp.1, hp.2.1, hp.2.2.1, le_trans hp.2.2.2 hcube_le⟩⟩
        intro hz0; have h0eq : e p 0 = 0 := congrFun hz0 0; rw [h0] at h0eq; linarith [hp.1]
      · rintro ⟨hzE, hzS⟩
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        have hx0_pos : 0 < z 0 := by
          by_contra hle; have hx0 : z 0 = 0 := le_antisymm (le_of_not_gt hle) hzE.1
          have hy0 : z 1 = 0 := le_antisymm (by have := hzE.2.2.2.1; rw [hx0] at this; norm_num at this; exact this) hzE.2.2.1
          exact hzE.2.2.2.2 (funext fun i => by fin_cases i <;> [exact hx0; exact hy0])
        exact ⟨hx0_pos, hzS.2.1, hzE.2.2.1, hzE.2.2.2.1⟩
    have hSpair_borel : S_pair ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma 1) (TINT_DEF_00019_borelSigma 1)).sets :=
      (TINT_PRO_00036_borel_product 1 1 S_pair).mpr (by
        rw [himg]; refine (TINT_DEF_00019_borelSigma 2).inter_mem hE0_borel (by
          rw [← (TINT_PRO_00025_borel_generators_Rn 2).1]
          refine fun _ hN => hN ?_
          have hc : IsClosed { z : Fin 2 → ℝ | 0 ≤ z 0 ∧ z 0 ≤ s ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 } :=
            (isClosed_le continuous_const (continuous_apply 0)).inter
              ((isClosed_le (continuous_apply 0) continuous_const).inter
                ((isClosed_le continuous_const (continuous_apply 1)).inter
                  (isClosed_le (continuous_apply 1) continuous_const)))
          intro z hz; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hz
          exact ⟨δ, hδ, fun y hy => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; simpa [Real.dist_eq] using hy i)⟩))
    have hμp := TINT_PRO_00036_borel_product_measure 1 1 S_pair hSpair_borel
    rw [himg] at hμp; rw [← hμp]
    let ν := TINT_PRO_00036_borelLebesgueMeasure 1
    have hν_sf : TINT_DEF_00020_IsSigmaFinite ν := borelLebesgueMeasure_isSigmaFinite 1
    have hTon := TINT_THM_00037_tonelli ν ν hν_sf hν_sf (nnMeasurable_nnIndicator_ld hSpair_borel)
    rw [← nnIntegral_nnIndicator_ld _ hSpair_borel, hTon.2.2.1]
    have hsec : ∀ x : Fin 1 → ℝ,
        TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX (TINT_DEF_00024_nnIndicator S_pair) x) =
        ofReal ((x 0) ^ 3) * TINT_DEF_00024_nnIndicator { x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ s } x := fun x => by
      by_cases hx : 0 < x 0 ∧ x 0 ≤ s
      · have hslice_eq : TINT_DEF_00031_funSectionX (TINT_DEF_00024_nnIndicator S_pair) x =
            TINT_DEF_00024_nnIndicator (TINT_DEF_00018_closedBox (fun _ : Fin 1 => 0) (fun _ => (x 0) ^ 3)) := funext fun y => by
          simp [TINT_DEF_00031_funSectionX, TINT_DEF_00024_nnIndicator, S_pair, hx, TINT_DEF_00018_closedBox, Fin.forall_fin_one]
        have hbox_b : TINT_DEF_00018_closedBox (fun _ : Fin 1 => 0) (fun _ => (x 0) ^ 3) ∈ (TINT_DEF_00019_borelSigma 1).sets := by
          rw [← (TINT_PRO_00025_borel_generators_Rn 1).1]
          refine fun _ hN => hN ?_
          have hc : IsClosed (TINT_DEF_00018_closedBox (fun _ : Fin 1 => 0) (fun _ => (x 0) ^ 3)) := by
            have heq : TINT_DEF_00018_closedBox (fun _ : Fin 1 => 0) (fun _ => (x 0) ^ 3) =
                { y : Fin 1 → ℝ | 0 ≤ y 0 ∧ y 0 ≤ (x 0) ^ 3 } := by ext y; simp [TINT_DEF_00018_closedBox, Fin.forall_fin_one]
            rw [heq]; exact (isClosed_le continuous_const (continuous_apply 0)).inter (isClosed_le (continuous_apply 0) continuous_const)
          intro z hz; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hz
          exact ⟨δ, hδ, fun y hy => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; simpa [Real.dist_eq] using hy i)⟩
        rw [hslice_eq, nnIntegral_nnIndicator_ld ν hbox_b]
        simp only [TINT_DEF_00024_nnIndicator, if_pos (show x ∈ { x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ s } from hx), mul_one]
        have hvol := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => 0) (fun _ => (x 0) ^ 3)
          (fun _ => pow_nonneg (le_of_lt hx.1) 3)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, sub_zero] at hvol
        exact hvol
      · have hslice_eq : TINT_DEF_00031_funSectionX (TINT_DEF_00024_nnIndicator S_pair) x = fun _ => 0 := funext fun y => by
          unfold TINT_DEF_00031_funSectionX TINT_DEF_00024_nnIndicator
          rw [if_neg (fun h => hx ⟨h.1, h.2.1⟩)]
        rw [hslice_eq, nnIntegral_zero_ld ν]
        unfold TINT_DEF_00024_nnIndicator
        rw [if_neg (show x ∉ { x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ s } from hx), mul_zero]
    rw [funext hsec]
    -- Evaluar `∫_{(0, s]} x³ dν(x) = s⁴ / 4` por sumas de Riemann inferiores/superiores en `[0, s]`
    refine le_antisymm ?_ ?_
    · -- Cota superior vía partición equidistante `P_m` de `[0, s]`
      have hle_m : ∀ m : ℕ, TINT_DEF_00026_nnIntegral ν
          (fun x => ofReal ((x 0) ^ 3) * TINT_DEF_00024_nnIndicator { x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ s } x) ≤
          ofReal (s ^ 4 / 4 + s ^ 4 / ((m + 1 : ℕ) : ℝ)) := fun m => by
        let M := m + 1
        let h : ℝ := s / (M : ℝ)
        have hMp : (0 : ℝ) < (M : ℝ) := by positivity
        have hh : 0 < h := div_pos hs hMp
        let B : ℕ → Set (Fin 1 → ℝ) := fun j => { x | (j : ℝ) * h < x 0 ∧ x 0 ≤ ((j + 1 : ℕ) : ℝ) * h }
        have hBm : ∀ j, B j ∈ (TINT_DEF_00019_borelSigma 1).sets := fun j => by
          have heq : B j = { x : Fin 1 → ℝ | (j : ℝ) * h < x 0 } ∩ { x : Fin 1 → ℝ | x 0 ≤ ((j + 1 : ℕ) : ℝ) * h } := rfl
          rw [heq]; refine (TINT_DEF_00019_borelSigma 1).inter_mem ?_ ?_
          · exact fun _ hN => hN (fun z hz =>
              ⟨z 0 - (j : ℝ) * h, by linarith [show (j : ℝ) * h < z 0 from hz],
               fun y hy => by have := (abs_lt.mp (hy 0)).1; change (j : ℝ) * h < y 0; linarith⟩)
          · rw [← (TINT_PRO_00025_borel_generators_Rn 1).1]
            exact fun _ hN => hN (fun z hz =>
              ⟨z 0 - ((j + 1 : ℕ) : ℝ) * h, by linarith [show ((j + 1 : ℕ) : ℝ) * h < z 0 from lt_of_not_ge hz],
               fun y hy hyb => by have := (abs_lt.mp (hy 0)).1; have : y 0 ≤ ((j + 1 : ℕ) : ℝ) * h := hyb; linarith⟩)
        have hBvol : ∀ j, ν (B j) = ofReal h := fun j => by
          have hsub : B j ⊆ TINT_DEF_00018_closedBox (fun _ => (j : ℝ) * h) (fun _ => ((j + 1 : ℕ) : ℝ) * h) := fun x hx i => by
            fin_cases i; exact ⟨le_of_lt hx.1, hx.2⟩
          have hsup : TINT_DEF_00018_openBox (fun _ => (j : ℝ) * h) (fun _ => ((j + 1 : ℕ) : ℝ) * h) ⊆ B j := fun x hx =>
            ⟨(hx 0).1, le_of_lt (hx 0).2⟩
          have h1 := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => (j : ℝ) * h) (fun _ => ((j + 1 : ℕ) : ℝ) * h)
            (fun _ => by push_cast; linarith)
          have h2 := (TINT_THM_00025_box_vol (n := 1)).2.1 (fun _ => (j : ℝ) * h) (fun _ => ((j + 1 : ℕ) : ℝ) * h)
            (fun _ => by push_cast; linarith)
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at h1 h2
          have hdif : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
          rw [hdif] at h1 h2
          exact le_antisymm
            (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono hsub) (le_of_eq h1))
            (le_trans (le_of_eq h2.symm) ((TINT_PRO_00027_lebesgueOuter 1).mono hsup))
        have hdom : ∀ x : Fin 1 → ℝ,
            ofReal ((x 0) ^ 3) * TINT_DEF_00024_nnIndicator { x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ s } x ≤
              ∑ j ∈ Finset.range M, ofReal ((((j + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B j) x := fun x => by
          by_cases hx : 0 < x 0 ∧ x 0 ≤ s
          · have hidx : ∃ j ∈ Finset.range M, x ∈ B j := by
              let j := Nat.ceil (x 0 / h) - 1
              have hpos_d : 0 < x 0 / h := div_pos hx.1 hh
              have hle_M : Nat.ceil (x 0 / h) ≤ M := Nat.ceil_le.mpr (by rw [div_le_iff₀ hh]; dsimp only [h]; field_simp; linarith [hx.2])
              have hge1 : 1 ≤ Nat.ceil (x 0 / h) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos_d)
              refine ⟨j, Finset.mem_range.mpr (by omega), ?_, ?_⟩
              · have : (j : ℝ) < x 0 / h := by
                  have hlt := Nat.lt_ceil.mp (show j < Nat.ceil (x 0 / h) by omega)
                  exact hlt
                rwa [lt_div_iff₀ hh] at this
              · have h1 : x 0 / h ≤ ((j + 1 : ℕ) : ℝ) := by
                  rw [show j + 1 = Nat.ceil (x 0 / h) by omega]; exact Nat.le_ceil _
                rwa [div_le_iff₀ hh] at h1
            obtain ⟨j₀, hj₀, hxj₀⟩ := hidx
            have hle_term : ofReal ((x 0) ^ 3) ≤ ofReal ((((j₀ + 1 : ℕ) : ℝ) * h) ^ 3) :=
              ofReal_mono_nn' (pow_nonneg (le_of_lt hx.1) 3) (pow_le_pow_left₀ (le_of_lt hx.1) hxj₀.2 3)
            simp only [TINT_DEF_00024_nnIndicator]
            rw [if_pos (show x ∈ { x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ s } from hx), mul_one]
            refine le_trans hle_term ?_
            have hsingle : ofReal ((((j₀ + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B j₀) x ≤
                ∑ j ∈ Finset.range M, ofReal ((((j + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B j) x := by
              have haux : ∀ (S : Finset ℕ) (a : ℕ) (g : ℕ → TINT_DEF_00015_NNExtReal), a ∈ S → g a ≤ ∑ j ∈ S, g j := fun S => by
                induction S using Finset.induction_on with
                | empty => intro a _ h; exact (Finset.notMem_empty a h).elim
                | @insert b T hb ih =>
                  intro a g ha
                  rw [Finset.sum_insert hb]
                  rcases Finset.mem_insert.mp ha with rfl | haT
                  · exact le_trans (le_of_eq (add_zero _).symm) (add_le_add' le_rfl (TINT_DEF_00015_NNExtReal.zero_le _))
                  · exact le_trans (ih a g haT) (le_trans (le_of_eq (zero_add _).symm) (add_le_add' (TINT_DEF_00015_NNExtReal.zero_le _) le_rfl))
              exact haux (Finset.range M) j₀ (fun j => ofReal ((((j + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B j) x) hj₀
            simpa only [TINT_DEF_00024_nnIndicator, if_pos hxj₀, mul_one] using hsingle
          · simp only [TINT_DEF_00024_nnIndicator]
            rw [if_neg (show x ∉ { x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ s } from hx), mul_zero]
            exact TINT_DEF_00015_NNExtReal.zero_le _
        have hsum_int : ∀ (S : Finset ℕ),
            TINT_DEF_00026_nnIntegral ν (fun x => ∑ j ∈ S, ofReal ((((j + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B j) x) =
              ∑ j ∈ S, ofReal ((((j + 1 : ℕ) : ℝ) * h) ^ 3 * h) := fun S => by
          induction S using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact nnIntegral_zero_ld ν
          | @insert j S hj ih =>
            have hcongr : (fun x => ∑ i ∈ insert j S, ofReal ((((i + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x) =
                fun x => (ofReal ((((j + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B j) x) +
                  ∑ i ∈ S, ofReal ((((i + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x :=
              funext fun x => Finset.sum_insert hj
            have hm_term : ∀ i, TINT_DEF_00023_NNMeasurable (TINT_DEF_00019_borelSigma 1)
                (fun x => ofReal ((((i + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x) :=
              fun i => nnMeasurable_mul (nnMeasurable_const _ _) (nnMeasurable_nnIndicator_ld (hBm i))
            have hm_sum : ∀ T : Finset ℕ, TINT_DEF_00023_NNMeasurable (TINT_DEF_00019_borelSigma 1)
                (fun x => ∑ i ∈ T, ofReal ((((i + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x) := fun T => by
              induction T using Finset.induction_on with
              | empty => simp only [Finset.sum_empty]; exact nnMeasurable_const _ 0
              | @insert a T ha ihT =>
                have : (fun x => ∑ i ∈ insert a T, ofReal ((((i + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x) =
                    fun x => (ofReal ((((a + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B a) x) +
                      ∑ i ∈ T, ofReal ((((i + 1 : ℕ) : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x :=
                  funext fun x => Finset.sum_insert ha
                rw [this]; exact nnMeasurable_add (hm_term a) ihT
            rw [hcongr, (TINT_COR_00007_add_and_linear ν (hm_term j) (hm_sum S)).1,
                Finset.sum_insert hj, ih]
            congr 1
            change TINT_DEF_00026_nnIntegralOn ν (B j) (fun _ => ofReal ((((j + 1 : ℕ) : ℝ) * h) ^ 3)) = _
            rw [nnIntegralOn_const_eq ν (hBm j) (by positivity), hBvol j,
                ofReal_mul_nn' (by positivity) (le_of_lt hh)]
        have hstep := le_trans ((TINT_PRO_00032_mono_homog_null ν _ _).1 hdom) (le_of_eq (hsum_int (Finset.range M)))
        have hsum_real : ∑ j ∈ Finset.range M, ofReal ((((j + 1 : ℕ) : ℝ) * h) ^ 3 * h) =
            ofReal (h ^ 4 * ∑ j ∈ Finset.range M, (((j + 1 : ℕ) : ℝ) ^ 3)) := by
          have hs_eq : ∀ S : Finset ℕ, ∑ j ∈ S, ofReal ((((j + 1 : ℕ) : ℝ) * h) ^ 3 * h) =
              ofReal (∑ j ∈ S, ((((j + 1 : ℕ) : ℝ) * h) ^ 3 * h)) := fun S => by
            induction S using Finset.induction_on with
            | empty => simp only [Finset.sum_empty, ofReal_zero_eq]
            | @insert j S hj ih =>
              rw [Finset.sum_insert hj, Finset.sum_insert hj, ih,
                  ofReal_add_nn' (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)]
          rw [hs_eq]; exact congrArg ofReal (by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring)
        rw [hsum_real] at hstep
        refine le_trans hstep (ofReal_mono_nn' (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) ?_)
        have hcubes : ∑ j ∈ Finset.range M, (((j + 1 : ℕ) : ℝ) ^ 3) = ((M : ℝ) * (M + 1) / 2) ^ 2 := by
          clear * -
          induction M with
          | zero => simp
          | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        rw [hcubes]
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_pos m
        dsimp only [h]
        have hcalc : (s / (M : ℝ)) ^ 4 * (((M : ℝ) * ((M : ℝ) + 1) / 2) ^ 2) =
            s ^ 4 / 4 + s ^ 4 / (2 * (M : ℝ)) + s ^ 4 / (4 * (M : ℝ) ^ 2) := by
          field_simp; ring
        rw [hcalc]
        have h1 : s ^ 4 / (4 * (M : ℝ) ^ 2) ≤ s ^ 4 / (4 * (M : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        have h2 : s ^ 4 / (2 * (M : ℝ)) + s ^ 4 / (4 * (M : ℝ)) ≤ s ^ 4 / (M : ℝ) := by
          have : s ^ 4 / (2 * (M : ℝ)) + s ^ 4 / (4 * (M : ℝ)) = 3 / 4 * (s ^ 4 / (M : ℝ)) := by ring
          rw [this]; linarith [div_pos (pow_pos hs 4) hMp]
        linarith
      cases hval : TINT_DEF_00026_nnIntegral ν _ with
      | posInf =>
        have h := hle_m 0; rw [hval, ofReal_of_nonneg' (by positivity)] at h; exact False.elim h
      | finite t ht =>
        rw [ofReal_of_nonneg' (by positivity)]
        show t ≤ s ^ 4 / 4
        by_contra hgt
        obtain ⟨m, hm⟩ := exists_nat_gt (s ^ 4 / (t - s ^ 4 / 4))
        have h := hle_m m; rw [hval, ofReal_of_nonneg' (by positivity)] at h
        have hsm : s ^ 4 / ((m + 1 : ℕ) : ℝ) < t - s ^ 4 / 4 := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : s ^ 4 / (t - s ^ 4 / 4) < ((m + 1 : ℕ) : ℝ) := lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
          have := (div_lt_iff₀ (by linarith : 0 < t - s ^ 4 / 4)).mp h1; linarith
        linarith [show t ≤ s ^ 4 / 4 + s ^ 4 / ((m + 1 : ℕ) : ℝ) from h]
    · -- Cota inferior vía suma inferior equidistante `P_m`
      have hge_m : ∀ m : ℕ, 4 ≤ m + 1 → ofReal (s ^ 4 / 4 - s ^ 4 / ((m + 1 : ℕ) : ℝ)) ≤
          TINT_DEF_00026_nnIntegral ν
            (fun x => ofReal ((x 0) ^ 3) * TINT_DEF_00024_nnIndicator { x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ s } x) := fun m hm4 => by
        let M := m + 1
        let h : ℝ := s / (M : ℝ)
        have hMp : (0 : ℝ) < (M : ℝ) := by positivity
        have hh : 0 < h := div_pos hs hMp
        let B : ℕ → Set (Fin 1 → ℝ) := fun j => { x | (j : ℝ) * h < x 0 ∧ x 0 ≤ ((j + 1 : ℕ) : ℝ) * h }
        have hBm : ∀ j, B j ∈ (TINT_DEF_00019_borelSigma 1).sets := fun j =>
          (TINT_DEF_00019_borelSigma 1).inter_mem
            (fun _ hN => hN (fun z hz =>
              ⟨z 0 - (j : ℝ) * h, by linarith [show (j : ℝ) * h < z 0 from hz],
               fun y hy => by have := (abs_lt.mp (hy 0)).1; change (j : ℝ) * h < y 0; linarith⟩))
            (by
              rw [← (TINT_PRO_00025_borel_generators_Rn 1).1]
              exact fun _ hN => hN (fun z hz =>
                ⟨z 0 - ((j + 1 : ℕ) : ℝ) * h, by linarith [show ((j + 1 : ℕ) : ℝ) * h < z 0 from lt_of_not_ge hz],
                 fun y hy hyb => by have := (abs_lt.mp (hy 0)).1; have : y 0 ≤ ((j + 1 : ℕ) : ℝ) * h := hyb; linarith⟩))
        have hBvol : ∀ j, ν (B j) = ofReal h := fun j => by
          have hsub : B j ⊆ TINT_DEF_00018_closedBox (fun _ => (j : ℝ) * h) (fun _ => ((j + 1 : ℕ) : ℝ) * h) := fun x hx i => by
            fin_cases i; exact ⟨le_of_lt hx.1, hx.2⟩
          have hsup : TINT_DEF_00018_openBox (fun _ => (j : ℝ) * h) (fun _ => ((j + 1 : ℕ) : ℝ) * h) ⊆ B j := fun x hx =>
            ⟨(hx 0).1, le_of_lt (hx 0).2⟩
          have h1 := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => (j : ℝ) * h) (fun _ => ((j + 1 : ℕ) : ℝ) * h)
            (fun _ => by push_cast; linarith)
          have h2 := (TINT_THM_00025_box_vol (n := 1)).2.1 (fun _ => (j : ℝ) * h) (fun _ => ((j + 1 : ℕ) : ℝ) * h)
            (fun _ => by push_cast; linarith)
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at h1 h2
          have hdif : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
          rw [hdif] at h1 h2
          exact le_antisymm
            (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono hsub) (le_of_eq h1))
            (le_trans (le_of_eq h2.symm) ((TINT_PRO_00027_lebesgueOuter 1).mono hsup))
        have hlow : ∀ x : Fin 1 → ℝ,
            ∑ j ∈ Finset.range M, ofReal (((j : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B j) x ≤
              ofReal ((x 0) ^ 3) * TINT_DEF_00024_nnIndicator { x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ s } x := fun x => by
          by_cases hx : ∃ j ∈ Finset.range M, x ∈ B j
          · obtain ⟨j₀, hj₀, hxj₀⟩ := hx
            have hsum_eq : ∑ j ∈ Finset.range M, ofReal (((j : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B j) x =
                ofReal (((j₀ : ℝ) * h) ^ 3) := by
              rw [Finset.sum_eq_single j₀]
              · simp only [TINT_DEF_00024_nnIndicator, if_pos hxj₀, mul_one]
              · intro j _ hjne
                have hnot : x ∉ B j := fun hxj => by
                  rcases lt_or_gt_of_ne hjne with hlt | hgt
                  · have : ((j + 1 : ℕ) : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
                    nlinarith [hxj.2, hxj₀.1]
                  · have : ((j₀ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
                    nlinarith [hxj₀.2, hxj.1]
                simp only [TINT_DEF_00024_nnIndicator, if_neg hnot, mul_zero]
              · intro hnot; exact (hnot hj₀).elim
            have hx_in : 0 < x 0 ∧ x 0 ≤ s := by
              refine ⟨lt_of_le_of_lt (by positivity) hxj₀.1, le_trans hxj₀.2 ?_⟩
              have hjle : ((j₀ + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj₀)
              calc ((j₀ + 1 : ℕ) : ℝ) * h ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hjle (le_of_lt hh)
                _ = s := by dsimp only [h]; field_simp
            rw [hsum_eq]; simp only [TINT_DEF_00024_nnIndicator]
            rw [if_pos (show x ∈ { x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 ≤ s } from hx_in), mul_one]
            exact ofReal_mono_nn' (by positivity) (pow_le_pow_left₀ (by positivity) (le_of_lt hxj₀.1) 3)
          · push Not at hx
            rw [Finset.sum_eq_zero fun j hj => by simp only [TINT_DEF_00024_nnIndicator, if_neg (hx j hj), mul_zero]]
            exact TINT_DEF_00015_NNExtReal.zero_le _
        have hsum_int : ∀ (S : Finset ℕ),
            TINT_DEF_00026_nnIntegral ν (fun x => ∑ j ∈ S, ofReal (((j : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B j) x) =
              ∑ j ∈ S, ofReal (((j : ℝ) * h) ^ 3 * h) := fun S => by
          induction S using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact nnIntegral_zero_ld ν
          | @insert j S hj ih =>
            have hcongr : (fun x => ∑ i ∈ insert j S, ofReal (((i : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x) =
                fun x => (ofReal (((j : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B j) x) +
                  ∑ i ∈ S, ofReal (((i : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x :=
              funext fun x => Finset.sum_insert hj
            have hm_term : ∀ i : ℕ, TINT_DEF_00023_NNMeasurable (TINT_DEF_00019_borelSigma 1)
                (fun x => ofReal (((i : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x) :=
              fun i => nnMeasurable_mul (nnMeasurable_const _ _) (nnMeasurable_nnIndicator_ld (hBm i))
            have hm_sum : ∀ T : Finset ℕ, TINT_DEF_00023_NNMeasurable (TINT_DEF_00019_borelSigma 1)
                (fun x => ∑ i ∈ T, ofReal (((i : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x) := fun T => by
              induction T using Finset.induction_on with
              | empty => simp only [Finset.sum_empty]; exact nnMeasurable_const _ 0
              | @insert a T ha ihT =>
                have : (fun x => ∑ i ∈ insert a T, ofReal (((i : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x) =
                    fun x => (ofReal (((a : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B a) x) +
                      ∑ i ∈ T, ofReal (((i : ℝ) * h) ^ 3) * TINT_DEF_00024_nnIndicator (B i) x :=
                  funext fun x => Finset.sum_insert ha
                rw [this]; exact nnMeasurable_add (hm_term a) ihT
            rw [hcongr, (TINT_COR_00007_add_and_linear ν (hm_term j) (hm_sum S)).1,
                Finset.sum_insert hj, ih]
            congr 1
            change TINT_DEF_00026_nnIntegralOn ν (B j) (fun _ => ofReal (((j : ℝ) * h) ^ 3)) = _
            rw [nnIntegralOn_const_eq ν (hBm j) (by positivity), hBvol j,
                ofReal_mul_nn' (by positivity) (le_of_lt hh)]
        have hstep := le_trans (le_of_eq (hsum_int (Finset.range M)).symm) ((TINT_PRO_00032_mono_homog_null ν _ _).1 hlow)
        have hsum_real : ∑ j ∈ Finset.range M, ofReal (((j : ℝ) * h) ^ 3 * h) =
            ofReal (h ^ 4 * ∑ j ∈ Finset.range M, ((j : ℝ) ^ 3)) := by
          have hs_eq : ∀ S : Finset ℕ, ∑ j ∈ S, ofReal (((j : ℝ) * h) ^ 3 * h) =
              ofReal (∑ j ∈ S, (((j : ℝ) * h) ^ 3 * h)) := fun S => by
            induction S using Finset.induction_on with
            | empty => simp only [Finset.sum_empty, ofReal_zero_eq]
            | @insert j S hj ih =>
              rw [Finset.sum_insert hj, Finset.sum_insert hj, ih,
                  ofReal_add_nn' (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)]
          rw [hs_eq]; exact congrArg ofReal (by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring)
        rw [hsum_real] at hstep
        refine le_trans ?_ hstep
        refine ofReal_mono_nn' ?_ ?_
        · have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm4
          have : s ^ 4 / (M : ℝ) ≤ s ^ 4 / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hM4
          linarith
        · have hcubes : ∑ j ∈ Finset.range M, ((j : ℝ) ^ 3) = (((M : ℝ) - 1) * (M : ℝ) / 2) ^ 2 := by
            clear * -
            induction M with
            | zero => simp
            | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
          rw [hcubes]; dsimp only [h]
          have hcalc : (s / (M : ℝ)) ^ 4 * ((((M : ℝ) - 1) * (M : ℝ) / 2) ^ 2) =
              s ^ 4 / 4 - s ^ 4 / (2 * (M : ℝ)) + s ^ 4 / (4 * (M : ℝ) ^ 2) := by
            field_simp; ring
          rw [hcalc]
          have h1 : 0 ≤ s ^ 4 / (4 * (M : ℝ) ^ 2) := by positivity
          have h2 : s ^ 4 / (2 * (M : ℝ)) ≤ s ^ 4 / (M : ℝ) := by
            field_simp; nlinarith [pow_pos hs 4]
          linarith
      cases hval : TINT_DEF_00026_nnIntegral ν _ with
      | posInf => rw [ofReal_of_nonneg' (by positivity)]; trivial
      | finite t ht =>
        rw [ofReal_of_nonneg' (by positivity)]
        show s ^ 4 / 4 ≤ t
        by_contra hlt
        obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (s ^ 4 / (s ^ 4 / 4 - t)))
        have hm4 : (4 : ℝ) < ((m + 1 : ℕ) : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_trans hm (by exact_mod_cast Nat.lt_succ_self m))
        have h := hge_m m (by exact_mod_cast le_of_lt hm4); rw [hval, ofReal_of_nonneg' (by
          have : s ^ 4 / ((m + 1 : ℕ) : ℝ) < s ^ 4 / 4 := div_lt_div_of_pos_left (pow_pos hs 4) (by norm_num) hm4
          linarith)] at h
        have hsm : s ^ 4 / ((m + 1 : ℕ) : ℝ) < s ^ 4 / 4 - t := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : s ^ 4 / (s ^ 4 / 4 - t) < ((m + 1 : ℕ) : ℝ) :=
            lt_of_le_of_lt (le_max_right _ _) (lt_trans hm (by exact_mod_cast Nat.lt_succ_self m))
          have := (div_lt_iff₀ (by linarith : 0 < s ^ 4 / 4 - t)).mp h1; linarith
        linarith [show s ^ 4 / 4 - s ^ 4 / ((m + 1 : ℕ) : ℝ) ≤ t from h]
  -- `(0, 0) ∈ Leb(f)`
  have h0_leb : TINT_DEF_00041_IsLebesguePoint f 0 := by
    have hf0 : f 0 = .finite 0 := by simp [f, extIndicator, TINT_DEF_00024_indicator, E₀]
    refine ⟨by rw [hf0]; trivial, fun ε hε => ?_⟩
    have hb2 := TINT_PRO_00048_ball_volume_and_doubling (n := 2) (by omega)
    have hω2 : 0 < TINT_PRO_00048_omegaN 2 := hb2.2.1.2.2
    let δ := min 1 (4 * TINT_PRO_00048_omegaN 2 * ε)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
    have hr1 : r ≤ 1 := le_of_lt (lt_of_lt_of_le hrδ (min_le_left _ _))
    have hsub : E₀ ∩ TINT_DEF_00039_euclidBall 0 r ⊆ E₀ ∩ { z | 0 ≤ z 0 ∧ z 0 ≤ r ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 } := fun z ⟨hzE, hzB⟩ => by
      have hd : TINT_DEF_00039_euclidNorm z < r := by
        have h : TINT_DEF_00039_euclidDist z 0 < r := hzB; rwa [euclidDist_zero_eq_norm] at h
      have hcoord : z 0 ≤ TINT_DEF_00039_euclidNorm z :=
        le_trans (le_abs_self (z 0)) (le_trans (Finset.le_sup' (f := fun i => |z i|) (Finset.mem_univ 0))
          ((TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := 2)).2.2.2.2.1 z).1)
      exact ⟨hzE, hzE.1, le_of_lt (lt_of_le_of_lt hcoord hd), hzE.2.2.1, le_trans hzE.2.2.2.1 (pow_le_one₀ hzE.1 hzE.2.1)⟩
    unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr]
    have heq_int : TINT_DEF_00026_nnIntegralOn μ₂ (TINT_DEF_00039_euclidBall 0 r)
        (fun y => extAbs (match f y with
          | .finite t => .finite (t - extToReal (f 0))
          | .posInf => .posInf
          | .negInf => .negInf)) = μ₂ (E₀ ∩ TINT_DEF_00039_euclidBall 0 r) := by
      have h1 : (fun y => extAbs (match f y with
          | .finite t => .finite (t - extToReal (f 0))
          | .posInf => .posInf
          | .negInf => .negInf) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 r) y) =
          TINT_DEF_00024_nnIndicator (E₀ ∩ TINT_DEF_00039_euclidBall 0 r) := funext fun y => by
        rw [hf0]
        by_cases hyE : y ∈ E₀ <;> by_cases hyB : y ∈ TINT_DEF_00039_euclidBall 0 r
        · simp only [f, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hyE, if_pos hyB, if_pos (show y ∈ E₀ ∩ TINT_DEF_00039_euclidBall 0 r from ⟨hyE, hyB⟩), extToReal, sub_zero, TratadoIntegracion.Chapter6.MeasurableFunctions.extAbs_finite, mul_one]
          change TINT_DEF_00015_NNExtReal.finite |(1 : ℝ)| _ = .finite 1 _; congr 1; exact abs_one
        · simp only [f, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hyE, if_neg hyB, if_neg (show y ∉ E₀ ∩ TINT_DEF_00039_euclidBall 0 r from fun h => hyB h.2), mul_zero]
        · simp only [f, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hyE, if_pos hyB, if_neg (show y ∉ E₀ ∩ TINT_DEF_00039_euclidBall 0 r from fun h => hyE h.1), extToReal, sub_zero, TratadoIntegracion.Chapter6.MeasurableFunctions.extAbs_finite, mul_one]
          change TINT_DEF_00015_NNExtReal.finite |(0 : ℝ)| _ = .finite 0 _; congr 1; exact abs_zero
        · simp only [f, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hyE, if_neg hyB, if_neg (show y ∉ E₀ ∩ TINT_DEF_00039_euclidBall 0 r from fun h => hyE h.1), mul_zero]
      unfold TINT_DEF_00026_nnIntegralOn; rw [h1]
      exact nnIntegral_nnIndicator_ld μ₂ ((TINT_DEF_00022_lebesgueSigma 2).inter_mem hE0_leb (hb2.1 0 r).1)
    rw [heq_int]
    have hle_slice : μ₂ (E₀ ∩ TINT_DEF_00039_euclidBall 0 r) ≤ ofReal (r ^ 4 / 4) := by
      rw [← hslice_vol r hr hr1]
      exact (TINT_PRO_00027_lebesgueOuter 2).mono hsub
    refine lt_of_le_of_lt (nn_mul_mono_right' hle_slice) ?_
    rw [ofReal_mul_nn' (by positivity) (by positivity),
        ofReal_of_nonneg' (by positivity), ofReal_of_nonneg' (le_of_lt hε)]
    have hsimp : 1 / (TINT_PRO_00048_omegaN 2 * r ^ 2) * (r ^ 4 / 4) = r ^ 2 / (4 * TINT_PRO_00048_omegaN 2) := by
      field_simp [ne_of_gt hω2, ne_of_gt hr]
    change 1 / (TINT_PRO_00048_omegaN 2 * r ^ 2) * (r ^ 4 / 4) < ε
    rw [hsimp, div_lt_iff₀ (by positivity)]
    have hr_lt : r < 4 * TINT_PRO_00048_omegaN 2 * ε := lt_of_lt_of_le hrδ (min_le_right _ _)
    nlinarith
  refine ⟨hE0_borel, hf_L1, h0_leb, fun k => ?_⟩
  let s : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_le1 : s ≤ 1 := by
    dsimp only [s]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos k
  have hR_sub : R k ⊆ TINT_DEF_00039_euclidBall 0 (2 * s) := fun z hz => by
    show TINT_DEF_00039_euclidDist z 0 < 2 * s
    rw [euclidDist_zero_eq_norm]
    have heq_inf : TINT_DEF_00039_euclidNorm z ≤ Real.sqrt 2 * s := by
      have h1 := ((TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := 2)).2.2.2.2.1 z).2
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 => |z i|) ≤ s := by
        refine Finset.sup'_le _ _ fun i _ => ?_
        fin_cases i
        · show |z 0| ≤ s; rw [abs_of_nonneg hz.1]; exact hz.2.1
        · show |z 1| ≤ s; rw [abs_of_nonneg hz.2.2.1]
          have hs3 : 1 / ((k + 1 : ℕ) : ℝ) ^ 3 = s ^ 3 := by dsimp only [s]; ring
          exact le_trans hz.2.2.2 (by rw [hs3]; exact le_trans (pow_le_pow_of_le_one hs_pos.le hs_le1 (by omega : 1 ≤ 3)) (by rw [pow_one]))
      exact le_trans h1 (by
        have hsqrt : Real.sqrt ((2 : ℕ) : ℝ) = Real.sqrt 2 := by norm_num
        rw [hsqrt]; exact mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg 2))
    have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  have hR_vol : μ₂ (R k) = ofReal (1 / ((k + 1 : ℕ) : ℝ) ^ 4) := by
    have heq : R k = TINT_DEF_00018_closedBox (fun _ => 0) (fun i => if i = 0 then s else s ^ 3) := by
      ext z; simp [R, TINT_DEF_00018_closedBox, Fin.forall_fin_two, s, and_assoc]
    rw [heq]
    have hvol := (TINT_THM_00025_box_vol (n := 2)).1 (fun _ => 0) (fun i => if i = 0 then s else s ^ 3)
      (fun i => by fin_cases i <;> positivity)
    simp only [sub_zero, Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero] at hvol
    have hμ_eq : μ₂ (TINT_DEF_00018_closedBox (fun _ => 0) (fun i => if i = 0 then s else s ^ 3)) =
        TINT_PRO_00027_lebesgueOuter 2 (TINT_DEF_00018_closedBox (fun _ => 0) (fun i => if i = 0 then s else s ^ 3)) := rfl
    rw [hμ_eq, hvol]; exact congrArg ofReal (by dsimp only [s]; field_simp)
  have hER_eq : E₀ ∩ R k = E₀ ∩ { z | 0 ≤ z 0 ∧ z 0 ≤ s ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 } := by
    ext z; constructor
    · rintro ⟨hzE, hzR⟩
      have h1_le : 1 / ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by exact_mod_cast Nat.succ_pos k)
      exact ⟨hzE, hzR.1, hzR.2.1, hzR.2.2.1, le_trans hzR.2.2.2 h1_le⟩
    · rintro ⟨hzE, hzS⟩
      have hcube : (z 0) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hzS.1 hzS.2.1 3
      exact ⟨hzE, hzS.1, hzS.2.1, hzS.2.2.1, le_trans hzE.2.2.2.1 (by rw [show s ^ 3 = 1 / ((k + 1 : ℕ) : ℝ) ^ 3 by dsimp only [s]; ring] at hcube; exact hcube)⟩
  have hER_vol : μ₂ (E₀ ∩ R k) = ofReal (1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 4)) := by
    rw [hER_eq, hslice_vol s hs_pos hs_le1]; exact congrArg ofReal (by dsimp only [s]; field_simp)
  have hR_m : R k ∈ (TINT_DEF_00022_lebesgueSigma 2).sets :=
    TINT_THM_00025_borel_subset_lebesgue 2 (by
      rw [← (TINT_PRO_00025_borel_generators_Rn 2).1]
      refine fun _ hN => hN ?_
      have hc : IsClosed (R k) :=
        (isClosed_le continuous_const (continuous_apply 0)).inter
          ((isClosed_le (continuous_apply 0) continuous_const).inter
            ((isClosed_le continuous_const (continuous_apply 1)).inter
              (isClosed_le (continuous_apply 1) continuous_const)))
      intro z hz; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hz
      exact ⟨δ, hδ, fun y hy => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; simpa [Real.dist_eq] using hy i)⟩)
  have havg_eq : (1 / (μ₂ (R k)).toReal) * TINT_DEF_00028_l1IntegralOn μ₂ (R k) f = 1 / 4 := by
    have hint_eq : TINT_DEF_00028_l1IntegralOn μ₂ (R k) f = 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 4) := by
      unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
      have hneg0 : TINT_DEF_00026_nnIntegral μ₂ (fun y => extNegPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator (R k) y))) = 0 := by
        have hz : (fun y => extNegPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator (R k) y))) = fun _ => 0 := funext fun y => by
          by_cases h1 : y ∈ E₀ <;> by_cases h2 : y ∈ R k
          · simp only [f, extIndicator, TINT_DEF_00024_indicator, if_pos h1, if_pos h2, mulMeasure_one_ld, extNegPart_finite, max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num), ofReal_zero_eq]
          · simp only [f, extIndicator, TINT_DEF_00024_indicator, if_pos h1, if_neg h2, mulMeasure_zero_ld, extNegPart_zero_ld]
          · simp only [f, extIndicator, TINT_DEF_00024_indicator, if_neg h1, if_pos h2, mulMeasure_one_ld, extNegPart_zero_ld]
          · simp only [f, extIndicator, TINT_DEF_00024_indicator, if_neg h1, if_neg h2, mulMeasure_zero_ld, extNegPart_zero_ld]
        rw [hz]; exact nnIntegral_zero_ld μ₂
      have hpos_eq : (fun y => extPosPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator (R k) y))) = TINT_DEF_00024_nnIndicator (E₀ ∩ R k) := funext fun y => by
        by_cases h1 : y ∈ E₀ <;> by_cases h2 : y ∈ R k
        · simp only [f, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, Set.mem_inter_iff, if_pos h1, if_pos h2, if_pos (And.intro h1 h2), mulMeasure_one_ld, extPosPart_finite, max_eq_left (show (0 : ℝ) ≤ 1 by norm_num)]; exact ofReal_of_nonneg' zero_le_one
        · simp only [f, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, Set.mem_inter_iff, if_pos h1, if_neg h2, mulMeasure_zero_ld, extPosPart_zero_ld, if_neg (show ¬ (y ∈ E₀ ∧ y ∈ R k) from fun h => h2 h.2)]
        · simp only [f, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, Set.mem_inter_iff, if_neg h1, if_pos h2, mulMeasure_one_ld, extPosPart_zero_ld, if_neg (show ¬ (y ∈ E₀ ∧ y ∈ R k) from fun h => h1 h.1)]
        · simp only [f, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, Set.mem_inter_iff, if_neg h1, if_neg h2, mulMeasure_zero_ld, extPosPart_zero_ld, if_neg (show ¬ (y ∈ E₀ ∧ y ∈ R k) from fun h => h1 h.1)]
      rw [hneg0, hpos_eq, nnIntegral_nnIndicator_ld μ₂ ((TINT_DEF_00022_lebesgueSigma 2).inter_mem hE0_leb hR_m), hER_vol,
          ofReal_of_nonneg' (by positivity)]
      exact sub_zero _
    rw [hint_eq, hR_vol, ofReal_of_nonneg' (by positivity)]
    change 1 / (1 / ((k + 1 : ℕ) : ℝ) ^ 4) * (1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 4)) = 1 / 4
    have hpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hb2 := TINT_PRO_00048_ball_volume_and_doubling (n := 2) (by omega)
  have hω2 : 0 < TINT_PRO_00048_omegaN 2 := hb2.2.1.2.2
  have hratio : (μ₂ (R k)).toReal / (μ₂ (TINT_DEF_00039_euclidBall 0 (2 / ((k + 1 : ℕ) : ℝ)))).toReal =
      1 / (4 * TINT_PRO_00048_omegaN 2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [hR_vol, hb2.2.2.1 0 (2 / ((k + 1 : ℕ) : ℝ)) (by positivity),
        ofReal_of_nonneg' (by positivity), ofReal_of_nonneg' (by positivity)]
    change (1 / ((k + 1 : ℕ) : ℝ) ^ 4) / (TINT_PRO_00048_omegaN 2 * (2 / ((k + 1 : ℕ) : ℝ)) ^ 2) = _
    have hpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [ne_of_gt hω2]; ring
  exact ⟨by convert hR_sub using 1; dsimp only [s]; ring, hR_vol, havg_eq, hratio⟩

end TratadoIntegracion.Chapter9.LebesgueDifferentiation
