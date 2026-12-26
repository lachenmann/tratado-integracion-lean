/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TratadoIntegracion.Chapter2.FTC
import TratadoIntegracion.Chapter4.Volterra
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter10.BoundedVariationLebesgue
import TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
import TratadoIntegracion.Chapter10.LebesgueFTC

/-!
# Capítulo 12 (§12.2) — Obstrucción absoluta y familia oscilante `F_{α,β}`

Formalización fiel (`TINT-LEAN-0013`, Fase 1/2) de:
- `TINT-THM-00065` (§12.2.1): equivalencia triple entre `F' ∈ ℒ¹([a, b])`, `F ∈ BV([a, b])` y
  `F ∈ AC([a, b])` para funciones derivables en todo `[a, b]`, e imposibilidad para toda integral
  lineal monótona y absoluta que extienda a la integral de Riemann.
- `TINT-EXA-00006` (§12.2.2): familia biparamétrica oscilante `F_{α,β}(x) = x^α sin(x^{-β})`.
- `TINT-CEX-00033` (§12.2.3): clasificación exacta de `F_{α,β}` en los tres regímenes del
  primer cuadrante `(0, +∞)²`.

Aislamiento fundacional (`DQA-18`): 100 % libre de `AC` pleno y de `DC`; solo `none` y `AC_omega`.
-/

noncomputable section

open scoped Topology symmDiff
open Filter

namespace TratadoIntegracion.Chapter12.AbsoluteObstruction

open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.FTC
open TratadoIntegracion.Chapter3.RiemannStieltjes
open TratadoIntegracion.Chapter4.Volterra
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
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter10.BoundedVariationLebesgue
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
open TratadoIntegracion.Chapter10.LebesgueFTC

/-! ### Lemas auxiliares locales (libres de Vitali y de `AC` pleno) -/

/-- Indicador multiplicativo en `[0, +∞]`. -/
def nnMulIndicator {X : Type*} (E : Set X) (f : X → TINT_DEF_00015_NNExtReal) (x : X) :
    TINT_DEF_00015_NNExtReal :=
  f x * TINT_DEF_00024_nnIndicator E x

/-- Medibilidad en `[0, +∞]` de una función simple `SimpleNNFun`. -/
lemma nnMeasurable_simple_1D (s : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D) :
    TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D s.toNNFun :=
  fun r => s.measurable r

/-- Medibilidad real de una función simple `SimpleNNFun`. -/
lemma realMeasurable_simple_1D (s : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D) :
    TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D s.toFun := fun r =>
  s.measurable r

/-- Simplificación de `nnMulIndicator E f x` cuando `x ∈ E`. -/
@[simp] lemma nnMulIndicator_pos {X : Type*} {E : Set X} {f : X → TINT_DEF_00015_NNExtReal}
    {x : X} (hx : x ∈ E) : nnMulIndicator E f x = f x := by
  simp [nnMulIndicator, TINT_DEF_00024_nnIndicator, hx]

/-- Simplificación de `nnMulIndicator E f x` cuando `x ∉ E`. -/
@[simp] lemma nnMulIndicator_neg {X : Type*} {E : Set X} {f : X → TINT_DEF_00015_NNExtReal}
    {x : X} (hx : x ∉ E) : nnMulIndicator E f x = 0 := by
  simp [nnMulIndicator, TINT_DEF_00024_nnIndicator, hx]

/-- Simplificación de `u · 1_E(x)` cuando `x ∈ E`. -/
@[simp] lemma mulMeasure_indicator_pos {X : Type*} {E : Set X} {u : TINT_DEF_00015_ExtReal}
    {x : X} (hx : x ∈ E) :
    TINT_CNV_00002_mulMeasure u (extIndicator E x) = u := by
  simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hx,
    TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  cases u <;> simp

/-- Simplificación de `u · 1_E(x)` cuando `x ∉ E`. -/
@[simp] lemma mulMeasure_indicator_neg {X : Type*} {E : Set X} {u : TINT_DEF_00015_ExtReal}
    {x : X} (hx : x ∉ E) :
    TINT_CNV_00002_mulMeasure u (extIndicator E x) = .finite 0 := by
  simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx,
    TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  cases u <;> simp

/-- `extPosPart` de `u · 1_E(x)` en `x ∈ E`. -/
@[simp] lemma extPosPart_mulIndicator_pos {X : Type*} {E : Set X} {u : TINT_DEF_00015_ExtReal}
    {x : X} (hx : x ∈ E) :
    extPosPart (TINT_CNV_00002_mulMeasure u (extIndicator E x)) = extPosPart u := by
  rw [mulMeasure_indicator_pos hx]

/-- `extPosPart` de `u · 1_E(x)` en `x ∉ E`. -/
@[simp] lemma extPosPart_mulIndicator_neg {X : Type*} {E : Set X} {u : TINT_DEF_00015_ExtReal}
    {x : X} (hx : x ∉ E) :
    extPosPart (TINT_CNV_00002_mulMeasure u (extIndicator E x)) = 0 := by
  rw [mulMeasure_indicator_neg hx]; simp [extPosPart, zero_def]

/-- `extNegPart` de `u · 1_E(x)` en `x ∈ E`. -/
@[simp] lemma extNegPart_mulIndicator_pos {X : Type*} {E : Set X} {u : TINT_DEF_00015_ExtReal}
    {x : X} (hx : x ∈ E) :
    extNegPart (TINT_CNV_00002_mulMeasure u (extIndicator E x)) = extNegPart u := by
  rw [mulMeasure_indicator_pos hx]

/-- `extNegPart` de `u · 1_E(x)` en `x ∉ E`. -/
@[simp] lemma extNegPart_mulIndicator_neg {X : Type*} {E : Set X} {u : TINT_DEF_00015_ExtReal}
    {x : X} (hx : x ∉ E) :
    extNegPart (TINT_CNV_00002_mulMeasure u (extIndicator E x)) = 0 := by
  rw [mulMeasure_indicator_neg hx]; simp [extNegPart, zero_def]

/-- `extAbs` de `u · 1_E(x)` en `x ∈ E`. -/
@[simp] lemma extAbs_mulIndicator_pos {X : Type*} {E : Set X} {u : TINT_DEF_00015_ExtReal}
    {x : X} (hx : x ∈ E) :
    extAbs (TINT_CNV_00002_mulMeasure u (extIndicator E x)) = extAbs u := by
  rw [mulMeasure_indicator_pos hx]

/-- `extAbs` de `u · 1_E(x)` en `x ∉ E`. -/
@[simp] lemma extAbs_mulIndicator_neg {X : Type*} {E : Set X} {u : TINT_DEF_00015_ExtReal}
    {x : X} (hx : x ∉ E) :
    extAbs (TINT_CNV_00002_mulMeasure u (extIndicator E x)) = 0 := by
  rw [mulMeasure_indicator_neg hx]; simp [zero_def]

@[simp] lemma extPosPart_finite_zero :
    extPosPart (TINT_DEF_00015_ExtReal.finite 0) = 0 := by
  simp [extPosPart, zero_def]

@[simp] lemma extNegPart_finite_zero :
    extNegPart (TINT_DEF_00015_ExtReal.finite 0) = 0 := by
  simp [extNegPart, zero_def]

/-- Aditividad de `ofReal` en `[0, +∞)`. -/
lemma ofReal_add_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal (a + b) = ofReal a + ofReal b := by
  rw [ofReal_of_nonneg (add_nonneg ha hb), ofReal_of_nonneg ha, ofReal_of_nonneg hb]; rfl

/-- Monotonía de sumas finitas en `NNExtReal`. -/
lemma nnExtReal_finset_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → TINT_DEF_00015_NNExtReal) (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add' (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Distributividad de `∑ (f + g) = ∑ f + ∑ g` en `NNExtReal`. -/
lemma nnExtReal_finset_sum_add {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → TINT_DEF_00015_NNExtReal) :
    ∑ i ∈ s, (f i + g i) = (∑ i ∈ s, f i) + (∑ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]
    cases f a <;> cases g a <;> cases (∑ i ∈ s, f i) <;> cases (∑ i ∈ s, g i)
    · exact ext_finite (by ring)
    all_goals rfl

/-- Distributividad por la izquierda en `NNExtReal`. -/
lemma nnExtReal_mul_add (a b c : TINT_DEF_00015_NNExtReal) :
    a * (b + c) = a * b + a * c := by
  change TINT_DEF_00015_NNExtReal.mul a (TINT_DEF_00015_NNExtReal.add b c) =
    TINT_DEF_00015_NNExtReal.add (TINT_DEF_00015_NNExtReal.mul a b) (TINT_DEF_00015_NNExtReal.mul a c)
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      cases c with
      | finite z hz => exact ext_finite (mul_add x y z)
      | posInf =>
        by_cases hx0 : x = 0
        · subst hx0; simp [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add, zero_def]
        · simp [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add, hx0]
    | posInf =>
      by_cases hx0 : x = 0
      · subst hx0; cases c <;> simp [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add, zero_def]
      · cases c <;> simp [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add, hx0]
  | posInf =>
    cases b with
    | finite y hy =>
      cases c with
      | finite z hz =>
        by_cases hy0 : y = 0
        · subst hy0; by_cases hz0 : z = 0
          · subst hz0; simp [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add, zero_def]
          · simp [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add, hz0, zero_def]
        · by_cases hz0 : z = 0
          · subst hz0; simp [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add, hy0]
          · have hyz : y + z ≠ 0 := (add_pos (lt_of_le_of_ne hy (Ne.symm hy0)) (lt_of_le_of_ne hz (Ne.symm hz0))).ne'
            simp only [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add, hy0, hz0, hyz, ↓reduceIte]
      | posInf => simp only [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add]
    | posInf => cases c with
      | finite r hr =>
        by_cases hr0 : r = 0
        · subst hr0; simp only [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add, ↓reduceIte]
        · simp only [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add, hr0, ↓reduceIte]
      | posInf => simp only [TINT_DEF_00015_NNExtReal.mul, TINT_DEF_00015_NNExtReal.add]

/-- Derivada local de `t ↦ t^n` (sin depender del nombre de un lema externo). -/
lemma hasDerivAt_pow_local (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
  induction n with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have h : HasDerivAt (fun t : ℝ => t ^ n * t) ((n : ℝ) * x ^ (n - 1) * x + x ^ n * 1) x :=
      ih.mul (hasDerivAt_id x)
    have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => pow_succ t n)
    exact h'.congr_deriv (by
      cases n with
      | zero => simp
      | succ k => simp [Nat.cast_succ, pow_succ]; ring)

/-- Medibilidad extendida de `extIndicator E`. -/
lemma extMeasurable_indicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00023_ExtMeasurable M (extIndicator E) := by
  intro r
  by_cases h0 : r < 0
  · have : { x : X | TINT_DEF_00015_ExtReal.finite r < extIndicator E x } = Set.univ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, extIndicator,
        TINT_DEF_00024_indicator]
      by_cases hx : x ∈ E
      · rw [if_pos hx]; change r < 1; linarith
      · rw [if_neg hx]; change r < 0; linarith
    rw [this]; exact M.univ_mem
  · by_cases h1 : r < 1
    · have : { x : X | TINT_DEF_00015_ExtReal.finite r < extIndicator E x } = E := by
        ext x; simp only [Set.mem_setOf_eq, extIndicator, TINT_DEF_00024_indicator]
        by_cases hx : x ∈ E
        · rw [if_pos hx]; exact ⟨fun _ => hx, fun _ => h1⟩
        · rw [if_neg hx]; exact ⟨fun h => (h0 h).elim, fun h => (hx h).elim⟩
      rw [this]; exact hE
    · have : { x : X | TINT_DEF_00015_ExtReal.finite r < extIndicator E x } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, extIndicator,
          TINT_DEF_00024_indicator]
        by_cases hx : x ∈ E
        · rw [if_pos hx]; change ¬ r < 1; linarith
        · rw [if_neg hx]; change ¬ r < 0; linarith
      rw [this]; exact M.empty_mem

/-- Integral nula de la función constantemente `0` en `[0, +∞]`. -/
lemma nnIntegral_zero_1D :
    TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => 0) = 0 := by
  have h := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
    (fun _ => 0) (fun _ => 0)).2.2.2
    ∅ TINT_DEF_00022_lebesgueSigma1D.empty_mem TINT_DEF_00022_lebesgueMeasure1D.empty
  unfold TINT_DEF_00026_nnIntegralOn at h
  have hfun : (fun x : ℝ => (0 : TINT_DEF_00015_NNExtReal) * TINT_DEF_00024_nnIndicator ∅ x) =
      fun _ => 0 := by ext x; simp
  rwa [hfun] at h

/-- Cota inferior `2 ≤ π` para `π = TINT_PRO_00021_pi`. -/
lemma pi_ge_two : 2 ≤ TINT_PRO_00021_pi := by
  let π := TINT_PRO_00021_pi
  have hπ_pos : 0 < π := TINT_PRO_00021_pi_and_zeros.1
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < TINT_DEF_00013_cos t := fun t ht => by
    have hsin_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, TINT_DEF_00013_sin s ≤ s := fun s hs => by
      let g : ℝ → ℝ := fun u => u - TINT_DEF_00013_sin u
      have hgd : ∀ u : ℝ, HasDerivAt g (1 - TINT_DEF_00013_cos u) u := fun u =>
        (hasDerivAt_id u).sub (TINT_PRO_00021_deriv.2.2.2.1 u)
      have hgm : MonotoneOn g (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun u _ => (hgd u).continuousAt.continuousWithinAt)
          (fun u _ => (hgd u).differentiableAt.differentiableWithinAt)
          (fun u _ => by rw [(hgd u).deriv]; linarith [(abs_le.mp (TINT_PRO_00021_pythagorean u).2.2).2])
      have := hgm ⟨le_rfl, zero_le_one⟩ hs hs.1
      simp only [g, TINT_PRO_00021_deriv.2.1, sub_zero] at this; linarith
    have hsq_d : ∀ u : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := fun u => by
      simpa using hasDerivAt_pow_local 2 u
    let h : ℝ → ℝ := fun u => TINT_DEF_00013_cos u - (1 - u ^ 2 / 2)
    have hhd : ∀ u : ℝ, HasDerivAt h (u - TINT_DEF_00013_sin u) u := fun u =>
      ((TINT_PRO_00021_deriv.2.2.2.2 u).sub
        ((hasDerivAt_const u 1).sub ((hsq_d u).div_const 2))).congr_deriv (by ring)
    have hhm : MonotoneOn h (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun u _ => (hhd u).continuousAt.continuousWithinAt)
        (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu; rw [(hhd u).deriv]
          linarith [hsin_le u ⟨le_of_lt hu.1, le_of_lt hu.2⟩])
    have := hhm ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [h, TINT_PRO_00021_deriv.2.2.1, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at this
    have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    linarith
  by_contra hlt; push Not at hlt
  have := hcos_pos (π / 2) ⟨by linarith, by linarith⟩
  rw [TINT_PRO_00021_pi_and_zeros.2.2.1] at this; exact lt_irrefl 0 this

/-- Desplazamiento de `sin` y `cos` por `π`. -/
lemma sin_cos_add_pi (x : ℝ) :
    TINT_DEF_00013_sin (x + TINT_PRO_00021_pi) = -TINT_DEF_00013_sin x ∧
    TINT_DEF_00013_cos (x + TINT_PRO_00021_pi) = -TINT_DEF_00013_cos x := by
  have hsh := TINT_PRO_00021_pi_and_zeros.2.2.2.2.1
  constructor
  · rw [show x + TINT_PRO_00021_pi = (x + TINT_PRO_00021_pi / 2) + TINT_PRO_00021_pi / 2 by ring,
        (hsh _).1, (hsh x).2]
  · rw [show x + TINT_PRO_00021_pi = (x + TINT_PRO_00021_pi / 2) + TINT_PRO_00021_pi / 2 by ring,
        (hsh _).2, (hsh x).1]

/-- Desplazamiento de `sin` y `cos` por `k · π` (`k : ℕ`). -/
lemma sin_cos_add_nat_pi (x : ℝ) (k : ℕ) :
    TINT_DEF_00013_sin (x + (k : ℝ) * TINT_PRO_00021_pi) = (-1 : ℝ) ^ k * TINT_DEF_00013_sin x ∧
    TINT_DEF_00013_cos (x + (k : ℝ) * TINT_PRO_00021_pi) = (-1 : ℝ) ^ k * TINT_DEF_00013_cos x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, pow_succ]
    constructor
    · rw [(sin_cos_add_pi _).1, ih.1]; ring
    · rw [(sin_cos_add_pi _).2, ih.2]; ring

/-- Positividad estricta de `cos` en `[0, π/2)`. -/
lemma cos_pos_on_Ico_pi_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < TINT_PRO_00021_pi / 2) :
    0 < TINT_DEF_00013_cos t := by
  have hcos_ne : ∀ s ∈ Set.Icc (0 : ℝ) t, TINT_DEF_00013_cos s ≠ 0 := fun s hs h0 => by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · rw [TINT_PRO_00021_deriv.2.2.1] at h0; norm_num at h0
    · have hmem : s ∈ { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 } := ⟨hpos, h0⟩
      have hbdd : BddBelow { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 } := ⟨0, fun _ hx => le_of_lt hx.1⟩
      have hle : TINT_PRO_00021_pi / 2 ≤ s := by
        unfold TINT_PRO_00021_pi; linarith [csInf_le hbdd hmem]
      linarith [hs.2]
  by_contra hle; push Not at hle
  have hne := hcos_ne t ⟨ht0, le_rfl⟩
  have hlt : TINT_DEF_00013_cos t < 0 := lt_of_le_of_ne hle hne
  have hcont : ContinuousOn TINT_DEF_00013_cos (Set.Icc 0 t) :=
    fun x _ => (TINT_PRO_00021_deriv.2.2.2.2 x).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (TINT_DEF_00013_cos t) (TINT_DEF_00013_cos 0) :=
    ⟨le_of_lt hlt, by rw [TINT_PRO_00021_deriv.2.2.1]; norm_num⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht0 hcont h0_mem
  exact hcos_ne c hc hc0

/-- Positividad estricta de `sin` en `(0, π)`. -/
lemma sin_pos_on_Ioo_pi {t : ℝ} (ht0 : 0 < t) (ht1 : t < TINT_PRO_00021_pi) :
    0 < TINT_DEF_00013_sin t := by
  have hπ := TINT_PRO_00021_pi_and_zeros.1
  by_cases hle : t < TINT_PRO_00021_pi / 2
  · have hmono : StrictMonoOn TINT_DEF_00013_sin (Set.Icc 0 t) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t)
        (fun x _ => (TINT_PRO_00021_deriv.2.2.2.1 x).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx; rw [(TINT_PRO_00021_deriv.2.2.2.1 x).deriv]
          exact cos_pos_on_Ico_pi_half (le_of_lt hx.1) (lt_trans hx.2 hle))
    have := hmono ⟨le_rfl, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_rfl⟩ ht0
    rwa [TINT_PRO_00021_deriv.2.1] at this
  · push Not at hle
    have heq : t = (t - TINT_PRO_00021_pi / 2) + TINT_PRO_00021_pi / 2 := by ring
    rw [heq, (TINT_PRO_00021_pi_and_zeros.2.2.2.2.1 _).1]
    exact cos_pos_on_Ico_pi_half (by linarith) (by linarith)

/-- Todo conjunto abierto en `ℝ` es medible para `lebesgueSigma1D`. -/
lemma isOpen_mem_lebesgueSigma1D {U : Set ℝ} (hU : IsOpen U) :
    U ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
  borelR_subset_lebesgue1D fun _ hM => hM (Set.mem_setOf_eq.mpr hU)

/-- Todo conjunto cerrado en `ℝ` es medible para `lebesgueSigma1D`. -/
lemma isClosed_mem_lebesgueSigma1D {F : Set ℝ} (hF : IsClosed F) :
    F ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
  have := TINT_DEF_00022_lebesgueSigma1D.compl_mem (isOpen_mem_lebesgueSigma1D hF.isOpen_compl)
  simpa using this

/-- Medida de un singleton en `ℝ`. -/
lemma lebesgue1D_singleton_zero (c : ℝ) :
    ({c} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D {c} = 0 := by
  have hm : ({c} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    isClosed_mem_lebesgueSigma1D isClosed_singleton
  have heq : TINT_DEF_00022_embed1D '' {c} =
      TINT_DEF_00018_closedBox (fun _ : Fin 1 => c) (fun _ => c) := by
    ext z; constructor
    · rintro ⟨x, rfl, rfl⟩ i; fin_cases i; exact ⟨le_rfl, le_rfl⟩
    · intro hz; exact ⟨c, rfl, funext fun i => by
        fin_cases i
        have hz0 : c ≤ z 0 ∧ z 0 ≤ c := hz 0
        exact (le_antisymm hz0.2 hz0.1).symm⟩
  have h0 : TINT_DEF_00022_lebesgueMeasure1D {c} = 0 := by
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' {c}) = 0
    rw [heq]
    have hv := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => c) (fun _ => c) (fun _ => le_rfl)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, sub_self] at hv
    rw [hv, ofReal_of_nonneg le_rfl]; rfl
  exact ⟨hm, h0⟩

/-- Medida de `[a, b]` en `ℝ`. -/
lemma lebesgue1D_Icc_mem_and_vol {a b : ℝ} (hab : a ≤ b) :
    Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) = ofReal (b - a) := by
  have hm : Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    isClosed_mem_lebesgueSigma1D isClosed_Icc
  have heq : TINT_DEF_00022_embed1D '' Set.Icc a b =
      TINT_DEF_00018_closedBox (fun _ : Fin 1 => a) (fun _ => b) := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩ i; fin_cases i; exact hx
    · intro hz; exact ⟨z 0, hz 0, funext fun i => by fin_cases i; rfl⟩
  have hv : TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) = ofReal (b - a) := by
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Icc a b) = ofReal (b - a)
    rw [heq]
    have hbox := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => a) (fun _ => b) (fun _ => hab)
    simpa [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] using hbox
  exact ⟨hm, hv⟩

/-- Medida de `(a, b]` en `ℝ`. -/
lemma lebesgue1D_Ioc_mem_and_vol {a b : ℝ} (hab : a ≤ b) :
    Set.Ioc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D (Set.Ioc a b) = ofReal (b - a) := by
  have heq : Set.Icc a b = Set.Ioc a b ∪ {a} := by
    ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · intro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hlt, h2⟩
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨le_of_lt h1, h2⟩
      · exact ⟨le_rfl, hab⟩
  have hIoc_m : Set.Ioc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    have hdiff : Set.Ioc a b = Set.Icc a b \ {a} := by
      ext x; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨⟨le_of_lt h1, h2⟩, ne_of_gt h1⟩
      · intro ⟨⟨h1, h2⟩, hne⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
    rw [hdiff]
    exact TINT_DEF_00022_lebesgueSigma1D.sdiff_mem
      (lebesgue1D_Icc_mem_and_vol hab).1 (lebesgue1D_singleton_zero a).1
  have hdisj : Disjoint (Set.Ioc a b) {a} := Set.disjoint_left.mpr fun x hx hxa => by
    rw [Set.mem_singleton_iff] at hxa; subst hxa; exact lt_irrefl _ hx.1
  have hadd := TINT_PRO_00026_union_disjoint TINT_DEF_00022_lebesgueMeasure1D
    hIoc_m (lebesgue1D_singleton_zero a).1 hdisj
  rw [← heq, (lebesgue1D_singleton_zero a).2, add_zero, (lebesgue1D_Icc_mem_and_vol hab).2] at hadd
  exact ⟨hIoc_m, hadd.symm⟩

/-- Regularidad interior por compactos para subconjuntos medibles de `[a, b]` (sin Vitali). -/
lemma inner_regular_compact_Icc {a b : ℝ} {A : Set ℝ}
    (hAm : A ∈ TINT_DEF_00022_lebesgueSigma1D.sets) (hAsub : A ⊆ Set.Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ A ∧
      TINT_DEF_00022_lebesgueMeasure1D (A \ K) < ofReal ε := by
  have hIcc_m : Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    isClosed_mem_lebesgueSigma1D isClosed_Icc
  let B := Set.Icc a b \ A
  have hBm : B ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hIcc_m hAm
  have hBfin : TINT_DEF_00022_lebesgueOuter1D B < posInf := by
    have hle : TINT_DEF_00022_lebesgueOuter1D B ≤ TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) := by
      change TINT_DEF_00022_lebesgueMeasure1D B ≤ TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
      exact (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hBm hIcc_m
        Set.sdiff_subset).2.1
    refine lt_of_le_of_lt hle ?_
    by_cases hab : a ≤ b
    · rw [(lebesgue1D_Icc_mem_and_vol hab).2]; exact finite_lt_posInf _ _
    · rw [Set.Icc_eq_empty hab, TINT_DEF_00022_lebesgueMeasure1D.empty]
      exact finite_lt_posInf 0 le_rfl
  obtain ⟨U, hUopen, hBU, hUlt⟩ := lebesgue1D_open_cover_of_finite hε hBfin
  have hUm : U ∈ TINT_DEF_00022_lebesgueSigma1D.sets := isOpen_mem_lebesgueSigma1D hUopen
  let K := Set.Icc a b \ U
  have hKcomp : IsCompact K := isCompact_Icc.diff hUopen
  have hKA : K ⊆ A := fun x ⟨hxI, hxU⟩ => by
    by_contra hxA; exact hxU (hBU ⟨hxI, hxA⟩)
  have hAK_sub : A \ K ⊆ U \ B := fun x ⟨hxA, hxK⟩ => by
    have hxI := hAsub hxA
    have hxU : x ∈ U := by by_contra hnu; exact hxK ⟨hxI, hnu⟩
    exact ⟨hxU, fun hxB => hxB.2 hxA⟩
  have hB_eq : TINT_DEF_00022_lebesgueMeasure1D B = TINT_DEF_00022_lebesgueOuter1D B := rfl
  have hUB_lt : TINT_DEF_00022_lebesgueMeasure1D (U \ B) < ofReal ε := by
    have hsplit := TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hBm hUm hBU
    have hBf : TINT_DEF_00022_lebesgueMeasure1D B < posInf := by rwa [hB_eq]
    have hlt' : TINT_DEF_00022_lebesgueMeasure1D B + TINT_DEF_00022_lebesgueMeasure1D (U \ B) <
        TINT_DEF_00022_lebesgueMeasure1D B + ofReal ε := by
      rw [← hsplit.1, hB_eq]; exact hUlt
    cases h1 : TINT_DEF_00022_lebesgueMeasure1D B with
    | posInf => rw [h1] at hBf; exact (lt_irrefl _ hBf).elim
    | finite r1 hr1 =>
      rw [h1] at hlt'
      cases h2 : TINT_DEF_00022_lebesgueMeasure1D (U \ B) with
      | posInf =>
        rw [h2, ofReal_of_nonneg (le_of_lt hε)] at hlt'
        exact (nomatch hlt')
      | finite r2 hr2 =>
        rw [h2, ofReal_of_nonneg (le_of_lt hε)] at hlt'
        rw [ofReal_of_nonneg (le_of_lt hε)]
        have : r1 + r2 < r1 + ε := hlt'
        change r2 < ε; linarith
  have hAK_le : TINT_DEF_00022_lebesgueMeasure1D (A \ K) ≤
      TINT_DEF_00022_lebesgueMeasure1D (U \ B) :=
    (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
      (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hAm
        (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hIcc_m hUm))
      (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hUm hBm)
      hAK_sub).2.1
  exact ⟨K, hKcomp, hKA, lt_of_le_of_lt hAK_le hUB_lt⟩

/-- Medibilidad de una función real continua sobre un intervalo cerrado `[a, b]`, extendida por `0`. -/
lemma realMeasurable_continuousOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => if x ∈ Set.Icc a b then f x else 0) := fun r => by
  have hop : IsOpen { x : ℝ | x ∈ Set.Ioo a b ∧ r < f x } := by
    refine isOpen_iff_mem_nhds.mpr fun x ⟨hxO, hrx⟩ => ?_
    have hct : ContinuousAt f x := (hf x ⟨le_of_lt hxO.1, le_of_lt hxO.2⟩).continuousAt
      (Icc_mem_nhds hxO.1 hxO.2)
    filter_upwards [isOpen_Ioo.mem_nhds hxO, hct.eventually (isOpen_Ioi.mem_nhds hrx)]
      with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hIcc_part : { x : ℝ | x ∈ Set.Icc a b ∧ r < f x } ∈
      TINT_DEF_00022_lebesgueSigma1D.sets := by
    by_cases hab : a ≤ b
    · have heq' : { x : ℝ | x ∈ Set.Icc a b ∧ r < f x } =
          { x : ℝ | x ∈ Set.Ioo a b ∧ r < f x } ∪
          ((if r < f a then ({a} : Set ℝ) else ∅) ∪ (if r < f b then ({b} : Set ℝ) else ∅)) := by
        ext x; constructor
        · rintro ⟨hxI, hrx⟩
          by_cases hxa : x = a
          · subst hxa; exact Or.inr (Or.inl (by simp [hrx]))
          · by_cases hxb : x = b
            · subst hxb; exact Or.inr (Or.inr (by simp [hrx]))
            · exact Or.inl ⟨⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩, hrx⟩
        · rintro (⟨hxO, hrx⟩ | h1 | h2)
          · exact ⟨⟨le_of_lt hxO.1, le_of_lt hxO.2⟩, hrx⟩
          · split_ifs at h1 with hrfa
            · rw [Set.mem_singleton_iff] at h1; subst h1; exact ⟨⟨le_rfl, hab⟩, hrfa⟩
            · exact h1.elim
          · split_ifs at h2 with hrfb
            · rw [Set.mem_singleton_iff] at h2; subst h2; exact ⟨⟨hab, le_rfl⟩, hrfb⟩
            · exact h2.elim
      rw [heq']
      refine TINT_DEF_00022_lebesgueSigma1D.union_mem (isOpen_mem_lebesgueSigma1D hop)
        (TINT_DEF_00022_lebesgueSigma1D.union_mem ?_ ?_)
      · split_ifs
        · exact (lebesgue1D_singleton_zero a).1
        · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
      · split_ifs
        · exact (lebesgue1D_singleton_zero b).1
        · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
    · have hempty : { x : ℝ | x ∈ Set.Icc a b ∧ r < f x } = ∅ := by
        ext x; simp [Set.Icc_eq_empty hab]
      rw [hempty]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
  have hcomp_part : { x : ℝ | x ∉ Set.Icc a b ∧ r < (0 : ℝ) } ∈
      TINT_DEF_00022_lebesgueSigma1D.sets := by
    by_cases hr0 : r < 0
    · have : { x : ℝ | x ∉ Set.Icc a b ∧ r < (0 : ℝ) } = (Set.Icc a b)ᶜ := by
        ext x; simp [hr0]
      rw [this]
      exact TINT_DEF_00022_lebesgueSigma1D.compl_mem (isClosed_mem_lebesgueSigma1D isClosed_Icc)
    · have : { x : ℝ | x ∉ Set.Icc a b ∧ r < (0 : ℝ) } = ∅ := by
        ext x; simp [hr0]
      rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
  have htot : { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
        TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Icc a b then f x else 0) } =
      { x : ℝ | x ∈ Set.Icc a b ∧ r < f x } ∪ { x : ℝ | x ∉ Set.Icc a b ∧ r < (0 : ℝ) } := by
    ext x; change r < (if x ∈ Set.Icc a b then f x else 0) ↔
      (x ∈ Set.Icc a b ∧ r < f x) ∨ (x ∉ Set.Icc a b ∧ r < 0)
    by_cases hx : x ∈ Set.Icc a b
    · rw [if_pos hx]; exact ⟨fun h => Or.inl ⟨hx, h⟩, by rintro (⟨_, h⟩ | ⟨hn, _⟩); exact h; exact (hn hx).elim⟩
    · rw [if_neg hx]; exact ⟨fun h => Or.inr ⟨hx, h⟩, by rintro (⟨h, _⟩ | ⟨_, h⟩); exact (hx h).elim; exact h⟩
  dsimp only [TINT_DEF_00023_RealMeasurable, TINT_DEF_00023_ExtMeasurable, ofRealFun]
  rw [htot]
  exact TINT_DEF_00022_lebesgueSigma1D.union_mem hIcc_part hcomp_part

/-- Medibilidad de una función continua sobre `(a, b]`, extendida por `0` fuera. -/
lemma realMeasurable_continuousOn_Ioc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioc a b)) :
    TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => if x ∈ Set.Ioc a b then f x else 0) := fun r => by
  have hop : IsOpen { x : ℝ | x ∈ Set.Ioo a b ∧ r < f x } := by
    refine isOpen_iff_mem_nhds.mpr fun x ⟨hxO, hrx⟩ => ?_
    have hct : ContinuousAt f x := (hf x ⟨hxO.1, le_of_lt hxO.2⟩).continuousAt
      (Ioc_mem_nhds hxO.1 hxO.2)
    filter_upwards [isOpen_Ioo.mem_nhds hxO, hct.eventually (isOpen_Ioi.mem_nhds hrx)]
      with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hIoc_part : { x : ℝ | x ∈ Set.Ioc a b ∧ r < f x } ∈
      TINT_DEF_00022_lebesgueSigma1D.sets := by
    by_cases hab : a < b
    · have heq : { x : ℝ | x ∈ Set.Ioc a b ∧ r < f x } =
          { x : ℝ | x ∈ Set.Ioo a b ∧ r < f x } ∪
          (if r < f b then ({b} : Set ℝ) else ∅) := by
        ext x; constructor
        · rintro ⟨hxI, hrx⟩
          by_cases hxb : x = b
          · subst hxb; exact Or.inr (by simp [hrx])
          · exact Or.inl ⟨⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩, hrx⟩
        · rintro (⟨hxO, hrx⟩ | h2)
          · exact ⟨⟨hxO.1, le_of_lt hxO.2⟩, hrx⟩
          · split_ifs at h2 with hrfb
            · rw [Set.mem_singleton_iff] at h2; subst h2; exact ⟨⟨hab, le_rfl⟩, hrfb⟩
            · exact h2.elim
      rw [heq]
      refine TINT_DEF_00022_lebesgueSigma1D.union_mem (isOpen_mem_lebesgueSigma1D hop) ?_
      split_ifs
      · exact (lebesgue1D_singleton_zero b).1
      · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
    · have hempty : { x : ℝ | x ∈ Set.Ioc a b ∧ r < f x } = ∅ := by
        ext x; simp [Set.Ioc_eq_empty hab]
      rw [hempty]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
  have hcomp_part : { x : ℝ | x ∉ Set.Ioc a b ∧ r < (0 : ℝ) } ∈
      TINT_DEF_00022_lebesgueSigma1D.sets := by
    by_cases hr0 : r < 0
    · have : { x : ℝ | x ∉ Set.Ioc a b ∧ r < (0 : ℝ) } = (Set.Ioc a b)ᶜ := by
        ext x; simp [hr0]
      rw [this]
      refine TINT_DEF_00022_lebesgueSigma1D.compl_mem ?_
      by_cases hab : a ≤ b
      · exact (lebesgue1D_Ioc_mem_and_vol hab).1
      · rw [Set.Ioc_eq_empty (by linarith)]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
    · have : { x : ℝ | x ∉ Set.Ioc a b ∧ r < (0 : ℝ) } = ∅ := by
        ext x; simp [hr0]
      rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
  have htot : { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
        TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Ioc a b then f x else 0) } =
      { x : ℝ | x ∈ Set.Ioc a b ∧ r < f x } ∪ { x : ℝ | x ∉ Set.Ioc a b ∧ r < (0 : ℝ) } := by
    ext x; change r < (if x ∈ Set.Ioc a b then f x else 0) ↔
      (x ∈ Set.Ioc a b ∧ r < f x) ∨ (x ∉ Set.Ioc a b ∧ r < 0)
    by_cases hx : x ∈ Set.Ioc a b
    · rw [if_pos hx]; exact ⟨fun h => Or.inl ⟨hx, h⟩, by rintro (⟨_, h⟩ | ⟨hn, _⟩); exact h; exact (hn hx).elim⟩
    · rw [if_neg hx]; exact ⟨fun h => Or.inr ⟨hx, h⟩, by rintro (⟨h, _⟩ | ⟨_, h⟩); exact (hx h).elim; exact h⟩
  dsimp only [TINT_DEF_00023_RealMeasurable, TINT_DEF_00023_ExtMeasurable, ofRealFun]
  rw [htot]
  exact TINT_DEF_00022_lebesgueSigma1D.union_mem hIoc_part hcomp_part

/-- Integral de `1_E` en `ℝ` usando `nnIntegral`. -/
lemma nnIntegral_nnIndicator_1D {E : Set ℝ} (hE : E ∈ TINT_DEF_00022_lebesgueSigma1D.sets) :
    TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => ofReal (TINT_DEF_00024_indicator E x)) =
    TINT_DEF_00022_lebesgueMeasure1D E := by
  let s : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
    TINT_DEF_00024_SimpleNNFun.ofFinsetSum ({0} : Finset ℕ) (fun _ => 1) (fun _ => E)
      (fun _ _ => zero_le_one) (fun _ _ => hE)
  have hfun : (fun x => ofReal (TINT_DEF_00024_indicator E x)) = s.toNNFun := by
    ext x
    have hval : s x = TINT_DEF_00024_indicator E x := by
      simp [s, TINT_DEF_00024_SimpleNNFun.ofFinsetSum]
    change ofReal (TINT_DEF_00024_indicator E x) = finite (s x) (s.nonneg x)
    rw [ofReal_of_nonneg (by unfold TINT_DEF_00024_indicator; split_ifs <;> linarith)]
    exact ext_finite hval.symm
  have h1 := TINT_PRO_00032_consistent_simple TINT_DEF_00022_lebesgueMeasure1D s
  rw [hfun]
  refine h1.trans ?_
  have hrepr : ∀ x : ℝ, s x = ∑ _ ∈ ({0} : Finset ℕ), (1 : ℝ) * TINT_DEF_00024_indicator E x :=
    fun x => by simp [s, TINT_DEF_00024_SimpleNNFun.ofFinsetSum]
  rw [TINT_PRO_00031_repr_independent TINT_DEF_00022_lebesgueMeasure1D s ({0} : Finset ℕ)
    (fun _ => 1) (fun _ => E) (fun _ _ => zero_le_one) (fun _ _ => hE) hrepr]
  simp only [Finset.sum_singleton, ofReal_of_nonneg zero_le_one]
  exact one_mul _

/-- Aditividad de `l1IntegralOn` sobre `[a, x] = [a, c] ∪ [c, x]` (pues `{c}` es nulo). -/
lemma l1IntegralOn_Icc_split {a c x : ℝ} (hac : a ≤ c) (hcx : c ≤ x)
    {f : ℝ → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a x) t))) :
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) f =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a c) f +
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c x) f := by
  have hsub1 : Set.Icc a c ⊆ Set.Icc a x := fun t ht => ⟨ht.1, le_trans ht.2 hcx⟩
  have hsub2 : Set.Ioc c x ⊆ Set.Icc a x := fun t ht => ⟨le_trans hac (le_of_lt ht.1), ht.2⟩
  have hm1 : Set.Icc a c ∈ TINT_DEF_00022_lebesgueSigma1D.sets := (lebesgue1D_Icc_mem_and_vol hac).1
  have hm2 : Set.Ioc c x ∈ TINT_DEF_00022_lebesgueSigma1D.sets := (lebesgue1D_Ioc_mem_and_vol hcx).1
  have hm2' : Set.Icc c x ∈ TINT_DEF_00022_lebesgueSigma1D.sets := (lebesgue1D_Icc_mem_and_vol hcx).1
  have hdisj : Disjoint (Set.Icc a c) (Set.Ioc c x) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
  have hunion : Set.Icc a c ∪ Set.Ioc c x = Set.Icc a x := by
    ext t; constructor
    · rintro (h | h); exact hsub1 h; exact hsub2 h
    · intro ⟨h1, h2⟩
      by_cases htc : t ≤ c
      · exact Or.inl ⟨h1, htc⟩
      · exact Or.inr ⟨lt_of_not_ge htc, h2⟩
  let E : ℕ → Set ℝ := fun k => match k with | 0 => Set.Icc a c | 1 => Set.Ioc c x | _ => ∅
  have hEm : ∀ k, E k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => by
    cases k with
    | zero => exact hm1
    | succ k => cases k with
      | zero => exact hm2
      | succ _ => exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
  have hEd : Pairwise (fun i j => Disjoint (E i) (E j)) := fun i j hij => by
    cases i with
    | zero => cases j with
      | zero => exact (hij rfl).elim
      | succ j => cases j with
        | zero => exact hdisj
        | succ _ => exact Set.disjoint_empty _
    | succ i => cases i with
      | zero => cases j with
        | zero => exact hdisj.symm
        | succ j => cases j with
          | zero => exact (hij rfl).elim
          | succ _ => exact Set.disjoint_empty _
      | succ _ => exact Set.empty_disjoint _
  have hEU : (⋃ k, E k) = Set.Icc a x := by
    rw [← hunion]; ext t; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨k, hk⟩; cases k with
      | zero => exact Or.inl hk
      | succ k => cases k with
        | zero => exact Or.inr hk
        | succ _ => exact hk.elim
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  have hadd := (TINT_PRO_00033_countable_additivity TINT_DEF_00022_lebesgueMeasure1D
    (f := fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a x) t))
    hf (E := E) hEm hEd).2.2.2.tsum_eq
  have hval : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) f =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a c) f +
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioc c x) f := by
    have hsum_eq : (∑' k : ℕ, TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (E k)
        (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a x) t))) =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a c) f +
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioc c x) f := by
      rw [tsum_eq_sum (s := Finset.range 2) fun k hk => by
        simp only [Finset.mem_range, not_lt] at hk
        cases k with
        | zero => omega
        | succ k => cases k with
          | zero => omega
          | succ m =>
            unfold TINT_DEF_00028_l1IntegralOn
            have heq_f : (fun x_1 => TINT_CNV_00002_mulMeasure
                (TINT_CNV_00002_mulMeasure (f x_1) (extIndicator (Set.Icc a x) x_1))
                (extIndicator (E (m + 2)) x_1)) = fun _ => TINT_DEF_00015_ExtReal.finite 0 := by
              ext t; exact mulMeasure_indicator_neg (Set.notMem_empty t)
            rw [heq_f]
            unfold TINT_DEF_00028_l1Integral
            have hp : (fun _ : ℝ => extPosPart (TINT_DEF_00015_ExtReal.finite 0)) = fun _ => 0 := funext fun _ => by simp [extPosPart, zero_def]
            have hn : (fun _ : ℝ => extNegPart (TINT_DEF_00015_ExtReal.finite 0)) = fun _ => 0 := funext fun _ => by simp [extNegPart, zero_def]
            rw [hp, hn, nnIntegral_zero_1D, show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl, sub_self]]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, E]
      have h1 : (fun t => TINT_CNV_00002_mulMeasure
          (TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a x) t))
          (extIndicator (Set.Icc a c) t)) =
          fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a c) t) := by
        ext t; by_cases h : t ∈ Set.Icc a c
        · have hx' := hsub1 h; simp [h, hx']
        · simp [h]
      have h2 : (fun t => TINT_CNV_00002_mulMeasure
          (TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a x) t))
          (extIndicator (Set.Ioc c x) t)) =
          fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Ioc c x) t) := by
        ext t; by_cases h : t ∈ Set.Ioc c x
        · have hx' := hsub2 h; simp [h, hx']
        · simp [h]
      simp only [TINT_DEF_00028_l1IntegralOn, h1, h2]
    have hL : (fun t => TINT_CNV_00002_mulMeasure
        (TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a x) t))
        (extIndicator (⋃ k, E k) t)) =
        fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a x) t) := by
      rw [hEU]; ext t; by_cases h : t ∈ Set.Icc a x <;> simp [h]
    have h1 := hadd
    rw [hsum_eq] at h1
    simpa only [TINT_DEF_00028_l1IntegralOn, hL] using h1.symm
  -- Sustituir `Ioc c x` por `Icc c x` vía invariancia c.t.p. (`{c}` nulo)
  have hIoc_eq : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioc c x) f =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c x) f := by
    have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Ioc c x) t) =
                  TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc c x) t)) := by
      refine ⟨{c}, (lebesgue1D_singleton_zero c).1, (lebesgue1D_singleton_zero c).2, fun t ht => ?_⟩
      have hne : t ≠ c := by simpa using ht
      have hiff : t ∈ Set.Ioc c x ↔ t ∈ Set.Icc c x := by
        simp only [Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩, fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩⟩
      dsimp only
      by_cases ht' : t ∈ Set.Icc c x
      · rw [mulMeasure_indicator_pos (hiff.mpr ht'), mulMeasure_indicator_pos ht']
      · rw [mulMeasure_indicator_neg (mt hiff.mp ht'), mulMeasure_indicator_neg ht']
    have hL1_2 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc c x) t)) := by
      have heq_m : (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc c x) t)) =
          fun t => TINT_CNV_00002_mulMeasure
            (TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a x) t))
            (extIndicator (Set.Icc c x) t) := by
        ext t; by_cases h : t ∈ Set.Icc c x
        · have hx' : t ∈ Set.Icc a x := ⟨le_trans hac h.1, h.2⟩
          simp [h, hx']
        · simp [h]
      rw [heq_m]
      refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨?_, ?_⟩
      · exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
          (extMeasurable_indicator hm2')).2.2.1
      · refine lt_of_le_of_lt ?_ ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hf).2
        refine (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => ?_
        by_cases h : t ∈ Set.Icc c x
        · simp [h]
        · simp [h]; exact zero_le _
    have hmeas_oc : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Ioc c x) t)) := by
      have heq_m : (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Ioc c x) t)) =
          fun t => TINT_CNV_00002_mulMeasure
            (TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a x) t))
            (extIndicator (Set.Ioc c x) t) := by
        ext t; by_cases h : t ∈ Set.Ioc c x
        · have hx' := hsub2 h; simp [h, hx']
        · simp [h]
      rw [heq_m]
      exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
        (extMeasurable_indicator hm2)).2.2.1
    exact (TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hL1_2 hmeas_oc hae).2
  rw [hval, hIoc_eq]

/-- Restricción de `L1Integrable` de `[a, b]` a `[a, x]`. -/
lemma l1Integrable_restrict_Icc {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    {f : ℝ → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a b) t))) :
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc c d) t)) := by
  have heq : (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc c d) t)) =
      fun t => TINT_CNV_00002_mulMeasure
        (TINT_CNV_00002_mulMeasure (f t) (extIndicator (Set.Icc a b) t))
        (extIndicator (Set.Icc c d) t) := by
    ext t; by_cases h : t ∈ Set.Icc c d
    · have hab' : t ∈ Set.Icc a b := ⟨le_trans hac h.1, le_trans h.2 hdb⟩
      simp [h, hab']
    · simp [h]
  rw [heq]
  have hm : Set.Icc c d ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    isClosed_mem_lebesgueSigma1D isClosed_Icc
  refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨?_, ?_⟩
  · exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
      (extMeasurable_indicator hm)).2.2.1
  · refine lt_of_le_of_lt ?_ ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hf).2
    refine (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => ?_
    by_cases h : t ∈ Set.Icc c d
    · simp [h]
    · simp [h]; exact zero_le _

/-- Integrabilidad de una constante no negativa en `[c, s]`. -/
lemma l1Integrable_const_Icc {c s k : ℝ} (hcs : c ≤ s) (hk : 0 ≤ k) :
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (ofRealFun (fun _ => k) t) (extIndicator (Set.Icc c s) t)) := by
  have hm_cs := (lebesgue1D_Icc_mem_and_vol hcs).1
  refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨?_, ?_⟩
  · exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D (extMeasurable_const _ _)
      (extMeasurable_indicator hm_cs)).2.2.1
  · have heq : (fun t => extAbs (TINT_CNV_00002_mulMeasure
        (ofRealFun (fun _ => k) t) (extIndicator (Set.Icc c s) t))) =
        fun t => ofReal k * ofReal (TINT_DEF_00024_indicator (Set.Icc c s) t) := by
      ext t; by_cases ht : t ∈ Set.Icc c s
      · rw [extAbs_mulIndicator_pos ht]
        simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos ht,
          Chapter6.DominatedConvergence.extAbs_finite, abs_of_nonneg hk,
          ofReal_of_nonneg hk, ofReal_of_nonneg zero_le_one]
        exact ext_finite (mul_one k).symm
      · rw [extAbs_mulIndicator_neg ht]
        simp only [TINT_DEF_00024_indicator, if_neg ht, ofReal_of_nonneg hk, ofReal_of_nonneg le_rfl]
        exact ext_finite (mul_zero k).symm
    rw [heq, (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
        (fun t => ofReal (TINT_DEF_00024_indicator (Set.Icc c s) t))
        (fun t => ofReal (TINT_DEF_00024_indicator (Set.Icc c s) t))).2.2.1 k hk,
      nnIntegral_nnIndicator_1D hm_cs, (lebesgue1D_Icc_mem_and_vol hcs).2,
      ofReal_of_nonneg hk, ofReal_of_nonneg (sub_nonneg.mpr hcs)]
    exact finite_lt_posInf _ _

/-- Valor exacto de la integral de una constante no negativa en `[c, s]`. -/
lemma l1IntegralOn_const_Icc {c s k : ℝ} (hcs : c ≤ s) (hk : 0 ≤ k) :
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
      (Set.Icc c s) (ofRealFun (fun _ => k)) = k * (s - c) := by
  have hm_cs := (lebesgue1D_Icc_mem_and_vol hcs).1
  have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun t => extNegPart (TINT_CNV_00002_mulMeasure
        (ofRealFun (fun _ => k) t) (extIndicator (Set.Icc c s) t))) = 0 := by
    have hz : (fun t => extNegPart (TINT_CNV_00002_mulMeasure
        (ofRealFun (fun _ => k) t) (extIndicator (Set.Icc c s) t))) = fun _ => 0 := by
      ext t; by_cases ht : t ∈ Set.Icc c s
      · rw [extNegPart_mulIndicator_pos ht]; exact ext_finite (max_eq_right (by linarith))
      · exact extNegPart_mulIndicator_neg ht
    rw [hz]; exact nnIntegral_zero_1D
  have hpos_eq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun t => extPosPart (TINT_CNV_00002_mulMeasure
        (ofRealFun (fun _ => k) t) (extIndicator (Set.Icc c s) t))) =
      ofReal k * ofReal (s - c) := by
    have hfun : (fun t => extPosPart (TINT_CNV_00002_mulMeasure
        (ofRealFun (fun _ => k) t) (extIndicator (Set.Icc c s) t))) =
        fun t => ofReal k * ofReal (TINT_DEF_00024_indicator (Set.Icc c s) t) := by
      ext t; by_cases ht : t ∈ Set.Icc c s
      · rw [extPosPart_mulIndicator_pos ht]
        simp only [ofRealFun, extPosPart, TINT_DEF_00024_indicator, if_pos ht,
          ofReal_of_nonneg hk, ofReal_of_nonneg zero_le_one]
        exact ext_finite (by rw [mul_one])
      · rw [extPosPart_mulIndicator_neg ht]
        simp only [TINT_DEF_00024_indicator, if_neg ht, ofReal_of_nonneg hk, ofReal_of_nonneg le_rfl]
        exact ext_finite (mul_zero k).symm
    rw [hfun, (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
        (fun t => ofReal (TINT_DEF_00024_indicator (Set.Icc c s) t))
        (fun t => ofReal (TINT_DEF_00024_indicator (Set.Icc c s) t))).2.2.1 k hk,
      nnIntegral_nnIndicator_1D hm_cs, (lebesgue1D_Icc_mem_and_vol hcs).2]
  unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
  rw [hpos_eq, hneg0, (show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl), sub_zero,
      ofReal_of_nonneg hk, ofReal_of_nonneg (sub_nonneg.mpr hcs)]
  rfl

/-- Si `f : ℝ → NNExtReal` es medible con `∫_{[a, b]} f dλ₁ < ∞`, dado `ε > 0` existe una
función `u₁ : ℝ → NNExtReal` semicontinua inferiormente en todo `ℝ` tal que `f ≤ u₁` en `[a, b]`
y `∫_{[a, b]} u₁ dλ₁ < ∫_{[a, b]} f dλ₁ + ε`. -/
lemma vitali_caratheodory_upper_lsc {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    {f : ℝ → TINT_DEF_00015_NNExtReal}
    (hf_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D f)
    (_hf_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) f < posInf) :
    ∃ u₁ : ℝ → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D u₁ ∧
      (∀ x ∈ Set.Icc a b, f x ≤ u₁ x) ∧
      (∀ x₀ ∈ Set.Icc a b, ∀ r : ℝ, TINT_DEF_00015_ExtReal.finite r < (u₁ x₀).toExtReal →
        ∃ δ > 0, ∀ x ∈ Set.Icc a b, |x - x₀| < δ →
          TINT_DEF_00015_ExtReal.finite r < (u₁ x).toExtReal) ∧
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) u₁ ≤
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) f + ofReal ε := by
  classical
  have hIcc_m : Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    (lebesgue1D_Icc_mem_and_vol hab).1
  let s := fun k => TINT_THM_00028_dyadicApprox f hf_m k
  have hs_prop := TINT_THM_00028_simple_approximation f hf_m
  -- Incrementos `Δ_k(x) = s_{k+1}(x) - s_k(x) = ∑_{j < M_k} (1/2^{k+1}) · 1_{E_{k,j}}(x)`
  let M : ℕ → ℕ := fun k => (k + 1) * 2 ^ (k + 1)
  let step : ℕ → ℝ := fun k => 1 / (2 : ℝ) ^ (k + 1)
  have hstep_pos : ∀ k, 0 < step k := fun k => by dsimp [step]; positivity
  let E : ∀ k, Fin (M k) → Set ℝ := fun k j =>
    { x ∈ Set.Icc a b | ((j.val + 1 : ℕ) : ℝ) * step k ≤ s (k + 1) x - s k x }
  have hE_m : ∀ k (j : Fin (M k)), E k j ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k j => by
    have hs1 : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (s (k + 1)).toNNFun :=
      (s (k + 1)).measurable
    have hs0 : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (s k).toNNFun :=
      (s k).measurable
    have hge : { x : ℝ | ((j.val + 1 : ℕ) : ℝ) * step k ≤ s (k + 1) x - s k x } ∈
        TINT_DEF_00022_lebesgueSigma1D.sets := by
      let r : ℝ := ((j.val + 1 : ℕ) : ℝ) * step k
      have hgt_m : ∀ t : ℝ, { x : ℝ | t < s (k + 1) x - s k x } ∈
          TINT_DEF_00022_lebesgueSigma1D.sets := fun t => by
        let A : ℕ → Set ℝ := fun n =>
          match Encodable.decode (α := ℚ) n with
          | some q => { x : ℝ | (q : ℝ) < s (k + 1) x } ∩ { x : ℝ | s k x < (q : ℝ) - t }
          | none => ∅
        have hEq : { x : ℝ | t < s (k + 1) x - s k x } = ⋃ n : ℕ, A n := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
          constructor
          · intro h
            have h' : t < (s (k + 1)).toFun x - (s k).toFun x := h
            have hlt : (s k).toFun x + t < (s (k + 1)).toFun x := by linarith
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
            refine ⟨Encodable.encode q, ?_⟩
            dsimp [A]; rw [Encodable.encodek]
            refine ⟨hq2, ?_⟩; change (s k).toFun x < (q : ℝ) - t; linarith [hq1]
          · rintro ⟨n, hn⟩; dsimp [A] at hn
            cases hd : Encodable.decode (α := ℚ) n with
            | none => rw [hd] at hn; exact hn.elim
            | some q => rw [hd] at hn; have h1 : (q : ℝ) < s (k + 1) x := hn.1; have h2 : s k x < (q : ℝ) - t := hn.2; linarith
        rw [hEq]
        refine TINT_DEF_00022_lebesgueSigma1D.iUnion_mem A fun n => ?_
        dsimp [A]
        cases Encodable.decode (α := ℚ) n with
        | none => exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
        | some q =>
          have h1 : { x : ℝ | (q : ℝ) < s (k + 1) x } ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
            (s (k + 1)).measurable (q : ℝ)
          have h2 : { x : ℝ | s k x < (q : ℝ) - t } ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
            (TINT_PRO_00029_ray_equivalences TINT_DEF_00022_lebesgueSigma1D
              (ofRealFun (s k).toFun)).2.1.mp (realMeasurable_simple_1D (s k)) ((q : ℝ) - t)
          exact TINT_DEF_00022_lebesgueSigma1D.inter_mem h1 h2
      let B : ℕ → Set ℝ := fun n => { x : ℝ | r - 1 / ((n : ℝ) + 1) < s (k + 1) x - s k x }
      have hEq : { x : ℝ | r ≤ s (k + 1) x - s k x } = ⋂ n : ℕ, B n := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter, B]
        constructor
        · intro h n; linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
        · intro h; refine le_of_forall_pos_le_add fun δ hδ => ?_
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
          have h1 : 1 / ((n : ℝ) + 1) < δ := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hδ).mp hn; nlinarith
          linarith [h n]
      rw [hEq]
      exact TINT_DEF_00022_lebesgueSigma1D.iInter_mem B fun n => hgt_m _
    exact TINT_DEF_00022_lebesgueSigma1D.inter_mem hIcc_m hge
  -- Verificar que `s_{k+1}(x) - s_k(x)` es múltiplo entero de `step k` en `[0, k + 1]`
  have hstep_repr : ∀ k x, x ∈ Set.Icc a b →
      s (k + 1) x - s k x = ∑ j : Fin (M k), step k * TINT_DEF_00024_indicator (E k j) x := by
    intro k x hx
    have hsk_mult : ∃ p : ℕ, s k x = (p : ℝ) / 2 ^ k ∧ p ≤ k * 2 ^ k := by
      by_cases htop : x ∈ TINT_THM_00028_dyadicTop f k
      · exact ⟨k * 2 ^ k, by
          rw [dyadicApprox_eval_top hf_m k htop, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [this], le_rfl⟩
      · have hlt : f x < finite (k : ℝ) (Nat.cast_nonneg k) := by
          unfold TINT_THM_00028_dyadicTop at htop; exact lt_of_not_ge htop
        obtain ⟨j, hj, hxL⟩ := exists_dyadicLevel_of_lt f k hlt
        exact ⟨j, dyadicApprox_eval_level hf_m k hj hxL, le_of_lt hj⟩
    have hsk1_mult : ∃ q : ℕ, s (k + 1) x = (q : ℝ) / 2 ^ (k + 1) ∧ q ≤ M k := by
      by_cases htop : x ∈ TINT_THM_00028_dyadicTop f (k + 1)
      · exact ⟨M k, by
          rw [dyadicApprox_eval_top hf_m (k + 1) htop]
          dsimp [M]; push_cast
          have : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
          field_simp [this], le_rfl⟩
      · have hlt : f x < finite ((k + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) := by
          unfold TINT_THM_00028_dyadicTop at htop; exact lt_of_not_ge htop
        obtain ⟨j, hj, hxL⟩ := exists_dyadicLevel_of_lt f (k + 1) hlt
        exact ⟨j, dyadicApprox_eval_level hf_m (k + 1) hj hxL, le_of_lt hj⟩
    obtain ⟨p, hp_eq, _⟩ := hsk_mult
    obtain ⟨q, hq_eq, hq_le⟩ := hsk1_mult
    have hmono : s k x ≤ s (k + 1) x := hs_prop.2.1 k x
    have hp2_le_q : 2 * p ≤ q := by
      have h1 : (p : ℝ) / 2 ^ k ≤ (q : ℝ) / 2 ^ (k + 1) := by rwa [hp_eq, hq_eq] at hmono
      have h2pos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      have h2 : (2 * p : ℝ) ≤ (q : ℝ) := by
        have h3 := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k) h2pos).mp h1
        rw [pow_succ] at h3
        nlinarith [show (0 : ℝ) < 2 ^ k by positivity]
      exact_mod_cast h2
    let m : ℕ := q - 2 * p
    have hm_le : m ≤ M k := Nat.sub_le_of_le_add (by omega)
    have hdiff_eq : s (k + 1) x - s k x = (m : ℝ) * step k := by
      rw [hq_eq, hp_eq]; dsimp [step, m]
      rw [Nat.cast_sub hp2_le_q, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      have : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [this]
    rw [hdiff_eq]
    have hcard : ∑ j : Fin (M k), (if j.val < m then step k else 0) = (m : ℝ) * step k := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter (fun j : Fin (M k) => j.val < m)).card = m := by
        have hbij : (Finset.univ.filter (fun j : Fin (M k) => j.val < m)).card =
            (Finset.range m).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            have hn' : n < m := Finset.mem_range.mp hn
            exact ⟨⟨n, lt_of_lt_of_le hn' hm_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      rw [hc]
    rw [← hcard]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmem_iff : x ∈ E k j ↔ j.val < m := by
      simp only [E, Set.mem_setOf_eq, hx, true_and, hdiff_eq]
      rw [mul_le_mul_iff_of_pos_right (hstep_pos k)]
      constructor
      · intro h; have : j.val + 1 ≤ m := by exact_mod_cast h
        omega
      · intro h; exact_mod_cast (show j.val + 1 ≤ m by omega)
    unfold TINT_DEF_00024_indicator
    by_cases hj : j.val < m
    · rw [if_pos (hmem_iff.mpr hj), if_pos hj, mul_one]
    · rw [if_neg (mt hmem_iff.mp hj), if_neg hj, mul_zero]
  -- Cubrir cada `E_{k,j}` con un abierto `V_{k,j}` de exceso `< ε / (2^{k+1} * (k + 1))`
  have hcover : ∀ k (j : Fin (M k)),
      ∃ V : Set ℝ, IsOpen V ∧ E k j ⊆ V ∧
        TINT_DEF_00022_lebesgueMeasure1D V <
          TINT_DEF_00022_lebesgueMeasure1D (E k j) +
          ofReal (ε / ((2 : ℝ) ^ (k + 1) * (k + 1))) := fun k j => by
    have hfin : TINT_DEF_00022_lebesgueOuter1D (E k j) < posInf :=
      lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono (fun x hx => hx.1))
        (by
          change TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) < posInf
          rw [(lebesgue1D_Icc_mem_and_vol hab).2]; exact finite_lt_posInf _ _)
    exact lebesgue1D_open_cover_of_finite (by positivity) hfin
  choose V hV_open hEV hV_lt using hcover
  -- Construir `w_k(x) := ∑_{j < M_k} step k · 1_{V_{k,j}}(x)` y `u₁(x) := ∑'_k w_k(x)`
  let w : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun k x =>
    ofReal (∑ j : Fin (M k), step k * TINT_DEF_00024_indicator (V k j) x)
  let u₁ : ℝ → TINT_DEF_00015_NNExtReal := fun x =>
    TINT_DEF_00016_extSeries (fun k => w k x)
  have hw_nn : ∀ k x, 0 ≤ ∑ j : Fin (M k), step k * TINT_DEF_00024_indicator (V k j) x :=
    fun k x => Finset.sum_nonneg fun j _ =>
      mul_nonneg (le_of_lt (hstep_pos k)) (by unfold TINT_DEF_00024_indicator; split_ifs <;> linarith)
  have hw_meas : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (w k) := fun k => by
    let sk : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
      TINT_DEF_00024_SimpleNNFun.ofFinsetSum (Finset.univ : Finset (Fin (M k)))
        (fun _ => step k) (fun j => V k j) (fun _ _ => le_of_lt (hstep_pos k))
        (fun j _ => isOpen_mem_lebesgueSigma1D (hV_open k j))
    have heq : w k = sk.toNNFun := by
      ext x
      change ofReal _ = finite (sk x) (sk.nonneg x)
      rw [ofReal_of_nonneg (hw_nn k x)]
      exact ext_finite (by simp [sk, TINT_DEF_00024_SimpleNNFun.ofFinsetSum])
    rw [heq]; exact sk.measurable
  have hu₁_meas : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D u₁ :=
    (TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D w hw_meas).1
  -- Semicontinuidad inferior de `u₁`
  have hu₁_lsc : ∀ x₀ ∈ Set.Icc a b, ∀ r : ℝ,
      TINT_DEF_00015_ExtReal.finite r < (u₁ x₀).toExtReal →
      ∃ δ > 0, ∀ x ∈ Set.Icc a b, |x - x₀| < δ →
        TINT_DEF_00015_ExtReal.finite r < (u₁ x).toExtReal := by
    intro x₀ _ r hr
    by_cases hr_neg : r < 0
    · refine ⟨1, zero_lt_one, fun x _ _ => ?_⟩
      cases hux : u₁ x with
      | posInf => change TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.posInf; trivial
      | finite v hv =>
        change r < v; linarith
    push Not at hr_neg
    have hlt_nn : finite r hr_neg < u₁ x₀ := by
      cases hu : u₁ x₀ with
      | posInf => exact finite_lt_posInf _ _
      | finite v hv => rw [hu] at hr; exact hr
    obtain ⟨t, ⟨N, rfl⟩, ht⟩ := exists_lt_of_lt_nnSup hlt_nn
    let wsum : ℝ → ℝ := fun x =>
      ∑ k ∈ Finset.range (N + 1), ∑ j : Fin (M k), step k * TINT_DEF_00024_indicator (V k j) x
    have hsub : ∀ x (m : ℕ), ∑ k ∈ Finset.range m, w k x =
        ofReal (∑ k ∈ Finset.range m,
          ∑ j : Fin (M k), step k * TINT_DEF_00024_indicator (V k j) x) := fun x m => by
      induction m with
      | zero => simp; rfl
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        dsimp [w]
        rw [ofReal_of_nonneg (Finset.sum_nonneg fun k _ => hw_nn k x),
            ofReal_of_nonneg (hw_nn m x),
            ofReal_of_nonneg (add_nonneg (Finset.sum_nonneg fun k _ => hw_nn k x) (hw_nn m x))]
        rfl
    have hwsum_eq : ∀ x, TINT_DEF_00016_partialSum (fun k => w k x) N = ofReal (wsum x) := fun x => by
      unfold TINT_DEF_00016_partialSum
      exact hsub x (N + 1)
    rw [hwsum_eq x₀, ofReal_of_nonneg (Finset.sum_nonneg fun k _ => hw_nn k x₀)] at ht
    have hlt_r : r < wsum x₀ := ht
    -- Abierto `W := ⋂_{k < N + 1} ⋂_{j : x₀ ∈ V k j} V k j`
    let W : Set ℝ := ⋂ k ∈ Finset.range (N + 1), ⋂ j ∈ Finset.univ.filter (fun j : Fin (M k) => x₀ ∈ V k j), V k j
    have hW_open : IsOpen W :=
      isOpen_biInter_finset fun k _ => isOpen_biInter_finset fun j _ => hV_open k j
    have hx₀W : x₀ ∈ W := by
      simp only [W, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      intro _ _ _ hj; exact hj
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀W
    refine ⟨δ, hδ, fun x _ hxδ => ?_⟩
    have hxW : x ∈ W := hball (by rwa [Metric.mem_ball, Real.dist_eq])
    have hw_le : wsum x₀ ≤ wsum x := by
      refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hstep_pos k))
      unfold TINT_DEF_00024_indicator
      by_cases hj : x₀ ∈ V k j
      · have hxj : x ∈ V k j := by
          simp only [W, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and] at hxW
          exact hxW k hk j hj
        rw [if_pos hj, if_pos hxj]
      · rw [if_neg hj]; split_ifs <;> linarith
    have hle_u : TINT_DEF_00016_partialSum (fun k => w k x) N ≤ u₁ x :=
      le_nnSup ⟨N, rfl⟩
    rw [hwsum_eq x, ofReal_of_nonneg (Finset.sum_nonneg fun k _ => hw_nn k x)] at hle_u
    have hlt_ext : TINT_DEF_00015_ExtReal.finite r <
        (finite (wsum x) (Finset.sum_nonneg fun k _ => hw_nn k x)).toExtReal := by
      change r < wsum x; exact lt_of_lt_of_le hlt_r hw_le
    exact lt_of_lt_of_le hlt_ext (by cases hux : u₁ x with
        | posInf => change TINT_DEF_00015_ExtReal.finite _ ≤ TINT_DEF_00015_ExtReal.posInf; trivial
        | finite v hv => rw [hux] at hle_u; exact hle_u)
  -- `f(x) ≤ u₁(x)` en `[a, b]`
  have hle_u₁ : ∀ x ∈ Set.Icc a b, f x ≤ u₁ x := fun x hx => by
    have hΔ_le : ∀ k, ofReal (s (k + 1) x - s k x) ≤ w k x := fun k => by
      rw [hstep_repr k x hx]
      dsimp [w]
      have h1 : 0 ≤ ∑ j : Fin (M k), step k * TINT_DEF_00024_indicator (E k j) x :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (le_of_lt (hstep_pos k)) (by unfold TINT_DEF_00024_indicator; split_ifs <;> linarith)
      rw [ofReal_of_nonneg h1, ofReal_of_nonneg (hw_nn k x)]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by
          unfold TINT_DEF_00024_indicator
          by_cases h : x ∈ E k j
          · rw [if_pos h, if_pos (hEV k j h)]
          · rw [if_neg h]; split_ifs <;> linarith) (le_of_lt (hstep_pos k))
    have hs0_zero : ∀ y, s 0 y = 0 := fun y => by
      have htop0 : y ∈ TINT_THM_00028_dyadicTop f 0 := by
        unfold TINT_THM_00028_dyadicTop
        simp only [Set.mem_setOf_eq, Nat.cast_zero]
        exact zero_le (f y)
      simpa using dyadicApprox_eval_top hf_m 0 htop0
    have htel : ∀ N : ℕ, (s (N + 1)).toNNFun x ≤ TINT_DEF_00016_partialSum (fun k => w k x) N := fun N => by
      have hsum_le : ofReal (∑ k ∈ Finset.range (N + 1), (s (k + 1) x - s k x)) ≤
          TINT_DEF_00016_partialSum (fun k => w k x) N := by
        induction N with
        | zero =>
          unfold TINT_DEF_00016_partialSum
          simpa [Finset.range_one] using hΔ_le 0
        | succ N ih =>
          unfold TINT_DEF_00016_partialSum at ih ⊢
          rw [Finset.sum_range_succ (f := fun k => s (k + 1) x - s k x) (N + 1),
              Finset.sum_range_succ (f := fun k => w k x) (N + 1)]
          have hnn1 : 0 ≤ ∑ k ∈ Finset.range (N + 1), (s (k + 1) x - s k x) :=
            Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hs_prop.2.1 k x)
          have hnn2 : 0 ≤ s (N + 2) x - s (N + 1) x := sub_nonneg.mpr (hs_prop.2.1 (N + 1) x)
          rw [ofReal_add_nn hnn1 hnn2]
          exact add_le_add' ih (hΔ_le (N + 1))
      rw [Finset.sum_range_sub (fun k => s k x) (N + 1), hs0_zero x, sub_zero] at hsum_le
      have hnonneg : 0 ≤ s (N + 1) x := (s (N + 1)).nonneg x
      rwa [ofReal_of_nonneg hnonneg] at hsum_le
    rw [← hs_prop.2.2.2.1 x]
    refine nnSup_le ?_
    rintro _ ⟨N, rfl⟩
    cases N with
    | zero =>
      dsimp only
      have h0 : (s 0).toNNFun x = 0 := by
        change finite (s 0 x) _ = finite 0 le_rfl; exact ext_finite (hs0_zero x)
      rw [h0]; exact zero_le _
    | succ N => exact le_trans (htel N) (le_nnSup ⟨N, rfl⟩)
  -- Cota integral `∫_{[a, b]} u₁ dλ₁ ≤ ∫_{[a, b]} f dλ₁ + ε`
  have hu₁_int_le :
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) u₁ ≤
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) f + ofReal ε := by
    have hbl := TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D
      (fun k x => nnMulIndicator (Set.Icc a b) (w k) x)
      (fun k => nnMeasurable_mul (hw_meas k) (nnMeasurable_nnIndicator hIcc_m))
    have hrew : (fun x => nnMulIndicator (Set.Icc a b) u₁ x) =
        fun x => TINT_DEF_00016_extSeries (fun k => nnMulIndicator (Set.Icc a b) (w k) x) := by
      ext x; by_cases hx : x ∈ Set.Icc a b
      · rw [nnMulIndicator_pos hx]
        change TINT_DEF_00016_extSeries (fun k => w k x) = _
        congr 1; ext k; exact (nnMulIndicator_pos hx).symm
      · rw [nnMulIndicator_neg hx]
        symm; exact le_antisymm (nnSup_le (by
          rintro _ ⟨N, rfl⟩; unfold TINT_DEF_00016_partialSum
          rw [Finset.sum_eq_zero fun k _ => nnMulIndicator_neg hx])) (zero_le _)
    have hterm_le : ∀ k : ℕ,
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (w k) ≤
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
          (fun x => ofReal (s (k + 1) x - s k x)) + ofReal (ε / (2 : ℝ) ^ (k + 1)) := fun k => by
      have hw_sum_int :
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (w k) ≤
          ∑ j : Fin (M k), ofReal (step k) * TINT_DEF_00022_lebesgueMeasure1D (V k j) := by
        calc TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (w k)
            ≤ TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (w k) :=
              (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
                by_cases hx : x ∈ Set.Icc a b
                · simp [TINT_DEF_00024_nnIndicator, hx]
                · simp [TINT_DEF_00024_nnIndicator, hx]
          _ = ∑ j : Fin (M k), ofReal (step k) * TINT_DEF_00022_lebesgueMeasure1D (V k j) := by
              let sk : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
                TINT_DEF_00024_SimpleNNFun.ofFinsetSum (Finset.univ : Finset (Fin (M k)))
                  (fun _ => step k) (fun j => V k j) (fun _ _ => le_of_lt (hstep_pos k))
                  (fun j _ => isOpen_mem_lebesgueSigma1D (hV_open k j))
              have heq : w k = sk.toNNFun := by
                ext x
                change ofReal _ = finite (sk x) (sk.nonneg x)
                rw [ofReal_of_nonneg (hw_nn k x)]
                exact ext_finite (by simp [sk, TINT_DEF_00024_SimpleNNFun.ofFinsetSum])
              rw [heq, TINT_PRO_00032_consistent_simple TINT_DEF_00022_lebesgueMeasure1D sk]
              exact TINT_PRO_00031_repr_independent TINT_DEF_00022_lebesgueMeasure1D sk
                Finset.univ (fun _ => step k) (fun j => V k j)
                (fun _ _ => le_of_lt (hstep_pos k))
                (fun j _ => isOpen_mem_lebesgueSigma1D (hV_open k j))
                (fun x => by simp [sk, TINT_DEF_00024_SimpleNNFun.ofFinsetSum])
      have hE_sum_int :
          ∑ j : Fin (M k), ofReal (step k) * TINT_DEF_00022_lebesgueMeasure1D (E k j) =
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
            (fun x => ofReal (s (k + 1) x - s k x)) := by
        let skE : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
          TINT_DEF_00024_SimpleNNFun.ofFinsetSum (Finset.univ : Finset (Fin (M k)))
            (fun _ => step k) (fun j => E k j) (fun _ _ => le_of_lt (hstep_pos k))
            (fun j _ => hE_m k j)
        have heq : (fun x => nnMulIndicator (Set.Icc a b)
            (fun y => ofReal (s (k + 1) y - s k y)) x) = skE.toNNFun := by
          ext x; by_cases hx : x ∈ Set.Icc a b
          · rw [nnMulIndicator_pos hx]
            change ofReal _ = finite (skE x) (skE.nonneg x)
            rw [ofReal_of_nonneg (sub_nonneg.mpr (hs_prop.2.1 k x))]
            exact ext_finite (by rw [hstep_repr k x hx]; simp [skE, TINT_DEF_00024_SimpleNNFun.ofFinsetSum])
          · rw [nnMulIndicator_neg hx]
            have h0 : skE x = 0 := by
              simp only [skE, TINT_DEF_00024_SimpleNNFun.ofFinsetSum]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hnot : x ∉ E k j := fun h => hx h.1
              simp [TINT_DEF_00024_indicator, hnot]
            change (0 : TINT_DEF_00015_NNExtReal) = finite (skE x) (skE.nonneg x)
            exact ext_finite h0.symm
        change _ = TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => nnMulIndicator (Set.Icc a b) (fun y => ofReal (s (k + 1) y - s k y)) x)
        rw [heq, TINT_PRO_00032_consistent_simple TINT_DEF_00022_lebesgueMeasure1D skE]
        exact (TINT_PRO_00031_repr_independent TINT_DEF_00022_lebesgueMeasure1D skE
          Finset.univ (fun _ => step k) (fun j => E k j)
          (fun _ _ => le_of_lt (hstep_pos k)) (fun j _ => hE_m k j)
          (fun x => by simp [skE, TINT_DEF_00024_SimpleNNFun.ofFinsetSum])).symm
      calc TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (w k)
          ≤ ∑ j : Fin (M k), ofReal (step k) * TINT_DEF_00022_lebesgueMeasure1D (V k j) := hw_sum_int
        _ ≤ ∑ j : Fin (M k), ofReal (step k) *
              (TINT_DEF_00022_lebesgueMeasure1D (E k j) +
                ofReal (ε / ((2 : ℝ) ^ (k + 1) * (k + 1)))) :=
            nnExtReal_finset_sum_le _ _ _ fun j _ => mul_le_mul' le_rfl (le_of_lt (hV_lt k j))
        _ = (∑ j : Fin (M k), ofReal (step k) * TINT_DEF_00022_lebesgueMeasure1D (E k j)) +
            (∑ _j : Fin (M k), ofReal (step k) * ofReal (ε / ((2 : ℝ) ^ (k + 1) * (k + 1)))) := by
            rw [← nnExtReal_finset_sum_add]
            exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
        _ = TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
              (fun x => ofReal (s (k + 1) x - s k x)) + ofReal (ε / (2 : ℝ) ^ (k + 1)) := by
            rw [hE_sum_int]; congr 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            have hm_val : (M k : ℝ) * (step k * (ε / ((2 : ℝ) ^ (k + 1) * (k + 1)))) =
                ε / (2 : ℝ) ^ (k + 1) := by
              dsimp [M, step]; push_cast
              have h1 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
              have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
              field_simp [h1, h2]
            have hmul : ofReal (step k) * ofReal (ε / ((2 : ℝ) ^ (k + 1) * (k + 1))) =
                ofReal (step k * (ε / ((2 : ℝ) ^ (k + 1) * (k + 1)))) := by
              rw [ofReal_of_nonneg (le_of_lt (hstep_pos k)),
                  ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity)]; rfl
            rw [hmul]
            have hnsmul : ∀ n : ℕ, ∀ r : ℝ, 0 ≤ r → n • ofReal r = ofReal ((n : ℝ) * r) := by
              intro n r hr; induction n with
              | zero => simp; rfl
              | succ n ih =>
                rw [succ_nsmul, ih, Nat.cast_succ, add_mul, one_mul,
                    ofReal_add_nn (mul_nonneg (Nat.cast_nonneg n) hr) hr]
            rw [hnsmul (M k) _ (by positivity), hm_val]
    have hseries_eps : TINT_DEF_00016_extSeries (fun k => ofReal (ε / (2 : ℝ) ^ (k + 1))) ≤
        ofReal ε := by
      refine nnSup_le ?_
      rintro _ ⟨N, rfl⟩
      unfold TINT_DEF_00016_partialSum
      have hfin : ∀ m : ℕ, ∑ k ∈ Finset.range m, ofReal (ε / (2 : ℝ) ^ (k + 1)) =
          ofReal (∑ k ∈ Finset.range m, ε / (2 : ℝ) ^ (k + 1)) := fun m => by
        induction m with
        | zero => simp; rfl
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
              ofReal_add_nn (Finset.sum_nonneg fun k _ => by positivity) (by positivity)]
      rw [hfin (N + 1), ofReal_of_nonneg (Finset.sum_nonneg fun k _ => by positivity),
          ofReal_of_nonneg (le_of_lt hε)]
      change (∑ k ∈ Finset.range (N + 1), ε / (2 : ℝ) ^ (k + 1)) ≤ ε
      have hgeo : ∑ k ∈ Finset.range (N + 1), ε / (2 : ℝ) ^ (k + 1) =
          ε * (1 - (1 / 2 : ℝ) ^ (N + 1)) := by
        induction N with
        | zero => simp; ring
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          change ε * (1 - (1 / 2 : ℝ) ^ (N + 1)) + ε / (2 : ℝ) ^ (N + 1 + 1) =
            ε * (1 - (1 / 2 : ℝ) ^ (N + 1 + 1))
          rw [pow_succ (1 / 2 : ℝ) (N + 1), pow_succ (2 : ℝ) (N + 1), one_div_pow]
          have h2 : (2 : ℝ) ^ (N + 1) ≠ 0 := by positivity
          field_simp [h2]; ring
      rw [hgeo]
      have : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
      nlinarith
    have hseries_Δ : TINT_DEF_00016_extSeries
        (fun k => TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
          (fun x => ofReal (s (k + 1) x - s k x))) ≤
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) f := by
      refine nnSup_le ?_
      rintro _ ⟨N, rfl⟩
      unfold TINT_DEF_00016_partialSum
      have htel_int : ∀ m : ℕ,
          ∑ k ∈ Finset.range m,
            TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
              (fun x => ofReal (s (k + 1) x - s k x)) =
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
            (s m).toNNFun := fun m => by
        induction m with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          have hs0 : (fun x => nnMulIndicator (Set.Icc a b) (s 0).toNNFun x) =
              fun _ => 0 := by
            ext x
            have htop0 : x ∈ TINT_THM_00028_dyadicTop f 0 := by
              unfold TINT_THM_00028_dyadicTop; simp only [Set.mem_setOf_eq, Nat.cast_zero]; exact zero_le (f x)
            have h0x : s 0 x = 0 := by simpa using dyadicApprox_eval_top hf_m 0 htop0
            have h0 : (s 0).toNNFun x = 0 := by
              change finite (s 0 x) _ = finite 0 le_rfl; exact ext_finite h0x
            by_cases hx : x ∈ Set.Icc a b
            · rw [nnMulIndicator_pos hx, h0]
            · rw [nnMulIndicator_neg hx]
          change (0 : TINT_DEF_00015_NNExtReal) = TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun x => nnMulIndicator (Set.Icc a b) (s 0).toNNFun x)
          rw [hs0, nnIntegral_zero_1D]
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hm_Δ : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
              (fun x => nnMulIndicator (Set.Icc a b)
                (fun y => ofReal (s (m + 1) y - s m y)) x) := by
            let skE : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
              TINT_DEF_00024_SimpleNNFun.ofFinsetSum (Finset.univ : Finset (Fin (M m)))
                (fun _ => step m) (fun j => E m j) (fun _ _ => le_of_lt (hstep_pos m))
                (fun j _ => hE_m m j)
            have heq : (fun x => nnMulIndicator (Set.Icc a b)
                (fun y => ofReal (s (m + 1) y - s m y)) x) = skE.toNNFun := by
              ext x; by_cases hx : x ∈ Set.Icc a b
              · rw [nnMulIndicator_pos hx]
                change ofReal _ = finite (skE x) (skE.nonneg x)
                rw [ofReal_of_nonneg (sub_nonneg.mpr (hs_prop.2.1 m x))]
                exact ext_finite (by rw [hstep_repr m x hx]; simp [skE, TINT_DEF_00024_SimpleNNFun.ofFinsetSum])
              · rw [nnMulIndicator_neg hx]
                have h0 : skE x = 0 := by
                  simp only [skE, TINT_DEF_00024_SimpleNNFun.ofFinsetSum]
                  refine Finset.sum_eq_zero fun j _ => ?_
                  simp [TINT_DEF_00024_indicator, show x ∉ E m j from fun h => hx h.1]
                change (0 : TINT_DEF_00015_NNExtReal) = finite (skE x) (skE.nonneg x)
                exact ext_finite h0.symm
            rw [heq]; exact skE.measurable
          have hm_s := nnMeasurable_mul (nnMeasurable_simple_1D (s m)) (nnMeasurable_nnIndicator hIcc_m)
          change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun x => (s m).toNNFun x * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) +
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun x => nnMulIndicator (Set.Icc a b) (fun y => ofReal (s (m + 1) y - s m y)) x) =
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun x => (s (m + 1)).toNNFun x * TINT_DEF_00024_nnIndicator (Set.Icc a b) x)
          rw [← (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D hm_s hm_Δ).1]
          congr 1; ext x; by_cases hx : x ∈ Set.Icc a b
          · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, nnMulIndicator_pos hx]
            have h1 : (s m).toNNFun x = ofReal (s m x) := by
              rw [ofReal_of_nonneg ((s m).nonneg x)]; rfl
            have h2 : (s (m + 1)).toNNFun x = ofReal (s (m + 1) x) := by
              rw [ofReal_of_nonneg ((s (m + 1)).nonneg x)]; rfl
            rw [h1, h2, ← ofReal_add_nn ((s m).nonneg x) (sub_nonneg.mpr (hs_prop.2.1 m x))]
            congr 1; ring
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, nnMulIndicator_neg hx, add_zero]
      change TINT_DEF_00016_partialSum _ N ≤ _; unfold TINT_DEF_00016_partialSum; rw [htel_int (N + 1)]
      exact (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
        by_cases hx : x ∈ Set.Icc a b
        · simp [TINT_DEF_00024_nnIndicator, hx]; exact hs_prop.2.2.1 (N + 1) x
        · simp [TINT_DEF_00024_nnIndicator, hx]
    have hsplit_series :
        TINT_DEF_00016_extSeries (fun k =>
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
            (fun x => ofReal (s (k + 1) x - s k x)) + ofReal (ε / (2 : ℝ) ^ (k + 1))) ≤
        TINT_DEF_00016_extSeries (fun k =>
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
            (fun x => ofReal (s (k + 1) x - s k x))) +
        TINT_DEF_00016_extSeries (fun k => ofReal (ε / (2 : ℝ) ^ (k + 1))) := by
      refine nnSup_le ?_; rintro _ ⟨N, rfl⟩
      unfold TINT_DEF_00016_partialSum
      rw [nnExtReal_finset_sum_add]
      exact add_le_add' (le_nnSup ⟨N, rfl⟩) (le_nnSup ⟨N, rfl⟩)
    calc TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) u₁
        = TINT_DEF_00016_extSeries (fun k =>
            TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (w k)) := by
            have h := hbl.2
            change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun x => nnMulIndicator (Set.Icc a b) u₁ x) = _
            rw [hrew]; exact h
      _ ≤ TINT_DEF_00016_extSeries (fun k =>
            TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
              (fun x => ofReal (s (k + 1) x - s k x)) + ofReal (ε / (2 : ℝ) ^ (k + 1))) :=
            TINT_THM_00022_mono hterm_le
      _ ≤ _ := hsplit_series
      _ ≤ TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) f + ofReal ε :=
            add_le_add' hseries_Δ hseries_eps
  exact ⟨u₁, hu₁_meas, hle_u₁, hu₁_lsc, hu₁_int_le⟩

/-! ### `TINT-THM-00065` (§12.2.1) — Obstrucción estructural de la integrabilidad absoluta -/

/-- `TINT-THM-00065` (Parte 1) — Equivalencia triple para funciones derivables en todo `[a, b]`. -/
theorem TINT_THM_00065_everywhere_deriv_equiv {a b : ℝ} (hab : a < b) (F F' : ℝ → ℝ)
    (hFd : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (F' x) (Set.Icc a b) x) :
    (TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc a b) x)) ↔
      TINT_DEF_00011_IsBV hab F) ∧
    (TINT_DEF_00011_IsBV hab F ↔ TINT_DEF_00045_IsACOnIcc a b F) ∧
    (TINT_DEF_00045_IsACOnIcc a b F →
      ∀ x ∈ Set.Icc a b,
        F x - F a = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
          (Set.Icc a x) (ofRealFun F')) := by
  classical
  have hF_cont : ContinuousOn F (Set.Icc a b) := fun x hx => (hFd x hx).continuousWithinAt
  have hF_deriv_oo : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x := fun x hx =>
    (hFd x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  let fp : ℝ → ℝ := fun x =>
    if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt F L x } then deriv F x else 0
  have hfp_eq_oo : ∀ x ∈ Set.Ioo a b, fp x = F' x := fun x hx => by
    have hxI : x ∈ Set.Icc a b := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hd := hF_deriv_oo x hx
    simp only [fp, Set.mem_sdiff, Set.mem_setOf_eq, hxI, true_and, not_not]
    rw [if_pos ⟨F' x, hd⟩, hd.deriv]
  have hnull_ab : ({a, b} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
      TINT_DEF_00022_lebesgueMeasure1D {a, b} = 0 := by
    have h1 := lebesgue1D_singleton_zero a
    have h2 := lebesgue1D_singleton_zero b
    refine ⟨TINT_DEF_00022_lebesgueSigma1D.union_mem h1.1 h2.1, le_antisymm ?_ (zero_le _)⟩
    have hsub := lebesgue1D_union_le {a} {b}
    change TINT_DEF_00022_lebesgueOuter1D ({a} ∪ {b}) ≤ 0
    refine le_trans hsub ?_
    change TINT_DEF_00022_lebesgueMeasure1D {a} + TINT_DEF_00022_lebesgueMeasure1D {b} ≤ 0
    rw [h1.2, h2.2, add_zero]
  have hae_fp : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => ofRealFun fp x =
        TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc a b) x)) := by
    refine ⟨{a, b}, hnull_ab.1, hnull_ab.2, fun x hx => ?_⟩
    dsimp only
    by_cases hxI : x ∈ Set.Icc a b
    · have hxa : x ≠ a := fun h => hx (Or.inl h)
      have hxb : x ≠ b := fun h => hx (Or.inr h)
      have hxO : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩
      rw [mulMeasure_indicator_pos hxI]; exact congrArg TINT_DEF_00015_ExtReal.finite (hfp_eq_oo x hxO)
    · have hfp0 : fp x = 0 := by dsimp only [fp]; rw [if_neg (fun h => hxI h.1)]
      rw [mulMeasure_indicator_neg hxI]; exact congrArg TINT_DEF_00015_ExtReal.finite hfp0
  -- (iii) ⇒ (ii)
  have h32 : TINT_DEF_00045_IsACOnIcc a b F → TINT_DEF_00011_IsBV hab F := fun hAC =>
    ((TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab F).2 hAC).2.2
  -- (ii) ⇒ (i)
  have h21 : TINT_DEF_00011_IsBV hab F →
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc a b) x)) := by
    intro hBV
    have hbd := TINT_THM_00054_bv_diff_and_var_deriv hab hBV
    have hfp_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D (ofRealFun fp) := by
      refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨hbd.2.2.1, ?_⟩
      have heq_abs : (fun x => extAbs (ofRealFun fp x)) =
          fun x => nnMulIndicator (Set.Icc a b) (fun t => ofReal |fp t|) x := by
        ext x; by_cases hx : x ∈ Set.Icc a b
        · rw [nnMulIndicator_pos hx]; simp [ofRealFun]
        · have hfp0 : fp x = 0 := by dsimp only [fp]; rw [if_neg (fun h => hx h.1)]
          rw [nnMulIndicator_neg hx]; simp [ofRealFun, hfp0, zero_def]
      rw [heq_abs]
      exact lt_of_le_of_lt hbd.2.2.2.1 (finite_lt_posInf _ _)
    have hF'_m : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc a b) x)) := by
      intro r
      have hS1 := hbd.2.2.1 r
      have hdiff_sub : ({ x : ℝ | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc a b) x) } ∆
          { x : ℝ | r < fp x }) ⊆ {a, b} := by
        intro x hx; by_contra hnot
        have hEq : ofRealFun fp x =
            TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc a b) x) := by
          by_cases hxI : x ∈ Set.Icc a b
          · have hxa : x ≠ a := fun h => hnot (Or.inl h)
            have hxb : x ≠ b := fun h => hnot (Or.inr h)
            have hxO : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩
            rw [mulMeasure_indicator_pos hxI]; exact congrArg TINT_DEF_00015_ExtReal.finite (hfp_eq_oo x hxO)
          · rw [mulMeasure_indicator_neg hxI]; exact congrArg TINT_DEF_00015_ExtReal.finite (by dsimp only [fp]; rw [if_neg (fun h => hxI h.1)])
        simp only [Set.mem_symmDiff, Set.mem_setOf_eq] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← hEq] at h1; exact h2 h1
        · rw [← hEq] at h2; exact h2 h1
      have hsym_m : ({ x : ℝ | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc a b) x) } ∆
          { x : ℝ | r < fp x }) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
        exact (TINT_THM_00024_caratheodory TINT_DEF_00022_lebesgueOuter1D).2 {a, b}
          hnull_ab.1 hnull_ab.2 _ hdiff_sub
      have hEq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc a b) x) } =
          { x : ℝ | r < fp x } ∆
          ({ x : ℝ | TINT_DEF_00015_ExtReal.finite r <
            TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc a b) x) } ∆
            { x : ℝ | r < fp x }) := by
        ext x; simp only [Set.mem_symmDiff, Set.mem_setOf_eq]
        by_cases h1 : TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc a b) x) <;>
        by_cases h2 : r < fp x <;> simp [h1, h2]
      rw [hEq]
      exact TINT_DEF_00022_lebesgueSigma1D.union_mem
        (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hS1 hsym_m)
        (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hsym_m hS1)
    exact (TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hfp_L1 hF'_m
      (ae_mono hae_fp fun _ h => h.symm)).1
  -- (ii) ⇒ (iii) vía Lusin (N) + Lema 10.4.5(1) + Banach–Zarecki
  have h23 : TINT_DEF_00011_IsBV hab F → TINT_DEF_00045_IsACOnIcc a b F := fun hBV => by
    refine (TINT_THM_00055_banach_zarecki hab F).mpr ⟨hF_cont, hBV, fun E hEsub hE0 => ?_⟩
    let Bm : ℕ → Set ℝ := fun m => { x ∈ E ∩ Set.Ioo a b | (m : ℝ) ≤ |F' x| ∧ |F' x| < (m : ℝ) + 1 }
    have hcov : E ⊆ (E ∩ {a, b}) ∪ ⋃ m : ℕ, Bm m := fun x hxE => by
      have hxI := hEsub hxE
      by_cases hxa : x = a
      · exact Or.inl ⟨hxE, Or.inl hxa⟩
      · by_cases hxb : x = b
        · exact Or.inl ⟨hxE, Or.inr hxb⟩
        · right
          refine Set.mem_iUnion.mpr ⟨Nat.floor |F' x|, ⟨hxE, lt_of_le_of_ne hxI.1 (Ne.symm hxa),
            lt_of_le_of_ne hxI.2 hxb⟩, Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
    have hFab0 : TINT_DEF_00022_lebesgueOuter1D (F '' (E ∩ {a, b})) = 0 := by
      have hsub : F '' (E ∩ {a, b}) ⊆ {F a} ∪ {F b} := by
        rintro _ ⟨x, ⟨_, rfl | rfl⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hsub)
        (le_trans (lebesgue1D_union_le _ _) ?_)) (zero_le _)
      change TINT_DEF_00022_lebesgueMeasure1D {F a} + TINT_DEF_00022_lebesgueMeasure1D {F b} ≤ 0
      rw [(lebesgue1D_singleton_zero (F a)).2, (lebesgue1D_singleton_zero (F b)).2, add_zero]
    have hBm0 : ∀ m : ℕ, TINT_DEF_00022_lebesgueOuter1D (F '' Bm m) = 0 := fun m => by
      have hle := (TINT_LEM_00014_image_outer_measure_bound hab F).1 (Bm m) ((m : ℝ) + 1)
        (fun x hx => hx.1.2) (by positivity)
        (fun x hx => ⟨F' x, hF_deriv_oo x hx.1.2, le_of_lt hx.2.2⟩)
      have hB0 : TINT_DEF_00022_lebesgueOuter1D (Bm m) = 0 :=
        le_antisymm (hE0 ▸ TINT_DEF_00022_lebesgueOuter1D.mono fun x hx => hx.1.1) (zero_le _)
      rw [hB0, mul_zero] at hle
      exact le_antisymm hle (zero_le _)
    have himg_cov : F '' E ⊆ F '' (E ∩ {a, b}) ∪ ⋃ m : ℕ, F '' Bm m := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hcov hx with h | h
      · exact Or.inl ⟨x, h, rfl⟩
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
        exact Or.inr (Set.mem_iUnion.mpr ⟨m, x, hm, rfl⟩)
    refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono himg_cov)
      (le_trans (lebesgue1D_union_le _ _) ?_)) (zero_le _)
    rw [hFab0, zero_add]
    refine le_trans (TINT_DEF_00022_lebesgueOuter1D.iUnion_le _) ?_
    have hser0 : TINT_DEF_00016_extSeries (fun m => TINT_DEF_00022_lebesgueOuter1D (F '' Bm m)) = 0 := by
      simp_rw [hBm0]; exact le_antisymm (nnSup_le (by rintro _ ⟨N, rfl⟩; unfold TINT_DEF_00016_partialSum; simp)) (zero_le _)
    rw [hser0]
  -- (i) ⇒ (iii) vía Vitali–Carathéodory + monotonía de `Ψ` por `sSup`
  have h13_aux : ∀ (G G' : ℝ → ℝ),
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt G (G' x) (Set.Icc a b) x) →
      ∀ (x₀ : ℝ), a < x₀ → x₀ ≤ b →
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun t => TINT_CNV_00002_mulMeasure (ofRealFun G' t) (extIndicator (Set.Icc a b) t)) →
      G x₀ - G a ≤ TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
        (Set.Icc a x₀) (ofRealFun G') := by
    intro G G' hGd x₀ hax₀ hx₀b hL1
    have hG_cont : ContinuousOn G (Set.Icc a b) := fun x hx => (hGd x hx).continuousWithinAt
    have hL1_sub := l1Integrable_restrict_Icc le_rfl hx₀b hL1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let fPos : ℝ → TINT_DEF_00015_NNExtReal := fun t => extPosPart (ofRealFun G' t)
    let fNeg : ℝ → TINT_DEF_00015_NNExtReal := fun t => extNegPart (ofRealFun G' t)
    have hIcc_m : Set.Icc a x₀ ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
      (lebesgue1D_Icc_mem_and_vol (le_of_lt hax₀)).1
    have hfp_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun t => nnMulIndicator (Set.Icc a x₀) fPos t) := by
      have hm := (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hL1_sub.1 hL1_sub.1).2.2.2.2.1
      convert hm using 1; ext t; by_cases ht : t ∈ Set.Icc a x₀
      · rw [nnMulIndicator_pos ht, extPosPart_mulIndicator_pos ht]
      · rw [nnMulIndicator_neg ht, extPosPart_mulIndicator_neg ht]
    have hfn_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun t => nnMulIndicator (Set.Icc a x₀) fNeg t) := by
      have hm := (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hL1_sub.1 hL1_sub.1).2.2.2.2.2.1
      convert hm using 1; ext t; by_cases ht : t ∈ Set.Icc a x₀
      · rw [nnMulIndicator_pos ht, extNegPart_mulIndicator_pos ht]
      · rw [nnMulIndicator_neg ht, extNegPart_mulIndicator_neg ht]
    have hfp_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀)
        (fun t => nnMulIndicator (Set.Icc a x₀) fPos t) < posInf := by
      have h := hL1_sub.2.1
      have heq : (fun t => nnMulIndicator (Set.Icc a x₀) (fun s => nnMulIndicator (Set.Icc a x₀) fPos s) t) =
          fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun G' t) (extIndicator (Set.Icc a x₀) t)) := by
        ext t; by_cases ht : t ∈ Set.Icc a x₀
        · rw [nnMulIndicator_pos ht, nnMulIndicator_pos ht, extPosPart_mulIndicator_pos ht]
        · rw [nnMulIndicator_neg ht, extPosPart_mulIndicator_neg ht]
      change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun t => nnMulIndicator (Set.Icc a x₀) (fun s => nnMulIndicator (Set.Icc a x₀) fPos s) t) < posInf
      rwa [heq]
    have hfn_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀)
        (fun t => nnMulIndicator (Set.Icc a x₀) fNeg t) < posInf := by
      have h := hL1_sub.2.2
      have heq : (fun t => nnMulIndicator (Set.Icc a x₀) (fun s => nnMulIndicator (Set.Icc a x₀) fNeg s) t) =
          fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun G' t) (extIndicator (Set.Icc a x₀) t)) := by
        ext t; by_cases ht : t ∈ Set.Icc a x₀
        · rw [nnMulIndicator_pos ht, nnMulIndicator_pos ht, extNegPart_mulIndicator_pos ht]
        · rw [nnMulIndicator_neg ht, extNegPart_mulIndicator_neg ht]
      change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun t => nnMulIndicator (Set.Icc a x₀) (fun s => nnMulIndicator (Set.Icc a x₀) fNeg s) t) < posInf
      rwa [heq]
    -- Mayorante l.s.c. `u₁` de `(F')⁺` en `[a, x₀]` con exceso `≤ ε / 4`
    obtain ⟨u₁, hu₁_m, hle_u₁, hu₁_lsc, hu₁_int⟩ :=
      vitali_caratheodory_upper_lsc (le_of_lt hax₀) (by linarith : 0 < ε / 4) hfp_m hfp_fin
    -- Aproximante simple `v` de `(F')⁻` en `[a, x₀]` por compactos disjuntos con déficit `≤ ε / 4`
    let fNegI : ℝ → TINT_DEF_00015_NNExtReal := fun t => nnMulIndicator (Set.Icc a x₀) fNeg t
    have hfnI_int_eq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D fNegI =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) fNegI := by
      congr 1; ext t; by_cases ht : t ∈ Set.Icc a x₀
      · dsimp only [fNegI]; rw [nnMulIndicator_pos ht]
        simp only [TINT_DEF_00024_nnIndicator, if_pos ht, mul_one]
      · dsimp only [fNegI]; rw [nnMulIndicator_neg ht]
        simp only [TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero]
    have hfn_pos_val := hfn_fin; rw [← hfnI_int_eq] at hfn_pos_val
    obtain ⟨rNeg, hrNeg_nn, hrNeg_eq⟩ := (lt_posInf_iff_exists_finite _).mp hfn_pos_val
    have hsimple_ex : ∃ t : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D,
        (∀ x, t.toNNFun x ≤ fNegI x) ∧
        ofReal (max 0 (rNeg - ε / 8)) ≤ TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D t := by
      by_cases hlt0 : rNeg ≤ ε / 8
      · refine ⟨TINT_DEF_00024_SimpleNNFun.ofFinsetSum (∅ : Finset ℕ) (fun _ => 0) (fun _ => ∅)
          (fun _ _ => le_rfl) (fun _ _ => TINT_DEF_00022_lebesgueSigma1D.empty_mem),
          fun x => by
            have h0 : (TINT_DEF_00024_SimpleNNFun.ofFinsetSum (∅ : Finset ℕ) (fun _ => 0) (fun _ => ∅)
              (fun _ _ => le_rfl) (fun _ _ => TINT_DEF_00022_lebesgueSigma1D.empty_mem)).toNNFun x = 0 := by
              exact ext_finite (by simp [TINT_DEF_00024_SimpleNNFun.ofFinsetSum])
            rw [h0]; exact zero_le _,
          ?_⟩
        rw [max_eq_left (by linarith), ofReal_of_nonneg le_rfl]; exact zero_le _
      · push Not at hlt0
        have hlt_sup : ofReal (rNeg - ε / 8) <
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D fNegI := by
          rw [hrNeg_eq, ofReal_of_nonneg (by linarith)]; change rNeg - ε / 8 < rNeg; linarith
        obtain ⟨sval, ⟨t, ht_le, rfl⟩, ht_gt⟩ := exists_lt_of_lt_nnSup hlt_sup
        exact ⟨t, ht_le, by rw [max_eq_right (by linarith)]; exact le_of_lt ht_gt⟩
    obtain ⟨tS, htS_le, htS_int⟩ := hsimple_ex
    -- Construir `v` usando compactos disjuntos dentro de los conjuntos de nivel de `tS`
    let valsPos : Finset ℝ := tS.finite_range.toFinset.filter (fun c => 0 < c)
    have hK_ex : ∀ c : ℝ, c ∈ valsPos →
        ∃ K : Set ℝ, IsCompact K ∧ K ⊆ (Set.Icc a x₀ ∩ { x | tS x = c }) ∧
          TINT_DEF_00022_lebesgueMeasure1D ((Set.Icc a x₀ ∩ { x | tS x = c }) \ K) <
            ofReal (ε / (8 * (valsPos.card + 1 : ℝ) * c)) := fun c hc => by
      have hc_pos : 0 < c := (Finset.mem_filter.mp hc).2
      have hAc_m : (Set.Icc a x₀ ∩ { x | tS x = c }) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
        refine TINT_DEF_00022_lebesgueSigma1D.inter_mem hIcc_m ?_
        have h1 : { x | tS x = c } = { x | tS x ≤ c } ∩ { x | c ≤ tS x } := by
          ext x; simp [le_antisymm_iff]
        have hmeas_t := tS.measurable
        have hge_m : ∀ q : ℝ, { x | q ≤ tS x } ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun q =>
        (TINT_PRO_00029_ray_equivalences TINT_DEF_00022_lebesgueSigma1D (ofRealFun tS.toFun)).1.mp tS.measurable q
        have hle_m : ∀ q : ℝ, { x | tS x ≤ q } ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun q =>
        (TINT_PRO_00029_ray_equivalences TINT_DEF_00022_lebesgueSigma1D (ofRealFun tS.toFun)).2.2.mp tS.measurable q
        rw [h1]; exact TINT_DEF_00022_lebesgueSigma1D.inter_mem (hle_m c) (hge_m c)
      exact inner_regular_compact_Icc hAc_m Set.inter_subset_left (by positivity)
    choose Kc hKc_comp hKc_sub hKc_lt using fun c (hc : c ∈ valsPos) => hK_ex c hc
    let v : ℝ → ℝ := fun x =>
      ∑ c ∈ valsPos.attach, c.val * TINT_DEF_00024_indicator (Kc c.val c.property) x
    have hv_nn : ∀ x, 0 ≤ v x := fun x =>
      Finset.sum_nonneg fun c _ =>
        mul_nonneg (le_of_lt (Finset.mem_filter.mp c.property).2)
          (by unfold TINT_DEF_00024_indicator; split_ifs <;> linarith)
    have hv_le_tS : ∀ x, v x ≤ tS x := fun x => by
      by_cases hmem : ∃ c : { c // c ∈ valsPos }, x ∈ Kc c.val c.property
      · obtain ⟨c₀, hc₀⟩ := hmem
        have hxc₀ : tS x = c₀.val := (hKc_sub c₀.val c₀.property hc₀).2
        have hv_eq : v x = c₀.val := by
          dsimp [v]
          rw [Finset.sum_eq_single c₀]
          · simp [TINT_DEF_00024_indicator, hc₀]
          · intro c _ hne
            have hnot : x ∉ Kc c.val c.property := fun hc => by
              have hxc := (hKc_sub c.val c.property hc).2
              exact hne (Subtype.ext (hxc.symm.trans hxc₀))
            simp [TINT_DEF_00024_indicator, hnot]
          · intro hn; exact (hn (Finset.mem_attach _ _)).elim
        rw [hv_eq, hxc₀]
      · push Not at hmem
        have hv0 : v x = 0 := by
          dsimp [v]; exact Finset.sum_eq_zero fun c _ => by simp [TINT_DEF_00024_indicator, hmem c]
        rw [hv0]; exact tS.nonneg x
    have hv_le_fNeg : ∀ x, ofReal (v x) ≤ fNegI x := fun x =>
      le_trans (by
        rw [ofReal_of_nonneg (hv_nn x)]
        exact (hv_le_tS x : v x ≤ tS x)) (htS_le x)
    have hv_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, v x ≤ B :=
      ⟨∑ c ∈ valsPos.attach, c.val,
        Finset.sum_nonneg fun c _ => le_of_lt (Finset.mem_filter.mp c.property).2,
        fun x => Finset.sum_le_sum fun c _ => by
          unfold TINT_DEF_00024_indicator; split_ifs
          · linarith
          · linarith [le_of_lt (Finset.mem_filter.mp c.property).2]⟩
    -- Semicontinuidad superior de `v` en todo `ℝ`
    have hv_usc : ∀ x₁ : ℝ, ∃ δ > 0, ∀ x : ℝ, |x - x₁| < δ → v x ≤ v x₁ := fun x₁ => by
      let Wv : Set ℝ := (⋃ c ∈ valsPos.attach.filter (fun c => x₁ ∉ Kc c.val c.property), Kc c.val c.property)ᶜ
      have hWv_open : IsOpen Wv :=
        (isClosed_biUnion_finset fun c _ => (hKc_comp c.val c.property).isClosed).isOpen_compl
      have hx₁W : x₁ ∈ Wv := by
        simp only [Wv, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter, not_exists]
        intro c hnot hc; exact hnot.2 hc
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWv_open x₁ hx₁W
      refine ⟨δ, hδ, fun x hx => ?_⟩
      have hxW : x ∈ Wv := hball (by rwa [Metric.mem_ball, Real.dist_eq])
      refine Finset.sum_le_sum fun c _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Finset.mem_filter.mp c.property).2)
      unfold TINT_DEF_00024_indicator
      by_cases hx₁c : x₁ ∈ Kc c.val c.property
      · rw [if_pos hx₁c]; split_ifs <;> linarith
      · have hxc : x ∉ Kc c.val c.property := fun h => hxW (by
          simp only [Set.mem_iUnion, Finset.mem_filter]
          exact ⟨c, ⟨Finset.mem_attach _ _, hx₁c⟩, h⟩)
        rw [if_neg hx₁c, if_neg hxc]
    -- Cota integral `∫_{[a, x₀]} (fNeg - v) dλ₁ ≤ ε / 4`
    have hv_int_ge : ofReal (max 0 (rNeg - ε / 4)) ≤
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) (fun x => ofReal (v x)) := by
      let sv : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
        TINT_DEF_00024_SimpleNNFun.ofFinsetSum valsPos.attach (fun c => c.val)
          (fun c => Kc c.val c.property)
          (fun c _ => le_of_lt (Finset.mem_filter.mp c.property).2)
          (fun c _ => isClosed_mem_lebesgueSigma1D (hKc_comp c.val c.property).isClosed)
      have hsv_eq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀)
          (fun x => ofReal (v x)) =
          ∑ c ∈ valsPos.attach, ofReal c.val * TINT_DEF_00022_lebesgueMeasure1D (Kc c.val c.property) := by
        have heq : (fun x => nnMulIndicator (Set.Icc a x₀) (fun y => ofReal (v y)) x) =
            sv.toNNFun := by
          ext x; by_cases hx : x ∈ Set.Icc a x₀
          · rw [nnMulIndicator_pos hx]
            change ofReal _ = finite (sv x) (sv.nonneg x)
            rw [ofReal_of_nonneg (hv_nn x)]
            exact ext_finite (by simp [sv, v, TINT_DEF_00024_SimpleNNFun.ofFinsetSum])
          · rw [nnMulIndicator_neg hx]
            have h0 : sv x = 0 := Finset.sum_eq_zero fun c _ => by
              simp [TINT_DEF_00024_indicator, show x ∉ Kc c.val c.property from fun h => hx (hKc_sub c.val c.property h).1]
            change (0 : TINT_DEF_00015_NNExtReal) = finite (sv x) (sv.nonneg x)
            exact ext_finite h0.symm
        change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => nnMulIndicator (Set.Icc a x₀) (fun y => ofReal (v y)) x) = _
        rw [heq, TINT_PRO_00032_consistent_simple TINT_DEF_00022_lebesgueMeasure1D sv]
        exact TINT_PRO_00031_repr_independent TINT_DEF_00022_lebesgueMeasure1D sv valsPos.attach
          (fun c => c.val) (fun c => Kc c.val c.property)
          (fun c _ => le_of_lt (Finset.mem_filter.mp c.property).2)
          (fun c _ => isClosed_mem_lebesgueSigma1D (hKc_comp c.val c.property).isClosed)
          (fun x => by simp [sv, TINT_DEF_00024_SimpleNNFun.ofFinsetSum])
      have htS_repr : TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D tS =
          ∑ c ∈ valsPos.attach, ofReal c.val *
            TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀ ∩ { x | tS x = c.val }) := by
        have hrepr : ∀ x : ℝ, (nnMulIndicator (Set.Icc a x₀) tS.toNNFun x) =
            (TINT_DEF_00024_SimpleNNFun.ofFinsetSum valsPos.attach (fun c => c.val)
              (fun c => Set.Icc a x₀ ∩ { y | tS y = c.val })
              (fun c _ => le_of_lt (Finset.mem_filter.mp c.property).2)
              (fun c _ => TINT_DEF_00022_lebesgueSigma1D.inter_mem hIcc_m (by
                have h1 : { y | tS y = c.val } = { y | tS y ≤ c.val } ∩ { y | c.val ≤ tS y } := by
                  ext y; simp [le_antisymm_iff]
                rw [h1]
                exact TINT_DEF_00022_lebesgueSigma1D.inter_mem
                  ((TINT_PRO_00029_ray_equivalences TINT_DEF_00022_lebesgueSigma1D (ofRealFun tS.toFun)).2.2.mp tS.measurable c.val)
                  ((TINT_PRO_00029_ray_equivalences TINT_DEF_00022_lebesgueSigma1D (ofRealFun tS.toFun)).1.mp tS.measurable c.val)))).toNNFun x := fun x => by
          by_cases hx : x ∈ Set.Icc a x₀
          · simp only [nnMulIndicator_pos hx, TINT_DEF_00024_SimpleNNFun.toNNFun]
            congr 1; simp only [TINT_DEF_00024_SimpleNNFun.ofFinsetSum]
            by_cases hpos : 0 < tS x
            · have hmem : tS x ∈ valsPos :=
                Finset.mem_filter.mpr ⟨tS.finite_range.mem_toFinset.mpr ⟨x, rfl⟩, hpos⟩
              rw [Finset.sum_eq_single ⟨tS x, hmem⟩]
              · simp [TINT_DEF_00024_indicator, hx]
              · intro c _ hne; simp [TINT_DEF_00024_indicator, show tS x ≠ c.val from fun h => hne (Subtype.ext h.symm)]
              · intro hn; exact (hn (Finset.mem_attach _ _)).elim
            · have h0 : tS x = 0 := le_antisymm (le_of_not_gt hpos) (tS.nonneg x)
              rw [h0]; symm; refine Finset.sum_eq_zero fun c _ => ?_
              have hcpos : 0 < c.val := (Finset.mem_filter.mp c.property).2
              simp [TINT_DEF_00024_indicator, show tS x ≠ c.val by linarith]
          · rw [nnMulIndicator_neg hx]
            have h0 : (∑ c ∈ valsPos.attach, c.val *
                TINT_DEF_00024_indicator (Set.Icc a x₀ ∩ { y | tS y = c.val }) x) = 0 :=
              Finset.sum_eq_zero fun c _ => by simp [TINT_DEF_00024_indicator, hx]
            exact ext_finite h0.symm
        have hI_eq : TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D tS =
            TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) tS.toNNFun := by
          rw [← TINT_PRO_00032_consistent_simple TINT_DEF_00022_lebesgueMeasure1D tS]
          refine le_antisymm ?_ ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
            by_cases hx : x ∈ Set.Icc a x₀
            · simp [TINT_DEF_00024_nnIndicator, hx]
            · simp [TINT_DEF_00024_nnIndicator, hx])
          refine (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => ?_
          by_cases hx : x ∈ Set.Icc a x₀
          · simp [TINT_DEF_00024_nnIndicator, hx]
          · have h0 : tS.toNNFun x = 0 :=
              le_antisymm (le_trans (htS_le x) (by simp [fNegI, nnMulIndicator_neg hx])) (zero_le _)
            simp [TINT_DEF_00024_nnIndicator, hx, h0]
        rw [hI_eq, TINT_DEF_00026_nnIntegralOn, show (fun x => tS.toNNFun x * TINT_DEF_00024_nnIndicator (Set.Icc a x₀) x) = fun x => nnMulIndicator (Set.Icc a x₀) tS.toNNFun x from rfl, funext hrepr,
            TINT_PRO_00032_consistent_simple TINT_DEF_00022_lebesgueMeasure1D _]
        exact TINT_PRO_00031_repr_independent TINT_DEF_00022_lebesgueMeasure1D _ valsPos.attach
          (fun c => c.val) (fun c => Set.Icc a x₀ ∩ { y | tS y = c.val })
          (fun c _ => le_of_lt (Finset.mem_filter.mp c.property).2)
          (fun c _ => TINT_DEF_00022_lebesgueSigma1D.inter_mem hIcc_m (by
            have h1 : { y | tS y = c.val } = { y | tS y ≤ c.val } ∩ { y | c.val ≤ tS y } := by
              ext y; simp [le_antisymm_iff]
            rw [h1]
            exact TINT_DEF_00022_lebesgueSigma1D.inter_mem
              ((TINT_PRO_00029_ray_equivalences TINT_DEF_00022_lebesgueSigma1D (ofRealFun tS.toFun)).2.2.mp tS.measurable c.val)
              ((TINT_PRO_00029_ray_equivalences TINT_DEF_00022_lebesgueSigma1D (ofRealFun tS.toFun)).1.mp tS.measurable c.val)))
          (fun x => by simp [TINT_DEF_00024_SimpleNNFun.ofFinsetSum])
      have hgap : TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D tS ≤
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) (fun x => ofReal (v x)) +
          ofReal (ε / 8) := by
        rw [htS_repr, hsv_eq]
        have hterm : ∀ c ∈ valsPos.attach,
            ofReal c.val * TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀ ∩ { x | tS x = c.val }) ≤
            ofReal c.val * TINT_DEF_00022_lebesgueMeasure1D (Kc c.val c.property) +
            ofReal (ε / (8 * (valsPos.card + 1 : ℝ))) := fun c _ => by
          have hc_pos : 0 < c.val := (Finset.mem_filter.mp c.property).2
          have hKc_m : Kc c.val c.property ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
            isClosed_mem_lebesgueSigma1D (hKc_comp c.val c.property).isClosed
          have hAc_m : (Set.Icc a x₀ ∩ { x | tS x = c.val }) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
            refine TINT_DEF_00022_lebesgueSigma1D.inter_mem hIcc_m ?_
            have h1 : { x | tS x = c.val } = { x | tS x ≤ c.val } ∩ { x | c.val ≤ tS x } := by
              ext x; simp [le_antisymm_iff]
            rw [h1]
            exact TINT_DEF_00022_lebesgueSigma1D.inter_mem
              ((TINT_PRO_00029_ray_equivalences TINT_DEF_00022_lebesgueSigma1D (ofRealFun tS.toFun)).2.2.mp tS.measurable c.val)
              ((TINT_PRO_00029_ray_equivalences TINT_DEF_00022_lebesgueSigma1D (ofRealFun tS.toFun)).1.mp tS.measurable c.val)
          have hK_fin : TINT_DEF_00022_lebesgueMeasure1D (Kc c.val c.property) < posInf := by
            have hle_I := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hKc_m hIcc_m
              ((hKc_sub c.val c.property).trans Set.inter_subset_left)).2.1
            exact lt_of_le_of_lt hle_I (by rw [(lebesgue1D_Icc_mem_and_vol (le_of_lt hax₀)).2]; exact finite_lt_posInf _ _)
          have hAc_eq : TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀ ∩ { x | tS x = c.val }) =
              TINT_DEF_00022_lebesgueMeasure1D (Kc c.val c.property) +
              TINT_DEF_00022_lebesgueMeasure1D ((Set.Icc a x₀ ∩ { x | tS x = c.val }) \ Kc c.val c.property) :=
            (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hKc_m hAc_m
              (hKc_sub c.val c.property)).1
          rw [hAc_eq, nnExtReal_mul_add]
          refine add_le_add' le_rfl ?_
          refine le_trans (mul_le_mul' le_rfl (le_of_lt (hKc_lt c.val c.property))) ?_
          rw [ofReal_of_nonneg (le_of_lt hc_pos), ofReal_of_nonneg (by positivity),
              ofReal_of_nonneg (by positivity)]
          change c.val * (ε / (8 * (valsPos.card + 1 : ℝ) * c.val)) ≤ ε / (8 * (valsPos.card + 1 : ℝ))
          have : c.val ≠ 0 := hc_pos.ne'
          have : (valsPos.card + 1 : ℝ) ≠ 0 := by positivity
          field_simp [this]; exact le_rfl
        have hsum_le := nnExtReal_finset_sum_le _ _ _ hterm
        rw [nnExtReal_finset_sum_add] at hsum_le
        refine le_trans hsum_le (add_le_add' le_rfl ?_)
        rw [Finset.sum_const, Finset.card_attach]
        have hnsmul : ∀ n : ℕ, ∀ r : ℝ, 0 ≤ r → n • ofReal r = ofReal ((n : ℝ) * r) := by
          intro n r hr; induction n with
          | zero => simp; rfl
          | succ n ih =>
            rw [succ_nsmul, ih, Nat.cast_succ, add_mul, one_mul,
                ofReal_add_nn (mul_nonneg (Nat.cast_nonneg n) hr) hr]
        rw [hnsmul valsPos.card _ (by positivity),
            ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity)]
        change (valsPos.card : ℝ) * (ε / (8 * (valsPos.card + 1 : ℝ))) ≤ ε / 8
        have hpos : (0 : ℝ) < valsPos.card + 1 := by positivity
        rw [show (valsPos.card : ℝ) * (ε / (8 * (valsPos.card + 1 : ℝ))) =
          (ε / 8) * ((valsPos.card : ℝ) / (valsPos.card + 1 : ℝ)) by field_simp [hpos.ne']]
        exact mul_le_of_le_one_right (by linarith) ((div_le_one hpos).mpr (by linarith))
      by_cases hr_small : rNeg ≤ ε / 4
      · rw [max_eq_left (by linarith), ofReal_of_nonneg le_rfl]; exact zero_le _
      · push Not at hr_small
        rw [max_eq_right (by linarith)]
        have hcomb := le_trans htS_int hgap
        rw [max_eq_right (by linarith)] at hcomb
        cases hvI : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀)
            (fun x => ofReal (v x)) with
        | posInf => exact le_posInf _
        | finite rv hrv =>
          rw [hvI, ofReal_of_nonneg (by linarith), ofReal_of_nonneg (by linarith)] at hcomb
          rw [ofReal_of_nonneg (by linarith)]
          change rNeg - ε / 4 ≤ rv
          have : rNeg - ε / 8 ≤ rv + ε / 8 := hcomb
          linarith
    -- Definir `η = ε / (2 * (x₀ - a))` y `Ψ(x) = ∫_{[a, x]} u₁ - ∫_{[a, x]} v + η(x - a) - (F x - F a)`
    let η : ℝ := ε / (2 * (x₀ - a))
    have hη_pos : 0 < η := by dsimp [η]; positivity
    let u₁E : ℝ → TINT_DEF_00015_ExtReal := fun t => (u₁ t).toExtReal
    have hu₁_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun t => TINT_CNV_00002_mulMeasure (u₁E t) (extIndicator (Set.Icc a x₀) t)) := by
      have hm_E : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D u₁E := hu₁_m
      refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨?_, ?_⟩
      · exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hm_E
          (extMeasurable_indicator hIcc_m)).2.2.1
      · have heq : (fun t => extAbs (TINT_CNV_00002_mulMeasure (u₁E t) (extIndicator (Set.Icc a x₀) t))) =
            fun t => nnMulIndicator (Set.Icc a x₀) u₁ t := by
          ext t; by_cases ht : t ∈ Set.Icc a x₀
          · rw [extAbs_mulIndicator_pos ht, nnMulIndicator_pos ht]
            change extAbs (u₁ t).toExtReal = u₁ t
            cases u₁ t with
            | finite r hr =>
              change extAbs (TINT_DEF_00015_ExtReal.finite r) = finite r hr
              rw [Chapter6.DominatedConvergence.extAbs_finite, ofReal_of_nonneg (abs_nonneg r)]
              exact ext_finite (abs_of_nonneg hr)
            | posInf => rfl
          · rw [extAbs_mulIndicator_neg ht, nnMulIndicator_neg ht]
        rw [heq]
        exact lt_of_le_of_lt hu₁_int (add_lt_posInf hfp_fin (finite_lt_posInf _ _))
    have hv_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun t => TINT_CNV_00002_mulMeasure (ofRealFun v t) (extIndicator (Set.Icc a x₀) t)) := by
      have hv_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D v := by
        let sv : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
          TINT_DEF_00024_SimpleNNFun.ofFinsetSum valsPos.attach (fun c => c.val)
            (fun c => Kc c.val c.property)
            (fun c _ => le_of_lt (Finset.mem_filter.mp c.property).2)
            (fun c _ => isClosed_mem_lebesgueSigma1D (hKc_comp c.val c.property).isClosed)
        have heq : sv.toFun = v := funext fun x => by
          simp [sv, v, TINT_DEF_00024_SimpleNNFun.ofFinsetSum]
        rw [← heq]; exact sv.measurable
      refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨?_, ?_⟩
      · exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hv_m
          (extMeasurable_indicator hIcc_m)).2.2.1
      · refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => by
          by_cases ht : t ∈ Set.Icc a x₀
          · rw [extAbs_mulIndicator_pos ht]
            change extAbs (TINT_DEF_00015_ExtReal.finite (v t)) ≤ fNegI t * TINT_DEF_00024_nnIndicator (Set.Icc a x₀) t
            simp only [TINT_DEF_00024_nnIndicator, if_pos ht, mul_one,
              Chapter6.DominatedConvergence.extAbs_finite, abs_of_nonneg (hv_nn t)]
            exact hv_le_fNeg t
          · rw [extAbs_mulIndicator_neg ht]; exact zero_le _)
          hfn_fin
    let Ψ : ℝ → ℝ := fun x =>
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) u₁E -
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun v) +
      η * (x - a) - (G x - G a)
    have hΨ_cont : ContinuousOn Ψ (Set.Icc a x₀) := by
      have hc1 := ((TINT_PRO_00051_lip_subset_ac_subset_cont_bv hax₀ _).2
        ((TINT_PRO_00052_lebesgue_integral_ac hax₀ hu₁_L1).2 0)).2.1
      have hc2 := ((TINT_PRO_00051_lip_subset_ac_subset_cont_bv hax₀ _).2
        ((TINT_PRO_00052_lebesgue_integral_ac hax₀ hv_L1).2 0)).2.1
      have hc3 : ContinuousOn (fun x => η * (x - a)) (Set.Icc a x₀) :=
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      have hc4 : ContinuousOn (fun x => G x - G a) (Set.Icc a x₀) :=
        (hG_cont.mono (fun x hx => ⟨hx.1, le_trans hx.2 hx₀b⟩)).sub continuousOn_const
      have hc1' : ContinuousOn (fun x =>
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) u₁E) (Set.Icc a x₀) := by
        simpa only [zero_add] using hc1
      have hc2' : ContinuousOn (fun x =>
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun v)) (Set.Icc a x₀) := by
        simpa only [zero_add] using hc2
      exact ((hc1'.sub hc2').add hc3).sub hc4
    -- Monotonía de `Ψ` en `[a, x₀]` vía `sSup`
    have hΨ_mono : Ψ a ≤ Ψ x₀ := by
      let S : Set ℝ := { x ∈ Set.Icc a x₀ | Ψ a ≤ Ψ x }
      have hSne : S.Nonempty := ⟨a, ⟨le_rfl, le_of_lt hax₀⟩, le_rfl⟩
      have hSbdd : BddAbove S := ⟨x₀, fun x hx => hx.1.2⟩
      let c := sSup S
      have hc_mem : c ∈ Set.Icc a x₀ := ⟨le_csSup hSbdd ⟨⟨le_rfl, le_of_lt hax₀⟩, le_rfl⟩,
        csSup_le hSne fun x hx => hx.1.2⟩
      have hΨc : Ψ a ≤ Ψ c := by
        by_contra hlt; push Not at hlt
        have hc_ct := hΨ_cont c hc_mem
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hc_ct (Ψ a - Ψ c) (by linarith)
        have hex : ∃ y ∈ S, c - δ < y := by
          by_contra hn; push Not at hn
          have hle : c ≤ c - δ := csSup_le hSne hn; linarith
        obtain ⟨y, hyS, hygt⟩ := hex
        have hy_le : y ≤ c := le_csSup hSbdd hyS
        have hdist : dist y c < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        have := hball hyS.1 hdist
        rw [Real.dist_eq, abs_lt] at this
        linarith [hyS.2]
      have hc_eq : c = x₀ := by
        by_contra hne
        have hclt : c < x₀ := lt_of_le_of_ne hc_mem.2 hne
        -- Escoger `r > G' c` con `r + v c - η < u₁ c`
        have hgap_c : ∃ r : ℝ, G' c < r ∧ TINT_DEF_00015_ExtReal.finite (r + v c - η) < (u₁ c).toExtReal := by
          have hFc_le : TINT_DEF_00015_ExtReal.finite (G' c + v c) ≤ (u₁ c).toExtReal := by
            have hfp_le : fPos c ≤ u₁ c := by
              have h := hle_u₁ c hc_mem
              rwa [nnMulIndicator_pos hc_mem] at h
            have hvc_le : ofReal (v c) ≤ fNeg c := by
              have h := hv_le_fNeg c
              dsimp only [fNegI] at h
              rwa [nnMulIndicator_pos hc_mem] at h
            have hFc_eq : G' c ≤ (fPos c).toReal - (fNeg c).toReal := by
              change G' c ≤ (extPosPart (TINT_DEF_00015_ExtReal.finite (G' c))).toReal -
                (extNegPart (TINT_DEF_00015_ExtReal.finite (G' c))).toReal
              by_cases h0 : 0 ≤ G' c
              · have hp : extPosPart (TINT_DEF_00015_ExtReal.finite (G' c)) = ofReal (G' c) := by
                  rw [ofReal_of_nonneg h0]; exact ext_finite (max_eq_left h0)
                have hn : extNegPart (TINT_DEF_00015_ExtReal.finite (G' c)) = 0 :=
                  ext_finite (max_eq_right (by linarith))
                rw [hp, hn, ofReal_of_nonneg h0, toReal_finite,
                    show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl]; linarith
              · push Not at h0
                have hp : extPosPart (TINT_DEF_00015_ExtReal.finite (G' c)) = 0 :=
                  ext_finite (max_eq_right (le_of_lt h0))
                have hn : extNegPart (TINT_DEF_00015_ExtReal.finite (G' c)) = ofReal (-G' c) := by
                  rw [ofReal_of_nonneg (by linarith : 0 ≤ -G' c)]
                  exact ext_finite (max_eq_left (by linarith))
                rw [hp, hn, ofReal_of_nonneg (by linarith : 0 ≤ -G' c), toReal_finite,
                    show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl]; linarith
            have hvc_r : v c ≤ (fNeg c).toReal := by
              cases hfN : fNeg c with
              | posInf =>
                have hfinN : extNegPart (TINT_DEF_00015_ExtReal.finite (G' c)) < posInf := by
                  change finite (max (-G' c) 0) (le_max_right _ _) < posInf
                  exact finite_lt_posInf _ _
                have heqN : extNegPart (TINT_DEF_00015_ExtReal.finite (G' c)) = posInf := hfN
                rw [heqN] at hfinN; exact (lt_irrefl _ hfinN).elim
              | finite q hq =>
                rw [hfN, ofReal_of_nonneg (hv_nn c)] at hvc_le; exact hvc_le
            cases hu : u₁ c with
            | posInf => change TINT_DEF_00015_ExtReal.finite _ ≤ TINT_DEF_00015_ExtReal.posInf; trivial
            | finite q hq =>
              rw [hu] at hfp_le
              have hfp_r : (fPos c).toReal ≤ q := by
                cases hfP : fPos c with
                | posInf =>
                  have hfinP : extPosPart (TINT_DEF_00015_ExtReal.finite (G' c)) < posInf := by
                    change finite (max (G' c) 0) (le_max_right _ _) < posInf
                    exact finite_lt_posInf _ _
                  have heqP : extPosPart (TINT_DEF_00015_ExtReal.finite (G' c)) = posInf := hfP
                  rw [heqP] at hfinP; exact (lt_irrefl _ hfinP).elim
                | finite p hp => rw [hfP] at hfp_le; exact hfp_le
              change G' c + v c ≤ q; linarith
          refine ⟨G' c + η / 2, by linarith, ?_⟩
          cases hu : u₁ c with
          | posInf => change TINT_DEF_00015_ExtReal.finite _ < TINT_DEF_00015_ExtReal.posInf; trivial
          | finite q hq =>
            rw [hu] at hFc_le; have : G' c + v c ≤ q := hFc_le
            change G' c + η / 2 + v c - η < q; linarith
        obtain ⟨r, hFr, hru⟩ := hgap_c
        obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hu₁_lsc c hc_mem (r + v c - η) hru
        obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := hv_usc c
        have hslope : Tendsto (fun s => (G s - G c) / (s - c)) (𝓝[>] c) (𝓝 (G' c)) := by
          have hd' : HasDerivWithinAt G (G' c) (Set.Ioi c) c :=
            (hGd c ⟨hc_mem.1, le_trans hc_mem.2 hx₀b⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset (Ioo_mem_nhdsGT hclt) fun s hs =>
                ⟨le_trans hc_mem.1 (le_of_lt hs.1), le_trans (le_of_lt hs.2) hx₀b⟩)
          have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd'
          have h2 : (Set.Ioi c \ {c}) = Set.Ioi c := Set.sdiff_singleton_eq_self (lt_irrefl c)
          rw [h2] at h1
          exact h1.congr fun s => by rw [slope_def_field]
        have hev_F : ∀ᶠ s in 𝓝[>] c, (G s - G c) / (s - c) < r :=
          hslope.eventually (isOpen_Iio.mem_nhds hFr)
        obtain ⟨δ₃, hδ₃, hδ₃_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_F
        let δ := min (min δ₁ δ₂) (min δ₃ (x₀ - c))
        have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (by linarith))
        let s := c + δ / 2
        have hcs : c < s := by dsimp [s]; linarith
        have hsx₀ : s ≤ x₀ := by
          dsimp [s]
          have : δ ≤ x₀ - c := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith
        have hs_Icc : s ∈ Set.Icc a x₀ := ⟨le_trans hc_mem.1 (le_of_lt hcs), hsx₀⟩
        have hsc_lt : ∀ t ∈ Set.Icc c s, |t - c| < δ₁ ∧ |t - c| < δ₂ := fun t ht => by
          have h1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
          have h2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
          constructor <;> (rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; dsimp [s] at ht; linarith [ht.2])
        have hFs_lt : G s - G c < r * (s - c) := by
          have h3 : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_left _ _)
          have hs_dist : s ∈ Metric.ball c δ₃ ∩ Set.Ioi c :=
            ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hcs)]; dsimp [s]; linarith, hcs⟩
          have := hδ₃_prop hs_dist
          exact (div_lt_iff₀ (sub_pos.mpr hcs)).mp this
        -- Cota sobre `∫_{[c, s]} u₁` y `∫_{[c, s]} v`
        have hu₁_cs_ge : (r + v c - η) * (s - c) ≤
            TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c s) u₁E := by
          have hlow : ∀ t ∈ Set.Icc c s,
              TINT_DEF_00015_ExtReal.finite (r + v c - η) ≤ u₁E t := fun t ht =>
            le_of_lt (hδ₁_prop t ⟨le_trans hc_mem.1 ht.1, le_trans ht.2 hsx₀⟩ (hsc_lt t ht).1)
          have hL1_cs := l1Integrable_restrict_Icc hc_mem.1 hsx₀ hu₁_L1
          have hconst_L1 := l1Integrable_const_Icc (le_of_lt hcs) (le_max_left 0 (r + v c - η))
          have hconst_val := l1IntegralOn_const_Icc (le_of_lt hcs) (le_max_left 0 (r + v c - η))
          have hmono := (TINT_PRO_00033_mono_and_triangle TINT_DEF_00022_lebesgueMeasure1D
            hconst_L1 hL1_cs).1 (ae_of_all _ fun t => by
              by_cases ht : t ∈ Set.Icc c s
              · rw [mulMeasure_indicator_pos ht, mulMeasure_indicator_pos ht]
                by_cases h0 : 0 ≤ r + v c - η
                · change TINT_DEF_00015_ExtReal.finite (max 0 (r + v c - η)) ≤ u₁E t
                  rw [max_eq_right h0]; exact hlow t ht
                · change TINT_DEF_00015_ExtReal.finite (max 0 (r + v c - η)) ≤ (u₁ t).toExtReal
                  rw [max_eq_left (le_of_not_ge h0)]
                  cases u₁ t with
                  | posInf => trivial
                  | finite q hq => exact hq
              · rw [mulMeasure_indicator_neg ht, mulMeasure_indicator_neg ht])
          change TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c s)
              (ofRealFun (fun _ => max 0 (r + v c - η))) ≤
            TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c s) u₁E at hmono
          rw [hconst_val] at hmono
          exact le_trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) (sub_nonneg.mpr (le_of_lt hcs))) hmono
        have hv_cs_le : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c s) (ofRealFun v) ≤
            v c * (s - c) := by
          have hL1_cs := l1Integrable_restrict_Icc hc_mem.1 hsx₀ hv_L1
          have hconst_L1 := l1Integrable_const_Icc (le_of_lt hcs) (hv_nn c)
          have hconst_val := l1IntegralOn_const_Icc (le_of_lt hcs) (hv_nn c)
          have hmono := (TINT_PRO_00033_mono_and_triangle TINT_DEF_00022_lebesgueMeasure1D
            hL1_cs hconst_L1).1 (ae_of_all _ fun t => by
              by_cases ht : t ∈ Set.Icc c s
              · rw [mulMeasure_indicator_pos ht, mulMeasure_indicator_pos ht]
                exact hδ₂_prop t (hsc_lt t ht).2
              · rw [mulMeasure_indicator_neg ht, mulMeasure_indicator_neg ht])
          change TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c s) (ofRealFun v) ≤
            TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c s) (ofRealFun (fun _ => v c)) at hmono
          rwa [hconst_val] at hmono
        have hsp1 := l1IntegralOn_Icc_split hc_mem.1 (le_of_lt hcs)
          (l1Integrable_restrict_Icc le_rfl hsx₀ hu₁_L1)
        have hsp2 := l1IntegralOn_Icc_split hc_mem.1 (le_of_lt hcs)
          (l1Integrable_restrict_Icc le_rfl hsx₀ hv_L1)
        have hΨ_gt : Ψ c < Ψ s := by
          dsimp [Ψ]; rw [hsp1, hsp2]; linarith
        have hs_in_S : s ∈ S := ⟨hs_Icc, le_trans hΨc (le_of_lt hΨ_gt)⟩
        exact not_lt_of_ge (le_csSup hSbdd hs_in_S) hcs
      rwa [hc_eq] at hΨc
    -- Evaluar `Ψ(a) = 0 ≤ Ψ(x₀)`
    have hΨa : Ψ a = 0 := by
      have h0_int : ∀ g : ℝ → TINT_DEF_00015_ExtReal,
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a a) g = 0 := fun g => by
        have hm := (lebesgue1D_singleton_zero a).1
        have h0 := (lebesgue1D_singleton_zero a).2
        have heq_I : Set.Icc a a = {a} := Set.Icc_self a
        rw [heq_I]
        have hae0 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
            (fun t => TINT_CNV_00002_mulMeasure (g t) (extIndicator {a} t) = TINT_DEF_00015_ExtReal.finite 0) :=
          ⟨{a}, hm, h0, fun t ht => mulMeasure_indicator_neg ht⟩
        have hp0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun t => extPosPart (TINT_CNV_00002_mulMeasure (g t) (extIndicator {a} t))) = 0 := by
          rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D
            (g := fun _ => (0 : TINT_DEF_00015_NNExtReal))).2
            (ae_mono hae0 fun _ h => by rw [h]; exact extPosPart_finite_zero)]
          exact nnIntegral_zero_1D
        have hn0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun t => extNegPart (TINT_CNV_00002_mulMeasure (g t) (extIndicator {a} t))) = 0 := by
          rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D
            (g := fun _ => (0 : TINT_DEF_00015_NNExtReal))).2
            (ae_mono hae0 fun _ h => by rw [h]; exact extNegPart_finite_zero)]
          exact nnIntegral_zero_1D
        unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        rw [hp0, hn0, sub_self]
      dsimp [Ψ]; rw [h0_int, h0_int]; ring
    rw [hΨa] at hΨ_mono
    have hu₁_toReal : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) u₁E ≤
        (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) fPos).toReal + ε / 4 := by
      have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun t => extNegPart (TINT_CNV_00002_mulMeasure (u₁E t) (extIndicator (Set.Icc a x₀) t))) = 0 := by
        have hz : (fun t => extNegPart (TINT_CNV_00002_mulMeasure (u₁E t) (extIndicator (Set.Icc a x₀) t))) =
            fun _ => 0 := by
          ext t; by_cases ht : t ∈ Set.Icc a x₀
          · rw [extNegPart_mulIndicator_pos ht]
            cases h : u₁ t with
            | finite r hr =>
              have h' : extNegPart (u₁ t).toExtReal = extNegPart (TINT_DEF_00015_ExtReal.finite r) := by rw [h]; rfl
              change extNegPart (u₁E t) = 0; dsimp only [u₁E]; rw [h']
              exact ext_finite (max_eq_right (by linarith))
            | posInf =>
              dsimp only [u₁E]; rw [h]; rfl
          · exact extNegPart_mulIndicator_neg ht
        rw [hz]; exact nnIntegral_zero_1D
      have hpos_eq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun t => extPosPart (TINT_CNV_00002_mulMeasure (u₁E t) (extIndicator (Set.Icc a x₀) t))) =
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) u₁ := by
        congr 1; ext t; by_cases ht : t ∈ Set.Icc a x₀
        · rw [extPosPart_mulIndicator_pos ht]
          change extPosPart (u₁ t).toExtReal = u₁ t * TINT_DEF_00024_nnIndicator (Set.Icc a x₀) t
          simp only [TINT_DEF_00024_nnIndicator, if_pos ht, mul_one]
          cases u₁ t with
          | finite r hr => exact ext_finite (max_eq_left hr)
          | posInf => rfl
        · rw [extPosPart_mulIndicator_neg ht]
          simp only [TINT_DEF_00024_nnIndicator, if_neg ht]
          exact (mul_zero (u₁ t)).symm
      unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
      rw [hpos_eq, hneg0, (show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl), sub_zero]
      have hfp_eq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀)
          (fun t => nnMulIndicator (Set.Icc a x₀) fPos t) =
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) fPos := by
        dsimp only [TINT_DEF_00026_nnIntegralOn]
        congr 1; funext t; by_cases ht : t ∈ Set.Icc a x₀
        · rw [nnMulIndicator_pos ht]
        · rw [nnMulIndicator_neg ht, show TINT_DEF_00024_nnIndicator (Set.Icc a x₀) t = 0 by
            simp [TINT_DEF_00024_nnIndicator, ht], mul_zero, mul_zero]
      rw [hfp_eq] at hu₁_int hfp_fin
      have hle' := toReal_le_toReal (add_lt_posInf hfp_fin (finite_lt_posInf _ _)) hu₁_int
      rw [toReal_add hfp_fin (finite_lt_posInf _ _)] at hle'
      change (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) u₁).toReal ≤
        (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) fPos).toReal +
          max (ε / 4) 0 at hle'
      rw [max_eq_left (by linarith : 0 ≤ ε / 4)] at hle'
      exact hle'
    have hv_toReal : (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) fNeg).toReal - ε / 4 ≤
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) (ofRealFun v) := by
      have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun v t) (extIndicator (Set.Icc a x₀) t))) = 0 := by
        have hz : (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun v t) (extIndicator (Set.Icc a x₀) t))) =
            fun _ => 0 := by
          ext t; by_cases ht : t ∈ Set.Icc a x₀
          · rw [extNegPart_mulIndicator_pos ht]; exact ext_finite (max_eq_right (by linarith [hv_nn t]))
          · exact extNegPart_mulIndicator_neg ht
        rw [hz]; exact nnIntegral_zero_1D
      have hpos_eq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun v t) (extIndicator (Set.Icc a x₀) t))) =
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) (fun t => ofReal (v t)) := by
        congr 1; ext t; by_cases ht : t ∈ Set.Icc a x₀
        · rw [extPosPart_mulIndicator_pos ht]
          change extPosPart (TINT_DEF_00015_ExtReal.finite (v t)) = ofReal (v t) * TINT_DEF_00024_nnIndicator (Set.Icc a x₀) t
          simp only [TINT_DEF_00024_nnIndicator, if_pos ht, mul_one, ofReal_of_nonneg (hv_nn t)]
          exact ext_finite (max_eq_left (hv_nn t))
        · rw [extPosPart_mulIndicator_neg ht]
          change 0 = ofReal (v t) * TINT_DEF_00024_nnIndicator (Set.Icc a x₀) t
          simp only [TINT_DEF_00024_nnIndicator, if_neg ht]
          exact (mul_zero (ofReal (v t))).symm
      unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
      rw [hpos_eq, hneg0, (show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl), sub_zero]
      have hfn_eq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) fNeg =
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D fNegI := rfl
      rw [hfn_eq, hrNeg_eq]
      have hv_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) (fun t => ofReal (v t)) < posInf :=
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => by
          by_cases ht : t ∈ Set.Icc a x₀
          · have hvle := hv_le_fNeg t
            dsimp only [fNegI] at hvle
            rw [nnMulIndicator_pos ht] at hvle
            change ofReal (v t) * TINT_DEF_00024_nnIndicator (Set.Icc a x₀) t ≤ fNeg t * TINT_DEF_00024_nnIndicator (Set.Icc a x₀) t
            simp only [TINT_DEF_00024_nnIndicator, if_pos ht, mul_one]; exact hvle
          · simp [TINT_DEF_00024_nnIndicator, ht]) hfn_pos_val
      have hle' := toReal_le_toReal hv_fin hv_int_ge
      rw [ofReal_of_nonneg (le_max_left 0 _)] at hle'
      change rNeg - ε / 4 ≤ _
      exact le_trans (le_max_right 0 _) hle'
    have hη_mul : η * (x₀ - a) = ε / 2 := by
      dsimp [η]; have : x₀ - a ≠ 0 := (sub_pos.mpr hax₀).ne'; field_simp [this]
    have hFp_eq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun G' t) (extIndicator (Set.Icc a x₀) t))) =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) fPos := by
      congr 1; ext t; by_cases ht : t ∈ Set.Icc a x₀
      · rw [extPosPart_mulIndicator_pos ht]; simp [TINT_DEF_00024_nnIndicator, ht, fPos]
      · rw [extPosPart_mulIndicator_neg ht]; simp [TINT_DEF_00024_nnIndicator, ht]
    have hFn_eq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun G' t) (extIndicator (Set.Icc a x₀) t))) =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x₀) fNeg := by
      congr 1; ext t; by_cases ht : t ∈ Set.Icc a x₀
      · rw [extNegPart_mulIndicator_pos ht]; simp [TINT_DEF_00024_nnIndicator, ht, fNeg]
      · rw [extNegPart_mulIndicator_neg ht]; simp [TINT_DEF_00024_nnIndicator, ht]
    change G x₀ - G a ≤
      (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D _).toReal -
      (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D _).toReal + ε
    rw [hFp_eq, hFn_eq]
    dsimp [Ψ] at hΨ_mono
    linarith
  have h13 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (ofRealFun F' t) (extIndicator (Set.Icc a b) t)) →
      TINT_DEF_00045_IsACOnIcc a b F := by
    intro hL1
    have hL1_neg : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun t => TINT_CNV_00002_mulMeasure (ofRealFun (fun s => -F' s) t) (extIndicator (Set.Icc a b) t)) := by
      refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨?_, ?_⟩
      · have hneg_m : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
            (fun t => TINT_CNV_00002_mulMeasure (TINT_DEF_00015_ExtReal.finite (-1))
              (TINT_CNV_00002_mulMeasure (ofRealFun F' t) (extIndicator (Set.Icc a b) t))) :=
          (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D (extMeasurable_const _ _) hL1.1).2.2.1
        convert hneg_m using 1; ext t; by_cases ht : t ∈ Set.Icc a b
        · rw [mulMeasure_indicator_pos ht, mulMeasure_indicator_pos ht]
          change TINT_DEF_00015_ExtReal.finite (-F' t) = TINT_DEF_00015_ExtReal.finite ((-1) * F' t)
          exact congrArg TINT_DEF_00015_ExtReal.finite (by ring)
        · rw [mulMeasure_indicator_neg ht, mulMeasure_indicator_neg ht]
          change TINT_DEF_00015_ExtReal.finite 0 = TINT_DEF_00015_ExtReal.finite ((-1) * 0)
          exact congrArg TINT_DEF_00015_ExtReal.finite (by ring)
      · have hEq : (fun t => extAbs (TINT_CNV_00002_mulMeasure
            (ofRealFun (fun s => -F' s) t) (extIndicator (Set.Icc a b) t))) =
            fun t => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun F' t) (extIndicator (Set.Icc a b) t)) := by
          ext t; by_cases ht : t ∈ Set.Icc a b
          · rw [extAbs_mulIndicator_pos ht, extAbs_mulIndicator_pos ht]
            exact ext_finite (abs_neg (F' t))
          · rw [extAbs_mulIndicator_neg ht, extAbs_mulIndicator_neg ht]
        rw [hEq]; exact ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hL1).2
    have hformula : ∀ x ∈ Set.Icc a b,
        F x = F a + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun F') := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · have hm := (lebesgue1D_singleton_zero a).1
        have h0 := (lebesgue1D_singleton_zero a).2
        rw [Set.Icc_self]
        have hae0 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
            (fun t => TINT_CNV_00002_mulMeasure (ofRealFun F' t) (extIndicator {a} t) = TINT_DEF_00015_ExtReal.finite 0) :=
          ⟨{a}, hm, h0, fun t ht => mulMeasure_indicator_neg ht⟩
        have hp0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun F' t) (extIndicator {a} t))) = 0 := by
          rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D
            (g := fun _ => (0 : TINT_DEF_00015_NNExtReal))).2
            (ae_mono hae0 fun _ h => by rw [h]; exact extPosPart_finite_zero)]
          exact nnIntegral_zero_1D
        have hn0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun F' t) (extIndicator {a} t))) = 0 := by
          rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D
            (g := fun _ => (0 : TINT_DEF_00015_NNExtReal))).2
            (ae_mono hae0 fun _ h => by rw [h]; exact extNegPart_finite_zero)]
          exact nnIntegral_zero_1D
        unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        rw [hp0, hn0, sub_self, add_zero]
      · have hle := h13_aux F F' hFd x hax hx.2 hL1
        have hge_neg := h13_aux (fun s => -F s) (fun s => -F' s) (fun t ht => (hFd t ht).neg) x hax hx.2 hL1_neg
        have hneg_eq : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun (fun s => -F' s)) =
            -TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun F') := by
          unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
          have h1 : (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun s => -F' s) t) (extIndicator (Set.Icc a x) t))) =
              fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun F' t) (extIndicator (Set.Icc a x) t)) := by
            ext t; by_cases ht : t ∈ Set.Icc a x
            · rw [extPosPart_mulIndicator_pos ht, extNegPart_mulIndicator_pos ht]; rfl
            · rw [extPosPart_mulIndicator_neg ht, extNegPart_mulIndicator_neg ht]
          have h2 : (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun s => -F' s) t) (extIndicator (Set.Icc a x) t))) =
              fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun F' t) (extIndicator (Set.Icc a x) t)) := by
            ext t; by_cases ht : t ∈ Set.Icc a x
            · rw [extNegPart_mulIndicator_pos ht, extPosPart_mulIndicator_pos ht]; exact ext_finite (by simp)
            · rw [extNegPart_mulIndicator_neg ht, extPosPart_mulIndicator_neg ht]
          rw [h1, h2]; ring
        linarith
    exact (TINT_THM_00056_lebesgue_ftc hab F).1.1.mpr ⟨ofRealFun F', hL1, hformula⟩
  have h12 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (ofRealFun F' t) (extIndicator (Set.Icc a b) t)) →
      TINT_DEF_00011_IsBV hab F := fun hL1 => h32 (h13 hL1)
  refine ⟨⟨h12, h21⟩, ⟨h23, h32⟩, fun hAC x hx => ?_⟩
  have hftc := ((TINT_THM_00056_lebesgue_ftc hab F).1.2.2.mp hAC).2.2 x hx
  rw [hftc]
  have hL1_fp := ((TINT_THM_00056_lebesgue_ftc hab F).1.2.2.mp hAC).2.1
  have hL1_fp_x := l1Integrable_restrict_Icc le_rfl hx.2
    (by
      have heq : (fun t => TINT_CNV_00002_mulMeasure (ofRealFun fp t) (extIndicator (Set.Icc a b) t)) =
          ofRealFun fp := by
        ext t; by_cases ht : t ∈ Set.Icc a b
        · exact mulMeasure_indicator_pos ht
        · have hfp0 : fp t = 0 := by dsimp only [fp]; rw [if_neg (fun h => ht h.1)]
          rw [mulMeasure_indicator_neg ht]; exact congrArg TINT_DEF_00015_ExtReal.finite hfp0.symm
      rwa [heq])
  have hF'_m_x : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun t => TINT_CNV_00002_mulMeasure (ofRealFun F' t) (extIndicator (Set.Icc a x) t)) := by
    have hL1_F' := h21 (h32 hAC)
    exact (l1Integrable_restrict_Icc le_rfl hx.2 hL1_F').1
  exact ((TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hL1_fp_x hF'_m_x
    (ae_mono hae_fp fun t ht => by
      by_cases htx : t ∈ Set.Icc a x
      · have htb : t ∈ Set.Icc a b := ⟨htx.1, le_trans htx.2 hx.2⟩
        rw [mulMeasure_indicator_pos htb] at ht
        rw [mulMeasure_indicator_pos htx, mulMeasure_indicator_pos htx]
        exact ht.symm
      · rw [mulMeasure_indicator_neg htx, mulMeasure_indicator_neg htx])).2).symm

set_option maxHeartbeats 400000 in
/-- `TINT-THM-00065` (Parte 2) — Imposibilidad para toda integral lineal monótona y absoluta
que extienda a la integral de Riemann. -/
theorem TINT_THM_00065_absolute_integral_impossibility {a b : ℝ} (hab : a < b)
    (I_dom : Set (ℝ → ℝ)) (I_val : (ℝ → ℝ) → ℝ)
    (hA1_mem : ∀ f : ℝ → ℝ, f ∈ TINT_NOT_00002_RiemannSet hab → f ∈ I_dom)
    (hA1_eq : ∀ (f : ℝ → ℝ), f ∈ TINT_NOT_00002_RiemannSet hab →
      I_val f = TINT_NOT_00002_integral hab f)
    (hA2_abs : ∀ f ∈ I_dom, (fun x => |f x|) ∈ I_dom ∧ |I_val f| ≤ I_val (fun x => |f x|))
    (hA2_mono : ∀ g ∈ I_dom, ∀ h ∈ I_dom,
      (∀ x ∈ Set.Icc a b, 0 ≤ g x) → (∀ x ∈ Set.Icc a b, g x ≤ h x) →
      0 ≤ I_val g ∧ I_val g ≤ I_val h) :
    ∃ G G' : ℝ → ℝ,
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt G (G' x) (Set.Icc a b) x) ∧
      G' ∉ I_dom := by
  classical
  let F := TINT_CEX_00030_x2SinInvX2
  let F' : ℝ → ℝ := fun t =>
    if t = 0 then 0
    else 2 * t * TINT_DEF_00013_sin (1 / t ^ 2) - (2 / t) * TINT_DEF_00013_cos (1 / t ^ 2)
  have hF_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp only [F', ite_true]; exact TINT_CEX_00030_lebesgue_irreducible_gap.1.1
    · simp only [F', if_neg (ne_of_gt hpos)]
      exact TINT_CEX_00030_lebesgue_irreducible_gap.1.2 t ⟨hpos, ht.2⟩
  let φ : ℝ → ℝ := fun x => (x - a) / (b - a)
  let G : ℝ → ℝ := fun x => F (φ x)
  let G' : ℝ → ℝ := fun x => (1 / (b - a)) * F' (φ x)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hφ_maps : Set.MapsTo φ (Set.Icc a b) (Set.Icc 0 1) := fun x hx =>
    ⟨div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hba),
     (div_le_one hba).mpr (by linarith [hx.2])⟩
  have hφ_d : ∀ x : ℝ, HasDerivAt φ (1 / (b - a)) x := fun x => by
    have := ((hasDerivAt_id x).sub_const a).div_const (b - a)
    simpa [φ, one_div] using this
  have hG_d : ∀ x ∈ Set.Icc a b, HasDerivWithinAt G (G' x) (Set.Icc a b) x := fun x hx => by
    have hd := (hF_d (φ x) (hφ_maps hx)).comp x (hφ_d x)
    exact (hd.congr_deriv (mul_comm _ _)).hasDerivWithinAt
  refine ⟨G, G', hG_d, fun hG'_mem => ?_⟩
  have habsG'_mem : (fun x => |G' x|) ∈ I_dom := (hA2_abs G' hG'_mem).1
  -- Demostrar `2 ≤ π` usando `TINT_PRO_00021_*`
  let π := TINT_PRO_00021_pi
  have hπ_pos : 0 < π := TINT_PRO_00021_pi_and_zeros.1
  have hπ_ge2 : 2 ≤ π := pi_ge_two
  -- Intervalos disjuntos `J_k := [(kπ + π/4)^{-1/2}, (kπ)^{-1/2}] ⊂ (0, 1)` para `k ≥ 8`
  let lo : ℕ → ℝ := fun k => (Real.sqrt ((k : ℝ) * π + π / 4))⁻¹
  let hi : ℕ → ℝ := fun k => (Real.sqrt ((k : ℝ) * π))⁻¹
  have hlo_pos : ∀ k : ℕ, 8 ≤ k → 0 < lo k := fun k hk => by
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hlo_lt_hi : ∀ k : ℕ, 8 ≤ k → lo k < hi k := fun k hk => by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : 0 < (k : ℝ) * π := mul_pos hk_pos hπ_pos
    have h2 : (k : ℝ) * π < (k : ℝ) * π + π / 4 := by linarith
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr h1) (Real.sqrt_lt_sqrt (le_of_lt h1) h2)
  have hhi_lt1 : ∀ k : ℕ, 8 ≤ k → hi k < 1 := fun k hk => by
    have hk_r : (8 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 1 < (k : ℝ) * π := by nlinarith
    exact inv_lt_one_of_one_lt₀ (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one h1)
  have hhi_succ_lt_lo : ∀ k : ℕ, 8 ≤ k → hi (k + 1) < lo k := fun k hk => by
    have h1 : 0 < (k : ℝ) * π + π / 4 := by positivity
    have h2 : (k : ℝ) * π + π / 4 < ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr h1) (Real.sqrt_lt_sqrt (le_of_lt h1) h2)
  -- `|F'(t)| ≥ √(kπ)/2` en `J_k` (`k ≥ 8`)
  have hcos_lb : ∀ k : ℕ, 8 ≤ k → ∀ t ∈ Set.Icc (lo k) (hi k),
      1 / 2 ≤ |TINT_DEF_00013_cos (1 / t ^ 2)| := fun k hk t ht => by
    have htp : 0 < t := lt_of_lt_of_le (hlo_pos k hk) ht.1
    have h1 : (k : ℝ) * π ≤ 1 / t ^ 2 := by
      have hsq : t ^ 2 ≤ ((k : ℝ) * π)⁻¹ := by
        have hle := ht.2
        have h := mul_le_mul hle hle (le_of_lt htp) (le_of_lt (lt_of_lt_of_le htp hle))
        rw [← sq, ← sq, inv_pow, Real.sq_sqrt (by positivity)] at h; exact h
      rw [le_div_iff₀ (sq_pos_of_pos htp)]
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (k : ℝ) * π)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    have h2 : 1 / t ^ 2 ≤ (k : ℝ) * π + π / 4 := by
      have hsq : ((k : ℝ) * π + π / 4)⁻¹ ≤ t ^ 2 := by
        have hle := ht.1
        have h := mul_le_mul hle hle (le_of_lt (hlo_pos k hk)) (le_of_lt htp)
        rw [← sq, ← sq, inv_pow, Real.sq_sqrt (by positivity)] at h; exact h
      rw [div_le_iff₀ (sq_pos_of_pos htp)]
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (k : ℝ) * π + π / 4)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    have hper : ∀ (n : ℕ) (u : ℝ), |TINT_DEF_00013_cos (u + (n : ℝ) * π)| = |TINT_DEF_00013_cos u| :=
      fun n u => by rw [(sin_cos_add_nat_pi u n).2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    let u := 1 / t ^ 2 - (k : ℝ) * π
    have hu : u ∈ Set.Icc 0 (π / 4) := ⟨by linarith, by linarith⟩
    have hcos_eq : |TINT_DEF_00013_cos (1 / t ^ 2)| = |TINT_DEF_00013_cos u| := by
      rw [show 1 / t ^ 2 = u + (k : ℝ) * π by ring, hper k u]
    rw [hcos_eq]
    have hanti : AntitoneOn TINT_DEF_00013_cos (Set.Icc 0 (π / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
        (fun s _ => (TINT_PRO_00021_deriv.2.2.2.2 s).continuousAt.continuousWithinAt)
        (fun s _ => (TINT_PRO_00021_deriv.2.2.2.2 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs; rw [(TINT_PRO_00021_deriv.2.2.2.2 s).deriv]
          have hs_pos : 0 ≤ TINT_DEF_00013_sin s := le_of_lt (sin_pos_on_Ioo_pi hs.1 (by linarith [hs.2]))
          linarith)
    have hcos_pi4 : 1 / 2 ≤ TINT_DEF_00013_cos (π / 4) := by
      have hsh : TINT_DEF_00013_sin (π / 4) = TINT_DEF_00013_cos (π / 4) := by
        have h1 : TINT_DEF_00013_sin (π / 4) = TINT_DEF_00013_cos (-(π / 4)) := by
          have := (TINT_PRO_00021_pi_and_zeros.2.2.2.2.1 (-(π / 4))).1
          rw [show -(π / 4) + π / 2 = π / 4 by ring] at this; exact this
        have h2 : TINT_DEF_00013_cos (-(π / 4)) = TINT_DEF_00013_cos (π / 4) := by
          -- paridad de `cos` vía derivada de `t ↦ cos(-t) - cos(t)`
          have hg : ∀ t : ℝ, HasDerivAt (fun u => TINT_DEF_00013_cos (-u) - TINT_DEF_00013_cos u)
              (TINT_DEF_00013_sin (-t) + TINT_DEF_00013_sin t) t := fun t =>
            (((TINT_PRO_00021_deriv.2.2.2.2 (-t)).comp t (hasDerivAt_id t).neg).sub
              (TINT_PRO_00021_deriv.2.2.2.2 t)).congr_deriv (by ring)
          have hgs : ∀ t : ℝ, HasDerivAt (fun u => TINT_DEF_00013_sin (-u) + TINT_DEF_00013_sin u)
              (-(TINT_DEF_00013_cos (-t) - TINT_DEF_00013_cos t)) t := fun t =>
            (((TINT_PRO_00021_deriv.2.2.2.1 (-t)).comp t (hasDerivAt_id t).neg).add
              (TINT_PRO_00021_deriv.2.2.2.1 t)).congr_deriv (by ring)
          have hE : ∀ t : ℝ, HasDerivAt (fun u => (TINT_DEF_00013_cos (-u) - TINT_DEF_00013_cos u) ^ 2 +
              (TINT_DEF_00013_sin (-u) + TINT_DEF_00013_sin u) ^ 2) 0 t := fun t => by
            have hd1 := ((hg t).mul (hg t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => sq _)
            have hd2 := ((hgs t).mul (hgs t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => sq _)
            exact (hd1.add hd2).congr_deriv (by ring)
          have hconst := is_const_of_deriv_eq_zero (fun u => (hE u).differentiableAt)
            (fun u => (hE u).deriv) (π / 4) 0
          simp only [neg_zero, sub_self, TINT_PRO_00021_deriv.2.1, add_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hconst
          nlinarith
        exact h1.trans h2
      have hpyth := (TINT_PRO_00021_pythagorean (π / 4)).1
      rw [hsh] at hpyth
      have hnn : 0 ≤ TINT_DEF_00013_cos (π / 4) :=
        le_of_lt (cos_pos_on_Ico_pi_half (by linarith) (by linarith))
      nlinarith
    have hcos_u := hanti ⟨hu.1, by linarith [hu.2]⟩ ⟨by linarith, by linarith⟩ hu.2
    have hcos_u_ge : 1 / 2 ≤ TINT_DEF_00013_cos u := le_trans hcos_pi4 hcos_u
    exact le_trans hcos_u_ge (le_abs_self _)
  have hF'_lb : ∀ k : ℕ, 8 ≤ k → ∀ t ∈ Set.Icc (lo k) (hi k),
      Real.sqrt ((k : ℝ) * π) / 2 ≤ |F' t| := fun k hk t ht => by
    have htp : 0 < t := lt_of_lt_of_le (hlo_pos k hk) ht.1
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 (hhi_lt1 k hk)
    simp only [F', if_neg (ne_of_gt htp)]
    have htri : |(2 / t) * TINT_DEF_00013_cos (1 / t ^ 2)| -
        |2 * t * TINT_DEF_00013_sin (1 / t ^ 2)| ≤
        |2 * t * TINT_DEF_00013_sin (1 / t ^ 2) - (2 / t) * TINT_DEF_00013_cos (1 / t ^ 2)| := by
      have := abs_sub_abs_le_abs_sub ((2 / t) * TINT_DEF_00013_cos (1 / t ^ 2))
        (2 * t * TINT_DEF_00013_sin (1 / t ^ 2))
      rwa [abs_sub_comm] at this
    have hterm1 : Real.sqrt ((k : ℝ) * π) ≤ |(2 / t) * TINT_DEF_00013_cos (1 / t ^ 2)| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hinv : Real.sqrt ((k : ℝ) * π) ≤ 1 / t := by
        rw [le_div_iff₀ htp]
        have hmul := mul_le_mul_of_nonneg_left ht.2 (Real.sqrt_nonneg ((k : ℝ) * π))
        rwa [mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'] at hmul
      have hcl := hcos_lb k hk t ht
      have h2t : 2 * Real.sqrt ((k : ℝ) * π) ≤ 2 / t := by
        rw [show 2 / t = 2 * (1 / t) by ring]; linarith
      have hsr_nn : 0 ≤ Real.sqrt ((k : ℝ) * π) := Real.sqrt_nonneg _
      nlinarith
    have hterm2 : |2 * t * TINT_DEF_00013_sin (1 / t ^ 2)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hs := (TINT_PRO_00021_pythagorean (1 / t ^ 2)).2.1
      nlinarith
    have hsq_ge4 : 4 ≤ Real.sqrt ((k : ℝ) * π) := by
      have hk_r : (8 : ℝ) ≤ k := by exact_mod_cast hk
      have h16 : (16 : ℝ) ≤ (k : ℝ) * π := by nlinarith
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h16
    linarith
  have hlen_lb : ∀ k : ℕ, 8 ≤ k → 1 / (16 * Real.sqrt (2 * π) * (k : ℝ) * Real.sqrt k) ≤ hi k - lo k := fun k hk => by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkp : 0 < (k : ℝ) * π := mul_pos hk_pos hπ_pos
    have hq : 0 < (k : ℝ) * π + π / 4 := by positivity
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hle_2 : (k : ℝ) * π + π / 4 ≤ 2 * (k : ℝ) * π := by nlinarith
    have hsr_le : Real.sqrt ((k : ℝ) * π + π / 4) ≤ Real.sqrt (2 * (k : ℝ) * π) :=
      Real.sqrt_le_sqrt hle_2
    have hsr_pos1 : 0 < Real.sqrt ((k : ℝ) * π) := Real.sqrt_pos.mpr hkp
    have hsr_pos2 : 0 < Real.sqrt ((k : ℝ) * π + π / 4) := Real.sqrt_pos.mpr hq
    have hsp : 0 < Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π) := add_pos hsr_pos2 hsr_pos1
    have halg : hi k - lo k =
        (π / 4) / (Real.sqrt ((k : ℝ) * π + π / 4) * Real.sqrt ((k : ℝ) * π) *
          (Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π))) := by
      dsimp only [hi, lo]
      rw [inv_sub_inv hsr_pos1.ne' hsr_pos2.ne', div_eq_div_iff (mul_ne_zero hsr_pos1.ne' hsr_pos2.ne')
            (mul_ne_zero (mul_ne_zero hsr_pos2.ne' hsr_pos1.ne') hsp.ne')]
      have hdiff : (Real.sqrt ((k : ℝ) * π + π / 4) - Real.sqrt ((k : ℝ) * π)) *
          (Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π)) = π / 4 := by
        nlinarith [Real.sq_sqrt (le_of_lt hq), Real.sq_sqrt (le_of_lt hkp)]
      calc (Real.sqrt ((k : ℝ) * π + π / 4) - Real.sqrt ((k : ℝ) * π)) *
            (Real.sqrt ((k : ℝ) * π + π / 4) * Real.sqrt ((k : ℝ) * π) *
              (Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π)))
          = ((Real.sqrt ((k : ℝ) * π + π / 4) - Real.sqrt ((k : ℝ) * π)) *
              (Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π))) *
              (Real.sqrt ((k : ℝ) * π) * Real.sqrt ((k : ℝ) * π + π / 4)) := by ring
        _ = (π / 4) * (Real.sqrt ((k : ℝ) * π) * Real.sqrt ((k : ℝ) * π + π / 4)) := by rw [hdiff]
    rw [halg]
    have hden_le : Real.sqrt ((k : ℝ) * π + π / 4) * Real.sqrt ((k : ℝ) * π) *
        (Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π)) ≤
        4 * Real.sqrt (2 * π) * (k : ℝ) * Real.sqrt k * π := by
      have h1 : Real.sqrt ((k : ℝ) * π) ≤ Real.sqrt (2 * (k : ℝ) * π) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h2 : Real.sqrt ((k : ℝ) * π + π / 4) * Real.sqrt ((k : ℝ) * π) ≤ 2 * (k : ℝ) * π := by
        calc Real.sqrt ((k : ℝ) * π + π / 4) * Real.sqrt ((k : ℝ) * π)
            ≤ Real.sqrt (2 * (k : ℝ) * π) * Real.sqrt (2 * (k : ℝ) * π) :=
              mul_le_mul hsr_le h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = 2 * (k : ℝ) * π := Real.mul_self_sqrt (by positivity)
      have h3 : Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π) ≤
          2 * Real.sqrt (2 * (k : ℝ) * π) := by linarith
      have h4 : Real.sqrt (2 * (k : ℝ) * π) = Real.sqrt (2 * π) * Real.sqrt k := by
        rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]; congr 1; ring
      rw [h4] at h3
      have hmul := mul_le_mul h2 h3 (by positivity) (by positivity)
      nlinarith
    have hden_pos : 0 < Real.sqrt ((k : ℝ) * π + π / 4) * Real.sqrt ((k : ℝ) * π) *
        (Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π)) := by positivity
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  -- Funciones continuas a trozos `g_m(x) = (1/(b-a)) * h_m(φ x)` acotadas por `|G'(x)|`
  let c_const : ℝ := 1 / (64 * Real.sqrt 2)
  have hbound_sum : ∀ m : ℕ, 8 ≤ m →
      c_const * ∑ k ∈ Finset.Icc 8 m, (1 : ℝ) / k ≤ I_val (fun x => |G' x|) := by
    intro m hm
    let gm : ℕ → ℝ → ℝ := fun k x =>
      if φ x ∈ Set.Icc (lo k) (hi k) then (1 / (b - a)) * |F' (φ x)| else 0
    -- Cada `gm k` es Riemann-integrable en `[a, b]` y `0 ≤ gm k ≤ |G'|`
    let gtot : ℝ → ℝ := fun x => ∑ k ∈ Finset.Icc 8 m, gm k x
    have hdisj : ∀ k₁ ∈ Finset.Icc 8 m, ∀ k₂ ∈ Finset.Icc 8 m, k₁ ≠ k₂ →
        Disjoint (Set.Icc (lo k₁) (hi k₁)) (Set.Icc (lo k₂) (hi k₂)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Set.disjoint_left]; intro t ht1 ht2
      have h1 : 8 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
      have h2 : 8 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hhi_mono : ∀ p q : ℕ, 8 ≤ p → p < q → hi q < lo p := by
          intro p q hp hpq
          have hlo_dec : ∀ r s : ℕ, 0 < r → r ≤ s → hi s ≤ hi r := fun r s hr hrs => by
            have hr_p : (0 : ℝ) < r := by exact_mod_cast hr
            apply inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hr_p hπ_pos))
            exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hrs) (le_of_lt hπ_pos))
          exact lt_of_le_of_lt (hlo_dec (p + 1) q (Nat.succ_pos p) hpq) (hhi_succ_lt_lo p hp)
        linarith [ht1.1, ht2.2, hhi_mono k₁ k₂ h1 hlt]
      · have hhi_mono : ∀ p q : ℕ, 8 ≤ p → p < q → hi q < lo p := by
          intro p q hp hpq
          have hlo_dec : ∀ r s : ℕ, 0 < r → r ≤ s → hi s ≤ hi r := fun r s hr hrs => by
            have hr_p : (0 : ℝ) < r := by exact_mod_cast hr
            apply inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hr_p hπ_pos))
            exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hrs) (le_of_lt hπ_pos))
          exact lt_of_le_of_lt (hlo_dec (p + 1) q (Nat.succ_pos p) hpq) (hhi_succ_lt_lo p hp)
        linarith [ht2.1, ht1.2, hhi_mono k₂ k₁ h2 hgt]
    -- Función continua en forma de arco parabólico sobre cada `J_k`, nula fuera de `J_k`
    let c_bump : ℝ := 1 / (64 * Real.sqrt 2)
    let bump_k : ℕ → ℝ → ℝ := fun k x =>
      let ak := a + (b - a) * lo k
      let bk := a + (b - a) * hi k
      let ck := (1 / (b - a)) * (Real.sqrt ((k : ℝ) * π) / 2)
      let u := (2 * x - ak - bk) / (bk - ak)
      if x ∈ Set.Icc ak bk then ck * (1 - u ^ 2) else 0
    let bump_tot : ℝ → ℝ := fun x => ∑ k ∈ Finset.Icc 8 m, bump_k k x
    have hbump_le : ∀ x ∈ Set.Icc a b, 0 ≤ bump_tot x ∧ bump_tot x ≤ |G' x| := fun x _ => by
      refine ⟨Finset.sum_nonneg fun k hk => ?_, ?_⟩
      · have hk8 : 8 ≤ k := (Finset.mem_Icc.mp hk).1
        dsimp only [bump_k]; split_ifs with hx
        · have hlt : a + (b - a) * lo k < a + (b - a) * hi k := by nlinarith [hlo_lt_hi k hk8]
          have h1 : |2 * x - (a + (b - a) * lo k) - (a + (b - a) * hi k)| ≤
              (a + (b - a) * hi k) - (a + (b - a) * lo k) :=
            abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hu : ((2 * x - (a + (b - a) * lo k) - (a + (b - a) * hi k)) /
              ((a + (b - a) * hi k) - (a + (b - a) * lo k))) ^ 2 ≤ 1 := by
            have hd : 0 < (a + (b - a) * hi k) - (a + (b - a) * lo k) := by linarith
            rw [div_pow, div_le_one (sq_pos_of_pos hd)]
            have := abs_le.mp h1; nlinarith
          have : 0 ≤ (1 / (b - a)) * (Real.sqrt ((k : ℝ) * π) / 2) := by positivity
          nlinarith
        · exact le_rfl
      · by_cases hex : ∃ k ∈ Finset.Icc 8 m, φ x ∈ Set.Icc (lo k) (hi k)
        · obtain ⟨k₀, hk₀, hx₀⟩ := hex
          have hk8 : 8 ≤ k₀ := (Finset.mem_Icc.mp hk₀).1
          have hiff : ∀ k, φ x ∈ Set.Icc (lo k) (hi k) ↔ x ∈ Set.Icc (a + (b - a) * lo k) (a + (b - a) * hi k) :=
            fun k => by
              simp only [φ, Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
              constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          have hval : bump_tot x = bump_k k₀ x := by
            dsimp [bump_tot]; rw [Finset.sum_eq_single k₀]
            · intro k hk hne
              have hnot : x ∉ Set.Icc (a + (b - a) * lo k) (a + (b - a) * hi k) :=
                mt (hiff k).mpr (Set.disjoint_left.mp (hdisj k₀ hk₀ k hk (Ne.symm hne)) hx₀)
              dsimp [bump_k]; rw [if_neg hnot]
            · intro hn; exact (hn hk₀).elim
          rw [hval]; dsimp only [bump_k]; rw [if_pos ((hiff k₀).mp hx₀)]
          have hck_le : (1 / (b - a)) * (Real.sqrt ((k₀ : ℝ) * π) / 2) *
              (1 - ((2 * x - (a + (b - a) * lo k₀) - (a + (b - a) * hi k₀)) /
                ((a + (b - a) * hi k₀) - (a + (b - a) * lo k₀))) ^ 2) ≤
              (1 / (b - a)) * (Real.sqrt ((k₀ : ℝ) * π) / 2) := by
            have hck_nn : 0 ≤ (1 / (b - a)) * (Real.sqrt ((k₀ : ℝ) * π) / 2) := by positivity
            have hsq_nn : 0 ≤ ((2 * x - (a + (b - a) * lo k₀) - (a + (b - a) * hi k₀)) /
                ((a + (b - a) * hi k₀) - (a + (b - a) * lo k₀))) ^ 2 := sq_nonneg _
            nlinarith
          refine le_trans hck_le ?_
          dsimp [G']; rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left (hF'_lb k₀ hk8 (φ x) hx₀) (by positivity)
        · push Not at hex
          have hval : bump_tot x = 0 := Finset.sum_eq_zero fun k hk => by
            have hnot : x ∉ Set.Icc (a + (b - a) * lo k) (a + (b - a) * hi k) := fun hxI =>
              hex k hk (by
                simp only [φ, Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
                exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩)
            dsimp [bump_k]; rw [if_neg hnot]
          rw [hval]; exact abs_nonneg _
    have hbump_k_riem : ∀ k ∈ Finset.Icc 8 m,
        bump_k k ∈ TINT_NOT_00002_RiemannSet hab ∧
        c_bump * (1 / (k : ℝ)) ≤ TINT_NOT_00002_integral hab (bump_k k) := fun k hk => by
      have hk8 : 8 ≤ k := (Finset.mem_Icc.mp hk).1
      let ak := a + (b - a) * lo k
      let bk := a + (b - a) * hi k
      let ck := (1 / (b - a)) * (Real.sqrt ((k : ℝ) * π) / 2)
      have hak_lt_bk : ak < bk := by dsimp [ak, bk]; nlinarith [hlo_lt_hi k hk8]
      have hba_k : 0 < bk - ak := sub_pos.mpr hak_lt_bk
      let u : ℝ → ℝ := fun x => (2 * x - ak - bk) / (bk - ak)
      let B : ℝ → ℝ := fun x =>
        if x < ak then 0
        else if x ≤ bk then ck * (bk - ak) / 2 * (u x - u x ^ 3 / 3 + 2 / 3)
        else ck * (bk - ak) * (2 / 3)
      have hB_deriv : ∀ x : ℝ, HasDerivAt B (bump_k k x) x := fun x => by
        have hpoly : ∀ t : ℝ, HasDerivAt (fun s => ck * (bk - ak) / 2 * (u s - u s ^ 3 / 3 + 2 / 3))
            (ck * (1 - u t ^ 2)) t := fun t => by
          have hud : HasDerivAt u (2 / (bk - ak)) t := by
            have h := ((((hasDerivAt_id t).const_mul 2).sub_const ak).sub_const bk).div_const (bk - ak)
            simpa only [id_eq, mul_one] using h
          have hup3 : HasDerivAt (fun s => u s ^ 3) (3 * u t ^ 2 * (2 / (bk - ak))) t := by
            have h := (hasDerivAt_pow_local 3 (u t)).comp t hud
            exact h.congr_deriv (by norm_num)
          have h := ((hud.sub (hup3.div_const 3)).add_const (2 / 3)).const_mul (ck * (bk - ak) / 2)
          exact h.congr_deriv (by field_simp [hba_k.ne'])
        have hu_ak : u ak = -1 := by dsimp [u]; field_simp [hba_k.ne']; ring
        have hu_bk : u bk = 1 := by dsimp [u]; field_simp [hba_k.ne']; ring
        have hB_ak : ck * (bk - ak) / 2 * (u ak - u ak ^ 3 / 3 + 2 / 3) = 0 := by rw [hu_ak]; ring
        have hB_bk : ck * (bk - ak) / 2 * (u bk - u bk ^ 3 / 3 + 2 / 3) = ck * (bk - ak) * (2 / 3) := by
          rw [hu_bk]; ring
        by_cases h1 : x < ak
        · have hev : B =ᶠ[𝓝 x] fun _ => 0 :=
            Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1) fun t ht => by
              dsimp only [B]; rw [if_pos (Set.mem_Iio.mp ht)]
          have hnot : x ∉ Set.Icc ak bk := fun h => not_lt_of_ge h.1 h1
          have h0 := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
          exact h0.congr_deriv (by dsimp only [bump_k]; rw [if_neg hnot])
        · by_cases h2 : x = ak
          · subst h2
            have hleft : HasDerivWithinAt B 0 (Set.Iic ak) ak :=
              (hasDerivAt_const ak (0 : ℝ)).hasDerivWithinAt.congr
                (fun t ht => by
                  dsimp [B]; by_cases hlt : t < ak
                  · rw [if_pos hlt]
                  · have heq : t = ak := le_antisymm ht (le_of_not_gt hlt)
                    subst heq; simp [le_of_lt hak_lt_bk, hB_ak])
                (by dsimp [B]; simp [le_of_lt hak_lt_bk, hB_ak])
            have hright : HasDerivWithinAt B 0 (Set.Ici ak) ak := by
              have hval0 : ck * (1 - u ak ^ 2) = 0 := by rw [hu_ak]; ring
              have hr : HasDerivWithinAt (fun s => ck * (bk - ak) / 2 * (u s - u s ^ 3 / 3 + 2 / 3))
                  0 (Set.Ici ak) ak := by simpa [hval0] using (hpoly ak).hasDerivWithinAt
              have hIco : Set.Ico ak bk ∈ 𝓝[≥] ak := Ico_mem_nhdsGE hak_lt_bk
              have hev : B =ᶠ[𝓝[≥] ak] fun s => ck * (bk - ak) / 2 * (u s - u s ^ 3 / 3 + 2 / 3) :=
                Filter.eventually_of_mem hIco fun t ht => by
                  dsimp [B]; rw [if_neg (not_lt_of_ge ht.1), if_pos (le_of_lt ht.2)]
              exact hr.congr_of_eventuallyEq hev (by dsimp [B]; simp [le_of_lt hak_lt_bk, hB_ak])
            have hval_b : bump_k k ak = 0 := by
              dsimp [bump_k]; rw [if_pos ⟨le_rfl, le_of_lt hak_lt_bk⟩]; change ck * (1 - u ak ^ 2) = 0
              rw [hu_ak]; ring
            rw [hval_b]
            exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici (a := ak)]; exact hleft.union hright)
          · by_cases h3 : x < bk
            · have hO : x ∈ Set.Ioo ak bk := ⟨lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2), h3⟩
              have hev : B =ᶠ[𝓝 x] fun s => ck * (bk - ak) / 2 * (u s - u s ^ 3 / 3 + 2 / 3) :=
                Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hO) fun t ht => by
                  dsimp only [B]; rw [if_neg (not_lt_of_ge (le_of_lt ht.1)), if_pos (le_of_lt ht.2)]
              have hin : x ∈ Set.Icc ak bk := ⟨le_of_lt hO.1, le_of_lt hO.2⟩
              have h0 := (hpoly x).congr_of_eventuallyEq hev
              exact h0.congr_deriv (by dsimp only [bump_k]; rw [if_pos hin])
            · by_cases h4 : x = bk
              · subst h4
                have hleft : HasDerivWithinAt B 0 (Set.Iic bk) bk := by
                  have hval0 : ck * (1 - u bk ^ 2) = 0 := by rw [hu_bk]; ring
                  have hl : HasDerivWithinAt (fun s => ck * (bk - ak) / 2 * (u s - u s ^ 3 / 3 + 2 / 3))
                      0 (Set.Iic bk) bk := by simpa [hval0] using (hpoly bk).hasDerivWithinAt
                  have hIoc : Set.Ioc ak bk ∈ 𝓝[≤] bk := Ioc_mem_nhdsLE hak_lt_bk
                  have hev : B =ᶠ[𝓝[≤] bk] fun s => ck * (bk - ak) / 2 * (u s - u s ^ 3 / 3 + 2 / 3) :=
                    Filter.eventually_of_mem hIoc fun t ht => by
                      dsimp [B]; rw [if_neg (not_lt_of_ge (le_of_lt ht.1)), if_pos ht.2]
                  exact hl.congr_of_eventuallyEq hev
                    (by dsimp [B]; rw [if_neg (not_lt_of_ge (le_of_lt hak_lt_bk)), if_pos le_rfl, hB_bk])
                have hright : HasDerivWithinAt B 0 (Set.Ici bk) bk :=
                  (hasDerivAt_const bk (ck * (bk - ak) * (2 / 3))).hasDerivWithinAt.congr
                    (fun t ht => by
                      dsimp [B]; rw [if_neg (not_lt_of_ge (le_trans (le_of_lt hak_lt_bk) ht))]
                      by_cases hle : t ≤ bk
                      · have heq : t = bk := le_antisymm hle ht
                        subst heq; rw [if_pos le_rfl, hB_bk]
                      · rw [if_neg hle])
                    (by dsimp [B]; rw [if_neg (not_lt_of_ge (le_of_lt hak_lt_bk)), if_pos le_rfl, hB_bk])
                have hval_b : bump_k k bk = 0 := by
                  dsimp [bump_k]; rw [if_pos ⟨le_of_lt hak_lt_bk, le_rfl⟩]; change ck * (1 - u bk ^ 2) = 0
                  rw [hu_bk]; ring
                rw [hval_b]
                exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici (a := bk)]; exact hleft.union hright)
              · have hgt : bk < x := lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm h4)
                have hev : B =ᶠ[𝓝 x] fun _ => ck * (bk - ak) * (2 / 3) :=
                  Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun t ht => by
                    dsimp only [B]; rw [if_neg (not_lt_of_ge (le_of_lt (lt_trans hak_lt_bk ht))),
                      if_neg (not_le_of_gt ht)]
                have hnot : x ∉ Set.Icc ak bk := fun h => not_lt_of_ge h.2 hgt
                have h0 := (hasDerivAt_const x (ck * (bk - ak) * (2 / 3))).congr_of_eventuallyEq hev
                exact h0.congr_deriv (by dsimp only [bump_k]; rw [if_neg hnot])
      have hbump_cont : ContinuousOn (bump_k k) (Set.Icc a b) := fun x _ => by
        have h1 := (hB_deriv x)
        have hcont_all : Continuous (bump_k k) := by
          rw [continuous_iff_continuousAt]; intro t
          by_cases ht1 : t < ak
          · exact continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht1)
              fun s hs => by dsimp [bump_k]; rw [if_neg (fun h => not_lt_of_ge h.1 hs)])
          · by_cases ht2 : t > bk
            · exact continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht2)
                fun s hs => by dsimp [bump_k]; rw [if_neg (fun h => not_lt_of_ge h.2 hs)])
            · have hpu : Continuous (fun s => ck * (1 - u s ^ 2)) := by
                have hu_c : Continuous u :=
                  ((((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const).div_const (bk - ak))
                exact continuous_const.mul (continuous_const.sub (hu_c.pow 2))
              have hcl := hpu.continuousAt (x := t)
              rw [Metric.continuousAt_iff] at hcl ⊢; intro ε hε
              obtain ⟨δ, hδ, hprop⟩ := hcl ε hε
              refine ⟨δ, hδ, fun s hs => ?_⟩
              dsimp only [bump_k]
              by_cases hts : t ∈ Set.Icc ak bk
              · rw [if_pos hts]
                by_cases hss : s ∈ Set.Icc ak bk
                · rw [if_pos hss]; exact hprop hs
                · rw [if_neg hss]
                  have hck_nn : 0 ≤ ck := by dsimp only [ck]; positivity
                  have hbd : |ck * (1 - u t ^ 2)| ≤ |ck * (1 - u s ^ 2) - ck * (1 - u t ^ 2)| := by
                    have hsu : 1 ≤ u s ^ 2 := by
                      simp only [Set.mem_Icc, not_and_or, not_le] at hss
                      rcases hss with hlt | hgt
                      · have : u s < -1 := by dsimp only [u]; rw [div_lt_iff₀ hba_k]; linarith
                        nlinarith
                      · have : 1 < u s := by dsimp only [u]; rw [lt_div_iff₀ hba_k]; linarith
                        nlinarith
                    have htu : 0 ≤ ck * (1 - u t ^ 2) := by
                      have hu1 : |u t| ≤ 1 := by
                        dsimp only [u]; rw [abs_div, abs_of_pos hba_k, div_le_one hba_k]
                        exact abs_le.mpr ⟨by linarith [hts.1], by linarith [hts.2]⟩
                      have hu1' := abs_le.mp hu1
                      have : 0 ≤ 1 - u t ^ 2 := by nlinarith
                      exact mul_nonneg hck_nn this
                    have hsu_neg : ck * (1 - u s ^ 2) ≤ 0 :=
                      mul_nonpos_of_nonneg_of_nonpos hck_nn (by linarith)
                    rw [abs_of_nonneg htu, abs_of_nonpos (by linarith)]; linarith
                  have hps : |ck * (1 - u s ^ 2) - ck * (1 - u t ^ 2)| < ε := by
                    simpa only [Real.dist_eq] using hprop hs
                  rw [Real.dist_eq, zero_sub, abs_neg]
                  exact lt_of_le_of_lt hbd hps
              · exact (hts ⟨le_of_not_gt ht1, le_of_not_gt ht2⟩).elim
        exact hcont_all.continuousAt.continuousWithinAt
      have hr := (TINT_THM_00008_continuous_integrable hab hbump_cont).1
      have hftc := TINT_THM_00010_ftc2 hr (fun x _ => (hB_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => hB_deriv x)
      refine ⟨hr, ?_⟩
      have hak_gt_a : a < ak := by
        dsimp only [ak]; linarith [mul_pos hba (hlo_pos k hk8)]
      have hbk_lt_b : bk < b := by
        dsimp only [bk]
        have hlt1 : (b - a) * hi k < (b - a) * 1 := mul_lt_mul_of_pos_left (hhi_lt1 k hk8) hba
        linarith
      have hBa : B a = 0 := by dsimp only [B]; rw [if_pos hak_gt_a]
      have hBb : B b = ck * (bk - ak) * (2 / 3) := by
        dsimp only [B]
        rw [if_neg (not_lt_of_ge (le_of_lt (lt_trans hak_lt_bk hbk_lt_b))),
            if_neg (not_le_of_gt hbk_lt_b)]
      rw [hftc]; change B b - B a ≥ c_bump * (1 / (k : ℝ)); rw [hBb, hBa, sub_zero]
      have hprod : ck * (bk - ak) * (2 / 3) = (Real.sqrt ((k : ℝ) * π) / 3) * (hi k - lo k) := by
        dsimp only [ck, bk, ak]; field_simp [hba.ne']; ring
      rw [hprod]
      have hlb1 := hlen_lb k hk8
      have hcalc : (Real.sqrt ((k : ℝ) * π) / 3) *
          (1 / (16 * Real.sqrt (2 * π) * (k : ℝ) * Real.sqrt k)) = (1 / (48 * Real.sqrt 2)) * (1 / (k : ℝ)) := by
        have h1 : Real.sqrt ((k : ℝ) * π) = Real.sqrt k * Real.sqrt π :=
          Real.sqrt_mul (Nat.cast_nonneg k) π
        have h2 : Real.sqrt (2 * π) = Real.sqrt 2 * Real.sqrt π :=
          Real.sqrt_mul (by norm_num) π
        have hk_p : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_p).ne'
        have hsπ : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr hπ_pos).ne'
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hk0 : (k : ℝ) ≠ 0 := hk_p.ne'
        rw [h1, h2]
        rw [div_mul_div_comm, mul_one, div_mul_div_comm, mul_one]
        rw [div_eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hs2 hsπ)) hk0) hsk))
              (mul_ne_zero (mul_ne_zero (by norm_num) hs2) hk0)]
        ring
      have hc_le : c_bump ≤ 1 / (48 * Real.sqrt 2) := by
        dsimp [c_bump]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.sqrt_nonneg 2])
      calc c_bump * (1 / (k : ℝ))
          ≤ (1 / (48 * Real.sqrt 2)) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right hc_le (by positivity)
        _ = (Real.sqrt ((k : ℝ) * π) / 3) *
              (1 / (16 * Real.sqrt (2 * π) * (k : ℝ) * Real.sqrt k)) := hcalc.symm
        _ ≤ (Real.sqrt ((k : ℝ) * π) / 3) * (hi k - lo k) :=
            mul_le_mul_of_nonneg_left hlb1 (by positivity)
    have hsum_riem : ∀ s : Finset ℕ, (∀ k ∈ s, k ∈ Finset.Icc 8 m) →
        (fun x => ∑ k ∈ s, bump_k k x) ∈ TINT_NOT_00002_RiemannSet hab ∧
        TINT_NOT_00002_integral hab (fun x => ∑ k ∈ s, bump_k k x) =
          ∑ k ∈ s, TINT_NOT_00002_integral hab (bump_k k) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _; simp only [Finset.sum_empty]
        have hc := TINT_THM_00008_continuous_integrable hab (continuousOn_const (c := (0 : ℝ)))
        have hftc := TINT_THM_00010_ftc2 hc.1 (continuousOn_const (c := (0 : ℝ)))
          (fun t _ => hasDerivAt_const t (0 : ℝ))
        exact ⟨hc.1, by change TINT_NOT_00002_integral hab (fun _ => 0) = 0; rw [hftc]; change (0 : ℝ) - 0 = 0; ring⟩
      | insert k s hk ih =>
        intro hsub
        have hk_mem := hbump_k_riem k (hsub k (Finset.mem_insert_self _ _))
        have hs_mem := ih (fun j hj => hsub j (Finset.mem_insert_of_mem hj))
        have hadd := TINT_PRO_00010_add hk_mem.1 hs_mem.1
        have heq : (fun x => ∑ j ∈ insert k s, bump_k j x) = fun x => bump_k k x + ∑ j ∈ s, bump_k j x := by
          ext x; exact Finset.sum_insert hk
        rw [heq, Finset.sum_insert hk]
        exact ⟨hadd.1, by rw [hadd.2, hs_mem.2]⟩
    have htot := hsum_riem (Finset.Icc 8 m) (fun _ h => h)
    have hstep_in_I := hA1_mem bump_tot htot.1
    have hmono := (hA2_mono bump_tot hstep_in_I (fun x => |G' x|) habsG'_mem
      (fun x hx => (hbump_le x hx).1) (fun x hx => (hbump_le x hx).2)).2
    rw [hA1_eq bump_tot htot.1, htot.2] at hmono
    calc c_const * ∑ k ∈ Finset.Icc 8 m, (1 : ℝ) / k
        = ∑ k ∈ Finset.Icc 8 m, c_bump * (1 / (k : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Icc 8 m, TINT_NOT_00002_integral hab (bump_k k) :=
          Finset.sum_le_sum fun k hk => by
            exact (hbump_k_riem k hk).2
      _ ≤ I_val (fun x => |G' x|) := hmono
  -- Contradicción con la divergencia de la serie armónica
  have hharm : ¬ BddAbove (Set.range fun m : ℕ => ∑ k ∈ Finset.Icc (8 : ℕ) (8 + m), (1 : ℝ) / (k : ℝ)) := by
    intro ⟨B, hB⟩
    have hdyad : ∀ d : ℕ, (d : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (8 : ℕ) (8 * 2 ^ d - 1 : ℕ), (1 : ℝ) / (k : ℝ) := fun d => by
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (8 * 2 ^ d : ℕ) (8 * 2 ^ (d + 1) - 1 : ℕ), (1 : ℝ) / (k : ℝ) := by
          have hcard : (Finset.Icc (8 * 2 ^ d : ℕ) (8 * 2 ^ (d + 1) - 1 : ℕ)).card = 8 * 2 ^ d := by
            rw [Nat.card_Icc]; have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
            rw [pow_succ]; omega
          have hterm : ∀ k ∈ Finset.Icc (8 * 2 ^ d : ℕ) (8 * 2 ^ (d + 1) - 1 : ℕ),
              (1 : ℝ) / (8 * 2 ^ (d + 1) : ℕ) ≤ (1 : ℝ) / (k : ℝ) := fun k hk => by
            have hle : k ≤ 8 * 2 ^ (d + 1) := le_trans (Finset.mem_Icc.mp hk).2 (Nat.sub_le _ _)
            have hkp : 0 < k := lt_of_lt_of_le (by positivity) (Finset.mem_Icc.mp hk).1
            exact one_div_le_one_div_of_le (by exact_mod_cast hkp) (by exact_mod_cast hle)
          calc (1 : ℝ) / 2
              = (8 * 2 ^ d : ℕ) * ((1 : ℝ) / (8 * 2 ^ (d + 1) : ℕ)) := by
                push_cast; rw [pow_succ]; field_simp
            _ = ∑ _k ∈ Finset.Icc (8 * 2 ^ d : ℕ) (8 * 2 ^ (d + 1) - 1 : ℕ), (1 : ℝ) / (8 * 2 ^ (d + 1) : ℕ) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]
            _ ≤ ∑ k ∈ Finset.Icc (8 * 2 ^ d : ℕ) (8 * 2 ^ (d + 1) - 1 : ℕ), (1 : ℝ) / (k : ℝ) :=
                Finset.sum_le_sum hterm
        have hdisj_d : Disjoint (Finset.Icc (8 : ℕ) (8 * 2 ^ d - 1 : ℕ))
            (Finset.Icc (8 * 2 ^ d : ℕ) (8 * 2 ^ (d + 1) - 1 : ℕ)) :=
          Finset.disjoint_left.mpr fun k hk1 hk2 => by
            have h1 := (Finset.mem_Icc.mp hk1).2
            have h2 := (Finset.mem_Icc.mp hk2).1
            have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
            omega
        have hunion_d : Finset.Icc (8 : ℕ) (8 * 2 ^ d - 1 : ℕ) ∪
            Finset.Icc (8 * 2 ^ d : ℕ) (8 * 2 ^ (d + 1) - 1 : ℕ) =
            Finset.Icc (8 : ℕ) (8 * 2 ^ (d + 1) - 1 : ℕ) := by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc]
          have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; rw [pow_succ]; omega
        rw [← hunion_d, Finset.sum_union hdisj_d]; push_cast; linarith
    obtain ⟨d, hd⟩ := exists_nat_gt (2 * max 0 B + 1)
    have hd1 : 1 ≤ d := by
      by_contra h0; push Not at h0
      have : d = 0 := by omega
      subst this; simp at hd; linarith [le_max_left 0 B]
    have hbd : ∑ k ∈ Finset.Icc (8 : ℕ) (8 * 2 ^ d - 1 : ℕ), (1 : ℝ) / (k : ℝ) ≤ B := by
      have h2le : 2 ≤ 2 ^ d := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
      have h8le : 8 ≤ 8 * 2 ^ d - 1 := by omega
      have hmem := hB ⟨8 * 2 ^ d - 1 - 8, rfl⟩
      simpa only [show 8 + (8 * 2 ^ d - 1 - 8) = 8 * 2 ^ d - 1 by omega] using hmem
    have hle := le_trans (hdyad d) hbd
    linarith [le_max_right 0 B]
  apply hharm
  have hc_pos : 0 < c_const := by dsimp [c_const]; positivity
  refine ⟨I_val (fun x => |G' x|) / c_const, ?_⟩
  rintro _ ⟨m, rfl⟩
  rw [le_div_iff₀ hc_pos, mul_comm]
  exact hbound_sum (8 + m) (by omega)

/-! ### `TINT-EXA-00006` (§12.2.2) — Familia paramétrica oscilante `F_{α,β}` -/

/-- `TINT-EXA-00006`: `F_{α,β}(x) = x^α sin(x^{-β})` para `x > 0` y `0` para `x ≤ 0`. -/
noncomputable def TINT_EXA_00006_oscFamily (α β x : ℝ) : ℝ :=
  if 0 < x then
    TINT_LEM_00011_rpow x α * TINT_DEF_00013_sin (TINT_LEM_00011_rpow x (-β))
  else 0

/-- Derivada explícita de `F_{α,β}` en `[0, 1]` cuando `α > 1` (`0` en `x ≤ 0`). -/
noncomputable def TINT_EXA_00006_oscFamilyDeriv (α β x : ℝ) : ℝ :=
  if 0 < x then
    α * TINT_LEM_00011_rpow x (α - 1) * TINT_DEF_00013_sin (TINT_LEM_00011_rpow x (-β)) -
    β * TINT_LEM_00011_rpow x (α - β - 1) * TINT_DEF_00013_cos (TINT_LEM_00011_rpow x (-β))
  else 0

/-! ### `TINT-CEX-00033` (§12.2.3) — Clasificación completa de `F_{α,β}` -/

/-- `TINT-CEX-00033`: Clasificación completa en los tres regímenes del cuadrante `(0, +∞)²`. -/
theorem TINT_CEX_00033_oscFamily_classification {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let F := TINT_EXA_00006_oscFamily α β
    let Fp := TINT_EXA_00006_oscFamilyDeriv α β
    (α ≤ 1 →
      ContinuousOn F (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivWithinAt F (Fp x) (Set.Icc 0 1) x) ∧
      ¬ ∃ L : ℝ, HasDerivWithinAt F L (Set.Ici 0) 0) ∧
    (1 < α ∧ α ≤ β →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (Fp x) (Set.Icc 0 1) x) ∧
      Fp 0 = 0 ∧
      ¬ TINT_DEF_00011_IsBV zero_lt_one F ∧
      ¬ TINT_DEF_00045_IsACOnIcc 0 1 F ∧
      ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
          (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc 0 1) x)) ∧
      Tendsto (fun ε : ℝ => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
          (Set.Icc ε 1) (ofRealFun Fp)) (𝓝[>] 0) (𝓝 (F 1 - F 0))) ∧
    (max 1 β < α →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (Fp x) (Set.Icc 0 1) x) ∧
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
          (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc 0 1) x)) ∧
      TINT_DEF_00045_IsACOnIcc 0 1 F ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        F x = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
          (Set.Icc 0 x) (ofRealFun Fp)) := by
  intro F Fp
  have hrp := TINT_LEM_00011_rpow_properties
  have hln := TINT_LEM_00011_ln_properties
  have hF0 : F 0 = 0 := by simp [F, TINT_EXA_00006_oscFamily]
  have hFp0 : Fp 0 = 0 := by simp [Fp, TINT_EXA_00006_oscFamilyDeriv]
  have hexp0 : TINT_LEM_00011_exp 0 = 1 := by
    have h := TINT_LEM_00011_exp_add 0 0; rw [add_zero] at h
    have hp := TINT_LEM_00011_exp_pos 0; nlinarith
  have hexp_neg : ∀ t : ℝ, TINT_LEM_00011_exp (-t) = (TINT_LEM_00011_exp t)⁻¹ := fun t => by
    have h := TINT_LEM_00011_exp_add (-t) t
    rw [neg_add_cancel, hexp0] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have hrpow_pos : ∀ x p : ℝ, 0 < x → 0 < TINT_LEM_00011_rpow x p := fun x p hx => by
    unfold TINT_LEM_00011_rpow; rw [if_pos hx]; exact TINT_LEM_00011_exp_pos _
  have hrpow_one_l : ∀ p : ℝ, TINT_LEM_00011_rpow 1 p = 1 := fun p => by
    unfold TINT_LEM_00011_rpow; rw [if_pos zero_lt_one, hln.2.2.1, mul_zero]; exact hexp0
  have hrpow_cancel : ∀ x p : ℝ, 0 < x → 0 < p →
      TINT_LEM_00011_rpow (TINT_LEM_00011_rpow x (-p⁻¹)) (-p) = x := fun x p hx hp => by
    unfold TINT_LEM_00011_rpow
    simp only [if_pos hx, if_pos (TINT_LEM_00011_exp_pos _), hln.2.1]
    rw [show -p * (-p⁻¹ * TINT_LEM_00011_ln x) = TINT_LEM_00011_ln x by field_simp [hp.ne']]
    exact hln.1 x hx
  -- Derivada de `F` en todo `x > 0`
  have hF_deriv_pos : ∀ x : ℝ, 0 < x → HasDerivAt F (Fp x) x := fun x hx => by
    have h1 := hrp.2.2.2.2.2.1 x α hx
    have h2 := hrp.2.2.2.2.2.1 x (-β) hx
    have hsin := (TINT_PRO_00021_deriv.2.2.2.1 (TINT_LEM_00011_rpow x (-β))).comp x h2
    have hcomb : TINT_LEM_00011_rpow x α * TINT_LEM_00011_rpow x (-β - 1) =
        TINT_LEM_00011_rpow x (α - β - 1) := by
      have h := (hrp.2.2.2.1 x α (-β - 1) hx).symm
      rwa [show α + (-β - 1) = α - β - 1 by ring] at h
    have hev : F =ᶠ[𝓝 x] fun t =>
        TINT_LEM_00011_rpow t α * TINT_DEF_00013_sin (TINT_LEM_00011_rpow t (-β)) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht => by
        dsimp only [F, TINT_EXA_00006_oscFamily]; rw [if_pos (Set.mem_Ioi.mp ht)]
    refine ((h1.mul hsin).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [Fp, TINT_EXA_00006_oscFamilyDeriv, Function.comp_def]; rw [if_pos hx, ← hcomb]; ring
  -- Continuidad en `[0, 1]` para todo `α > 0`
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := fun x hx => by
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let δ := TINT_LEM_00011_rpow ε (α⁻¹)
      have hδ : 0 < δ := hrpow_pos ε α⁻¹ hε
      refine ⟨δ, hδ, fun y hy hyd => ?_⟩
      rw [hF0, Real.dist_eq, sub_zero]
      rcases eq_or_lt_of_le hy.1 with rfl | hypos
      · rw [hF0, abs_zero]; exact hε
      · rw [Real.dist_eq, sub_zero, abs_of_pos hypos] at hyd
        simp only [F, TINT_EXA_00006_oscFamily, if_pos hypos]
        rw [abs_mul, abs_of_pos (hrpow_pos y α hypos)]
        have hsin1 := (TINT_PRO_00021_pythagorean (TINT_LEM_00011_rpow y (-β))).2.1
        have hyle : TINT_LEM_00011_rpow y α < ε := by
          have hlt := hrp.2.2.2.2.2.2.2 α hα (le_of_lt hypos) (le_of_lt hδ) hyd
          have hδa : TINT_LEM_00011_rpow δ α = ε := by
            rw [hrp.2.2.2.2.1 ε α⁻¹ α (le_of_lt hε) (by positivity) hα,
                inv_mul_cancel₀ hα.ne']
            unfold TINT_LEM_00011_rpow; rw [if_pos hε, one_mul, hln.1 ε hε]
          exact lt_of_lt_of_eq hlt hδa
        calc TINT_LEM_00011_rpow y α * |TINT_DEF_00013_sin (TINT_LEM_00011_rpow y (-β))|
            ≤ TINT_LEM_00011_rpow y α * 1 := mul_le_mul_of_nonneg_left hsin1 (le_of_lt (hrpow_pos y α hypos))
          _ = TINT_LEM_00011_rpow y α := mul_one _
          _ < ε := hyle
    · exact (hF_deriv_pos x hpos).continuousAt.continuousWithinAt
  -- Derivabilidad en `0` cuando `α > 1`
  have hF_deriv0 : 1 < α → HasDerivWithinAt F 0 (Set.Icc 0 1) 0 := fun hα1 => by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let δ := TINT_LEM_00011_rpow ε ((α - 1)⁻¹)
    have hδ : 0 < δ := hrpow_pos ε (α - 1)⁻¹ hε
    refine ⟨δ, hδ, fun y hy hyd => ?_⟩
    have hypos : 0 < y := lt_of_le_of_ne hy.1.1 (Ne.symm (by simpa using hy.2))
    rw [Real.dist_eq, sub_zero, abs_of_pos hypos] at hyd
    rw [Real.dist_eq, sub_zero, slope_def_field, hF0, sub_zero]
    simp only [F, TINT_EXA_00006_oscFamily, if_pos hypos]
    have hdiv : TINT_LEM_00011_rpow y α * TINT_DEF_00013_sin (TINT_LEM_00011_rpow y (-β)) / (y - 0) =
        TINT_LEM_00011_rpow y (α - 1) * TINT_DEF_00013_sin (TINT_LEM_00011_rpow y (-β)) := by
      have h1 := hrp.2.2.2.1 y (α - 1) 1 hypos
      rw [show α - 1 + 1 = α by ring,
          show TINT_LEM_00011_rpow y 1 = y from by
            unfold TINT_LEM_00011_rpow; rw [if_pos hypos, one_mul, hln.1 y hypos]] at h1
      rw [sub_zero, h1]; field_simp [hypos.ne']
    rw [hdiv, abs_mul, abs_of_pos (hrpow_pos y (α - 1) hypos)]
    have hsin1 := (TINT_PRO_00021_pythagorean (TINT_LEM_00011_rpow y (-β))).2.1
    have hlt := hrp.2.2.2.2.2.2.2 (α - 1) (by linarith) (le_of_lt hypos) (le_of_lt hδ) hyd
    have hδa : TINT_LEM_00011_rpow δ (α - 1) = ε := by
      rw [hrp.2.2.2.2.1 ε (α - 1)⁻¹ (α - 1) (le_of_lt hε) (by positivity) (by linarith),
          inv_mul_cancel₀ (by linarith)]
      unfold TINT_LEM_00011_rpow; rw [if_pos hε, one_mul, hln.1 ε hε]
    have hlt' : TINT_LEM_00011_rpow y (α - 1) < ε := lt_of_lt_of_eq hlt hδa
    calc TINT_LEM_00011_rpow y (α - 1) * |TINT_DEF_00013_sin (TINT_LEM_00011_rpow y (-β))|
        ≤ TINT_LEM_00011_rpow y (α - 1) * 1 := mul_le_mul_of_nonneg_left hsin1 (le_of_lt (hrpow_pos y (α - 1) hypos))
      _ = TINT_LEM_00011_rpow y (α - 1) := mul_one _
      _ < ε := hlt'
  -- Cotas sobre `π`
  let π := TINT_PRO_00021_pi
  have hπ_pos : 0 < π := TINT_PRO_00021_pi_and_zeros.1
  have hπ_ge2 : 2 ≤ π := pi_ge_two
  have hsin_k_pi : ∀ k : ℕ, TINT_DEF_00013_sin ((k : ℝ) * π) = 0 := fun k =>
    (TINT_PRO_00021_pi_and_zeros.2.2.2.2.2 k).1
  have hcos_k_pi : ∀ k : ℕ, TINT_DEF_00013_cos ((k : ℝ) * π) = (-1 : ℝ) ^ k := fun k =>
    (TINT_PRO_00021_pi_and_zeros.2.2.2.2.2 k).2
  have hsin_k_sign : ∀ k : ℕ, TINT_DEF_00013_sin (((k : ℝ) + 1 / 2) * π) = (-1 : ℝ) ^ k := fun k => by
    rw [show ((k : ℝ) + 1 / 2) * π = (k : ℝ) * π + π / 2 by ring,
        (TINT_PRO_00021_pi_and_zeros.2.2.2.2.1 _).1, hcos_k_pi k]
  have hsin_k_pi_half : ∀ k : ℕ, |TINT_DEF_00013_sin (((k : ℝ) + 1 / 2) * π)| = 1 := fun k => by
    rw [hsin_k_sign k, abs_pow, abs_neg, abs_one, one_pow]
  -- Continuidad de `Fp` en `(0, 1]`
  have hFp_cont : ContinuousOn Fp (Set.Ioc 0 1) := fun x hx => by
    have hxpos : 0 < x := hx.1
    have hc_rp : ∀ p : ℝ, ContinuousAt (fun t => TINT_LEM_00011_rpow t p) x := fun p =>
      (hrp.2.2.2.2.2.1 x p hxpos).continuousAt
    have h1 : ContinuousAt (fun t => α * TINT_LEM_00011_rpow t (α - 1) *
        TINT_DEF_00013_sin (TINT_LEM_00011_rpow t (-β))) x :=
      (continuousAt_const.mul (hc_rp (α - 1))).mul
        ((TINT_PRO_00021_deriv.2.2.2.1 _).continuousAt.comp (hc_rp (-β)))
    have h2 : ContinuousAt (fun t => β * TINT_LEM_00011_rpow t (α - β - 1) *
        TINT_DEF_00013_cos (TINT_LEM_00011_rpow t (-β))) x :=
      (continuousAt_const.mul (hc_rp (α - β - 1))).mul
        ((TINT_PRO_00021_deriv.2.2.2.2 _).continuousAt.comp (hc_rp (-β)))
    have hev : Fp =ᶠ[𝓝 x] fun t =>
        α * TINT_LEM_00011_rpow t (α - 1) * TINT_DEF_00013_sin (TINT_LEM_00011_rpow t (-β)) -
        β * TINT_LEM_00011_rpow t (α - β - 1) * TINT_DEF_00013_cos (TINT_LEM_00011_rpow t (-β)) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hxpos) fun t ht => by
        dsimp only [Fp, TINT_EXA_00006_oscFamilyDeriv]; rw [if_pos (Set.mem_Ioi.mp ht)]
    exact ((h1.sub h2).congr hev.symm).continuousWithinAt
  -- Régimen (i): `0 < α ≤ 1`
  have hreg1 : α ≤ 1 →
      ContinuousOn F (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivWithinAt F (Fp x) (Set.Icc 0 1) x) ∧
      ¬ ∃ L : ℝ, HasDerivWithinAt F L (Set.Ici 0) 0 := fun hα1 => by
    refine ⟨hF_cont, fun x hx => (hF_deriv_pos x hx.1).hasDerivWithinAt, ?_⟩
    rintro ⟨L, hL⟩
    let xk : ℕ → ℝ := fun k => TINT_LEM_00011_rpow (((k : ℝ) + 1 / 2) * π) (-β⁻¹)
    have hxk_pos : ∀ k : ℕ, 0 < xk k := fun k => hrpow_pos _ _ (by positivity)
    have hxk_tend : Tendsto xk atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hxk_pos⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (TINT_LEM_00011_rpow ε (-β) / π)
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hxk_pos k)]
      have harg : TINT_LEM_00011_rpow ε (-β) < ((k : ℝ) + 1 / 2) * π := by
        have h1 : TINT_LEM_00011_rpow ε (-β) < (N : ℝ) * π := (div_lt_iff₀ hπ_pos).mp hN
        have hk_r : (N : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have hlt : TINT_LEM_00011_ln (TINT_LEM_00011_rpow ε (-β)) <
          TINT_LEM_00011_ln (((k : ℝ) + 1 / 2) * π) :=
        hln.2.2.2.2.1 (Set.mem_Ioi.mpr (hrpow_pos ε (-β) hε)) (Set.mem_Ioi.mpr (by positivity)) harg
      dsimp only [xk]
      unfold TINT_LEM_00011_rpow at hlt ⊢
      rw [if_pos hε, hln.2.1] at hlt
      rw [if_pos (by positivity)]
      have hmul : -β⁻¹ * TINT_LEM_00011_ln (((k : ℝ) + 1 / 2) * π) < TINT_LEM_00011_ln ε := by
        have hinv : 0 < β⁻¹ := inv_pos.mpr hβ
        have := mul_lt_mul_of_pos_left hlt hinv
        have hcancel : β⁻¹ * (-β * TINT_LEM_00011_ln ε) = -TINT_LEM_00011_ln ε := by
          field_simp [hβ.ne']
        linarith
      have hexp := TINT_LEM_00011_exp_strictMono_bijective.1 hmul
      rw [hln.1 ε hε] at hexp
      exact hexp
    have hslope : Tendsto (fun k => slope F 0 (xk k)) atTop (𝓝 L) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hL.mono Set.Ioi_subset_Ici_self)
      have hs : (Set.Ioi (0 : ℝ) \ {0}) = Set.Ioi 0 := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro hx; exact hx.ne'
      rw [hs] at h1
      exact h1.comp hxk_tend
    have hslope_eq : ∀ k : ℕ, slope F 0 (xk k) =
        (-1 : ℝ) ^ k * TINT_LEM_00011_rpow (xk k) (α - 1) := fun k => by
      rw [slope_def_field, hF0, sub_zero, sub_zero]
      simp only [F, TINT_EXA_00006_oscFamily, if_pos (hxk_pos k)]
      rw [hrpow_cancel (((k : ℝ) + 1 / 2) * π) β (by positivity) hβ, hsin_k_sign k]
      have h1 := hrp.2.2.2.1 (xk k) (α - 1) 1 (hxk_pos k)
      rw [show α - 1 + 1 = α by ring,
          show TINT_LEM_00011_rpow (xk k) 1 = xk k from by
            unfold TINT_LEM_00011_rpow; rw [if_pos (hxk_pos k), one_mul, hln.1 _ (hxk_pos k)]] at h1
      rw [h1]; field_simp [(hxk_pos k).ne']
    have htend : Tendsto (fun k => (-1 : ℝ) ^ k * TINT_LEM_00011_rpow (xk k) (α - 1)) atTop (𝓝 L) := by
      simpa only [Function.comp_def, hslope_eq] using hslope
    rcases eq_or_lt_of_le hα1 with rfl | hαlt
    · simp only [sub_self] at htend
      have hrp0 : ∀ k, TINT_LEM_00011_rpow (xk k) 0 = 1 := fun k => by
        unfold TINT_LEM_00011_rpow; rw [if_pos (hxk_pos k), zero_mul]; exact hexp0
      simp_rw [hrp0, mul_one] at htend
      have h1 := htend.comp (Filter.tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2 * n) tendsto_id)
      have h2 := htend.comp (Filter.tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2 * n + 1) tendsto_id)
      have he1 : (fun n : ℕ => (-1 : ℝ) ^ (2 * n)) = fun _ => 1 := funext fun n => by
        rw [pow_mul]; norm_num
      have he2 : (fun n : ℕ => (-1 : ℝ) ^ (2 * n + 1)) = fun _ => -1 := funext fun n => by
        rw [pow_succ, pow_mul]; norm_num
      rw [show (fun k => (-1 : ℝ) ^ k) ∘ (fun n => 2 * n) = fun _ => 1 from he1] at h1
      rw [show (fun k => (-1 : ℝ) ^ k) ∘ (fun n => 2 * n + 1) = fun _ => -1 from he2] at h2
      have := tendsto_nhds_unique h1 tendsto_const_nhds
      have := tendsto_nhds_unique h2 tendsto_const_nhds
      linarith
    · -- `0 < α < 1`: módulo no acotado
      have hγ : 0 < (1 - α) / β := div_pos (by linarith) hβ
      obtain ⟨N, hN⟩ := exists_nat_gt (TINT_LEM_00011_rpow (|L| + 2) ((1 - α) / β)⁻¹ / π)
      obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
      let k := max N k₀
      have hclose := hk₀ k (le_max_right N k₀)
      rw [Real.dist_eq] at hclose
      have hlt_L : |(-1 : ℝ) ^ k * TINT_LEM_00011_rpow (xk k) (α - 1)| < |L| + 1 := by
        have := abs_sub_abs_le_abs_sub ((-1 : ℝ) ^ k * TINT_LEM_00011_rpow (xk k) (α - 1)) L
        linarith
      have hmod : |(-1 : ℝ) ^ k * TINT_LEM_00011_rpow (xk k) (α - 1)| =
          TINT_LEM_00011_rpow (((k : ℝ) + 1 / 2) * π) ((1 - α) / β) := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (hrpow_pos _ _ (hxk_pos k))]
        dsimp only [xk]; unfold TINT_LEM_00011_rpow
        simp only [if_pos (by positivity : 0 < ((k : ℝ) + 1 / 2) * π),
          if_pos (TINT_LEM_00011_exp_pos _), hln.2.1]
        congr 1; field_simp [hβ.ne']; ring
      have harg_gt : TINT_LEM_00011_rpow (|L| + 2) ((1 - α) / β)⁻¹ < ((k : ℝ) + 1 / 2) * π := by
        have h1 := (div_lt_iff₀ hπ_pos).mp hN
        have hk_r : (N : ℝ) ≤ k := by exact_mod_cast le_max_left N k₀
        nlinarith
      have hbig : |L| + 2 < TINT_LEM_00011_rpow (((k : ℝ) + 1 / 2) * π) ((1 - α) / β) := by
        have hL2 : 0 < |L| + 2 := by linarith [abs_nonneg L]
        have hlt := hrp.2.2.2.2.2.2.2 ((1 - α) / β) hγ
          (le_of_lt (hrpow_pos _ _ hL2)) (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1 / 2) * π) harg_gt
        have hinv_eq : TINT_LEM_00011_rpow (TINT_LEM_00011_rpow (|L| + 2) ((1 - α) / β)⁻¹) ((1 - α) / β) = |L| + 2 := by
          rw [hrp.2.2.2.2.1 (|L| + 2) ((1 - α) / β)⁻¹ ((1 - α) / β) (le_of_lt hL2)
                (inv_pos.mpr hγ) hγ, inv_mul_cancel₀ hγ.ne']
          unfold TINT_LEM_00011_rpow; rw [if_pos hL2, one_mul, hln.1 _ hL2]
        exact lt_of_eq_of_lt hinv_eq.symm hlt
      linarith
  -- Régimen (ii): `1 < α ≤ β`
  have hreg2 : 1 < α ∧ α ≤ β →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (Fp x) (Set.Icc 0 1) x) ∧
      Fp 0 = 0 ∧
      ¬ TINT_DEF_00011_IsBV zero_lt_one F ∧
      ¬ TINT_DEF_00045_IsACOnIcc 0 1 F ∧
      ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
          (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc 0 1) x)) ∧
      Tendsto (fun ε : ℝ => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
          (Set.Icc ε 1) (ofRealFun Fp)) (𝓝[>] 0) (𝓝 (F 1 - F 0)) := fun ⟨hα1, hαβ⟩ => by
    have hFd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (Fp x) (Set.Icc 0 1) x := fun x hx => by
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · rw [hFp0]; exact hF_deriv0 hα1
      · exact (hF_deriv_pos x hpos).hasDerivWithinAt
    have hnotBV : ¬ TINT_DEF_00011_IsBV zero_lt_one F := by
      rintro ⟨M, hM⟩
      let uk : ℕ → ℝ := fun k => TINT_LEM_00011_rpow (((k : ℝ) + 1 / 2) * π) (-β⁻¹)
      let vk : ℕ → ℝ := fun k => TINT_LEM_00011_rpow ((k : ℝ) * π) (-β⁻¹)
      have huk_pos : ∀ k : ℕ, 1 ≤ k → 0 < uk k := fun k _ => hrpow_pos _ _ (by positivity)
      have hvk_pos : ∀ k : ℕ, 1 ≤ k → 0 < vk k := fun k _ => hrpow_pos _ _ (by positivity)
      have hmono_neg : ∀ r s : ℝ, 0 < r → r < s →
          TINT_LEM_00011_rpow s (-β⁻¹) < TINT_LEM_00011_rpow r (-β⁻¹) := fun r s hr hrs => by
        unfold TINT_LEM_00011_rpow; rw [if_pos (lt_trans hr hrs), if_pos hr]
        apply TINT_LEM_00011_exp_strictMono_bijective.1
        have := hln.2.2.2.2.1 (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (lt_trans hr hrs)) hrs
        nlinarith [inv_pos.mpr hβ]
      have huk_lt_vk : ∀ k : ℕ, 1 ≤ k → uk k < vk k := fun k hk =>
        hmono_neg _ _ (by positivity) (by linarith)
      have hvk_succ_lt_uk : ∀ k : ℕ, 1 ≤ k → vk (k + 1) < uk k := fun k _ =>
        hmono_neg _ _ (by positivity) (by push_cast; linarith)
      have hvk_lt1 : ∀ k : ℕ, 1 ≤ k → vk k < 1 := fun k hk => by
        have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have := hmono_neg 1 ((k : ℝ) * π) zero_lt_one (by nlinarith)
        rwa [hrpow_one_l] at this
      have hjump : ∀ k : ℕ, 1 ≤ k → 1 / (2 * π * (k : ℝ)) ≤ |F (vk k) - F (uk k)| := fun k hk => by
        have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hFvk : F (vk k) = 0 := by
          simp only [F, TINT_EXA_00006_oscFamily, if_pos (hvk_pos k hk)]
          rw [hrpow_cancel ((k : ℝ) * π) β (by positivity) hβ, hsin_k_pi k, mul_zero]
        have hFuk : |F (uk k)| = TINT_LEM_00011_rpow (((k : ℝ) + 1 / 2) * π) (-α / β) := by
          simp only [F, TINT_EXA_00006_oscFamily, if_pos (huk_pos k hk)]
          rw [hrpow_cancel (((k : ℝ) + 1 / 2) * π) β (by positivity) hβ, abs_mul,
              hsin_k_pi_half k, mul_one, abs_of_pos (hrpow_pos _ _ (huk_pos k hk))]
          dsimp only [uk]; unfold TINT_LEM_00011_rpow
          simp only [if_pos (by positivity : 0 < ((k : ℝ) + 1 / 2) * π),
            if_pos (TINT_LEM_00011_exp_pos _), hln.2.1]
          congr 1; field_simp [hβ.ne']
        rw [hFvk, zero_sub, abs_neg, hFuk]
        have h1 : 1 / (2 * π * (k : ℝ)) = TINT_LEM_00011_rpow (2 * π * (k : ℝ)) (-1) := by
          unfold TINT_LEM_00011_rpow; rw [if_pos (by positivity), neg_one_mul, hexp_neg, hln.1 _ (by positivity), one_div]
        rw [h1]
        have h2 : TINT_LEM_00011_rpow (2 * π * (k : ℝ)) (-1) ≤
            TINT_LEM_00011_rpow (2 * π * (k : ℝ)) (-α / β) := by
          unfold TINT_LEM_00011_rpow; simp only [if_pos (by positivity : 0 < 2 * π * (k : ℝ))]
          apply TINT_LEM_00011_exp_strictMono_bijective.1.monotone
          have hln_nn : 0 ≤ TINT_LEM_00011_ln (2 * π * (k : ℝ)) := by
            rw [← hln.2.2.1]
            exact le_of_lt (hln.2.2.2.2.1 (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by nlinarith)) (by nlinarith))
          have hrat : -1 ≤ -α / β := by rw [le_div_iff₀ hβ]; linarith
          nlinarith
        have h3 : TINT_LEM_00011_rpow (2 * π * (k : ℝ)) (-α / β) ≤
            TINT_LEM_00011_rpow (((k : ℝ) + 1 / 2) * π) (-α / β) := by
          unfold TINT_LEM_00011_rpow
          simp only [if_pos (by positivity : 0 < 2 * π * (k : ℝ)),
            if_pos (by positivity : 0 < ((k : ℝ) + 1 / 2) * π)]
          apply TINT_LEM_00011_exp_strictMono_bijective.1.monotone
          have hle_arg : ((k : ℝ) + 1 / 2) * π ≤ 2 * π * (k : ℝ) := by nlinarith
          have hln_le : TINT_LEM_00011_ln (((k : ℝ) + 1 / 2) * π) ≤ TINT_LEM_00011_ln (2 * π * (k : ℝ)) := by
            rcases eq_or_lt_of_le hle_arg with heq | hlt
            · rw [heq]
            · exact le_of_lt (hln.2.2.2.2.1 (Set.mem_Ioi.mpr (by nlinarith)) (Set.mem_Ioi.mpr (by nlinarith)) hlt)
          have hneg : -α / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hβ)
          nlinarith
        exact le_trans h2 h3
      -- Partición `P_m` con `2m + 2` puntos: `0, uk m, vk m, ..., uk 1, vk 1, 1`
      have hharm_bd : ∀ m : ℕ, 1 ≤ m → (1 / (2 * π)) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / k ≤ M := fun m hm => by
        let pts : Fin (2 * m + 2) → ℝ := fun i =>
          if i.val = 0 then 0
          else if i.val = 2 * m + 1 then 1
          else
            let r := i.val - 1
            let k := m - r / 2
            if r % 2 = 0 then uk k else vk k
        have hstrict : StrictMono pts := by
          have hstep : ∀ i : ℕ, (hi : i + 1 < 2 * m + 2) →
              pts ⟨i, by omega⟩ < pts ⟨i + 1, hi⟩ := fun i hi => by
            by_cases h0 : i = 0
            · subst h0
              have hl : pts ⟨0, by omega⟩ = 0 := by simp [pts]
              have hr : pts ⟨1, hi⟩ = uk m := by
                simp only [pts, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * m + 1 by omega,
                  ↓reduceIte, Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.sub_zero]
              rw [hl, hr]; exact huk_pos m hm
            · by_cases hlast : i + 1 = 2 * m + 1
              · have hi_eq : i = 2 * m := by omega
                have hl : pts ⟨i, by omega⟩ = vk 1 := by
                  simp only [pts, hi_eq, show 2 * m ≠ 0 by omega, show 2 * m ≠ 2 * m + 1 by omega,
                    ↓reduceIte]
                  have hd : (2 * m - 1) / 2 = m - 1 := by omega
                  have hmo : (2 * m - 1) % 2 = 1 := by omega
                  rw [hmo, if_neg (by omega), hd, show m - (m - 1) = 1 by omega]
                have hr : pts ⟨i + 1, hi⟩ = 1 := by simp only [pts, hlast, show 2 * m + 1 ≠ 0 by omega, ↓reduceIte]
                rw [hl, hr]; exact hvk_lt1 1 le_rfl
              · have hi_lt : i < 2 * m := by omega
                by_cases heven : (i - 1) % 2 = 0
                · have hl : pts ⟨i, by omega⟩ = uk (m - (i - 1) / 2) := by
                    simp only [pts, h0, show i ≠ 2 * m + 1 by omega, ↓reduceIte, heven]
                  have hr : pts ⟨i + 1, hi⟩ = vk (m - (i - 1) / 2) := by
                    simp only [pts, show i + 1 ≠ 0 by omega, hlast, ↓reduceIte, Nat.add_sub_cancel]
                    have hd : i / 2 = (i - 1) / 2 := by omega
                    have hmo : i % 2 = 1 := by omega
                    rw [hmo, if_neg (by omega), hd]
                  rw [hl, hr]; exact huk_lt_vk (m - (i - 1) / 2) (by omega)
                · have hl : pts ⟨i, by omega⟩ = vk (m - (i - 1) / 2) := by
                    simp only [pts, h0, show i ≠ 2 * m + 1 by omega, ↓reduceIte, heven]
                  have hr : pts ⟨i + 1, hi⟩ = uk (m - ((i - 1) / 2 + 1)) := by
                    simp only [pts, show i + 1 ≠ 0 by omega, hlast, ↓reduceIte, Nat.add_sub_cancel]
                    have hd : i / 2 = (i - 1) / 2 + 1 := by omega
                    have hmo : i % 2 = 0 := by omega
                    rw [hmo, if_pos rfl, hd]
                  rw [hl, hr]
                  rw [show m - (i - 1) / 2 = (m - ((i - 1) / 2 + 1)) + 1 by omega]
                  exact hvk_succ_lt_uk (m - ((i - 1) / 2 + 1)) (by omega)
          intro i j hij
          have hfin : ∀ d : ℕ, ∀ a : ℕ, (ha : a + d + 1 < 2 * m + 2) →
              pts ⟨a, by omega⟩ < pts ⟨a + d + 1, ha⟩ := fun d => by
            induction d with
            | zero => intro a ha; exact hstep a ha
            | succ d ih =>
              intro a ha
              exact lt_trans (ih a (by omega)) (hstep (a + d + 1) ha)
          have hlt := hfin (j.val - i.val - 1) i.val (by omega)
          have h1 : (⟨i.val, by omega⟩ : Fin (2 * m + 2)) = i := Fin.ext rfl
          have hij_lt : i.val < j.val := hij
          have h2 : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin (2 * m + 2)) = j :=
            Fin.ext (by dsimp only; omega)
          rwa [h1, h2] at hlt
        let nodes : Finset ℝ := Finset.univ.image pts
        have hcard_nodes : nodes.card = 2 * m + 2 := by
          rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_fin]
        let P : TINT_DEF_00003_Partition 0 1 zero_lt_one :=
          { nodes := nodes
            left_mem := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [pts]⟩
            right_mem := Finset.mem_image.mpr ⟨⟨2 * m + 1, by omega⟩, Finset.mem_univ _, by simp [pts]⟩
            subset_Icc := fun x hx => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact ⟨by
                rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
                · have : i = ⟨0, by omega⟩ := Fin.ext h0.symm; rw [this]; simp [pts]
                · have := hstrict (show (⟨0, by omega⟩ : Fin (2 * m + 2)) < i from hpos)
                  have h0val : pts ⟨0, by omega⟩ = 0 := by simp [pts]
                  linarith,
                by
                rcases eq_or_lt_of_le (show i.val ≤ 2 * m + 1 by omega) with hl | hlt
                · have : i = ⟨2 * m + 1, by omega⟩ := Fin.ext hl; rw [this]; simp [pts]
                · have := hstrict (show i < (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) from hlt)
                  have h1val : pts ⟨2 * m + 1, by omega⟩ = 1 := by simp [pts]
                  linarith⟩ }
        have hPn : P.n = 2 * m + 1 := by
          unfold TINT_DEF_00003_Partition.n; change nodes.card - 1 = 2 * m + 1; rw [hcard_nodes]; omega
        have hpts_eq : ∀ i : Fin (2 * m + 2), P.pts ⟨i.val, by omega⟩ = pts i := by
          have hcard_eq : P.nodes.card = 2 * m + 2 := hcard_nodes
          have hmem_pts : ∀ i : Fin (2 * m + 2), pts i ∈ P.nodes :=
            fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have heq_f : (fun j : Fin (P.n + 1) => P.pts j) = fun j => pts ⟨j.val, by omega⟩ := by
            have h1 : (fun j : Fin (P.n + 1) => pts ⟨j.val, by omega⟩) =
                DFunLike.coe (P.nodes.orderEmbOfFin P.card_eq) :=
              Finset.orderEmbOfFin_unique P.card_eq
                (fun j => hmem_pts ⟨j.val, by omega⟩)
                (fun a b hab => hstrict (by exact hab))
            exact h1.symm
          intro i
          exact congrFun heq_f ⟨i.val, by omega⟩
        have hV_ge : ∑ k ∈ Finset.Icc 1 m, |F (vk k) - F (uk k)| ≤ TINT_DEF_00011_partitionVar F P := by
          unfold TINT_DEF_00011_partitionVar
          let g : Fin P.n → ℝ := fun j => |F (P.rightPt j) - F (P.leftPt j)|
          let S : Finset (Fin P.n) := (Finset.Icc 1 m).attach.image
            (fun k => (⟨2 * (m - k.val) + 1, by have := Finset.mem_Icc.mp k.property; omega⟩ : Fin P.n))
          calc ∑ k ∈ Finset.Icc 1 m, |F (vk k) - F (uk k)|
              = ∑ k ∈ (Finset.Icc 1 m).attach,
                  g ⟨2 * (m - k.val) + 1, by have := Finset.mem_Icc.mp k.property; omega⟩ := by
                rw [← Finset.sum_attach (Finset.Icc 1 m)]
                refine Finset.sum_congr rfl fun k _ => ?_
                have ⟨hk1, hkm⟩ := Finset.mem_Icc.mp k.property
                dsimp only [g, TINT_DEF_00003_Partition.leftPt, TINT_DEF_00003_Partition.rightPt]
                have h1 : P.pts (⟨2 * (m - k.val) + 1, by omega⟩ : Fin P.n).castSucc = uk k.val := by
                  have := hpts_eq ⟨2 * (m - k.val) + 1, by omega⟩
                  rw [show (⟨2 * (m - k.val) + 1, by omega⟩ : Fin P.n).castSucc = ⟨2 * (m - k.val) + 1, by omega⟩ from rfl, this]
                  simp only [pts, show 2 * (m - k.val) + 1 ≠ 0 by omega,
                    show 2 * (m - k.val) + 1 ≠ 2 * m + 1 by omega, ↓reduceIte,
                    Nat.add_sub_cancel, Nat.mul_div_right _ (by omega : 0 < 2),
                    Nat.mul_mod_right]
                  congr 1; omega
                have h2 : P.pts (⟨2 * (m - k.val) + 1, by omega⟩ : Fin P.n).succ = vk k.val := by
                  have := hpts_eq ⟨2 * (m - k.val) + 2, by omega⟩
                  rw [show (⟨2 * (m - k.val) + 1, by omega⟩ : Fin P.n).succ = ⟨2 * (m - k.val) + 2, by omega⟩ from rfl, this]
                  simp only [pts, show 2 * (m - k.val) + 2 ≠ 0 by omega,
                    show 2 * (m - k.val) + 2 ≠ 2 * m + 1 by omega, ↓reduceIte,
                    show 2 * (m - k.val) + 2 - 1 = 2 * (m - k.val) + 1 by omega,
                    show (2 * (m - k.val) + 1) / 2 = m - k.val by omega,
                    show (2 * (m - k.val) + 1) % 2 = 1 by omega,
                    show (1 : ℕ) ≠ 0 by omega]
                  congr 1; omega
                rw [h1, h2]
            _ = ∑ j ∈ S, g j := by
                symm
                refine Finset.sum_image fun k₁ _ k₂ _ he => Subtype.ext ?_
                have hval : 2 * (m - k₁.val) + 1 = 2 * (m - k₂.val) + 1 := congrArg Fin.val he
                have hk1 := Finset.mem_Icc.mp k₁.property
                have hk2 := Finset.mem_Icc.mp k₂.property
                omega
            _ ≤ ∑ j : Fin P.n, g j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
        calc (1 / (2 * π)) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / k
            = ∑ k ∈ Finset.Icc 1 m, 1 / (2 * π * (k : ℝ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ ≤ ∑ k ∈ Finset.Icc 1 m, |F (vk k) - F (uk k)| :=
              Finset.sum_le_sum fun k hk => hjump k (Finset.mem_Icc.mp hk).1
          _ ≤ TINT_DEF_00011_partitionVar F P := hV_ge
          _ ≤ M := hM ⟨P, rfl⟩
      have hdyad : ∀ d : ℕ, (d : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ d), (1 : ℝ) / (k : ℝ) := fun d => by
        induction d with
        | zero => simp
        | succ d ih =>
          have hstep : (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ), (1 : ℝ) / (k : ℝ) := by
            have hcard : (Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ)).card = 2 ^ d := by
              rw [Nat.card_Icc, pow_succ]; omega
            have hterm : ∀ k ∈ Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ),
                (1 : ℝ) / (2 ^ (d + 1) : ℕ) ≤ (1 : ℝ) / (k : ℝ) := fun k hk => by
              have hle : k ≤ 2 ^ (d + 1) := (Finset.mem_Icc.mp hk).2
              have hkp : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) (Finset.mem_Icc.mp hk).1
              exact one_div_le_one_div_of_le (by exact_mod_cast hkp) (by exact_mod_cast hle)
            calc (1 : ℝ) / 2
                = (2 ^ d : ℕ) * ((1 : ℝ) / (2 ^ (d + 1) : ℕ)) := by
                  push_cast; rw [pow_succ]; field_simp
              _ = ∑ _k ∈ Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ), (1 : ℝ) / (2 ^ (d + 1) : ℕ) := by
                  rw [Finset.sum_const, hcard, nsmul_eq_mul]
              _ ≤ ∑ k ∈ Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ), (1 : ℝ) / (k : ℝ) :=
                  Finset.sum_le_sum hterm
          have hdisj_d : Disjoint (Finset.Icc (1 : ℕ) (2 ^ d)) (Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ)) :=
            Finset.disjoint_left.mpr fun k hk1 hk2 => by
              have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega
          have hunion_d : Finset.Icc (1 : ℕ) (2 ^ d) ∪ Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ) =
              Finset.Icc (1 : ℕ) (2 ^ (d + 1)) := by
            ext k; simp only [Finset.mem_union, Finset.mem_Icc]; rw [pow_succ]; omega
          rw [← hunion_d, Finset.sum_union hdisj_d]; push_cast; linarith
      obtain ⟨d, hd⟩ := exists_nat_gt (2 * max 0 (2 * π * M))
      have hb := hharm_bd (2 ^ d) Nat.one_le_two_pow
      have hmul : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ d), (1 : ℝ) / (k : ℝ) ≤ 2 * π * M := by
        have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * π)
        have hinv : (2 * π) * (1 / (2 * π)) = 1 := by field_simp [hπ_pos.ne']
        rw [← mul_assoc, hinv, one_mul] at this; exact this
      linarith [hdyad d, le_max_right 0 (2 * π * M)]
    have heq_thm := TINT_THM_00065_everywhere_deriv_equiv zero_lt_one F Fp hFd
    have hnotAC : ¬ TINT_DEF_00045_IsACOnIcc 0 1 F := fun h => hnotBV (heq_thm.2.1.mpr h)
    have hnotL1 : ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc 0 1) x)) :=
      fun h => hnotBV (heq_thm.1.mp h)
    -- Límite impropio vía TFC II de Riemann + continuidad de `F` en `0`
    have hlim : Tendsto (fun ε : ℝ => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
        (Set.Icc ε 1) (ofRealFun Fp)) (𝓝[>] 0) (𝓝 (F 1 - F 0)) := by
      have hev : (fun ε : ℝ => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
          (Set.Icc ε 1) (ofRealFun Fp)) =ᶠ[𝓝[>] 0] fun ε => F 1 - F ε := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        have hc : ContinuousOn Fp (Set.Icc ε 1) := hFp_cont.mono (fun t ht => ⟨lt_of_lt_of_le hε.1 ht.1, ht.2⟩)
        have hr := (TINT_THM_00008_continuous_integrable hε.2 hc).1
        have hcomp := (TINT_THM_00032_riemann_subset_lebesgue hε.2 hr).2.2
        have hftc := TINT_THM_00010_ftc2 hr (hF_cont.mono (fun t ht => ⟨le_trans (le_of_lt hε.1) ht.1, ht.2⟩))
          (fun t ht => hF_deriv_pos t (lt_trans hε.1 ht.1))
        have heq_int : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε 1) (ofRealFun Fp) =
            l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε 1) Fp := rfl
        rw [heq_int, hcomp, hftc]; rfl
      refine Filter.Tendsto.congr' hev.symm ?_
      have hc0 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
        (hF_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self))
      exact tendsto_const_nhds.sub hc0
    exact ⟨hFd, hFp0, hnotBV, hnotAC, hnotL1, hlim⟩
  -- Régimen (iii): `max 1 β < α`
  have hreg3 : max 1 β < α →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (Fp x) (Set.Icc 0 1) x) ∧
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
          (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc 0 1) x)) ∧
      TINT_DEF_00045_IsACOnIcc 0 1 F ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        F x = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
          (Set.Icc 0 x) (ofRealFun Fp) := fun hmax => by
    have hα1 : 1 < α := lt_of_le_of_lt (le_max_left 1 β) hmax
    have hαβ : β < α := lt_of_le_of_lt (le_max_right 1 β) hmax
    have hγ : 0 < α - β := by linarith
    have hFd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (Fp x) (Set.Icc 0 1) x := fun x hx => by
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · rw [hFp0]; exact hF_deriv0 hα1
      · exact (hF_deriv_pos x hpos).hasDerivWithinAt
    -- Integral `∫_{(0, 1]} x^{p-1} dλ₁ ≤ 1 / p` para todo `p > 0` vía MCT
    have hpow_int : ∀ p : ℝ, 0 < p →
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioc 0 1)
          (fun x => ofReal (TINT_LEM_00011_rpow x (p - 1))) ≤ ofReal (1 / p) := fun p hp => by
      let gn : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun n x =>
        nnMulIndicator (Set.Icc (1 / ((n : ℝ) + 2)) 1)
          (fun t => ofReal (TINT_LEM_00011_rpow t (p - 1))) x
      have hgn_meas : ∀ n : ℕ, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (gn n) := fun n => by
        have hc : ContinuousOn (fun t => TINT_LEM_00011_rpow t (p - 1)) (Set.Icc (1 / ((n : ℝ) + 2)) 1) :=
          fun t ht => (hrp.2.2.2.2.2.1 t (p - 1) (lt_of_lt_of_le (by positivity) ht.1)).continuousAt.continuousWithinAt
        have hm := realMeasurable_continuousOn_Icc hc
        intro r; have := hm r
        convert this using 1; ext x; by_cases hx : x ∈ Set.Icc (1 / ((n : ℝ) + 2)) 1
        · have hp' : 0 ≤ TINT_LEM_00011_rpow x (p - 1) :=
            le_of_lt (hrpow_pos x (p - 1) (lt_of_lt_of_le (by positivity) hx.1))
          change TINT_DEF_00015_ExtReal.finite r < (gn n x).toExtReal ↔
            r < if x ∈ Set.Icc (1 / ((n : ℝ) + 2)) 1 then TINT_LEM_00011_rpow x (p - 1) else 0
          dsimp only [gn]; rw [nnMulIndicator_pos hx, ofReal_of_nonneg hp', if_pos hx]; rfl
        · change TINT_DEF_00015_ExtReal.finite r < (gn n x).toExtReal ↔
            r < if x ∈ Set.Icc (1 / ((n : ℝ) + 2)) 1 then TINT_LEM_00011_rpow x (p - 1) else 0
          dsimp only [gn]; rw [nnMulIndicator_neg hx, if_neg hx]; rfl
      have hgn_mono : ∀ n x, gn n x ≤ gn (n + 1) x := fun n x => by
        dsimp only [gn]
        by_cases hx : x ∈ Set.Icc (1 / ((n : ℝ) + 2)) 1
        · have hx' : x ∈ Set.Icc (1 / (((n + 1 : ℕ) : ℝ) + 2)) 1 :=
            ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) hx.1, hx.2⟩
          rw [nnMulIndicator_pos hx, nnMulIndicator_pos hx']
        · rw [nnMulIndicator_neg hx]; exact zero_le _
      have hsup_eq : ∀ x, nnMulIndicator (Set.Ioc 0 1)
          (fun t => ofReal (TINT_LEM_00011_rpow t (p - 1))) x =
          TINT_PRO_00023_nnSup (Set.range fun n => gn n x) := fun x => by
        by_cases hx : x ∈ Set.Ioc 0 1
        · rw [nnMulIndicator_pos hx]
          refine le_antisymm ?_ (nnSup_le (by
            rintro _ ⟨n, rfl⟩; dsimp only [gn]
            by_cases hn : x ∈ Set.Icc (1 / ((n : ℝ) + 2)) 1
            · rw [nnMulIndicator_pos hn]
            · rw [nnMulIndicator_neg hn]; exact zero_le _))
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
          have hmem : x ∈ Set.Icc (1 / ((N : ℝ) + 2)) 1 :=
            ⟨(div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)).mpr (by
                have := (div_lt_iff₀ hx.1).mp hN; nlinarith [hx.1]), hx.2⟩
          exact le_trans (by dsimp only [gn]; rw [nnMulIndicator_pos hmem]) (le_nnSup ⟨N, rfl⟩)
        · rw [nnMulIndicator_neg hx]
          symm; refine le_antisymm (nnSup_le (by
            rintro _ ⟨n, rfl⟩; have hn : x ∉ Set.Icc (1 / ((n : ℝ) + 2)) 1 :=
              fun h => hx ⟨lt_of_lt_of_le (by positivity) h.1, h.2⟩
            dsimp only [gn]; rw [nnMulIndicator_neg hn])) (zero_le _)
      have hmct := TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D
        gn hgn_meas hgn_mono
      have hterm : ∀ n : ℕ, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n) ≤
          ofReal (1 / p) := fun n => by
        let an : ℝ := 1 / ((n : ℝ) + 2)
        have han_pos : 0 < an := by dsimp [an]; positivity
        have han_lt1 : an < 1 := by dsimp [an]; rw [div_lt_one (by positivity)]; linarith
        have hc : ContinuousOn (fun t => TINT_LEM_00011_rpow t (p - 1)) (Set.Icc an 1) :=
          fun t ht => (hrp.2.2.2.2.2.1 t (p - 1) (lt_of_lt_of_le han_pos ht.1)).continuousAt.continuousWithinAt
        have hr := (TINT_THM_00008_continuous_integrable han_lt1 hc).1
        have hcomp := (TINT_THM_00032_riemann_subset_lebesgue han_lt1 hr).2.2
        have hftc := TINT_THM_00010_ftc2 hr
          (fun t ht => ((hrp.2.2.2.2.2.1 t p (lt_of_lt_of_le han_pos ht.1)).div_const p).continuousAt.continuousWithinAt)
          (fun t ht => by
            have := (hrp.2.2.2.2.2.1 t p (lt_trans han_pos ht.1)).div_const p
            exact this.congr_deriv (by field_simp [hp.ne']))
        have hL1_val : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc an 1)
            (fun t => TINT_LEM_00011_rpow t (p - 1)) = (1 - TINT_LEM_00011_rpow an p) / p := by
          rw [hcomp, hftc]
          change TINT_LEM_00011_rpow 1 p / p - TINT_LEM_00011_rpow an p / p = _
          rw [hrpow_one_l]; ring
        have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun t => extNegPart (TINT_CNV_00002_mulMeasure
              (ofRealFun (fun s => TINT_LEM_00011_rpow s (p - 1)) t) (extIndicator (Set.Icc an 1) t))) = 0 := by
          have hz : (fun t => extNegPart (TINT_CNV_00002_mulMeasure
              (ofRealFun (fun s => TINT_LEM_00011_rpow s (p - 1)) t) (extIndicator (Set.Icc an 1) t))) =
              fun _ => 0 := by
            ext t; by_cases ht : t ∈ Set.Icc an 1
            · have hp' : 0 ≤ TINT_LEM_00011_rpow t (p - 1) :=
                le_of_lt (hrpow_pos t (p - 1) (lt_of_lt_of_le han_pos ht.1))
              rw [extNegPart_mulIndicator_pos ht]
              exact ext_finite (max_eq_right (by linarith))
            · exact extNegPart_mulIndicator_neg ht
          rw [hz]; exact nnIntegral_zero_1D
        have hpos_eq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n) =
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun t => extPosPart (TINT_CNV_00002_mulMeasure
                (ofRealFun (fun s => TINT_LEM_00011_rpow s (p - 1)) t) (extIndicator (Set.Icc an 1) t))) := by
          congr 1; ext t; by_cases ht : t ∈ Set.Icc an 1
          · have hp' : 0 ≤ TINT_LEM_00011_rpow t (p - 1) :=
              le_of_lt (hrpow_pos t (p - 1) (lt_of_lt_of_le han_pos ht.1))
            dsimp only [gn]; rw [nnMulIndicator_pos ht, extPosPart_mulIndicator_pos ht, ofReal_of_nonneg hp']
            exact ext_finite (max_eq_left hp').symm
          · dsimp only [gn]; rw [nnMulIndicator_neg ht, extPosPart_mulIndicator_neg ht]
        have hfin_gn : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n) < posInf := by
          have hL1 := (TINT_THM_00032_riemann_subset_lebesgue han_lt1 hr).2.1
          rw [hpos_eq]; convert hL1.2.1 using 2; ext t
          by_cases ht : t ∈ Set.Icc an 1
          · rw [extPosPart_mulIndicator_pos ht]
            simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos ht, mul_one]
          · rw [extPosPart_mulIndicator_neg ht]
            simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg ht, mul_zero, extPosPart_finite_zero]
        have htoR : (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n)).toReal =
            (1 - TINT_LEM_00011_rpow an p) / p := by
          rw [← hL1_val]; unfold l1IntegralOnR TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
          rw [← hpos_eq, hneg0, (show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl), sub_zero]
        cases hgnv : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n) with
        | posInf => rw [hgnv] at hfin_gn; exact (lt_irrefl _ hfin_gn).elim
        | finite v hv =>
          rw [hgnv, toReal_finite] at htoR
          rw [ofReal_of_nonneg (by positivity)]
          change v ≤ 1 / p; rw [htoR]
          have : 0 < TINT_LEM_00011_rpow an p := hrpow_pos an p han_pos
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hp)
      change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (nnMulIndicator (Set.Ioc 0 1) (fun t => ofReal (TINT_LEM_00011_rpow t (p - 1)))) ≤ ofReal (1 / p)
      rw [funext hsup_eq]
      exact le_of_eq_of_le hmct.2 (nnSup_le (by rintro _ ⟨n, rfl⟩; exact hterm n))
    -- Medibilidad y cota `L¹` de `Fp` en `[0, 1]`
    have hFp_meas : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc 0 1) x)) := by
      have hm := realMeasurable_continuousOn_Ioc hFp_cont
      intro r; convert hm r using 1; ext x
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
        change TINT_DEF_00015_ExtReal.finite r < TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc 0 1) x) ↔
          r < if x ∈ Set.Ioc (0 : ℝ) 1 then Fp x else 0
        rw [mulMeasure_indicator_pos hxI, if_pos hx]; rfl
      · by_cases hx0 : x = 0
        · subst hx0
          change TINT_DEF_00015_ExtReal.finite r < TINT_CNV_00002_mulMeasure (ofRealFun Fp 0) (extIndicator (Set.Icc 0 1) 0) ↔
            r < if (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 then Fp 0 else 0
          rw [mulMeasure_indicator_pos (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩), if_neg hx]
          change TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite (Fp 0) ↔ r < 0
          rw [hFp0]; rfl
        · have hxI : x ∉ Set.Icc (0 : ℝ) 1 := fun h => hx ⟨lt_of_le_of_ne h.1 (Ne.symm hx0), h.2⟩
          change TINT_DEF_00015_ExtReal.finite r < TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc 0 1) x) ↔
            r < if x ∈ Set.Ioc (0 : ℝ) 1 then Fp x else 0
          rw [mulMeasure_indicator_neg hxI, if_neg hx]; rfl
    have hL1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc 0 1) x)) := by
      refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨hFp_meas, ?_⟩
      have hm_a : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
          (fun x => nnMulIndicator (Set.Ioc 0 1)
            (fun t => ofReal (TINT_LEM_00011_rpow t (α - 1))) x) := by
        have hc : ContinuousOn (fun t => TINT_LEM_00011_rpow t (α - 1)) (Set.Ioc 0 1) :=
          fun t ht => (hrp.2.2.2.2.2.1 t (α - 1) ht.1).continuousAt.continuousWithinAt
        intro r; have := realMeasurable_continuousOn_Ioc hc r
        convert this using 1; ext x; by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
        · have hp' : 0 ≤ TINT_LEM_00011_rpow x (α - 1) := le_of_lt (hrpow_pos x (α - 1) hx.1)
          change TINT_DEF_00015_ExtReal.finite r < (nnMulIndicator (Set.Ioc 0 1) (fun t => ofReal (TINT_LEM_00011_rpow t (α - 1))) x).toExtReal ↔
            r < if x ∈ Set.Ioc (0 : ℝ) 1 then TINT_LEM_00011_rpow x (α - 1) else 0
          rw [nnMulIndicator_pos hx, ofReal_of_nonneg hp', if_pos hx]; rfl
        · change TINT_DEF_00015_ExtReal.finite r < (nnMulIndicator (Set.Ioc 0 1) (fun t => ofReal (TINT_LEM_00011_rpow t (α - 1))) x).toExtReal ↔
            r < if x ∈ Set.Ioc (0 : ℝ) 1 then TINT_LEM_00011_rpow x (α - 1) else 0
          rw [nnMulIndicator_neg hx, if_neg hx]; rfl
      have hm_g : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
          (fun x => nnMulIndicator (Set.Ioc 0 1)
            (fun t => ofReal (TINT_LEM_00011_rpow t (α - β - 1))) x) := by
        have hc : ContinuousOn (fun t => TINT_LEM_00011_rpow t (α - β - 1)) (Set.Ioc 0 1) :=
          fun t ht => (hrp.2.2.2.2.2.1 t (α - β - 1) ht.1).continuousAt.continuousWithinAt
        intro r; have := realMeasurable_continuousOn_Ioc hc r
        convert this using 1; ext x; by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
        · have hp' : 0 ≤ TINT_LEM_00011_rpow x (α - β - 1) := le_of_lt (hrpow_pos x (α - β - 1) hx.1)
          change TINT_DEF_00015_ExtReal.finite r < (nnMulIndicator (Set.Ioc 0 1) (fun t => ofReal (TINT_LEM_00011_rpow t (α - β - 1))) x).toExtReal ↔
            r < if x ∈ Set.Ioc (0 : ℝ) 1 then TINT_LEM_00011_rpow x (α - β - 1) else 0
          rw [nnMulIndicator_pos hx, ofReal_of_nonneg hp', if_pos hx]; rfl
        · change TINT_DEF_00015_ExtReal.finite r < (nnMulIndicator (Set.Ioc 0 1) (fun t => ofReal (TINT_LEM_00011_rpow t (α - β - 1))) x).toExtReal ↔
            r < if x ∈ Set.Ioc (0 : ℝ) 1 then TINT_LEM_00011_rpow x (α - β - 1) else 0
          rw [nnMulIndicator_neg hx, if_neg hx]; rfl
      have hdom : ∀ x : ℝ,
          extAbs (TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc 0 1) x)) ≤
          ofReal α * nnMulIndicator (Set.Ioc 0 1) (fun t => ofReal (TINT_LEM_00011_rpow t (α - 1))) x +
          ofReal β * nnMulIndicator (Set.Ioc 0 1) (fun t => ofReal (TINT_LEM_00011_rpow t (α - β - 1))) x :=
        fun x => by
          by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
          · have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
            rw [extAbs_mulIndicator_pos hxI, nnMulIndicator_pos hx, nnMulIndicator_pos hx]
            simp only [ofRealFun, Chapter6.DominatedConvergence.extAbs_finite,
              Fp, TINT_EXA_00006_oscFamilyDeriv, if_pos hx.1]
            have hp1 := hrpow_pos x (α - 1) hx.1
            have hp2 := hrpow_pos x (α - β - 1) hx.1
            rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (le_of_lt hα),
                ofReal_of_nonneg (le_of_lt hp1), ofReal_of_nonneg (le_of_lt hβ),
                ofReal_of_nonneg (le_of_lt hp2)]
            change |_ - _| ≤ α * TINT_LEM_00011_rpow x (α - 1) + β * TINT_LEM_00011_rpow x (α - β - 1)
            calc |_ - _| ≤ |α * TINT_LEM_00011_rpow x (α - 1) * TINT_DEF_00013_sin _| +
                    |β * TINT_LEM_00011_rpow x (α - β - 1) * TINT_DEF_00013_cos _| := abs_sub _ _
              _ ≤ α * TINT_LEM_00011_rpow x (α - 1) * 1 + β * TINT_LEM_00011_rpow x (α - β - 1) * 1 := by
                    apply add_le_add
                    · rw [abs_mul, abs_of_pos (mul_pos hα hp1)]
                      exact mul_le_mul_of_nonneg_left (TINT_PRO_00021_pythagorean _).2.1 (by positivity)
                    · rw [abs_mul, abs_of_pos (mul_pos hβ hp2)]
                      exact mul_le_mul_of_nonneg_left (TINT_PRO_00021_pythagorean _).2.2 (by positivity)
              _ = _ := by ring
          · by_cases hx0 : x = 0
            · subst hx0
              rw [extAbs_mulIndicator_pos (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩),
                  nnMulIndicator_neg hx, nnMulIndicator_neg hx]
              change extAbs (TINT_DEF_00015_ExtReal.finite (Fp 0)) ≤ _
              rw [hFp0, Chapter6.DominatedConvergence.extAbs_finite, abs_zero, ofReal_of_nonneg le_rfl]
              exact zero_le _
            · have hxI : x ∉ Set.Icc (0 : ℝ) 1 := fun h => hx ⟨lt_of_le_of_ne h.1 (Ne.symm hx0), h.2⟩
              rw [extAbs_mulIndicator_neg hxI, nnMulIndicator_neg hx, nnMulIndicator_neg hx]
              exact zero_le _
      have hle := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hdom
      have hlin := TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D hm_a hm_g
      rw [hlin.2 α β (le_of_lt hα) (le_of_lt hβ)] at hle
      have h1 := mul_le_mul' (le_refl (ofReal α)) (hpow_int α hα)
      have h2 := mul_le_mul' (le_refl (ofReal β)) (hpow_int (α - β) hγ)
      refine lt_of_le_of_lt hle (lt_of_le_of_lt (add_le_add' h1 h2) ?_)
      rw [ofReal_of_nonneg (le_of_lt hα), ofReal_of_nonneg (by positivity),
          ofReal_of_nonneg (le_of_lt hβ), ofReal_of_nonneg (by positivity)]
      exact add_lt_posInf (finite_lt_posInf _ _) (finite_lt_posInf _ _)
    have heq_thm := TINT_THM_00065_everywhere_deriv_equiv zero_lt_one F Fp hFd
    have hAC : TINT_DEF_00045_IsACOnIcc 0 1 F :=
      heq_thm.2.1.mp (heq_thm.1.mp hL1)
    exact ⟨hFd, hL1, hAC, fun x hx => by linarith [heq_thm.2.2 hAC x hx, hF0]⟩
  exact ⟨hreg1, hreg2, hreg3⟩

end TratadoIntegracion.Chapter12.AbsoluteObstruction