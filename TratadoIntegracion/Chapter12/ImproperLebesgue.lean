/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TratadoIntegracion.Chapter12.AbsoluteObstruction

/-!
# Capítulo 12 (§§12.3.1–12.3.5) — Integrales impropias de Lebesgue y conjunto `S(f)`

Formalización fiel (`TINT-LEAN-0013`, Fase 1/2) de:
- `TINT-DEF-00050` (§12.3.1): integrales impropias de Lebesgue en `a⁺`, `b⁻` y `[a, +∞)`, y
  convergencia absoluta frente a condicional.
- `TINT-PRO-00056` (§12.3.2): consistencia con `ℒ¹`, equivalencia para funciones no negativas,
  linealidad y criterio de Cauchy.
- `TINT-CEX-00034` (§12.3.3): convergencia condicional de la integral de Dirichlet en `[0, +∞)` y
  de la escalera armónica alternada en `[0, 1]` con valor exacto `1 - ln 2`.
- `TINT-DEF-00051` (§12.3.4): puntos de integrabilidad local y conjunto `S(f)`.
- `TINT-PRO-00057` (§12.3.5): compacidad de `S(f)`, integrabilidad sobre compactos disjuntos de
  `S(f)` y caracterización `S(f) = ∅ ↔ f ∈ ℒ¹([a, b])`.

Aislamiento fundacional (`DQA-18`): 100 % libre de `AC` pleno y de `DC`; solo `none` y `AC_omega`.
-/

noncomputable section

open scoped Topology symmDiff
open Filter

namespace TratadoIntegracion.Chapter12.ImproperLebesgue

open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.FTC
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
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
open TratadoIntegracion.Chapter10.LebesgueFTC
open TratadoIntegracion.Chapter12.AbsoluteObstruction

/-! ### `TINT-DEF-00050` (§12.3.1) — Integrales impropias de Lebesgue -/

/-- `TINT-DEF-00050` (Parte 1a): Integral impropia convergente en `a⁺` sobre `[a, b]`. -/
def TINT_DEF_00050_HasImproperLeft {a b : ℝ} (f : ℝ → ℝ) (L : ℝ) : Prop :=
  a < b ∧
  (∀ ε ∈ Set.Ioc a b,
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc ε b) x))) ∧
  Tendsto (fun ε : ℝ =>
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε b) (ofRealFun f))
    (𝓝[>] a) (𝓝 L)

/-- `TINT-DEF-00050` (Parte 1b): Integral impropia convergente en `b⁻` sobre `[a, b]`. -/
def TINT_DEF_00050_HasImproperRight {a b : ℝ} (f : ℝ → ℝ) (L : ℝ) : Prop :=
  a < b ∧
  (∀ η ∈ Set.Ico a b,
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a η) x))) ∧
  Tendsto (fun η : ℝ =>
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a η) (ofRealFun f))
    (𝓝[<] b) (𝓝 L)

/-- `TINT-DEF-00050` (Parte 2): Integral impropia convergente en `[a, +∞)`. -/
def TINT_DEF_00050_HasImproperInf {a : ℝ} (f : ℝ → ℝ) (L : ℝ) : Prop :=
  (∀ R : ℝ, a < R →
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a R) x))) ∧
  Tendsto (fun R : ℝ =>
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a R) (ofRealFun f))
    atTop (𝓝 L)

/-- `TINT-DEF-00050` (Parte 3a): Convergencia absoluta en `a⁺`. -/
def TINT_DEF_00050_IsAbsConvLeft {a b : ℝ} (f : ℝ → ℝ) : Prop :=
  (∃ L : ℝ, TINT_DEF_00050_HasImproperLeft (a := a) (b := b) f L) ∧
  TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
    (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x))

/-- `TINT-DEF-00050` (Parte 3b): Convergencia condicional en `a⁺`. -/
def TINT_DEF_00050_IsCondConvLeft {a b : ℝ} (f : ℝ → ℝ) : Prop :=
  (∃ L : ℝ, TINT_DEF_00050_HasImproperLeft (a := a) (b := b) f L) ∧
  ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
    (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x))

/-- `TINT-DEF-00050` (Parte 3c): Convergencia absoluta en `[a, +∞)`. -/
def TINT_DEF_00050_IsAbsConvInf {a : ℝ} (f : ℝ → ℝ) : Prop :=
  (∃ L : ℝ, TINT_DEF_00050_HasImproperInf (a := a) f L) ∧
  TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
    (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Ici a) x))

/-- `TINT-DEF-00050` (Parte 3d): Convergencia condicional en `[a, +∞)`. -/
def TINT_DEF_00050_IsCondConvInf {a : ℝ} (f : ℝ → ℝ) : Prop :=
  (∃ L : ℝ, TINT_DEF_00050_HasImproperInf (a := a) f L) ∧
  ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
    (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Ici a) x))

/-! ### Auxiliares locales para `ℒ¹` -/

private local instance : AddLeftMono TINT_DEF_00015_NNExtReal :=
  ⟨fun _ _ _ h => add_le_add' le_rfl h⟩

private local instance : AddRightMono TINT_DEF_00015_NNExtReal :=
  ⟨fun _ _ _ h => add_le_add' h le_rfl⟩

private lemma extSeries_eq_finset_sum_of_vanish {a : ℕ → TINT_DEF_00015_NNExtReal} {m : ℕ}
    (hvan : ∀ k : ℕ, m ≤ k → a k = 0) :
    TINT_DEF_00016_extSeries a = ∑ k ∈ Finset.range m, a k := by
  have hps : ∀ N : ℕ, m ≤ N + 1 → TINT_DEF_00016_partialSum a N = ∑ k ∈ Finset.range m, a k := by
    intro N hN; unfold TINT_DEF_00016_partialSum
    symm
    exact Finset.sum_subset (Finset.range_mono hN) fun k hk1 hk2 =>
      hvan k (by have := Finset.mem_range.mp hk1; have := Finset.mem_range.not.mp hk2; omega)
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_; rintro _ ⟨N, rfl⟩
    by_cases hN : m ≤ N + 1
    · exact le_of_eq (hps N hN)
    · unfold TINT_DEF_00016_partialSum
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => zero_le _)
  · cases m with
    | zero => simp
    | succ m =>
      exact le_of_eq_of_le (hps m le_rfl).symm (le_nnSup ⟨m, rfl⟩)

private lemma not_summable_harmonic_local :
    ¬ ∃ B : ℝ, ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (k : ℝ) ≤ B := by
  rintro ⟨B, hB⟩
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
  obtain ⟨d, hd⟩ := exists_nat_gt (2 * max 0 B)
  have hle := le_trans (hdyad d) (hB (2 ^ d) Nat.one_le_two_pow)
  linarith [le_max_right 0 B]

private lemma l1IntegralOn_empty_eq_zero (f : ℝ → TINT_DEF_00015_ExtReal) :
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D ∅ f = 0 := by
  unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
  have hz : (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator ∅ x)) =
      fun _ => TINT_DEF_00015_ExtReal.finite 0 := by
    ext x; exact mulMeasure_indicator_neg (Set.notMem_empty x)
  rw [hz]
  have hp0 : (fun _ : ℝ => extPosPart (TINT_DEF_00015_ExtReal.finite 0)) = fun _ => 0 :=
    funext fun _ => extPosPart_finite_zero
  have hn0 : (fun _ : ℝ => extNegPart (TINT_DEF_00015_ExtReal.finite 0)) = fun _ => 0 :=
    funext fun _ => extNegPart_finite_zero
  rw [hp0, hn0, nnIntegral_zero_1D, sub_self]

private lemma l1Integrable_restrict_meas {A B : Set ℝ}
    (hAm : A ∈ TINT_DEF_00022_lebesgueSigma1D.sets) (hAB : A ⊆ B)
    {f : ℝ → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator B t))) :
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator A t)) := by
  have heq : (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator A t)) =
      fun t => TINT_CNV_00002_mulMeasure
        (TINT_CNV_00002_mulMeasure (f t) (extIndicator B t))
        (extIndicator A t) := by
    ext t; by_cases h : t ∈ A
    · rw [mulMeasure_indicator_pos h, mulMeasure_indicator_pos h, mulMeasure_indicator_pos (hAB h)]
    · rw [mulMeasure_indicator_neg h, mulMeasure_indicator_neg h]
  rw [heq]
  refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨?_, ?_⟩
  · exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
      (extMeasurable_indicator hAm)).2.2.1
  · refine lt_of_le_of_lt ?_ ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hf).2
    refine (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => ?_
    by_cases h : t ∈ A
    · rw [extAbs_mulIndicator_pos h]
    · rw [extAbs_mulIndicator_neg h]; exact zero_le _

private lemma l1Integrable_union {A B : Set ℝ}
    {f : ℝ → TINT_DEF_00015_ExtReal}
    (hA : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator A t)))
    (hB : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator B t)))
    (hAm : A ∈ TINT_DEF_00022_lebesgueSigma1D.sets)
    (hBm : B ∈ TINT_DEF_00022_lebesgueSigma1D.sets) :
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (A ∪ B) t)) := by
  have hAB_m := TINT_DEF_00022_lebesgueSigma1D.union_mem hAm hBm
  have hmeas : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator (A ∪ B) t)) := fun r => by
    have h1 := hA.1 r
    have h2 := hB.1 r
    have hcomp := TINT_DEF_00022_lebesgueSigma1D.compl_mem hAB_m
    by_cases hr0 : r < 0
    · have heq : { t | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (f t) (extIndicator (A ∪ B) t) } =
        ({ t | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (f t) (extIndicator A t) } ∩ A) ∪
        ({ t | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (f t) (extIndicator B t) } ∩ B) ∪ (A ∪ B)ᶜ := by
        ext t; by_cases hA' : t ∈ A <;> by_cases hB' : t ∈ B
        · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
            hA', hB', and_true, not_true_eq_false, or_false, or_self]
          rw [mulMeasure_indicator_pos (E := A ∪ B) (Or.inl hA'), mulMeasure_indicator_pos hA', mulMeasure_indicator_pos hB', or_self]
        · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
            hA', hB', and_true, and_false, not_true_eq_false, or_false]
          rw [mulMeasure_indicator_pos (E := A ∪ B) (Or.inl hA'), mulMeasure_indicator_pos hA']
        · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
            hA', hB', or_true, and_true, and_false, not_true_eq_false, false_or, or_false]
          rw [mulMeasure_indicator_pos (E := A ∪ B) (Or.inr hB'), mulMeasure_indicator_pos hB']
        · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
            mulMeasure_indicator_neg (show t ∉ A ∪ B by simp [hA', hB']),
            mulMeasure_indicator_neg hA', mulMeasure_indicator_neg hB', hA', hB',
            or_self, and_false, not_false_eq_true, or_true, iff_true]
          exact hr0
      rw [heq]
      exact TINT_DEF_00022_lebesgueSigma1D.union_mem
        (TINT_DEF_00022_lebesgueSigma1D.union_mem
          (TINT_DEF_00022_lebesgueSigma1D.inter_mem h1 hAm)
          (TINT_DEF_00022_lebesgueSigma1D.inter_mem h2 hBm)) hcomp
    · have heq : { t | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (f t) (extIndicator (A ∪ B) t) } =
        { t | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (f t) (extIndicator A t) } ∪
        { t | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (f t) (extIndicator B t) } := by
        ext t; by_cases hA' : t ∈ A <;> by_cases hB' : t ∈ B
        · rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_setOf_eq, Set.mem_setOf_eq,
            mulMeasure_indicator_pos (E := A ∪ B) (Or.inl hA'), mulMeasure_indicator_pos hA',
            mulMeasure_indicator_pos hB', or_self]
        · rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_setOf_eq, Set.mem_setOf_eq,
            mulMeasure_indicator_pos (E := A ∪ B) (Or.inl hA'), mulMeasure_indicator_pos hA',
            mulMeasure_indicator_neg hB',
            show (TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite 0) = False from eq_false hr0,
            or_false]
        · rw [Set.mem_union, Set.mem_setOf_eq, Set.mem_setOf_eq, Set.mem_setOf_eq,
            mulMeasure_indicator_pos (E := A ∪ B) (Or.inr hB'), mulMeasure_indicator_neg hA',
            mulMeasure_indicator_pos hB',
            show (TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite 0) = False from eq_false hr0,
            false_or]
        · simp only [Set.mem_union, Set.mem_setOf_eq,
            mulMeasure_indicator_neg (show t ∉ A ∪ B by simp [hA', hB']),
            mulMeasure_indicator_neg hA', mulMeasure_indicator_neg hB', or_self]
      rw [heq]
      exact TINT_DEF_00022_lebesgueSigma1D.union_mem h1 h2
  refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨hmeas, ?_⟩
  have hmA : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun t => extAbs (TINT_CNV_00002_mulMeasure (f t) (extIndicator A t))) :=
    (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hA.1 hA.1).2.2.2.1
  have hmB : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun t => extAbs (TINT_CNV_00002_mulMeasure (f t) (extIndicator B t))) :=
    (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hB.1 hB.1).2.2.2.1
  have hle := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
    (fun t => extAbs (TINT_CNV_00002_mulMeasure (f t) (extIndicator (A ∪ B) t)))
    (fun t => extAbs (TINT_CNV_00002_mulMeasure (f t) (extIndicator A t)) +
              extAbs (TINT_CNV_00002_mulMeasure (f t) (extIndicator B t)))).1 fun t => by
      by_cases hA' : t ∈ A <;> by_cases hB' : t ∈ B
      · rw [extAbs_mulIndicator_pos (E := A ∪ B) (Or.inl hA'), extAbs_mulIndicator_pos hA', extAbs_mulIndicator_pos hB']
        exact le_trans (le_of_eq (add_zero _).symm) (add_le_add' le_rfl (zero_le _))
      · rw [extAbs_mulIndicator_pos (E := A ∪ B) (Or.inl hA'), extAbs_mulIndicator_pos hA', extAbs_mulIndicator_neg hB', add_zero]
      · rw [extAbs_mulIndicator_pos (E := A ∪ B) (Or.inr hB'), extAbs_mulIndicator_neg hA', extAbs_mulIndicator_pos hB', zero_add]
      · rw [extAbs_mulIndicator_neg (by simp [hA', hB']), extAbs_mulIndicator_neg hA', extAbs_mulIndicator_neg hB', add_zero]
  rw [(TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D hmA hmB).1] at hle
  exact lt_of_le_of_lt hle (add_lt_posInf
    ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hA).2
    ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hB).2)

private lemma realMeasurable_Ici_of_Icc {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, a < R →
      TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun x => if x ∈ Set.Icc a R then f x else 0)) :
    TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => if x ∈ Set.Ici a then f x else 0) := fun r => by
  have hU_eq : ∀ s : ℝ, { x : ℝ | x ∈ Set.Ici a ∧ s < f x } =
      ⋃ n : ℕ, { x : ℝ | x ∈ Set.Icc a (a + (n : ℝ) + 1) ∧ s < f x } := fun s => by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨hx, hs⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (x - a)
      exact ⟨n, ⟨hx, by linarith⟩, hs⟩
    · rintro ⟨_, ⟨hx, _⟩, hs⟩; exact ⟨hx, hs⟩
  have hIci_s : { x : ℝ | x ∈ Set.Ici a ∧ r < f x } ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    rw [hU_eq r]
    apply TINT_DEF_00022_lebesgueSigma1D.iUnion_mem
    intro n
    have hm := hf (a + (n : ℝ) + 1) (by linarith) r
    have hIm := (AbsoluteObstruction.lebesgue1D_Icc_mem_and_vol (show a ≤ a + (n : ℝ) + 1 by linarith)).1
    have hEq : { x : ℝ | x ∈ Set.Icc a (a + (n : ℝ) + 1) ∧ r < f x } =
        { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
          TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Icc a (a + (n : ℝ) + 1) then f x else 0) } ∩
        Set.Icc a (a + (n : ℝ) + 1) := by
      ext x; by_cases hx : x ∈ Set.Icc a (a + (n : ℝ) + 1)
      · simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hx, true_and, and_true]; rfl
      · simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hx, false_and, and_false]
    rw [hEq]; exact TINT_DEF_00022_lebesgueSigma1D.inter_mem hm hIm
  have hIci_m : Set.Ici a ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    isClosed_mem_lebesgueSigma1D isClosed_Ici
  by_cases hr0 : r < 0
  · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
          TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Ici a then f x else 0) } =
        { x : ℝ | x ∈ Set.Ici a ∧ r < f x } ∪ (Set.Ici a)ᶜ := by
      ext x; by_cases hx : x ∈ Set.Ici a
      · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, hx, true_and, not_true_eq_false, or_false]
        rfl
      · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, hx, false_and, not_false_eq_true, or_true, iff_true]
        exact hr0
    rw [heq]
    exact TINT_DEF_00022_lebesgueSigma1D.union_mem hIci_s
      (TINT_DEF_00022_lebesgueSigma1D.compl_mem hIci_m)
  · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
          TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Ici a then f x else 0) } =
        { x : ℝ | x ∈ Set.Ici a ∧ r < f x } := by
      ext x; by_cases hx : x ∈ Set.Ici a
      · simp only [Set.mem_setOf_eq, hx, true_and]; rfl
      · simp only [Set.mem_setOf_eq, hx, false_and, iff_false]; exact hr0
    rw [heq]; exact hIci_s

private lemma l1IntegralOn_Icc_eq_ofReal_zero_nonneg {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun f) =
      (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
        (fun x => ofReal (f x))).toReal := by
  have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x))) = 0 := by
    have hz : (fun x => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x))) =
        fun _ => 0 := by
      ext x; by_cases hx : x ∈ Set.Icc a b
      · rw [extNegPart_mulIndicator_pos hx]; exact ext_finite (max_eq_right (by linarith [hf x hx]))
      · exact extNegPart_mulIndicator_neg hx
    rw [hz]; exact nnIntegral_zero_1D
  have hpos : (fun x => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x))) =
      fun x => nnMulIndicator (Set.Icc a b) (fun t => ofReal (f t)) x := by
    ext x; by_cases hx : x ∈ Set.Icc a b
    · rw [extPosPart_mulIndicator_pos hx, nnMulIndicator_pos hx, ofReal_of_nonneg (hf x hx)]
      exact ext_finite (max_eq_left (hf x hx))
    · rw [extPosPart_mulIndicator_neg hx, nnMulIndicator_neg hx]
  unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
  rw [hpos, hneg0, (show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl), sub_zero]; rfl

/-! ### `TINT-PRO-00056` (§12.3.2) — Consistencia, no negatividad, linealidad y Cauchy -/

/-- `TINT-PRO-00056` (Parte 1a): Consistencia con `ℒ¹([a, b])` en el extremo izquierdo `a⁺`. -/
theorem TINT_PRO_00056_consistent_L1 {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x))) :
    TINT_DEF_00050_HasImproperLeft (a := a) (b := b) f
      (TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun f)) := by
  refine ⟨hab, fun ε hε => l1Integrable_restrict_Icc (le_of_lt hε.1) le_rfl hf, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hAC := TINT_PRO_00052_lebesgue_integral_ac hab hf
  obtain ⟨δ, hδ, hδ_prop⟩ := hAC.1 η hη
  refine ⟨min δ (b - a), lt_min hδ (sub_pos.mpr hab), fun ε hε hεa => ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hε)] at hεa
  have hε_lt_δ : ε - a < δ := lt_of_lt_of_le hεa (min_le_left _ _)
  have hε_lt_b : ε < b := by linarith [min_le_right δ (b - a)]
  have hsp := l1IntegralOn_Icc_split (le_of_lt hε) (le_of_lt hε_lt_b) hf
  rw [Real.dist_eq, hsp]
  have hcalc : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε b) (ofRealFun f) -
      (TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a ε) (ofRealFun f) +
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε b) (ofRealFun f)) =
      -TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a ε) (ofRealFun f) := by ring
  rw [hcalc, abs_neg]
  have hL1_aε := l1Integrable_restrict_Icc le_rfl (le_of_lt hε_lt_b) hf
  have htri := (TINT_PRO_00033_mono_and_triangle TINT_DEF_00022_lebesgueMeasure1D hL1_aε hL1_aε).2
  have hmeas_aε := (AbsoluteObstruction.lebesgue1D_Icc_mem_and_vol (le_of_lt hε)).1
  have hvol_lt : TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a ε) < ofReal δ := by
    rw [(AbsoluteObstruction.lebesgue1D_Icc_mem_and_vol (le_of_lt hε)).2, ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt hε)),
        ofReal_of_nonneg (le_of_lt hδ)]
    exact hε_lt_δ
  have hsmall := hδ_prop (Set.Icc a ε) hmeas_aε (fun x hx => ⟨hx.1, le_trans hx.2 (le_of_lt hε_lt_b)⟩) hvol_lt
  have heq_abs : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a ε) x))) =
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a ε)
        (fun x => extAbs (ofRealFun f x)) := by
    dsimp only [TINT_DEF_00026_nnIntegralOn]
    congr 1; ext x; by_cases hx : x ∈ Set.Icc a ε
    · rw [extAbs_mulIndicator_pos hx]; simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
    · rw [extAbs_mulIndicator_neg hx]; simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
  refine lt_of_le_of_lt htri ?_
  rw [heq_abs]
  cases hv : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a ε)
      (fun x => extAbs (ofRealFun f x)) with
  | posInf => rw [hv, ofReal_of_nonneg (le_of_lt hη)] at hsmall; exact (not_lt_of_ge (le_posInf _) hsmall).elim
  | finite r hr =>
    rw [hv, ofReal_of_nonneg (le_of_lt hη)] at hsmall; exact hsmall

/-- `TINT-PRO-00056` (Parte 1b): Consistencia con `ℒ¹([a, +∞))`. -/
theorem TINT_PRO_00056_consistent_L1_inf {a : ℝ} {f : ℝ → ℝ}
    (hf : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Ici a) x))) :
    TINT_DEF_00050_HasImproperInf (a := a) f
      (TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici a) (ofRealFun f)) := by
  refine ⟨fun R hR => l1Integrable_restrict_meas (isClosed_mem_lebesgueSigma1D isClosed_Icc)
    (fun _ hx => hx.1) hf, ?_⟩
  -- DCT sobre cualquier sucesión `R_n → +∞`
  rw [tendsto_iff_seq_tendsto]
  intro R hR
  let gnR : ℕ → ℝ → ℝ := fun n x => if x ∈ Set.Icc a (R n) then f x else 0
  let fR : ℝ → ℝ := fun x => if x ∈ Set.Ici a then f x else 0
  let dom : ℝ → TINT_DEF_00015_NNExtReal := fun x =>
    extAbs (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Ici a) x))
  have hfR_eq : ofRealFun fR = fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Ici a) x) := by
    ext x; by_cases hx : x ∈ Set.Ici a
    · rw [mulMeasure_indicator_pos hx]; dsimp only [ofRealFun, fR]; rw [if_pos hx]
    · rw [mulMeasure_indicator_neg hx]; dsimp only [ofRealFun, fR]; rw [if_neg hx]
  have hgnR_eq : ∀ n, ofRealFun (gnR n) =
      fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a (R n)) x) := fun n => by
    ext x; by_cases hx : x ∈ Set.Icc a (R n)
    · rw [mulMeasure_indicator_pos hx]; dsimp only [ofRealFun, gnR]; rw [if_pos hx]
    · rw [mulMeasure_indicator_neg hx]; dsimp only [ofRealFun, gnR]; rw [if_neg hx]
  have hgn_meas : ∀ n, TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D (gnR n) := fun n => by
    have hmul := (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
      (extMeasurable_indicator (isClosed_mem_lebesgueSigma1D (F := Set.Icc a (R n)) isClosed_Icc))).2.2.1
    change TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (ofRealFun (gnR n))
    rw [hgnR_eq n]
    convert hmul using 1; ext x
    by_cases hx : x ∈ Set.Icc a (R n)
    · rw [mulMeasure_indicator_pos hx, mulMeasure_indicator_pos (E := Set.Ici a) hx.1,
          mulMeasure_indicator_pos hx]
    · rw [mulMeasure_indicator_neg hx, mulMeasure_indicator_neg hx]
  have hf_meas : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D fR := by
    change TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (ofRealFun fR)
    rw [hfR_eq]; exact hf.1
  have hdom_meas : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D dom :=
    (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1 hf.1).2.2.2.1
  have hdom_fin : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D dom < posInf :=
    ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hf).2
  have hdom_le : ∀ n, TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => ofReal |gnR n x| ≤ dom x) := fun n => ae_of_all _ fun x => by
    have heq : ofReal |gnR n x| = extAbs (ofRealFun (gnR n) x) := by
      rw [ofReal_of_nonneg (abs_nonneg _), show ofRealFun (gnR n) x = .finite (gnR n x) from rfl,
          Chapter6.DominatedConvergence.extAbs_finite]
      exact ext_finite (max_eq_left (abs_nonneg _)).symm
    rw [heq, congrFun (hgnR_eq n) x]
    by_cases hx : x ∈ Set.Icc a (R n)
    · dsimp only [dom]; rw [extAbs_mulIndicator_pos hx, extAbs_mulIndicator_pos (E := Set.Ici a) hx.1]
    · dsimp only [dom]; rw [extAbs_mulIndicator_neg hx]; exact zero_le _
  have hpt : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => Tendsto (fun n => gnR n x) atTop (𝓝 (fR x))) :=
    ae_of_all _ fun x => by
      by_cases hx : x ∈ Set.Ici a
      · obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hR) x)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hmem : x ∈ Set.Icc a (R n) := ⟨hx, hN n hn⟩
        dsimp only [gnR, fR]; rw [if_pos hmem, if_pos hx]
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        have hnot : x ∉ Set.Icc a (R n) := fun h => hx h.1
        dsimp only [gnR, fR]; rw [if_neg hnot, if_neg hx]
  have hdct := (TINT_THM_00031_dominated_convergence_real TINT_DEF_00022_lebesgueMeasure1D
    gnR fR dom hgn_meas hf_meas hdom_meas hdom_fin hpt hdom_le).2.2.2
  have hlhs : (fun n => l1IntegralR TINT_DEF_00022_lebesgueMeasure1D (gnR n)) =
      fun n => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (R n)) (ofRealFun f) :=
    funext fun n => by unfold l1IntegralR TINT_DEF_00028_l1IntegralOn; rw [hgnR_eq n]
  have hrhs : l1IntegralR TINT_DEF_00022_lebesgueMeasure1D fR =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici a) (ofRealFun f) := by
    unfold l1IntegralR TINT_DEF_00028_l1IntegralOn; rw [hfR_eq]
  rwa [hlhs, hrhs] at hdct

/-- `TINT-PRO-00056` (Parte 2): Para funciones no negativas, la integral impropia converge
si y sólo si `f ∈ ℒ¹([a, b])`. -/
theorem TINT_PRO_00056_nonneg_iff_L1 {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_nn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf_loc : ∀ ε ∈ Set.Ioc a b,
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc ε b) x))) :
    (∃ L : ℝ, TINT_DEF_00050_HasImproperLeft (a := a) (b := b) f L) ↔
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) := by
  constructor
  · rintro ⟨L, _, _, hlim⟩
    let ε : ℕ → ℝ := fun n => a + (b - a) / ((n : ℝ) + 2)
    have hε_mem : ∀ n, ε n ∈ Set.Ioc a b := fun n => by
      dsimp [ε]
      refine ⟨by linarith [show 0 < (b - a) / ((n : ℝ) + 2) by positivity], ?_⟩
      have : (b - a) / ((n : ℝ) + 2) ≤ b - a :=
        div_le_self (sub_nonneg.mpr (le_of_lt hab)) (by linarith)
      linarith
    have hε_tend : Tendsto ε atTop (𝓝[>] a) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => (hε_mem n).1⟩
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, show ε n - a = (b - a) / ((n : ℝ) + 2) by dsimp [ε]; ring,
          abs_of_pos (by positivity)]
      have h1 : (b - a) / δ < (n : ℝ) + 2 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ).mp h1
      linarith
    let gn : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun n x =>
      nnMulIndicator (Set.Icc (ε n) b) (fun t => ofReal (f t)) x
    have hgn_meas : ∀ n, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (gn n) := fun n => by
      have hm := (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D (hf_loc (ε n) (hε_mem n)).1
        (hf_loc (ε n) (hε_mem n)).1).2.2.2.2.1
      convert hm using 1; ext x; by_cases hx : x ∈ Set.Icc (ε n) b
      · have hnn := hf_nn x ⟨le_trans (le_of_lt (hε_mem n).1) hx.1, hx.2⟩
        change nnMulIndicator (Set.Icc (ε n) b) (fun t => ofReal (f t)) x =
          extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc (ε n) b) x))
        rw [nnMulIndicator_pos hx, extPosPart_mulIndicator_pos hx, ofReal_of_nonneg hnn]
        exact ext_finite (max_eq_left hnn).symm
      · change nnMulIndicator (Set.Icc (ε n) b) (fun t => ofReal (f t)) x =
          extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc (ε n) b) x))
        rw [nnMulIndicator_neg hx, extPosPart_mulIndicator_neg hx]
    have hgn_mono : ∀ n x, gn n x ≤ gn (n + 1) x := fun n x => by
      by_cases hx : x ∈ Set.Icc (ε n) b
      · have hle : ε (n + 1) ≤ ε n := by
          dsimp [ε]
          have := div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hab))
            (by positivity : (0 : ℝ) < (n : ℝ) + 2) (by push_cast; linarith : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2)
          linarith
        have hx' : x ∈ Set.Icc (ε (n + 1)) b := ⟨le_trans hle hx.1, hx.2⟩
        change nnMulIndicator _ _ x ≤ nnMulIndicator _ _ x
        rw [nnMulIndicator_pos hx, nnMulIndicator_pos hx']
      · change nnMulIndicator _ _ x ≤ nnMulIndicator _ _ x
        rw [nnMulIndicator_neg hx]; exact zero_le _
    have hsup_eq : ∀ x, nnMulIndicator (Set.Ioc a b) (fun t => ofReal (f t)) x =
        TINT_PRO_00023_nnSup (Set.range fun n => gn n x) := fun x => by
      by_cases hx : x ∈ Set.Ioc a b
      · rw [nnMulIndicator_pos hx]
        refine le_antisymm ?_ (nnSup_le (by
          rintro _ ⟨n, rfl⟩; change nnMulIndicator _ _ x ≤ _
          by_cases hn : x ∈ Set.Icc (ε n) b
          · rw [nnMulIndicator_pos hn]
          · rw [nnMulIndicator_neg hn]; exact zero_le _))
        obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (x - a))
        have hmem : x ∈ Set.Icc (ε N) b := by
          refine ⟨?_, hx.2⟩; dsimp [ε]
          have h1 : (b - a) / ((N : ℝ) + 2) < x - a := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ (sub_pos.mpr hx.1)).mp hN; nlinarith
          linarith
        exact le_trans (by change _ ≤ nnMulIndicator _ _ x; rw [nnMulIndicator_pos hmem]) (le_nnSup ⟨N, rfl⟩)
      · rw [nnMulIndicator_neg hx]
        symm; refine le_antisymm (nnSup_le (by
          rintro _ ⟨n, rfl⟩; have hn : x ∉ Set.Icc (ε n) b :=
            fun h => hx ⟨lt_of_lt_of_le (hε_mem n).1 h.1, h.2⟩
          change nnMulIndicator _ _ x ≤ 0; rw [nnMulIndicator_neg hn])) (zero_le _)
    have hmct := TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D
      gn hgn_meas hgn_mono
    have hL_nn : 0 ≤ L := by
      have hseq_nn : ∀ n, 0 ≤ TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
          (Set.Icc (ε n) b) (ofRealFun f) := fun n => by
        rw [l1IntegralOn_Icc_eq_ofReal_zero_nonneg (fun x hx => hf_nn x ⟨le_trans (le_of_lt (hε_mem n).1) hx.1, hx.2⟩)]
        exact TINT_DEF_00015_NNExtReal.toReal_nonneg _
      exact ge_of_tendsto (hlim.comp hε_tend) (Eventually.of_forall hseq_nn)
    have hsup_le : TINT_PRO_00023_nnSup (Set.range fun n =>
        TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n)) ≤ ofReal L := by
      refine nnSup_le ?_; rintro _ ⟨n, rfl⟩
      have hfin_n : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n) < posInf := by
        have h := (hf_loc (ε n) (hε_mem n)).2.1
        convert h using 2; ext x; by_cases hx : x ∈ Set.Icc (ε n) b
        · have hnn := hf_nn x ⟨le_trans (le_of_lt (hε_mem n).1) hx.1, hx.2⟩
          change nnMulIndicator _ _ x = extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator _ x))
          rw [nnMulIndicator_pos hx, extPosPart_mulIndicator_pos hx, ofReal_of_nonneg hnn]
          exact ext_finite (max_eq_left hnn).symm
        · change nnMulIndicator _ _ x = extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator _ x))
          rw [nnMulIndicator_neg hx, extPosPart_mulIndicator_neg hx]
      have hval_n : (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n)).toReal =
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (ε n) b) (ofRealFun f) := by
        rw [l1IntegralOn_Icc_eq_ofReal_zero_nonneg (fun x hx => hf_nn x ⟨le_trans (le_of_lt (hε_mem n).1) hx.1, hx.2⟩)]; rfl
      have hmono_seq : ∀ m k, m ≤ k →
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (ε m) b) (ofRealFun f) ≤
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (ε k) b) (ofRealFun f) :=
        fun m k hmk => by
          rw [l1IntegralOn_Icc_eq_ofReal_zero_nonneg (fun x hx => hf_nn x ⟨le_trans (le_of_lt (hε_mem m).1) hx.1, hx.2⟩),
              l1IntegralOn_Icc_eq_ofReal_zero_nonneg (fun x hx => hf_nn x ⟨le_trans (le_of_lt (hε_mem k).1) hx.1, hx.2⟩)]
          have hfin_k : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (ε k) b)
              (fun t => ofReal (f t)) < posInf := by
            have h := (hf_loc (ε k) (hε_mem k)).2.1
            have heq_fn : nnMulIndicator (Set.Icc (ε k) b) (fun t => ofReal (f t)) =
                fun x => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc (ε k) b) x)) := by
              funext x; by_cases hx : x ∈ Set.Icc (ε k) b
              · have hnn := hf_nn x ⟨le_trans (le_of_lt (hε_mem k).1) hx.1, hx.2⟩
                rw [nnMulIndicator_pos hx, extPosPart_mulIndicator_pos hx, ofReal_of_nonneg hnn]
                exact ext_finite (max_eq_left hnn).symm
              · rw [nnMulIndicator_neg hx, extPosPart_mulIndicator_neg hx]
            change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (nnMulIndicator (Set.Icc (ε k) b) (fun t => ofReal (f t))) < posInf
            rw [heq_fn]; exact h

          refine toReal_le_toReal hfin_k
            ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => ?_)
          by_cases hx : x ∈ Set.Icc (ε m) b
          · have hε_le : ε k ≤ ε m := by
              dsimp [ε]
              have hmk_r : (m : ℝ) + 2 ≤ (k : ℝ) + 2 := by
                have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
                linarith
              have := div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hab))
                (by positivity : (0 : ℝ) < (m : ℝ) + 2) hmk_r
              linarith
            change nnMulIndicator (Set.Icc (ε m) b) (fun t => ofReal (f t)) x ≤
              nnMulIndicator (Set.Icc (ε k) b) (fun t => ofReal (f t)) x
            rw [nnMulIndicator_pos hx, nnMulIndicator_pos (show x ∈ Set.Icc (ε k) b from ⟨le_trans hε_le hx.1, hx.2⟩)]
          · change nnMulIndicator (Set.Icc (ε m) b) (fun t => ofReal (f t)) x ≤
              nnMulIndicator (Set.Icc (ε k) b) (fun t => ofReal (f t)) x
            rw [nnMulIndicator_neg hx]; exact zero_le _
      have hle_L : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (ε n) b) (ofRealFun f) ≤ L :=
        ge_of_tendsto (hlim.comp hε_tend) (eventually_atTop.mpr ⟨n, fun k hk => hmono_seq n k hk⟩)
      cases hvn : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n) with
      | posInf => rw [hvn] at hfin_n; exact (lt_irrefl _ hfin_n).elim
      | finite r hr =>
        rw [hvn, toReal_finite] at hval_n
        dsimp only; rw [hvn, ofReal_of_nonneg hL_nn]; show r ≤ L; linarith
    have hIoc_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioc a b)
        (fun t => ofReal (f t)) < posInf := by
      change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (nnMulIndicator (Set.Ioc a b) (fun t => ofReal (f t))) < posInf
      rw [funext hsup_eq]
      exact lt_of_le_of_lt (le_of_eq hmct.2) (lt_of_le_of_lt hsup_le (by rw [ofReal_of_nonneg hL_nn]; exact finite_lt_posInf _ _))

    have hIoc_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (nnMulIndicator (Set.Ioc a b) (fun t => ofReal (f t))) := by
      rw [funext hsup_eq]; exact hmct.1
    have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) =
          nnMulIndicator (Set.Ioc a b) (fun t => ofReal (f t)) x) :=
      ⟨{a}, (lebesgue1D_singleton_zero a).1, (lebesgue1D_singleton_zero a).2, fun x hx => by
        have hne : x ≠ a := by simpa using hx
        by_cases hxI : x ∈ Set.Icc a b
        · have hxO : x ∈ Set.Ioc a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hne), hxI.2⟩
          dsimp only
          rw [extAbs_mulIndicator_pos hxI, nnMulIndicator_pos hxO,
              show ofRealFun f x = TINT_DEF_00015_ExtReal.finite (f x) from rfl,
              Chapter6.DominatedConvergence.extAbs_finite,
              ofReal_of_nonneg (hf_nn x hxI)]
          exact ext_finite (by rw [max_eq_left (abs_nonneg _), abs_of_nonneg (hf_nn x hxI)])
        · have hxO : x ∉ Set.Ioc a b := fun h => hxI ⟨le_of_lt h.1, h.2⟩
          dsimp only
          rw [extAbs_mulIndicator_neg hxI, nnMulIndicator_neg hxO]⟩
    have hIcc_meas : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) := by
      have _ := (TINT_THM_00025_complete_and_sigmaFinite 1).1
      intro r
      have hS1 := hIoc_m r
      have hdiff_sub : ({ x : ℝ | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x) } ∆
          { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
            (nnMulIndicator (Set.Ioc a b) (fun t => ofReal (f t)) x).toExtReal }) ⊆ {a} := by
        intro x hx; by_contra hnot
        have hne : x ≠ a := by simpa using hnot
        simp only [Set.mem_symmDiff, Set.mem_setOf_eq] at hx
        have heq_x : TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x) =
            (nnMulIndicator (Set.Ioc a b) (fun t => ofReal (f t)) x).toExtReal := by
          by_cases hxI : x ∈ Set.Icc a b
          · have hxO : x ∈ Set.Ioc a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hne), hxI.2⟩
            rw [mulMeasure_indicator_pos hxI, nnMulIndicator_pos hxO, ofReal_of_nonneg (hf_nn x hxI)]; rfl
          · have hxO : x ∉ Set.Ioc a b := fun h => hxI ⟨le_of_lt h.1, h.2⟩
            rw [mulMeasure_indicator_neg hxI, nnMulIndicator_neg hxO]; rfl
        rw [heq_x] at hx; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
      have hsym_m : _ ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        (TINT_THM_00024_caratheodory TINT_DEF_00022_lebesgueOuter1D).2 {a}
          (lebesgue1D_singleton_zero a).1 (lebesgue1D_singleton_zero a).2 _ hdiff_sub
      have hEq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x) } =
        { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
          (nnMulIndicator (Set.Ioc a b) (fun t => ofReal (f t)) x).toExtReal } ∆
        ({ x : ℝ | TINT_DEF_00015_ExtReal.finite r <
          TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x) } ∆
          { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
            (nnMulIndicator (Set.Ioc a b) (fun t => ofReal (f t)) x).toExtReal }) := by
        ext x; simp only [Set.mem_symmDiff, Set.mem_setOf_eq]
        by_cases hp : TINT_DEF_00015_ExtReal.finite r < TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x) <;>
        by_cases hq : TINT_DEF_00015_ExtReal.finite r < (nnMulIndicator (Set.Ioc a b) (fun t => ofReal (f t)) x).toExtReal <;>
        simp [hp, hq]
      rw [hEq]
      exact TINT_DEF_00022_lebesgueSigma1D.union_mem
        (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hS1 hsym_m)
        (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hsym_m hS1)
    refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨hIcc_meas, ?_⟩
    rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae]
    exact hIoc_fin
  · intro hL1
    exact ⟨_, TINT_PRO_00056_consistent_L1 hab hL1⟩

/-- `TINT-PRO-00056` (Parte 3): Linealidad de la integral impropia en `a⁺`. -/
theorem TINT_PRO_00056_linearity {a b : ℝ} {f g : ℝ → ℝ} {L₁ L₂ : ℝ}
    (hf : TINT_DEF_00050_HasImproperLeft (a := a) (b := b) f L₁)
    (hg : TINT_DEF_00050_HasImproperLeft (a := a) (b := b) g L₂) (α β : ℝ) :
    TINT_DEF_00050_HasImproperLeft (a := a) (b := b)
      (fun x => α * f x + β * g x) (α * L₁ + β * L₂) := by
  have hlin_pt : ∀ ε ∈ Set.Ioc a b,
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun (fun t => α * f t + β * g t) x) (extIndicator (Set.Icc ε b) x)) =
      TINT_DEF_00028_l1Add
        (fun x => extSmul α (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc ε b) x)))
        (fun x => extSmul β (TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Icc ε b) x))) :=
    fun ε _ => by
      ext x; by_cases hx : x ∈ Set.Icc ε b
      · dsimp only [TINT_DEF_00028_l1Add]
        rw [mulMeasure_indicator_pos hx, mulMeasure_indicator_pos hx, mulMeasure_indicator_pos hx]
        simp only [ofRealFun, extSmul]
        rfl
      · dsimp only [TINT_DEF_00028_l1Add]
        rw [mulMeasure_indicator_neg hx, mulMeasure_indicator_neg hx, mulMeasure_indicator_neg hx]
        simp only [extSmul]
        show TINT_DEF_00015_ExtReal.finite 0 = match (TINT_DEF_00015_ExtReal.finite (α * 0)), (TINT_DEF_00015_ExtReal.finite (β * 0)) with | .finite x, .finite y => .finite (x + y) | _, _ => .finite 0
        simp
  refine ⟨hf.1, fun ε hε => ?_, ?_⟩
  · rw [hlin_pt ε hε]
    exact (TINT_PRO_00033_linearity TINT_DEF_00022_lebesgueMeasure1D (hf.2.1 ε hε) (hg.2.1 ε hε) α β).1
  · have hev : (fun ε : ℝ =>
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε b)
          (ofRealFun (fun t => α * f t + β * g t))) =ᶠ[𝓝[>] a]
      fun ε =>
        α * TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε b) (ofRealFun f) +
        β * TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε b) (ofRealFun g) := by
      filter_upwards [Ioc_mem_nhdsGT hf.1] with ε hε
      unfold TINT_DEF_00028_l1IntegralOn
      rw [hlin_pt ε hε]
      exact (TINT_PRO_00033_linearity TINT_DEF_00022_lebesgueMeasure1D (hf.2.1 ε hε) (hg.2.1 ε hε) α β).2
    exact Filter.Tendsto.congr' hev.symm ((hf.2.2.const_mul α).add (hg.2.2.const_mul β))

/-- `TINT-PRO-00056` (Parte 4): Criterio de Cauchy en el extremo izquierdo `a⁺`. -/
theorem TINT_PRO_00056_cauchy_criterion {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_loc : ∀ ε ∈ Set.Ioc a b,
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc ε b) x))) :
    (∃ L : ℝ, TINT_DEF_00050_HasImproperLeft (a := a) (b := b) f L) ↔
    ∀ η : ℝ, 0 < η → ∃ δ ∈ Set.Ioo 0 (b - a),
      ∀ ε₁ ∈ Set.Ioo a (a + δ), ∀ ε₂ ∈ Set.Ioo a (a + δ), ε₁ < ε₂ →
        |TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε₁ ε₂) (ofRealFun f)| < η := by
  let A : ℝ → ℝ := fun ε =>
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε b) (ofRealFun f)
  have hdiff : ∀ ε₁ ε₂ : ℝ, a < ε₁ → ε₁ < ε₂ → ε₂ ≤ b →
      A ε₁ - A ε₂ = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε₁ ε₂) (ofRealFun f) :=
    fun ε₁ ε₂ h1 h12 h2 => by
      have hsp := l1IntegralOn_Icc_split (le_of_lt h12) h2 (hf_loc ε₁ ⟨h1, le_trans (le_of_lt h12) h2⟩)
      dsimp [A]; linarith
  constructor
  · rintro ⟨L, _, _, hlim⟩ η hη
    obtain ⟨δ₀, hδ₀, hprop⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (η / 2) (by linarith)
    let δ := min δ₀ ((b - a) / 2)
    refine ⟨δ, ⟨lt_min hδ₀ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩,
      fun ε₁ hε₁ ε₂ hε₂ h12 => ?_⟩
    have hd1 : dist ε₁ a < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hε₁.1)]
      linarith [hε₁.2, min_le_left δ₀ ((b - a) / 2)]
    have hd2 : dist ε₂ a < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hε₂.1)]
      linarith [hε₂.2, min_le_left δ₀ ((b - a) / 2)]
    have hA1 := hprop hε₁.1 hd1
    have hA2 := hprop hε₂.1 hd2
    rw [Real.dist_eq] at hA1 hA2
    have hε₂b : ε₂ ≤ b := by linarith [hε₂.2, min_le_right δ₀ ((b - a) / 2)]
    rw [← hdiff ε₁ ε₂ hε₁.1 h12 hε₂b]
    calc |A ε₁ - A ε₂| ≤ |A ε₁ - L| + |L - A ε₂| := abs_sub_le _ _ _
      _ = |A ε₁ - L| + |A ε₂ - L| := by rw [abs_sub_comm L (A ε₂)]
      _ < η / 2 + η / 2 := add_lt_add hA1 hA2
      _ = η := by ring
  · intro hcauchy
    let seq : ℕ → ℝ := fun n => a + (b - a) / ((n : ℝ) + 2)
    have hseq_mem : ∀ n, seq n ∈ Set.Ioc a b := fun n => by
      dsimp [seq]
      refine ⟨by linarith [show 0 < (b - a) / ((n : ℝ) + 2) by positivity], ?_⟩
      have : (b - a) / ((n : ℝ) + 2) ≤ b - a :=
        div_le_self (sub_nonneg.mpr (le_of_lt hab)) (by linarith)
      linarith
    have hcs : CauchySeq (fun n => A (seq n)) := by
      rw [Metric.cauchySeq_iff]
      intro η hη
      obtain ⟨δ, hδ, hprop⟩ := hcauchy η hη
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hmem_δ : ∀ k : ℕ, N ≤ k → seq k ∈ Set.Ioo a (a + δ) := fun k hk => by
        refine ⟨(hseq_mem k).1, ?_⟩; dsimp [seq]
        have h1 : (b - a) / ((k : ℝ) + 2) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hδ.1).mp hN
          have hk_r : (N : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith
        linarith
      rw [Real.dist_eq]
      rcases lt_trichotomy (seq m) (seq n) with hlt | heq | hgt
      · rw [hdiff (seq m) (seq n) (hseq_mem m).1 hlt (hseq_mem n).2]
        exact hprop _ (hmem_δ m hm) _ (hmem_δ n hn) hlt
      · rw [heq, sub_self, abs_zero]; exact hη
      · rw [abs_sub_comm, hdiff (seq n) (seq m) (hseq_mem n).1 hgt (hseq_mem m).2]
        exact hprop _ (hmem_δ n hn) _ (hmem_δ m hm) hgt
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
    refine ⟨L, hab, hf_loc, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨δ, hδ, hprop⟩ := hcauchy (η / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / δ)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL (η / 2) (by linarith)
    let N := max N₁ N₂
    have hsN_δ : seq N ∈ Set.Ioo a (a + δ) := by
      refine ⟨(hseq_mem N).1, ?_⟩; dsimp [seq]
      have h1 : (b - a) / ((N : ℝ) + 2) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ hδ.1).mp hN₁
        have hk_r : (N₁ : ℝ) ≤ N := by exact_mod_cast le_max_left N₁ N₂
        nlinarith
      linarith
    have hsN_L : |A (seq N) - L| < η / 2 := by
      have := hN₂ N (le_max_right N₁ N₂); rwa [Real.dist_eq] at this
    refine ⟨δ, hδ.1, fun ε hε hεa => ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hε)] at hεa
    have hε_δ : ε ∈ Set.Ioo a (a + δ) := ⟨hε, by linarith⟩
    have hε_b : ε ≤ b := by linarith [hε_δ.2, hδ.2]
    have hdiff_lt : |A ε - A (seq N)| < η / 2 := by
      rcases lt_trichotomy ε (seq N) with hlt | heq | hgt
      · rw [hdiff ε (seq N) hε hlt (hseq_mem N).2]
        exact hprop ε hε_δ (seq N) hsN_δ hlt
      · rw [heq, sub_self, abs_zero]; linarith
      · rw [abs_sub_comm, hdiff (seq N) ε (hseq_mem N).1 hgt hε_b]
        exact hprop (seq N) hsN_δ ε hε_δ hgt
    rw [Real.dist_eq]
    calc |A ε - L| ≤ |A ε - A (seq N)| + |A (seq N) - L| := abs_sub_le _ _ _
      _ < η / 2 + η / 2 := add_lt_add hdiff_lt hsN_L
      _ = η := by ring

/-! ### `TINT-CEX-00034` (§12.3.3) — Dirichlet y escalera armónica alternada -/

/-- Función de Dirichlet `d(x) = sin(x)/x` (`x > 0`), `d(0) = 1`. -/
noncomputable def dirichletFun (x : ℝ) : ℝ :=
  if 0 < x then TINT_DEF_00013_sin x / x else 1

/-- Escalera armónica alternada en `[0, 1]`. -/
noncomputable def harmonicStaircase (x : ℝ) : ℝ :=
  if x ∈ Set.Ioc (0 : ℝ) 1 then
    let k := Nat.floor (1 / x)
    (-1 : ℝ) ^ (k - 1) * (k : ℝ)
  else 0

/-- `TINT-CEX-00034` (Parte 1): La integral de Dirichlet `∫_0^{+∞} sin(x)/x dλ₁` converge
condicionalmente en `ℝ`. -/
theorem TINT_CEX_00034_dirichlet_cond_conv :
    TINT_DEF_00050_IsCondConvInf (a := 0) dirichletFun := by
  let d := dirichletFun
  let π := TINT_PRO_00021_pi
  have hπ_pos : 0 < π := TINT_PRO_00021_pi_and_zeros.1
  have hπ_ge2 : 2 ≤ π := pi_ge_two
  have hd_cont : ContinuousOn d (Set.Ici 0) := fun x hx => by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hpos
    · have hslope : Tendsto (fun t => TINT_DEF_00013_sin t / t) (𝓝[>] 0) (𝓝 1) := by
        have hd0 := (TINT_PRO_00021_deriv.2.2.2.1 0).hasDerivWithinAt (s := Set.Ioi 0)
        rw [TINT_PRO_00021_deriv.2.2.1] at hd0
        have := hasDerivWithinAt_iff_tendsto_slope.mp hd0
        have hdiff : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
        rw [hdiff] at this
        exact this.congr fun t => by simp [slope_def_field, TINT_PRO_00021_deriv.2.1]
      rw [ContinuousWithinAt, show d 0 = 1 by simp [d, dirichletFun]]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hprop⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope ε hε
      refine ⟨δ, hδ, fun y hy hyd => ?_⟩
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ y from hy) with rfl | hypos
      · simp [d, dirichletFun, hε]
      · simp only [d, dirichletFun, if_pos hypos]; exact hprop (Set.mem_Ioi.mpr hypos) hyd
    · have hc : ContinuousAt (fun t => TINT_DEF_00013_sin t / t) x :=
        (TINT_PRO_00021_deriv.2.2.2.1 x).continuousAt.div continuousAt_id hpos.ne'
      have hev : d =ᶠ[𝓝 x] fun t => TINT_DEF_00013_sin t / t :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun t ht => by
          dsimp only [d, dirichletFun]; exact if_pos ht
      exact (hc.congr hev.symm).continuousWithinAt
  have hd_L1_Icc : ∀ R : ℝ, 0 < R →
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun d x) (extIndicator (Set.Icc 0 R) x)) :=
    fun R hR => by
      have hr := (TINT_THM_00008_continuous_integrable hR (hd_cont.mono fun _ hx => hx.1)).1
      have hL1 := (TINT_THM_00032_riemann_subset_lebesgue hR hr).2.1
      have hfun : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun d x) (extIndicator (Set.Icc 0 R) x)) =
          ofRealFun (fun x => d x * TINT_DEF_00024_indicator (Set.Icc 0 R) x) := by
        ext x; by_cases hx : x ∈ Set.Icc 0 R
        · rw [mulMeasure_indicator_pos hx]; simp [ofRealFun, TINT_DEF_00024_indicator, hx]
        · rw [mulMeasure_indicator_neg hx]; simp [ofRealFun, TINT_DEF_00024_indicator, hx]
      rw [hfun]; exact hL1
  -- Parte A: Existencia del límite impropio vía IBP en `AC([1, R])` y dominación por `1/x²`
  have hex_lim : ∃ L : ℝ, TINT_DEF_00050_HasImproperInf (a := 0) d L := by
    let g : ℝ → ℝ := fun x => if 1 ≤ x then TINT_DEF_00013_cos x / x ^ 2 else 0
    have hinv2_int : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 1)
        (fun x => ofReal (1 / x ^ 2)) ≤ ofReal 1 := by
      let gn : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun n x =>
        nnMulIndicator (Set.Icc 1 ((n : ℝ) + 2)) (fun t => ofReal (1 / t ^ 2)) x
      have hgn_meas : ∀ n, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (gn n) := fun n => by
        have hc : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.Icc 1 ((n : ℝ) + 2)) :=
          continuousOn_const.div (continuous_pow 2).continuousOn fun t ht => pow_ne_zero 2 (by linarith [ht.1])
        intro r; have hm := realMeasurable_continuousOn_Icc hc r
        convert hm using 1; ext x; by_cases hx : x ∈ Set.Icc 1 ((n : ℝ) + 2)
        · change (TINT_DEF_00015_ExtReal.finite r < (nnMulIndicator _ _ x).toExtReal) ↔
            (TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Icc 1 ((n : ℝ) + 2) then 1 / x ^ 2 else 0))
          rw [nnMulIndicator_pos hx, ofReal_of_nonneg (by positivity : 0 ≤ 1 / x ^ 2), if_pos hx]; rfl
        · change (TINT_DEF_00015_ExtReal.finite r < (nnMulIndicator _ _ x).toExtReal) ↔
            (TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Icc 1 ((n : ℝ) + 2) then 1 / x ^ 2 else 0))
          rw [nnMulIndicator_neg hx, if_neg hx]; rfl
      have hgn_mono : ∀ n x, gn n x ≤ gn (n + 1) x := fun n x => by
        by_cases hx : x ∈ Set.Icc 1 ((n : ℝ) + 2)
        · change nnMulIndicator _ _ x ≤ nnMulIndicator _ _ x
          rw [nnMulIndicator_pos hx,
              nnMulIndicator_pos (show x ∈ Set.Icc 1 (((n + 1 : ℕ) : ℝ) + 2) from ⟨hx.1, by push_cast; linarith [hx.2]⟩)]
        · change nnMulIndicator _ _ x ≤ nnMulIndicator _ _ x
          rw [nnMulIndicator_neg hx]; exact zero_le _
      have hsup_eq : ∀ x, nnMulIndicator (Set.Ici 1) (fun t => ofReal (1 / t ^ 2)) x =
          TINT_PRO_00023_nnSup (Set.range fun n => gn n x) := fun x => by
        by_cases hx : x ∈ Set.Ici (1 : ℝ)
        · rw [nnMulIndicator_pos hx]
          refine le_antisymm ?_ (nnSup_le (by
            rintro _ ⟨n, rfl⟩; change nnMulIndicator _ _ x ≤ _
            by_cases hn : x ∈ Set.Icc 1 ((n : ℝ) + 2)
            · rw [nnMulIndicator_pos hn]
            · rw [nnMulIndicator_neg hn]; exact zero_le _))
          obtain ⟨N, hN⟩ := exists_nat_gt x
          have hmem : x ∈ Set.Icc 1 ((N : ℝ) + 2) := ⟨hx, by linarith⟩
          exact le_trans (by change _ ≤ nnMulIndicator _ _ x; rw [nnMulIndicator_pos hmem]) (le_nnSup ⟨N, rfl⟩)
        · rw [nnMulIndicator_neg hx]
          symm; refine le_antisymm (nnSup_le (by
            rintro _ ⟨n, rfl⟩; have hn : x ∉ Set.Icc 1 ((n : ℝ) + 2) := fun h => hx h.1
            change nnMulIndicator _ _ x ≤ 0; rw [nnMulIndicator_neg hn])) (zero_le _)
      have hmct := TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D
        gn hgn_meas hgn_mono
      change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (nnMulIndicator (Set.Ici 1) (fun t => ofReal (1 / t ^ 2))) ≤ ofReal 1
      rw [funext hsup_eq]
      change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (nnSeqSup gn) ≤ ofReal 1
      rw [hmct.2]
      refine nnSup_le ?_; rintro _ ⟨n, rfl⟩
      have h1n : (1 : ℝ) < (n : ℝ) + 2 := by linarith
      have hc : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.Icc 1 ((n : ℝ) + 2)) :=
        continuousOn_const.div (continuous_pow 2).continuousOn fun t ht => pow_ne_zero 2 (by linarith [ht.1])
      have hr := (TINT_THM_00008_continuous_integrable h1n hc).1
      have hcomp := (TINT_THM_00032_riemann_subset_lebesgue h1n hr).2.2
      have hftc := TINT_THM_00010_ftc2 hr
        (continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t))).neg
        (fun t ht => by
          have htne : t ≠ 0 := ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)
          have hd : HasDerivAt (fun s : ℝ => -(1 / s)) (-(-(t ^ 2)⁻¹)) t :=
            ((hasDerivAt_inv htne).neg).congr_of_eventuallyEq (Eventually.of_forall fun s => by
              change -(1 / s) = -s⁻¹; rw [one_div])
          exact hd.congr_deriv (by rw [neg_neg]; field_simp [htne]))
      have hval : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 1 ((n : ℝ) + 2))
          (fun t : ℝ => 1 / t ^ 2) = 1 - 1 / ((n : ℝ) + 2) := by
        rw [hcomp, hftc]; change -(1 / ((n : ℝ) + 2)) - -(1 / 1) = 1 - 1 / ((n : ℝ) + 2); ring
      have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun s : ℝ => 1 / s ^ 2) t)
            (extIndicator (Set.Icc 1 ((n : ℝ) + 2)) t))) = 0 := by
        have hz : (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun s : ℝ => 1 / s ^ 2) t)
            (extIndicator (Set.Icc 1 ((n : ℝ) + 2)) t))) = fun _ => 0 := by
          ext t; by_cases ht : t ∈ Set.Icc 1 ((n : ℝ) + 2)
          · rw [extNegPart_mulIndicator_pos ht]
            exact ext_finite (max_eq_right (by linarith [show (0 : ℝ) ≤ 1 / t ^ 2 by positivity]))
          · exact extNegPart_mulIndicator_neg ht
        rw [hz]; exact nnIntegral_zero_1D
      have hpos : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n) =
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun s : ℝ => 1 / s ^ 2) t)
              (extIndicator (Set.Icc 1 ((n : ℝ) + 2)) t))) := by
        congr 1; ext t; by_cases ht : t ∈ Set.Icc 1 ((n : ℝ) + 2)
        · change nnMulIndicator (Set.Icc 1 ((n : ℝ) + 2)) (fun s => ofReal (1 / s ^ 2)) t = _
          rw [nnMulIndicator_pos ht, extPosPart_mulIndicator_pos ht,
              ofReal_of_nonneg (show (0 : ℝ) ≤ 1 / t ^ 2 by positivity)]
          exact ext_finite (max_eq_left (show (0 : ℝ) ≤ 1 / t ^ 2 by positivity)).symm
        · change nnMulIndicator (Set.Icc 1 ((n : ℝ) + 2)) (fun s => ofReal (1 / s ^ 2)) t = _
          rw [nnMulIndicator_neg ht, extPosPart_mulIndicator_neg ht]
      have hfin : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n) < posInf := by
        rw [hpos]
        have hL1 := (TINT_THM_00032_riemann_subset_lebesgue h1n hr).2.1
        have heq_f : (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun s : ℝ => 1 / s ^ 2) t)
            (extIndicator (Set.Icc 1 ((n : ℝ) + 2)) t))) =
            fun t => extPosPart (ofRealFun (fun t => (1 / t ^ 2) * TINT_DEF_00024_indicator (Set.Icc 1 ((n : ℝ) + 2)) t) t) := by
          funext t; by_cases ht : t ∈ Set.Icc 1 ((n : ℝ) + 2)
          · rw [extPosPart_mulIndicator_pos ht]; simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos ht, mul_one]
          · rw [extPosPart_mulIndicator_neg ht]; simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg ht, mul_zero, extPosPart]; exact ext_finite (max_self 0).symm
        rw [heq_f]; exact hL1.2.1
      cases hv : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gn n) with
      | posInf => rw [hv] at hfin; exact (lt_irrefl _ hfin).elim
      | finite r hr_nn =>
        have htoR : r = 1 - 1 / ((n : ℝ) + 2) := by
          rw [← hval]; unfold l1IntegralOnR TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
          rw [← hpos, hv, hneg0, (show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl), sub_zero, toReal_finite]
        dsimp only; rw [hv, ofReal_of_nonneg zero_le_one]; show r ≤ 1; rw [htoR]
        linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]
    have hg_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Ici 1) x)) := by
      have hgm : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D g :=
        realMeasurable_Ici_of_Icc fun R _ =>
          realMeasurable_continuousOn_Icc (fun t ht =>
            (TINT_PRO_00021_deriv.2.2.2.2 t).continuousAt.div
              ((continuous_pow 2).continuousAt) (pow_ne_zero 2 (by linarith [ht.1])) |>.continuousWithinAt)
      refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨?_, ?_⟩
      · have hfun : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Ici 1) x)) =
            ofRealFun g := by
          ext x; by_cases hx : x ∈ Set.Ici (1 : ℝ)
          · rw [mulMeasure_indicator_pos hx]
          · rw [mulMeasure_indicator_neg hx]; dsimp [ofRealFun, g]; rw [if_neg (by simpa using hx)]
        rw [hfun]; exact hgm
      · refine lt_of_le_of_lt
          ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => ?_)
          (lt_of_le_of_lt hinv2_int (by rw [ofReal_of_nonneg zero_le_one]; exact finite_lt_posInf _ _))
        by_cases hx : x ∈ Set.Ici (1 : ℝ)
        · change extAbs (TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Ici 1) x)) ≤
            nnMulIndicator (Set.Ici 1) (fun t => ofReal (1 / t ^ 2)) x
          rw [extAbs_mulIndicator_pos hx, nnMulIndicator_pos hx]
          have hx1 : (1 : ℝ) ≤ x := hx
          dsimp only [ofRealFun, g]; rw [if_pos hx1, Chapter6.DominatedConvergence.extAbs_finite,
            ofReal_of_nonneg (by positivity)]
          have h12 : 0 ≤ 1 / x ^ 2 := by positivity
          rw [ofReal_of_nonneg h12]
          show |TINT_DEF_00013_cos x / x ^ 2| ≤ 1 / x ^ 2
          have hxpos : 0 < x := by linarith
          rw [abs_div, abs_of_pos (pow_pos hxpos 2)]
          exact div_le_div_of_nonneg_right (TINT_PRO_00021_pythagorean x).2.2 (le_of_lt (pow_pos hxpos 2))
        · change extAbs (TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Ici 1) x)) ≤
            nnMulIndicator (Set.Ici 1) (fun t => ofReal (1 / t ^ 2)) x
          rw [extAbs_mulIndicator_neg hx, nnMulIndicator_neg hx]
    have hg_lim := (TINT_PRO_00056_consistent_L1_inf hg_L1).2
    let I01 := TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) (ofRealFun d)
    let Lg := TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 1) (ofRealFun g)
    refine ⟨I01 + TINT_DEF_00013_cos 1 - Lg, hd_L1_Icc, ?_⟩
    have hev : (fun R : ℝ => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 R) (ofRealFun d))
        =ᶠ[atTop] fun R => I01 + (TINT_DEF_00013_cos 1 - TINT_DEF_00013_cos R / R -
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 1 R) (ofRealFun g)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
      rw [l1IntegralOn_Icc_split zero_le_one (le_of_lt hR) (hd_L1_Icc R (by linarith))]
      congr 1
      -- IBP en `AC([1, R])` con `F(x) = -cos x` y `G(x) = 1/x`
      have hF_ac : TINT_DEF_00045_IsACOnIcc 1 R (fun x => -TINT_DEF_00013_cos x) :=
        (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hR _).1 ⟨1, zero_le_one, fun x hx y hy => by
          dsimp only
          rcases lt_trichotomy x y with hlt | rfl | hgt
          · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t => -TINT_DEF_00013_cos t)
              TINT_DEF_00013_sin hlt
              (fun t _ => (TINT_PRO_00021_deriv.2.2.2.2 t).neg.continuousAt.continuousWithinAt)
              (fun t _ => (TINT_PRO_00021_deriv.2.2.2.2 t).neg.congr_deriv (by ring))
            have heq : -TINT_DEF_00013_cos y - (-TINT_DEF_00013_cos x) = TINT_DEF_00013_sin c * (y - x) := by
              have := (div_eq_iff (sub_pos.mpr hlt).ne').mp hc.symm; linarith
            rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
            nlinarith [(TINT_PRO_00021_pythagorean c).2.1]
          · simp
          · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t => -TINT_DEF_00013_cos t)
              TINT_DEF_00013_sin hgt
              (fun t _ => (TINT_PRO_00021_deriv.2.2.2.2 t).neg.continuousAt.continuousWithinAt)
              (fun t _ => (TINT_PRO_00021_deriv.2.2.2.2 t).neg.congr_deriv (by ring))
            have heq : -TINT_DEF_00013_cos x - (-TINT_DEF_00013_cos y) = TINT_DEF_00013_sin c * (x - y) := by
              have := (div_eq_iff (sub_pos.mpr hgt).ne').mp hc.symm; linarith
            rw [abs_sub_comm (-TINT_DEF_00013_cos y), abs_sub_comm y x, heq, abs_mul,
                abs_of_pos (sub_pos.mpr hgt)]
            nlinarith [(TINT_PRO_00021_pythagorean c).2.1]⟩
      have hG_ac : TINT_DEF_00045_IsACOnIcc 1 R (fun x => 1 / x) :=
        (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hR _).1 ⟨1, zero_le_one, fun x hx y hy => by
          dsimp only
          have hx0 : 0 < x := by linarith [hx.1]
          have hy0 : 0 < y := by linarith [hy.1]
          have : 1 / y - 1 / x = (x - y) / (x * y) := by field_simp [hx0.ne', hy0.ne']
          rw [this, abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm x y, one_mul]
          exact div_le_self (abs_nonneg _) (by nlinarith [hx.1, hy.1])⟩
      have hibp := TINT_COR_00021_integration_by_parts_ac hR hF_ac hG_ac
      have hL1_lhs : ∀ (d1 : DecidablePred (· ∈ Set.Icc 1 R \ { t ∈ Set.Icc 1 R | ¬ ∃ L : ℝ, HasDerivAt (fun s => 1 / s) L t })),
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 1 R)
            (ofRealFun (fun x => (-TINT_DEF_00013_cos x) *
              (@ite ℝ _ (d1 x) (deriv (fun s => 1 / s) x) 0))) =
            TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 1 R) (ofRealFun g) := by
        intro d1
        have hgd_Icc : ∀ x ∈ Set.Icc 1 R, HasDerivAt (fun s : ℝ => 1 / s) (-(1 / x ^ 2)) x := fun x hx => by
          simpa only [one_div, neg_inv] using (hasDerivAt_inv (by linarith [hx.1] : x ≠ 0))
        unfold TINT_DEF_00028_l1IntegralOn; congr 1; ext x; by_cases hx : x ∈ Set.Icc 1 R
        · have hd := hgd_Icc x hx
          rw [mulMeasure_indicator_pos hx, mulMeasure_indicator_pos hx]
          have hmem : x ∈ Set.Icc 1 R \ { t ∈ Set.Icc 1 R | ¬ ∃ L : ℝ, HasDerivAt (fun s => 1 / s) L t } :=
            ⟨hx, fun h => h.2 ⟨_, hd⟩⟩
          simp only [ofRealFun, if_pos hmem, hd.deriv, g, if_pos hx.1]
          congr 1; ring
        · rw [mulMeasure_indicator_neg hx, mulMeasure_indicator_neg hx]
      have hL1_rhs : ∀ (d2 : DecidablePred (· ∈ Set.Icc 1 R \ { t ∈ Set.Icc 1 R | ¬ ∃ L : ℝ, HasDerivAt (fun s => -TINT_DEF_00013_cos s) L t })),
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 1 R)
            (ofRealFun (fun x =>
              (@ite ℝ _ (d2 x) (deriv (fun s => -TINT_DEF_00013_cos s) x) 0) * (1 / x))) =
            TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 1 R) (ofRealFun d) := by
        intro d2
        unfold TINT_DEF_00028_l1IntegralOn; congr 1; ext x; by_cases hx : x ∈ Set.Icc 1 R
        · have hd : HasDerivAt (fun s => -TINT_DEF_00013_cos s) (TINT_DEF_00013_sin x) x :=
            (TINT_PRO_00021_deriv.2.2.2.2 x).neg.congr_deriv (by ring)
          have hmem : x ∈ Set.Icc 1 R \ { t ∈ Set.Icc 1 R | ¬ ∃ L : ℝ, HasDerivAt (fun s => -TINT_DEF_00013_cos s) L t } :=
            ⟨hx, fun h => h.2 ⟨_, hd⟩⟩
          have hxpos : 0 < x := by linarith [hx.1]
          rw [mulMeasure_indicator_pos hx, mulMeasure_indicator_pos hx]
          simp only [ofRealFun, if_pos hmem, hd.deriv, d, dirichletFun, if_pos hxpos]
          congr 1; ring
        · rw [mulMeasure_indicator_neg hx, mulMeasure_indicator_neg hx]
      have heq := hibp.2.2
      rw [hL1_lhs _, hL1_rhs _] at heq
      have hterm : (-TINT_DEF_00013_cos R) * (1 / R) - (-TINT_DEF_00013_cos 1) * (1 / 1) =
          TINT_DEF_00013_cos 1 - TINT_DEF_00013_cos R / R := by ring
      linarith [heq, hterm]
    have hcos_tend : Tendsto (fun R : ℝ => TINT_DEF_00013_cos R / R) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨max (1 : ℝ) (N : ℝ), fun R hR => ?_⟩
      have hRp : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left (1 : ℝ) (N : ℝ)) hR)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hRp]
      have h1 : 1 / R < ε := by
        rw [div_lt_iff₀ hRp]
        have := (div_lt_iff₀ hε).mp hN
        have hNR : (N : ℝ) ≤ R := le_trans (le_max_right (1 : ℝ) (N : ℝ)) hR
        nlinarith
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (TINT_PRO_00021_pythagorean R).2.2 (le_of_lt hRp)) h1
    refine Filter.Tendsto.congr' hev.symm ?_
    have hlim' : Tendsto (fun R : ℝ => I01 + (TINT_DEF_00013_cos 1 - TINT_DEF_00013_cos R / R -
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 1 R) (ofRealFun g)))
        atTop (𝓝 (I01 + (TINT_DEF_00013_cos 1 - 0 - Lg))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.sub hcos_tend).sub hg_lim)
    have hval_lim : I01 + (TINT_DEF_00013_cos 1 - 0 - Lg) = I01 + TINT_DEF_00013_cos 1 - Lg := by ring
    rwa [hval_lim] at hlim'
  -- Parte B: No integrabilidad absoluta `d ∉ ℒ¹([0, +∞))`
  have hnot_L1 : ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun d x) (extIndicator (Set.Ici 0) x)) := by
    intro hL1
    have hfin := ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hL1).2
    obtain ⟨B, hB_nn, hB_eq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
    have hsin_k_pi : ∀ k : ℕ, TINT_DEF_00013_sin ((k : ℝ) * π) = 0 := fun k =>
      (TINT_PRO_00021_pi_and_zeros.2.2.2.2.2 k).1
    have hcos_k_pi : ∀ k : ℕ, TINT_DEF_00013_cos ((k : ℝ) * π) = (-1 : ℝ) ^ k := fun k =>
      (TINT_PRO_00021_pi_and_zeros.2.2.2.2.2 k).2
    have hsin_pi : TINT_DEF_00013_sin π = 0 := by simpa using hsin_k_pi 1
    have hcos_pi : TINT_DEF_00013_cos π = -1 := by simpa using hcos_k_pi 1
    have hblock : ∀ k : ℕ, 1 ≤ k →
        ofReal (2 / (((k : ℝ) + 1) * π)) ≤
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
          (Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π)) (fun x => ofReal |d x|) := fun k hk => by
      have hkp : 0 < (k : ℝ) * π := by positivity
      have hlt : (k : ℝ) * π < ((k : ℝ) + 1) * π := by linarith
      have hsin_shift : ∀ x : ℝ, |TINT_DEF_00013_sin x| = |TINT_DEF_00013_sin (x - (k : ℝ) * π)| := fun x => by
        have h := (sin_cos_add_nat_pi (x - (k : ℝ) * π) k).1
        rw [show (x - (k : ℝ) * π) + (k : ℝ) * π = x by ring] at h
        rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hsin_nn : ∀ x ∈ Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π),
          |TINT_DEF_00013_sin x| = TINT_DEF_00013_sin (x - (k : ℝ) * π) := fun x hx => by
        rw [hsin_shift x]
        have h0 : 0 ≤ x - (k : ℝ) * π := by linarith [hx.1]
        have h1 : x - (k : ℝ) * π ≤ π := by linarith [hx.2]
        rcases eq_or_lt_of_le h0 with he | hpos
        · rw [← he, TINT_PRO_00021_deriv.2.1, abs_zero]
        · rcases eq_or_lt_of_le h1 with he | hlt'
          · rw [he, hsin_pi, abs_zero]
          · exact abs_of_pos (sin_pos_on_Ioo_pi hpos hlt')
      have hval_sin : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D
          (Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π)) (fun x => TINT_DEF_00013_sin (x - (k : ℝ) * π)) = 2 := by
        have hc : ContinuousOn (fun x => TINT_DEF_00013_sin (x - (k : ℝ) * π))
            (Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π)) := fun x _ =>
          (show HasDerivAt (fun t => TINT_DEF_00013_sin (t - (k : ℝ) * π)) (TINT_DEF_00013_cos (x - (k : ℝ) * π)) x from by
            have h := (TINT_PRO_00021_deriv.2.2.2.1 (x - (k : ℝ) * π)).comp x ((hasDerivAt_id x).sub_const _)
            exact h.congr_deriv (mul_one _)).continuousAt.continuousWithinAt
        have hr := (TINT_THM_00008_continuous_integrable hlt hc).1
        rw [(TINT_THM_00032_riemann_subset_lebesgue hlt hr).2.2]
        have hftc := TINT_THM_00010_ftc2 hr
          (fun x _ => (((TINT_PRO_00021_deriv.2.2.2.2 (x - (k : ℝ) * π)).comp x
            ((hasDerivAt_id x).sub_const _)).neg).continuousAt.continuousWithinAt)
          (fun x _ => (((TINT_PRO_00021_deriv.2.2.2.2 (x - (k : ℝ) * π)).comp x
            ((hasDerivAt_id x).sub_const _)).neg).congr_deriv (by ring))
        rw [hftc]; change -TINT_DEF_00013_cos (((k : ℝ) + 1) * π - (k : ℝ) * π) - (-TINT_DEF_00013_cos ((k : ℝ) * π - (k : ℝ) * π)) = 2
        rw [show ((k : ℝ) + 1) * π - (k : ℝ) * π = π by ring, sub_self, hcos_pi, TINT_PRO_00021_deriv.2.2.1]; ring
      have hI_eq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
          (Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π))
          (fun x => ofReal (TINT_DEF_00013_sin (x - (k : ℝ) * π))) = ofReal 2 := by
        have hIcc_eq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
            (Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π))
            (fun x => ofReal (TINT_DEF_00013_sin (x - (k : ℝ) * π))) = ofReal 2 := by
          have hnn : ∀ x ∈ Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π),
              0 ≤ TINT_DEF_00013_sin (x - (k : ℝ) * π) := fun x hx => by
            rw [← hsin_nn x hx]; exact abs_nonneg _
          have hfin_s : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
              (Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π))
              (fun x => ofReal (TINT_DEF_00013_sin (x - (k : ℝ) * π))) < posInf := by
            refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _
              (TINT_DEF_00024_nnIndicator (Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π)))).1 fun x => by
                by_cases hx : x ∈ Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π)
                · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
                  rw [ofReal_of_nonneg (hnn x hx)]
                  show TINT_DEF_00013_sin (x - (k : ℝ) * π) ≤ 1
                  exact le_trans (le_abs_self _) (TINT_PRO_00021_pythagorean _).2.1
                · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; exact zero_le _) ?_
            rw [show (TINT_DEF_00024_nnIndicator (Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π)) : ℝ → TINT_DEF_00015_NNExtReal) =
                  fun x => ofReal (TINT_DEF_00024_indicator (Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π)) x) from by
                    funext x; by_cases hx : x ∈ Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π)
                    · simp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_indicator, if_pos hx, ofReal_of_nonneg zero_le_one]; rfl
                    · simp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_indicator, if_neg hx]; exact (ofReal_of_nonneg le_rfl).symm,
                nnIntegral_nnIndicator_1D (AbsoluteObstruction.lebesgue1D_Icc_mem_and_vol (le_of_lt hlt)).1,
                (AbsoluteObstruction.lebesgue1D_Icc_mem_and_vol (le_of_lt hlt)).2,
                ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt hlt))]
            exact finite_lt_posInf _ _
          have htoR := l1IntegralOn_Icc_eq_ofReal_zero_nonneg hnn
          change l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D _ _ = _ at htoR
          rw [hval_sin] at htoR
          cases hv : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
              (Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π))
              (fun x => ofReal (TINT_DEF_00013_sin (x - (k : ℝ) * π))) with
          | posInf => rw [hv] at hfin_s; exact (lt_irrefl _ hfin_s).elim
          | finite r hr =>
            rw [hv, toReal_finite] at htoR
            rw [ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact ext_finite htoR.symm
        rw [← hIcc_eq]
        exact (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2
          ⟨{(k : ℝ) * π}, (lebesgue1D_singleton_zero _).1, (lebesgue1D_singleton_zero _).2, fun x hx => by
            have hne : x ≠ (k : ℝ) * π := by simpa using hx
            have hiff : x ∈ Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π) ↔
                x ∈ Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π) :=
              ⟨fun ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩, fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩⟩
            by_cases hmem : x ∈ Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π)
            · simp only [TINT_DEF_00024_nnIndicator, if_pos (hiff.mpr hmem), if_pos hmem]
            · simp only [TINT_DEF_00024_nnIndicator, if_neg (mt hiff.mp hmem), if_neg hmem]⟩
      have hmul_eq : ofReal (2 / (((k : ℝ) + 1) * π)) =
          ofReal (1 / (((k : ℝ) + 1) * π)) * ofReal 2 := by
        rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity),
            ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact ext_finite (by ring)
      have hhom := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
        (nnMulIndicator (Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π))
          (fun x => ofReal (TINT_DEF_00013_sin (x - (k : ℝ) * π))))
        (nnMulIndicator (Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π))
          (fun x => ofReal |d x|))).2.2.1 (1 / (((k : ℝ) + 1) * π)) (by positivity)
      rw [hmul_eq, ← hI_eq]
      have hLHS : ofReal (1 / (((k : ℝ) + 1) * π)) *
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
            (Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π))
            (fun x => ofReal (TINT_DEF_00013_sin (x - (k : ℝ) * π))) =
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun x => ofReal (1 / (((k : ℝ) + 1) * π)) *
              nnMulIndicator (Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π))
                (fun x => ofReal (TINT_DEF_00013_sin (x - (k : ℝ) * π))) x) := by
        unfold TINT_DEF_00026_nnIntegralOn; exact hhom.symm
      rw [hLHS]
      exact (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
        by_cases hx : x ∈ Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π)
        · have hxpos : 0 < x := lt_trans hkp hx.1
          dsimp only [nnMulIndicator]
          simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, d, dirichletFun, if_pos hxpos]
          rw [abs_div, abs_of_pos hxpos, hsin_nn x ⟨le_of_lt hx.1, hx.2⟩,
              ofReal_of_nonneg (by positivity),
              ofReal_of_nonneg (by rw [← hsin_nn x ⟨le_of_lt hx.1, hx.2⟩]; exact abs_nonneg _),
              ofReal_of_nonneg (div_nonneg (by rw [← hsin_nn x ⟨le_of_lt hx.1, hx.2⟩]; exact abs_nonneg _) (le_of_lt hxpos))]
          show (1 / (((k : ℝ) + 1) * π)) * TINT_DEF_00013_sin (x - (k : ℝ) * π) ≤
            TINT_DEF_00013_sin (x - (k : ℝ) * π) / x
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (by rw [← hsin_nn x ⟨le_of_lt hx.1, hx.2⟩]; exact abs_nonneg _)
            hxpos hx.2
        · rw [nnMulIndicator_neg hx, mul_zero]; exact zero_le _
    -- Sumar `k = 1..m`
    have hsum_bd : ∀ m : ℕ, 1 ≤ m → (2 / π) * ∑ k ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (k + 1) ≤ B := fun m hm => by
      have hdisj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
          Disjoint (Set.Ioc ((k₁ : ℝ) * π) (((k₁ : ℝ) + 1) * π))
                   (Set.Ioc ((k₂ : ℝ) * π) (((k₂ : ℝ) + 1) * π)) := fun k₁ k₂ hne =>
        Set.disjoint_left.mpr fun x h1 h2 => by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : ((k₁ : ℝ) + 1) ≤ k₂ := by exact_mod_cast hlt
            nlinarith [h1.2, h2.1]
          · have : ((k₂ : ℝ) + 1) ≤ k₁ := by exact_mod_cast hgt
            nlinarith [h2.2, h1.1]
      have hsum_nn : ∑ k ∈ Finset.Icc (1 : ℕ) m, ofReal (2 / (((k : ℝ) + 1) * π)) ≤
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun x => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun d x) (extIndicator (Set.Ici 0) x))) := by
        calc ∑ k ∈ Finset.Icc (1 : ℕ) m, ofReal (2 / (((k : ℝ) + 1) * π))
            ≤ ∑ k ∈ Finset.Icc (1 : ℕ) m,
                TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
                  (Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π)) (fun x => ofReal |d x|) :=
              Finset.sum_le_sum fun k hk => hblock k (Finset.mem_Icc.mp hk).1
          _ = TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
                (fun x => TINT_DEF_00016_extSeries fun k =>
                  if 1 ≤ k ∧ k ≤ m then
                    nnMulIndicator (Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π))
                      (fun t => ofReal |d t|) x
                  else 0) := by
              have hbl := (TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D
                (fun k x => if 1 ≤ k ∧ k ≤ m then
                    nnMulIndicator (Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π))
                      (fun t => ofReal |d t|) x else 0)
                (fun k => by
                  by_cases hk : 1 ≤ k ∧ k ≤ m
                  · simp only [if_pos hk]
                    have hc : ContinuousOn (fun t => |d t|) (Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π)) :=
                      (hd_cont.mono fun t ht => by
                        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
                        have ht1 : (k : ℝ) * π ≤ t := ht.1
                        exact le_of_lt (lt_of_lt_of_le (mul_pos (by linarith) hπ_pos) ht1)).abs
                    intro r; have hmr := realMeasurable_continuousOn_Ioc (hc.mono Set.Ioc_subset_Icc_self) r
                    convert hmr using 1; ext x; by_cases hx : x ∈ Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π)
                    · change (TINT_DEF_00015_ExtReal.finite r < (nnMulIndicator _ _ x).toExtReal) ↔
                        (TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π) then |d x| else 0))
                      rw [nnMulIndicator_pos hx, ofReal_of_nonneg (abs_nonneg _), if_pos hx]; rfl
                    · change (TINT_DEF_00015_ExtReal.finite r < (nnMulIndicator _ _ x).toExtReal) ↔
                        (TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π) then |d x| else 0))
                      rw [nnMulIndicator_neg hx, if_neg hx]; rfl
                  · simp only [if_neg hk]; exact extMeasurable_const _ _)).2
              rw [hbl, extSeries_eq_finset_sum_of_vanish (m := m + 1) (fun k hk => by
                have hnot : ¬ (1 ≤ k ∧ k ≤ m) := fun h => by omega
                simp only [if_neg hnot]; exact nnIntegral_zero_1D)]
              rw [← Finset.sum_subset (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
                (fun k _ hk => by
                  have hnot : ¬ (1 ≤ k ∧ k ≤ m) := fun h => hk (Finset.mem_Icc.mpr h)
                  simp only [if_neg hnot]; exact nnIntegral_zero_1D)]
              exact Finset.sum_congr rfl fun k hk => by simp only [if_pos (Finset.mem_Icc.mp hk)]; rfl
          _ ≤ _ := (TINT_PRO_00032_mono_homog_null _ _ _).1 fun x => by
              rw [extSeries_eq_finset_sum_of_vanish (m := m + 1) (fun k hk => by
                have hnot : ¬ (1 ≤ k ∧ k ≤ m) := fun h => by omega
                simp only [if_neg hnot])]
              by_cases hex : ∃ k, (1 ≤ k ∧ k ≤ m) ∧ x ∈ Set.Ioc ((k : ℝ) * π) (((k : ℝ) + 1) * π)
              · obtain ⟨k₀, hk₀, hxk₀⟩ := hex
                rw [Finset.sum_eq_single k₀]
                · have hx0 : x ∈ Set.Ici (0 : ℝ) := by
                    have h1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀.1
                    exact le_of_lt (lt_of_lt_of_le (mul_pos (by linarith) hπ_pos) (le_of_lt hxk₀.1))
                  rw [if_pos hk₀, nnMulIndicator_pos hxk₀, extAbs_mulIndicator_pos hx0]
                  exact le_of_eq (by
                    change ofReal |d x| = extAbs (TINT_DEF_00015_ExtReal.finite (d x))
                    rw [Chapter6.DominatedConvergence.extAbs_finite])
                · intro k _ hne
                  by_cases hk : 1 ≤ k ∧ k ≤ m
                  · have hnot := Set.disjoint_left.mp (hdisj k₀ k (Ne.symm hne)) hxk₀
                    rw [if_pos hk, nnMulIndicator_neg hnot]
                  · rw [if_neg hk]
                · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀.2))).elim
              · push Not at hex
                rw [Finset.sum_eq_zero fun k _ => by
                  by_cases hk : 1 ≤ k ∧ k ≤ m
                  · rw [if_pos hk, nnMulIndicator_neg (hex k hk)]
                  · rw [if_neg hk]]
                exact zero_le _
      rw [hB_eq] at hsum_nn
      have hfin_sum : ∑ k ∈ Finset.Icc (1 : ℕ) m, ofReal (2 / (((k : ℝ) + 1) * π)) =
          ofReal (∑ k ∈ Finset.Icc (1 : ℕ) m, 2 / (((k : ℝ) + 1) * π)) := by
        induction (Finset.Icc (1 : ℕ) m) using Finset.induction with
        | empty => simp only [Finset.sum_empty]; exact (ofReal_of_nonneg le_rfl).symm
        | insert k s hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, ih,
              ofReal_add_nn (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)]
      rw [hfin_sum, ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at hsum_nn
      have hle : ∑ k ∈ Finset.Icc (1 : ℕ) m, 2 / (((k : ℝ) + 1) * π) ≤ B := hsum_nn
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.Icc (1 : ℕ) m, (2 / π) * ((1 : ℝ) / ((k : ℝ) + 1))
          = ∑ k ∈ Finset.Icc (1 : ℕ) m, 2 / (((k : ℝ) + 1) * π) :=
            Finset.sum_congr rfl fun k _ => by field_simp [hπ_pos.ne']
        _ ≤ B := hle
    apply not_summable_harmonic_local
    refine ⟨1 + max 0 (π / 2 * B), fun m hm => ?_⟩
    by_cases hm1 : m = 1
    · subst hm1; simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]; linarith [le_max_left 0 (π / 2 * B)]
    · have hsplit : Finset.Icc (1 : ℕ) m = {1} ∪ Finset.Icc (2 : ℕ) m := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj_1 : Disjoint ({1} : Finset ℕ) (Finset.Icc (2 : ℕ) m) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          rw [Finset.mem_singleton] at h1; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hsplit, Finset.sum_union hdisj_1, Finset.sum_singleton, Nat.cast_one, div_one]
      have hshift : ∑ k ∈ Finset.Icc (2 : ℕ) m, (1 : ℝ) / (k : ℝ) =
          ∑ k ∈ Finset.Icc (1 : ℕ) (m - 1), (1 : ℝ) / ((k : ℝ) + 1) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ h1 k₂ h2 he; have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
        · intro k hk; have := Finset.mem_Icc.mp hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; have := Finset.mem_Icc.mp hk; congr 1
          rw [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (by omega : k - 1 + 1 = k)]
      rw [hshift]
      have hb := hsum_bd (m - 1) (by omega)
      have hmul : ∑ k ∈ Finset.Icc (1 : ℕ) (m - 1), (1 : ℝ) / ((k : ℝ) + 1) ≤ π / 2 * B := by
        have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ π / 2)
        have hinv : (π / 2) * (2 / π) = 1 := by field_simp [hπ_pos.ne']
        rw [← mul_assoc, hinv, one_mul] at this; exact this
      linarith [le_max_right 0 (π / 2 * B)]
  exact ⟨hex_lim, hnot_L1⟩

/-- `TINT-CEX-00034` (Parte 2): La escalera armónica alternada converge condicionalmente en `0⁺`
con valor exacto `1 - ln 2`. -/
theorem TINT_CEX_00034_harmonic_staircase_cond_conv :
    TINT_DEF_00050_HasImproperLeft (a := 0) (b := 1) harmonicStaircase (1 - TINT_LEM_00011_ln 2) ∧
    TINT_DEF_00050_IsCondConvLeft (a := 0) (b := 1) harmonicStaircase := by
  let f := harmonicStaircase
  let E : ℕ → Set ℝ := fun k => Set.Ioc (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1))
  have hE_m : ∀ k, E k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k =>
    (lebesgue1D_Ioc_mem_and_vol (one_div_le_one_div_of_le (by positivity) (by linarith))).1
  have hE_vol : ∀ k, TINT_DEF_00022_lebesgueMeasure1D (E k) =
      ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := fun k => by
    rw [(lebesgue1D_Ioc_mem_and_vol (one_div_le_one_div_of_le (by positivity) (by linarith))).2]
    congr 1; field_simp; ring
  have hE_val : ∀ k x, x ∈ E k → f x = (-1 : ℝ) ^ k * ((k : ℝ) + 1) := fun k x hx => by
    have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨lt_trans (by positivity) hx.1, le_trans hx.2 (div_le_self zero_le_one (by linarith))⟩
    have hfl : Nat.floor (1 / x) = k + 1 := by
      rw [Nat.floor_eq_iff (div_nonneg zero_le_one (le_of_lt hxIoc.1))]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hxIoc.1]; push_cast
        have h := mul_le_mul_of_nonneg_left hx.2 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
        have h1 : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp
        linarith
      · push_cast
        have h := mul_lt_mul_of_pos_left hx.1 (by positivity : (0 : ℝ) < (k : ℝ) + 2)
        have h2 : (1 : ℝ) < ((k : ℝ) + 2) * x := by
          have h1 : ((k : ℝ) + 2) * (1 / ((k : ℝ) + 2)) = 1 := by field_simp
          linarith
        rw [div_lt_iff₀ hxIoc.1]; linarith
    simp only [f, harmonicStaircase, if_pos hxIoc, hfl, Nat.add_sub_cancel]
    push_cast; rfl
  have hE_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (E k₁) (E k₂) := fun k₁ k₂ hne =>
    Set.disjoint_left.mpr fun x h1 h2 => by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast (by omega : k₁ + 2 ≤ k₂ + 1)
        have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k₁ : ℝ) + 2) hle
        linarith [h1.1, h2.2]
      · have hle : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) + 1 := by exact_mod_cast (by omega : k₂ + 2 ≤ k₁ + 1)
        have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k₂ : ℝ) + 2) hle
        linarith [h2.1, h1.2]
  have hE_cov : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∃ k : ℕ, x ∈ E k := fun x hx => by
    have hfl_ge : 1 ≤ Nat.floor (1 / x) :=
      Nat.le_floor (by rw [Nat.cast_one]; exact (le_div_iff₀ hx.1).mpr (by linarith [hx.2]))
    let k := Nat.floor (1 / x) - 1
    refine ⟨k, ?_, ?_⟩
    · have hk2 : (k : ℝ) + 2 = (Nat.floor (1 / x) : ℝ) + 1 := by
        exact_mod_cast (by omega : k + 2 = Nat.floor (1 / x) + 1)
      have hkp : 0 < (k : ℝ) + 2 := by positivity
      rw [hk2, div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hx.1).mp (Nat.lt_floor_add_one (1 / x)); linarith
    · have hk1 : (k : ℝ) + 1 = (Nat.floor (1 / x) : ℝ) := by
        exact_mod_cast (by omega : k + 1 = Nat.floor (1 / x))
      rw [hk1, le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hx.1).mp (Nat.floor_le (div_nonneg zero_le_one (le_of_lt hx.1))); linarith
  -- Paso 1: `∑_{n=0}^{∞} (-1)^n / (n + 1) = ln 2`
  have hln2_series : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n / ((n : ℝ) + 1))
      atTop (𝓝 (TINT_LEM_00011_ln 2)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun M hM => ?_⟩
    have hln := TINT_LEM_00011_ln_properties
    have hgeom : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        1 / (1 + t) - ∑ n ∈ Finset.range M, (-t) ^ n = (-t) ^ M / (1 + t) := fun t ht => by
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have hmul : ∀ m : ℕ, (1 + t) * ∑ n ∈ Finset.range m, (-t) ^ n = 1 - (-t) ^ m := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      specialize hmul M
      field_simp [hpos.ne']; linarith
    have hint_lhs : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
        (fun t : ℝ => 1 / (1 + t)) = TINT_LEM_00011_ln 2 := by
      have hc : ContinuousOn (fun t : ℝ => 1 / (1 + t)) (Set.Icc 0 1) :=
        continuousOn_const.div (continuous_const.add continuous_id).continuousOn fun t ht => by linarith [ht.1]
      have hr := (TINT_THM_00008_continuous_integrable zero_lt_one hc).1
      rw [(TINT_THM_00032_riemann_subset_lebesgue zero_lt_one hr).2.2]
      have hftc := TINT_THM_00010_ftc2 hr
        (fun t ht => ((hln.2.2.2.2.2 (1 + t) (by linarith [ht.1])).comp t
          ((hasDerivAt_id t).const_add 1)).continuousAt.continuousWithinAt)
        (fun t ht => ((hln.2.2.2.2.2 (1 + t) (by linarith [ht.1])).comp t
          ((hasDerivAt_id t).const_add 1)).congr_deriv (by simp [one_div]))
      rw [hftc]; change TINT_LEM_00011_ln (1 + 1) - TINT_LEM_00011_ln (1 + 0) = _
      rw [show (1 : ℝ) + 1 = 2 by norm_num, add_zero, hln.2.2.1, sub_zero]
    have hint_poly : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
        (fun t : ℝ => ∑ n ∈ Finset.range M, (-t) ^ n) =
        ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
      have hc : ContinuousOn (fun t : ℝ => ∑ n ∈ Finset.range M, (-t) ^ n) (Set.Icc 0 1) :=
        (continuous_finsetSum _ fun n _ => (continuous_neg.pow n)).continuousOn
      have hr := (TINT_THM_00008_continuous_integrable zero_lt_one hc).1
      rw [(TINT_THM_00032_riemann_subset_lebesgue zero_lt_one hr).2.2]
      let P : ℝ → ℝ := fun t => ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * t ^ (n + 1) / ((n : ℝ) + 1)
      have hPd : ∀ t : ℝ, HasDerivAt P (∑ n ∈ Finset.range M, (-t) ^ n) t := fun t => by
        have h := HasDerivAt.fun_sum (u := Finset.range M) fun n _ =>
          (((hasDerivAt_pow_local (n + 1) t).const_mul ((-1 : ℝ) ^ n)).div_const ((n : ℝ) + 1)).congr_deriv (by
            have hn : (n : ℝ) + 1 ≠ 0 := by positivity
            change (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) * t ^ n) / ((n : ℝ) + 1) = (-t) ^ n
            rw [Nat.cast_add, Nat.cast_one, show -t = (-1 : ℝ) * t by ring, mul_pow]
            field_simp [hn])
        exact h
      have hftc := TINT_THM_00010_ftc2 hr (fun t _ => (hPd t).continuousAt.continuousWithinAt)
        (fun t _ => hPd t)
      rw [hftc]; change P 1 - P 0 = _
      simp only [P, one_pow, mul_one,
        zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, Finset.sum_const_zero, sub_zero]
    have hrem : |TINT_LEM_00011_ln 2 - ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n / ((n : ℝ) + 1)| ≤
        1 / ((M : ℝ) + 1) := by
      rw [← hint_lhs, ← hint_poly]
      have h1c : ContinuousOn (fun t : ℝ => 1 / (1 + t)) (Set.Icc 0 1) :=
        continuousOn_const.div (continuous_const.add continuous_id).continuousOn fun t ht => by linarith [ht.1]
      have h1r := (TINT_THM_00008_continuous_integrable zero_lt_one h1c).1
      have h2c : ContinuousOn (fun t : ℝ => ∑ n ∈ Finset.range M, (-t) ^ n) (Set.Icc 0 1) :=
        (continuous_finsetSum _ fun n _ => (continuous_neg.pow n)).continuousOn
      have h2r := (TINT_THM_00008_continuous_integrable zero_lt_one h2c).1
      have h3c : ContinuousOn (fun t : ℝ => (-t) ^ M / (1 + t)) (Set.Icc 0 1) :=
        (continuous_neg.pow M).continuousOn.div (continuous_const.add continuous_id).continuousOn
          fun t ht => ne_of_gt (by linarith [ht.1] : (0 : ℝ) < 1 + t)
      have h3r := (TINT_THM_00008_continuous_integrable zero_lt_one h3c).1
      rw [(TINT_THM_00032_riemann_subset_lebesgue zero_lt_one h1r).2.2,
          (TINT_THM_00032_riemann_subset_lebesgue zero_lt_one h2r).2.2]
      have h1L := (TINT_THM_00032_riemann_subset_lebesgue zero_lt_one h1r).2.1
      have h2L := (TINT_THM_00032_riemann_subset_lebesgue zero_lt_one h2r).2.1
      have h3L := (TINT_THM_00032_riemann_subset_lebesgue zero_lt_one h3r).2.1
      have heq_f : TINT_NOT_00002_integral zero_lt_one (fun t : ℝ => 1 / (1 + t)) -
          TINT_NOT_00002_integral zero_lt_one (fun t : ℝ => ∑ n ∈ Finset.range M, (-t) ^ n) =
          TINT_NOT_00002_integral zero_lt_one (fun t : ℝ => (-t) ^ M / (1 + t)) := by
        rw [← (TINT_THM_00032_riemann_subset_lebesgue zero_lt_one h1r).2.2,
            ← (TINT_THM_00032_riemann_subset_lebesgue zero_lt_one h2r).2.2,
            ← (TINT_THM_00032_riemann_subset_lebesgue zero_lt_one h3r).2.2]
        have hlin := (TINT_PRO_00033_linearity TINT_DEF_00022_lebesgueMeasure1D h1L h2L 1 (-1)).2
        have hfun : TINT_DEF_00028_l1Add
            (fun t => extSmul 1 (ofRealFun (fun x : ℝ => (1 / (1 + x)) * TINT_DEF_00024_indicator (Set.Icc 0 1) x) t))
            (fun t => extSmul (-1) (ofRealFun (fun x : ℝ => (∑ n ∈ Finset.range M, (-x) ^ n) * TINT_DEF_00024_indicator (Set.Icc 0 1) x) t)) =
            ofRealFun (fun x : ℝ => ((-x) ^ M / (1 + x)) * TINT_DEF_00024_indicator (Set.Icc 0 1) x) := by
          ext t; by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · simp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, TINT_DEF_00024_indicator, if_pos ht, mul_one]
            exact congrArg TINT_DEF_00015_ExtReal.finite (by linarith [hgeom t ht])
          · simp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, TINT_DEF_00024_indicator, if_neg ht, mul_zero]
            exact congrArg TINT_DEF_00015_ExtReal.finite (by ring)
        have h1eq : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) (fun t : ℝ => 1 / (1 + t)) =
            TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D
              (ofRealFun (fun x : ℝ => (1 / (1 + x)) * TINT_DEF_00024_indicator (Set.Icc 0 1) x)) := by
          unfold l1IntegralOnR TINT_DEF_00028_l1IntegralOn; refine congrArg (TINT_DEF_00028_l1Integral _) (funext fun t => ?_); by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · rw [mulMeasure_indicator_pos ht]; simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos ht]; congr 1; exact (mul_one _).symm
          · rw [mulMeasure_indicator_neg ht]; simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg ht]
            exact congrArg TINT_DEF_00015_ExtReal.finite (mul_zero _).symm
        have h2eq : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) (fun t : ℝ => ∑ n ∈ Finset.range M, (-t) ^ n) =
            TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D
              (ofRealFun (fun x : ℝ => (∑ n ∈ Finset.range M, (-x) ^ n) * TINT_DEF_00024_indicator (Set.Icc 0 1) x)) := by
          unfold l1IntegralOnR TINT_DEF_00028_l1IntegralOn; refine congrArg (TINT_DEF_00028_l1Integral _) (funext fun t => ?_); by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · rw [mulMeasure_indicator_pos ht]; simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos ht]; congr 1; exact (mul_one _).symm
          · rw [mulMeasure_indicator_neg ht]; simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg ht]
            exact congrArg TINT_DEF_00015_ExtReal.finite (mul_zero _).symm
        have h3eq : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) (fun t : ℝ => (-t) ^ M / (1 + t)) =
            TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D
              (ofRealFun (fun x : ℝ => ((-x) ^ M / (1 + x)) * TINT_DEF_00024_indicator (Set.Icc 0 1) x)) := by
          unfold l1IntegralOnR TINT_DEF_00028_l1IntegralOn; refine congrArg (TINT_DEF_00028_l1Integral _) (funext fun t => ?_); by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · rw [mulMeasure_indicator_pos ht]; simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos ht]; congr 1; exact (mul_one _).symm
          · rw [mulMeasure_indicator_neg ht]; simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg ht]
            exact congrArg TINT_DEF_00015_ExtReal.finite (mul_zero _).symm
        rw [h1eq, h2eq, h3eq, ← hfun, hlin]; ring
      rw [heq_f, ← (TINT_THM_00032_riemann_subset_lebesgue zero_lt_one h3r).2.2]
      have htri := (TINT_PRO_00033_mono_and_triangle TINT_DEF_00022_lebesgueMeasure1D h3L h3L).2
      have h3eq' : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) (fun t : ℝ => (-t) ^ M / (1 + t)) =
          TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D
            (ofRealFun (fun x : ℝ => ((-x) ^ M / (1 + x)) * TINT_DEF_00024_indicator (Set.Icc 0 1) x)) := by
        unfold l1IntegralOnR TINT_DEF_00028_l1IntegralOn; refine congrArg (TINT_DEF_00028_l1Integral _) (funext fun t => ?_); by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · rw [mulMeasure_indicator_pos ht]; simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos ht]; congr 1; exact (mul_one _).symm
        · rw [mulMeasure_indicator_neg ht]; simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg ht, mul_zero]
      have htm_r := (TINT_THM_00008_continuous_integrable zero_lt_one (continuous_pow M).continuousOn).1
      have htm_val : TINT_NOT_00002_integral zero_lt_one (fun t : ℝ => t ^ M) = 1 / ((M : ℝ) + 1) := by
        have hftc := TINT_THM_00010_ftc2 htm_r
          (((continuous_pow (M + 1)).div_const ((M : ℝ) + 1)).continuousOn)
          (fun t _ => ((hasDerivAt_pow_local (M + 1) t).div_const ((M : ℝ) + 1)).congr_deriv (by
            have : (M : ℝ) + 1 ≠ 0 := by positivity
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [this]))
        rw [hftc]; change (1 : ℝ) ^ (M + 1) / ((M : ℝ) + 1) - (0 : ℝ) ^ (M + 1) / ((M : ℝ) + 1) = _
        simp [zero_pow (Nat.succ_ne_zero _)]
      have hdom := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
        (fun t => extAbs (ofRealFun (fun x : ℝ => ((-x) ^ M / (1 + x)) * TINT_DEF_00024_indicator (Set.Icc 0 1) x) t))
        (fun t => nnMulIndicator (Set.Icc 0 1) (fun x : ℝ => ofReal (x ^ M)) t)).1
        fun t => by
          by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · rw [nnMulIndicator_pos ht]
            simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos ht, mul_one,
              Chapter6.DominatedConvergence.extAbs_finite, ofReal_of_nonneg (pow_nonneg ht.1 M)]
            show max |(-t) ^ M / (1 + t)| 0 ≤ t ^ M
            rw [max_eq_left (abs_nonneg _), abs_div, abs_pow, abs_neg, abs_of_nonneg ht.1, abs_of_pos (by linarith [ht.1])]
            exact div_le_self (pow_nonneg ht.1 M) (by linarith [ht.1])
          · rw [nnMulIndicator_neg ht]
            simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg ht, mul_zero,
              Chapter6.DominatedConvergence.extAbs_finite, abs_zero]
            exact le_of_eq (ext_finite (max_self 0))
      have htm_nn : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
          (fun x : ℝ => ofReal (x ^ M)) = ofReal (1 / ((M : ℝ) + 1)) := by
        have htm_L1 := (TINT_THM_00032_riemann_subset_lebesgue zero_lt_one htm_r).2.1
        have htm_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
            (fun x : ℝ => ofReal (x ^ M)) < posInf := by
          have heq_p : (fun t => nnMulIndicator (Set.Icc 0 1) (fun x : ℝ => ofReal (x ^ M)) t) =
              fun t => extPosPart (ofRealFun (fun x : ℝ => x ^ M * TINT_DEF_00024_indicator (Set.Icc 0 1) x) t) := by
            funext t; by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
            · rw [nnMulIndicator_pos ht]
              simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos ht, mul_one,
                extPosPart, ofReal_of_nonneg (pow_nonneg ht.1 M)]
            · rw [nnMulIndicator_neg ht]
              simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg ht, mul_zero,
                extPosPart]
              exact ext_finite (max_self 0).symm
          change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun t => nnMulIndicator (Set.Icc 0 1) (fun x : ℝ => ofReal (x ^ M)) t) < posInf
          rw [heq_p]; exact htm_L1.2.1
        have htoR := l1IntegralOn_Icc_eq_ofReal_zero_nonneg (fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => pow_nonneg ht.1 M)
        change l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D _ _ = _ at htoR
        rw [(TINT_THM_00032_riemann_subset_lebesgue zero_lt_one htm_r).2.2, htm_val] at htoR
        cases hv : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
            (fun x : ℝ => ofReal (x ^ M)) with
        | posInf => rw [hv] at htm_fin; exact (lt_irrefl _ htm_fin).elim
        | finite v hv_nn =>
          rw [hv, toReal_finite] at htoR
          rw [ofReal_of_nonneg (by positivity)]
          exact ext_finite htoR.symm
      rw [h3eq']
      refine le_trans htri ?_
      rw [show TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
            (fun x : ℝ => ofReal (x ^ M)) = TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun t => nnMulIndicator (Set.Icc 0 1) (fun x : ℝ => ofReal (x ^ M)) t) from rfl]
        at htm_nn
      have hle' := le_trans hdom (le_of_eq htm_nn)
      have hfin_lhs : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun t => extAbs (ofRealFun (fun x : ℝ => ((-x) ^ M / (1 + x)) * TINT_DEF_00024_indicator (Set.Icc 0 1) x) t)) < posInf :=
        lt_of_le_of_lt hle' (by rw [ofReal_of_nonneg (by positivity)]; exact finite_lt_posInf _ _)
      have hle_r := toReal_le_toReal (by rw [ofReal_of_nonneg (by positivity)]; exact finite_lt_posInf _ _) hle'
      rw [ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1)), toReal_finite] at hle_r
      exact hle_r
    rw [Real.dist_eq, abs_sub_comm]
    refine lt_of_le_of_lt hrem ?_
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hN
    have hNM : (N : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  -- Paso 2: Integrabilidad local en `[ε, 1]` y valor exacto de la integral parcial
  have hval_eps : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      let N := Nat.floor (1 / ε) - 1
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc ε 1) x)) ∧
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc ε 1) (ofRealFun f) =
        (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 2)) +
        (-1 : ℝ) ^ N * ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) - ε) := fun ε hε => by
    have hfl_ge : 1 ≤ Nat.floor (1 / ε) :=
      Nat.le_floor (by rw [Nat.cast_one]; exact (le_div_iff₀ hε.1).mpr (by linarith [hε.2]))
    let N := Nat.floor (1 / ε) - 1
    have hε_in : ε ∈ E N := by
      refine ⟨?_, ?_⟩
      · have hN2 : (N : ℝ) + 2 = (Nat.floor (1 / ε) : ℝ) + 1 := by
          exact_mod_cast (by omega : N + 2 = Nat.floor (1 / ε) + 1)
        rw [hN2, div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε.1).mp (Nat.lt_floor_add_one (1 / ε)); linarith
      · have hN1 : (N : ℝ) + 1 = (Nat.floor (1 / ε) : ℝ) := by
          exact_mod_cast (by omega : N + 1 = Nat.floor (1 / ε))
        rw [hN1, le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ hε.1).mp (Nat.floor_le (div_nonneg zero_le_one (le_of_lt hε.1))); linarith
    -- `f 1_{[ε, 1]}` coincide con la función simple finita `∑_{k < N} (-1)^k (k+1) 1_{E k} + (-1)^N (N+1) 1_{[ε, 1/(N+1)]}`
    let g_step : ℝ → ℝ := fun x =>
      (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * ((k : ℝ) + 1) * TINT_DEF_00024_indicator (E k) x) +
      (-1 : ℝ) ^ N * ((N : ℝ) + 1) * TINT_DEF_00024_indicator (Set.Icc ε (1 / ((N : ℝ) + 1))) x
    have hconst_L1 : ∀ (c : ℝ) (A : Set ℝ), A ∈ TINT_DEF_00022_lebesgueSigma1D.sets →
        TINT_DEF_00022_lebesgueMeasure1D A < posInf →
        TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
          (ofRealFun (fun x => c * TINT_DEF_00024_indicator A x)) ∧
        TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D
          (ofRealFun (fun x => c * TINT_DEF_00024_indicator A x)) =
          c * (TINT_DEF_00022_lebesgueMeasure1D A).toReal := fun c A hAm hAfin => by
      have hm : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
          (ofRealFun (fun x => c * TINT_DEF_00024_indicator A x)) := by
        have h := (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D
          (extMeasurable_const _ (TINT_DEF_00015_ExtReal.finite c))
          (extMeasurable_indicator hAm)).2.2.1
        have hfun : ofRealFun (fun x => c * TINT_DEF_00024_indicator A x) =
            fun x => TINT_CNV_00002_mulMeasure (TINT_DEF_00015_ExtReal.finite c) (extIndicator A x) := by
          ext x; by_cases hx : x ∈ A
          · rw [mulMeasure_indicator_pos hx]; simp [ofRealFun, TINT_DEF_00024_indicator, hx]
          · rw [mulMeasure_indicator_neg hx]; simp [ofRealFun, TINT_DEF_00024_indicator, hx]
        rw [hfun]; exact h
      have hpos : (fun x => extPosPart (ofRealFun (fun y => c * TINT_DEF_00024_indicator A y) x)) =
          fun x => ofReal (max c 0) * TINT_DEF_00024_nnIndicator A x := by
        ext x; by_cases hx : x ∈ A
        · simp only [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one,
            extPosPart, ofReal_of_nonneg (le_max_right c 0)]
          rfl
        · simp only [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero,
            extPosPart, mul_zero]; exact ofReal_of_nonneg le_rfl
      have hneg : (fun x => extNegPart (ofRealFun (fun y => c * TINT_DEF_00024_indicator A y) x)) =
          fun x => ofReal (max (-c) 0) * TINT_DEF_00024_nnIndicator A x := by
        ext x; by_cases hx : x ∈ A
        · simp only [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one,
            extNegPart, ofReal_of_nonneg (le_max_right (-c) 0)]
          rfl
        · simp only [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero,
            extNegPart, neg_zero, mul_zero]; exact ofReal_of_nonneg le_rfl
      have hnn_ind_eq : TINT_DEF_00024_nnIndicator A = fun x => ofReal (TINT_DEF_00024_indicator A x) := by
        ext x; by_cases hx : x ∈ A
        · simp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_indicator, if_pos hx, ofReal_of_nonneg zero_le_one]; rfl
        · simp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_indicator, if_neg hx]; exact (ofReal_of_nonneg le_rfl).symm
      have hp_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => extPosPart (ofRealFun (fun y => c * TINT_DEF_00024_indicator A y) x)) =
          ofReal (max c 0) * TINT_DEF_00022_lebesgueMeasure1D A := by
        rw [hpos, (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
              (TINT_DEF_00024_nnIndicator A) (TINT_DEF_00024_nnIndicator A)).2.2.1 _ (le_max_right c 0),
            hnn_ind_eq, nnIntegral_nnIndicator_1D hAm]
      have hn_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => extNegPart (ofRealFun (fun y => c * TINT_DEF_00024_indicator A y) x)) =
          ofReal (max (-c) 0) * TINT_DEF_00022_lebesgueMeasure1D A := by
        rw [hneg, (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
              (TINT_DEF_00024_nnIndicator A) (TINT_DEF_00024_nnIndicator A)).2.2.1 _ (le_max_right (-c) 0),
            hnn_ind_eq, nnIntegral_nnIndicator_1D hAm]
      refine ⟨⟨hm, ?_, ?_⟩, ?_⟩
      · rw [hp_int]; cases hA : TINT_DEF_00022_lebesgueMeasure1D A with
        | posInf => rw [hA] at hAfin; exact (lt_irrefl _ hAfin).elim
        | finite r hr => rw [ofReal_of_nonneg (le_max_right c 0)]; exact finite_lt_posInf _ _
      · rw [hn_int]; cases hA : TINT_DEF_00022_lebesgueMeasure1D A with
        | posInf => rw [hA] at hAfin; exact (lt_irrefl _ hAfin).elim
        | finite r hr => rw [ofReal_of_nonneg (le_max_right (-c) 0)]; exact finite_lt_posInf _ _
      · unfold TINT_DEF_00028_l1Integral; rw [hp_int, hn_int]
        cases hA : TINT_DEF_00022_lebesgueMeasure1D A with
        | posInf => rw [hA] at hAfin; exact (lt_irrefl _ hAfin).elim
        | finite r hr =>
          rw [ofReal_of_nonneg (le_max_right c 0), ofReal_of_nonneg (le_max_right (-c) 0)]
          change max c 0 * r - max (-c) 0 * r = c * r
          by_cases hc : 0 ≤ c
          · rw [max_eq_left hc, max_eq_right (by linarith)]; ring
          · rw [max_eq_right (le_of_not_ge hc), max_eq_left (by linarith)]; ring
    have hsum_L1 : ∀ m : ℕ,
        TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
          (ofRealFun fun x => ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * ((k : ℝ) + 1) * TINT_DEF_00024_indicator (E k) x) ∧
        TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D
          (ofRealFun fun x => ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * ((k : ℝ) + 1) * TINT_DEF_00024_indicator (E k) x) =
          ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k / ((k : ℝ) + 2) := fun m => by
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        refine ⟨(TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨extMeasurable_const _ _, by
          rw [show (fun x : ℝ => extAbs (ofRealFun (fun _ => (0 : ℝ)) x)) = fun _ => 0 from
                funext fun _ => by rw [show ofRealFun (fun _ => (0 : ℝ)) _ = TINT_DEF_00015_ExtReal.finite 0 from rfl,
                  Chapter6.DominatedConvergence.extAbs_finite, abs_zero]; exact ofReal_of_nonneg le_rfl,
              nnIntegral_zero_1D]
          exact finite_lt_posInf 0 le_rfl⟩, ?_⟩
        unfold TINT_DEF_00028_l1Integral
        have hp : (fun x : ℝ => extPosPart (ofRealFun (fun _ => (0 : ℝ)) x)) = fun _ => 0 := by
          ext x; simp [extPosPart, ofRealFun, zero_def]
        have hn : (fun x : ℝ => extNegPart (ofRealFun (fun _ => (0 : ℝ)) x)) = fun _ => 0 := by
          ext x; simp [extNegPart, ofRealFun, zero_def]
        rw [hp, hn]
        rw [nnIntegral_zero_1D, (show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl), sub_self]
      | succ m ih =>
        have hkm := hconst_L1 ((-1 : ℝ) ^ m * ((m : ℝ) + 1)) (E m) (hE_m m)
          (by rw [hE_vol m, ofReal_of_nonneg (by positivity)]; exact finite_lt_posInf _ _)
        have hlin := TINT_PRO_00033_linearity TINT_DEF_00022_lebesgueMeasure1D ih.1 hkm.1 1 1
        have heq_f : TINT_DEF_00028_l1Add
            (fun x => extSmul 1 (ofRealFun (fun y => ∑ k ∈ Finset.range m,
              (-1 : ℝ) ^ k * ((k : ℝ) + 1) * TINT_DEF_00024_indicator (E k) y) x))
            (fun x => extSmul 1 (ofRealFun (fun y => (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
              TINT_DEF_00024_indicator (E m) y) x)) =
            ofRealFun (fun y => ∑ k ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ k * ((k : ℝ) + 1) * TINT_DEF_00024_indicator (E k) y) := by
          ext x; simp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, TINT_CNV_00002_mulMeasure,
            TINT_DEF_00015_mulPartial, one_mul, Finset.sum_range_succ]
        rw [heq_f] at hlin
        refine ⟨hlin.1, ?_⟩
        rw [hlin.2, ih.2, hkm.2, hE_vol m, ofReal_of_nonneg (by positivity), toReal_finite, Finset.sum_range_succ]
        simp only [one_mul]; congr 1
        have : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [this]
    have htail := hconst_L1 ((-1 : ℝ) ^ N * ((N : ℝ) + 1)) (Set.Icc ε (1 / ((N : ℝ) + 1)))
      (AbsoluteObstruction.lebesgue1D_Icc_mem_and_vol hε_in.2).1
      (by rw [(AbsoluteObstruction.lebesgue1D_Icc_mem_and_vol hε_in.2).2, ofReal_of_nonneg (sub_nonneg.mpr hε_in.2)]
          exact finite_lt_posInf _ _)
    have hlin := TINT_PRO_00033_linearity TINT_DEF_00022_lebesgueMeasure1D (hsum_L1 N).1 htail.1 1 1
    have hadd_eq : TINT_DEF_00028_l1Add
        (fun x => extSmul 1 (ofRealFun (fun y => ∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ k * ((k : ℝ) + 1) * TINT_DEF_00024_indicator (E k) y) x))
        (fun x => extSmul 1 (ofRealFun (fun y => (-1 : ℝ) ^ N * ((N : ℝ) + 1) *
          TINT_DEF_00024_indicator (Set.Icc ε (1 / ((N : ℝ) + 1))) y) x)) =
        ofRealFun g_step := by
      ext x; simp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, TINT_CNV_00002_mulMeasure,
        TINT_DEF_00015_mulPartial, one_mul, g_step]
    rw [hadd_eq] at hlin
    have hpt_eq : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc ε 1) x)) =
        ofRealFun g_step := by
      ext x
      by_cases hx : x ∈ Set.Icc ε 1
      · have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε.1 hx.1, hx.2⟩
        obtain ⟨k₀, hxk₀⟩ := hE_cov x hxIoc
        by_cases hklt : k₀ < N
        · have hnot_tail : x ∉ Set.Icc ε (1 / ((N : ℝ) + 1)) := fun ht => by
            have hle : (k₀ : ℝ) + 2 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : k₀ + 2 ≤ N + 1)
            have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k₀ : ℝ) + 2) hle
            linarith [hxk₀.1, ht.2]
          have hgval : g_step x = (-1 : ℝ) ^ k₀ * ((k₀ : ℝ) + 1) := by
            dsimp [g_step]; rw [TINT_DEF_00024_indicator, if_neg hnot_tail, mul_zero, add_zero]
            rw [Finset.sum_eq_single k₀]
            · simp [TINT_DEF_00024_indicator, hxk₀]
            · intro k _ hne
              have hnot := Set.disjoint_left.mp (hE_disj k₀ k (Ne.symm hne)) hxk₀
              simp [TINT_DEF_00024_indicator, hnot]
            · intro hn; exact (hn (Finset.mem_range.mpr hklt)).elim
          rw [mulMeasure_indicator_pos hx]; simp only [ofRealFun, hE_val k₀ x hxk₀, hgval]
        · have hk_eq : k₀ = N := by
            by_contra hne
            have hgt : N + 1 ≤ k₀ := by omega
            have hle : (N : ℝ) + 2 ≤ (k₀ : ℝ) + 1 := by exact_mod_cast (by omega : N + 2 ≤ k₀ + 1)
            have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 2) hle
            linarith [hε_in.1, hxk₀.2, hx.1]
          subst hk_eq
          have hin_tail : x ∈ Set.Icc ε (1 / ((N : ℝ) + 1)) := ⟨hx.1, hxk₀.2⟩
          have hgval : g_step x = (-1 : ℝ) ^ N * ((N : ℝ) + 1) := by
            dsimp [g_step]; rw [TINT_DEF_00024_indicator, if_pos hin_tail, mul_one]
            rw [Finset.sum_eq_zero fun k hk => by
              have hnot := Set.disjoint_left.mp (hE_disj N k (by have := Finset.mem_range.mp hk; omega)) hxk₀
              simp [TINT_DEF_00024_indicator, hnot]]
            ring
          rw [mulMeasure_indicator_pos hx]; simp only [ofRealFun, hE_val N x hxk₀, hgval]
      · have hnot_tail : x ∉ Set.Icc ε (1 / ((N : ℝ) + 1)) := fun ht =>
          hx ⟨ht.1, le_trans ht.2 (div_le_self zero_le_one (by linarith))⟩
        have hnot_E : ∀ k ∈ Finset.range N, x ∉ E k := fun k hk hxk => by
          have hklt := Finset.mem_range.mp hk
          have hle : (k : ℝ) + 2 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : k + 2 ≤ N + 1)
          have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 2) hle
          exact hx ⟨by linarith [hxk.1, h1, hε_in.2],
            le_trans hxk.2 (div_le_self zero_le_one (by linarith))⟩
        have hgval : g_step x = 0 := by
          dsimp [g_step]; rw [TINT_DEF_00024_indicator, if_neg hnot_tail, mul_zero, add_zero]
          exact Finset.sum_eq_zero fun k hk => by simp [TINT_DEF_00024_indicator, hnot_E k hk]
        rw [mulMeasure_indicator_neg hx]; simp only [ofRealFun, hgval]
    refine ⟨by rw [hpt_eq]; exact hlin.1, ?_⟩
    unfold TINT_DEF_00028_l1IntegralOn
    rw [hpt_eq, hlin.2, (hsum_L1 N).2, htail.2, (AbsoluteObstruction.lebesgue1D_Icc_mem_and_vol hε_in.2).2,
        ofReal_of_nonneg (sub_nonneg.mpr hε_in.2), toReal_finite]
    ring
  -- Paso 2b: Límite impropio `1 - ln 2`
  have hlim : TINT_DEF_00050_HasImproperLeft (a := 0) (b := 1) f (1 - TINT_LEM_00011_ln 2) := by
    refine ⟨zero_lt_one, fun ε hε => (hval_eps ε hε).1, ?_⟩
    have hshift : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 2))
        atTop (𝓝 (1 - TINT_LEM_00011_ln 2)) := by
      have h1 : Tendsto (fun N : ℕ => 1 - ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n / ((n : ℝ) + 1))
          atTop (𝓝 (1 - TINT_LEM_00011_ln 2)) :=
        tendsto_const_nhds.sub (hln2_series.comp (tendsto_add_atTop_nat 1))
      refine h1.congr fun N => ?_
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.cast_zero, zero_add, div_one]
      have hsum : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) + 1 : ℝ) =
          -(∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 2)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]; push_cast; ring
      rw [hsum]; ring
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hshift (η / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / η)
    let N₀ := max N₁ N₂ + 1
    refine ⟨1 / ((N₀ : ℝ) + 1), by positivity, fun ε hε hε0 => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hε0
    have hε_le1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hε0 (div_le_self zero_le_one (by linarith)))
    have hN_ge : N₀ ≤ Nat.floor (1 / ε) := by
      apply Nat.le_floor
      rw [le_div_iff₀ hε]
      have h1 : ε * ((N₀ : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (N₀ : ℝ) + 1)).mp hε0
      have h2 : (N₀ : ℝ) < (N₀ : ℝ) + 1 := by linarith
      nlinarith
    let N := Nat.floor (1 / ε) - 1
    have hN_ge1 : N₁ ≤ N := by dsimp [N, N₀] at hN_ge ⊢; omega
    have hN_ge2 : N₂ ≤ N := by dsimp [N, N₀] at hN_ge ⊢; omega
    have hclose1 := hN₁ N hN_ge1; rw [Real.dist_eq] at hclose1
    have hfl_ge : 1 ≤ Nat.floor (1 / ε) := by dsimp [N₀] at hN_ge; omega
    have hN1 : (N : ℝ) + 1 = (Nat.floor (1 / ε) : ℝ) := by
      exact_mod_cast (by omega : N + 1 = Nat.floor (1 / ε))
    have htail_lt : |(-1 : ℝ) ^ N * ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) - ε)| < η / 2 := by
      have hε_gt : 1 / ((N : ℝ) + 2) < ε := by
        have hN2 : (N : ℝ) + 2 = (Nat.floor (1 / ε) : ℝ) + 1 := by
          exact_mod_cast (by omega : N + 2 = Nat.floor (1 / ε) + 1)
        rw [hN2, div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (1 / ε)); linarith
      have hε_le : ε ≤ 1 / ((N : ℝ) + 1) := by
        rw [hN1, le_div_iff₀ (by positivity)]
        have hfl : (Nat.floor (1 / ε) : ℝ) ≤ 1 / ε := Nat.floor_le (div_nonneg zero_le_one (le_of_lt hε))
        have hmul : (Nat.floor (1 / ε) : ℝ) * ε ≤ 1 := (le_div_iff₀ hε).mp hfl
        linarith
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity), abs_of_nonneg (sub_nonneg.mpr hε_le)]
      have h1 : ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) - ε) < 1 / ((N : ℝ) + 2) := by
        have hmul : ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) = 1 := by field_simp
        have h2 : ((N : ℝ) + 1) * (1 / ((N : ℝ) + 2)) < ((N : ℝ) + 1) * ε :=
          mul_lt_mul_of_pos_left hε_gt (by positivity)
        have h3 : 1 - ((N : ℝ) + 1) / ((N : ℝ) + 2) = 1 / ((N : ℝ) + 2) := by field_simp; ring
        rw [mul_one_div] at h2
        linarith
      have h2 : 1 / ((N : ℝ) + 2) < η / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hN2' : 2 < (N₂ : ℝ) * η := (div_lt_iff₀ hη).mp hN₂
        have hN_r : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
        nlinarith
      linarith
    rw [(hval_eps ε ⟨hε, hε_le1⟩).2, Real.dist_eq]
    have htri := abs_add_le
      ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 2)) - (1 - TINT_LEM_00011_ln 2))
      ((-1 : ℝ) ^ N * ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) - ε))
    have hsum_eq : (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 2)) +
        (-1 : ℝ) ^ N * ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) - ε) - (1 - TINT_LEM_00011_ln 2) =
        ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 2)) - (1 - TINT_LEM_00011_ln 2)) +
        (-1 : ℝ) ^ N * ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) - ε) := by ring
    rw [hsum_eq]; linarith
  -- Paso 3: No integrabilidad absoluta `f ∉ ℒ¹([0, 1])`
  have hnot_L1 : ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc 0 1) x)) := by
    intro hL1
    have hfin := ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hL1).2
    obtain ⟨B, _, hB_eq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
    have hbd : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 2) ≤ B := fun m => by
      have hsum_nn : ∑ k ∈ Finset.range m, ofReal (1 / ((k : ℝ) + 2)) ≤
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun x => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc 0 1) x))) := by
        have hbl := (TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D
          (fun k x => if k < m then ofReal (((k : ℝ) + 1) * TINT_DEF_00024_indicator (E k) x) else 0)
          (fun k => by
            by_cases hk : k < m
            · simp only [if_pos hk]
              let sk := TINT_DEF_00024_SimpleNNFun.ofFinsetSum ({0} : Finset ℕ) (fun _ => (k : ℝ) + 1)
                (fun _ => E k) (fun _ _ => by positivity) (fun _ _ => hE_m k)
              have heq : (fun x => ofReal (((k : ℝ) + 1) * TINT_DEF_00024_indicator (E k) x)) = sk.toNNFun := by
                funext x
                have hind_nn : 0 ≤ TINT_DEF_00024_indicator (E k) x := by
                  unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num
                dsimp [TINT_DEF_00024_SimpleNNFun.toNNFun]
                rw [ofReal_of_nonneg (mul_nonneg (by positivity) hind_nn)]
                exact ext_finite (by simp [sk, TINT_DEF_00024_SimpleNNFun.ofFinsetSum])
              rw [heq]; exact sk.measurable
            · simp only [if_neg hk]; exact extMeasurable_const _ _)).2
        have hLHS : ∑ k ∈ Finset.range m, ofReal (1 / ((k : ℝ) + 2)) =
            TINT_DEF_00016_extSeries (fun k => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun x => if k < m then ofReal (((k : ℝ) + 1) * TINT_DEF_00024_indicator (E k) x) else 0)) := by
          rw [extSeries_eq_finset_sum_of_vanish (m := m) (fun k hk => by
            simp only [if_neg (not_lt.mpr hk)]; exact nnIntegral_zero_1D)]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm' : k < m := Finset.mem_range.mp hk
          simp only [if_pos hkm']
          have heq : (fun x => ofReal (((k : ℝ) + 1) * TINT_DEF_00024_indicator (E k) x)) =
              fun x => ofReal ((k : ℝ) + 1) * ofReal (TINT_DEF_00024_indicator (E k) x) := by
            have hind_nn : ∀ x : ℝ, 0 ≤ TINT_DEF_00024_indicator (E k) x := fun x => by
              unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num
            ext x; rw [ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
              ofReal_of_nonneg (hind_nn x),
              ofReal_of_nonneg (mul_nonneg (by positivity) (hind_nn x))]; rfl
          rw [heq, (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
                (fun x => ofReal (TINT_DEF_00024_indicator (E k) x))
                (fun x => ofReal (TINT_DEF_00024_indicator (E k) x))).2.2.1 _ (by positivity),
              nnIntegral_nnIndicator_1D (hE_m k), hE_vol k,
              ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity),
              ofReal_of_nonneg (by positivity)]
          change finite _ _ = finite _ _; congr 1
          have : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [this]
        rw [hLHS, ← hbl]
        refine (TINT_PRO_00032_mono_homog_null _ _ _).1 fun x => ?_
        rw [extSeries_eq_finset_sum_of_vanish (m := m) (fun k hk => by simp [if_neg (not_lt.mpr hk)])]
        by_cases hex : ∃ k < m, x ∈ E k
        · obtain ⟨k₀, hk₀, hxk₀⟩ := hex
          rw [Finset.sum_eq_single k₀]
          · have hxI : x ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨le_trans (by positivity) (le_of_lt hxk₀.1),
               le_trans hxk₀.2 (div_le_self zero_le_one (by linarith))⟩
            rw [if_pos hk₀, extAbs_mulIndicator_pos hxI]
            simp only [TINT_DEF_00024_indicator, if_pos hxk₀, mul_one, ofRealFun,
              Chapter6.DominatedConvergence.extAbs_finite, hE_val k₀ x hxk₀,
              abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos (by positivity : 0 < (k₀ : ℝ) + 1), ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ (k₀ : ℝ) + 1)]
            exact le_rfl
          · intro k hk hne
            have hnot := Set.disjoint_left.mp (hE_disj k₀ k (Ne.symm hne)) hxk₀
            simp only [if_pos (Finset.mem_range.mp hk), TINT_DEF_00024_indicator, if_neg hnot, mul_zero]
            exact ofReal_of_nonneg le_rfl
          · intro hn; exact (hn (Finset.mem_range.mpr hk₀)).elim
        · push Not at hex
          rw [Finset.sum_eq_zero fun k hk => by
            simp only [if_pos (Finset.mem_range.mp hk), TINT_DEF_00024_indicator,
              if_neg (hex k (Finset.mem_range.mp hk)), mul_zero]
            exact ofReal_of_nonneg le_rfl]
          exact zero_le _
      rw [hB_eq] at hsum_nn
      have hfin_s : ∀ n : ℕ, ∑ k ∈ Finset.range n, ofReal (1 / ((k : ℝ) + 2)) =
          ofReal (∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 2)) := fun n => by
        induction n with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact (ofReal_of_nonneg le_rfl).symm
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
              ← ofReal_add_nn (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)]
      rw [hfin_s m, ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at hsum_nn
      exact hsum_nn
    apply not_summable_harmonic_local
    refine ⟨1 + max 0 B, fun m hm => ?_⟩
    by_cases hm1 : m = 1
    · subst hm1; simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]; linarith [le_max_left 0 B]
    · have hsplit : Finset.Icc (1 : ℕ) m = {1} ∪ Finset.Icc (2 : ℕ) m := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc (2 : ℕ) m) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          rw [Finset.mem_singleton] at h1; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, Nat.cast_one, div_one]
      have hshift : ∑ k ∈ Finset.Icc (2 : ℕ) m, (1 : ℝ) / (k : ℝ) =
          ∑ k ∈ Finset.range (m - 1), (1 : ℝ) / ((k : ℝ) + 2) := by
        refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
        · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ h1 k₂ h2 he; have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
        · intro k hk; have := Finset.mem_range.mp hk
          exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; have := Finset.mem_Icc.mp hk; congr 1
          rw [show ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) by exact_mod_cast (by omega : k - 2 + 2 = k)]
      rw [hshift]; linarith [hbd (m - 1), le_max_right 0 B]
  exact ⟨hlim, ⟨⟨_, hlim⟩, hnot_L1⟩⟩

/-! ### `TINT-DEF-00051` (§12.3.4) y `TINT-PRO-00057` (§12.3.5) — Conjunto `S(f)` -/

/-- `TINT-DEF-00051` (Parte 1): `x₀` es punto de integrabilidad local de `f` en `[a, b]`. -/
def TINT_DEF_00051_IsLocallyL1At {a b : ℝ} (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x)
        (extIndicator (Set.Icc a b ∩ Set.Ioo (x₀ - r) (x₀ + r)) x))

/-- `TINT-DEF-00051` (Parte 2): Conjunto de no integrabilidad local `S(f) ⊆ [a, b]`. -/
def TINT_DEF_00051_nonLocalL1Set {a b : ℝ} (f : ℝ → ℝ) : Set ℝ :=
  { x₀ ∈ Set.Icc a b | ¬ TINT_DEF_00051_IsLocallyL1At (a := a) (b := b) f x₀ }

/-- `TINT-PRO-00057`: Estructura topológica de `S(f)`: (1) cerrado y compacto, (2) integrabilidad
sobre todo compacto `K ⊆ [a, b]` disjunto de `S(f)`, y (3) `S(f) = ∅ ↔ f ∈ ℒ¹([a, b])`. -/
theorem TINT_PRO_00057_nonLocalL1Set_props {a b : ℝ} (_hab : a < b) (f : ℝ → ℝ) :
    let S := TINT_DEF_00051_nonLocalL1Set (a := a) (b := b) f
    (IsClosed S ∧ IsCompact S) ∧
    (∀ K : Set ℝ, IsCompact K → K ⊆ Set.Icc a b → Disjoint K S →
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator K x))) ∧
    (S = ∅ ↔
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x))) := by
  intro S
  have hS_sub : S ⊆ Set.Icc a b := fun _ hx => hx.1
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x₀ hx₀
    by_cases hxI : x₀ ∈ Set.Icc a b
    · have hloc : TINT_DEF_00051_IsLocallyL1At (a := a) (b := b) f x₀ := by
        by_contra h; exact hx₀ ⟨hxI, h⟩
      obtain ⟨r, hr, hL1⟩ := hloc
      filter_upwards [isOpen_Ioo.mem_nhds (show x₀ ∈ Set.Ioo (x₀ - r) (x₀ + r) from ⟨by linarith, by linarith⟩)]
        with y hy hyS
      apply hyS.2
      let s := min (y - (x₀ - r)) ((x₀ + r) - y)
      refine ⟨s, lt_min (by linarith [hy.1]) (by linarith [hy.2]),
        l1Integrable_restrict_meas
          (TINT_DEF_00022_lebesgueSigma1D.inter_mem
            (isClosed_mem_lebesgueSigma1D isClosed_Icc)
            (isOpen_mem_lebesgueSigma1D isOpen_Ioo))
          (fun t ⟨htI, htO⟩ => ⟨htI,
            by linarith [htO.1, min_le_left (y - (x₀ - r)) ((x₀ + r) - y)],
            by linarith [htO.2, min_le_right (y - (x₀ - r)) ((x₀ + r) - y)]⟩)
          hL1⟩
    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hxI] with y hy hyS
      exact hy hyS.1
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hS_sub
  have hK_int : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Icc a b → Disjoint K S →
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator K x)) := by
    intro K hKc hKsub hdisj
    have hcov_ex : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧
        TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
          (fun t => TINT_CNV_00002_mulMeasure (ofRealFun f t)
            (extIndicator (Set.Icc a b ∩ Set.Ioo (x - r) (x + r)) t)) := fun x hx => by
      by_contra hno
      exact Set.disjoint_left.mp hdisj hx ⟨hKsub hx, hno⟩
    let 𝒰 : Set (Set ℝ) := { U | IsOpen U ∧
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun t => TINT_CNV_00002_mulMeasure (ofRealFun f t) (extIndicator (Set.Icc a b ∩ U) t)) }
    have hcov : K ⊆ ⋃ U ∈ 𝒰, U := fun x hx => by
      obtain ⟨r, hr, hL1⟩ := hcov_ex x hx
      exact Set.mem_biUnion ⟨isOpen_Ioo, hL1⟩ ⟨by linarith, by linarith⟩
    obtain ⟨𝒯, h𝒯_sub, hK_cov⟩ := hKc.elim_finite_subcover_image (fun U hU => hU.1) hcov
    have hunion_L1 : ∀ (s : Finset (Set ℝ)), (∀ U ∈ s, U ∈ 𝒰) →
        TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
          (fun t => TINT_CNV_00002_mulMeasure (ofRealFun f t)
            (extIndicator (Set.Icc a b ∩ ⋃ U ∈ s, U) t)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _
        have hz : (fun t => TINT_CNV_00002_mulMeasure (ofRealFun f t)
            (extIndicator (Set.Icc a b ∩ ⋃ U ∈ (∅ : Finset (Set ℝ)), U) t)) =
            fun _ => TINT_DEF_00015_ExtReal.finite 0 := by
          ext t; exact mulMeasure_indicator_neg (by simp)
        rw [hz]
        refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨extMeasurable_const _ _, ?_⟩
        rw [show (fun x : ℝ => extAbs (TINT_DEF_00015_ExtReal.finite 0)) = fun _ => 0 from
              funext fun _ => by rw [Chapter6.DominatedConvergence.extAbs_finite, abs_zero]; exact ofReal_of_nonneg le_rfl,
            nnIntegral_zero_1D]
        exact finite_lt_posInf 0 le_rfl
      | insert U s hU ih =>
        intro hs
        have hU_mem := hs U (Finset.mem_insert_self _ _)
        have hs_L1 := ih (fun V hV => hs V (Finset.mem_insert_of_mem hV))
        have hSet : Set.Icc a b ∩ ⋃ V ∈ insert U s, V =
            (Set.Icc a b ∩ U) ∪ (Set.Icc a b ∩ ⋃ V ∈ s, V) := by
          ext t; simp [and_or_left]
        rw [hSet]
        exact l1Integrable_union hU_mem.2 hs_L1
          (TINT_DEF_00022_lebesgueSigma1D.inter_mem
            (isClosed_mem_lebesgueSigma1D isClosed_Icc) (isOpen_mem_lebesgueSigma1D hU_mem.1))
          (TINT_DEF_00022_lebesgueSigma1D.inter_mem
            (isClosed_mem_lebesgueSigma1D isClosed_Icc)
            (isOpen_mem_lebesgueSigma1D (isOpen_biUnion fun V hV => (hs V (Finset.mem_insert_of_mem hV)).1)))
    have hfin_L1 := hunion_L1 hK_cov.1.toFinset fun U hU => h𝒯_sub (hK_cov.1.mem_toFinset.mp hU)
    have hK_sub_U : K ⊆ Set.Icc a b ∩ ⋃ U ∈ hK_cov.1.toFinset, U := fun x hx =>
      ⟨hKsub hx, by
        obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hK_cov.2 hx)
        exact Set.mem_iUnion₂.mpr ⟨U, hK_cov.1.mem_toFinset.mpr hU, hxU⟩⟩
    exact l1Integrable_restrict_meas (isClosed_mem_lebesgueSigma1D hKc.isClosed) hK_sub_U hfin_L1
  have hempty_iff : S = ∅ ↔
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) := by
    constructor
    · intro hS0
      exact hK_int (Set.Icc a b) isCompact_Icc le_rfl (by rw [hS0]; exact Set.disjoint_empty _)
    · intro hL1
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hxS; apply hxS.2
      exact ⟨1, zero_lt_one, l1Integrable_restrict_meas
        (TINT_DEF_00022_lebesgueSigma1D.inter_mem
          (isClosed_mem_lebesgueSigma1D isClosed_Icc) (isOpen_mem_lebesgueSigma1D isOpen_Ioo))
        Set.inter_subset_left hL1⟩
  exact ⟨⟨hclosed, hcomp⟩, hK_int, hempty_iff⟩

end TratadoIntegracion.Chapter12.ImproperLebesgue