import TratadoIntegracion.Chapter3.RiemannStieltjes
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter9.MonotoneDifferentiation
import TratadoIntegracion.Chapter10.BoundedVariationLebesgue
import TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
import TratadoIntegracion.Chapter10.LebesgueFTC

/-!
# Capítulo 10, Sección 10.6 — Descomposición canónica de Lebesgue de `BV([a, b])`

Certificación en nivel `lean-structural` sobre `ℝ` de los dos nodos de §10.6 de
`TINT-C10 v1.0.0` (100 % libre de elección plena y de elección dependiente, sin importar el
conjunto no medible del Capítulo 5 ni atajos externos):

- `TINT-DEF-00046` (`choice-use: none`): Funciones singulares, función de saltos `f_salto` y
  funciones puramente de saltos en `BV([a, b])`.
- `TINT-THM-00058` (`choice-use: AC_omega`): Descomposición canónica de Lebesgue de `BV([a, b])`
  (escisión única `f = f(a) + f_ac + f_s` con igualdad aditiva exacta
  `V_a^b(f) = ∫_{[a, b]} |f'| dλ₁ + V_a^b(f_s)`, y escisión tripartita única
  `f = f(a) + f_ac + f_salto + f_cs`).
-/

namespace TratadoIntegracion.Chapter10.LebesgueDecompositionBV

open Filter Topology
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter3.RiemannStieltjes
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter9.MonotoneDifferentiation
open TratadoIntegracion.Chapter10.BoundedVariationLebesgue
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
open TratadoIntegracion.Chapter10.LebesgueFTC

private lemma ofReal_zero_dec : ofReal 0 = 0 := by rw [ofReal_of_nonneg le_rfl]; rfl

private lemma leb1D_union_zero {A B : Set ℝ}
    (hA : TINT_DEF_00022_lebesgueMeasure1D A = 0)
    (hB : TINT_DEF_00022_lebesgueMeasure1D B = 0) :
    TINT_DEF_00022_lebesgueMeasure1D (A ∪ B) = 0 :=
  le_antisymm (le_trans (lebesgue1D_union_le A B) (by
    change TINT_DEF_00022_lebesgueMeasure1D A + TINT_DEF_00022_lebesgueMeasure1D B ≤ 0
    rw [hA, hB, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _)

private lemma nnMeasurable_const_dec {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (c : TINT_DEF_00015_NNExtReal) : TINT_DEF_00023_NNMeasurable M (fun _ => c) := fun r => by
  by_cases h : TINT_DEF_00015_ExtReal.finite r < c.toExtReal
  · have : { _x : X | TINT_DEF_00015_ExtReal.finite r < c.toExtReal } = Set.univ := by ext _; simp [h]
    rw [this]; exact M.univ_mem
  · have : { _x : X | TINT_DEF_00015_ExtReal.finite r < c.toExtReal } = ∅ := by ext _; simp [h]
    rw [this]; exact M.empty_mem

private lemma partition_pts_endpoints_dec {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) :
    P.pts ⟨0, by omega⟩ = a ∧ P.pts ⟨P.n, by omega⟩ = b := by
  have hr : Set.range P.pts = (P.nodes : Set ℝ) := by
    change Set.range (P.nodes.orderEmbOfFin P.card_eq) = _
    exact Finset.range_orderEmbOfFin P.nodes P.card_eq
  constructor
  · obtain ⟨i, hi⟩ : ∃ i, P.pts i = a := by
      have : a ∈ Set.range P.pts := by rw [hr]; exact P.left_mem
      exact this
    exact le_antisymm
      (calc P.pts ⟨0, by omega⟩ ≤ P.pts i := P.pts.monotone (show (⟨0, by omega⟩ : Fin (P.n + 1)) ≤ i from Nat.zero_le _)
        _ = a := hi)
      (P.subset_Icc _ (by change P.pts _ ∈ (P.nodes : Set ℝ); rw [← hr]; exact ⟨_, rfl⟩)).1
  · obtain ⟨i, hi⟩ : ∃ i, P.pts i = b := by
      have : b ∈ Set.range P.pts := by rw [hr]; exact P.right_mem
      exact this
    exact le_antisymm
      (P.subset_Icc _ (by change P.pts _ ∈ (P.nodes : Set ℝ); rw [← hr]; exact ⟨_, rfl⟩)).2
      (calc b = P.pts i := hi.symm
        _ ≤ P.pts ⟨P.n, by omega⟩ := P.pts.monotone (show i ≤ ⟨P.n, by omega⟩ from Nat.le_of_lt_succ i.isLt))

private lemma extIndicator_Icc_meas_dec {a b : ℝ} (hab : a < b) :
    TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (extIndicator (Set.Icc a b)) := fun r => by
  have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < extIndicator (Set.Icc a b) x } =
      if r < 0 then Set.univ else if r < 1 then Set.Icc a b else ∅ := by
    ext x; by_cases hx : x ∈ Set.Icc a b
    · have h1 : extIndicator (Set.Icc a b) x = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
      by_cases h0 : r < 0
      · simp only [Set.mem_setOf_eq, h1, if_pos h0, Set.mem_univ, iff_true]
        exact show r < 1 by linarith
      · by_cases hr1 : r < 1
        · simp only [Set.mem_setOf_eq, h1, if_neg h0, if_pos hr1, hx, iff_true]
          exact show r < 1 from hr1
        · simp only [Set.mem_setOf_eq, h1, if_neg h0, if_neg hr1, Set.mem_empty_iff_false, iff_false]
          exact show ¬ r < 1 from hr1
    · have h0x : extIndicator (Set.Icc a b) x = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
      by_cases h0 : r < 0
      · simp only [Set.mem_setOf_eq, h0x, if_pos h0, Set.mem_univ, iff_true]
        exact show r < 0 from h0
      · by_cases hr1 : r < 1
        · simp only [Set.mem_setOf_eq, h0x, if_neg h0, if_pos hr1, hx, iff_false]
          exact show ¬ r < 0 from h0
        · simp only [Set.mem_setOf_eq, h0x, if_neg h0, if_neg hr1, Set.mem_empty_iff_false, iff_false]
          exact show ¬ r < 0 from h0
  rw [heq]; split_ifs
  · exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
  · exact (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1
  · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem

private lemma l1Int_of_nonneg_bound_dec {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hnn : ∀ x, 0 ≤ g x)
    (hm : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D g)
    (hfin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
      (fun x => ofReal (g x)) < posInf) :
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Icc a b) x)) := by
  refine ⟨(TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hm
    (extIndicator_Icc_meas_dec hab)).2.2.1, ?_, ?_⟩
  · have hp : (fun x => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Icc a b) x))) =
        fun x => ofReal (g x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x := funext fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx,
          mul_one, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
          extPosPart_finite, max_eq_left (hnn x), ofReal_of_nonneg (hnn x)]
      · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx,
          mul_zero, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
          extPosPart_finite, max_self, ofReal_zero_dec]
    rw [hp]; exact hfin
  · have hn : (fun x => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Icc a b) x))) =
        fun _ => 0 := funext fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hx, mul_one, ofRealFun,
          TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart_finite,
          max_eq_right (neg_nonpos.mpr (hnn x))]; exact ofReal_zero_dec
      · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx, mul_zero, ofRealFun,
          TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart_finite,
          neg_zero, max_self]; exact ofReal_zero_dec
    rw [hn]; exact lt_of_le_of_lt (le_of_eq ((TINT_PRO_00032_zero_and_finite_ae _
      (nnMeasurable_const_dec _ 0)).1.mpr
      ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty,
       fun _ _ => rfl⟩)) (by trivial)

private lemma l1IntegralOn_singleton_zero_dec {a : ℝ} (g : ℝ → ℝ) :
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a a) (ofRealFun g) = 0 := by
  unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
  have h0 : ∀ (u : ℝ → TINT_DEF_00015_NNExtReal),
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D {a} u = 0 := fun u =>
    (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D u u).2.2.2 {a}
      (lebesgue1D_singleton a).1 (lebesgue1D_singleton a).2
  rw [Set.Icc_self]
  have h1 : (fun x => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator {a} x))) =
      fun x => extPosPart (ofRealFun g x) * TINT_DEF_00024_nnIndicator {a} x := funext fun x => by
    by_cases hx : x ∈ ({a} : Set ℝ)
    · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx,
        mul_one, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx,
        mul_zero, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart_finite,
        max_self]; exact ofReal_zero_dec
  have h2 : (fun x => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator {a} x))) =
      fun x => extNegPart (ofRealFun g x) * TINT_DEF_00024_nnIndicator {a} x := funext fun x => by
    by_cases hx : x ∈ ({a} : Set ℝ)
    · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx,
        mul_one, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx,
        mul_zero, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart_finite,
        neg_zero, max_self]; exact ofReal_zero_dec
  rw [h1, h2]
  change (TINT_DEF_00026_nnIntegralOn _ _ _).toReal - (TINT_DEF_00026_nnIntegralOn _ _ _).toReal = 0
  rw [h0 _, h0 _]; simp
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter9.MonotoneDifferentiation
open TratadoIntegracion.Chapter10.BoundedVariationLebesgue
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
open TratadoIntegracion.Chapter10.LebesgueFTC

/-! ## `TINT-DEF-00046` — Funciones singulares y puramente de saltos en `BV([a, b])` -/

/-- `TINT-DEF-00046` (Parte 1): Función singular en `BV([a, b])`: `f'(x) = 0` para `λ₁`-c.t.p.
`x ∈ [a, b]`. -/
def TINT_DEF_00046_IsSingularBV (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
    (fun x => x ∈ Set.Icc a b → HasDerivAt f 0 x)

/-- Límite lateral izquierdo canónico de `f ∈ BV([a, b])` vía la descomposición mínima de Jordan. -/
noncomputable def TINT_DEF_00046_bvLeftLim (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f a + TINT_PRO_00046_leftLim a (TINT_DEF_00044_posVar a f) x -
    TINT_PRO_00046_leftLim a (TINT_DEF_00044_negVar a f) x

/-- Límite lateral derecho canónico de `f ∈ BV([a, b])` vía la descomposición mínima de Jordan. -/
noncomputable def TINT_DEF_00046_bvRightLim (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f a + TINT_PRO_00046_rightLim b (TINT_DEF_00044_posVar a f) x -
    TINT_PRO_00046_rightLim b (TINT_DEF_00044_negVar a f) x

/-- `TINT-DEF-00046` (Parte 2a): Función de saltos `f_salto` asociada a `f ∈ BV([a, b])`,
definida como la suma absolutamente convergente sobre el conjunto a lo sumo numerable `D_f` de
discontinuidades de `f` en `[a, b]`. -/
noncomputable def TINT_DEF_00046_jumpPart (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let Df := { t ∈ Set.Icc a b | ¬ ContinuousWithinAt f (Set.Icc a b) t }
  (∑' t : Df, if t.val < x then TINT_DEF_00046_bvRightLim a b f t.val - TINT_DEF_00046_bvLeftLim a f t.val else 0) +
    (f x - TINT_DEF_00046_bvLeftLim a f x)

/-- `TINT-DEF-00046` (Parte 2b): Función puramente de saltos en `BV([a, b])`:
`f(x) = f(a) + f_salto(x)` para todo `x ∈ [a, b]`. -/
def TINT_DEF_00046_IsPureJumpBV (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b, f x = f a + TINT_DEF_00046_jumpPart a b f x

/-! ### Auxiliares sobre saltos elementales y variación de series -/

private lemma bv_discont_subset_jordan {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab f) :
    { t ∈ Set.Icc a b | ¬ ContinuousWithinAt f (Set.Icc a b) t } ⊆
      { t ∈ Set.Icc a b | TINT_PRO_00046_leftLim a (TINT_DEF_00044_posVar a f) t <
          TINT_PRO_00046_rightLim b (TINT_DEF_00044_posVar a f) t } ∪
      { t ∈ Set.Icc a b | TINT_PRO_00046_leftLim a (TINT_DEF_00044_negVar a f) t <
          TINT_PRO_00046_rightLim b (TINT_DEF_00044_negVar a f) t } := by
  have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
  have hPl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.1
  have hNl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.2.1
  have hcont_of_eq : ∀ (g : ℝ → ℝ), MonotoneOn g (Set.Icc a b) → ∀ x ∈ Set.Icc a b,
      TINT_PRO_00046_leftLim a g x = TINT_PRO_00046_rightLim b g x →
      ContinuousWithinAt g (Set.Icc a b) x := fun g hg x hx heq => by
    have hgl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hg
    have hL : TINT_PRO_00046_leftLim a g x = g x := le_antisymm (hgl.1 x hx).1 (by rw [heq]; exact (hgl.1 x hx).2)
    have hR : TINT_PRO_00046_rightLim b g x = g x := heq.symm.trans hL
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hRc : ∃ δR > 0, ∀ y ∈ Set.Icc a b, x < y → y < x + δR → g y - g x < ε := by
      rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact ⟨1, zero_lt_one, fun y hy hxy _ => (not_lt_of_ge hy.2 hxy).elim⟩
      · obtain ⟨δ, hδ, hδc⟩ := hgl.2.2.1 x ⟨hx.1, hxb⟩ ε hε
        refine ⟨min δ (b - x), lt_min hδ (by linarith), fun y hy hxy hyd => ?_⟩
        have hltm : y < min (x + δ) b := lt_min (by linarith [min_le_left δ (b - x)]) (by linarith [min_le_right δ (b - x)])
        let s := (y + min (x + δ) b) / 2
        have hys : y < s := by dsimp [s]; linarith
        have hsm : s < min (x + δ) b := by dsimp [s]; linarith
        have hsI : s ∈ Set.Icc a b := ⟨le_trans hy.1 (le_of_lt hys), le_trans (le_of_lt hsm) (min_le_right _ _)⟩
        linarith [hgl.2.1 y hy s hsI hys, (hgl.1 y hy).2, (hgl.1 s hsI).1, (hgl.1 s hsI).2,
          (hδc s (lt_trans hxy hys) hsm).2, hR]
    have hLc : ∃ δL > 0, ∀ y ∈ Set.Icc a b, x - δL < y → y < x → g x - g y < ε := by
      rcases eq_or_lt_of_le hx.1 with rfl | hxa
      · exact ⟨1, zero_lt_one, fun y hy _ hyx => (not_lt_of_ge hy.1 hyx).elim⟩
      · obtain ⟨δ, hδ, hδc⟩ := hgl.2.2.2.1 x ⟨hxa, hx.2⟩ ε hε
        refine ⟨min δ (x - a), lt_min hδ (by linarith), fun y hy hdy hyx => ?_⟩
        have hltm : max (x - δ) a < y := max_lt (by linarith [min_le_left δ (x - a)]) (by linarith [min_le_right δ (x - a)])
        let s := (max (x - δ) a + y) / 2
        have hms : max (x - δ) a < s := by dsimp [s]; linarith
        have hsy : s < y := by dsimp [s]; linarith
        have hsI : s ∈ Set.Icc a b := ⟨le_trans (le_max_right _ _) (le_of_lt hms), le_trans (le_of_lt hsy) hy.2⟩
        linarith [hgl.2.1 s hsI y hy hsy, (hgl.1 y hy).1, (hδc s hms (lt_trans hsy hyx)).1, hL]
    obtain ⟨δR, hδR, bR⟩ := hRc; obtain ⟨δL, hδL, bL⟩ := hLc
    refine ⟨min δR δL, lt_min hδR hδL, fun y hy hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hg hy hx (le_of_lt hlt)))]
      exact bL y hy (by linarith [(abs_lt.mp hd).1, min_le_right δR δL]) hlt
    · simpa using hε
    · rw [abs_of_nonneg (sub_nonneg.mpr (hg hx hy (le_of_lt hgt)))]
      exact bR y hy hgt (by linarith [(abs_lt.mp hd).2, min_le_left δR δL])
  intro t ⟨htI, hnc⟩
  by_contra hnot; simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_lt] at hnot
  have hPe := le_antisymm (hnot.1 htI) (le_trans (hPl.1 t htI).1 (hPl.1 t htI).2)
  have hNe := le_antisymm (hnot.2 htI) (le_trans (hNl.1 t htI).1 (hNl.1 t htI).2)
  have hfeq : ∀ y ∈ Set.Icc a b, f y = f a + TINT_DEF_00044_posVar a f y - TINT_DEF_00044_negVar a f y :=
    fun y hy => by linarith [hJ.2.2.2.2.2.2.1 y hy]
  exact hnc ((continuousWithinAt_congr hfeq (hfeq t htI)).mpr
    ((continuousWithinAt_const.add (hcont_of_eq _ hJ.2.1 t htI hPe.symm)).sub
      (hcont_of_eq _ hJ.2.2.1 t htI hNe.symm)))

private lemma bv_lateral_unique {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab f) :
    (∀ x ∈ Set.Icc a b,
      (x ∈ Set.Ioc a b → Tendsto f (nhdsWithin x (Set.Ioo a x)) (nhds (TINT_DEF_00046_bvLeftLim a f x))) ∧
      (x ∈ Set.Ico a b → Tendsto f (nhdsWithin x (Set.Ioo x b)) (nhds (TINT_DEF_00046_bvRightLim a b f x)))) ∧
    TINT_DEF_00046_bvLeftLim a f a = f a ∧
    TINT_DEF_00046_bvRightLim a b f b = f b := by
  have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
  have hPl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.1
  have hNl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.2.1
  refine ⟨fun x hx => ⟨fun hxL => ?_, fun hxR => ?_⟩, ?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ1, hδ1, h1⟩ := hPl.2.2.2.1 x hxL (ε / 2) (by linarith)
    obtain ⟨δ2, hδ2, h2⟩ := hNl.2.2.2.1 x hxL (ε / 2) (by linarith)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun y hy hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have hlo1 : max (x - δ1) a < y := max_lt (by linarith [(abs_lt.mp hd).1, min_le_left δ1 δ2]) hy.1
    have hlo2 : max (x - δ2) a < y := max_lt (by linarith [(abs_lt.mp hd).1, min_le_right δ1 δ2]) hy.1
    let s1 := (max (x - δ1) a + y) / 2
    let s2 := (max (x - δ2) a + y) / 2
    have hyI : y ∈ Set.Icc a b := ⟨le_of_lt hy.1, le_trans (le_of_lt hy.2) hx.2⟩
    have hs1I : s1 ∈ Set.Icc a b := ⟨by dsimp [s1]; linarith [le_max_right (x - δ1) a, hy.1], by dsimp [s1]; linarith [hlo1, hyI.2]⟩
    have hs2I : s2 ∈ Set.Icc a b := ⟨by dsimp [s2]; linarith [le_max_right (x - δ2) a, hy.1], by dsimp [s2]; linarith [hlo2, hyI.2]⟩
    have hP1 := h1 s1 (by dsimp [s1]; linarith) (by dsimp [s1]; linarith [hy.2])
    have hP2 := h1 y hlo1 hy.2
    have hN1 := h2 s2 (by dsimp [s2]; linarith) (by dsimp [s2]; linarith [hy.2])
    have hN2 := h2 y hlo2 hy.2
    have hfeq : f y = f a + TINT_DEF_00044_posVar a f y - TINT_DEF_00044_negVar a f y := by
      linarith [hJ.2.2.2.2.2.2.1 y hyI]
    dsimp [TINT_DEF_00046_bvLeftLim]; rw [hfeq, abs_lt]
    constructor <;> linarith [hPl.2.1 s1 hs1I y hyI (by dsimp [s1]; linarith), (hPl.1 y hyI).1, (hPl.1 y hyI).2,
      hNl.2.1 s2 hs2I y hyI (by dsimp [s2]; linarith), (hNl.1 y hyI).1, (hNl.1 y hyI).2]
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ1, hδ1, h1⟩ := hPl.2.2.1 x hxR (ε / 2) (by linarith)
    obtain ⟨δ2, hδ2, h2⟩ := hNl.2.2.1 x hxR (ε / 2) (by linarith)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun y hy hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have hhi1 : y < min (x + δ1) b := lt_min (by linarith [(abs_lt.mp hd).2, min_le_left δ1 δ2]) hy.2
    have hhi2 : y < min (x + δ2) b := lt_min (by linarith [(abs_lt.mp hd).2, min_le_right δ1 δ2]) hy.2
    let s0 := (x + y) / 2
    let s1 := (y + min (x + δ1) b) / 2
    let s2 := (y + min (x + δ2) b) / 2
    have hyI : y ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hy.1), le_of_lt hy.2⟩
    have hs0I : s0 ∈ Set.Icc a b := ⟨le_trans hx.1 (by dsimp [s0]; linarith [hy.1]), le_trans (by dsimp [s0]; linarith [hy.1]) hyI.2⟩
    have hs1I : s1 ∈ Set.Icc a b := ⟨by dsimp [s1]; linarith [hyI.1, hhi1], by dsimp [s1]; linarith [hhi1, min_le_right (x + δ1) b]⟩
    have hs2I : s2 ∈ Set.Icc a b := ⟨by dsimp [s2]; linarith [hyI.1, hhi2], by dsimp [s2]; linarith [hhi2, min_le_right (x + δ2) b]⟩
    have hfeq : f y = f a + TINT_DEF_00044_posVar a f y - TINT_DEF_00044_negVar a f y := by
      linarith [hJ.2.2.2.2.2.2.1 y hyI]
    dsimp [TINT_DEF_00046_bvRightLim]; rw [hfeq, abs_lt]
    constructor <;> linarith [
      (h1 s0 (by dsimp [s0]; linarith [hy.1]) (by dsimp [s0]; linarith [hy.1])).1,
      (h1 s1 (by dsimp [s1]; linarith [hy.1]) (by dsimp [s1]; linarith)).2,
      (h2 s0 (by dsimp [s0]; linarith [hy.1]) (by dsimp [s0]; linarith [hy.1])).1,
      (h2 s2 (by dsimp [s2]; linarith [hy.1]) (by dsimp [s2]; linarith)).2,
      hPl.2.1 s0 hs0I y hyI (by dsimp [s0]; linarith [hy.1]),
      hPl.2.1 y hyI s1 hs1I (by dsimp [s1]; linarith), (hPl.1 y hyI).1, (hPl.1 y hyI).2, (hPl.1 s1 hs1I).1, (hPl.1 s1 hs1I).2,
      hNl.2.1 s0 hs0I y hyI (by dsimp [s0]; linarith [hy.1]),
      hNl.2.1 y hyI s2 hs2I (by dsimp [s2]; linarith), (hNl.1 y hyI).1, (hNl.1 y hyI).2, (hNl.1 s2 hs2I).1, (hNl.1 s2 hs2I).2]
  · unfold TINT_DEF_00046_bvLeftLim TINT_PRO_00046_leftLim
    simp [hJ.2.2.2.2.1, hJ.2.2.2.2.2.1]
  · unfold TINT_DEF_00046_bvRightLim TINT_PRO_00046_rightLim
    simp; linarith [hJ.2.2.2.2.2.2.1 b ⟨le_of_lt hab, le_rfl⟩]

private lemma bv_right_jump_eq_zero_of_cont {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab f) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (hc : ContinuousWithinAt f (Set.Icc a b) t) :
    TINT_DEF_00046_bvRightLim a b f t = f t ∧ TINT_DEF_00046_bvLeftLim a f t = f t := by
  have hlat := bv_lateral_unique hab hf
  constructor
  · rcases eq_or_lt_of_le ht.2 with rfl | htb
    · exact hlat.2.2
    · have h1 := (hlat.1 t ht).2 ⟨ht.1, htb⟩
      have h2 : Tendsto f (nhdsWithin t (Set.Ioo t b)) (nhds (f t)) :=
        hc.tendsto.mono_left (nhdsWithin_mono t fun y hy => ⟨le_trans ht.1 (le_of_lt hy.1), le_of_lt hy.2⟩)
      haveI : (nhdsWithin t (Set.Ioo t b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (ne_of_lt htb)]; exact ⟨le_rfl, le_of_lt htb⟩)
      exact tendsto_nhds_unique h1 h2
  · rcases eq_or_lt_of_le ht.1 with rfl | hat
    · exact hlat.2.1
    · have h1 := (hlat.1 t ht).1 ⟨hat, ht.2⟩
      have h2 : Tendsto f (nhdsWithin t (Set.Ioo a t)) (nhds (f t)) :=
        hc.tendsto.mono_left (nhdsWithin_mono t fun y hy => ⟨le_of_lt hy.1, le_trans (le_of_lt hy.2) ht.2⟩)
      haveI : (nhdsWithin t (Set.Ioo a t)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (ne_of_lt hat)]; exact ⟨le_of_lt hat, le_rfl⟩)
      exact tendsto_nhds_unique h1 h2

/-! ## `TINT-THM-00058` — Descomposición canónica de Lebesgue de `BV([a, b])` -/

private lemma pair_null_dec (a b : ℝ) :
    ({a, b} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D {a, b} = 0 := by
  have h1 := lebesgue1D_singleton a
  have h2 := lebesgue1D_singleton b
  have heq : ({a, b} : Set ℝ) = {a} ∪ {b} := by ext x; simp [or_comm]
  rw [heq]
  exact ⟨TINT_DEF_00022_lebesgueSigma1D.union_mem h1.1 h2.1,
    le_antisymm (le_trans (lebesgue1D_union_le {a} {b}) (by
      change TINT_DEF_00022_lebesgueMeasure1D {a} + TINT_DEF_00022_lebesgueMeasure1D {b} ≤ 0
      rw [h1.2, h2.2, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _)⟩

open scoped Classical in
set_option maxHeartbeats 600000 in
/-- `TINT-THM-00058`: Descomposición canónica de Lebesgue de `BV([a, b])`:
(1) Escisión única `f = f(a) + f_ac + f_s` con preservación de monotonía y aditividad exacta
`V_a^b(f) = ∫_{[a, b]} |f'| dλ₁ + V_a^b(f_s)`;
(2) Escisión tripartita única `f = f(a) + f_ac + f_salto + f_cs` con `f_salto` puramente de saltos
y singular, y `f_cs ∈ C([a, b]) ∩ BV([a, b])` singular. -/
theorem TINT_THM_00058_lebesgue_decomposition_bv {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab f) :
    let fp : ℝ → ℝ := fun x =>
      if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt f L x } then deriv f x else 0
    let f_ac : ℝ → ℝ := fun x =>
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun fp)
    let f_s : ℝ → ℝ := fun x => f x - f a - f_ac x
    let f_salto : ℝ → ℝ := TINT_DEF_00046_jumpPart a b f
    let f_cs : ℝ → ℝ := fun x => f_s x - f_salto x
    -- Parte (1): Escisión AC + singular
    (TINT_DEF_00045_IsACOnIcc a b f_ac ∧
      TINT_DEF_00011_IsBV hab f_s ∧
      TINT_DEF_00046_IsSingularBV a b f_s ∧
      f_ac a = 0 ∧ f_s a = 0 ∧
      (∀ x ∈ Set.Icc a b, f x = f a + f_ac x + f_s x) ∧
      (∀ g_ac g_s : ℝ → ℝ, TINT_DEF_00045_IsACOnIcc a b g_ac → TINT_DEF_00046_IsSingularBV a b g_s →
        g_ac a = 0 → g_s a = 0 → (∀ x ∈ Set.Icc a b, f x = f a + g_ac x + g_s x) →
        (∀ x ∈ Set.Icc a b, g_ac x = f_ac x ∧ g_s x = f_s x)) ∧
      (MonotoneOn f (Set.Icc a b) →
        MonotoneOn f_ac (Set.Icc a b) ∧ MonotoneOn f_s (Set.Icc a b)) ∧
      ofReal (TINT_DEF_00011_totalVar a b f) =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun t => ofReal |fp t|) +
        ofReal (TINT_DEF_00011_totalVar a b f_s)) ∧
    -- Parte (2): Escisión tripartita con `f_salto` y `f_cs`
    (TINT_DEF_00011_IsBV hab f_salto ∧
      TINT_DEF_00046_IsPureJumpBV a b f_salto ∧
      TINT_DEF_00046_IsSingularBV a b f_salto ∧
      f_salto a = 0 ∧
      ContinuousOn f_cs (Set.Icc a b) ∧
      TINT_DEF_00011_IsBV hab f_cs ∧
      TINT_DEF_00046_IsSingularBV a b f_cs ∧
      f_cs a = 0 ∧
      (∀ x ∈ Set.Icc a b, f x = f a + f_ac x + f_salto x + f_cs x) ∧
      (∀ g_ac g_salto g_cs : ℝ → ℝ,
        TINT_DEF_00045_IsACOnIcc a b g_ac →
        TINT_DEF_00011_IsBV hab g_salto → TINT_DEF_00046_IsPureJumpBV a b g_salto →
        TINT_DEF_00046_IsSingularBV a b g_salto →
        ContinuousOn g_cs (Set.Icc a b) → TINT_DEF_00011_IsBV hab g_cs →
        TINT_DEF_00046_IsSingularBV a b g_cs →
        g_ac a = 0 → g_salto a = 0 → g_cs a = 0 →
        (∀ x ∈ Set.Icc a b, f x = f a + g_ac x + g_salto x + g_cs x) →
        ∀ x ∈ Set.Icc a b, g_ac x = f_ac x ∧ g_salto x = f_salto x ∧ g_cs x = f_cs x)) := by
  classical
  intro fp f_ac f_s f_salto f_cs
  have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hf
  have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
  have htv_nn : 0 ≤ TINT_DEF_00011_totalVar a b f := by
    let P0 := TINT_LEM_00003_equidistant hab 1 Nat.one_pos
    exact le_trans (partitionVar_nonneg f P0) (partitionVar_le_totalVar hf P0)
  have hfp_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator (Set.Icc a b) x)) := by
    have heq : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator (Set.Icc a b) x)) = ofRealFun fp :=
      funext fun x => by
        by_cases hx : x ∈ Set.Icc a b
        · simp only [ofRealFun, extIndicator, TINT_DEF_00024_indicator, if_pos hx,
            TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one]
        · have : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt f L x } := fun h => hx h.1
          simp only [ofRealFun, fp, extIndicator, TINT_DEF_00024_indicator, if_neg hx,
            if_neg this, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero]
    rw [heq]
    have habs_eq : (fun x => extAbs (ofRealFun fp x)) =
        fun x => ofReal |fp x| * TINT_DEF_00024_nnIndicator (Set.Icc a b) x := funext fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · simp only [ofRealFun, extAbs, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one,
          ofReal_of_nonneg (abs_nonneg _)]
      · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt f L x } := fun h => hx h.1
        simp only [ofRealFun, fp, if_neg hnot, extAbs, TINT_DEF_00024_nnIndicator, if_neg hx,
          mul_zero, abs_zero]; rfl
    refine (TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D (ofRealFun fp)).mpr ⟨h54.2.2.1, ?_⟩
    rw [habs_eq]
    exact lt_of_le_of_lt h54.2.2.2.1 (by rw [ofReal_of_nonneg htv_nn]; trivial)
  have hfac_ac : TINT_DEF_00045_IsACOnIcc a b f_ac := by
    simpa [f_ac] using (TINT_PRO_00052_lebesgue_integral_ac hab hfp_L1I).2 0
  have hfac_bv : TINT_DEF_00011_IsBV hab f_ac :=
    (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab f_ac).2 hfac_ac |>.2.2
  have hfac_a : f_ac a = 0 := l1IntegralOn_singleton_zero_dec fp
  have hfs_a : f_s a = 0 := by dsimp [f_s]; rw [hfac_a]; ring
  have hfs_bv : TINT_DEF_00011_IsBV hab f_s := by
    have heq : f_s = fun x => f x + (-1) * (f_ac x + f a) := funext fun x => by dsimp [f_s]; ring
    rw [heq]
    have hconst : TINT_DEF_00011_IsBV hab (fun _ => f a) := ⟨0, by rintro _ ⟨P, rfl⟩; simp [TINT_DEF_00011_partitionVar]⟩
    exact (TINT_PRO_00018_add hab hf (TINT_PRO_00018_smul hab (-1) (TINT_PRO_00018_add hab hfac_bv hconst).1).1).1
  have hfac_d : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → HasDerivAt f_ac (fp x) x) := by
    have h := (TINT_THM_00056_lebesgue_ftc hab (fun x => f_ac x)).1.2.1 (ofRealFun fp) hfp_L1I
      (fun x _ => by simp [f_ac, hfac_a])
    exact h
  have hfs_sing : TINT_DEF_00046_IsSingularBV a b f_s := by
    obtain ⟨Z, hZm, hZ0, hZc⟩ := hfac_d
    refine ⟨{ x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt f L x } ∪ Z,
      TINT_DEF_00022_lebesgueSigma1D.union_mem h54.1 hZm,
      le_antisymm (le_trans (lebesgue1D_union_le _ _) (by
        change TINT_DEF_00022_lebesgueMeasure1D _ + TINT_DEF_00022_lebesgueMeasure1D _ ≤ 0
        rw [h54.2.1, hZ0, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
      fun x hx hxI => ?_⟩
    obtain ⟨L, hL⟩ := not_not.mp (fun h => hx (Or.inl ⟨hxI, h⟩))
    have hfp_x : fp x = L := by
      have hm : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt f L x } := ⟨hxI, fun h => h.2 ⟨L, hL⟩⟩
      simp only [fp, if_pos hm, hL.deriv]
    have hGd : HasDerivAt f_ac L x := by
      have h1 := hZc x (fun h => hx (Or.inr h)) hxI
      change HasDerivAt f_ac (fp x) x at h1
      rwa [hfp_x] at h1
    exact ((hL.sub (hasDerivAt_const x (f a))).sub hGd).congr_deriv (by ring)
  have huniq1 : ∀ g_ac g_s : ℝ → ℝ, TINT_DEF_00045_IsACOnIcc a b g_ac → TINT_DEF_00046_IsSingularBV a b g_s →
      g_ac a = 0 → g_s a = 0 → (∀ x ∈ Set.Icc a b, f x = f a + g_ac x + g_s x) →
      (∀ x ∈ Set.Icc a b, g_ac x = f_ac x ∧ g_s x = f_s x) := by
    intro g_ac g_s hga hgs hga0 hgs0 heq
    let h : ℝ → ℝ := fun x => g_ac x - f_ac x
    have hh_ac : TINT_DEF_00045_IsACOnIcc a b h := by
      have : h = fun x => 1 * g_ac x + (-1) * f_ac x := funext fun x => by dsimp [h]; ring
      rw [this]; exact ((TINT_PRO_00051_ac_algebra_and_closed_banach hab).1 g_ac f_ac hga hfac_ac).1 1 (-1)
    have hh_d0 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → HasDerivAt h 0 x) := by
      obtain ⟨Z1, hZ1m, hZ10, hZ1c⟩ := hfs_sing
      obtain ⟨Z2, hZ2m, hZ20, hZ2c⟩ := hgs
      have hab_n : ({a, b} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
          TINT_DEF_00022_lebesgueMeasure1D {a, b} = 0 := by
        refine ⟨by rw [show ({a, b} : Set ℝ) = {a} ∪ {b} by ext x; simp [or_comm]]
                   exact TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_singleton a).1 (lebesgue1D_singleton b).1,
                le_antisymm (le_trans (lebesgue1D_union_le {a} {b}) (by
                  change TINT_DEF_00022_lebesgueMeasure1D {a} + TINT_DEF_00022_lebesgueMeasure1D {b} ≤ 0
                  rw [(lebesgue1D_singleton a).2, (lebesgue1D_singleton b).2, add_zero]))
                  (TINT_DEF_00015_NNExtReal.zero_le _)⟩
      refine ⟨(Z1 ∪ Z2) ∪ {a, b},
        TINT_DEF_00022_lebesgueSigma1D.union_mem (TINT_DEF_00022_lebesgueSigma1D.union_mem hZ1m hZ2m) hab_n.1,
        le_antisymm (le_trans (lebesgue1D_union_le _ _) (by
          change TINT_DEF_00022_lebesgueMeasure1D (Z1 ∪ Z2) + TINT_DEF_00022_lebesgueMeasure1D {a, b} ≤ 0
          have h12 : TINT_DEF_00022_lebesgueMeasure1D (Z1 ∪ Z2) = 0 :=
            le_antisymm (le_trans (lebesgue1D_union_le Z1 Z2) (by
              change TINT_DEF_00022_lebesgueMeasure1D Z1 + TINT_DEF_00022_lebesgueMeasure1D Z2 ≤ 0
              rw [hZ10, hZ20, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _)
          rw [h12, hab_n.2, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
        fun x hx hxI => ?_⟩
      have hxa : x ≠ a := fun h => hx (Or.inr (Or.inl h))
      have hxb : x ≠ b := fun h => hx (Or.inr (Or.inr h))
      have hxO : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩
      have hd := (hZ1c x (fun h => hx (Or.inl (Or.inl h))) hxI).sub (hZ2c x (fun h => hx (Or.inl (Or.inr h))) hxI)
      rw [sub_zero] at hd
      have hev : h =ᶠ[nhds x] fun t => f_s t - g_s t :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxO) fun t ht => by
          dsimp [h, f_s]; linarith [heq t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
      exact hd.congr_of_eventuallyEq hev
    have hc := (TINT_COR_00020_const_of_lusinN_and_deriv_zero_ae hab h).2 hh_ac hh_d0
    intro x hx
    have h0 := hc x hx; dsimp [h] at h0; rw [hga0, hfac_a, sub_zero] at h0
    have h1 : g_ac x = f_ac x := by linarith
    exact ⟨h1, by dsimp [f_s]; linarith [heq x hx]⟩
  have hmono_pres : ∀ (g : ℝ → ℝ) (hg : MonotoneOn g (Set.Icc a b)),
      let gp : ℝ → ℝ := fun x => if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt g L x } then deriv g x else 0
      let g_ac : ℝ → ℝ := fun x => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun gp)
      let g_s : ℝ → ℝ := fun x => g x - g a - g_ac x
      MonotoneOn g_ac (Set.Icc a b) ∧ MonotoneOn g_s (Set.Icc a b) := fun g hg => by
    intro gp g_ac g_s
    have hgd := TINT_THM_00053_lebesgue_monotone_diff hab hg
    have hg_bv : TINT_DEF_00011_IsBV hab g := ⟨g b - g a, by
      rintro _ ⟨P, rfl⟩; unfold TINT_DEF_00011_partitionVar
      refine le_of_eq <| ?_
      calc ∑ k : Fin P.n, |g (P.rightPt k) - g (P.leftPt k)|
          = ∑ k : Fin P.n, (g (P.rightPt k) - g (P.leftPt k)) := Finset.sum_congr rfl fun k _ =>
            abs_of_nonneg (sub_nonneg.mpr (hg (P.subset_Icc _ (P.pts_mem ⟨k.val, by omega⟩))
              (P.subset_Icc _ (P.pts_mem ⟨k.val + 1, by omega⟩)) (le_of_lt (P.leftPt_lt_rightPt k))))
        _ = g b - g a := by
            have hs : ∀ m (hm : m ≤ P.n),
                ∑ k : Fin m, (g (P.pts ⟨k.val + 1, by omega⟩) - g (P.pts ⟨k.val, by omega⟩)) =
                  g (P.pts ⟨m, by omega⟩) - g (P.pts ⟨0, by omega⟩) := fun m hm => by
              induction m with | zero => simp | succ m ih =>
                rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]; ring
            have htot := hs P.n le_rfl
            have h0 := (partition_pts_endpoints_dec P).1
            have hn := (partition_pts_endpoints_dec P).2
            rw [h0, hn] at htot; exact htot⟩
    have hgp_nn : ∀ x, 0 ≤ gp x := fun x => by
      by_cases hx : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt g L x }
      · exact hgd.2.2.1 x hx
      · simp only [gp, if_neg hx, le_rfl]
    have hgp_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun gp x) (extIndicator (Set.Icc a b) x)) :=
      l1Int_of_nonneg_bound_dec hab hgp_nn hgd.2.2.2.1 (lt_of_le_of_lt hgd.2.2.2.2 (by
        rw [ofReal_of_nonneg (sub_nonneg.mpr (hg ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)))]; trivial))
    have hsub_int : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
        g_ac v - g_ac u = (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal (gp t))).toReal :=
      fun u v hu huv hvb => by
        have hind_eq : ∀ s t, a ≤ s → t ≤ b →
            TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc s t)
              (fun x => TINT_CNV_00002_mulMeasure (ofRealFun gp x) (extIndicator (Set.Icc a b) x)) =
            TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc s t) (ofRealFun gp) :=
          fun s t has htb => by
            unfold TINT_DEF_00028_l1IntegralOn; congr 1; funext x
            by_cases hx : x ∈ Set.Icc s t
            · have hxab : x ∈ Set.Icc a b := ⟨le_trans has hx.1, le_trans hx.2 htb⟩
              simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hx, if_pos hxab, mul_one,
                ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
            · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx,
                ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
              by_cases hxab : x ∈ Set.Icc a b <;> simp [hxab]
        have h1 : g_ac v - g_ac u = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (ofRealFun gp) := by
          have hadd := l1IntegralOn_add_disjoint_fin (_a := a) (_b := b) hgp_L1I hu huv
          rw [hind_eq a v le_rfl hvb, hind_eq a u le_rfl (le_trans huv hvb), hind_eq u v hu hvb] at hadd
          dsimp [g_ac]; linarith only [hadd]
        rw [h1]; unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        have hp : (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun gp t) (extIndicator (Set.Icc u v) t))) =
            fun t => ofReal (gp t) * TINT_DEF_00024_nnIndicator (Set.Icc u v) t := funext fun t => by
          by_cases ht : t ∈ Set.Icc u v
          · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos ht,
              mul_one, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
              extPosPart_finite, max_eq_left (hgp_nn t), ofReal_of_nonneg (hgp_nn t)]
          · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg ht,
              mul_zero, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
              extPosPart_finite, max_self, ofReal_zero_dec]
        have hn : (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun gp t) (extIndicator (Set.Icc u v) t))) =
            fun _ => 0 := funext fun t => by
          by_cases ht : t ∈ Set.Icc u v
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos ht, mul_one, ofRealFun,
              TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart_finite,
              max_eq_right (neg_nonpos.mpr (hgp_nn t)), ofReal_zero_dec]
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg ht, mul_zero, ofRealFun,
              TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart_finite,
              neg_zero, max_self, ofReal_zero_dec]
        rw [hp, hn]
        have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => 0) = 0 :=
          (TINT_PRO_00032_zero_and_finite_ae _ (nnMeasurable_const_dec _ 0)).1.mpr
            ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty, fun _ _ => rfl⟩
        rw [hneg0]; change _ - 0 = _; rw [sub_zero]; rfl
    constructor
    · intro u hu v hv huv
      have h := hsub_int u v hu.1 huv hv.2
      have hnn : 0 ≤ (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal (gp t))).toReal := by
        cases TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal (gp t)) with
        | finite _ hr => exact hr
        | posInf => exact le_rfl
      linarith
    · intro u hu v hv huv
      rcases eq_or_lt_of_le huv with rfl | huv'
      · exact le_rfl
      have hguv := TINT_THM_00053_lebesgue_monotone_diff huv' (hg.mono fun t ht => ⟨le_trans hu.1 ht.1, le_trans ht.2 hv.2⟩)
      have hae_uv : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
          (fun t => ofReal (gp t) * TINT_DEF_00024_nnIndicator (Set.Icc u v) t =
            ofReal (if t ∈ Set.Icc u v \ { t ∈ Set.Icc u v | ¬ ∃ L, HasDerivAt g L t } then deriv g t else 0) *
              TINT_DEF_00024_nnIndicator (Set.Icc u v) t) :=
        ⟨{ t ∈ Set.Icc u v | ¬ ∃ L, HasDerivAt g L t }, hguv.1, hguv.2.1, fun t ht => by
          by_cases htuv : t ∈ Set.Icc u v
          · have htd : ∃ L, HasDerivAt g L t := by by_contra hn; exact ht ⟨htuv, hn⟩
            have hm1 : t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt g L t } :=
              ⟨⟨le_trans hu.1 htuv.1, le_trans htuv.2 hv.2⟩, fun h => h.2 htd⟩
            have hm2 : t ∈ Set.Icc u v \ { t ∈ Set.Icc u v | ¬ ∃ L, HasDerivAt g L t } := ⟨htuv, fun h => h.2 htd⟩
            simp only [TINT_DEF_00024_nnIndicator, if_pos htuv, mul_one, gp, hm1, hm2, ↓reduceIte]
          · simp [TINT_DEF_00024_nnIndicator, htuv]⟩
      have hle_nn : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal (gp t)) ≤
          ofReal (g v - g u) := by
        have h1 := (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae_uv
        change TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal (gp t)) = _ at h1
        rw [h1]; exact hguv.2.2.2.2
      have hbd_r : (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal (gp t))).toReal ≤
          g v - g u := by
        cases hval : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal (gp t)) with
        | posInf =>
          rw [hval, ofReal_of_nonneg (sub_nonneg.mpr (hg hu hv huv))] at hle_nn; exact (nomatch hle_nn)
        | finite rv hrv =>
          rw [hval, ofReal_of_nonneg (sub_nonneg.mpr (hg hu hv huv))] at hle_nn; exact hle_nn
      dsimp [g_s]; linarith [hsub_int u v hu.1 huv hv.2]
  -- Aditividad exacta de la variación total `V_a^b(f) = ∫ |f'| + V_a^b(f_s)`
  have hvar_add : ofReal (TINT_DEF_00011_totalVar a b f) =
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun t => ofReal |fp t|) +
      ofReal (TINT_DEF_00011_totalVar a b f_s) := by
    have hP_m := hmono_pres (TINT_DEF_00044_posVar a f) hJ.2.1
    have hN_m := hmono_pres (TINT_DEF_00044_negVar a f) hJ.2.2.1
    have hT_m := hmono_pres (TINT_DEF_00044_varCum a f) hJ.1
    have hfac_var := (TINT_THM_00056_lebesgue_ftc hab f_ac).2.1 hfac_ac b ⟨le_of_lt hab, le_rfl⟩
    have hfac_var_eq : ofReal (TINT_DEF_00011_totalVar a b f_ac) =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun t => ofReal |fp t|) := by
      have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
          (fun t => ofReal |if t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt f_ac L t } then deriv f_ac t else 0| *
            TINT_DEF_00024_nnIndicator (Set.Icc a b) t =
            ofReal |fp t| * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) := by
        obtain ⟨Z, hZm, hZ0, hZc⟩ := hfac_d
        refine ⟨Z, hZm, hZ0, fun t ht => ?_⟩
        by_cases htI : t ∈ Set.Icc a b
        · have hd := hZc t ht htI
          have hm : t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt f_ac L t } := ⟨htI, fun h => h.2 ⟨fp t, hd⟩⟩
          simp only [TINT_DEF_00024_nnIndicator, if_pos htI, mul_one, hm, ↓reduceIte, hd.deriv]
        · simp [TINT_DEF_00024_nnIndicator, htI]
      exact hfac_var.trans ((TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae)
    have hfs_tv_nn : 0 ≤ TINT_DEF_00011_totalVar a b f_s := by
      let P0 := TINT_LEM_00003_equidistant hab 1 Nat.one_pos
      exact le_trans (partitionVar_nonneg f_s P0) (partitionVar_le_totalVar hfs_bv P0)
    have hfac_tv_nn : 0 ≤ TINT_DEF_00011_totalVar a b f_ac := by
      let P0 := TINT_LEM_00003_equidistant hab 1 Nat.one_pos
      exact le_trans (partitionVar_nonneg f_ac P0) (partitionVar_le_totalVar hfac_bv P0)
    rw [← hfac_var_eq]
    have hle1 : TINT_DEF_00011_totalVar a b f ≤ TINT_DEF_00011_totalVar a b f_ac + TINT_DEF_00011_totalVar a b f_s := by
      have h := (TINT_PRO_00018_add hab hfac_bv hfs_bv).2
      have heq_tv : TINT_DEF_00011_totalVar a b f = TINT_DEF_00011_totalVar a b (fun x => f_ac x + f_s x) := by
        unfold TINT_DEF_00011_totalVar; rw [dif_pos hab, dif_pos hab]
        congr 1; ext r; simp only [Set.mem_range]; constructor
        · rintro ⟨P, rfl⟩; exact ⟨P, Finset.sum_congr rfl fun j _ => by dsimp [f_s]; ring_nf⟩
        · rintro ⟨P, rfl⟩; exact ⟨P, Finset.sum_congr rfl fun j _ => by dsimp [f_s]; ring_nf⟩
      rwa [heq_tv]
    have hle2 : TINT_DEF_00011_totalVar a b f_s ≤ TINT_DEF_00011_totalVar a b f - TINT_DEF_00011_totalVar a b f_ac := by
      -- Usar la minimalidad de Jordan sobre `P_s` y `N_s`
      let Pp : ℝ → ℝ := fun x => if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_posVar a f) L x }
        then deriv (TINT_DEF_00044_posVar a f) x else 0
      let Np : ℝ → ℝ := fun x => if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_negVar a f) L x }
        then deriv (TINT_DEF_00044_negVar a f) x else 0
      let Tp : ℝ → ℝ := fun x => if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_varCum a f) L x }
        then deriv (TINT_DEF_00044_varCum a f) x else 0
      let P_ac : ℝ → ℝ := fun x => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun Pp)
      let N_ac : ℝ → ℝ := fun x => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun Np)
      let T_ac : ℝ → ℝ := fun x => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun Tp)
      let P_s : ℝ → ℝ := fun x => TINT_DEF_00044_posVar a f x - P_ac x
      let N_s : ℝ → ℝ := fun x => TINT_DEF_00044_negVar a f x - N_ac x
      have hPd := TINT_THM_00053_lebesgue_monotone_diff hab hJ.2.1
      have hNd := TINT_THM_00053_lebesgue_monotone_diff hab hJ.2.2.1
      have hTd := TINT_THM_00053_lebesgue_monotone_diff hab hJ.1
      have hPs_m : MonotoneOn P_s (Set.Icc a b) := by simpa [P_s, P_ac, Pp, hJ.2.2.2.2.1] using hP_m.2
      have hNs_m : MonotoneOn N_s (Set.Icc a b) := by simpa [N_s, N_ac, Np, hJ.2.2.2.2.2.1] using hN_m.2
      have hdiff_eq : ∀ x ∈ Set.Icc a b, f_s x = P_s x - N_s x := by
        -- Por unicidad en Parte (1): `f_ac = P_ac - N_ac`
        have hPa : P_ac a = 0 := l1IntegralOn_singleton_zero_dec Pp
        have hNa : N_ac a = 0 := l1IntegralOn_singleton_zero_dec Np
        have hPp_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
            (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Pp x) (extIndicator (Set.Icc a b) x)) :=
          l1Int_of_nonneg_bound_dec hab (fun x => by
              by_cases hx : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_posVar a f) L x }
              · exact hPd.2.2.1 x hx
              · dsimp only [Pp]; rw [if_neg hx])
            hPd.2.2.2.1 (lt_of_le_of_lt hPd.2.2.2.2 (by
              rw [ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)))]; trivial))
        have hNp_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
            (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Np x) (extIndicator (Set.Icc a b) x)) :=
          l1Int_of_nonneg_bound_dec hab (fun x => by
              by_cases hx : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_negVar a f) L x }
              · exact hNd.2.2.1 x hx
              · dsimp only [Np]; rw [if_neg hx])
            hNd.2.2.2.1 (lt_of_le_of_lt hNd.2.2.2.2 (by
              rw [ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)))]; trivial))
        have hPac_ac : TINT_DEF_00045_IsACOnIcc a b P_ac := by simpa [P_ac] using (TINT_PRO_00052_lebesgue_integral_ac hab hPp_L1I).2 0
        have hNac_ac : TINT_DEF_00045_IsACOnIcc a b N_ac := by simpa [N_ac] using (TINT_PRO_00052_lebesgue_integral_ac hab hNp_L1I).2 0
        have hPac_d := (TINT_THM_00056_lebesgue_ftc hab P_ac).1.2.1 (ofRealFun Pp) hPp_L1I (fun x _ => by simp [P_ac, hPa])
        have hNac_d := (TINT_THM_00056_lebesgue_ftc hab N_ac).1.2.1 (ofRealFun Np) hNp_L1I (fun x _ => by simp [N_ac, hNa])
        have hgs_sing : TINT_DEF_00046_IsSingularBV a b (fun x => P_s x - N_s x) := by
          obtain ⟨ZP, hZPm, hZP0, hZPc⟩ := hPac_d
          obtain ⟨ZN, hZNm, hZN0, hZNc⟩ := hNac_d
          refine ⟨({ x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_posVar a f) L x } ∪
              { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_negVar a f) L x }) ∪ (ZP ∪ ZN),
            TINT_DEF_00022_lebesgueSigma1D.union_mem (TINT_DEF_00022_lebesgueSigma1D.union_mem hPd.1 hNd.1)
              (TINT_DEF_00022_lebesgueSigma1D.union_mem hZPm hZNm),
            leb1D_union_zero (leb1D_union_zero hPd.2.1 hNd.2.1) (leb1D_union_zero hZP0 hZN0),
            fun x hx hxI => ?_⟩
          obtain ⟨LP, hLP⟩ := not_not.mp (fun h => hx (Or.inl (Or.inl ⟨hxI, h⟩)))
          obtain ⟨LN, hLN⟩ := not_not.mp (fun h => hx (Or.inl (Or.inr ⟨hxI, h⟩)))
          have hPpx : Pp x = LP := by
            have hm : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_posVar a f) L x } := ⟨hxI, fun h => h.2 ⟨LP, hLP⟩⟩
            simp only [Pp, if_pos hm, hLP.deriv]
          have hNpx : Np x = LN := by
            have hm : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_negVar a f) L x } := ⟨hxI, fun h => h.2 ⟨LN, hLN⟩⟩
            simp only [Np, if_pos hm, hLN.deriv]
          have hPd_x : HasDerivAt P_ac LP x := by
            have h1 := hZPc x (fun h => hx (Or.inr (Or.inl h))) hxI
            change HasDerivAt P_ac (Pp x) x at h1; rwa [hPpx] at h1
          have hNd_x : HasDerivAt N_ac LN x := by
            have h1 := hZNc x (fun h => hx (Or.inr (Or.inr h))) hxI
            change HasDerivAt N_ac (Np x) x at h1; rwa [hNpx] at h1
          exact ((hLP.sub hPd_x).sub (hLN.sub hNd_x)).congr_deriv (by ring)
        have hPN_ac : TINT_DEF_00045_IsACOnIcc a b (fun x => P_ac x - N_ac x) := by
          have : (fun x => P_ac x - N_ac x) = fun x => 1 * P_ac x + (-1) * N_ac x := funext fun x => by ring
          rw [this]; exact ((TINT_PRO_00051_ac_algebra_and_closed_banach hab).1 P_ac N_ac hPac_ac hNac_ac).1 1 (-1)
        exact fun x hx => (huniq1 (fun t => P_ac t - N_ac t) (fun t => P_s t - N_s t) hPN_ac hgs_sing
          (by rw [hPa, hNa]; ring) (by dsimp [P_s, N_s]; rw [hJ.2.2.2.2.1, hJ.2.2.2.2.2.1, hPa, hNa]; ring)
          (fun t ht => by dsimp [P_s, N_s]; linarith [hJ.2.2.2.2.2.2.1 t ht]) x hx).2.symm
      have hTac_eq : T_ac b = TINT_DEF_00011_totalVar a b f_ac := by
        have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
            (fun t => TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc a b) t) =
              TINT_CNV_00002_mulMeasure (ofRealFun Tp t) (extIndicator (Set.Icc a b) t)) := by
          obtain ⟨ZT, hZTm, hZT0, hZTc⟩ := h54.2.2.2.2
          refine ⟨{ t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt f L t } ∪ ZT,
            TINT_DEF_00022_lebesgueSigma1D.union_mem h54.1 hZTm,
            leb1D_union_zero h54.2.1 hZT0,
            fun t ht => ?_⟩
          by_cases htI : t ∈ Set.Icc a b
          · obtain ⟨L, hL⟩ := not_not.mp (fun h => ht (Or.inl ⟨htI, h⟩))
            have hdT := hZTc t (fun h => ht (Or.inr h)) htI
            have hm1 : t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_varCum a f) L t } :=
              ⟨htI, fun h => h.2 ⟨|deriv f t|, hdT⟩⟩
            have hm2 : t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt f L t } := ⟨htI, fun h => h.2 ⟨L, hL⟩⟩
            simp only [Tp, fp, if_pos hm1, if_pos hm2, hdT.deriv, ofRealFun, extIndicator,
              TINT_DEF_00024_indicator, if_pos htI, mul_one, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg htI,
              TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
            change TINT_DEF_00015_ExtReal.finite (|fp t| * 0) = TINT_DEF_00015_ExtReal.finite (Tp t * 0)
            simp only [mul_zero]
        have hTp_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
            (fun t => TINT_CNV_00002_mulMeasure (ofRealFun Tp t) (extIndicator (Set.Icc a b) t)) :=
          l1Int_of_nonneg_bound_dec hab (fun x => by
              by_cases hx : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_varCum a f) L x }
              · exact hTd.2.2.1 x hx
              · dsimp only [Tp]; rw [if_neg hx])
            hTd.2.2.2.1 (lt_of_le_of_lt hTd.2.2.2.2 (by
              rw [ofReal_of_nonneg (sub_nonneg.mpr (hJ.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)))]; trivial))
        have hinv := (TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hTp_L1I
          (TINT_PRO_00030_algebra _ (fun r => (TINT_PRO_00030_algebra _ h54.2.2.1 h54.2.2.1).2.2.2.1 r)
            (extIndicator_Icc_meas_dec hab)).2.2.1 hae).2
        have hI_eq : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun (fun t => |fp t|)) =
            (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun t => ofReal |fp t|)).toReal := by
          unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
          have hp : (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc a b) t))) =
              fun t => ofReal |fp t| * TINT_DEF_00024_nnIndicator (Set.Icc a b) t := funext fun t => by
            by_cases ht : t ∈ Set.Icc a b
            · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos ht,
                mul_one, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
                extPosPart_finite, max_eq_left (abs_nonneg (fp t)), ofReal_of_nonneg (abs_nonneg (fp t))]
            · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg ht,
                mul_zero, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
                extPosPart_finite, max_self, ofReal_zero_dec]
          have hn : (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc a b) t))) =
              fun _ => 0 := funext fun t => by
            by_cases ht : t ∈ Set.Icc a b
            · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos ht, mul_one, ofRealFun,
                TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart_finite,
                max_eq_right (neg_nonpos.mpr (abs_nonneg (fp t))), ofReal_zero_dec]
            · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg ht, mul_zero, ofRealFun,
                TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart_finite,
                neg_zero, max_self, ofReal_zero_dec]
          rw [hp, hn]
          have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => 0) = 0 :=
            (TINT_PRO_00032_zero_and_finite_ae _ (nnMeasurable_const_dec _ 0)).1.mpr
              ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty, fun _ _ => rfl⟩
          rw [hneg0]; change _ - 0 = _; rw [sub_zero]; rfl
        have hinv_r : T_ac b = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun (fun t => |fp t|)) :=
          hinv.symm
        rw [hinv_r, hI_eq, ← hfac_var_eq, ofReal_of_nonneg hfac_tv_nn]; rfl
      have hPN_sum : P_ac b + N_ac b = T_ac b := by
        have hsum_ae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
            (fun t => TINT_DEF_00028_l1Add
              (fun s => extSmul 1 (TINT_CNV_00002_mulMeasure (ofRealFun Pp s) (extIndicator (Set.Icc a b) s)))
              (fun s => extSmul 1 (TINT_CNV_00002_mulMeasure (ofRealFun Np s) (extIndicator (Set.Icc a b) s))) t =
              TINT_CNV_00002_mulMeasure (ofRealFun Tp t) (extIndicator (Set.Icc a b) t)) := by
          refine ⟨{ t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_posVar a f) L t } ∪
            { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_negVar a f) L t } ∪ {a, b},
            TINT_DEF_00022_lebesgueSigma1D.union_mem (TINT_DEF_00022_lebesgueSigma1D.union_mem hPd.1 hNd.1)
              (pair_null_dec a b).1,
            leb1D_union_zero (leb1D_union_zero hPd.2.1 hNd.2.1) (pair_null_dec a b).2,
            fun t ht => ?_⟩
          by_cases htI : t ∈ Set.Icc a b
          · have hta : t ≠ a := fun h => ht (Or.inr (Or.inl h))
            have htb : t ≠ b := fun h => ht (Or.inr (Or.inr h))
            have htO : t ∈ Set.Ioo a b := ⟨lt_of_le_of_ne htI.1 (Ne.symm hta), lt_of_le_of_ne htI.2 htb⟩
            obtain ⟨LP, hLP⟩ := not_not.mp (fun h => ht (Or.inl (Or.inl ⟨htI, h⟩)))
            obtain ⟨LN, hLN⟩ := not_not.mp (fun h => ht (Or.inl (Or.inr ⟨htI, h⟩)))
            have hev : TINT_DEF_00044_varCum a f =ᶠ[nhds t] fun s => TINT_DEF_00044_posVar a f s + TINT_DEF_00044_negVar a f s :=
              Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htO) fun s hs => hJ.2.2.2.2.2.2.2.1 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
            have hdT := (hLP.add hLN).congr_of_eventuallyEq hev
            have hmP : t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_posVar a f) L t } := ⟨htI, fun h => h.2 ⟨LP, hLP⟩⟩
            have hmN : t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_negVar a f) L t } := ⟨htI, fun h => h.2 ⟨LN, hLN⟩⟩
            have hmT : t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_varCum a f) L t } := ⟨htI, fun h => h.2 ⟨_, hdT⟩⟩
            have h1 : Pp t = LP := by simp only [Pp, if_pos hmP, hLP.deriv]
            have h2 : Np t = LN := by simp only [Np, if_pos hmN, hLN.deriv]
            have h3 : Tp t = LP + LN := by simp only [Tp, if_pos hmT, hdT.deriv]
            simp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, extIndicator, TINT_DEF_00024_indicator,
              if_pos htI, mul_one, one_mul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
              h1, h2, h3]
          · simp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, extIndicator, TINT_DEF_00024_indicator,
              if_neg htI, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
            congr 1; ring
        have hPp_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
            (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Pp x) (extIndicator (Set.Icc a b) x)) :=
          l1Int_of_nonneg_bound_dec hab (fun x => by
              by_cases hx : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_posVar a f) L x }
              · exact hPd.2.2.1 x hx
              · dsimp only [Pp]; rw [if_neg hx])
            hPd.2.2.2.1 (lt_of_le_of_lt hPd.2.2.2.2 (by
              rw [ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)))]; trivial))
        have hNp_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
            (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Np x) (extIndicator (Set.Icc a b) x)) :=
          l1Int_of_nonneg_bound_dec hab (fun x => by
              by_cases hx : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_negVar a f) L x }
              · exact hNd.2.2.1 x hx
              · dsimp only [Np]; rw [if_neg hx])
            hNd.2.2.2.1 (lt_of_le_of_lt hNd.2.2.2.2 (by
              rw [ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)))]; trivial))
        have hlin := TINT_PRO_00033_linearity TINT_DEF_00022_lebesgueMeasure1D hPp_L1I hNp_L1I 1 1
        have hsum_ae' : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
            (fun t => TINT_CNV_00002_mulMeasure (ofRealFun Tp t) (extIndicator (Set.Icc a b) t) =
              TINT_DEF_00028_l1Add
                (fun s => extSmul 1 (TINT_CNV_00002_mulMeasure (ofRealFun Pp s) (extIndicator (Set.Icc a b) s)))
                (fun s => extSmul 1 (TINT_CNV_00002_mulMeasure (ofRealFun Np s) (extIndicator (Set.Icc a b) s))) t) := by
          obtain ⟨Z, hZm, hZ0, hZc⟩ := hsum_ae
          exact ⟨Z, hZm, hZ0, fun t ht => (hZc t ht).symm⟩
        have hinv := (TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hlin.1
          (TINT_PRO_00030_algebra _ hTd.2.2.2.1 (extIndicator_Icc_meas_dec hab)).2.2.1 hsum_ae').2
        have h2 := hlin.2; rw [one_mul, one_mul] at h2
        exact h2.symm.trans hinv.symm
      have hPs_a : P_s a = 0 := by
        dsimp only [P_s, P_ac]; rw [hJ.2.2.2.2.1, l1IntegralOn_singleton_zero_dec Pp, sub_self]
      have hNs_a : N_s a = 0 := by
        dsimp only [N_s, N_ac]; rw [hJ.2.2.2.2.2.1, l1IntegralOn_singleton_zero_dec Np, sub_self]
      have hmin_s : TINT_DEF_00011_totalVar a b f_s ≤ (P_s b - P_s a) + (N_s b - N_s a) := by
        rw [TINT_DEF_00011_totalVar, dif_pos hab]
        let P0 := TINT_LEM_00003_equidistant hab 1 Nat.one_pos
        refine csSup_le ⟨_, P0, rfl⟩ ?_; rintro _ ⟨P, rfl⟩
        unfold TINT_DEF_00011_partitionVar
        calc ∑ k : Fin P.n, |f_s (P.rightPt k) - f_s (P.leftPt k)|
            ≤ ∑ k : Fin P.n, ((P_s (P.rightPt k) - P_s (P.leftPt k)) + (N_s (P.rightPt k) - N_s (P.leftPt k))) :=
              Finset.sum_le_sum fun k _ => by
                have hl := P.subset_Icc _ (P.pts_mem ⟨k.val, by omega⟩)
                have hr := P.subset_Icc _ (P.pts_mem ⟨k.val + 1, by omega⟩)
                have heqR := hdiff_eq (P.rightPt k) hr
                have heqL := hdiff_eq (P.leftPt k) hl
                rw [heqR, heqL,
                    show P_s (P.rightPt k) - N_s (P.rightPt k) - (P_s (P.leftPt k) - N_s (P.leftPt k)) =
                      (P_s (P.rightPt k) - P_s (P.leftPt k)) - (N_s (P.rightPt k) - N_s (P.leftPt k)) by ring]
                have hP_nn : 0 ≤ P_s (P.rightPt k) - P_s (P.leftPt k) :=
                  sub_nonneg.mpr (hPs_m hl hr (le_of_lt (P.leftPt_lt_rightPt k)))
                have hN_nn : 0 ≤ N_s (P.rightPt k) - N_s (P.leftPt k) :=
                  sub_nonneg.mpr (hNs_m hl hr (le_of_lt (P.leftPt_lt_rightPt k)))
                exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg hP_nn, abs_of_nonneg hN_nn])
          _ = (P_s b - P_s a) + (N_s b - N_s a) := by
              rw [Finset.sum_add_distrib]
              have htel : ∀ φ : ℝ → ℝ, ∑ k : Fin P.n, (φ (P.rightPt k) - φ (P.leftPt k)) = φ b - φ a := fun φ => by
                have hs : ∀ m (hm : m ≤ P.n), ∑ k : Fin m, (φ (P.pts ⟨k.val + 1, by omega⟩) - φ (P.pts ⟨k.val, by omega⟩)) = φ (P.pts ⟨m, by omega⟩) - φ (P.pts ⟨0, by omega⟩) := fun m hm => by
                  induction m with | zero => simp | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]; ring
                have := hs P.n le_rfl
                have h0 := (partition_pts_endpoints_dec P).1
                have hn := (partition_pts_endpoints_dec P).2
                rwa [h0, hn] at this
              rw [htel P_s, htel N_s]
      rw [hPs_a, hNs_a, sub_zero, sub_zero] at hmin_s
      have hTb : TINT_DEF_00044_posVar a f b + TINT_DEF_00044_negVar a f b = TINT_DEF_00011_totalVar a b f :=
        (hJ.2.2.2.2.2.2.2.1 b ⟨le_of_lt hab, le_rfl⟩).symm
      dsimp only [P_s, N_s] at hmin_s; linarith
    rw [ofReal_of_nonneg htv_nn, ofReal_of_nonneg hfac_tv_nn, ofReal_of_nonneg hfs_tv_nn]
    have heq_r : TINT_DEF_00011_totalVar a b f = TINT_DEF_00011_totalVar a b f_ac + TINT_DEF_00011_totalVar a b f_s := by linarith
    change TINT_DEF_00015_NNExtReal.finite (TINT_DEF_00011_totalVar a b f) htv_nn =
      TINT_DEF_00015_NNExtReal.finite (TINT_DEF_00011_totalVar a b f_ac + TINT_DEF_00011_totalVar a b f_s)
        (add_nonneg hfac_tv_nn hfs_tv_nn)
    congr 1
  -- Parte (2): Escisión de la parte singular `f_s = f_salto + f_cs`
  let Df : Set ℝ := { t ∈ Set.Icc a b | ¬ ContinuousWithinAt f (Set.Icc a b) t }
  have hDf_count : Df.Countable := (TINT_PRO_00049_varCum_continuity_and_lateral hab hf).2.2
  haveI : Countable Df := hDf_count.to_subtype
  let α : Df → ℝ → ℝ := fun t x =>
    if t.val < x then TINT_DEF_00046_bvRightLim a b f t.val - f t.val else 0
  let β : Df → ℝ → ℝ := fun t x =>
    if t.val ≤ x then f t.val - TINT_DEF_00046_bvLeftLim a f t.val else 0
  have hlat := bv_lateral_unique hab hf
  have hPl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.1
  have hNl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.2.1
  have hsum_abs_bd : ∀ S : Finset Df,
      ∑ t ∈ S, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| + |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|) ≤
        TINT_DEF_00011_totalVar a b f := fun S => by
    let Sr := S.image Subtype.val
    have hinj : Set.InjOn (Subtype.val : Df → ℝ) (S : Set Df) := fun _ _ _ _ h => Subtype.ext h
    have hP_bd := hPl.2.2.2.2.1 Sr fun x hx => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact t.prop.1
    have hN_bd := hNl.2.2.2.2.1 Sr fun x hx => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact t.prop.1
    have hsum_eq : ∑ t ∈ S, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| + |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|) ≤
        ∑ t ∈ S, ((TINT_PRO_00046_rightLim b (TINT_DEF_00044_posVar a f) t.val - TINT_PRO_00046_leftLim a (TINT_DEF_00044_posVar a f) t.val) +
                  (TINT_PRO_00046_rightLim b (TINT_DEF_00044_negVar a f) t.val - TINT_PRO_00046_leftLim a (TINT_DEF_00044_negVar a f) t.val)) :=
      Finset.sum_le_sum fun t _ => by
        have ht := t.prop.1
        have hfeq : f t.val = f a + TINT_DEF_00044_posVar a f t.val - TINT_DEF_00044_negVar a f t.val := by
          linarith [hJ.2.2.2.2.2.2.1 t.val ht]
        have hR : TINT_DEF_00046_bvRightLim a b f t.val - f t.val =
            (TINT_PRO_00046_rightLim b (TINT_DEF_00044_posVar a f) t.val - TINT_DEF_00044_posVar a f t.val) -
            (TINT_PRO_00046_rightLim b (TINT_DEF_00044_negVar a f) t.val - TINT_DEF_00044_negVar a f t.val) := by
          dsimp [TINT_DEF_00046_bvRightLim]; linarith
        have hL : f t.val - TINT_DEF_00046_bvLeftLim a f t.val =
            (TINT_DEF_00044_posVar a f t.val - TINT_PRO_00046_leftLim a (TINT_DEF_00044_posVar a f) t.val) -
            (TINT_DEF_00044_negVar a f t.val - TINT_PRO_00046_leftLim a (TINT_DEF_00044_negVar a f) t.val) := by
          dsimp [TINT_DEF_00046_bvLeftLim]; linarith
        rw [hR, hL]
        have h1 := abs_sub (TINT_PRO_00046_rightLim b (TINT_DEF_00044_posVar a f) t.val - TINT_DEF_00044_posVar a f t.val)
          (TINT_PRO_00046_rightLim b (TINT_DEF_00044_negVar a f) t.val - TINT_DEF_00044_negVar a f t.val)
        have h2 := abs_sub (TINT_DEF_00044_posVar a f t.val - TINT_PRO_00046_leftLim a (TINT_DEF_00044_posVar a f) t.val)
          (TINT_DEF_00044_negVar a f t.val - TINT_PRO_00046_leftLim a (TINT_DEF_00044_negVar a f) t.val)
        rw [abs_of_nonneg (sub_nonneg.mpr (hPl.1 t.val ht).2), abs_of_nonneg (sub_nonneg.mpr (hNl.1 t.val ht).2)] at h1
        rw [abs_of_nonneg (sub_nonneg.mpr (hPl.1 t.val ht).1), abs_of_nonneg (sub_nonneg.mpr (hNl.1 t.val ht).1)] at h2
        linarith
    have hsum_img : ∑ t ∈ S, ((TINT_PRO_00046_rightLim b (TINT_DEF_00044_posVar a f) t.val - TINT_PRO_00046_leftLim a (TINT_DEF_00044_posVar a f) t.val) +
          (TINT_PRO_00046_rightLim b (TINT_DEF_00044_negVar a f) t.val - TINT_PRO_00046_leftLim a (TINT_DEF_00044_negVar a f) t.val)) =
        (∑ x ∈ Sr, (TINT_PRO_00046_rightLim b (TINT_DEF_00044_posVar a f) x - TINT_PRO_00046_leftLim a (TINT_DEF_00044_posVar a f) x)) +
        (∑ x ∈ Sr, (TINT_PRO_00046_rightLim b (TINT_DEF_00044_negVar a f) x - TINT_PRO_00046_leftLim a (TINT_DEF_00044_negVar a f) x)) := by
      rw [Finset.sum_add_distrib, Finset.sum_image hinj, Finset.sum_image hinj]
    have hT_b := hJ.2.2.2.2.2.2.2.1 b ⟨le_of_lt hab, le_rfl⟩
    rw [hJ.2.2.2.2.1] at hP_bd
    rw [hJ.2.2.2.2.2.1] at hN_bd
    rw [sub_zero] at hP_bd hN_bd
    change TINT_DEF_00011_totalVar a b f = _ at hT_b
    linarith
  have hsumm_w : Summable (fun t : Df => |TINT_DEF_00046_bvRightLim a b f t.val - f t.val| + |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|) :=
    summable_of_sum_le (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hsum_abs_bd
  have hsumm_α : ∀ x : ℝ, Summable (fun t : Df => α t x) := fun x =>
    Summable.of_norm_bounded hsumm_w fun t => by
      dsimp [α]; split_ifs
      · linarith [abs_nonneg (f t.val - TINT_DEF_00046_bvLeftLim a f t.val)]
      · simp only [abs_zero]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsumm_β : ∀ x : ℝ, Summable (fun t : Df => β t x) := fun x =>
    Summable.of_norm_bounded hsumm_w fun t => by
      dsimp [β]; split_ifs
      · linarith [abs_nonneg (TINT_DEF_00046_bvRightLim a b f t.val - f t.val)]
      · simp only [abs_zero]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsalto_eq : ∀ x ∈ Set.Icc a b, f_salto x = ∑' t : Df, (α t x + β t x) := fun x hx => by
    dsimp [f_salto, TINT_DEF_00046_jumpPart]
    rw [show (∑' t : Df, (α t x + β t x)) = (∑' t : Df, α t x) + (∑' t : Df, β t x) from
      (hsumm_α x).tsum_add (hsumm_β x)]
    have hsplit : ∀ t : Df, (if t.val < x then TINT_DEF_00046_bvRightLim a b f t.val - TINT_DEF_00046_bvLeftLim a f t.val else 0) =
        α t x + (if t.val < x then f t.val - TINT_DEF_00046_bvLeftLim a f t.val else 0) := fun t => by
      dsimp [α]; split_ifs <;> ring
    have hs1 : Summable (fun t : Df => if t.val < x then f t.val - TINT_DEF_00046_bvLeftLim a f t.val else 0) :=
      Summable.of_norm_bounded hsumm_w fun t => by
        split_ifs
        · rw [Real.norm_eq_abs]; linarith [abs_nonneg (TINT_DEF_00046_bvRightLim a b f t.val - f t.val)]
        · rw [norm_zero]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    simp_rw [hsplit]; rw [(hsumm_α x).tsum_add hs1, add_assoc]; congr 1
    by_cases hxD : x ∈ Df
    · have hβ_split : (fun t : Df => β t x) = fun t : Df =>
          (if t.val < x then f t.val - TINT_DEF_00046_bvLeftLim a f t.val else 0) +
          (if t = ⟨x, hxD⟩ then f x - TINT_DEF_00046_bvLeftLim a f x else 0) := funext fun t => by
        dsimp [β]; by_cases hlt : t.val < x
        · have hne : t ≠ ⟨x, hxD⟩ := fun h => ne_of_lt hlt (congrArg Subtype.val h)
          simp [hlt, le_of_lt hlt, hne]
        · by_cases heq : t.val = x
          · have : t = ⟨x, hxD⟩ := Subtype.ext heq; simp [this]
          · have hne : t ≠ ⟨x, hxD⟩ := fun h => heq (congrArg Subtype.val h)
            simp [hlt, show ¬ (t.val ≤ x) from fun h => heq (le_antisymm h (le_of_not_gt hlt)), hne]
      have hsumm_ite : Summable (fun t : Df => if t = ⟨x, hxD⟩ then f x - TINT_DEF_00046_bvLeftLim a f x else 0) :=
        summable_of_ne_finset_zero (s := {⟨x, hxD⟩}) fun t ht => if_neg (by simpa using ht)
      rw [hβ_split, hs1.tsum_add hsumm_ite, tsum_ite_eq]
    · have h0 : f x - TINT_DEF_00046_bvLeftLim a f x = 0 := by
        have hc : ContinuousWithinAt f (Set.Icc a b) x := by by_contra hn; exact hxD ⟨hx, hn⟩
        rw [(bv_right_jump_eq_zero_of_cont hab hf hx hc).2, sub_self]
      rw [h0, add_zero]
      congr 1; funext t; dsimp [β]
      by_cases hlt : t.val < x
      · simp [hlt, le_of_lt hlt]
      · by_cases heq : t.val = x
        · exact (hxD (heq ▸ t.prop)).elim
        · simp [hlt, show ¬ (t.val ≤ x) from fun h => heq (le_antisymm h (le_of_not_gt hlt))]
  have hsalto_a : f_salto a = 0 := by
    rw [hsalto_eq a ⟨le_rfl, le_of_lt hab⟩]
    have hz : ∀ t : Df, α t a + β t a = 0 := fun t => by
      dsimp [α, β]
      rw [if_neg (not_lt_of_ge t.prop.1.1)]
      split_ifs with hle
      · have heq : t.val = a := le_antisymm hle t.prop.1.1
        rw [heq, hlat.2.1]; ring
      · ring
    simp_rw [hz]; exact tsum_zero
  have hsalto_bv : TINT_DEF_00011_IsBV hab f_salto := ⟨TINT_DEF_00011_totalVar a b f, by
    rintro _ ⟨P, rfl⟩; unfold TINT_DEF_00011_partitionVar
    have hstep_αβ : ∀ t : Df,
        ∑ k : Fin P.n, (|α t (P.rightPt k) - α t (P.leftPt k)| + |β t (P.rightPt k) - β t (P.leftPt k)|) ≤
          |TINT_DEF_00046_bvRightLim a b f t.val - f t.val| + |f t.val - TINT_DEF_00046_bvLeftLim a f t.val| :=
      fun t => by
        rw [Finset.sum_add_distrib]
        have hstep_α : ∑ k : Fin P.n, |α t (P.rightPt k) - α t (P.leftPt k)| ≤
            |TINT_DEF_00046_bvRightLim a b f t.val - f t.val| := by
          by_cases hex : ∃ k : Fin P.n, P.leftPt k ≤ t.val ∧ t.val < P.rightPt k
          · obtain ⟨k₀, hk₀L, hk₀R⟩ := hex
            rw [Finset.sum_eq_single k₀]
            · dsimp [α]; rw [if_pos hk₀R, if_neg (not_lt_of_ge hk₀L), sub_zero]
            · intro k _ hne; dsimp [α]
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hp : P.rightPt k ≤ P.leftPt k₀ :=
                  P.pts.monotone (show (⟨k.val + 1, by omega⟩ : Fin (P.n + 1)) ≤ ⟨k₀.val, by omega⟩ from Nat.succ_le_of_lt hlt)
                rw [if_neg (by linarith [P.leftPt_lt_rightPt k]), if_neg (by linarith [P.leftPt_lt_rightPt k]), sub_self, abs_zero]
              · have hp : P.rightPt k₀ ≤ P.leftPt k :=
                  P.pts.monotone (show (⟨k₀.val + 1, by omega⟩ : Fin (P.n + 1)) ≤ ⟨k.val, by omega⟩ from Nat.succ_le_of_lt hgt)
                rw [if_pos (by linarith [P.leftPt_lt_rightPt k]), if_pos (by linarith), sub_self, abs_zero]
            · intro hn; exact (hn (Finset.mem_univ k₀)).elim
          · have htb : t.val = b := by
              by_contra hne
              have hlt : t.val < b := lt_of_le_of_ne t.prop.1.2 hne
              let S := Finset.univ.filter fun i : Fin (P.n + 1) => P.pts i ≤ t.val
              have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [(partition_pts_endpoints_dec P).1]; exact t.prop.1.1⟩⟩
              let i₀ := S.max' hS_ne
              have hi0 : P.pts i₀ ≤ t.val := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
              have hlt_n : i₀.val < P.n := by
                by_contra hge; push Not at hge
                have heq : i₀ = ⟨P.n, by omega⟩ := Fin.ext (le_antisymm (Nat.le_of_lt_succ i₀.isLt) hge)
                rw [heq, (partition_pts_endpoints_dec P).2] at hi0; linarith
              have hgt : t.val < P.pts ⟨i₀.val + 1, by omega⟩ := by
                by_contra hle; push Not at hle
                have hm : (⟨i₀.val + 1, by omega⟩ : Fin (P.n + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
                have := Finset.le_max' S _ hm; change i₀.val + 1 ≤ i₀.val at this; omega
              exact hex ⟨⟨i₀.val, hlt_n⟩, hi0, hgt⟩
            have hz : ∀ k : Fin P.n, |α t (P.rightPt k) - α t (P.leftPt k)| = 0 := fun k => by
              have hR : P.rightPt k ≤ b := (P.subset_Icc _ (P.pts_mem ⟨k.val + 1, by omega⟩)).2
              have hL : P.leftPt k ≤ b := (P.subset_Icc _ (P.pts_mem ⟨k.val, by omega⟩)).2
              dsimp [α]; rw [htb, if_neg (not_lt_of_ge hR), if_neg (not_lt_of_ge hL), sub_self, abs_zero]
            simp_rw [hz, Finset.sum_const_zero]; exact abs_nonneg _
        have hstep_β : ∑ k : Fin P.n, |β t (P.rightPt k) - β t (P.leftPt k)| ≤
            |f t.val - TINT_DEF_00046_bvLeftLim a f t.val| := by
          by_cases hex : ∃ k : Fin P.n, P.leftPt k < t.val ∧ t.val ≤ P.rightPt k
          · obtain ⟨k₀, hk₀L, hk₀R⟩ := hex
            rw [Finset.sum_eq_single k₀]
            · dsimp [β]; rw [if_pos hk₀R, if_neg (not_le_of_gt hk₀L), sub_zero]
            · intro k _ hne; dsimp [β]
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hp : P.rightPt k ≤ P.leftPt k₀ :=
                  P.pts.monotone (show (⟨k.val + 1, by omega⟩ : Fin (P.n + 1)) ≤ ⟨k₀.val, by omega⟩ from Nat.succ_le_of_lt hlt)
                rw [if_neg (by linarith), if_neg (by linarith [P.leftPt_lt_rightPt k]), sub_self, abs_zero]
              · have hp : P.rightPt k₀ ≤ P.leftPt k :=
                  P.pts.monotone (show (⟨k₀.val + 1, by omega⟩ : Fin (P.n + 1)) ≤ ⟨k.val, by omega⟩ from Nat.succ_le_of_lt hgt)
                rw [if_pos (by linarith [P.leftPt_lt_rightPt k]), if_pos (by linarith), sub_self, abs_zero]
            · intro hn; exact (hn (Finset.mem_univ k₀)).elim
          · have hta : t.val = a := by
              by_contra hne
              have hgt : a < t.val := lt_of_le_of_ne t.prop.1.1 (Ne.symm hne)
              let S := Finset.univ.filter fun i : Fin (P.n + 1) => t.val ≤ P.pts i
              have hS_ne : S.Nonempty := ⟨⟨P.n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [(partition_pts_endpoints_dec P).2]; exact t.prop.1.2⟩⟩
              let i₀ := S.min' hS_ne
              have hi0 : t.val ≤ P.pts i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
              have hi0_le : i₀.val ≤ P.n := Nat.le_of_lt_succ i₀.isLt
              have hpos : 0 < i₀.val := by
                by_contra h0; push Not at h0
                have heq : i₀ = ⟨0, Nat.succ_pos P.n⟩ := Fin.ext (Nat.eq_zero_of_le_zero h0)
                rw [heq, (partition_pts_endpoints_dec P).1] at hi0; linarith
              have hlt_p : P.pts ⟨i₀.val - 1, by omega⟩ < t.val := by
                by_contra hge; push Not at hge
                have hm : (⟨i₀.val - 1, by omega⟩ : Fin (P.n + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
                have := Finset.min'_le S _ hm; change i₀.val ≤ i₀.val - 1 at this; omega
              exact hex ⟨⟨i₀.val - 1, by omega⟩, hlt_p, by
                change t.val ≤ P.pts ⟨i₀.val - 1 + 1, by omega⟩
                rwa [show (⟨i₀.val - 1 + 1, by omega⟩ : Fin (P.n + 1)) = i₀ from Fin.ext (by dsimp; omega)]⟩
            have hz : ∀ k : Fin P.n, |β t (P.rightPt k) - β t (P.leftPt k)| = 0 := fun k => by
              dsimp [β]; rw [hta]; split_ifs <;> simp [hlat.2.1]
            simp_rw [hz, Finset.sum_const_zero]; exact abs_nonneg _
        exact add_le_add hstep_α hstep_β
    calc ∑ k : Fin P.n, |f_salto (P.rightPt k) - f_salto (P.leftPt k)|
        = ∑ k : Fin P.n, |∑' t : Df, ((α t (P.rightPt k) - α t (P.leftPt k)) + (β t (P.rightPt k) - β t (P.leftPt k)))| :=
          Finset.sum_congr rfl fun k _ => by
            have hR := hsalto_eq (P.rightPt k) (P.subset_Icc _ (P.pts_mem ⟨k.val + 1, by omega⟩))
            have hL := hsalto_eq (P.leftPt k) (P.subset_Icc _ (P.pts_mem ⟨k.val, by omega⟩))
            rw [hR, hL,
                ← ((hsumm_α _).add (hsumm_β _)).tsum_sub ((hsumm_α _).add (hsumm_β _))]
            congr 1; congr 1; funext t; ring
      _ ≤ ∑ k : Fin P.n, ∑' t : Df, (|α t (P.rightPt k) - α t (P.leftPt k)| + |β t (P.rightPt k) - β t (P.leftPt k)|) :=
          Finset.sum_le_sum fun k _ => by
            have hs_ab : Summable (fun t : Df => |α t (P.rightPt k) - α t (P.leftPt k)| + |β t (P.rightPt k) - β t (P.leftPt k)|) :=
              Summable.of_nonneg_of_le (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (fun t => by
                dsimp [α, β]; have hlr := P.leftPt_lt_rightPt k
                split_ifs <;> simp only [sub_self, sub_zero, zero_sub, abs_zero, abs_neg] <;>
                  linarith [abs_nonneg (TINT_DEF_00046_bvRightLim a b f t.val - f t.val),
                            abs_nonneg (f t.val - TINT_DEF_00046_bvLeftLim a f t.val)]) hsumm_w
            have hs_norm : Summable (fun t : Df => ‖(α t (P.rightPt k) - α t (P.leftPt k)) + (β t (P.rightPt k) - β t (P.leftPt k))‖) :=
              Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => by
                rw [Real.norm_eq_abs]; exact abs_add_le _ _) hs_ab
            have h1 := norm_tsum_le_tsum_norm hs_norm
            rw [Real.norm_eq_abs] at h1
            exact le_trans h1 (hs_norm.tsum_le_tsum (fun t => by rw [Real.norm_eq_abs]; exact abs_add_le _ _) hs_ab)
      _ = ∑' t : Df, ∑ k : Fin P.n, (|α t (P.rightPt k) - α t (P.leftPt k)| + |β t (P.rightPt k) - β t (P.leftPt k)|) :=
          (Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin P.n))) fun k _ =>
            Summable.of_nonneg_of_le (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (fun t => by
              dsimp [α, β]; have hlr := P.leftPt_lt_rightPt k
              split_ifs <;> simp only [sub_self, sub_zero, zero_sub, abs_zero, abs_neg] <;>
                linarith [abs_nonneg (TINT_DEF_00046_bvRightLim a b f t.val - f t.val),
                          abs_nonneg (f t.val - TINT_DEF_00046_bvLeftLim a f t.val)]) hsumm_w).symm
      _ ≤ ∑' t : Df, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| + |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|) :=
          Summable.tsum_le_tsum hstep_αβ
            (Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
              hstep_αβ hsumm_w) hsumm_w
      _ ≤ TINT_DEF_00011_totalVar a b f := hsumm_w.tsum_le_of_sum_le hsum_abs_bd⟩
  -- Singularidad de `f_salto` vía Fubini (1915) sobre sus 4 componentes monótonas
  have hsalto_sing : TINT_DEF_00046_IsSingularBV a b f_salto := by
    let αP : Df → ℝ → ℝ := fun t x => if t.val < x then max (TINT_DEF_00046_bvRightLim a b f t.val - f t.val) 0 else 0
    let αN : Df → ℝ → ℝ := fun t x => if t.val < x then max (-(TINT_DEF_00046_bvRightLim a b f t.val - f t.val)) 0 else 0
    let βP : Df → ℝ → ℝ := fun t x => if t.val ≤ x then max (f t.val - TINT_DEF_00046_bvLeftLim a f t.val) 0 else 0
    let βN : Df → ℝ → ℝ := fun t x => if t.val ≤ x then max (-(f t.val - TINT_DEF_00046_bvLeftLim a f t.val)) 0 else 0
    have hcomp_sing : ∀ (u : Df → ℝ → ℝ),
        (∀ t : Df, MonotoneOn (u t) (Set.Icc a b)) →
        (∀ t : Df, ∀ x, x ≠ t.val → HasDerivAt (u t) 0 x) →
        (∀ x ∈ Set.Icc a b, Summable (fun t : Df => u t x)) →
        TINT_DEF_00046_IsSingularBV a b (fun x => ∑' t : Df, u t x) := fun u hu_m hu_d hu_s => by
      by_cases hne : Df.Nonempty
      · obtain ⟨e, he⟩ := hDf_count.exists_eq_range hne
        -- Enumeración inyectiva o reindexación por `ℕ` con filtro de primer índice
        let isFirst : ℕ → Prop := fun k => ∀ j < k, e j ≠ e k
        let g : ℕ → ℝ → ℝ := fun k x =>
          if h : e k ∈ Df ∧ isFirst k then u ⟨e k, h.1⟩ x else 0
        have hg_m : ∀ k, MonotoneOn (g k) (Set.Icc a b) := fun k x hx y hy hxy => by
          dsimp [g]; split_ifs with h
          · exact hu_m ⟨e k, h.1⟩ hx hy hxy
          · exact le_rfl
        have hbij_eq : ∀ x ∈ Set.Icc a b, (∑' k : ℕ, g k x) = ∑' t : Df, u t x := fun x hx => by
          let φ : { k : ℕ // e k ∈ Df ∧ isFirst k } → Df := fun k => ⟨e k.val, k.prop.1⟩
          have hφ_bij : Function.Bijective φ := ⟨fun k₁ k₂ h => by
              have heq : e k₁.val = e k₂.val := congrArg Subtype.val h
              rcases lt_trichotomy k₁.val k₂.val with hlt | h_eq | hgt
              · exact (k₂.prop.2 k₁.val hlt heq).elim
              · exact Subtype.ext h_eq
              · exact (k₁.prop.2 k₂.val hgt heq.symm).elim,
            fun t => by
              have ht_r : t.val ∈ Set.range e := he ▸ t.prop
              let k₀ := Nat.find ht_r
              have hk₀ := Nat.find_spec ht_r
              exact ⟨⟨k₀, hk₀.symm ▸ t.prop, fun j hj hje => Nat.find_min ht_r hj (hje.trans hk₀)⟩, Subtype.ext hk₀⟩⟩
          let eqv := Equiv.ofBijective φ hφ_bij
          have h1 : ∑' k : { k : ℕ // e k ∈ Df ∧ isFirst k }, g k.val x = ∑' t : Df, u t x := by
            rw [← eqv.tsum_eq (fun t => u t x)]
            congr 1; funext k; dsimp [g, eqv, φ]; rw [dif_pos k.prop]
          rw [← h1]
          exact (tsum_subtype_eq_of_support_subset (f := fun k => g k x)
            (s := { k : ℕ | e k ∈ Df ∧ isFirst k }) fun k hk => by
              by_contra hn; exact hk (by dsimp [g]; rw [dif_neg (show ¬ (e k ∈ Df ∧ isFirst k) from hn)])).symm
        have hg_s : ∀ x ∈ Set.Icc a b, Summable (fun k : ℕ => g k x) := fun x hx => by
          let φ : { k : ℕ // e k ∈ Df ∧ isFirst k } → Df := fun k => ⟨e k.val, k.prop.1⟩
          have hφ_inj : Function.Injective φ := fun k₁ k₂ h => by
            have heq : e k₁.val = e k₂.val := congrArg Subtype.val h
            rcases lt_trichotomy k₁.val k₂.val with hlt | h_eq | hgt
            · exact (k₂.prop.2 k₁.val hlt heq).elim
            · exact Subtype.ext h_eq
            · exact (k₁.prop.2 k₂.val hgt heq.symm).elim
          have hs_sub : Summable (fun k : { k : ℕ // e k ∈ Df ∧ isFirst k } => g k.val x) :=
            ((hu_s x hx).comp_injective hφ_inj).congr fun k => by dsimp [g, φ]; rw [dif_pos k.prop]
          have hsupp : Function.support (fun k : ℕ => g k x) ⊆ { k : ℕ | e k ∈ Df ∧ isFirst k } := fun k hk => by
            by_contra hn; exact hk (by dsimp [g]; rw [dif_neg (show ¬ (e k ∈ Df ∧ isFirst k) from hn)])
          exact (hasSum_subtype_iff_of_support_subset hsupp).mp hs_sub.hasSum |>.summable
        have hfub := (TINT_COR_00019_fubini_1915_monotone_series hab g hg_m hg_s).2
        obtain ⟨Z, hZm, hZ0, hZc⟩ := hfub
        have hDf_0 : Df ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧ TINT_DEF_00022_lebesgueMeasure1D Df = 0 := by
          have houter : TINT_DEF_00022_lebesgueOuter1D Df = 0 := by
            rw [he, show Set.range e = ⋃ k : ℕ, {e k} by ext x; simp [eq_comm]]
            refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.iUnion_le _) ?_)
              (TINT_DEF_00015_NNExtReal.zero_le _)
            have hz : ∀ k, TINT_DEF_00022_lebesgueOuter1D {e k} = 0 := fun k => (lebesgue1D_singleton (e k)).2
            simp_rw [hz]; exact le_of_eq TINT_DEF_00016_extSeries_zero
          exact lebesgue1D_mem_of_outer_zero houter
        have hab_n := pair_null_dec a b
        refine ⟨(Z ∪ Df) ∪ {a, b},
          TINT_DEF_00022_lebesgueSigma1D.union_mem (TINT_DEF_00022_lebesgueSigma1D.union_mem hZm hDf_0.1) hab_n.1,
          leb1D_union_zero (leb1D_union_zero hZ0 hDf_0.2) hab_n.2,
          fun x hx hxI => ?_⟩
        have hxO : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm fun h => hx (Or.inr (Or.inl h))),
          lt_of_le_of_ne hxI.2 (fun h => hx (Or.inr (Or.inr h)))⟩
        have hdg : ∀ k, deriv (g k) x = 0 := fun k => by
          dsimp [g]; split_ifs with h
          · exact (hu_d ⟨e k, h.1⟩ x fun heq => hx (Or.inl (Or.inr (heq ▸ h.1)))).deriv
          · exact deriv_const x 0
        have hd := (hZc x (fun h => hx (Or.inl (Or.inl h))) hxI).2
        simp_rw [hdg] at hd; rw [tsum_zero] at hd
        exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxO) fun y hy =>
          (hbij_eq y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).symm)
      · have hEmp : IsEmpty Df := Set.not_nonempty_iff_eq_empty.mp hne |> fun h => by
          rw [h]; infer_instance
        have hz : (fun x => ∑' t : Df, u t x) = fun _ => 0 := funext fun x => tsum_empty
        rw [hz]; exact ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty,
          fun x _ _ => hasDerivAt_const x 0⟩
    have hs1 := hcomp_sing αP
      (fun t x _ y _ hxy => by dsimp [αP]; split_ifs with h1 h2; exact le_rfl; exact (h2 (lt_of_lt_of_le h1 hxy)).elim; exact le_max_right _ _; exact le_rfl)
      (fun t x hne => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hasDerivAt_const x 0).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy => by dsimp [αP]; rw [if_neg (not_lt_of_ge (le_of_lt (show y < t.val from hy)))])
        · exact (hasDerivAt_const x _).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun y hy => by dsimp [αP]; rw [if_pos (show t.val < y from hy)]))
      (fun x _ => Summable.of_nonneg_of_le (fun _ => by dsimp [αP]; split_ifs; exact le_max_right _ _; exact le_rfl)
        (fun t => by dsimp [αP]; split_ifs; exact le_trans (max_le (le_abs_self _) (abs_nonneg _)) (by linarith [abs_nonneg (f t.val - TINT_DEF_00046_bvLeftLim a f t.val)]); exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hsumm_w)
    have hs2 := hcomp_sing αN
      (fun t x _ y _ hxy => by dsimp [αN]; split_ifs with h1 h2; exact le_rfl; exact (h2 (lt_of_lt_of_le h1 hxy)).elim; exact le_max_right _ _; exact le_rfl)
      (fun t x hne => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hasDerivAt_const x 0).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy => by dsimp [αN]; rw [if_neg (not_lt_of_ge (le_of_lt (show y < t.val from hy)))])
        · exact (hasDerivAt_const x _).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun y hy => by dsimp [αN]; rw [if_pos (show t.val < y from hy)]))
      (fun x _ => Summable.of_nonneg_of_le (fun _ => by dsimp [αN]; split_ifs; exact le_max_right _ _; exact le_rfl)
        (fun t => by dsimp [αN]; split_ifs; exact le_trans (max_le (neg_le_abs _) (abs_nonneg _)) (by linarith [abs_nonneg (f t.val - TINT_DEF_00046_bvLeftLim a f t.val)]); exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hsumm_w)
    have hs3 := hcomp_sing βP
      (fun t x _ y _ hxy => by dsimp [βP]; split_ifs with h1 h2; exact le_rfl; exact (h2 (le_trans h1 hxy)).elim; exact le_max_right _ _; exact le_rfl)
      (fun t x hne => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hasDerivAt_const x 0).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy => by dsimp [βP]; rw [if_neg (not_le_of_gt (show y < t.val from hy))])
        · exact (hasDerivAt_const x _).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun y hy => by dsimp [βP]; rw [if_pos (le_of_lt (show t.val < y from hy))]))
      (fun x _ => Summable.of_nonneg_of_le (fun _ => by dsimp [βP]; split_ifs; exact le_max_right _ _; exact le_rfl)
        (fun t => by dsimp [βP]; split_ifs; exact le_trans (max_le (le_abs_self _) (abs_nonneg _)) (by linarith [abs_nonneg (TINT_DEF_00046_bvRightLim a b f t.val - f t.val)]); exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hsumm_w)
    have hs4 := hcomp_sing βN
      (fun t x _ y _ hxy => by dsimp [βN]; split_ifs with h1 h2; exact le_rfl; exact (h2 (le_trans h1 hxy)).elim; exact le_max_right _ _; exact le_rfl)
      (fun t x hne => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hasDerivAt_const x 0).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy => by dsimp [βN]; rw [if_neg (not_le_of_gt (show y < t.val from hy))])
        · exact (hasDerivAt_const x _).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun y hy => by dsimp [βN]; rw [if_pos (le_of_lt (show t.val < y from hy))]))
      (fun x _ => Summable.of_nonneg_of_le (fun _ => by dsimp [βN]; split_ifs; exact le_max_right _ _; exact le_rfl)
        (fun t => by dsimp [βN]; split_ifs; exact le_trans (max_le (neg_le_abs _) (abs_nonneg _)) (by linarith [abs_nonneg (TINT_DEF_00046_bvRightLim a b f t.val - f t.val)]); exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hsumm_w)
    obtain ⟨Z1, m1, z1, c1⟩ := hs1; obtain ⟨Z2, m2, z2, c2⟩ := hs2
    obtain ⟨Z3, m3, z3, c3⟩ := hs3; obtain ⟨Z4, m4, z4, c4⟩ := hs4
    have hab_n := pair_null_dec a b
    refine ⟨((Z1 ∪ Z2) ∪ (Z3 ∪ Z4)) ∪ {a, b},
      TINT_DEF_00022_lebesgueSigma1D.union_mem (TINT_DEF_00022_lebesgueSigma1D.union_mem
        (TINT_DEF_00022_lebesgueSigma1D.union_mem m1 m2) (TINT_DEF_00022_lebesgueSigma1D.union_mem m3 m4)) hab_n.1,
      leb1D_union_zero (leb1D_union_zero (leb1D_union_zero z1 z2) (leb1D_union_zero z3 z4)) hab_n.2,
      fun x hx hxI => ?_⟩
    have hxO : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm fun h => hx (Or.inr (Or.inl h))),
      lt_of_le_of_ne hxI.2 (fun h => hx (Or.inr (Or.inr h)))⟩
    have hd := (((c1 x (fun h => hx (Or.inl (Or.inl (Or.inl h)))) hxI).sub
      (c2 x (fun h => hx (Or.inl (Or.inl (Or.inr h)))) hxI)).add
      ((c3 x (fun h => hx (Or.inl (Or.inr (Or.inl h)))) hxI).sub
      (c4 x (fun h => hx (Or.inl (Or.inr (Or.inr h)))) hxI))).congr_deriv (show (0 : ℝ) - 0 + (0 - 0) = 0 by norm_num)
    have hsplit_all : ∀ y ∈ Set.Icc a b, f_salto y =
        ((∑' t : Df, αP t y) - (∑' t : Df, αN t y)) + ((∑' t : Df, βP t y) - (∑' t : Df, βN t y)) := fun y hy => by
      rw [hsalto_eq y hy, ((hsumm_α y).tsum_add (hsumm_β y))]
      have h1 : ∀ t : Df, α t y = αP t y - αN t y := fun t => by
        dsimp [α, αP, αN]; split_ifs
        · rcases le_total 0 (TINT_DEF_00046_bvRightLim a b f t.val - f t.val) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · ring
      have h2 : ∀ t : Df, β t y = βP t y - βN t y := fun t => by
        dsimp [β, βP, βN]; split_ifs
        · rcases le_total 0 (f t.val - TINT_DEF_00046_bvLeftLim a f t.val) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · ring
      have hsaP : Summable (fun t : Df => αP t y) := Summable.of_nonneg_of_le
        (fun _ => by dsimp [αP]; split_ifs; exact le_max_right _ _; exact le_rfl)
        (fun t => by dsimp [αP]; split_ifs; exact le_trans (max_le (le_abs_self _) (abs_nonneg _)) (by linarith [abs_nonneg (f t.val - TINT_DEF_00046_bvLeftLim a f t.val)]); exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hsumm_w
      have hsaN : Summable (fun t : Df => αN t y) := Summable.of_nonneg_of_le
        (fun _ => by dsimp [αN]; split_ifs; exact le_max_right _ _; exact le_rfl)
        (fun t => by dsimp [αN]; split_ifs; exact le_trans (max_le (neg_le_abs _) (abs_nonneg _)) (by linarith [abs_nonneg (f t.val - TINT_DEF_00046_bvLeftLim a f t.val)]); exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hsumm_w
      have hsbP : Summable (fun t : Df => βP t y) := Summable.of_nonneg_of_le
        (fun _ => by dsimp [βP]; split_ifs; exact le_max_right _ _; exact le_rfl)
        (fun t => by dsimp [βP]; split_ifs; exact le_trans (max_le (le_abs_self _) (abs_nonneg _)) (by linarith [abs_nonneg (TINT_DEF_00046_bvRightLim a b f t.val - f t.val)]); exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hsumm_w
      have hsbN : Summable (fun t : Df => βN t y) := Summable.of_nonneg_of_le
        (fun _ => by dsimp [βN]; split_ifs; exact le_max_right _ _; exact le_rfl)
        (fun t => by dsimp [βN]; split_ifs; exact le_trans (max_le (neg_le_abs _) (abs_nonneg _)) (by linarith [abs_nonneg (TINT_DEF_00046_bvRightLim a b f t.val - f t.val)]); exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hsumm_w
      rw [show (∑' t : Df, α t y) = (∑' t : Df, αP t y) - (∑' t : Df, αN t y) by
            rw [← hsaP.tsum_sub hsaN]; congr 1; funext t; exact h1 t,
          show (∑' t : Df, β t y) = (∑' t : Df, βP t y) - (∑' t : Df, βN t y) by
            rw [← hsbP.tsum_sub hsbN]; congr 1; funext t; exact h2 t]
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxO) fun y hy =>
      hsplit_all y ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
  -- Límites laterales de `f_salto` por convergencia uniforme → igualdad de saltos y continuidad de `f_cs`
  have hsalto_jumps : ∀ x ∈ Set.Icc a b,
      TINT_DEF_00046_bvRightLim a b f_salto x - f_salto x = TINT_DEF_00046_bvRightLim a b f x - f x ∧
      f_salto x - TINT_DEF_00046_bvLeftLim a f_salto x = f x - TINT_DEF_00046_bvLeftLim a f x := by
    have hlat_s := bv_lateral_unique hab hsalto_bv
    have htail_bd : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Df,
        ∑' t : { t : Df // t ∉ S }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
          |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) < ε := fun ε hε => by
      obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hsumm_w.hasSum ε hε
      specialize hS₀ S₀ (Finset.Subset.refl S₀)
      refine ⟨S₀, ?_⟩
      have hsplit := hsumm_w.sum_add_tsum_compl (s := S₀)
      rw [Real.dist_eq, abs_lt] at hS₀
      change (∑ t ∈ S₀, _) + (∑' t : { t : Df // t ∉ S₀ }, _) = ∑' t : Df, _ at hsplit
      linarith
    intro x hx
    constructor
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · rw [hlat_s.2.2, hlat.2.2, sub_self, sub_self]
      · have hlim_R : Tendsto f_salto (nhdsWithin x (Set.Ioo x b))
            (nhds (f_salto x + (TINT_DEF_00046_bvRightLim a b f x - f x))) := by
          rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
          obtain ⟨S₀, hS₀⟩ := htail_bd (ε / 3) (by linarith)
          let S := if hxD : x ∈ Df then insert ⟨x, hxD⟩ S₀ else S₀
          have htail : ∑' t : { t : Df // t ∉ S }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
              |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) < ε / 3 := by
            have hle : ∑' t : { t : Df // t ∉ S }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) ≤
              ∑' t : { t : Df // t ∉ S₀ }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) := by
              have hS0_sub : S₀ ⊆ S := by dsimp [S]; split_ifs; exact Finset.subset_insert _ _; exact Finset.Subset.refl _
              have h1 := hsumm_w.sum_add_tsum_compl (s := S)
              have h2 := hsumm_w.sum_add_tsum_compl (s := S₀)
              have h3 : (∑ t ∈ S₀, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|)) ≤
                  ∑ t ∈ S, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|) :=
                Finset.sum_le_sum_of_subset_of_nonneg hS0_sub fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
              change (∑ t ∈ S, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|)) +
                (∑' t : { t : Df // t ∉ S }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                    |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|)) =
                ∑' t : Df, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|) at h1
              change (∑ t ∈ S₀, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|)) +
                (∑' t : { t : Df // t ∉ S₀ }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                    |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|)) =
                ∑' t : Df, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|) at h2
              linarith only [h1, h2, h3]
            exact lt_of_le_of_lt hle hS₀
          let δs : Finset ℝ := (S.image Subtype.val).filter (fun r => x < r)
          let δ : ℝ := if hne : δs.Nonempty then δs.min' hne - x else b - x
          have hδ : 0 < δ := by
            dsimp [δ]; split_ifs with hne
            · have := (Finset.mem_filter.mp (Finset.min'_mem δs hne)).2; linarith
            · linarith
          refine ⟨δ, hδ, fun y hy hd => ?_⟩
          rw [Real.dist_eq] at hd ⊢
          have hyI : y ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hy.1), le_of_lt hy.2⟩
          have hy_lt_all : ∀ t ∈ S, x < t.val → y < t.val := fun t ht hxt => by
            have hmem : t.val ∈ δs := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Subtype.val ht, hxt⟩
            have hne : δs.Nonempty := ⟨t.val, hmem⟩
            have hmin := Finset.min'_le δs t.val hmem
            have : y - x < δ := by rwa [abs_of_pos (by linarith [hy.1])] at hd
            dsimp [δ] at this; rw [dif_pos hne] at this; linarith
          have hdiff_y : f_salto y - f_salto x =
              (∑ t ∈ S, ((α t y - α t x) + (β t y - β t x))) +
              ∑' t : { t : Df // t ∉ S }, ((α t.val y - α t.val x) + (β t.val y - β t.val x)) := by
            rw [hsalto_eq y hyI, hsalto_eq x hx,
                ← ((hsumm_α y).add (hsumm_β y)).tsum_sub ((hsumm_α x).add (hsumm_β x))]
            have hsum_d := ((hsumm_α y).add (hsumm_β y)).sub ((hsumm_α x).add (hsumm_β x))
            have h1 := (hsum_d.sum_add_tsum_compl (s := S)).symm
            refine (Eq.trans ?_ h1).trans ?_
            · refine tsum_congr fun t => by ring
            · congr 1
              · exact Finset.sum_congr rfl fun t _ => by ring
              · exact tsum_congr fun t => by ring
          have hfin_eq : ∑ t ∈ S, ((α t y - α t x) + (β t y - β t x)) = TINT_DEF_00046_bvRightLim a b f x - f x := by
            by_cases hxD : x ∈ Df
            · have hxS : (⟨x, hxD⟩ : Df) ∈ S := by dsimp [S]; rw [dif_pos hxD]; exact Finset.mem_insert_self _ _
              rw [Finset.sum_eq_single ⟨x, hxD⟩]
              · dsimp [α, β]; rw [if_pos hy.1, if_neg (lt_irrefl x), if_pos (le_of_lt hy.1), if_pos le_rfl]; ring
              · intro t ht hne
                have hne_r : t.val ≠ x := fun h => hne (Subtype.ext h)
                dsimp [α, β]; rcases lt_or_gt_of_ne hne_r with hlt | hgt
                · rw [if_pos (lt_trans hlt hy.1), if_pos hlt, if_pos (le_of_lt (lt_trans hlt hy.1)), if_pos (le_of_lt hlt)]; ring
                · have hyt : y < t.val := hy_lt_all t ht hgt
                  rw [if_neg (not_lt_of_ge (le_of_lt hyt)), if_neg (not_lt_of_ge (le_of_lt hgt)),
                      if_neg (not_le_of_gt hyt), if_neg (not_le_of_gt hgt)]; ring
              · intro hn; exact (hn hxS).elim
            · have h0 : TINT_DEF_00046_bvRightLim a b f x - f x = 0 := by
                rw [(bv_right_jump_eq_zero_of_cont hab hf hx (by by_contra hn; exact hxD ⟨hx, hn⟩)).1, sub_self]
              rw [h0]; refine Finset.sum_eq_zero fun t ht => ?_
              have hne_r : t.val ≠ x := fun h => hxD (h ▸ t.prop)
              dsimp [α, β]; rcases lt_or_gt_of_ne hne_r with hlt | hgt
              · rw [if_pos (lt_trans hlt hy.1), if_pos hlt, if_pos (le_of_lt (lt_trans hlt hy.1)), if_pos (le_of_lt hlt)]; ring
              · have hyt : y < t.val := hy_lt_all t ht hgt
                rw [if_neg (not_lt_of_ge (le_of_lt hyt)), if_neg (not_lt_of_ge (le_of_lt hgt)),
                    if_neg (not_le_of_gt hyt), if_neg (not_le_of_gt hgt)]; ring
          have htail_eq : |∑' t : { t : Df // t ∉ S }, ((α t.val y - α t.val x) + (β t.val y - β t.val x))| ≤
              ∑' t : { t : Df // t ∉ S }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) := by
            have hs_c : Summable (fun t : { t : Df // t ∉ S } => |TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) := hsumm_w.subtype _
            have hpt : ∀ t : { t : Df // t ∉ S },
                ‖(α t.val y - α t.val x) + (β t.val y - β t.val x)‖ ≤
                  |TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                  |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val| := fun t => by
              rw [Real.norm_eq_abs]; dsimp [α, β]
              refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
              · split_ifs <;> simp only [sub_self, sub_zero, zero_sub, abs_zero, abs_neg] <;>
                  exact (by first | exact le_rfl | exact abs_nonneg _)
              · split_ifs <;> simp only [sub_self, sub_zero, zero_sub, abs_zero, abs_neg] <;>
                  exact (by first | exact le_rfl | exact abs_nonneg _)
            have hs_norm : Summable (fun t : { t : Df // t ∉ S } => ‖(α t.val y - α t.val x) + (β t.val y - β t.val x)‖) :=
              Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs_c
            have h1 := norm_tsum_le_tsum_norm hs_norm
            rw [Real.norm_eq_abs] at h1
            exact le_trans h1 (hs_norm.tsum_le_tsum hpt hs_c)
          have hsub : f_salto y - (f_salto x + (TINT_DEF_00046_bvRightLim a b f x - f x)) =
              ∑' t : { t : Df // t ∉ S }, ((α t.val y - α t.val x) + (β t.val y - β t.val x)) := by linarith
          rw [hsub]; linarith
        haveI : (nhdsWithin x (Set.Ioo x b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
          rw [closure_Ioo (ne_of_lt hxb)]; exact ⟨le_rfl, le_of_lt hxb⟩)
        have heq := tendsto_nhds_unique ((hlat_s.1 x hx).2 ⟨hx.1, hxb⟩) hlim_R
        linarith
    · rcases eq_or_lt_of_le hx.1 with rfl | hax
      · rw [hlat_s.2.1, hlat.2.1, sub_self, sub_self]
      · have hlim_L : Tendsto f_salto (nhdsWithin x (Set.Ioo a x))
            (nhds (f_salto x - (f x - TINT_DEF_00046_bvLeftLim a f x))) := by
          rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
          obtain ⟨S₀, hS₀⟩ := htail_bd (ε / 3) (by linarith)
          let S := if hxD : x ∈ Df then insert ⟨x, hxD⟩ S₀ else S₀
          have htail : ∑' t : { t : Df // t ∉ S }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
              |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) < ε / 3 := by
            have hle : ∑' t : { t : Df // t ∉ S }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) ≤
              ∑' t : { t : Df // t ∉ S₀ }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) := by
              have hS0_sub : S₀ ⊆ S := by dsimp [S]; split_ifs; exact Finset.subset_insert _ _; exact Finset.Subset.refl _
              have h1 := hsumm_w.sum_add_tsum_compl (s := S)
              have h2 := hsumm_w.sum_add_tsum_compl (s := S₀)
              have h3 : (∑ t ∈ S₀, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|)) ≤
                  ∑ t ∈ S, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|) :=
                Finset.sum_le_sum_of_subset_of_nonneg hS0_sub fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
              change (∑ t ∈ S, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|)) +
                (∑' t : { t : Df // t ∉ S }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                    |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|)) =
                ∑' t : Df, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|) at h1
              change (∑ t ∈ S₀, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|)) +
                (∑' t : { t : Df // t ∉ S₀ }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                    |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|)) =
                ∑' t : Df, (|TINT_DEF_00046_bvRightLim a b f t.val - f t.val| +
                    |f t.val - TINT_DEF_00046_bvLeftLim a f t.val|) at h2
              linarith only [h1, h2, h3]
            exact lt_of_le_of_lt hle hS₀
          let δs : Finset ℝ := (S.image Subtype.val).filter (fun r => r < x)
          let δ : ℝ := if hne : δs.Nonempty then x - δs.max' hne else x - a
          have hδ : 0 < δ := by
            dsimp [δ]; split_ifs with hne
            · have := (Finset.mem_filter.mp (Finset.max'_mem δs hne)).2; linarith
            · linarith
          refine ⟨δ, hδ, fun y hy hd => ?_⟩
          rw [Real.dist_eq] at hd ⊢
          have hyI : y ∈ Set.Icc a b := ⟨le_of_lt hy.1, le_trans (le_of_lt hy.2) hx.2⟩
          have ht_lt_all : ∀ t ∈ S, t.val < x → t.val < y := fun t ht htx => by
            have hmem : t.val ∈ δs := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Subtype.val ht, htx⟩
            have hne : δs.Nonempty := ⟨t.val, hmem⟩
            have hmax := Finset.le_max' δs t.val hmem
            have : x - y < δ := by rwa [abs_of_neg (by linarith [hy.2]), neg_sub] at hd
            dsimp [δ] at this; rw [dif_pos hne] at this; linarith
          have hdiff_y : f_salto x - f_salto y =
              (∑ t ∈ S, ((α t x - α t y) + (β t x - β t y))) +
              ∑' t : { t : Df // t ∉ S }, ((α t.val x - α t.val y) + (β t.val x - β t.val y)) := by
            rw [hsalto_eq x hx, hsalto_eq y hyI,
                ← ((hsumm_α x).add (hsumm_β x)).tsum_sub ((hsumm_α y).add (hsumm_β y))]
            have hsum_d := ((hsumm_α x).add (hsumm_β x)).sub ((hsumm_α y).add (hsumm_β y))
            have h1 := (hsum_d.sum_add_tsum_compl (s := S)).symm
            refine (Eq.trans ?_ h1).trans ?_
            · refine tsum_congr fun t => by ring
            · congr 1
              · exact Finset.sum_congr rfl fun t _ => by ring
              · exact tsum_congr fun t => by ring
          have hfin_eq : ∑ t ∈ S, ((α t x - α t y) + (β t x - β t y)) = f x - TINT_DEF_00046_bvLeftLim a f x := by
            by_cases hxD : x ∈ Df
            · have hxS : (⟨x, hxD⟩ : Df) ∈ S := by dsimp [S]; rw [dif_pos hxD]; exact Finset.mem_insert_self _ _
              rw [Finset.sum_eq_single ⟨x, hxD⟩]
              · dsimp [α, β]; rw [if_neg (lt_irrefl x), if_neg (not_lt_of_ge (le_of_lt hy.2)), if_pos le_rfl, if_neg (not_le_of_gt hy.2)]; ring
              · intro t ht hne
                have hne_r : t.val ≠ x := fun h => hne (Subtype.ext h)
                dsimp [α, β]; rcases lt_or_gt_of_ne hne_r with hlt | hgt
                · have hty : t.val < y := ht_lt_all t ht hlt
                  rw [if_pos hlt, if_pos hty, if_pos (le_of_lt hlt), if_pos (le_of_lt hty)]; ring
                · rw [if_neg (not_lt_of_ge (le_of_lt hgt)), if_neg (not_lt_of_ge (le_of_lt (lt_trans hy.2 hgt))),
                      if_neg (not_le_of_gt hgt), if_neg (not_le_of_gt (lt_trans hy.2 hgt))]; ring
              · intro hn; exact (hn hxS).elim
            · have h0 : f x - TINT_DEF_00046_bvLeftLim a f x = 0 := by
                rw [(bv_right_jump_eq_zero_of_cont hab hf hx (by by_contra hn; exact hxD ⟨hx, hn⟩)).2, sub_self]
              rw [h0]; refine Finset.sum_eq_zero fun t ht => ?_
              have hne_r : t.val ≠ x := fun h => hxD (h ▸ t.prop)
              dsimp [α, β]; rcases lt_or_gt_of_ne hne_r with hlt | hgt
              · have hty : t.val < y := ht_lt_all t ht hlt
                rw [if_pos hlt, if_pos hty, if_pos (le_of_lt hlt), if_pos (le_of_lt hty)]; ring
              · rw [if_neg (not_lt_of_ge (le_of_lt hgt)), if_neg (not_lt_of_ge (le_of_lt (lt_trans hy.2 hgt))),
                    if_neg (not_le_of_gt hgt), if_neg (not_le_of_gt (lt_trans hy.2 hgt))]; ring
          have htail_eq : |∑' t : { t : Df // t ∉ S }, ((α t.val x - α t.val y) + (β t.val x - β t.val y))| ≤
              ∑' t : { t : Df // t ∉ S }, (|TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) := by
            have hs_c : Summable (fun t : { t : Df // t ∉ S } => |TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val|) := hsumm_w.subtype _
            have hpt : ∀ t : { t : Df // t ∉ S },
                ‖(α t.val x - α t.val y) + (β t.val x - β t.val y)‖ ≤
                  |TINT_DEF_00046_bvRightLim a b f t.val.val - f t.val.val| +
                  |f t.val.val - TINT_DEF_00046_bvLeftLim a f t.val.val| := fun t => by
              rw [Real.norm_eq_abs]; dsimp [α, β]
              refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
              · split_ifs <;> simp only [sub_self, sub_zero, zero_sub, abs_zero, abs_neg] <;>
                  exact (by first | exact le_rfl | exact abs_nonneg _)
              · split_ifs <;> simp only [sub_self, sub_zero, zero_sub, abs_zero, abs_neg] <;>
                  exact (by first | exact le_rfl | exact abs_nonneg _)
            have hs_norm : Summable (fun t : { t : Df // t ∉ S } => ‖(α t.val x - α t.val y) + (β t.val x - β t.val y)‖) :=
              Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs_c
            have h1 := norm_tsum_le_tsum_norm hs_norm
            rw [Real.norm_eq_abs] at h1
            exact le_trans h1 (hs_norm.tsum_le_tsum hpt hs_c)
          have hsub : f_salto y - (f_salto x - (f x - TINT_DEF_00046_bvLeftLim a f x)) =
              -(∑' t : { t : Df // t ∉ S }, ((α t.val x - α t.val y) + (β t.val x - β t.val y))) := by linarith
          rw [hsub, abs_neg]; linarith
        haveI : (nhdsWithin x (Set.Ioo a x)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
          rw [closure_Ioo (ne_of_lt hax)]; exact ⟨le_of_lt hax, le_rfl⟩)
        have heq := tendsto_nhds_unique ((hlat_s.1 x hx).1 ⟨hax, hx.2⟩) hlim_L
        linarith
  have hsalto_pure : TINT_DEF_00046_IsPureJumpBV a b f_salto := by
    intro x hx; rw [hsalto_a, zero_add]
    have hlat_s := bv_lateral_unique hab hsalto_bv
    have hsub_D : { t ∈ Set.Icc a b | ¬ ContinuousWithinAt f_salto (Set.Icc a b) t } ⊆ Df := fun t ⟨ht, hnc⟩ => by
      by_contra hnot
      have hc : ContinuousWithinAt f (Set.Icc a b) t := by by_contra hn; exact hnot ⟨ht, hn⟩
      have h0 := bv_right_jump_eq_zero_of_cont hab hf ht hc
      have hj := hsalto_jumps t ht
      have hR0 : TINT_DEF_00046_bvRightLim a b f_salto t = f_salto t := by linarith [h0.1, hj.1]
      have hL0 : TINT_DEF_00046_bvLeftLim a f_salto t = f_salto t := by linarith [h0.2, hj.2]
      have hcs_c : ContinuousWithinAt f_salto (Set.Icc a b) t := by
        rw [Metric.continuousWithinAt_iff]; intro ε hε
        have hRc : ∃ δR > 0, ∀ y ∈ Set.Icc a b, t < y → y < t + δR → |f_salto y - f_salto t| < ε := by
          rcases eq_or_lt_of_le ht.2 with heq_b | htb
          · subst heq_b
            exact ⟨1, zero_lt_one, fun y hy hxy _ => (not_lt_of_ge hy.2 hxy).elim⟩
          · obtain ⟨δ, hδ, hδc⟩ := Metric.tendsto_nhdsWithin_nhds.mp ((hlat_s.1 t ht).2 ⟨ht.1, htb⟩) ε hε
            refine ⟨min δ (b - t), lt_min hδ (by linarith), fun y hy hty hyd => ?_⟩
            by_cases hyb : y = b
            · linarith [hyb ▸ hyd, min_le_right δ (b - t)]
            · simpa [Real.dist_eq, hR0] using hδc ⟨hty, lt_of_le_of_ne hy.2 hyb⟩
                (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left δ (b - t)])
        have hLc : ∃ δL > 0, ∀ y ∈ Set.Icc a b, t - δL < y → y < t → |f_salto y - f_salto t| < ε := by
          rcases eq_or_lt_of_le ht.1 with heq_a | hat
          · subst heq_a
            exact ⟨1, zero_lt_one, fun y hy _ hxy => (not_lt_of_ge hy.1 hxy).elim⟩
          · obtain ⟨δ, hδ, hδc⟩ := Metric.tendsto_nhdsWithin_nhds.mp ((hlat_s.1 t ht).1 ⟨hat, ht.2⟩) ε hε
            refine ⟨min δ (t - a), lt_min hδ (by linarith), fun y hy hdy hyt => ?_⟩
            by_cases hya : y = a
            · linarith [hya ▸ hdy, min_le_right δ (t - a)]
            · simpa [Real.dist_eq, hL0] using hδc ⟨lt_of_le_of_ne hy.1 (Ne.symm hya), hyt⟩
                (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_left δ (t - a)])
        obtain ⟨δR, hδR, bR⟩ := hRc; obtain ⟨δL, hδL, bL⟩ := hLc
        refine ⟨min δR δL, lt_min hδR hδL, fun y hy hd => ?_⟩
        rw [Real.dist_eq] at hd ⊢
        rcases lt_trichotomy y t with hlt | rfl | hgt
        · exact bL y hy (by linarith [(abs_lt.mp hd).1, min_le_right δR δL]) hlt
        · simpa using hε
        · exact bR y hy hgt (by linarith [(abs_lt.mp hd).2, min_le_left δR δL])
      exact hnc hcs_c
    rw [hsalto_eq x hx]; unfold TINT_DEF_00046_jumpPart
    let Dfs := { t ∈ Set.Icc a b | ¬ ContinuousWithinAt f_salto (Set.Icc a b) t }
    have h1 : (∑' t : Dfs, if t.val < x then TINT_DEF_00046_bvRightLim a b f_salto t.val - TINT_DEF_00046_bvLeftLim a f_salto t.val else 0) =
        ∑' t : Df, if t.val < x then TINT_DEF_00046_bvRightLim a b f t.val - TINT_DEF_00046_bvLeftLim a f t.val else 0 := by
      have heq_fn : ∀ t : Df,
          (if t.val < x then TINT_DEF_00046_bvRightLim a b f_salto t.val - TINT_DEF_00046_bvLeftLim a f_salto t.val else 0) =
          (if t.val < x then TINT_DEF_00046_bvRightLim a b f t.val - TINT_DEF_00046_bvLeftLim a f t.val else 0) := fun t => by
        have hj := hsalto_jumps t.val t.prop.1; split_ifs <;> linarith
      simp_rw [← heq_fn]
      have hsub_eq := tsum_subtype_eq_of_support_subset (f := fun t : Df =>
          if t.val < x then TINT_DEF_00046_bvRightLim a b f_salto t.val - TINT_DEF_00046_bvLeftLim a f_salto t.val else 0)
        (s := { t : Df | t.val ∈ Dfs }) fun t ht => by
          by_contra hn
          have hc : ContinuousWithinAt f_salto (Set.Icc a b) t.val := by by_contra hnc; exact hn ⟨t.prop.1, hnc⟩
          have h0 := bv_right_jump_eq_zero_of_cont hab hsalto_bv t.prop.1 hc
          exact ht (by dsimp only; rw [h0.1, h0.2]; split_ifs <;> ring)
      rw [← hsub_eq]
      let eqv : { t : Df | t.val ∈ Dfs } ≃ Dfs :=
        { toFun := fun t => ⟨t.val.val, t.prop⟩
          invFun := fun t => ⟨⟨t.val, hsub_D t.prop⟩, t.prop⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      exact (eqv.tsum_eq (fun t : Dfs =>
        if t.val < x then TINT_DEF_00046_bvRightLim a b f_salto t.val - TINT_DEF_00046_bvLeftLim a f_salto t.val else 0)).symm
    have h2 : f_salto x - TINT_DEF_00046_bvLeftLim a f_salto x = f x - TINT_DEF_00046_bvLeftLim a f x := (hsalto_jumps x hx).2
    rw [← hsalto_eq x hx]
    dsimp only [TINT_DEF_00046_jumpPart]
    change f_salto x =
      (∑' t : Dfs, if t.val < x then TINT_DEF_00046_bvRightLim a b f_salto t.val - TINT_DEF_00046_bvLeftLim a f_salto t.val else 0) +
      (f_salto x - TINT_DEF_00046_bvLeftLim a f_salto x)
    rw [h1, h2]
    rfl
  have hcs_bv : TINT_DEF_00011_IsBV hab f_cs := by
    have heq : f_cs = fun x => f_s x + (-1) * f_salto x := funext fun x => by dsimp [f_cs]; ring
    rw [heq]; exact (TINT_PRO_00018_add hab hfs_bv (TINT_PRO_00018_smul hab (-1) hsalto_bv).1).1
  have hcs_a : f_cs a = 0 := by dsimp [f_cs]; rw [hfs_a, hsalto_a, sub_self]
  have hcs_sing : TINT_DEF_00046_IsSingularBV a b f_cs := by
    obtain ⟨Z1, m1, z1, c1⟩ := hfs_sing
    obtain ⟨Z2, m2, z2, c2⟩ := hsalto_sing
    refine ⟨Z1 ∪ Z2, TINT_DEF_00022_lebesgueSigma1D.union_mem m1 m2,
      le_antisymm (le_trans (lebesgue1D_union_le Z1 Z2) (by
        change TINT_DEF_00022_lebesgueMeasure1D Z1 + TINT_DEF_00022_lebesgueMeasure1D Z2 ≤ 0
        rw [z1, z2, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
      fun x hx hxI => by
        have hd := (c1 x (fun h => hx (Or.inl h)) hxI).sub (c2 x (fun h => hx (Or.inr h)) hxI)
        rw [sub_self] at hd; exact hd⟩
  have hcs_cont : ContinuousOn f_cs (Set.Icc a b) := by
    have hfac_cont : ContinuousOn f_ac (Set.Icc a b) :=
      (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab f_ac).2 hfac_ac |>.2.1
    have hlat_s := bv_lateral_unique hab hsalto_bv
    intro x hx
    have hdiff_cont : ContinuousWithinAt (fun y => f y - f_salto y) (Set.Icc a b) x := by
      have hj := hsalto_jumps x hx
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      have hRc : ∃ δR > 0, ∀ y ∈ Set.Icc a b, x < y → y < x + δR → |(f y - f_salto y) - (f x - f_salto x)| < ε := by
        rcases eq_or_lt_of_le hx.2 with heq_b | hxb
        · subst heq_b
          exact ⟨1, zero_lt_one, fun y hy hxy _ => (not_lt_of_ge hy.2 hxy).elim⟩
        · obtain ⟨δ1, hδ1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp ((hlat.1 x hx).2 ⟨hx.1, hxb⟩) (ε / 2) (by linarith)
          obtain ⟨δ2, hδ2, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp ((hlat_s.1 x hx).2 ⟨hx.1, hxb⟩) (ε / 2) (by linarith)
          refine ⟨min (min δ1 δ2) (b - x), lt_min (lt_min hδ1 hδ2) (by linarith), fun y hy hxy hyd => ?_⟩
          by_cases hyb : y = b
          · linarith [hyb ▸ hyd, min_le_right (min δ1 δ2) (b - x)]
          · have h1y := h1 ⟨hxy, lt_of_le_of_ne hy.2 hyb⟩ (by rw [Real.dist_eq, abs_of_pos (by linarith)]; exact lt_of_lt_of_le (by linarith) (le_trans (min_le_left _ _) (min_le_left δ1 δ2)))
            have h2y := h2 ⟨hxy, lt_of_le_of_ne hy.2 hyb⟩ (by rw [Real.dist_eq, abs_of_pos (by linarith)]; exact lt_of_lt_of_le (by linarith) (le_trans (min_le_left _ _) (min_le_right δ1 δ2)))
            rw [Real.dist_eq] at h1y h2y; rw [abs_lt] at h1y h2y ⊢; constructor <;> linarith [hj.1]
      have hLc : ∃ δL > 0, ∀ y ∈ Set.Icc a b, x - δL < y → y < x → |(f y - f_salto y) - (f x - f_salto x)| < ε := by
        rcases eq_or_lt_of_le hx.1 with heq_a | hax
        · subst heq_a
          exact ⟨1, zero_lt_one, fun y hy _ hxy => (not_lt_of_ge hy.1 hxy).elim⟩
        · obtain ⟨δ1, hδ1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp ((hlat.1 x hx).1 ⟨hax, hx.2⟩) (ε / 2) (by linarith)
          obtain ⟨δ2, hδ2, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp ((hlat_s.1 x hx).1 ⟨hax, hx.2⟩) (ε / 2) (by linarith)
          refine ⟨min (min δ1 δ2) (x - a), lt_min (lt_min hδ1 hδ2) (by linarith), fun y hy hdy hyx => ?_⟩
          by_cases hya : y = a
          · linarith [hya ▸ hdy, min_le_right (min δ1 δ2) (x - a)]
          · have h1y := h1 ⟨lt_of_le_of_ne hy.1 (Ne.symm hya), hyx⟩ (by rw [Real.dist_eq, abs_of_neg (by linarith)]; exact lt_of_lt_of_le (by linarith) (le_trans (min_le_left _ _) (min_le_left δ1 δ2)))
            have h2y := h2 ⟨lt_of_le_of_ne hy.1 (Ne.symm hya), hyx⟩ (by rw [Real.dist_eq, abs_of_neg (by linarith)]; exact lt_of_lt_of_le (by linarith) (le_trans (min_le_left _ _) (min_le_right δ1 δ2)))
            rw [Real.dist_eq] at h1y h2y; rw [abs_lt] at h1y h2y ⊢
            have hj2 := hj.2
            exact ⟨by linarith only [h1y.1, h2y.2, hj2], by linarith only [h1y.2, h2y.1, hj2]⟩
      obtain ⟨δR, hδR, bR⟩ := hRc; obtain ⟨δL, hδL, bL⟩ := hLc
      refine ⟨min δR δL, lt_min hδR hδL, fun y hy hd => ?_⟩
      rw [Real.dist_eq] at hd ⊢
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · have hhd := (abs_lt.mp hd).1; have hmr := min_le_right δR δL
        exact bL y hy (by linarith only [hhd, hmr]) hlt
      · simpa using hε
      · have hhd := (abs_lt.mp hd).2; have hml := min_le_left δR δL
        exact bR y hy hgt (by linarith only [hhd, hml])
    have hcs_eq : f_cs = fun y => (f y - f_salto y) - f a - f_ac y := funext fun y => by dsimp [f_cs, f_s]; ring
    rw [hcs_eq]; exact (hdiff_cont.sub continuousWithinAt_const).sub (hfac_cont x hx)
  -- Unicidad tripartita
  have huniq2 : ∀ g_ac g_salto g_cs : ℝ → ℝ,
      TINT_DEF_00045_IsACOnIcc a b g_ac →
      TINT_DEF_00011_IsBV hab g_salto → TINT_DEF_00046_IsPureJumpBV a b g_salto →
      TINT_DEF_00046_IsSingularBV a b g_salto →
      ContinuousOn g_cs (Set.Icc a b) → TINT_DEF_00011_IsBV hab g_cs →
      TINT_DEF_00046_IsSingularBV a b g_cs →
      g_ac a = 0 → g_salto a = 0 → g_cs a = 0 →
      (∀ x ∈ Set.Icc a b, f x = f a + g_ac x + g_salto x + g_cs x) →
      ∀ x ∈ Set.Icc a b, g_ac x = f_ac x ∧ g_salto x = f_salto x ∧ g_cs x = f_cs x := by
    intro g_ac g_salto g_cs hga hgs_bv hgs_pj hgs_sg hgc_c hgc_bv hgc_sg hga0 hgs0 hgc0 heq
    have hsum_sg : TINT_DEF_00046_IsSingularBV a b (fun x => g_salto x + g_cs x) := by
      obtain ⟨Z1, m1, z1, c1⟩ := hgs_sg; obtain ⟨Z2, m2, z2, c2⟩ := hgc_sg
      refine ⟨Z1 ∪ Z2, TINT_DEF_00022_lebesgueSigma1D.union_mem m1 m2,
        le_antisymm (le_trans (lebesgue1D_union_le Z1 Z2) (by
          change TINT_DEF_00022_lebesgueMeasure1D Z1 + TINT_DEF_00022_lebesgueMeasure1D Z2 ≤ 0
          rw [z1, z2, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
        fun x hx hxI => by
          have hd := (c1 x (fun h => hx (Or.inl h)) hxI).add (c2 x (fun h => hx (Or.inr h)) hxI)
          rw [add_zero] at hd; exact hd⟩
    have h1 := huniq1 g_ac (fun x => g_salto x + g_cs x) hga hsum_sg hga0 (by rw [hgs0, hgc0, add_zero])
      (fun x hx => by have hx' := heq x hx; linarith only [hx'])
    have hdiff_cont : ContinuousOn (fun x => f_salto x - g_salto x) (Set.Icc a b) := by
      have : ∀ x ∈ Set.Icc a b, f_salto x - g_salto x = g_cs x - f_cs x := fun x hx => by
        have hx2 := (h1 x hx).2
        dsimp only [f_cs]; linarith only [hx2]
      exact (hgc_c.sub hcs_cont).congr this
    have hgs_eq : ∀ x ∈ Set.Icc a b, g_salto x = f_salto x := by
      intro x hx
      have hpj1 := hsalto_pure x hx; have hpj2 := hgs_pj x hx
      rw [hsalto_a, zero_add] at hpj1; rw [hgs0, zero_add] at hpj2
      rw [hpj1, hpj2]
      have hlat_1 := bv_lateral_unique hab hsalto_bv
      have hlat_2 := bv_lateral_unique hab hgs_bv
      have hsame_lat : ∀ t ∈ Set.Icc a b,
          TINT_DEF_00046_bvLeftLim a g_salto t = TINT_DEF_00046_bvLeftLim a f_salto t + (g_salto t - f_salto t) ∧
          TINT_DEF_00046_bvRightLim a b g_salto t = TINT_DEF_00046_bvRightLim a b f_salto t + (g_salto t - f_salto t) :=
        fun t ht => by
          have hc := hdiff_cont t ht
          constructor
          · rcases eq_or_lt_of_le ht.1 with rfl | hat
            · rw [hlat_1.2.1, hlat_2.2.1]; ring
            · have hl1 := (hlat_1.1 t ht).1 ⟨hat, ht.2⟩
              have hl2 := (hlat_2.1 t ht).1 ⟨hat, ht.2⟩
              have hld : Tendsto (fun y => f_salto y - g_salto y) (nhdsWithin t (Set.Ioo a t)) (nhds (f_salto t - g_salto t)) :=
                hc.tendsto.mono_left (nhdsWithin_mono t fun y hy => ⟨le_of_lt hy.1, le_trans (le_of_lt hy.2) ht.2⟩)
              haveI : (nhdsWithin t (Set.Ioo a t)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
                rw [closure_Ioo (ne_of_lt hat)]; exact ⟨le_of_lt hat, le_rfl⟩)
              have huL : TINT_DEF_00046_bvLeftLim a f_salto t - TINT_DEF_00046_bvLeftLim a g_salto t =
                  f_salto t - g_salto t := tendsto_nhds_unique (hl1.sub hl2) hld
              linarith only [huL]
          · rcases eq_or_lt_of_le ht.2 with rfl | htb
            · rw [hlat_1.2.2, hlat_2.2.2]; ring
            · have hr1 := (hlat_1.1 t ht).2 ⟨ht.1, htb⟩
              have hr2 := (hlat_2.1 t ht).2 ⟨ht.1, htb⟩
              have hrd : Tendsto (fun y => f_salto y - g_salto y) (nhdsWithin t (Set.Ioo t b)) (nhds (f_salto t - g_salto t)) :=
                hc.tendsto.mono_left (nhdsWithin_mono t fun y hy => ⟨le_trans ht.1 (le_of_lt hy.1), le_of_lt hy.2⟩)
              haveI : (nhdsWithin t (Set.Ioo t b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
                rw [closure_Ioo (ne_of_lt htb)]; exact ⟨le_rfl, le_of_lt htb⟩)
              have huR : TINT_DEF_00046_bvRightLim a b f_salto t - TINT_DEF_00046_bvRightLim a b g_salto t =
                  f_salto t - g_salto t := tendsto_nhds_unique (hr1.sub hr2) hrd
              linarith only [huR]
      have hD_eq : { t ∈ Set.Icc a b | ¬ ContinuousWithinAt g_salto (Set.Icc a b) t } =
          { t ∈ Set.Icc a b | ¬ ContinuousWithinAt f_salto (Set.Icc a b) t } := by
        ext t; constructor
        · rintro ⟨ht, hnc⟩; refine ⟨ht, fun hc => hnc ?_⟩
          have : g_salto = fun y => f_salto y - (f_salto y - g_salto y) := funext fun y => by ring
          rw [this]; exact hc.sub (hdiff_cont t ht)
        · rintro ⟨ht, hnc⟩; refine ⟨ht, fun hc => hnc ?_⟩
          have : f_salto = fun y => g_salto y + (f_salto y - g_salto y) := funext fun y => by ring
          rw [this]; exact hc.add (hdiff_cont t ht)
      unfold TINT_DEF_00046_jumpPart
      have hsum_eq : (∑' t : { t ∈ Set.Icc a b | ¬ ContinuousWithinAt g_salto (Set.Icc a b) t },
            if t.val < x then TINT_DEF_00046_bvRightLim a b g_salto t.val - TINT_DEF_00046_bvLeftLim a g_salto t.val else 0) =
          (∑' t : { t ∈ Set.Icc a b | ¬ ContinuousWithinAt f_salto (Set.Icc a b) t },
            if t.val < x then TINT_DEF_00046_bvRightLim a b f_salto t.val - TINT_DEF_00046_bvLeftLim a f_salto t.val else 0) := by
        let eqv : { t ∈ Set.Icc a b | ¬ ContinuousWithinAt g_salto (Set.Icc a b) t } ≃
            { t ∈ Set.Icc a b | ¬ ContinuousWithinAt f_salto (Set.Icc a b) t } :=
          Equiv.setCongr hD_eq
        rw [← eqv.tsum_eq]
        refine tsum_congr fun t => ?_
        have hs := hsame_lat t.val t.prop.1
        by_cases htx : t.val < x
        · simp only [if_pos htx, eqv, Equiv.setCongr_apply]
          linarith only [hs.1, hs.2]
        · simp only [if_neg htx, eqv, Equiv.setCongr_apply]
      dsimp only; rw [hsum_eq]; have hx1 := (hsame_lat x hx).1; linarith only [hx1]
    intro x hx
    have hga_x := (h1 x hx).1
    have hgs_x := hgs_eq x hx
    have h12 := (h1 x hx).2
    exact ⟨hga_x, hgs_x, by dsimp only [f_cs]; linarith only [h12, hgs_x]⟩
  exact ⟨⟨hfac_ac, hfs_bv, hfs_sing, hfac_a, hfs_a, fun x _ => by dsimp [f_s]; ring,
    huniq1, fun hfm => hmono_pres f hfm, hvar_add⟩,
    ⟨hsalto_bv, hsalto_pure, hsalto_sing, hsalto_a, hcs_cont, hcs_bv, hcs_sing, hcs_a,
      fun x _ => by dsimp [f_cs, f_s]; ring, huniq2⟩⟩

end TratadoIntegracion.Chapter10.LebesgueDecompositionBV
