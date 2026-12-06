import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter4.UniformLimits
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Capítulo 6, Sección 6.5 — Etapa 3: `ℒ¹(X, ℳ, μ)` y el teorema de convergencia dominada (1908–1910)

Certificación en nivel `lean-structural` de los cinco resultados de §6.5 de `TINT-C06 v1.0.0`:

- `TINT-DEF-00028` (§6.5.1, `choice-use: none`): Funciones integrables, espacio `ℒ¹(X, ℳ, μ)`,
  integral de Lebesgue en Etapa 3 (`∫_X f dμ := ∫_X f⁺ dμ - ∫_X f⁻ dμ`), restricción `∫_E f dμ`
  y convención (4) sobre sumas con valores extendidos en conjuntos nulos (`l1Add`).
- `TINT-PRO-00033` (§6.5.2, `choice-use: none`): Linealidad real, monotonía, desigualdad
  triangular, invariancia `μ`-c.t.p. y aditividad numerable con convergencia absoluta sobre
  conjuntos medibles disjuntos en `ℒ¹(X, ℳ, μ)`.
- `TINT-THM-00031` (§6.5.3, `choice-use: none`): Teorema de convergencia dominada de Lebesgue
  (1908–1910) en espacios de medida arbitrarios (no necesariamente completos), recolectando los
  conjuntos excepcionales de manera canónica sin elección.
- `TINT-COR-00008` (§6.5.4, `choice-use: none`): Teorema de convergencia acotada (Lebesgue 1902),
  continuidad secuencial y derivación secuencial (regla de Leibniz) bajo el signo integral.
- `TINT-CEX-00015` (§6.5.5, `choice-use: AC_omega`): Indispensabilidad de la dominante integrable
  tanto con convergencia uniforme en medida infinita (`(1/k) 1_{[0, k]}`) como en medida finita
  (`k 1_{(0, 1/k]}` y picos triangulares continuos de `TINT-CEX-00011`).

Sin importaciones de teoría de la medida, integrales ni reales extendidos preconstruidos
de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter6.DominatedConvergence

open Function
open Filter
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter4.UniformLimits

/-! ### Auxiliares para aritmética en `ExtReal` y `NNExtReal` -/

/-- Indicatriz extendida `1_E : X → ExtReal` (`1` en `E`, `0` fuera). -/
noncomputable def extIndicator {X : Type*} (E : Set X) (x : X) : TINT_DEF_00015_ExtReal :=
  TINT_DEF_00015_ExtReal.finite (TINT_DEF_00024_indicator E x)

/-- Inyección puntual de una función real `f : X → ℝ` en `X → ExtReal`. -/
def ofRealFun {X : Type*} (f : X → ℝ) (x : X) : TINT_DEF_00015_ExtReal :=
  TINT_DEF_00015_ExtReal.finite (f x)

/-- Parte finita real de un `ExtReal` (`0` en `±∞`). -/
def extToReal : TINT_DEF_00015_ExtReal → ℝ
  | .negInf => 0
  | .finite r => r
  | .posInf => 0

/-- Igualdad `toNNExtReal` con `ofReal` para reales no negativos. -/
lemma extPosPart_finite (r : ℝ) :
    extPosPart (TINT_DEF_00015_ExtReal.finite r) = ofReal (max r 0) := by
  unfold extPosPart
  exact (ofReal_of_nonneg (le_max_right r 0)).symm

lemma extNegPart_finite (r : ℝ) :
    extNegPart (TINT_DEF_00015_ExtReal.finite r) = ofReal (max (-r) 0) := by
  unfold extNegPart
  exact (ofReal_of_nonneg (le_max_right (-r) 0)).symm

lemma extAbs_finite (r : ℝ) :
    extAbs (TINT_DEF_00015_ExtReal.finite r) = ofReal |r| := by
  unfold extAbs
  exact (ofReal_of_nonneg (abs_nonneg r)).symm

lemma extAbs_eq_posInf_iff (u : TINT_DEF_00015_ExtReal) :
    extAbs u = posInf ↔ u = .posInf ∨ u = .negInf := by
  cases u with
  | negInf => simp [extAbs]
  | finite r =>
    simp only [extAbs, reduceCtorEq, or_self]
  | posInf => simp [extAbs]

lemma extAbs_lt_posInf_iff (u : TINT_DEF_00015_ExtReal) :
    extAbs u < posInf ↔ ∃ r : ℝ, u = .finite r := by
  cases u with
  | negInf => simp [extAbs]
  | finite r =>
    constructor
    · intro _; exact ⟨r, rfl⟩
    · intro _; exact (lt_posInf_iff_exists_finite _).mpr ⟨|r|, abs_nonneg r, rfl⟩
  | posInf => simp [extAbs]

lemma finite_mul_posInf_of_pos {c : ℝ} (hc : 0 < c) :
    finite c (le_of_lt hc) * posInf = posInf := by
  change TINT_DEF_00015_NNExtReal.mul (finite c (le_of_lt hc)) posInf = posInf
  simp [TINT_DEF_00015_NNExtReal.mul, ne_of_gt hc]

lemma toReal_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (ofReal r).toReal = r := by
  rw [ofReal_of_nonneg hr]; rfl

lemma toReal_add {a b : TINT_DEF_00015_NNExtReal} (ha : a < posInf) (hb : b < posInf) :
    (a + b).toReal = a.toReal + b.toReal := by
  obtain ⟨r, hr, rfl⟩ := (lt_posInf_iff_exists_finite a).mp ha
  obtain ⟨s, hs, rfl⟩ := (lt_posInf_iff_exists_finite b).mp hb
  rw [finite_add_finite]; rfl

lemma toReal_mul {a b : TINT_DEF_00015_NNExtReal} (ha : a < posInf) (hb : b < posInf) :
    (a * b).toReal = a.toReal * b.toReal := by
  obtain ⟨r, hr, rfl⟩ := (lt_posInf_iff_exists_finite a).mp ha
  obtain ⟨s, hs, rfl⟩ := (lt_posInf_iff_exists_finite b).mp hb
  rw [finite_mul_finite]; rfl

lemma toReal_le_toReal {a b : TINT_DEF_00015_NNExtReal} (hb : b < posInf) (hab : a ≤ b) :
    a.toReal ≤ b.toReal := by
  obtain ⟨s, hs, rfl⟩ := (lt_posInf_iff_exists_finite b).mp hb
  obtain ⟨r, hr, rfl⟩ := (lt_posInf_iff_exists_finite a).mp (lt_of_le_of_lt hab hb)
  exact hab

lemma toReal_nonneg (a : TINT_DEF_00015_NNExtReal) : 0 ≤ a.toReal := by
  cases a with
  | finite r hr => exact hr
  | posInf => exact le_refl 0

lemma add_lt_posInf {a b : TINT_DEF_00015_NNExtReal} (ha : a < posInf) (hb : b < posInf) :
    a + b < posInf := by
  obtain ⟨r, hr, rfl⟩ := (lt_posInf_iff_exists_finite a).mp ha
  obtain ⟨s, hs, rfl⟩ := (lt_posInf_iff_exists_finite b).mp hb
  rw [finite_add_finite]
  exact (lt_posInf_iff_exists_finite _).mpr ⟨r + s, add_nonneg hr hs, rfl⟩

lemma mul_lt_posInf {a b : TINT_DEF_00015_NNExtReal} (ha : a < posInf) (hb : b < posInf) :
    a * b < posInf := by
  obtain ⟨r, hr, rfl⟩ := (lt_posInf_iff_exists_finite a).mp ha
  obtain ⟨s, hs, rfl⟩ := (lt_posInf_iff_exists_finite b).mp hb
  rw [finite_mul_finite]
  exact (lt_posInf_iff_exists_finite _).mpr ⟨r * s, mul_nonneg hr hs, rfl⟩

lemma ofReal_lt_posInf (r : ℝ) : ofReal r < posInf :=
  (lt_posInf_iff_exists_finite _).mpr ⟨max r 0, le_max_right r 0, rfl⟩

lemma extPosPart_mulIndicator {X : Type*} (E : Set X) (u : TINT_DEF_00015_ExtReal) (x : X) :
    extPosPart (TINT_CNV_00002_mulMeasure u (extIndicator E x)) =
      extPosPart u * TINT_DEF_00024_nnIndicator E x := by
  unfold extIndicator TINT_DEF_00024_indicator TINT_DEF_00024_nnIndicator
  by_cases hx : x ∈ E
  · rw [if_pos hx, if_pos hx, mul_one]
    cases u with
    | negInf =>
      have hm : TINT_CNV_00002_mulMeasure .negInf (.finite 1) = .negInf := by
        dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
      rw [hm]
    | finite r =>
      have hm : TINT_CNV_00002_mulMeasure (.finite r) (.finite 1) = .finite r := by
        dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
      rw [hm]
    | posInf =>
      have hm : TINT_CNV_00002_mulMeasure .posInf (.finite 1) = .posInf := by
        dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
      rw [hm]
  · rw [if_neg hx, if_neg hx, mul_zero]
    have h0 : TINT_CNV_00002_mulMeasure u (.finite 0) = .finite 0 := by
      cases u with
      | negInf => exact TINT_CNV_00002_negInf_mul_zero
      | finite r => dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
      | posInf => exact TINT_CNV_00002_posInf_mul_zero
    rw [h0]
    exact ext_finite (by simp)

lemma extNegPart_mulIndicator {X : Type*} (E : Set X) (u : TINT_DEF_00015_ExtReal) (x : X) :
    extNegPart (TINT_CNV_00002_mulMeasure u (extIndicator E x)) =
      extNegPart u * TINT_DEF_00024_nnIndicator E x := by
  unfold extIndicator TINT_DEF_00024_indicator TINT_DEF_00024_nnIndicator
  by_cases hx : x ∈ E
  · rw [if_pos hx, if_pos hx, mul_one]
    cases u with
    | negInf =>
      have hm : TINT_CNV_00002_mulMeasure .negInf (.finite 1) = .negInf := by
        dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
      rw [hm]
    | finite r =>
      have hm : TINT_CNV_00002_mulMeasure (.finite r) (.finite 1) = .finite r := by
        dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
      rw [hm]
    | posInf =>
      have hm : TINT_CNV_00002_mulMeasure .posInf (.finite 1) = .posInf := by
        dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
      rw [hm]
  · rw [if_neg hx, if_neg hx, mul_zero]
    have h0 : TINT_CNV_00002_mulMeasure u (.finite 0) = .finite 0 := by
      cases u with
      | negInf => exact TINT_CNV_00002_negInf_mul_zero
      | finite r => dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
      | posInf => exact TINT_CNV_00002_posInf_mul_zero
    rw [h0]
    exact ext_finite (by simp)

lemma extAbs_mulIndicator {X : Type*} (E : Set X) (u : TINT_DEF_00015_ExtReal) (x : X) :
    extAbs (TINT_CNV_00002_mulMeasure u (extIndicator E x)) =
      extAbs u * TINT_DEF_00024_nnIndicator E x := by
  rw [← extPosPart_add_extNegPart, ← extPosPart_add_extNegPart,
    extPosPart_mulIndicator, extNegPart_mulIndicator, add_mul]

lemma extMeasurable_extIndicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00023_ExtMeasurable M (extIndicator E) :=
  realMeasurable_indicator hE

lemma extPosPart_extSmul (c : ℝ) (u : TINT_DEF_00015_ExtReal) :
    extPosPart (extSmul c u) =
      if 0 ≤ c then ofReal c * extPosPart u else ofReal (-c) * extNegPart u := by
  by_cases hc : 0 ≤ c
  · rw [if_pos hc]
    rcases eq_or_lt_of_le hc with rfl | hpos
    · have h0 : extSmul 0 u = .finite 0 := by
        unfold extSmul
        cases u with
        | negInf => exact TINT_CNV_00002_zero_mul_negInf
        | finite r => dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
        | posInf => exact TINT_CNV_00002_zero_mul_posInf
      rw [h0, ofReal_of_nonneg (le_refl 0)]
      change extPosPart (.finite 0) = 0 * extPosPart u
      rw [zero_mul]
      exact ext_finite (by simp)
    · unfold extSmul
      cases u with
      | negInf =>
        have hm : TINT_CNV_00002_mulMeasure (.finite c) .negInf = .negInf := by
          dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos hpos]
        rw [hm]; simp [extPosPart]
      | finite r =>
        change extPosPart (.finite (c * r)) = ofReal c * extPosPart (.finite r)
        rw [extPosPart_finite, extPosPart_finite, ofReal_of_nonneg (le_max_right _ _),
          ofReal_of_nonneg hc, ofReal_of_nonneg (le_max_right _ _), finite_mul_finite]
        exact ext_finite (by
          by_cases hr : 0 ≤ r
          · rw [max_eq_left hr, max_eq_left (mul_nonneg hc hr)]
          · have hlt : r ≤ 0 := le_of_not_ge hr
            rw [max_eq_right hlt, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hlt), mul_zero])
      | posInf =>
        have hm : TINT_CNV_00002_mulMeasure (.finite c) .posInf = .posInf := by
          dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos hpos]
        rw [hm, ofReal_of_nonneg hc]
        exact (finite_mul_posInf_of_pos hpos).symm
  · rw [if_neg hc]
    have hneg : c < 0 := not_le.mp hc
    have hpos : 0 < -c := neg_pos.mpr hneg
    unfold extSmul
    cases u with
    | negInf =>
      have hm : TINT_CNV_00002_mulMeasure (.finite c) .negInf = .posInf := by
        dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
        rw [if_neg (not_lt.mpr (le_of_lt hneg)), if_pos hneg]
      rw [hm, ofReal_of_nonneg (le_of_lt hpos)]
      exact (finite_mul_posInf_of_pos hpos).symm
    | finite r =>
      change extPosPart (.finite (c * r)) = ofReal (-c) * extNegPart (.finite r)
      rw [extPosPart_finite, extNegPart_finite, ofReal_of_nonneg (le_max_right _ _),
        ofReal_of_nonneg (le_of_lt hpos), ofReal_of_nonneg (le_max_right _ _), finite_mul_finite]
      exact ext_finite (by
        by_cases hr : 0 ≤ r
        · rw [max_eq_right (neg_nonpos.mpr hr), max_eq_right (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) hr),
            mul_zero]
        · have hlt : r ≤ 0 := le_of_not_ge hr
          rw [max_eq_left (neg_nonneg.mpr hlt), max_eq_left (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hneg) hlt)]
          ring)
    | posInf =>
      have hm : TINT_CNV_00002_mulMeasure (.finite c) .posInf = .negInf := by
        dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
        rw [if_neg (not_lt.mpr (le_of_lt hneg)), if_pos hneg]
      rw [hm]; simp [extPosPart, extNegPart]

lemma extNegPart_extSmul (c : ℝ) (u : TINT_DEF_00015_ExtReal) :
    extNegPart (extSmul c u) =
      if 0 ≤ c then ofReal c * extNegPart u else ofReal (-c) * extPosPart u := by
  have hneg : extSmul (-c) u = -extSmul c u := by
    unfold extSmul
    cases u with
    | negInf =>
      rcases lt_trichotomy c 0 with h | rfl | h
      · have hp : 0 < -c := neg_pos.mpr h
        have hL : TINT_CNV_00002_mulMeasure (.finite (-c)) .negInf = .negInf := by
          dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos hp]
        have hR : TINT_CNV_00002_mulMeasure (.finite c) .negInf = .posInf := by
          dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
          rw [if_neg (not_lt.mpr (le_of_lt h)), if_pos h]
        rw [hL, hR]; rfl
      · rw [neg_zero, TINT_CNV_00002_zero_mul_negInf]; change TINT_DEF_00015_ExtReal.finite 0 = .finite (-0); simp
      · have hn : -c < 0 := neg_lt_zero.mpr h
        have hL : TINT_CNV_00002_mulMeasure (.finite (-c)) .negInf = .posInf := by
          dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
          rw [if_neg (not_lt.mpr (le_of_lt hn)), if_pos hn]
        have hR : TINT_CNV_00002_mulMeasure (.finite c) .negInf = .negInf := by
          dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos h]
        rw [hL, hR]; rfl
    | finite r =>
      change TINT_DEF_00015_ExtReal.finite ((-c) * r) = -TINT_DEF_00015_ExtReal.finite (c * r)
      show TINT_DEF_00015_ExtReal.finite ((-c) * r) = TINT_DEF_00015_ExtReal.finite (-(c * r))
      ring_nf
    | posInf =>
      rcases lt_trichotomy c 0 with h | rfl | h
      · have hp : 0 < -c := neg_pos.mpr h
        have hL : TINT_CNV_00002_mulMeasure (.finite (-c)) .posInf = .posInf := by
          dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos hp]
        have hR : TINT_CNV_00002_mulMeasure (.finite c) .posInf = .negInf := by
          dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
          rw [if_neg (not_lt.mpr (le_of_lt h)), if_pos h]
        rw [hL, hR]; rfl
      · rw [neg_zero, TINT_CNV_00002_zero_mul_posInf]; change TINT_DEF_00015_ExtReal.finite 0 = .finite (-0); simp
      · have hn : -c < 0 := neg_lt_zero.mpr h
        have hL : TINT_CNV_00002_mulMeasure (.finite (-c)) .posInf = .negInf := by
          dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
          rw [if_neg (not_lt.mpr (le_of_lt hn)), if_pos hn]
        have hR : TINT_CNV_00002_mulMeasure (.finite c) .posInf = .posInf := by
          dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos h]
        rw [hL, hR]; rfl
  rw [extNegPart_eq_posPart_neg, ← hneg, extPosPart_extSmul]
  rcases lt_trichotomy c 0 with h | rfl | h
  · rw [if_pos (le_of_lt (neg_pos.mpr h)), if_neg (not_le.mpr h)]
  · rw [neg_zero, if_pos (le_refl 0), if_pos (le_refl 0), ofReal_of_nonneg (le_refl 0)]
    change 0 * extPosPart u = 0 * extNegPart u
    rw [zero_mul, zero_mul]
  · rw [if_neg (not_le.mpr (neg_lt_zero.mpr h)), if_pos (le_of_lt h), neg_neg]

lemma extAbs_extSmul (c : ℝ) (u : TINT_DEF_00015_ExtReal) :
    extAbs (extSmul c u) = ofReal |c| * extAbs u := by
  rw [← extPosPart_add_extNegPart, ← extPosPart_add_extNegPart,
    extPosPart_extSmul, extNegPart_extSmul]
  by_cases hc : 0 ≤ c
  · rw [if_pos hc, if_pos hc, abs_of_nonneg hc, mul_add]
  · rw [if_neg hc, if_neg hc, abs_of_neg (not_le.mp hc), add_comm, mul_add]

lemma extPosPart_mono {u v : TINT_DEF_00015_ExtReal} (h : u ≤ v) :
    extPosPart u ≤ extPosPart v := by
  cases u with
  | negInf => simp [extPosPart]
  | finite r =>
    cases v with
    | negInf => exact False.elim h
    | finite s =>
      have hrs : r ≤ s := h
      exact max_le_max_right 0 hrs
    | posInf => exact le_posInf _
  | posInf =>
    cases v with
    | negInf => exact False.elim h
    | finite s => exact False.elim h
    | posInf => exact le_refl _

lemma extNegPart_anti {u v : TINT_DEF_00015_ExtReal} (h : u ≤ v) :
    extNegPart v ≤ extNegPart u := by
  cases u with
  | negInf => exact le_posInf _
  | finite r =>
    cases v with
    | negInf => exact False.elim h
    | finite s =>
      have hrs : r ≤ s := h
      exact max_le_max_right 0 (neg_le_neg hrs)
    | posInf => simp [extNegPart]
  | posInf =>
    cases v with
    | negInf => exact False.elim h
    | finite s => exact False.elim h
    | posInf => exact le_refl _

/-! ### `TINT-DEF-00028` (§6.5.1, `choice-use: none`): Espacio `ℒ¹(X, ℳ, μ)` e integral Etapa 3 -/

/-- `TINT-DEF-00028` (Partes 1–2): Predicado de integrabilidad Lebesgue `f ∈ ℒ¹(X, ℳ, μ)`. -/
def TINT_DEF_00028_L1Integrable {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_ExtReal) : Prop :=
  TINT_DEF_00023_ExtMeasurable M f ∧
    TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x)) < posInf ∧
    TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x)) < posInf

/-- `TINT-DEF-00028` (Equivalencia con `∫ |f| dμ < +∞`): `f ∈ ℒ¹(μ)` si y sólo si `f` es
`ℳ`-medible y `∫_X |f| dμ < +∞`. -/
theorem TINT_DEF_00028_l1Integrable_iff_abs {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_ExtReal) :
    TINT_DEF_00028_L1Integrable μ f ↔
      TINT_DEF_00023_ExtMeasurable M f ∧
        TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f x)) < posInf := by
  constructor
  · rintro ⟨hf, hp, hn⟩
    refine ⟨hf, ?_⟩
    have hadd : (fun x => extAbs (f x)) = fun x => extPosPart (f x) + extNegPart (f x) :=
      funext fun x => (extPosPart_add_extNegPart (f x)).symm
    have hpm : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (f x)) :=
      (TINT_PRO_00030_algebra M hf hf).2.2.2.2.1
    have hnm : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (f x)) :=
      (TINT_PRO_00030_algebra M hf hf).2.2.2.2.2.1
    rw [hadd, (TINT_COR_00007_add_and_linear μ hpm hnm).1]
    exact add_lt_posInf hp hn
  · rintro ⟨hf, habs⟩
    have hadd : (fun x => extAbs (f x)) = fun x => extPosPart (f x) + extNegPart (f x) :=
      funext fun x => (extPosPart_add_extNegPart (f x)).symm
    have hpm : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (f x)) :=
      (TINT_PRO_00030_algebra M hf hf).2.2.2.2.1
    have hnm : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (f x)) :=
      (TINT_PRO_00030_algebra M hf hf).2.2.2.2.2.1
    have hsum : TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x)) +
        TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x)) < posInf := by
      rw [← (TINT_COR_00007_add_and_linear μ hpm hnm).1, ← hadd]; exact habs
    refine ⟨hf, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_trans (le_of_eq (add_zero _).symm) (add_le_add' (le_refl _) (zero_le _))) hsum
    · exact lt_of_le_of_lt (le_trans (le_of_eq (zero_add _).symm) (add_le_add' (zero_le _) (le_refl _))) hsum

/-- `TINT-DEF-00028` (Parte 3): Integral de Lebesgue en Etapa 3 `∫_X f dμ := ∫ f⁺ dμ - ∫ f⁻ dμ ∈ ℝ`. -/
noncomputable def TINT_DEF_00028_l1Integral {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_ExtReal) : ℝ :=
  (TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x))).toReal -
    (TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x))).toReal

/-- `TINT-DEF-00028` (Parte 3): Integral de Lebesgue sobre un conjunto medible `E ∈ ℳ`:
`∫_E f dμ := ∫_X f 1_E dμ`. -/
noncomputable def TINT_DEF_00028_l1IntegralOn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (E : Set X) (f : X → TINT_DEF_00015_ExtReal) : ℝ :=
  TINT_DEF_00028_l1Integral μ (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator E x))

/-- `TINT-DEF-00028` (Parte 4): Suma segura `f + g : X → ExtReal` en `ℒ¹(μ)`, igual a `f(x) + g(x)`
fuera de `N := {|f| = +∞} ∪ {|g| = +∞}` y a `0` sobre `N`. -/
noncomputable def TINT_DEF_00028_l1Add {X : Type*}
    (f g : X → TINT_DEF_00015_ExtReal) (x : X) : TINT_DEF_00015_ExtReal :=
  match f x, g x with
  | .finite r, .finite s => .finite (r + s)
  | _, _ => .finite 0

/-- Diferencia segura `f - g := f + (-g)` en `ℒ¹(μ)` bajo la cláusula (4) de `TINT-DEF-00028`. -/
noncomputable def TINT_DEF_00028_l1Sub {X : Type*}
    (f g : X → TINT_DEF_00015_ExtReal) (x : X) : TINT_DEF_00015_ExtReal :=
  TINT_DEF_00028_l1Add f (fun y => -g y) x

/-- Versión real de integrabilidad `ℒ¹(μ)` para `f : X → ℝ`. -/
def L1IntegrableR {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → ℝ) : Prop :=
  TINT_DEF_00028_L1Integrable μ (ofRealFun f)

/-- Versión real de la integral `∫_X f dμ` para `f : X → ℝ`. -/
noncomputable def l1IntegralR {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → ℝ) : ℝ :=
  TINT_DEF_00028_l1Integral μ (ofRealFun f)

/-- Versión real de la integral sobre `E`: `∫_E f dμ` para `f : X → ℝ`. -/
noncomputable def l1IntegralOnR {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (E : Set X) (f : X → ℝ) : ℝ :=
  TINT_DEF_00028_l1IntegralOn μ E (ofRealFun f)

lemma l1IntegralOn_eq_nnIntegralOn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (E : Set X) (f : X → TINT_DEF_00015_ExtReal) :
    TINT_DEF_00028_l1IntegralOn μ E f =
      (TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f x))).toReal -
      (TINT_DEF_00026_nnIntegralOn μ E (fun x => extNegPart (f x))).toReal := by
  unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral TINT_DEF_00026_nnIntegralOn
  simp_rw [extPosPart_mulIndicator, extNegPart_mulIndicator]

lemma l1Integral_of_nn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00028_l1Integral μ (fun x => (f x).toExtReal) =
      (TINT_DEF_00026_nnIntegral μ f).toReal := by
  unfold TINT_DEF_00028_l1Integral
  have hp : (fun x => extPosPart (f x).toExtReal) = f := by
    ext x; cases f x with
    | finite r hr => exact ext_finite (by simp [max_eq_left hr])
    | posInf => rfl
  have hn : (fun x => extNegPart (f x).toExtReal) = fun _ => 0 := by
    ext x; cases f x with
    | finite r hr => exact ext_finite (by simp [max_eq_right (neg_nonpos.mpr hr)])
    | posInf => rfl
  have hzero : TINT_DEF_00026_nnIntegral μ (fun _ => 0) = 0 :=
    (TINT_PRO_00032_zero_and_finite_ae μ
      (show TINT_DEF_00023_NNMeasurable M (fun _ => 0) from extMeasurable_const M (.finite 0))).1.mpr
      (ae_of_all μ fun _ => rfl)
  rw [hp, hn, hzero]
  change (TINT_DEF_00026_nnIntegral μ f).toReal - 0 = _
  rw [sub_zero]

lemma l1IntegralR_of_nonneg {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → ℝ} (hnn : ∀ x, 0 ≤ f x) :
    l1IntegralR μ f = (TINT_DEF_00026_nnIntegral μ (fun x => ofReal (f x))).toReal := by
  have hEq : ofRealFun f = fun x => (ofReal (f x)).toExtReal := by
    ext x
    unfold ofRealFun
    rw [ofReal_of_nonneg (hnn x)]; rfl
  unfold l1IntegralR
  rw [hEq, l1Integral_of_nn μ]

/-- El conjunto `{|f| = +∞}` es medible para toda `f` medible. -/
lemma infSet_measurable {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00023_ExtMeasurable M f) :
    { x : X | extAbs (f x) = posInf } ∈ M.sets := by
  have hEq : { x : X | extAbs (f x) = posInf } =
      { x : X | f x = .posInf } ∪ { x : X | f x = .negInf } := by
    ext x; exact extAbs_eq_posInf_iff (f x)
  rw [hEq]
  have hbc := ((TINT_PRO_00029_borel_characterization M).1 f).mp hf
  exact M.union_mem hbc.2.1 hbc.2.2

/-- Si `f` es medible, `extToReal ∘ f` es `RealMeasurable`. -/
lemma extToReal_measurable {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00023_ExtMeasurable M f) :
    TINT_DEF_00023_RealMeasurable M (fun x => extToReal (f x)) := by
  let A : Set X := ({ x : X | extAbs (f x) = posInf })ᶜ
  have hA : A ∈ M.sets := M.compl_mem (infSet_measurable hf)
  have hEq : (fun x => TINT_DEF_00015_ExtReal.finite (extToReal (f x))) =
      fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator A x) := by
    ext x
    unfold extIndicator TINT_DEF_00024_indicator
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      have hfin : extAbs (f x) ≠ posInf := hx
      cases hfx : f x with
      | negInf => exfalso; apply hfin; rw [hfx]; rfl
      | posInf => exfalso; apply hfin; rw [hfx]; rfl
      | finite r =>
        dsimp only [extToReal, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
    · rw [if_neg hx]
      have hinf : extAbs (f x) = posInf := by
        change ¬ (extAbs (f x) ≠ posInf) at hx
        exact not_not.mp hx
      rcases (extAbs_eq_posInf_iff (f x)).mp hinf with hfx | hfx
      · rw [hfx, TINT_CNV_00002_posInf_mul_zero]; rfl
      · rw [hfx, TINT_CNV_00002_negInf_mul_zero]; rfl
  change TINT_DEF_00023_ExtMeasurable M (fun x => .finite (extToReal (f x)))
  rw [hEq]
  exact extMeasurable_mul hf (extMeasurable_extIndicator hA)

/-- `TINT-DEF-00028` (Cláusula 4): `l1Add f g` es `ℳ`-medible siempre que `f, g` lo sean. -/
lemma extMeasurable_l1Add {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable M f) (hg : TINT_DEF_00023_ExtMeasurable M g) :
    TINT_DEF_00023_ExtMeasurable M (TINT_DEF_00028_l1Add f g) := by
  let A : Set X := ({ x : X | extAbs (f x) = posInf } ∪ { x : X | extAbs (g x) = posInf })ᶜ
  have hA : A ∈ M.sets := M.compl_mem (M.union_mem (infSet_measurable hf) (infSet_measurable hg))
  have hEq : TINT_DEF_00028_l1Add f g =
      fun x => TINT_CNV_00002_mulMeasure
        (.finite (extToReal (f x) + extToReal (g x))) (extIndicator A x) := by
    ext x
    unfold TINT_DEF_00028_l1Add extIndicator TINT_DEF_00024_indicator
    have hmul0 : ∀ r : ℝ, TINT_CNV_00002_mulMeasure (.finite r) (.finite 0) = .finite 0 := fun r => by
      dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
    have hmul1 : ∀ r : ℝ, TINT_CNV_00002_mulMeasure (.finite r) (.finite 1) = .finite r := fun r => by
      dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
    by_cases hx : x ∈ A
    · rw [if_pos hx, hmul1]
      have hnf : extAbs (f x) ≠ posInf := fun h => hx (Or.inl h)
      have hng : extAbs (g x) ≠ posInf := fun h => hx (Or.inr h)
      obtain ⟨r, hr⟩ := (extAbs_lt_posInf_iff (f x)).mp (ne_posInf_iff_lt_posInf.mp hnf)
      obtain ⟨s, hs⟩ := (extAbs_lt_posInf_iff (g x)).mp (ne_posInf_iff_lt_posInf.mp hng)
      rw [hr, hs]; rfl
    · rw [if_neg hx, hmul0]
      have hor : extAbs (f x) = posInf ∨ extAbs (g x) = posInf := by
        change ¬ (extAbs (f x) = posInf ∨ extAbs (g x) = posInf) → False at hx
        exact not_not.mp hx
      rcases hor with hf_inf | hg_inf
      · rcases (extAbs_eq_posInf_iff (f x)).mp hf_inf with h | h <;> rw [h]
      · rcases (extAbs_eq_posInf_iff (g x)).mp hg_inf with h | h <;> (rw [h]; cases f x <;> rfl)
  rw [hEq]
  exact extMeasurable_mul
    (realMeasurable_add (extToReal_measurable hf) (extToReal_measurable hg))
    (extMeasurable_extIndicator hA)

lemma l1Add_ofRealFun {X : Type*} (f g : X → ℝ) :
    TINT_DEF_00028_l1Add (ofRealFun f) (ofRealFun g) = ofRealFun (fun x => f x + g x) := rfl

lemma l1Sub_ofRealFun {X : Type*} (f g : X → ℝ) :
    TINT_DEF_00028_l1Sub (ofRealFun f) (ofRealFun g) = ofRealFun (fun x => f x - g x) := by
  ext x; unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add ofRealFun
  change TINT_DEF_00015_ExtReal.finite (f x + -(g x)) = .finite (f x - g x)
  rw [sub_eq_add_neg]

/-! ### `TINT-PRO-00033` (§6.5.2, `choice-use: none`): Linealidad, orden, triangular, c.t.p. y aditividad numerable -/

private lemma max_sub_max_neg (t : ℝ) : max t 0 - max (-t) 0 = t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-- `TINT-PRO-00033` (Auxiliar — homogeneidad real en `ℒ¹`): para `f ∈ ℒ¹(μ)` y `α : ℝ`,
`α f ∈ ℒ¹(μ)` y `∫_X (α f) dμ = α ∫_X f dμ`. -/
lemma l1_smul {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable μ f) (α : ℝ) :
    TINT_DEF_00028_L1Integrable μ (fun x => extSmul α (f x)) ∧
      TINT_DEF_00028_l1Integral μ (fun x => extSmul α (f x)) =
        α * TINT_DEF_00028_l1Integral μ f := by
  have hfm : TINT_DEF_00023_ExtMeasurable M f := hf.1
  have hf_abs_fin : TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f x)) < posInf :=
    ((TINT_DEF_00028_l1Integrable_iff_abs μ f).mp hf).2
  have hint : TINT_DEF_00028_L1Integrable μ (fun x => extSmul α (f x)) := by
    rw [TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨extMeasurable_smul hfm α, ?_⟩
    simp_rw [extAbs_extSmul]
    rw [(TINT_PRO_00032_mono_homog_null μ (fun x => extAbs (f x)) (fun x => extAbs (f x))).2.2.1
      |α| (abs_nonneg α)]
    exact mul_lt_posInf (ofReal_lt_posInf |α|) hf_abs_fin
  refine ⟨hint, ?_⟩
  unfold TINT_DEF_00028_l1Integral
  simp_rw [extPosPart_extSmul, extNegPart_extSmul]
  by_cases hα : 0 ≤ α
  · simp only [if_pos hα]
    rw [(TINT_PRO_00032_mono_homog_null μ (fun x => extPosPart (f x)) (fun x => extPosPart (f x))).2.2.1 α hα,
      (TINT_PRO_00032_mono_homog_null μ (fun x => extNegPart (f x)) (fun x => extNegPart (f x))).2.2.1 α hα,
      toReal_mul (ofReal_lt_posInf α) hf.2.1,
      toReal_mul (ofReal_lt_posInf α) hf.2.2,
      toReal_ofReal_of_nonneg hα]
    ring
  · simp only [if_neg hα]
    have hna : 0 ≤ -α := le_of_lt (neg_pos.mpr (not_le.mp hα))
    rw [(TINT_PRO_00032_mono_homog_null μ (fun x => extNegPart (f x)) (fun x => extNegPart (f x))).2.2.1 (-α) hna,
      (TINT_PRO_00032_mono_homog_null μ (fun x => extPosPart (f x)) (fun x => extPosPart (f x))).2.2.1 (-α) hna,
      toReal_mul (ofReal_lt_posInf (-α)) hf.2.2,
      toReal_mul (ofReal_lt_posInf (-α)) hf.2.1,
      toReal_ofReal_of_nonneg hna]
    ring

/-- `TINT-PRO-00033` (Auxiliar — aditividad en `ℒ¹`): para `f, g ∈ ℒ¹(μ)`, `l1Add f g ∈ ℒ¹(μ)` y
`∫_X (f + g) dμ = ∫_X f dμ + ∫_X g dμ`. -/
lemma l1_add {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable μ f) (hg : TINT_DEF_00028_L1Integrable μ g) :
    TINT_DEF_00028_L1Integrable μ (TINT_DEF_00028_l1Add f g) ∧
      TINT_DEF_00028_l1Integral μ (TINT_DEF_00028_l1Add f g) =
        TINT_DEF_00028_l1Integral μ f + TINT_DEF_00028_l1Integral μ g := by
  have hfm : TINT_DEF_00023_ExtMeasurable M f := hf.1
  have hgm : TINT_DEF_00023_ExtMeasurable M g := hg.1
  have habs_f : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (f x)) :=
    (TINT_PRO_00030_algebra M hfm hfm).2.2.2.1
  have habs_g : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (g x)) :=
    (TINT_PRO_00030_algebra M hgm hgm).2.2.2.1
  have hfp_m : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (f x)) :=
    (TINT_PRO_00030_algebra M hfm hfm).2.2.2.2.1
  have hfn_m : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (f x)) :=
    (TINT_PRO_00030_algebra M hfm hfm).2.2.2.2.2.1
  have hgp_m : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (g x)) :=
    (TINT_PRO_00030_algebra M hgm hgm).2.2.2.2.1
  have hgn_m : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (g x)) :=
    (TINT_PRO_00030_algebra M hgm hgm).2.2.2.2.2.1
  have hadd_m : TINT_DEF_00023_ExtMeasurable M (TINT_DEF_00028_l1Add f g) :=
    extMeasurable_l1Add hfm hgm
  have hadd_abs_le : ∀ x, extAbs (TINT_DEF_00028_l1Add f g x) ≤ extAbs (f x) + extAbs (g x) := by
    intro x
    unfold TINT_DEF_00028_l1Add
    cases f x with
    | negInf => simp [extAbs]
    | posInf => simp [extAbs]
    | finite r =>
      cases g x with
      | negInf => simp [extAbs]
      | posInf => simp [extAbs]
      | finite s =>
        change finite |r + s| (abs_nonneg _) ≤ finite |r| (abs_nonneg _) + finite |s| (abs_nonneg _)
        rw [finite_add_finite]
        exact abs_add_le r s
  have hadd_int : TINT_DEF_00028_L1Integrable μ (TINT_DEF_00028_l1Add f g) := by
    rw [TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨hadd_m, ?_⟩
    have hle := (TINT_PRO_00032_mono_homog_null μ
      (fun x => extAbs (TINT_DEF_00028_l1Add f g x))
      (fun x => extAbs (f x) + extAbs (g x))).1 hadd_abs_le
    rw [(TINT_COR_00007_add_and_linear μ habs_f habs_g).1] at hle
    exact lt_of_le_of_lt hle (add_lt_posInf
      ((TINT_DEF_00028_l1Integrable_iff_abs μ f).mp hf).2
      ((TINT_DEF_00028_l1Integrable_iff_abs μ g).mp hg).2)
  refine ⟨hadd_int, ?_⟩
  -- Igualdad `μ`-c.t.p.: `(f+g)⁺ + f⁻ + g⁻ = (f+g)⁻ + f⁺ + g⁺`
  have hfin_f : TINT_DEF_00027_AlmostEverywhere μ (fun x => extAbs (f x) < posInf) :=
    (TINT_PRO_00032_zero_and_finite_ae μ habs_f).2
      ((TINT_DEF_00028_l1Integrable_iff_abs μ f).mp hf).2
  have hfin_g : TINT_DEF_00027_AlmostEverywhere μ (fun x => extAbs (g x) < posInf) :=
    (TINT_PRO_00032_zero_and_finite_ae μ habs_g).2
      ((TINT_DEF_00028_l1Integrable_iff_abs μ g).mp hg).2
  have hbal_ae : TINT_DEF_00027_AlmostEverywhere μ (fun x =>
      extPosPart (TINT_DEF_00028_l1Add f g x) + extNegPart (f x) + extNegPart (g x) =
      extNegPart (TINT_DEF_00028_l1Add f g x) + extPosPart (f x) + extPosPart (g x)) := by
    refine ae_mono (ae_and hfin_f hfin_g) fun x ⟨hfx, hgx⟩ => ?_
    obtain ⟨r, hr⟩ := (extAbs_lt_posInf_iff (f x)).mp hfx
    obtain ⟨s, hs⟩ := (extAbs_lt_posInf_iff (g x)).mp hgx
    unfold TINT_DEF_00028_l1Add
    rw [hr, hs]
    change finite (max (r + s) 0) _ + finite (max (-r) 0) _ + finite (max (-s) 0) _ =
      finite (max (-(r + s)) 0) _ + finite (max r 0) _ + finite (max s 0) _
    rw [finite_add_finite, finite_add_finite, finite_add_finite, finite_add_finite]
    refine ext_finite ?_
    have h1 := max_sub_max_neg (r + s)
    have h2 := max_sub_max_neg r
    have h3 := max_sub_max_neg s
    linarith
  have hhp_m : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (TINT_DEF_00028_l1Add f g x)) :=
    (TINT_PRO_00030_algebra M hadd_m hadd_m).2.2.2.2.1
  have hhn_m : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (TINT_DEF_00028_l1Add f g x)) :=
    (TINT_PRO_00030_algebra M hadd_m hadd_m).2.2.2.2.2.1
  have hEq_int := (TINT_PRO_00032_ae_invariance μ).2 hbal_ae
  rw [(TINT_COR_00007_add_and_linear μ (nnMeasurable_add hhp_m hfn_m) hgn_m).1,
    (TINT_COR_00007_add_and_linear μ hhp_m hfn_m).1,
    (TINT_COR_00007_add_and_linear μ (nnMeasurable_add hhn_m hfp_m) hgp_m).1,
    (TINT_COR_00007_add_and_linear μ hhn_m hfp_m).1] at hEq_int
  have hEq_real := congrArg toReal hEq_int
  rw [toReal_add (add_lt_posInf hadd_int.2.1 hf.2.2) hg.2.2,
    toReal_add hadd_int.2.1 hf.2.2,
    toReal_add (add_lt_posInf hadd_int.2.2 hf.2.1) hg.2.1,
    toReal_add hadd_int.2.2 hf.2.1] at hEq_real
  unfold TINT_DEF_00028_l1Integral
  linarith

/-- `TINT-PRO-00033` (Parte 1 — Linealidad real en `ℒ¹`): para `f, g ∈ ℒ¹(μ)` y `α, β ∈ ℝ`,
`α f + β g ∈ ℒ¹(μ)` y `∫_X (α f + β g) dμ = α ∫_X f dμ + β ∫_X g dμ`. -/
theorem TINT_PRO_00033_linearity {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable μ f) (hg : TINT_DEF_00028_L1Integrable μ g) (α β : ℝ) :
    TINT_DEF_00028_L1Integrable μ
      (TINT_DEF_00028_l1Add (fun x => extSmul α (f x)) (fun x => extSmul β (g x))) ∧
    TINT_DEF_00028_l1Integral μ
      (TINT_DEF_00028_l1Add (fun x => extSmul α (f x)) (fun x => extSmul β (g x))) =
      α * TINT_DEF_00028_l1Integral μ f + β * TINT_DEF_00028_l1Integral μ g := by
  have h1 := l1_smul μ hf α
  have h2 := l1_smul μ hg β
  have h3 := l1_add μ h1.1 h2.1
  exact ⟨h3.1, by rw [h3.2, h1.2, h2.2]⟩

/-- `TINT-PRO-00033` (Parte 2 — Monotonía y desigualdad triangular en `ℒ¹`). -/
theorem TINT_PRO_00033_mono_and_triangle {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable μ f) (hg : TINT_DEF_00028_L1Integrable μ g) :
    (TINT_DEF_00027_AlmostEverywhere μ (fun x => f x ≤ g x) →
      TINT_DEF_00028_l1Integral μ f ≤ TINT_DEF_00028_l1Integral μ g) ∧
    |TINT_DEF_00028_l1Integral μ f| ≤
      (TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f x))).toReal := by
  have hfm : TINT_DEF_00023_ExtMeasurable M f := hf.1
  have hfp_m : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (f x)) :=
    (TINT_PRO_00030_algebra M hfm hfm).2.2.2.2.1
  have hfn_m : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (f x)) :=
    (TINT_PRO_00030_algebra M hfm hfm).2.2.2.2.2.1
  refine ⟨fun hle => ?_, ?_⟩
  · have hp_le : TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x)) ≤
        TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (g x)) :=
      (TINT_PRO_00032_ae_invariance μ).1 (ae_mono hle fun _ h => extPosPart_mono h)
    have hn_le : TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (g x)) ≤
        TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x)) :=
      (TINT_PRO_00032_ae_invariance μ).1 (ae_mono hle fun _ h => extNegPart_anti h)
    unfold TINT_DEF_00028_l1Integral
    have h1 := toReal_le_toReal hg.2.1 hp_le
    have h2 := toReal_le_toReal hf.2.2 hn_le
    linarith
  · have hadd : (fun x => extAbs (f x)) = fun x => extPosPart (f x) + extNegPart (f x) :=
      funext fun x => (extPosPart_add_extNegPart (f x)).symm
    rw [hadd, (TINT_COR_00007_add_and_linear μ hfp_m hfn_m).1, toReal_add hf.2.1 hf.2.2]
    unfold TINT_DEF_00028_l1Integral
    have hp0 := toReal_nonneg (TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x)))
    have hn0 := toReal_nonneg (TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x)))
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- `TINT-PRO-00033` (Parte 3 — Invariancia `μ`-c.t.p. en `ℒ¹`). -/
theorem TINT_PRO_00033_ae_invariance {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f h : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable μ f) (hh : TINT_DEF_00023_ExtMeasurable M h)
    (hae : TINT_DEF_00027_AlmostEverywhere μ (fun x => h x = f x)) :
    TINT_DEF_00028_L1Integrable μ h ∧
      TINT_DEF_00028_l1Integral μ h = TINT_DEF_00028_l1Integral μ f := by
  have hep : TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (h x)) =
      TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x)) :=
    (TINT_PRO_00032_ae_invariance μ).2 (ae_mono hae fun _ hx => by rw [hx])
  have hen : TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (h x)) =
      TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x)) :=
    (TINT_PRO_00032_ae_invariance μ).2 (ae_mono hae fun _ hx => by rw [hx])
  refine ⟨⟨hh, hep ▸ hf.2.1, hen ▸ hf.2.2⟩, ?_⟩
  unfold TINT_DEF_00028_l1Integral; rw [hep, hen]

/-- Auxiliar: `HasSum (fun k => (a k).toReal) (extSeries a).toReal` cuando `extSeries a < posInf`. -/
lemma hasSum_toReal_of_extSeries_fin {a : ℕ → TINT_DEF_00015_NNExtReal}
    (hfin : TINT_DEF_00016_extSeries a < posInf) :
    HasSum (fun k => (a k).toReal) (TINT_DEF_00016_extSeries a).toReal := by
  have hterm_fin : ∀ k, a k < posInf := fun k =>
    lt_of_le_of_lt (TINT_DEF_00016_term_le_extSeries a k) hfin
  have hpartial_toReal : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), (a k).toReal = (TINT_DEF_00016_partialSum a n).toReal := by
    intro n
    induction n with
    | zero =>
      simp [TINT_DEF_00016_partialSum]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hpn_fin : TINT_DEF_00016_partialSum a n < posInf :=
        lt_of_le_of_lt (TINT_DEF_00016_partialSum_le_extSeries a n) hfin
      have hsucc : TINT_DEF_00016_partialSum a (n + 1) =
          TINT_DEF_00016_partialSum a n + a (n + 1) := by
        unfold TINT_DEF_00016_partialSum; exact Finset.sum_range_succ a (n + 1)
      rw [hsucc, toReal_add hpn_fin (hterm_fin (n + 1))]
  have hnn : ∀ k, 0 ≤ (a k).toReal := fun k => toReal_nonneg (a k)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  have hS_toReal : (TINT_DEF_00016_extSeries a).toReal = S := by rw [hSeq]; rfl
  rw [hS_toReal]
  by_cases hS0 : S < ε
  · refine ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Real.dist_eq, hpartial_toReal m]
    have hle : (TINT_DEF_00016_partialSum a m).toReal ≤ S := by
      rw [← hS_toReal]
      exact toReal_le_toReal hfin (TINT_DEF_00016_partialSum_le_extSeries a m)
    have h0 : 0 ≤ (TINT_DEF_00016_partialSum a m).toReal := toReal_nonneg _
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  · have hse_nn : 0 ≤ S - ε / 2 := by linarith
    have hlt : finite (S - ε / 2) hse_nn < TINT_DEF_00016_extSeries a := by
      rw [hSeq]; show S - ε / 2 < S; linarith
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_nnSup hlt
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hmN : N ≤ m := by omega
    rw [Real.dist_eq, hpartial_toReal m]
    have hmono : TINT_DEF_00016_partialSum a N ≤ TINT_DEF_00016_partialSum a m :=
      TINT_DEF_00016_partialSum_mono a hmN
    have hup : (TINT_DEF_00016_partialSum a m).toReal ≤ S := by
      rw [← hS_toReal]
      exact toReal_le_toReal hfin (TINT_DEF_00016_partialSum_le_extSeries a m)
    have hlow : S - ε / 2 < (TINT_DEF_00016_partialSum a m).toReal := by
      have h1 : finite (S - ε / 2) hse_nn < TINT_DEF_00016_partialSum a m :=
        lt_of_lt_of_le hN hmono
      obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp
        (lt_of_le_of_lt (TINT_DEF_00016_partialSum_le_extSeries a m) hfin)
      rw [hreq] at h1 ⊢
      exact h1
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- `TINT-PRO-00033` (Parte 4 — Aditividad numerable y convergencia absoluta sobre disjuntos). -/
theorem TINT_PRO_00033_countable_additivity {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable μ f)
    {E : ℕ → Set X} (hEm : ∀ k, E k ∈ M.sets) (hdisj : Pairwise (Disjoint on E)) :
    (∀ k, TINT_DEF_00028_L1Integrable μ (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (E k) x))) ∧
    TINT_DEF_00028_L1Integrable μ (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (⋃ k, E k) x)) ∧
    Summable (fun k => |TINT_DEF_00028_l1IntegralOn μ (E k) f|) ∧
    HasSum (fun k => TINT_DEF_00028_l1IntegralOn μ (E k) f)
      (TINT_DEF_00028_l1IntegralOn μ (⋃ k, E k) f) := by
  have hU : (⋃ k, E k) ∈ M.sets := M.iUnion_mem E hEm
  have hfp_m : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (f x)) :=
    (TINT_PRO_00030_algebra M hf.1 hf.1).2.2.2.2.1
  have hfn_m : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (f x)) :=
    (TINT_PRO_00030_algebra M hf.1 hf.1).2.2.2.2.2.1
  have habs_m : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (f x)) :=
    (TINT_PRO_00030_algebra M hf.1 hf.1).2.2.2.1
  have h_on_int : ∀ S : Set X, S ∈ M.sets →
      TINT_DEF_00028_L1Integrable μ (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator S x)) := by
    intro S hS
    rw [TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨extMeasurable_mul hf.1 (extMeasurable_extIndicator hS), ?_⟩
    simp_rw [extAbs_mulIndicator]
    have hle := (TINT_PRO_00032_mono_homog_null μ
      (fun x => extAbs (f x) * TINT_DEF_00024_nnIndicator S x)
      (fun x => extAbs (f x))).1 (fun x => by
        unfold TINT_DEF_00024_nnIndicator
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]; exact zero_le _)
    exact lt_of_le_of_lt hle ((TINT_DEF_00028_l1Integrable_iff_abs μ f).mp hf).2
  have hEk_int : ∀ k, TINT_DEF_00028_L1Integrable μ
      (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (E k) x)) := fun k => h_on_int (E k) (hEm k)
  have hU_int := h_on_int (⋃ k, E k) hU
  -- Usamos la medida inducida `TINT_COR_00007_inducedMeasure` para `f⁺`, `f⁻` y `|f|`
  let νp := TINT_COR_00007_inducedMeasure μ hfp_m
  let νn := TINT_COR_00007_inducedMeasure μ hfn_m
  let νa := TINT_COR_00007_inducedMeasure μ habs_m
  have hsum_p : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00026_nnIntegralOn μ (E k) (fun x => extPosPart (f x))) =
      TINT_DEF_00026_nnIntegralOn μ (⋃ k, E k) (fun x => extPosPart (f x)) :=
    (νp.iUnion_disjoint E hEm hdisj).symm
  have hsum_n : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00026_nnIntegralOn μ (E k) (fun x => extNegPart (f x))) =
      TINT_DEF_00026_nnIntegralOn μ (⋃ k, E k) (fun x => extNegPart (f x)) :=
    (νn.iUnion_disjoint E hEm hdisj).symm
  have hsum_a : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00026_nnIntegralOn μ (E k) (fun x => extAbs (f x))) =
      TINT_DEF_00026_nnIntegralOn μ (⋃ k, E k) (fun x => extAbs (f x)) :=
    (νa.iUnion_disjoint E hEm hdisj).symm
  have hp_fin : TINT_DEF_00026_nnIntegralOn μ (⋃ k, E k) (fun x => extPosPart (f x)) < posInf := by
    have := hU_int.2.1; simp_rw [extPosPart_mulIndicator] at this; exact this
  have hn_fin : TINT_DEF_00026_nnIntegralOn μ (⋃ k, E k) (fun x => extNegPart (f x)) < posInf := by
    have := hU_int.2.2; simp_rw [extNegPart_mulIndicator] at this; exact this
  have ha_fin : TINT_DEF_00026_nnIntegralOn μ (⋃ k, E k) (fun x => extAbs (f x)) < posInf := by
    have := ((TINT_DEF_00028_l1Integrable_iff_abs μ _).mp hU_int).2
    simp_rw [extAbs_mulIndicator] at this; exact this
  have hHp : HasSum (fun k => (TINT_DEF_00026_nnIntegralOn μ (E k) (fun x => extPosPart (f x))).toReal)
      (TINT_DEF_00026_nnIntegralOn μ (⋃ k, E k) (fun x => extPosPart (f x))).toReal := by
    rw [← hsum_p]; exact hasSum_toReal_of_extSeries_fin (hsum_p.symm ▸ hp_fin)
  have hHn : HasSum (fun k => (TINT_DEF_00026_nnIntegralOn μ (E k) (fun x => extNegPart (f x))).toReal)
      (TINT_DEF_00026_nnIntegralOn μ (⋃ k, E k) (fun x => extNegPart (f x))).toReal := by
    rw [← hsum_n]; exact hasSum_toReal_of_extSeries_fin (hsum_n.symm ▸ hn_fin)
  have hHa : HasSum (fun k => (TINT_DEF_00026_nnIntegralOn μ (E k) (fun x => extAbs (f x))).toReal)
      (TINT_DEF_00026_nnIntegralOn μ (⋃ k, E k) (fun x => extAbs (f x))).toReal := by
    rw [← hsum_a]; exact hasSum_toReal_of_extSeries_fin (hsum_a.symm ▸ ha_fin)
  have hH_diff : HasSum (fun k => TINT_DEF_00028_l1IntegralOn μ (E k) f)
      (TINT_DEF_00028_l1IntegralOn μ (⋃ k, E k) f) := by
    simp_rw [l1IntegralOn_eq_nnIntegralOn]
    exact hHp.sub hHn
  have hSumm_abs : Summable (fun k => |TINT_DEF_00028_l1IntegralOn μ (E k) f|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hHa.summable
    have htri := (TINT_PRO_00033_mono_and_triangle μ (hEk_int k) (hEk_int k)).2
    simp_rw [extAbs_mulIndicator] at htri
    exact htri
  exact ⟨hEk_int, hU_int, hSumm_abs, hH_diff⟩

/-! ### `TINT-THM-00031` (§6.5.3, `choice-use: none`): Teorema de Convergencia Dominada (1908–1910) -/

/-- Caracterización del orden estricto en `NNExtReal` por separación racional (`ℚ`). -/
lemma nnExtReal_lt_iff_exists_rat {u v : TINT_DEF_00015_NNExtReal} :
    u < v ↔ ∃ q : ℚ, u < ofReal (q : ℝ) ∧ ofReal (q : ℝ) < v := by
  constructor
  · intro huv
    cases u with
    | posInf => exact False.elim (not_lt_of_ge (le_posInf v) huv)
    | finite r hr =>
      cases v with
      | finite s hs =>
        have hrs : r < s := huv
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn hrs
        have hq0 : 0 ≤ (q : ℝ) := le_trans hr (le_of_lt h1)
        refine ⟨q, ?_, ?_⟩
        · rw [ofReal_of_nonneg hq0]; exact h1
        · rw [ofReal_of_nonneg hq0]; exact h2
      | posInf =>
        obtain ⟨q, h1, _⟩ := exists_rat_btwn (lt_add_one r)
        have hq0 : 0 ≤ (q : ℝ) := le_trans hr (le_of_lt h1)
        refine ⟨q, ?_, ofReal_lt_posInf _⟩
        rw [ofReal_of_nonneg hq0]; exact h1
  · rintro ⟨q, h1, h2⟩
    exact lt_trans h1 h2

/-- Conjunto canónico `{x | g x < u x}` es `ℳ`-medible sin elección. -/
lemma nnLt_set_measurable {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {g u : X → TINT_DEF_00015_NNExtReal}
    (hg : TINT_DEF_00023_NNMeasurable M g) (hu : TINT_DEF_00023_NNMeasurable M u) :
    { x : X | g x < u x } ∈ M.sets := by
  have hEq : { x : X | g x < u x } =
      ⋃ q : ℚ, ({ x : X | (g x).toExtReal < .finite (q : ℝ) } ∩
        { x : X | .finite (q : ℝ) < (u x).toExtReal }) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    rw [nnExtReal_lt_iff_exists_rat]
    constructor
    · rintro ⟨q, h1, h2⟩
      refine ⟨q, ?_, ?_⟩
      · cases hgx : g x with
        | posInf => rw [hgx] at h1; exact False.elim (not_lt_of_ge (le_posInf _) h1)
        | finite r hr =>
          rw [hgx] at h1
          have hq0 : 0 ≤ (q : ℝ) := by
            by_contra hneg
            have hqlt : (q : ℝ) < 0 := not_le.mp hneg
            have hmax : max (q : ℝ) 0 = 0 := max_eq_right (le_of_lt hqlt)
            change r < max (q : ℝ) 0 at h1
            rw [hmax] at h1; linarith
          rw [ofReal_of_nonneg hq0] at h1; exact h1
      · cases hux : u x with
        | posInf => trivial
        | finite s hs =>
          rw [hux] at h2
          have hqle : (q : ℝ) ≤ max (q : ℝ) 0 := le_max_left _ _
          have h2' : max (q : ℝ) 0 < s := h2
          show (q : ℝ) < s
          exact lt_of_le_of_lt hqle h2'
    · rintro ⟨q, h1, h2⟩
      refine ⟨q, ?_, ?_⟩
      · cases hgx : g x with
        | posInf => rw [hgx] at h1; exact False.elim h1
        | finite r hr =>
          rw [hgx] at h1
          have h1' : r < (q : ℝ) := h1
          have hq0 : 0 ≤ (q : ℝ) := le_trans hr (le_of_lt h1')
          rw [ofReal_of_nonneg hq0]; exact h1'
      · cases hux : u x with
        | posInf => exact ofReal_lt_posInf _
        | finite s hs =>
          rw [hux] at h2
          have h2' : (q : ℝ) < s := h2
          cases hgx : g x with
          | posInf => rw [hgx] at h1; exact False.elim h1
          | finite r hr =>
            rw [hgx] at h1
            have h1' : r < (q : ℝ) := h1
            have hq0 : 0 ≤ (q : ℝ) := le_trans hr (le_of_lt h1')
            rw [ofReal_of_nonneg hq0]; exact h2'
  rw [hEq]
  -- Indexamos `ℚ` con `ℕ` vía `Encodable` (sin elección)
  have hrat_mem : ∀ q : ℚ,
      ({ x : X | (g x).toExtReal < .finite (q : ℝ) } ∩
        { x : X | .finite (q : ℝ) < (u x).toExtReal }) ∈ M.sets := fun q =>
    M.inter_mem ((TINT_PRO_00029_ray_equivalences M (fun x => (g x).toExtReal)).2.1.mp hg (q : ℝ))
      (hu (q : ℝ))
  let S : ℕ → Set X := fun n =>
    match Encodable.decode (α := ℚ) n with
    | some q => { x : X | (g x).toExtReal < .finite (q : ℝ) } ∩
        { x : X | .finite (q : ℝ) < (u x).toExtReal }
    | none => ∅
  have hS_eq : (⋃ q : ℚ, ({ x : X | (g x).toExtReal < .finite (q : ℝ) } ∩
      { x : X | .finite (q : ℝ) < (u x).toExtReal })) = ⋃ n : ℕ, S n := by
    ext x; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨Encodable.encode q, ?_⟩
      dsimp [S]; rw [Encodable.encodek]; exact hq
    · rintro ⟨n, hn⟩
      dsimp [S] at hn
      cases hd : Encodable.decode (α := ℚ) n with
      | none => rw [hd] at hn; exact False.elim hn
      | some q => rw [hd] at hn; exact ⟨q, hn⟩
  rw [hS_eq]
  refine M.iUnion_mem S fun n => ?_
  dsimp [S]
  cases Encodable.decode (α := ℚ) n with
  | none => exact M.empty_mem
  | some q => exact hrat_mem q

private lemma le_extSup {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal} (hx : x ∈ A) :
    x ≤ TINT_PRO_00023_extSup A := (TINT_PRO_00023_isLUB_extSup A).1 hx

private lemma extSup_le {A : Set TINT_DEF_00015_ExtReal} {b : TINT_DEF_00015_ExtReal}
    (hb : ∀ x ∈ A, x ≤ b) : TINT_PRO_00023_extSup A ≤ b := (TINT_PRO_00023_isLUB_extSup A).2 hb

private lemma extInf_le {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal} (hx : x ∈ A) :
    TINT_PRO_00023_extInf A ≤ x := (TINT_PRO_00023_isGLB_extInf A).1 hx

private lemma le_extInf {A : Set TINT_DEF_00015_ExtReal} {b : TINT_DEF_00015_ExtReal}
    (hb : ∀ x ∈ A, b ≤ x) : b ≤ TINT_PRO_00023_extInf A := (TINT_PRO_00023_isGLB_extInf A).2 hb

private lemma exists_lt_of_lt_extSup {A : Set TINT_DEF_00015_ExtReal} {b : TINT_DEF_00015_ExtReal}
    (h : b < TINT_PRO_00023_extSup A) : ∃ x ∈ A, b < x := by
  by_contra hnot
  push Not at hnot
  exact not_le_of_gt h (extSup_le hnot)

private lemma exists_lt_of_extInf_lt {A : Set TINT_DEF_00015_ExtReal} {b : TINT_DEF_00015_ExtReal}
    (h : TINT_PRO_00023_extInf A < b) : ∃ x ∈ A, x < b := by
  by_contra hnot
  push Not at hnot
  exact not_le_of_gt h (le_extInf hnot)

/-- Caracterización de convergencia real mediante `extLimInf` y `extLimSup` puntuales. -/
lemma extLim_iff_tendsto {X : Type*} {fseq : ℕ → X → ℝ} {x : X} {L : ℝ} :
    (extLimInf (fun k y => .finite (fseq k y)) x = .finite L ∧
      extLimSup (fun k y => .finite (fseq k y)) x = .finite L) ↔
    Tendsto (fun k => fseq k x) atTop (nhds L) := by
  constructor
  · rintro ⟨hli, hls⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt1 : TINT_DEF_00015_ExtReal.finite (L - ε) <
        extLimInf (fun k y => .finite (fseq k y)) x := by
      rw [hli]; show L - ε < L; linarith
    obtain ⟨_, ⟨m₁, rfl⟩, hm₁⟩ := exists_lt_of_lt_extSup hlt1
    have hlt2 : extLimSup (fun k y => .finite (fseq k y)) x < .finite (L + ε) := by
      rw [hls]; show L < L + ε; linarith
    obtain ⟨_, ⟨m₂, rfl⟩, hm₂⟩ := exists_lt_of_extInf_lt hlt2
    refine ⟨max m₁ m₂, fun k hk => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : TINT_DEF_00015_ExtReal.finite (L - ε) < .finite (fseq k x) :=
      lt_of_lt_of_le hm₁ (extInf_le ⟨k - m₁, by dsimp only; congr 2; omega⟩)
    have h2 : TINT_DEF_00015_ExtReal.finite (fseq k x) < .finite (L + ε) :=
      lt_of_le_of_lt
        (le_extSup (A := Set.range fun j => .finite (fseq (m₂ + j) x)) ⟨k - m₂, by dsimp only; congr 2; omega⟩)
        hm₂
    have h1' : L - ε < fseq k x := h1
    have h2' : fseq k x < L + ε := h2
    exact ⟨by linarith, by linarith⟩
  · intro ht
    rw [Metric.tendsto_atTop] at ht
    have hli_le_ls : extLimInf (fun k y => .finite (fseq k y)) x ≤
        extLimSup (fun k y => .finite (fseq k y)) x := by
      refine extSup_le ?_; rintro _ ⟨m, rfl⟩
      refine le_extInf ?_; rintro _ ⟨n, rfl⟩
      exact le_trans (extInf_le (A := Set.range fun k => .finite (fseq (m + k) x)) ⟨n, rfl⟩)
        (le_extSup (A := Set.range fun k => .finite (fseq (n + k) x)) ⟨m, by dsimp only; rw [Nat.add_comm]⟩)
    have hls_le : extLimSup (fun k y => .finite (fseq k y)) x ≤ .finite L := by
      have hall : ∀ ε > 0, extLimSup (fun k y => .finite (fseq k y)) x ≤ .finite (L + ε) := by
        intro ε hε
        obtain ⟨N, hN⟩ := ht ε hε
        refine le_trans (extInf_le ⟨N, rfl⟩) (extSup_le ?_)
        rintro _ ⟨k, rfl⟩
        have hlt := abs_lt.mp (by rw [← Real.dist_eq]; exact hN (N + k) (by omega))
        show fseq (N + k) x ≤ L + ε; linarith
      cases hls : extLimSup (fun k y => .finite (fseq k y)) x with
      | negInf => trivial
      | posInf =>
        have h1 := hall 1 one_pos; rw [hls] at h1; exact False.elim h1
      | finite r =>
        show r ≤ L
        by_contra hgt
        have hε : 0 < (r - L) / 2 := by linarith
        have h1 := hall ((r - L) / 2) hε; rw [hls] at h1
        have h1' : r ≤ L + (r - L) / 2 := h1
        linarith
    have hle_li : .finite L ≤ extLimInf (fun k y => .finite (fseq k y)) x := by
      have hall : ∀ ε > 0, .finite (L - ε) ≤ extLimInf (fun k y => .finite (fseq k y)) x := by
        intro ε hε
        obtain ⟨N, hN⟩ := ht ε hε
        refine le_trans (le_extInf ?_) (le_extSup ⟨N, rfl⟩)
        rintro _ ⟨k, rfl⟩
        have hlt := abs_lt.mp (by rw [← Real.dist_eq]; exact hN (N + k) (by omega))
        show L - ε ≤ fseq (N + k) x; linarith
      cases hli : extLimInf (fun k y => .finite (fseq k y)) x with
      | posInf => trivial
      | negInf =>
        have h1 := hall 1 one_pos; rw [hli] at h1; exact False.elim h1
      | finite r =>
        show L ≤ r
        by_contra hlt
        have hε : 0 < (L - r) / 2 := by linarith
        have h1 := hall ((L - r) / 2) hε; rw [hli] at h1
        have h1' : L - (L - r) / 2 ≤ r := h1
        linarith
    exact ⟨le_antisymm (le_trans hli_le_ls hls_le) hle_li,
      le_antisymm hls_le (le_trans hle_li hli_le_ls)⟩

/-- Auxiliar: si `0 ≤ a k ≤ C` y `C ≤ nnLimInf (fun k => ofReal (C - a k))`, entonces `a k → 0`. -/
lemma tendsto_zero_of_nnLimInf_sub {a : ℕ → ℝ} {C : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ C)
    (hC_nn : 0 ≤ C)
    (hfatou : ofReal C ≤ nnLimInf (fun k => ofReal (C - a k))) :
    Tendsto a atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hC_lt : C < ε
  · refine ⟨0, fun k _ => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn k)]
    exact lt_of_le_of_lt (ha_le k) hC_lt
  · have hce_nn : 0 ≤ C - ε / 2 := by linarith
    have hlt : ofReal (C - ε / 2) < nnLimInf (fun k => ofReal (C - a k)) := by
      refine lt_of_lt_of_le ?_ hfatou
      rw [ofReal_of_nonneg hce_nn, ofReal_of_nonneg hC_nn]
      show C - ε / 2 < C; linarith
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_nnSup hlt
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn k)]
    have hk_lt : ofReal (C - ε / 2) < ofReal (C - a k) :=
      lt_of_lt_of_le hN (nnInf_le ⟨k - N, by
        dsimp only; have hadd : N + (k - N) = k := Nat.add_sub_of_le hk; rw [hadd]⟩)
    rw [ofReal_of_nonneg hce_nn, ofReal_of_nonneg (sub_nonneg.mpr (ha_le k))] at hk_lt
    have hk_lt' : C - ε / 2 < C - a k := hk_lt
    linarith

/-- Auxiliar: si `b k → B` con `b k ≥ 0` y `B ≥ 0`, entonces `nnLimInf (fun k => ofReal (b k)) = ofReal B`. -/
lemma nnLimInf_ofReal_eq_of_tendsto {b : ℕ → ℝ} {B : ℝ}
    (hb : ∀ k, 0 ≤ b k) (hB : 0 ≤ B) (ht : Tendsto b atTop (nhds B)) :
    nnLimInf (fun k => ofReal (b k)) = ofReal B := by
  have hExt := (extLim_iff_tendsto (fseq := fun k (_ : Unit) => b k) (x := ()) (L := B)).mpr ht
  have hEq : (nnLimInf (fun k => ofReal (b k))).toExtReal =
      extLimInf (fun k (_ : Unit) => .finite (b k)) () := by
    unfold nnLimInf extLimInf extSeqSup extSeqInf
    rw [toExtReal_nnSup_range]
    congr 1; ext _
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      dsimp only
      rw [toExtReal_nnInf_range]
      congr 1; ext _
      constructor
      · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩; dsimp only; rw [ofReal_of_nonneg (hb _)]; rfl
      · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩; dsimp only; rw [ofReal_of_nonneg (hb _)]; rfl
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      dsimp only
      rw [toExtReal_nnInf_range]
      congr 1; ext _
      constructor
      · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩; dsimp only; rw [ofReal_of_nonneg (hb _)]; rfl
      · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩; dsimp only; rw [ofReal_of_nonneg (hb _)]; rfl
  rw [hExt.1] at hEq
  cases h : nnLimInf (fun k => ofReal (b k)) with
  | posInf => rw [h] at hEq; exact False.elim (by cases hEq)
  | finite r hr =>
    rw [h] at hEq
    have hrB : r = B := by injection hEq
    rw [ofReal_of_nonneg hB]
    exact ext_finite hrB

/-- `TINT-THM-00031` (`choice-use: none`): Teorema de Convergencia Dominada de Lebesgue
(1908–1910) en un espacio de medida arbitrario (no necesariamente completo). -/
theorem TINT_THM_00031_dominated_convergence {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M)
    (fseq : ℕ → X → TINT_DEF_00015_ExtReal) (f : X → TINT_DEF_00015_ExtReal)
    (g : X → TINT_DEF_00015_NNExtReal)
    (hfseq_m : ∀ k, TINT_DEF_00023_ExtMeasurable M (fseq k))
    (hf_m : TINT_DEF_00023_ExtMeasurable M f)
    (hg_m : TINT_DEF_00023_NNMeasurable M g)
    (hg_int : TINT_DEF_00026_nnIntegral μ g < posInf)
    (hconv : TINT_DEF_00027_AlmostEverywhere μ
      (fun x => extLimInf fseq x = f x ∧ extLimSup fseq x = f x))
    (hdom : ∀ k, TINT_DEF_00027_AlmostEverywhere μ (fun x => extAbs (fseq k x) ≤ g x)) :
    (∀ k, TINT_DEF_00028_L1Integrable μ (fseq k)) ∧
    TINT_DEF_00028_L1Integrable μ f ∧
    Tendsto (fun k => (TINT_DEF_00026_nnIntegral μ
        (fun x => extAbs (TINT_DEF_00028_l1Sub (fseq k) f x))).toReal)
      atTop (nhds 0) ∧
    Tendsto (fun k => TINT_DEF_00028_l1Integral μ (fseq k))
      atTop (nhds (TINT_DEF_00028_l1Integral μ f)) := by
  -- 1. Conjunto nulo canónico sin elección: `N := N₀ ∪ N_∞ ∪ ⋃_k A_k`
  obtain ⟨N₀, hN₀m, hN₀z, hN₀_conv⟩ := hconv
  let N_inf : Set X := { x : X | g x = posInf }
  have hN_inf_m : N_inf ∈ M.sets := by
    have hEq : N_inf = { x : X | extAbs (g x).toExtReal = posInf } := by
      ext x; simp only [N_inf, Set.mem_setOf_eq]
      cases g x with
      | finite r hr =>
        simp only [toExtReal, extAbs_eq_posInf_iff, reduceCtorEq, or_self]
      | posInf =>
        simp only [toExtReal, extAbs_eq_posInf_iff, true_or]
    rw [hEq]; exact infSet_measurable hg_m
  have hN_inf_z : μ N_inf = 0 := by
    obtain ⟨N', hN'm, hN'z, hN'spec⟩ := (TINT_PRO_00032_zero_and_finite_ae μ hg_m).2 hg_int
    have hsub : N_inf ⊆ N' := fun x hx => by
      by_contra hnot
      exact ne_of_lt (hN'spec x hnot) hx
    exact le_antisymm
      (le_trans (TINT_PRO_00026_mono_and_sdiff μ hN_inf_m hN'm hsub).2.1 (le_of_eq hN'z))
      (zero_le _)
  let A_exc : ℕ → Set X := fun k => { x : X | g x < extAbs (fseq k x) }
  have hA_m : ∀ k, A_exc k ∈ M.sets := fun k =>
    nnLt_set_measurable hg_m (TINT_PRO_00030_algebra M (hfseq_m k) (hfseq_m k)).2.2.2.1
  have hA_z : ∀ k, μ (A_exc k) = 0 := by
    intro k
    obtain ⟨Nk, hNkm, hNkz, hNkspec⟩ := hdom k
    have hsub : A_exc k ⊆ Nk := fun x hx => by
      by_contra hnot
      exact not_le_of_gt hx (hNkspec x hnot)
    exact le_antisymm
      (le_trans (TINT_PRO_00026_mono_and_sdiff μ (hA_m k) hNkm hsub).2.1 (le_of_eq hNkz))
      (zero_le _)
  let N : Set X := N₀ ∪ N_inf ∪ ⋃ k, A_exc k
  have hNm : N ∈ M.sets := M.union_mem (M.union_mem hN₀m hN_inf_m) (M.iUnion_mem A_exc hA_m)
  have hNz : μ N = 0 := by
    have hunion_null : ∀ {P Q : Set X}, P ∈ M.sets → Q ∈ M.sets → μ P = 0 → μ Q = 0 → μ (P ∪ Q) = 0 := by
      intro P Q hP hQ hPz hQz
      have hsplit : P ∪ Q = P ∪ (Q \ P) := by ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
      have hdisj : Disjoint P (Q \ P) := by rw [Set.disjoint_left]; intro x hx hq; exact hq.2 hx
      have hqp : μ (Q \ P) = 0 :=
        le_antisymm (hQz ▸ (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hQ hP) hQ Set.sdiff_subset).2.1) (zero_le _)
      rw [hsplit, TINT_PRO_00026_union_disjoint μ hP (M.sdiff_mem hQ hP) hdisj, hPz, hqp, add_zero]
    have hU : μ (⋃ k, A_exc k) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      calc μ (⋃ k, A_exc k)
          ≤ TINT_DEF_00016_extSeries (fun k => μ (A_exc k)) :=
            TINT_PRO_00026_countable_subadditivity μ A_exc hA_m
        _ = TINT_DEF_00016_extSeries (fun _ => 0) := by simp_rw [hA_z]
        _ = 0 := TINT_DEF_00016_extSeries_zero
    exact hunion_null (M.union_mem hN₀m hN_inf_m) (M.iUnion_mem A_exc hA_m)
      (hunion_null hN₀m hN_inf_m hN₀z hN_inf_z) hU
  -- 2. Propiedades fuera de `N`
  have houtside : ∀ x, x ∉ N →
      g x < posInf ∧
      (∀ k, extAbs (fseq k x) ≤ g x) ∧
      (∀ k, ∃ r : ℝ, fseq k x = .finite r) ∧
      (∃ r : ℝ, f x = .finite r) ∧
      extAbs (f x) ≤ g x ∧
      Tendsto (fun k => extToReal (fseq k x)) atTop (nhds (extToReal (f x))) := by
    intro x hxN
    have hx0 : x ∉ N₀ := fun h => hxN (Or.inl (Or.inl h))
    have hxinf : x ∉ N_inf := fun h => hxN (Or.inl (Or.inr h))
    have hxA : ∀ k, x ∉ A_exc k := fun k h => hxN (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩))
    have hg_fin : g x < posInf := ne_posInf_iff_lt_posInf.mp hxinf
    have hdom_x : ∀ k, extAbs (fseq k x) ≤ g x := fun k => not_lt.mp (hxA k)
    have hfseq_fin : ∀ k, ∃ r : ℝ, fseq k x = .finite r := fun k =>
      (extAbs_lt_posInf_iff _).mp (lt_of_le_of_lt (hdom_x k) hg_fin)
    have hconv_x := hN₀_conv x hx0
    obtain ⟨G, hGnn, hGeq⟩ := (lt_posInf_iff_exists_finite (g x)).mp hg_fin
    have hbd_r : ∀ k, |extToReal (fseq k x)| ≤ G := by
      intro k
      obtain ⟨r, hr⟩ := hfseq_fin k
      have h1 := hdom_x k
      rw [hr, hGeq] at h1
      simpa [hr, extToReal, extAbs] using h1
    have hfseq_eq : (fun k => fseq k x) = fun k => .finite (extToReal (fseq k x)) := by
      ext k; obtain ⟨r, hr⟩ := hfseq_fin k; simp [hr, extToReal]
    have hfx_le_G : f x ≤ .finite G := by
      rw [← hconv_x.2]
      refine le_trans (extInf_le ⟨0, rfl⟩) (extSup_le ?_)
      rintro _ ⟨k, rfl⟩
      have heq := congrFun hfseq_eq (0 + k)
      dsimp only at heq ⊢
      rw [heq]
      show extToReal (fseq (0 + k) x) ≤ G
      exact le_trans (le_abs_self _) (hbd_r _)
    have hfx_ge_negG : .finite (-G) ≤ f x := by
      rw [← hconv_x.1]
      refine le_trans (le_extInf ?_) (le_extSup ⟨0, rfl⟩)
      rintro _ ⟨k, rfl⟩
      have heq := congrFun hfseq_eq (0 + k)
      dsimp only at heq ⊢
      rw [heq]
      show -G ≤ extToReal (fseq (0 + k) x)
      exact (abs_le.mp (hbd_r _)).1
    have hf_fin : ∃ r : ℝ, f x = .finite r := by
      cases hfx : f x with
      | negInf => rw [hfx] at hfx_ge_negG; exact False.elim hfx_ge_negG
      | posInf => rw [hfx] at hfx_le_G; exact False.elim hfx_le_G
      | finite r => exact ⟨r, rfl⟩
    obtain ⟨rf, hrf⟩ := hf_fin
    have hrf_abs : |rf| ≤ G := by
      rw [hrf] at hfx_le_G hfx_ge_negG
      exact abs_le.mpr ⟨hfx_ge_negG, hfx_le_G⟩
    have hf_dom : extAbs (f x) ≤ g x := by
      rw [hrf, hGeq]; exact hrf_abs
    have ht_x : Tendsto (fun k => extToReal (fseq k x)) atTop (nhds (extToReal (f x))) := by
      rw [← extLim_iff_tendsto (fseq := fun k y => extToReal (fseq k y)) (x := x)]
      have hli_eq : extLimInf (fun k y => .finite (extToReal (fseq k y))) x = extLimInf fseq x := by
        unfold extLimInf extSeqSup extSeqInf
        congr 1; ext v; simp only [Set.mem_range]
        constructor
        · rintro ⟨m, rfl⟩; refine ⟨m, ?_⟩; congr 1; ext w; simp only [Set.mem_range]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k, (congrFun hfseq_eq (m + k)).symm⟩
          · rintro ⟨k, rfl⟩; exact ⟨k, congrFun hfseq_eq (m + k)⟩
        · rintro ⟨m, rfl⟩; refine ⟨m, ?_⟩; congr 1; ext w; simp only [Set.mem_range]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k, congrFun hfseq_eq (m + k)⟩
          · rintro ⟨k, rfl⟩; exact ⟨k, (congrFun hfseq_eq (m + k)).symm⟩
      have hls_eq : extLimSup (fun k y => .finite (extToReal (fseq k y))) x = extLimSup fseq x := by
        unfold extLimSup extSeqSup extSeqInf
        congr 1; ext v; simp only [Set.mem_range]
        constructor
        · rintro ⟨m, rfl⟩; refine ⟨m, ?_⟩; congr 1; ext w; simp only [Set.mem_range]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k, (congrFun hfseq_eq (m + k)).symm⟩
          · rintro ⟨k, rfl⟩; exact ⟨k, congrFun hfseq_eq (m + k)⟩
        · rintro ⟨m, rfl⟩; refine ⟨m, ?_⟩; congr 1; ext w; simp only [Set.mem_range]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k, congrFun hfseq_eq (m + k)⟩
          · rintro ⟨k, rfl⟩; exact ⟨k, (congrFun hfseq_eq (m + k)).symm⟩
      rw [hli_eq, hls_eq, hconv_x.1, hconv_x.2, hrf]; exact ⟨rfl, rfl⟩
    exact ⟨hg_fin, hdom_x, hfseq_fin, ⟨rf, hrf⟩, hf_dom, ht_x⟩
  -- 3. Integrabilidad de `fseq k` y `f`
  have hfseq_int : ∀ k, TINT_DEF_00028_L1Integrable μ (fseq k) := by
    intro k
    rw [TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨hfseq_m k, ?_⟩
    have hle := (TINT_PRO_00032_ae_invariance μ).1 (hdom k)
    exact lt_of_le_of_lt hle hg_int
  have hf_int : TINT_DEF_00028_L1Integrable μ f := by
    rw [TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨hf_m, ?_⟩
    have hle := (TINT_PRO_00032_ae_invariance μ).1
      ⟨N, hNm, hNz, fun x hx => (houtside x hx).2.2.2.2.1⟩
    exact lt_of_le_of_lt hle hg_int
  -- 4. Funciones truncadas finitas en `A := Nᶜ` y aplicación de Fatou
  let A : Set X := Nᶜ
  have hAm : A ∈ M.sets := M.compl_mem hNm
  let g_r : X → ℝ := fun x => (g x).toReal * TINT_DEF_00024_indicator A x
  let fseq_r : ℕ → X → ℝ := fun k x => extToReal (fseq k x) * TINT_DEF_00024_indicator A x
  let f_r : X → ℝ := fun x => extToReal (f x) * TINT_DEF_00024_indicator A x
  have hg_r_m : TINT_DEF_00023_RealMeasurable M g_r := by
    have htoReal : TINT_DEF_00023_RealMeasurable M (fun x => (g x).toReal) := by
      have hEq : (fun x => (g x).toReal) = fun x => extToReal (g x).toExtReal := by
        ext x; cases g x with
        | finite r hr => rfl
        | posInf => rfl
      rw [hEq]; exact extToReal_measurable hg_m
    exact realMeasurable_mul htoReal (realMeasurable_indicator hAm)
  have hfseq_r_m : ∀ k, TINT_DEF_00023_RealMeasurable M (fseq_r k) := fun k =>
    realMeasurable_mul (extToReal_measurable (hfseq_m k)) (realMeasurable_indicator hAm)
  have hf_r_m : TINT_DEF_00023_RealMeasurable M f_r :=
    realMeasurable_mul (extToReal_measurable hf_m) (realMeasurable_indicator hAm)
  have hg_r_nn : ∀ x, 0 ≤ g_r x := fun x =>
    mul_nonneg (toReal_nonneg (g x)) (indicator_nonneg A x)
  have hdiff_le : ∀ k x, |fseq_r k x - f_r x| ≤ 2 * g_r x := by
    intro k x
    by_cases hx : x ∈ N
    · have hnot : x ∉ A := fun h => h hx
      simp [fseq_r, f_r, g_r, TINT_DEF_00024_indicator, hnot]
    · have hmem : x ∈ A := hx
      have ho := houtside x hx
      obtain ⟨G, hGnn, hGeq⟩ := (lt_posInf_iff_exists_finite (g x)).mp ho.1
      obtain ⟨rk, hrk⟩ := ho.2.2.1 k
      obtain ⟨rf, hrf⟩ := ho.2.2.2.1
      have h1 : |rk| ≤ G := by
        have := ho.2.1 k; rw [hrk, hGeq] at this; exact this
      have h2 : |rf| ≤ G := by
        have := ho.2.2.2.2.1; rw [hrf, hGeq] at this; exact this
      have hgr : g_r x = G := by simp [g_r, hGeq, TINT_DEF_00024_indicator, hmem]
      have hfk : fseq_r k x = rk := by simp [fseq_r, hrk, extToReal, TINT_DEF_00024_indicator, hmem]
      have hfr : f_r x = rf := by simp [f_r, hrf, extToReal, TINT_DEF_00024_indicator, hmem]
      rw [hgr, hfk, hfr]
      calc |rk - rf| = |rk + -rf| := by rw [sub_eq_add_neg]
        _ ≤ |rk| + |-rf| := abs_add_le _ _
        _ = |rk| + |rf| := by rw [abs_neg]
        _ ≤ 2 * G := by linarith
  let h_r : ℕ → X → ℝ := fun k x => 2 * g_r x - |fseq_r k x - f_r x|
  have hh_nn : ∀ k x, 0 ≤ h_r k x := fun k x => sub_nonneg.mpr (hdiff_le k x)
  have hh_m : ∀ k, TINT_DEF_00023_NNMeasurable M (fun x => ofReal (h_r k x)) := by
    intro k
    have hrm : TINT_DEF_00023_RealMeasurable M (h_r k) := by
      have hd := realMeasurable_sub (hfseq_r_m k) hf_r_m
      have habs_r : TINT_DEF_00023_RealMeasurable M (fun x => |fseq_r k x - f_r x|) := by
        have hEq : (fun x => TINT_DEF_00015_ExtReal.finite |fseq_r k x - f_r x|) =
            fun x => (extAbs (.finite (fseq_r k x - f_r x))).toExtReal := by
          ext x; rfl
        change TINT_DEF_00023_ExtMeasurable M _
        rw [hEq]; exact (TINT_PRO_00030_algebra M hd hd).2.2.2.1
      exact realMeasurable_sub (realMeasurable_smul hg_r_m 2) habs_r
    have hEq : (fun x => (ofReal (h_r k x)).toExtReal) = fun x => .finite (h_r k x) := by
      ext x; rw [ofReal_of_nonneg (hh_nn k x)]; rfl
    change TINT_DEF_00023_ExtMeasurable M _
    rw [hEq]; exact hrm
  -- Límite puntual de `h_r k x` es `2 * g_r x` en todo `X`
  have hlim_h : ∀ x, nnLimInf (fun k => ofReal (h_r k x)) = ofReal (2 * g_r x) := by
    intro x
    refine nnLimInf_ofReal_eq_of_tendsto (fun k => hh_nn k x) (by linarith [hg_r_nn x]) ?_
    by_cases hx : x ∈ N
    · have hnot : x ∉ A := fun h => h hx
      have h0 : ∀ k, h_r k x = 0 := fun k => by simp [h_r, fseq_r, f_r, g_r, TINT_DEF_00024_indicator, hnot]
      have hg0 : 2 * g_r x = 0 := by simp [g_r, TINT_DEF_00024_indicator, hnot]
      simp_rw [h0, hg0]; exact tendsto_const_nhds
    · have hmem : x ∈ A := hx
      have ht := (houtside x hx).2.2.2.2.2
      have hEq_k : (fun k => h_r k x) = fun k => 2 * g_r x - |extToReal (fseq k x) - extToReal (f x)| := by
        ext k; simp [h_r, fseq_r, f_r, TINT_DEF_00024_indicator, hmem]
      rw [hEq_k]
      have hsub : Tendsto (fun k => extToReal (fseq k x) - extToReal (f x)) atTop (nhds 0) := by
        simpa using ht.sub (tendsto_const_nhds (x := extToReal (f x)))
      have habs : Tendsto (fun k => |extToReal (fseq k x) - extToReal (f x)|) atTop (nhds 0) := by
        simpa using hsub.abs
      simpa using (tendsto_const_nhds (x := 2 * g_r x)).sub habs
  -- `ofReal (2 * g_r x) = ofReal 2 * g x` `μ`-c.t.p., e igualdad de integrales
  have h2g_ae : TINT_DEF_00027_AlmostEverywhere μ (fun x => ofReal (2 * g_r x) = ofReal 2 * g x) := by
    refine ⟨N, hNm, hNz, fun x hx => ?_⟩
    have hmem : x ∈ A := hx
    obtain ⟨G, hGnn, hGeq⟩ := (lt_posInf_iff_exists_finite (g x)).mp (houtside x hx).1
    have hgr : g_r x = G := by simp [g_r, hGeq, TINT_DEF_00024_indicator, hmem]
    dsimp only
    rw [hgr, hGeq, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by norm_num), finite_mul_finite]
  have h2g_m : TINT_DEF_00023_NNMeasurable M (fun x => ofReal (2 * g_r x)) := by
    have hEq : (fun x => (ofReal (2 * g_r x)).toExtReal) = fun x => .finite (2 * g_r x) := by
      ext x; rw [ofReal_of_nonneg (by linarith [hg_r_nn x])]; rfl
    change TINT_DEF_00023_ExtMeasurable M _
    rw [hEq]; exact realMeasurable_smul hg_r_m 2
  have h2g_int : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (2 * g_r x)) =
      ofReal 2 * TINT_DEF_00026_nnIntegral μ g := by
    rw [(TINT_PRO_00032_ae_invariance μ).2 h2g_ae,
      (TINT_PRO_00032_mono_homog_null μ g g).2.2.1 2 (by norm_num)]
  have h2g_fin : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (2 * g_r x)) < posInf := by
    rw [h2g_int]; exact mul_lt_posInf (ofReal_lt_posInf 2) hg_int
  let C : ℝ := (TINT_DEF_00026_nnIntegral μ (fun x => ofReal (2 * g_r x))).toReal
  have hC_nn : 0 ≤ C := toReal_nonneg _
  have hC_eq : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (2 * g_r x)) = ofReal C := by
    obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp h2g_fin
    dsimp only [C]; rw [hreq]; exact (ofReal_of_nonneg hr).symm
  -- `|fseq_r k x - f_r x| = extAbs (l1Sub (fseq k) f x)` `μ`-c.t.p.
  let a : ℕ → ℝ := fun k =>
    (TINT_DEF_00026_nnIntegral μ (fun x => extAbs (TINT_DEF_00028_l1Sub (fseq k) f x))).toReal
  have ha_nn : ∀ k, 0 ≤ a k := fun k => toReal_nonneg _
  have hdiff_ae : ∀ k, TINT_DEF_00027_AlmostEverywhere μ
      (fun x => ofReal |fseq_r k x - f_r x| = extAbs (TINT_DEF_00028_l1Sub (fseq k) f x)) := by
    intro k
    refine ⟨N, hNm, hNz, fun x hx => ?_⟩
    have hmem : x ∈ A := hx
    obtain ⟨rk, hrk⟩ := (houtside x hx).2.2.1 k
    obtain ⟨rf, hrf⟩ := (houtside x hx).2.2.2.1
    have hfk : fseq_r k x = rk := by simp [fseq_r, hrk, extToReal, TINT_DEF_00024_indicator, hmem]
    have hfr : f_r x = rf := by simp [f_r, hrf, extToReal, TINT_DEF_00024_indicator, hmem]
    dsimp only
    rw [hfk, hfr]
    unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add
    dsimp only
    rw [hrk, hrf]
    change ofReal |rk - rf| = extAbs (.finite (rk + -rf))
    rw [← sub_eq_add_neg, extAbs_finite]
  have habs_diff_m : ∀ k, TINT_DEF_00023_NNMeasurable M (fun x => ofReal |fseq_r k x - f_r x|) := by
    intro k
    have hd := realMeasurable_sub (hfseq_r_m k) hf_r_m
    have hEq : (fun x => (ofReal |fseq_r k x - f_r x|).toExtReal) =
        fun x => (extAbs (.finite (fseq_r k x - f_r x))).toExtReal := by
      ext x; rw [ofReal_of_nonneg (abs_nonneg _)]; rfl
    change TINT_DEF_00023_ExtMeasurable M _
    rw [hEq]; exact (TINT_PRO_00030_algebra M hd hd).2.2.2.1
  have hsum_hk_ak : ∀ k,
      TINT_DEF_00026_nnIntegral μ (fun x => ofReal (h_r k x)) +
      TINT_DEF_00026_nnIntegral μ (fun x => extAbs (TINT_DEF_00028_l1Sub (fseq k) f x)) =
      ofReal C := by
    intro k
    have hEq_pt : (fun x => ofReal (h_r k x) + ofReal |fseq_r k x - f_r x|) =
        fun x => ofReal (2 * g_r x) := by
      ext x
      rw [ofReal_of_nonneg (hh_nn k x), ofReal_of_nonneg (abs_nonneg _), finite_add_finite,
        ofReal_of_nonneg (by linarith [hg_r_nn x])]
      exact ext_finite (by dsimp [h_r]; ring)
    have h1 := (TINT_COR_00007_add_and_linear μ (hh_m k) (habs_diff_m k)).1
    rw [hEq_pt, hC_eq] at h1
    have h2 := (TINT_PRO_00032_ae_invariance μ).2 (hdiff_ae k)
    rw [h2] at h1
    exact h1.symm
  have ha_le : ∀ k, a k ≤ C := by
    intro k
    have hle : TINT_DEF_00026_nnIntegral μ (fun x => extAbs (TINT_DEF_00028_l1Sub (fseq k) f x)) ≤ ofReal C := by
      rw [← hsum_hk_ak k]
      exact le_trans (le_of_eq (zero_add _).symm) (add_le_add' (zero_le _) (le_refl _))
    have h := toReal_le_toReal (ofReal_lt_posInf C) hle
    rwa [toReal_ofReal_of_nonneg hC_nn] at h
  have hhk_eq : ∀ k, TINT_DEF_00026_nnIntegral μ (fun x => ofReal (h_r k x)) = ofReal (C - a k) := by
    intro k
    have hsum := hsum_hk_ak k
    have hhk_fin : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (h_r k x)) < posInf :=
      lt_of_le_of_lt (by rw [← hsum]; exact le_trans (le_of_eq (add_zero _).symm) (add_le_add' (le_refl _) (zero_le _)))
        (ofReal_lt_posInf C)
    have hak_fin : TINT_DEF_00026_nnIntegral μ (fun x => extAbs (TINT_DEF_00028_l1Sub (fseq k) f x)) < posInf :=
      lt_of_le_of_lt (by rw [← hsum]; exact le_trans (le_of_eq (zero_add _).symm) (add_le_add' (zero_le _) (le_refl _)))
        (ofReal_lt_posInf C)
    obtain ⟨rh, hrh, hrheq⟩ := (lt_posInf_iff_exists_finite _).mp hhk_fin
    have hreal := congrArg toReal hsum
    rw [toReal_add hhk_fin hak_fin, toReal_ofReal_of_nonneg hC_nn, hrheq] at hreal
    have hrh_eq : rh = C - a k := by
      change rh + a k = C at hreal; linarith
    rw [hrheq, ofReal_of_nonneg (sub_nonneg.mpr (ha_le k))]
    exact ext_finite hrh_eq
  -- Fatou en `h_r`
  have hfatou : ofReal C ≤ nnLimInf (fun k => ofReal (C - a k)) := by
    have hf_raw := (TINT_THM_00030_fatou μ (fun k x => ofReal (h_r k x)) hh_m).2
    simp_rw [hlim_h, hhk_eq] at hf_raw
    rwa [hC_eq] at hf_raw
  have hL1_conv : Tendsto a atTop (nhds 0) :=
    tendsto_zero_of_nnLimInf_sub ha_nn ha_le hC_nn hfatou
  -- 5. Convergencia de las integrales `∫ f_k dμ → ∫ f dμ`
  have hint_conv : Tendsto (fun k => TINT_DEF_00028_l1Integral μ (fseq k))
      atTop (nhds (TINT_DEF_00028_l1Integral μ f)) := by
    rw [Metric.tendsto_atTop] at hL1_conv ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hL1_conv ε hε
    refine ⟨N₁, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hlin := TINT_PRO_00033_linearity μ (hfseq_int k) hf_int 1 (-1)
    have hsub_eq : TINT_DEF_00028_l1Sub (fseq k) f =
        TINT_DEF_00028_l1Add (fun x => extSmul 1 (fseq k x)) (fun x => extSmul (-1) (f x)) := by
      ext x
      have h1 : extSmul 1 (fseq k x) = fseq k x := by
        cases fseq k x with
        | negInf => dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
        | posInf => dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
        | finite r => dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
      have hm1 : extSmul (-1) (f x) = -f x := by
        cases f x with
        | negInf =>
          dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
          rw [if_neg (by norm_num), if_pos (by norm_num)]; rfl
        | posInf =>
          dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
          rw [if_neg (by norm_num), if_pos (by norm_num)]; rfl
        | finite r =>
          change TINT_DEF_00015_ExtReal.finite ((-1) * r) = .finite (-r)
          ring_nf
      unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add
      dsimp only
      rw [h1, hm1]
    have hdiff_val : TINT_DEF_00028_l1Integral μ (fseq k) - TINT_DEF_00028_l1Integral μ f =
        TINT_DEF_00028_l1Integral μ (TINT_DEF_00028_l1Sub (fseq k) f) := by
      rw [hsub_eq, hlin.2]; ring
    have htri := (TINT_PRO_00033_mono_and_triangle μ (hsub_eq ▸ hlin.1) (hsub_eq ▸ hlin.1)).2
    have hak_lt := hN₁ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn k)] at hak_lt
    rw [hdiff_val]
    exact lt_of_le_of_lt htri hak_lt
  exact ⟨hfseq_int, hf_int, hL1_conv, hint_conv⟩

/-- `TINT-THM-00031` (Versión para funciones reales `f_k, f : X → ℝ`). -/
theorem TINT_THM_00031_dominated_convergence_real {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M)
    (fseq : ℕ → X → ℝ) (f : X → ℝ) (g : X → TINT_DEF_00015_NNExtReal)
    (hfseq_m : ∀ k, TINT_DEF_00023_RealMeasurable M (fseq k))
    (hf_m : TINT_DEF_00023_RealMeasurable M f)
    (hg_m : TINT_DEF_00023_NNMeasurable M g)
    (hg_int : TINT_DEF_00026_nnIntegral μ g < posInf)
    (hconv : TINT_DEF_00027_AlmostEverywhere μ (fun x => Tendsto (fun k => fseq k x) atTop (nhds (f x))))
    (hdom : ∀ k, TINT_DEF_00027_AlmostEverywhere μ (fun x => ofReal |fseq k x| ≤ g x)) :
    (∀ k, L1IntegrableR μ (fseq k)) ∧
    L1IntegrableR μ f ∧
    Tendsto (fun k => (TINT_DEF_00026_nnIntegral μ (fun x => ofReal |fseq k x - f x|)).toReal)
      atTop (nhds 0) ∧
    Tendsto (fun k => l1IntegralR μ (fseq k)) atTop (nhds (l1IntegralR μ f)) := by
  have hconv_ext : TINT_DEF_00027_AlmostEverywhere μ
      (fun x => extLimInf (fun k => ofRealFun (fseq k)) x = ofRealFun f x ∧
        extLimSup (fun k => ofRealFun (fseq k)) x = ofRealFun f x) :=
    ae_mono hconv fun x hx => (extLim_iff_tendsto (fseq := fseq) (x := x) (L := f x)).mpr hx
  have hdom_ext : ∀ k, TINT_DEF_00027_AlmostEverywhere μ
      (fun x => extAbs (ofRealFun (fseq k) x) ≤ g x) := fun k =>
    ae_mono (hdom k) fun x hx => by rwa [ofRealFun, extAbs_finite]
  have hres := TINT_THM_00031_dominated_convergence μ
    (fun k => ofRealFun (fseq k)) (ofRealFun f) g hfseq_m hf_m hg_m hg_int hconv_ext hdom_ext
  refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
  have hEq : (fun k => (TINT_DEF_00026_nnIntegral μ (fun x => ofReal |fseq k x - f x|)).toReal) =
      fun k => (TINT_DEF_00026_nnIntegral μ
        (fun x => extAbs (TINT_DEF_00028_l1Sub (ofRealFun (fseq k)) (ofRealFun f) x))).toReal := by
    ext k; congr 2; ext x
    rw [l1Sub_ofRealFun, ofRealFun, extAbs_finite]
  rw [hEq]; exact hres.2.2.1

/-! ### `TINT-COR-00008` (§6.5.4, `choice-use: none`): Convergencia acotada, continuidad y derivación secuenciales -/

/-- `TINT-COR-00008` (Parte 1 — Teorema de convergencia acotada, Lebesgue 1902). -/
theorem TINT_COR_00008_bounded_convergence {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (hfin : TINT_DEF_00020_IsFinite μ)
    (fseq : ℕ → X → TINT_DEF_00015_ExtReal) (f : X → TINT_DEF_00015_ExtReal)
    {C : ℝ} (hC : 0 ≤ C)
    (hfseq_m : ∀ k, TINT_DEF_00023_ExtMeasurable M (fseq k))
    (hf_m : TINT_DEF_00023_ExtMeasurable M f)
    (hconv : TINT_DEF_00027_AlmostEverywhere μ
      (fun x => extLimInf fseq x = f x ∧ extLimSup fseq x = f x))
    (hbdd : ∀ k, TINT_DEF_00027_AlmostEverywhere μ (fun x => extAbs (fseq k x) ≤ ofReal C)) :
    (∀ k, TINT_DEF_00028_L1Integrable μ (fseq k)) ∧
    TINT_DEF_00028_L1Integrable μ f ∧
    Tendsto (fun k => (TINT_DEF_00026_nnIntegral μ
        (fun x => extAbs (TINT_DEF_00028_l1Sub (fseq k) f x))).toReal)
      atTop (nhds 0) ∧
    Tendsto (fun k => TINT_DEF_00028_l1Integral μ (fseq k))
      atTop (nhds (TINT_DEF_00028_l1Integral μ f)) := by
  let g : X → TINT_DEF_00015_NNExtReal := fun _ => ofReal C
  have hg_m : TINT_DEF_00023_NNMeasurable M g := extMeasurable_const M (ofReal C).toExtReal
  have hg_eq : g = fun x => ofReal C * TINT_DEF_00024_nnIndicator Set.univ x := by
    ext x; simp [g, TINT_DEF_00024_nnIndicator]
  have hg_int : TINT_DEF_00026_nnIntegral μ g < posInf := by
    rw [hg_eq, nnIntegral_smul_indicator μ hC M.univ_mem]
    exact mul_lt_posInf (ofReal_lt_posInf C) hfin
  exact TINT_THM_00031_dominated_convergence μ fseq f g hfseq_m hf_m hg_m hg_int hconv hbdd

/-- `TINT-COR-00008` (Parte 2 — Continuidad secuencial bajo el signo integral). -/
theorem TINT_COR_00008_continuity_under_integral {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {I : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (F : ℝ → X → ℝ) (g : X → TINT_DEF_00015_NNExtReal)
    (hF_m : ∀ t ∈ I, TINT_DEF_00023_RealMeasurable M (F t))
    (hg_m : TINT_DEF_00023_NNMeasurable M g)
    (hg_int : TINT_DEF_00026_nnIntegral μ g < posInf)
    (hcont : TINT_DEF_00027_AlmostEverywhere μ (fun x => ContinuousWithinAt (fun t => F t x) I t₀))
    (hdom : ∀ t ∈ I, TINT_DEF_00027_AlmostEverywhere μ (fun x => ofReal |F t x| ≤ g x)) :
    (∀ t ∈ I, L1IntegrableR μ (F t)) ∧
    ∀ t : ℕ → ℝ, (∀ k, t k ∈ I) → Tendsto t atTop (nhds t₀) →
      Tendsto (fun k => l1IntegralR μ (F (t k))) atTop (nhds (l1IntegralR μ (F t₀))) := by
  have hint : ∀ t ∈ I, L1IntegrableR μ (F t) := by
    intro t ht
    rw [L1IntegrableR, TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨hF_m t ht, ?_⟩
    have hEq : (fun x => extAbs (ofRealFun (F t) x)) = fun x => ofReal |F t x| :=
      funext fun x => extAbs_finite (F t x)
    rw [hEq]
    have hle := (TINT_PRO_00032_ae_invariance μ).1 (hdom t ht)
    exact lt_of_le_of_lt hle hg_int
  refine ⟨hint, fun t htI ht_lim => ?_⟩
  have hconv_ae : TINT_DEF_00027_AlmostEverywhere μ
      (fun x => Tendsto (fun k => F (t k) x) atTop (nhds (F t₀ x))) := by
    refine ae_mono hcont fun x hx => ?_
    have ht_w : Tendsto t atTop (nhdsWithin t₀ I) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_lim (Eventually.of_forall htI)
    exact hx.tendsto.comp ht_w
  exact (TINT_THM_00031_dominated_convergence_real μ
    (fun k => F (t k)) (F t₀) g
    (fun k => hF_m (t k) (htI k)) (hF_m t₀ ht₀) hg_m hg_int
    hconv_ae (fun k => hdom (t k) (htI k))).2.2.2

/-- `TINT-COR-00008` (Parte 3 — Derivación secuencial bajo el signo integral / regla de Leibniz). -/
theorem TINT_COR_00008_leibniz_diff_under_integral {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {I : Set ℝ} (hI_conv : Convex ℝ I)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) (ht₀₁ : t₁ ≠ t₀)
    (F dF : ℝ → X → ℝ) (g : X → TINT_DEF_00015_NNExtReal)
    (hF_int : ∀ t ∈ I, L1IntegrableR μ (F t))
    (hg_m : TINT_DEF_00023_NNMeasurable M g)
    (hg_int : TINT_DEF_00026_nnIntegral μ g < posInf)
    {N : Set X} (hNm : N ∈ M.sets) (hNz : μ N = 0)
    (hderiv : ∀ x, x ∉ N → ∀ t ∈ I, HasDerivWithinAt (fun s => F s x) (dF t x) I t)
    (hdom : ∀ x, x ∉ N → ∀ t ∈ I, ofReal |dF t x| ≤ g x) :
    let D₀ : X → ℝ := fun x => dF t₀ x * TINT_DEF_00024_indicator Nᶜ x
    TINT_DEF_00023_RealMeasurable M D₀ ∧
    L1IntegrableR μ D₀ ∧
    ∀ t : ℕ → ℝ, (∀ k, t k ∈ I ∧ t k ≠ t₀) → Tendsto t atTop (nhds t₀) →
      Tendsto (fun k => (l1IntegralR μ (F (t k)) - l1IntegralR μ (F t₀)) / (t k - t₀))
        atTop (nhds (l1IntegralR μ D₀)) := by
  intro D₀
  have hNcm : Nᶜ ∈ M.sets := M.compl_mem hNm
  -- Sucesión explícita `s_k := t₀ + (t₁ - t₀)/(k+1) ∈ I \ {t₀}` para medibilidad de `D₀`
  let s : ℕ → ℝ := fun k => t₀ + (t₁ - t₀) / ((k : ℝ) + 1)
  have hs_mem : ∀ k, s k ∈ I ∧ s k ≠ t₀ := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlam0 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    have hlam1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (le_of_lt hk_pos)
    have hcomb : s k = (1 - 1 / ((k : ℝ) + 1)) • t₀ + (1 / ((k : ℝ) + 1)) • t₁ := by
      dsimp only [s]; simp only [smul_eq_mul]; ring
    refine ⟨hcomb ▸ hI_conv ht₀ ht₁ (by linarith) hlam0 (by ring), ?_⟩
    dsimp only [s]
    intro heq
    have h0 : (t₁ - t₀) / ((k : ℝ) + 1) = 0 := by linarith
    have h1 : t₁ - t₀ = 0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hk_pos)
    exact ht₀₁ (sub_eq_zero.mp h1)
  have hs_lim : Tendsto s atTop (nhds t₀) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul : Tendsto (fun k : ℕ => (t₁ - t₀) * (1 / ((k : ℝ) + 1))) atTop (nhds ((t₁ - t₀) * 0)) :=
      tendsto_const_nhds.mul hinv
    rw [mul_zero] at hmul
    have hadd := tendsto_const_nhds (x := t₀).add hmul
    rw [add_zero] at hadd
    refine hadd.congr fun k => ?_; dsimp [s]; ring
  let qseq : ℕ → X → ℝ := fun k x =>
    ((F (s k) x - F t₀ x) / (s k - t₀)) * TINT_DEF_00024_indicator Nᶜ x
  have hqseq_m : ∀ k, TINT_DEF_00023_RealMeasurable M (qseq k) := fun k =>
    realMeasurable_mul
      (realMeasurable_smul (realMeasurable_sub (hF_int (s k) (hs_mem k).1).1 (hF_int t₀ ht₀).1) (1 / (s k - t₀))
        |> fun h => by
          have hEq : (fun x => (1 / (s k - t₀)) * (F (s k) x - F t₀ x)) =
              fun x => (F (s k) x - F t₀ x) / (s k - t₀) := funext fun x => by ring
          rwa [hEq] at h)
      (realMeasurable_indicator hNcm)
  have hqseq_lim : ∀ x, Tendsto (fun k => qseq k x) atTop (nhds (D₀ x)) := by
    intro x
    by_cases hx : x ∈ N
    · have hnot : x ∉ Nᶜ := fun h => h hx
      have h0 : ∀ k, qseq k x = 0 := fun k => by simp [qseq, TINT_DEF_00024_indicator, hnot]
      have hD0 : D₀ x = 0 := by simp [D₀, TINT_DEF_00024_indicator, hnot]
      simp_rw [h0, hD0]; exact tendsto_const_nhds
    · have hmem : x ∈ Nᶜ := hx
      have hder := (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv x hx t₀ ht₀))
      have hs_w : Tendsto s atTop (nhdsWithin t₀ (I \ {t₀})) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
          (Eventually.of_forall fun k => ⟨(hs_mem k).1, (hs_mem k).2⟩)
      have ht := hder.comp hs_w
      refine (ht.congr fun k => ?_).trans (by simp [D₀, TINT_DEF_00024_indicator, hmem])
      simp [qseq, slope_def_field, TINT_DEF_00024_indicator, hmem]
  have hD₀_m : TINT_DEF_00023_RealMeasurable M D₀ :=
    realMeasurable_of_tendsto qseq D₀ hqseq_m hqseq_lim
  -- Cota por Lagrange (MVT) para cualquier `u ∈ I \ {t₀}`
  have hmvt_bound : ∀ u ∈ I, u ≠ t₀ → ∀ x,
      ofReal |((F u x - F t₀ x) / (u - t₀)) * TINT_DEF_00024_indicator Nᶜ x| ≤ g x := by
    intro u hu hne x
    by_cases hx : x ∈ N
    · have hnot : x ∉ Nᶜ := fun h => h hx
      simp only [TINT_DEF_00024_indicator, if_neg hnot, mul_zero, abs_zero]
      rw [ofReal_of_nonneg (le_refl 0)]; exact zero_le _
    · have hmem : x ∈ Nᶜ := hx
      simp only [TINT_DEF_00024_indicator, if_pos hmem, mul_one]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : Set.Icc u t₀ ⊆ I := hI_conv.ordConnected.out hu ht₀
        have hcont_on : ContinuousOn (fun r => F r x) (Set.Icc u t₀) := fun r hr =>
          (hderiv x hx r (hsub hr)).continuousWithinAt.mono hsub
        have hder_on : ∀ r ∈ Set.Ioo u t₀, HasDerivAt (fun r => F r x) (dF r x) r := by
          intro r hr
          have hnhds : I ∈ nhds r := mem_of_superset (Ioo_mem_nhds hr.1 hr.2) (Set.Ioo_subset_Icc_self.trans hsub)
          exact (hderiv x hx r (hsub (Set.Ioo_subset_Icc_self hr))).hasDerivAt hnhds
        obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun r => F r x) (fun r => dF r x) hlt hcont_on hder_on
        have hquot : (F u x - F t₀ x) / (u - t₀) = dF ξ x := by
          have h1 : (F u x - F t₀ x) / (u - t₀) = (F t₀ x - F u x) / (t₀ - u) := by
            have hne1 : u - t₀ ≠ 0 := sub_ne_zero.mpr hne
            have hne2 : t₀ - u ≠ 0 := sub_ne_zero.mpr hne.symm
            field_simp; ring
          rw [h1, ← hξ_eq]
        rw [hquot]
        exact hdom x hx ξ (hsub (Set.Ioo_subset_Icc_self hξ_oo))
      · have hsub : Set.Icc t₀ u ⊆ I := hI_conv.ordConnected.out ht₀ hu
        have hcont_on : ContinuousOn (fun r => F r x) (Set.Icc t₀ u) := fun r hr =>
          (hderiv x hx r (hsub hr)).continuousWithinAt.mono hsub
        have hder_on : ∀ r ∈ Set.Ioo t₀ u, HasDerivAt (fun r => F r x) (dF r x) r := by
          intro r hr
          have hnhds : I ∈ nhds r := mem_of_superset (Ioo_mem_nhds hr.1 hr.2) (Set.Ioo_subset_Icc_self.trans hsub)
          exact (hderiv x hx r (hsub (Set.Ioo_subset_Icc_self hr))).hasDerivAt hnhds
        obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun r => F r x) (fun r => dF r x) hgt hcont_on hder_on
        rw [← hξ_eq]
        exact hdom x hx ξ (hsub (Set.Ioo_subset_Icc_self hξ_oo))
  -- `D₀ ∈ ℒ¹(μ)` vía `qseq` y DCT
  have hD₀_int : L1IntegrableR μ D₀ :=
    (TINT_THM_00031_dominated_convergence_real μ qseq D₀ g hqseq_m hD₀_m hg_m hg_int
      (ae_of_all μ hqseq_lim) (fun k => ae_of_all μ (hmvt_bound (s k) (hs_mem k).1 (hs_mem k).2))).2.1
  refine ⟨hD₀_m, hD₀_int, fun t ht ht_lim => ?_⟩
  let hseq : ℕ → X → ℝ := fun k x =>
    ((F (t k) x - F t₀ x) / (t k - t₀)) * TINT_DEF_00024_indicator Nᶜ x
  have hhseq_m : ∀ k, TINT_DEF_00023_RealMeasurable M (hseq k) := fun k =>
    realMeasurable_mul
      (realMeasurable_smul (realMeasurable_sub (hF_int (t k) (ht k).1).1 (hF_int t₀ ht₀).1) (1 / (t k - t₀))
        |> fun h => by
          have hEq : (fun x => (1 / (t k - t₀)) * (F (t k) x - F t₀ x)) =
              fun x => (F (t k) x - F t₀ x) / (t k - t₀) := funext fun x => by ring
          rwa [hEq] at h)
      (realMeasurable_indicator hNcm)
  have hhseq_lim : ∀ x, Tendsto (fun k => hseq k x) atTop (nhds (D₀ x)) := by
    intro x
    by_cases hx : x ∈ N
    · have hnot : x ∉ Nᶜ := fun h => h hx
      have h0 : ∀ k, hseq k x = 0 := fun k => by simp [hseq, TINT_DEF_00024_indicator, hnot]
      have hD0 : D₀ x = 0 := by simp [D₀, TINT_DEF_00024_indicator, hnot]
      simp_rw [h0, hD0]; exact tendsto_const_nhds
    · have hmem : x ∈ Nᶜ := hx
      have hder := (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv x hx t₀ ht₀))
      have ht_w : Tendsto t atTop (nhdsWithin t₀ (I \ {t₀})) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_lim
          (Eventually.of_forall fun k => ⟨(ht k).1, (ht k).2⟩)
      have hlim := hder.comp ht_w
      refine (hlim.congr fun k => ?_).trans (by simp [D₀, TINT_DEF_00024_indicator, hmem])
      simp [hseq, slope_def_field, TINT_DEF_00024_indicator, hmem]
  have hdct := (TINT_THM_00031_dominated_convergence_real μ hseq D₀ g hhseq_m hD₀_m hg_m hg_int
    (ae_of_all μ hhseq_lim) (fun k => ae_of_all μ (hmvt_bound (t k) (ht k).1 (ht k).2))).2.2.2
  have hval : ∀ k, l1IntegralR μ (hseq k) =
      (l1IntegralR μ (F (t k)) - l1IntegralR μ (F t₀)) / (t k - t₀) := by
    intro k
    have hlin := TINT_PRO_00033_linearity μ (hF_int (t k) (ht k).1) (hF_int t₀ ht₀)
      (1 / (t k - t₀)) (-(1 / (t k - t₀)))
    have hae : TINT_DEF_00027_AlmostEverywhere μ (fun x =>
        ofRealFun (hseq k) x =
          TINT_DEF_00028_l1Add (fun y => extSmul (1 / (t k - t₀)) (ofRealFun (F (t k)) y))
            (fun y => extSmul (-(1 / (t k - t₀))) (ofRealFun (F t₀) y)) x) := by
      refine ⟨N, hNm, hNz, fun x hx => ?_⟩
      have hmem : x ∈ Nᶜ := hx
      unfold ofRealFun TINT_DEF_00028_l1Add extSmul
      change TINT_DEF_00015_ExtReal.finite (hseq k x) =
        .finite ((1 / (t k - t₀)) * F (t k) x + (-(1 / (t k - t₀))) * F t₀ x)
      congr 1; simp only [hseq, TINT_DEF_00024_indicator, if_pos hmem, mul_one]; ring
    have heq := (TINT_PRO_00033_ae_invariance μ hlin.1 (hhseq_m k) hae).2
    change TINT_DEF_00028_l1Integral μ (fun x => TINT_DEF_00015_ExtReal.finite (hseq k x)) = _
    rw [heq, hlin.2]
    unfold l1IntegralR; ring
  simpa only [hval] using hdct

/-! ### `TINT-CEX-00015` (§6.5.5, `choice-use: AC_omega`): Indispensabilidad de la dominante integrable -/

/-- Auxiliar: si `a m = 0` para todo `m ≠ m₀`, entonces `extSeries a = a m₀`. -/
lemma extSeries_eq_single {a : ℕ → TINT_DEF_00015_NNExtReal} {m₀ : ℕ}
    (hzero : ∀ m, m ≠ m₀ → a m = 0) :
    TINT_DEF_00016_extSeries a = a m₀ := by
  refine le_antisymm (nnSup_le ?_) (TINT_DEF_00016_term_le_extSeries a m₀)
  rintro _ ⟨n, rfl⟩
  unfold TINT_DEF_00016_partialSum
  by_cases hn : m₀ < n + 1
  · rw [Finset.sum_eq_single m₀ (fun m _ hm => hzero m hm) (fun h => absurd (Finset.mem_range.mpr hn) h)]
  · rw [Finset.sum_eq_zero (fun m hm => hzero m (by rw [Finset.mem_range] at hm; omega))]
    exact zero_le _

/-- Divergencia de la serie armónica `∑_{m=0}^∞ 1/(m+1) = +∞` en `NNExtReal` (Oresme, `choice-use: none`). -/
lemma harmonic_extSeries_eq_posInf :
    TINT_DEF_00016_extSeries (fun m : ℕ => ofReal (1 / ((m : ℝ) + 1))) = posInf := by
  have horesme : ∀ n : ℕ,
      (1 : ℝ) + (n : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ n), (1 : ℝ) / ((m : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.range (2 ^ (n + 1)) =
          Finset.range (2 ^ n) ∪ Finset.Ico (2 ^ n) (2 ^ (n + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have hle : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
        omega
      have hdisj : Disjoint (Finset.range (2 ^ n)) (Finset.Ico (2 ^ n) (2 ^ (n + 1))) := by
        rw [Finset.disjoint_left]
        intro k h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail : (1 : ℝ) / 2 ≤ ∑ m ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), (1 : ℝ) / ((m : ℝ) + 1) := by
        have hterm : ∀ m ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ),
            (1 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / ((m : ℝ) + 1) := by
          intro m hm
          rw [Finset.mem_Ico] at hm
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast (by omega : m + 1 ≤ 2 ^ (n + 1))
        calc (1 : ℝ) / 2
            = ((2 ^ n : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ)) := by
              have hne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast [pow_succ]; field_simp [hne]
          _ = ∑ _ ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), (1 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              have hcard : 2 ^ (n + 1) - 2 ^ n = 2 ^ n := by rw [pow_succ]; omega
              rw [hcard]
          _ ≤ ∑ m ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), (1 : ℝ) / ((m : ℝ) + 1) :=
              Finset.sum_le_sum hterm
      push_cast; linarith
  refine le_antisymm (le_posInf _) ?_
  by_contra hlt
  obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_not_ge hlt)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * S)
  have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hpart := TINT_DEF_00016_partialSum_le_extSeries (fun m : ℕ => ofReal (1 / ((m : ℝ) + 1))) (2 ^ n - 1)
  have hps_eq : TINT_DEF_00016_partialSum (fun m : ℕ => ofReal (1 / ((m : ℝ) + 1))) (2 ^ n - 1) =
      ofReal (∑ m ∈ Finset.range (2 ^ n), (1 : ℝ) / ((m : ℝ) + 1)) := by
    unfold TINT_DEF_00016_partialSum
    rw [Nat.sub_add_cancel hpow_pos]
    have hnn : ∀ m : ℕ, 0 ≤ (1 : ℝ) / ((m : ℝ) + 1) := fun _ => by positivity
    exact sum_finite (Finset.range (2 ^ n)) (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) (fun m _ => hnn m)
  rw [hps_eq, hSeq, ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at hpart
  have hle : ∑ m ∈ Finset.range (2 ^ n), (1 : ℝ) / ((m : ℝ) + 1) ≤ S := hpart
  linarith [horesme n]

/-- `TINT-CEX-00015` (Parte 1): `f_k := (1/(k+1)) · 1_{[0, k+1]}` sobre `ℝ`. -/
noncomputable def TINT_CEX_00015_flatBlock (k : ℕ) (x : ℝ) : TINT_DEF_00015_NNExtReal :=
  ofReal (1 / ((k : ℝ) + 1)) * TINT_DEF_00024_nnIndicator (Set.Icc 0 ((k : ℝ) + 1)) x

/-- `TINT-CEX-00015` (Parte 1): envolvente puntual mínima `g(x) := sup_k f_k(x)`. -/
noncomputable def TINT_CEX_00015_flatEnvelope (x : ℝ) : TINT_DEF_00015_NNExtReal :=
  nnSeqSup TINT_CEX_00015_flatBlock x

/-- `TINT-CEX-00015` (Parte 2): envolvente puntual mínima `h(x) := sup_k q_k(x)` de las agujas
`TINT_CEX_00014_spike`. -/
noncomputable def TINT_CEX_00015_spikeEnvelope (x : ℝ) : TINT_DEF_00015_NNExtReal :=
  nnSeqSup TINT_CEX_00014_spike x

/-- `TINT-CEX-00015` (Parte 2b): envolvente puntual de los picos triangulares continuos
`TINT_CEX_00011_trianglePeak` sobre `[0, 1]`. -/
noncomputable def TINT_CEX_00015_triangleEnvelope (x : ℝ) : TINT_DEF_00015_NNExtReal :=
  nnSeqSup (fun k y => ofReal (TINT_CEX_00011_trianglePeak (k + 2) y)) x

/-- `TINT-CEX-00015` (`choice-use: AC_omega`): Indispensabilidad de la dominante integrable en
medida infinita (incluso con convergencia uniforme) y en medida finita (`[0, 1]`, incluyendo
las agujas `q_k` y los picos triangulares continuos de `TINT-CEX-00011`). -/
theorem TINT_CEX_00015_dominant_essential :
    -- Parte 1: convergencia uniforme en `ℝ` sin dominante integrable
    ((∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (TINT_CEX_00015_flatBlock k)) ∧
     (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x : ℝ, (TINT_CEX_00015_flatBlock k x).toReal < ε) ∧
     (∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00015_flatBlock k) = 1) ∧
     TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D TINT_CEX_00015_flatEnvelope = posInf) ∧
    -- Parte 2a: medida finita `[0, 1]` con agujas `q_k` sin dominante integrable
    ((∀ k, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
        (TINT_CEX_00014_spike k) = 1) ∧
     TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
       TINT_CEX_00015_spikeEnvelope = posInf) ∧
    -- Parte 2b: picos triangulares continuos de `TINT-CEX-00011` en `[0, 1]` sin dominante integrable
    ((∀ x ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun k => TINT_CEX_00011_trianglePeak (k + 2) x) atTop (nhds 0)) ∧
     TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
       TINT_CEX_00015_triangleEnvelope = posInf) := by
  have h01_m : Set.Icc (0 : ℝ) 1 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    (lebesgueMeasure1D_Icc zero_le_one).1
  -- Parte 1
  have h1_meas : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (TINT_CEX_00015_flatBlock k) :=
    fun k => nnMeasurable_mul (extMeasurable_const _ _)
      (nnMeasurable_nnIndicator (lebesgueMeasure1D_Icc (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)).1)
  have h1_unif : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x : ℝ, (TINT_CEX_00015_flatBlock k x).toReal < ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk x => ?_⟩
    unfold TINT_CEX_00015_flatBlock TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ Set.Icc (0 : ℝ) ((k : ℝ) + 1)
    · rw [if_pos hx, mul_one, toReal_ofReal_of_nonneg (by positivity)]
      exact lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) hK
    · rw [if_neg hx, mul_zero]; exact hε
  have h1_int : ∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (TINT_CEX_00015_flatBlock k) = 1 := by
    intro k
    have hIcc := lebesgueMeasure1D_Icc (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    unfold TINT_CEX_00015_flatBlock
    rw [nnIntegral_smul_indicator TINT_DEF_00022_lebesgueMeasure1D (by positivity) hIcc.1,
      hIcc.2, sub_zero, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity),
      finite_mul_finite]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    exact ext_finite (by field_simp [hne])
  have h1_env_inf : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      TINT_CEX_00015_flatEnvelope = posInf := by
    -- `∑_{m=0}^∞ (1/(m+1)) · 1_{(m, m+1]} ≤ flatEnvelope` en todo `ℝ`
    let term : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun m x =>
      ofReal (1 / ((m : ℝ) + 1)) * TINT_DEF_00024_nnIndicator (Set.Ioc (m : ℝ) ((m : ℝ) + 1)) x
    have hterm_m : ∀ m, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (term m) := fun m =>
      nnMeasurable_mul (extMeasurable_const _ _)
        (nnMeasurable_nnIndicator (lebesgueMeasure1D_Ioc (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)).1)
    have hser_le : ∀ x, TINT_DEF_00016_extSeries (fun m => term m x) ≤ TINT_CEX_00015_flatEnvelope x := by
      intro x
      by_cases hpos : 0 < x
      · -- Existe único `m₀` con `x ∈ (m₀, m₀ + 1]`
        let m₀ : ℕ := Nat.ceil x - 1
        have hm₀_mem : x ∈ Set.Ioc (m₀ : ℝ) ((m₀ : ℝ) + 1) := by
          have hceil_pos : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
          have h1 : (m₀ : ℝ) + 1 = (Nat.ceil x : ℝ) := by
            have : m₀ + 1 = Nat.ceil x := Nat.sub_add_cancel hceil_pos
            exact_mod_cast this
          rw [Set.mem_Ioc, h1]
          refine ⟨?_, Nat.le_ceil x⟩
          by_contra hle
          have hle' : x ≤ (m₀ : ℝ) := not_lt.mp hle
          have hc : Nat.ceil x ≤ m₀ := Nat.ceil_le.mpr hle'
          omega
        have hser_eq : TINT_DEF_00016_extSeries (fun m => term m x) = term m₀ x := by
          refine extSeries_eq_single fun m hm => ?_
          have hnot : x ∉ Set.Ioc (m : ℝ) ((m : ℝ) + 1) := by
            rintro ⟨h1, h2⟩
            have hle1 : (m : ℝ) < (m₀ : ℝ) + 1 := lt_of_lt_of_le h1 hm₀_mem.2
            have hle2 : (m₀ : ℝ) < (m : ℝ) + 1 := lt_of_lt_of_le hm₀_mem.1 h2
            have hm1 : m < m₀ + 1 := by exact_mod_cast hle1
            have hm2 : m₀ < m + 1 := by exact_mod_cast hle2
            omega
          unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        rw [hser_eq]
        refine le_nnSup ⟨m₀, ?_⟩
        have hx_icc : x ∈ Set.Icc (0 : ℝ) ((m₀ : ℝ) + 1) := ⟨le_of_lt hpos, hm₀_mem.2⟩
        dsimp only
        unfold term TINT_CEX_00015_flatBlock TINT_DEF_00024_nnIndicator
        rw [if_pos hm₀_mem, if_pos hx_icc]
      · have h0 : ∀ m, term m x = 0 := fun m => by
          have hnot : x ∉ Set.Ioc (m : ℝ) ((m : ℝ) + 1) := fun h =>
            not_lt_of_ge (le_trans (not_lt.mp hpos) (Nat.cast_nonneg m)) h.1
          unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        simp_rw [h0]; rw [TINT_DEF_00016_extSeries_zero]; exact zero_le _
    have hle_int := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_DEF_00016_extSeries (fun m => term m x)) TINT_CEX_00015_flatEnvelope).1 hser_le
    rw [(TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D term hterm_m).2] at hle_int
    have hterm_int : ∀ m, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (term m) =
        ofReal (1 / ((m : ℝ) + 1)) := by
      intro m
      have hIoc := lebesgueMeasure1D_Ioc (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
      unfold term
      rw [nnIntegral_smul_indicator TINT_DEF_00022_lebesgueMeasure1D (by positivity) hIoc.1, hIoc.2]
      have hsub : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
      rw [hsub, ofReal_of_nonneg zero_le_one]; exact mul_one _
    simp_rw [hterm_int] at hle_int
    rw [harmonic_extSeries_eq_posInf] at hle_int
    exact le_antisymm (le_posInf _) hle_int
  -- Parte 2a: agujas en `[0, 1]`
  have h2a_int : ∀ k, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
      (TINT_CEX_00014_spike k) = 1 := by
    intro k
    unfold TINT_DEF_00026_nnIntegralOn
    have hEq : (fun x => TINT_CEX_00014_spike k x * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x) =
        TINT_CEX_00014_spike k := by
      ext x
      unfold TINT_CEX_00014_spike TINT_DEF_00024_nnIndicator
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1))
      · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_lt hx.1, le_trans hx.2 (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))⟩
        rw [if_pos hx, if_pos hx01, mul_one]
      · rw [if_neg hx, mul_zero, zero_mul]
    rw [hEq]
    exact TINT_CEX_00014_strict_fatou_and_decreasing_failure.1.2.2.1 k
  have h2a_env_inf : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
      TINT_CEX_00015_spikeEnvelope = posInf := by
    -- `∑_{m=0}^∞ (m+1) · 1_{(1/(m+2), 1/(m+1)]} ≤ spikeEnvelope · 1_{[0, 1]}`
    let term : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun m x =>
      ofReal ((m : ℝ) + 1) * TINT_DEF_00024_nnIndicator
        (Set.Ioc (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1))) x
    have hle_m : ∀ m : ℕ, 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) := fun m =>
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hterm_m : ∀ m, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (term m) := fun m =>
      nnMeasurable_mul (extMeasurable_const _ _)
        (nnMeasurable_nnIndicator (lebesgueMeasure1D_Ioc (hle_m m)).1)
    have hser_le : ∀ x, TINT_DEF_00016_extSeries (fun m => term m x) ≤
        TINT_CEX_00015_spikeEnvelope x * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x := by
      intro x
      by_cases hx : 0 < x ∧ x ≤ 1
      · -- Existe único `m₀` con `1/(m₀+2) < x ≤ 1/(m₀+1)`
        let m₀ : ℕ := Nat.floor (1 / x) - 1
        have hinv_ge : (1 : ℝ) ≤ 1 / x := one_le_one_div hx.1 hx.2
        have hfl_ge : 1 ≤ Nat.floor (1 / x) := Nat.le_floor (by norm_cast)
        have hm₀_eq : (m₀ : ℝ) + 1 = (Nat.floor (1 / x) : ℝ) := by
          have : m₀ + 1 = Nat.floor (1 / x) := Nat.sub_add_cancel hfl_ge
          exact_mod_cast this
        have hm₀_mem : x ∈ Set.Ioc (1 / ((m₀ : ℝ) + 2)) (1 / ((m₀ : ℝ) + 1)) := by
          rw [Set.mem_Ioc]
          have hfl_le : (Nat.floor (1 / x) : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
          have hfl_lt : 1 / x < (Nat.floor (1 / x) : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
          constructor
          · rw [div_lt_iff₀ (by positivity)]
            have h2 : (m₀ : ℝ) + 2 = (Nat.floor (1 / x) : ℝ) + 1 := by linarith
            rw [h2]
            have h3 := (div_lt_iff₀ hx.1).mp hfl_lt
            linarith
          · rw [le_div_iff₀ (by positivity), hm₀_eq]
            have h3 := (le_div_iff₀ hx.1).mp hfl_le
            linarith
        have hser_eq : TINT_DEF_00016_extSeries (fun m => term m x) = term m₀ x := by
          refine extSeries_eq_single fun m hm => ?_
          have hnot : x ∉ Set.Ioc (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1)) := by
            rintro ⟨h1, h2⟩
            have hlt1 : 1 / ((m : ℝ) + 2) < 1 / ((m₀ : ℝ) + 1) := lt_of_lt_of_le h1 hm₀_mem.2
            have hlt2 : 1 / ((m₀ : ℝ) + 2) < 1 / ((m : ℝ) + 1) := lt_of_lt_of_le hm₀_mem.1 h2
            have hi1 : (m₀ : ℝ) + 1 < (m : ℝ) + 2 := (one_div_lt_one_div (by positivity) (by positivity)).mp hlt1
            have hi2 : (m : ℝ) + 1 < (m₀ : ℝ) + 2 := (one_div_lt_one_div (by positivity) (by positivity)).mp hlt2
            have hn1 : m₀ + 1 < m + 2 := by exact_mod_cast hi1
            have hn2 : m + 1 < m₀ + 2 := by exact_mod_cast hi2
            omega
          unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        rw [hser_eq]
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
        have h1_ind : TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x = 1 := by
          unfold TINT_DEF_00024_nnIndicator; rw [if_pos hx01]
        rw [h1_ind, mul_one]
        refine le_nnSup ⟨m₀, ?_⟩
        have hx_sp : x ∈ Set.Ioc (0 : ℝ) (1 / ((m₀ : ℝ) + 1)) := ⟨hx.1, hm₀_mem.2⟩
        dsimp only
        unfold term TINT_CEX_00014_spike TINT_DEF_00024_nnIndicator
        rw [if_pos hm₀_mem, if_pos hx_sp]
      · have h0 : ∀ m, term m x = 0 := fun m => by
          have hnot : x ∉ Set.Ioc (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1)) := by
            rintro ⟨h1, h2⟩
            apply hx
            exact ⟨lt_trans (by positivity) h1,
              le_trans h2 (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))⟩
          unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        simp_rw [h0]; rw [TINT_DEF_00016_extSeries_zero]; exact zero_le _
    have hle_int := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_DEF_00016_extSeries (fun m => term m x))
      (fun x => TINT_CEX_00015_spikeEnvelope x * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x)).1 hser_le
    rw [(TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D term hterm_m).2] at hle_int
    have hterm_int : ∀ m, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (term m) =
        ofReal (1 / ((m : ℝ) + 2)) := by
      intro m
      have hIoc := lebesgueMeasure1D_Ioc (hle_m m)
      unfold term
      rw [nnIntegral_smul_indicator TINT_DEF_00022_lebesgueMeasure1D (by positivity) hIoc.1, hIoc.2,
        ofReal_of_nonneg (by positivity), ofReal_of_nonneg (sub_nonneg.mpr (hle_m m)),
        ofReal_of_nonneg (by positivity), finite_mul_finite]
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      exact ext_finite (by field_simp [h1, h2]; ring)
    simp_rw [hterm_int] at hle_int
    have hharm_shift : TINT_DEF_00016_extSeries (fun m : ℕ => ofReal (1 / ((m : ℝ) + 2))) = posInf := by
      by_contra hlt
      have hfin : TINT_DEF_00016_extSeries (fun m : ℕ => ofReal (1 / ((m : ℝ) + 2))) < posInf :=
        ne_posInf_iff_lt_posInf.mp hlt
      have htot : TINT_DEF_00016_extSeries (fun m : ℕ => ofReal (1 / ((m : ℝ) + 1))) ≤
          1 + TINT_DEF_00016_extSeries (fun m : ℕ => ofReal (1 / ((m : ℝ) + 2))) := by
        refine nnSup_le ?_; rintro _ ⟨n, rfl⟩
        cases n with
        | zero =>
          unfold TINT_DEF_00016_partialSum
          simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, div_one, ofReal_of_nonneg zero_le_one]
          exact le_trans (le_of_eq (add_zero 1).symm) (add_le_add' (le_refl 1) (zero_le _))
        | succ n =>
          have hps : TINT_DEF_00016_partialSum (fun m : ℕ => ofReal (1 / ((m : ℝ) + 1))) (n + 1) =
              1 + TINT_DEF_00016_partialSum (fun m : ℕ => ofReal (1 / ((m : ℝ) + 2))) n := by
            unfold TINT_DEF_00016_partialSum
            rw [Finset.sum_range_succ']
            have h0 : ofReal (1 / ((0 : ℕ) + 1 : ℝ)) = 1 := by
              rw [Nat.cast_zero, zero_add, div_one, ofReal_of_nonneg zero_le_one]; rfl
            rw [h0, add_comm]
            congr 1; refine Finset.sum_congr rfl fun m _ => ?_
            push_cast; ring_nf
          rw [hps]
          exact add_le_add' (le_refl 1) (TINT_DEF_00016_partialSum_le_extSeries _ n)
      rw [harmonic_extSeries_eq_posInf] at htot
      exact not_lt_of_ge htot (add_lt_posInf (ofReal_lt_posInf 1) hfin)
    rw [hharm_shift] at hle_int
    exact le_antisymm (le_posInf _) hle_int
  -- Parte 2b: picos triangulares continuos de `TINT-CEX-00011`
  have h2b_lim : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun k => TINT_CEX_00011_trianglePeak (k + 2) x) atTop (nhds 0) := fun x hx =>
    (TINT_CEX_00011_pointwise_no_commute.2.1 x hx).comp (tendsto_add_atTop_nat 2)
  have h2b_env_inf : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
      TINT_CEX_00015_triangleEnvelope = posInf := by
    -- En `x ∈ (1/(m+3), 1/(m+2)]` (`m : ℕ`), `trianglePeak (m+2) x = (m+2)^2 * x ≥ (m+2)^2 / (m+3) ≥ (m+1)/2`
    let term : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun m x =>
      ofReal (((m : ℝ) + 1) / 2) * TINT_DEF_00024_nnIndicator
        (Set.Ioc (1 / ((m : ℝ) + 3)) (1 / ((m : ℝ) + 2))) x
    have hle_m : ∀ m : ℕ, 1 / ((m : ℝ) + 3) ≤ 1 / ((m : ℝ) + 2) := fun m =>
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hterm_m : ∀ m, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (term m) := fun m =>
      nnMeasurable_mul (extMeasurable_const _ _)
        (nnMeasurable_nnIndicator (lebesgueMeasure1D_Ioc (hle_m m)).1)
    have hpeak_m : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun x => ofReal (TINT_CEX_00011_trianglePeak (k + 2) x)) := by
      intro k
      -- `trianglePeak (k+2)` es continua a trozos / combinación de indicatrices de intervalos y polinomios
      have hreal_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
          (TINT_CEX_00011_trianglePeak (k + 2)) := by
        let n : ℝ := ((k + 2 : ℕ) : ℝ)
        let A₁ : Set ℝ := Set.Iic (1 / n)
        let A₂ : Set ℝ := Set.Ioc (1 / n) (2 / n)
        have hA₁ : A₁ ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
          borelR_subset_lebesgue1D (by
            have hEqA : A₁ = (Set.Ioi (1 / n))ᶜ := by ext x; simp [A₁]
            rw [hEqA]
            exact TINT_DEF_00019_borelSigmaR.compl_mem (fun _ hN => hN (Set.mem_setOf_eq.mpr isOpen_Ioi)))
        have hA₂ : A₂ ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
          (lebesgueMeasure1D_Ioc (by
            have hn : 0 < n := by positivity
            rw [div_le_div_iff_of_pos_right hn]; norm_num)).1
        have hid_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D (fun x : ℝ => x) :=
          borelMeasurableR_imp_lebesgueMeasurableR (fun a => by
            have hEq : { x : ℝ | TINT_DEF_00015_ExtReal.finite a < .finite x } = Set.Ioi a := by
              ext x; simp
            rw [hEq]; exact fun _ hN => hN (Set.mem_setOf_eq.mpr isOpen_Ioi))
        have hEq : TINT_CEX_00011_trianglePeak (k + 2) = fun x =>
            (n ^ 2 * x) * TINT_DEF_00024_indicator A₁ x +
            (n * (2 - n * x)) * TINT_DEF_00024_indicator A₂ x := by
          ext x
          unfold TINT_CEX_00011_trianglePeak TINT_DEF_00024_indicator
          dsimp only [n, A₁, A₂]
          by_cases h1 : x ≤ 1 / ((k + 2 : ℕ) : ℝ)
          · have hmem1 : x ∈ Set.Iic (1 / ((k + 2 : ℕ) : ℝ)) := h1
            have hnot2 : x ∉ Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) (2 / ((k + 2 : ℕ) : ℝ)) :=
              fun h => not_lt_of_ge h1 h.1
            rw [if_pos h1, if_pos hmem1, if_neg hnot2]; ring
          · have hnot1 : x ∉ Set.Iic (1 / ((k + 2 : ℕ) : ℝ)) := h1
            rw [if_neg h1, if_neg hnot1]
            by_cases h2 : x ≤ 2 / ((k + 2 : ℕ) : ℝ)
            · have hmem2 : x ∈ Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) (2 / ((k + 2 : ℕ) : ℝ)) :=
                ⟨not_le.mp h1, h2⟩
              rw [if_pos h2, if_pos hmem2]; ring
            · have hnot2 : x ∉ Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) (2 / ((k + 2 : ℕ) : ℝ)) :=
                fun h => h2 h.2
              rw [if_neg h2, if_neg hnot2]; ring
        rw [hEq]
        refine realMeasurable_add
          (realMeasurable_mul (realMeasurable_smul hid_m (n ^ 2)) (realMeasurable_indicator hA₁))
          (realMeasurable_mul
            (realMeasurable_smul (realMeasurable_sub (extMeasurable_const _ (.finite 2))
              (realMeasurable_smul hid_m n)) n)
            (realMeasurable_indicator hA₂))
      have hEq_pos : (fun x => ofReal (TINT_CEX_00011_trianglePeak (k + 2) x)) =
          fun x => extPosPart (ofRealFun (TINT_CEX_00011_trianglePeak (k + 2)) x) := rfl
      rw [hEq_pos]
      exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hreal_m hreal_m).2.2.2.2.1
    have hser_le : ∀ x, TINT_DEF_00016_extSeries (fun m => term m x) ≤
        TINT_CEX_00015_triangleEnvelope x * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x := by
      intro x
      by_cases hx : 0 < x ∧ x ≤ 1 / 2
      · let m₀ : ℕ := Nat.floor (1 / x) - 2
        have hinv_ge : (2 : ℝ) ≤ 1 / x := by
          rw [le_div_iff₀ hx.1]; linarith
        have hfl_ge : 2 ≤ Nat.floor (1 / x) := Nat.le_floor hinv_ge
        have hm₀_eq : (m₀ : ℝ) + 2 = (Nat.floor (1 / x) : ℝ) := by
          have : m₀ + 2 = Nat.floor (1 / x) := Nat.sub_add_cancel hfl_ge
          exact_mod_cast this
        have hm₀_mem : x ∈ Set.Ioc (1 / ((m₀ : ℝ) + 3)) (1 / ((m₀ : ℝ) + 2)) := by
          rw [Set.mem_Ioc]
          have hfl_le : (Nat.floor (1 / x) : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
          have hfl_lt : 1 / x < (Nat.floor (1 / x) : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
          constructor
          · rw [div_lt_iff₀ (by positivity)]
            have h3 : (m₀ : ℝ) + 3 = (Nat.floor (1 / x) : ℝ) + 1 := by linarith
            rw [h3]; have h4 := (div_lt_iff₀ hx.1).mp hfl_lt; linarith
          · rw [le_div_iff₀ (by positivity), hm₀_eq]
            have h4 := (le_div_iff₀ hx.1).mp hfl_le; linarith
        have hser_eq : TINT_DEF_00016_extSeries (fun m => term m x) = term m₀ x := by
          refine extSeries_eq_single fun m hm => ?_
          have hnot : x ∉ Set.Ioc (1 / ((m : ℝ) + 3)) (1 / ((m : ℝ) + 2)) := by
            rintro ⟨h1, h2⟩
            have hlt1 : 1 / ((m : ℝ) + 3) < 1 / ((m₀ : ℝ) + 2) := lt_of_lt_of_le h1 hm₀_mem.2
            have hlt2 : 1 / ((m₀ : ℝ) + 3) < 1 / ((m : ℝ) + 2) := lt_of_lt_of_le hm₀_mem.1 h2
            have hi1 : (m₀ : ℝ) + 2 < (m : ℝ) + 3 := (one_div_lt_one_div (by positivity) (by positivity)).mp hlt1
            have hi2 : (m : ℝ) + 2 < (m₀ : ℝ) + 3 := (one_div_lt_one_div (by positivity) (by positivity)).mp hlt2
            have hn1 : m₀ + 2 < m + 3 := by exact_mod_cast hi1
            have hn2 : m + 2 < m₀ + 3 := by exact_mod_cast hi2
            omega
          unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        rw [hser_eq]
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, by linarith⟩
        have h1_ind : TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x = 1 := by
          unfold TINT_DEF_00024_nnIndicator; rw [if_pos hx01]
        have h1_term : term m₀ x = ofReal (((m₀ : ℝ) + 1) / 2) := by
          unfold term TINT_DEF_00024_nnIndicator; rw [if_pos hm₀_mem, mul_one]
        rw [h1_ind, mul_one, h1_term]
        refine le_trans ?_ (le_nnSup (A := Set.range fun k => ofReal (TINT_CEX_00011_trianglePeak (k + 2) x))
          ⟨m₀, rfl⟩)
        have hpeak_val : TINT_CEX_00011_trianglePeak (m₀ + 2) x = ((m₀ : ℝ) + 2) ^ 2 * x := by
          unfold TINT_CEX_00011_trianglePeak
          have h1 : x ≤ 1 / ((m₀ + 2 : ℕ) : ℝ) := by push_cast; exact hm₀_mem.2
          rw [if_pos h1]; push_cast; rfl
        dsimp only
        rw [hpeak_val, ofReal_of_nonneg (by positivity),
          ofReal_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt hx.1))]
        show ((m₀ : ℝ) + 1) / 2 ≤ ((m₀ : ℝ) + 2) ^ 2 * x
        have hx_low : 1 / ((m₀ : ℝ) + 3) < x := hm₀_mem.1
        have hbound : ((m₀ : ℝ) + 1) / 2 ≤ ((m₀ : ℝ) + 2) ^ 2 * (1 / ((m₀ : ℝ) + 3)) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) m₀]
        exact le_trans hbound (mul_le_mul_of_nonneg_left (le_of_lt hx_low) (by positivity))
      · have h0 : ∀ m, term m x = 0 := fun m => by
          have hnot : x ∉ Set.Ioc (1 / ((m : ℝ) + 3)) (1 / ((m : ℝ) + 2)) := by
            rintro ⟨h1, h2⟩
            apply hx
            exact ⟨lt_trans (by positivity) h1,
              le_trans h2 (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]))⟩
          unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        simp_rw [h0]; rw [TINT_DEF_00016_extSeries_zero]; exact zero_le _
    have hle_int := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_DEF_00016_extSeries (fun m => term m x))
      (fun x => TINT_CEX_00015_triangleEnvelope x * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x)).1 hser_le
    rw [(TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D term hterm_m).2] at hle_int
    have hterm_ge : ∀ m : ℕ, ofReal (1 / 6) * ofReal (1 / ((m : ℝ) + 3)) ≤
        TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (term m) := by
      intro m
      have hIoc := lebesgueMeasure1D_Ioc (hle_m m)
      have hm1 : (0 : ℝ) ≤ ((m : ℝ) + 1) / 2 := by positivity
      have hm3 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 3) := by positivity
      unfold term
      rw [nnIntegral_smul_indicator TINT_DEF_00022_lebesgueMeasure1D hm1 hIoc.1, hIoc.2,
        ofReal_of_nonneg hm1, ofReal_of_nonneg (sub_nonneg.mpr (hle_m m)),
        ofReal_of_nonneg (by norm_num), ofReal_of_nonneg hm3,
        finite_mul_finite, finite_mul_finite]
      show (1 / 6 : ℝ) * (1 / ((m : ℝ) + 3)) ≤ ((m : ℝ) + 1) / 2 * (1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3))
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
      have hdiff : 1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3) = 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
        field_simp [h2, h3]; ring
      rw [hdiff]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hrat : (1 / 3 : ℝ) ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hcalc : ((m : ℝ) + 1) / 2 * (1 / (((m : ℝ) + 2) * ((m : ℝ) + 3))) =
          (1 / 2) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) * (1 / ((m : ℝ) + 3)) := by
        field_simp [h2, h3]
      rw [hcalc]
      nlinarith [show (0 : ℝ) < 1 / ((m : ℝ) + 3) by positivity]
    have hharm_shift3 : TINT_DEF_00016_extSeries (fun m : ℕ => ofReal (1 / ((m : ℝ) + 3))) = posInf := by
      by_contra hlt
      have hfin : TINT_DEF_00016_extSeries (fun m : ℕ => ofReal (1 / ((m : ℝ) + 3))) < posInf :=
        ne_posInf_iff_lt_posInf.mp hlt
      have htot : TINT_DEF_00016_extSeries (fun m : ℕ => ofReal (1 / ((m : ℝ) + 1))) ≤
          ofReal 2 + TINT_DEF_00016_extSeries (fun m : ℕ => ofReal (1 / ((m : ℝ) + 3))) := by
        refine nnSup_le ?_; rintro _ ⟨n, rfl⟩
        rcases n with _ | _ | n
        · unfold TINT_DEF_00016_partialSum
          simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, div_one]
          exact le_trans (show ofReal (1 : ℝ) ≤ ofReal 2 by rw [ofReal_of_nonneg (by norm_num), ofReal_of_nonneg (by norm_num)]; show (1 : ℝ) ≤ 2; norm_num)
            (le_trans (le_of_eq (add_zero _).symm) (add_le_add' (le_refl _) (zero_le _)))
        · unfold TINT_DEF_00016_partialSum
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          have h32 : ofReal (1 / ((0 : ℕ) + 1 : ℝ)) + ofReal (1 / ((1 : ℕ) + 1 : ℝ)) = ofReal (3 / 2) := by
            push_cast
            rw [ofReal_of_nonneg (by norm_num), ofReal_of_nonneg (by norm_num),
              ofReal_of_nonneg (by norm_num), finite_add_finite]
            exact ext_finite (by norm_num)
          rw [h32]
          exact le_trans (show ofReal (3 / 2 : ℝ) ≤ ofReal 2 by rw [ofReal_of_nonneg (by norm_num), ofReal_of_nonneg (by norm_num)]; show (3 / 2 : ℝ) ≤ 2; norm_num)
            (le_trans (le_of_eq (add_zero _).symm) (add_le_add' (le_refl _) (zero_le _)))
        · have hps : TINT_DEF_00016_partialSum (fun m : ℕ => ofReal (1 / ((m : ℝ) + 1))) (n + 2) =
              ofReal (3 / 2) + TINT_DEF_00016_partialSum (fun m : ℕ => ofReal (1 / ((m : ℝ) + 3))) n := by
            unfold TINT_DEF_00016_partialSum
            rw [Finset.sum_range_succ', Finset.sum_range_succ']
            have h0 : ofReal (1 / ((0 : ℕ) + 1 : ℝ)) = ofReal 1 := by simp
            have h1 : ofReal (1 / (((0 + 1 : ℕ) : ℝ) + 1)) = ofReal (1 / 2) := by push_cast; norm_num
            have h32 : ofReal (1 / 2) + ofReal 1 = ofReal (3 / 2) := by
              rw [ofReal_of_nonneg (by norm_num), ofReal_of_nonneg (by norm_num),
                ofReal_of_nonneg (by norm_num), finite_add_finite]
              exact ext_finite (by norm_num)
            rw [h0, h1, add_assoc, h32, add_comm]
            congr 1; refine Finset.sum_congr rfl fun m _ => ?_
            push_cast; ring_nf
          rw [hps]
          refine add_le_add' ?_ (TINT_DEF_00016_partialSum_le_extSeries _ n)
          rw [ofReal_of_nonneg (by norm_num), ofReal_of_nonneg (by norm_num)]
          show (3 / 2 : ℝ) ≤ 2; norm_num
      rw [harmonic_extSeries_eq_posInf] at htot
      exact not_lt_of_ge htot (add_lt_posInf (ofReal_lt_posInf 2) hfin)
    have hlow_inf : TINT_DEF_00016_extSeries (fun m =>
        ofReal (1 / 6) * ofReal (1 / ((m : ℝ) + 3))) = posInf := by
      rw [TINT_THM_00022_mul_const, hharm_shift3, ofReal_of_nonneg (by norm_num)]
      exact finite_mul_posInf_of_pos (by norm_num)
    have hmon := TINT_THM_00022_mono hterm_ge
    rw [hlow_inf] at hmon
    exact le_antisymm (le_posInf _) (le_trans hmon hle_int)
  exact ⟨⟨h1_meas, h1_unif, h1_int, h1_env_inf⟩, ⟨h2a_int, h2a_env_inf⟩, ⟨h2b_lim, h2b_env_inf⟩⟩

end TratadoIntegracion.Chapter6.DominatedConvergence
