import TratadoIntegracion.Chapter4.Volterra
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter7.ExtensionCompletion
import TratadoIntegracion.Chapter9.LebesgueDifferentiation
import TratadoIntegracion.Chapter10.BoundedVariationLebesgue
import TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki

/-!
# Capítulo 10, Sección 10.5 — TFC de Lebesgue, integración por partes, cambio de variable y grieta irreducible

Certificación en nivel `lean-structural` sobre `ℝ` de los cuatro nodos de §10.5 de
`TINT-C10 v1.0.0` (100 % libre de elección plena y de elección dependiente, sin importar el
conjunto no medible del Capítulo 5 ni atajos externos):

- `TINT-THM-00056` (`choice-use: AC_omega`): Teorema Fundamental del Cálculo completo de Lebesgue
  (1904–1905) e igualdad exacta de la variación total `V_a^b(F) = ∫_{[a, b]} |F'| dλ₁` con recíproco.
- `TINT-COR-00021` (`choice-use: AC_omega`): Integración por partes en `AC([a, b])`.
- `TINT-THM-00057` (`choice-use: AC_omega`): Cambio de variable monótono absolutamente continuo en
  `ℝ` (caso Borel no negativo vía unicidad `π`-`λ` y caso general `ℒ¹` vía representante Borel).
- `TINT-CEX-00030` (`choice-use: AC_omega`): La grieta irreducible de Lebesgue: `x² sin(1 / x²)`
  es derivable en todo `[0, 1]`, pero `F ∉ BV([0, 1])`, `F ∉ AC([0, 1])` y `∫ |F'| dλ₁ = +∞`.
-/

namespace TratadoIntegracion.Chapter10.LebesgueFTC

open Filter Topology
open TratadoIntegracion.Chapter2.Partitions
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
open TratadoIntegracion.Chapter7.ExtensionCompletion
open TratadoIntegracion.Chapter9.VitaliCovering
open TratadoIntegracion.Chapter9.HardyLittlewoodMaximal
open TratadoIntegracion.Chapter9.LebesgueDifferentiation
open TratadoIntegracion.Chapter10.BoundedVariationLebesgue
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki

/-! ### Auxiliares locales de puente `ℝ ↔ (Fin 1 → ℝ)` y medida de Lebesgue -/

private abbrev TINT_DEF_00025_simpleRange {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (s : TINT_DEF_00024_SimpleNNFun M) : Set ℝ := Set.range s.toFun

private abbrev TINT_DEF_00025_levelSet {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (s : TINT_DEF_00024_SimpleNNFun M) (c : ℝ) : Set X := s.fiber c

private lemma nnMeasurable_const {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (c : TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00023_NNMeasurable M (fun _ => c) := fun r => by
  by_cases h : TINT_DEF_00015_ExtReal.finite r < c.toExtReal
  · have : { _x : X | TINT_DEF_00015_ExtReal.finite r < c.toExtReal } = Set.univ := by ext _; simp [h]
    rw [this]; exact M.univ_mem
  · have : { _x : X | TINT_DEF_00015_ExtReal.finite r < c.toExtReal } = ∅ := by ext _; simp [h]
    rw [this]; exact M.empty_mem

private lemma TINT_DEF_00011_totalVar_self (a : ℝ) (f : ℝ → ℝ) :
    TINT_DEF_00011_totalVar a a f = 0 := by
  unfold TINT_DEF_00011_totalVar; rw [dif_neg (lt_irrefl a)]

private lemma extPosPart_mul_extIndicator_ofReal (g : ℝ → ℝ) (E : Set ℝ) :
    (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun g t) (extIndicator E t))) =
    fun t => ofReal (max (g t) 0) * TINT_DEF_00024_nnIndicator E t := funext fun t => by
  by_cases ht : t ∈ E
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos ht,
      TINT_CNV_00002_mulMeasure, ofRealFun, TINT_DEF_00015_mulPartial, mul_one,
      extPosPart_finite]
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg ht,
      TINT_CNV_00002_mulMeasure, ofRealFun, TINT_DEF_00015_mulPartial, mul_zero,
      extPosPart_finite, max_self, ofReal_of_nonneg le_rfl]
    exact zero_def.symm

private lemma extNegPart_mul_extIndicator_ofReal (g : ℝ → ℝ) (E : Set ℝ) :
    (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun g t) (extIndicator E t))) =
    fun t => ofReal (max (-g t) 0) * TINT_DEF_00024_nnIndicator E t := funext fun t => by
  by_cases ht : t ∈ E
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos ht,
      TINT_CNV_00002_mulMeasure, ofRealFun, TINT_DEF_00015_mulPartial, mul_one,
      extNegPart_finite]
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg ht,
      TINT_CNV_00002_mulMeasure, ofRealFun, TINT_DEF_00015_mulPartial, mul_zero,
      extNegPart_finite, neg_zero, max_self, ofReal_of_nonneg le_rfl]
    exact zero_def.symm

private lemma ofReal_zero_ftc : ofReal 0 = (0 : TINT_DEF_00015_NNExtReal) := by
  rw [ofReal_of_nonneg le_rfl, zero_def]

private lemma ofReal_one_ftc : ofReal 1 = (1 : TINT_DEF_00015_NNExtReal) := by
  rw [ofReal_of_nonneg zero_le_one, one_def]

private lemma extPosPart_mul_extIndicator_gen {X : Type*} (f : X → TINT_DEF_00015_ExtReal) (E : Set X) :
    (fun y => extPosPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator E y))) =
    fun y => extPosPart (f y) * TINT_DEF_00024_nnIndicator E y := funext fun y => by
  by_cases hy : y ∈ E
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
    cases f y <;> simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
    cases f y <;> simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart] <;> exact zero_def.symm

private lemma extNegPart_mul_extIndicator_gen {X : Type*} (f : X → TINT_DEF_00015_ExtReal) (E : Set X) :
    (fun y => extNegPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator E y))) =
    fun y => extNegPart (f y) * TINT_DEF_00024_nnIndicator E y := funext fun y => by
  by_cases hy : y ∈ E
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
    cases f y <;> simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
    cases f y <;> simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart] <;> exact zero_def.symm

private lemma extAbs_ofRealFun_eq (g : ℝ → ℝ) (x : ℝ) :
    extAbs (ofRealFun g x) = ofReal |g x| := by
  unfold extAbs ofRealFun; rw [ofReal_of_nonneg (abs_nonneg _)]

private lemma totalVar_nonneg_ftc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab f) :
    0 ≤ TINT_DEF_00011_totalVar a b f := by
  let P0 := TINT_LEM_00003_equidistant hab 1 Nat.one_pos
  exact le_trans (partitionVar_nonneg f P0) (partitionVar_le_totalVar hf P0)

private lemma nnIntegral_nnIndicator_ftc {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator E) = μ E := by
  classical
  let s : TINT_DEF_00024_SimpleNNFun M :=
    { toFun := TINT_DEF_00024_indicator E
      nonneg := fun x => by by_cases hx : x ∈ E <;> simp [TINT_DEF_00024_indicator, hx]
      measurable := fun r => by
        have heq : { x : X | TINT_DEF_00015_ExtReal.finite r < .finite (TINT_DEF_00024_indicator E x) } =
            if r < 0 then Set.univ else if r < 1 then E else ∅ := by
          ext x; by_cases hx : x ∈ E <;> by_cases h0 : r < 0 <;> by_cases h1 : r < 1 <;>
            (simp [TINT_DEF_00024_indicator, hx, h0, h1]; try linarith)
        rw [heq]; split_ifs
        · exact M.univ_mem
        · exact hE
        · exact M.empty_mem
      finite_range := ((Set.finite_singleton (1 : ℝ)).insert 0).subset fun y ⟨x, hx⟩ => by
        by_cases h : x ∈ E
        · rw [← hx]; simp [TINT_DEF_00024_indicator, h]
        · rw [← hx]; simp [TINT_DEF_00024_indicator, h] }
  have hs_eq : s.toNNFun = TINT_DEF_00024_nnIndicator E := funext fun x => by
    by_cases hx : x ∈ E
    · simp only [TINT_DEF_00024_SimpleNNFun.toNNFun, s, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx]
      exact one_def.symm
    · simp only [TINT_DEF_00024_SimpleNNFun.toNNFun, s, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx]
      exact zero_def.symm
  rw [← hs_eq, TINT_PRO_00032_consistent_simple μ s]
  change ∑ c ∈ s.canonicalValues, ofReal c * μ (s.fiber c) = μ E
  by_cases hEne : E.Nonempty
  · by_cases hEcne : Eᶜ.Nonempty
    · have hrg : s.canonicalValues = {0, 1} := by
        ext c; unfold TINT_DEF_00024_SimpleNNFun.canonicalValues
        rw [s.finite_range.mem_toFinset]; simp only [Set.mem_range,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨x, rfl⟩; by_cases hx : x ∈ E <;> simp [s, TINT_DEF_00024_indicator, hx]
        · rintro (rfl | rfl)
          · obtain ⟨x, hx⟩ := hEcne; exact ⟨x, by simp [s, TINT_DEF_00024_indicator, show x ∉ E from hx]⟩
          · obtain ⟨x, hx⟩ := hEne; exact ⟨x, by simp [s, TINT_DEF_00024_indicator, hx]⟩
      rw [hrg, Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1)]
      have hl1 : s.fiber 1 = E := by
        ext x; by_cases hx : x ∈ E <;> simp [TINT_DEF_00024_SimpleNNFun.fiber, s, TINT_DEF_00024_indicator, hx]
      rw [ofReal_zero_ftc, zero_mul, zero_add, ofReal_one_ftc, one_mul, hl1]
    · have hEuniv : E = Set.univ := Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hEcne)
      subst hEuniv
      have hrg : s.canonicalValues = {1} := by
        ext c; unfold TINT_DEF_00024_SimpleNNFun.canonicalValues
        rw [s.finite_range.mem_toFinset]; simp only [Set.mem_range,
          Finset.mem_singleton]
        constructor
        · rintro ⟨x, rfl⟩; simp [s, TINT_DEF_00024_indicator]
        · rintro rfl; obtain ⟨x, _⟩ := hEne; exact ⟨x, by simp [s, TINT_DEF_00024_indicator]⟩
      rw [hrg, Finset.sum_singleton]
      have hl1 : s.fiber 1 = Set.univ := by
        ext x; simp [TINT_DEF_00024_SimpleNNFun.fiber, s, TINT_DEF_00024_indicator]
      rw [ofReal_one_ftc, one_mul, hl1]
  · have hEemp : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEne
    subst hEemp
    rw [μ.empty]
    refine Finset.sum_eq_zero fun c hc => ?_
    unfold TINT_DEF_00024_SimpleNNFun.canonicalValues at hc
    obtain ⟨x, rfl⟩ := s.finite_range.mem_toFinset.mp hc
    simp only [s, TINT_DEF_00024_indicator, Set.mem_empty_iff_false, ↓reduceIte]
    rw [ofReal_zero_ftc, zero_mul]

private lemma nnMeasurable_nnIndicator_ftc {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00023_NNMeasurable M (TINT_DEF_00024_nnIndicator E) := fun r => by
  have heq : { x : X | TINT_DEF_00015_ExtReal.finite r < (TINT_DEF_00024_nnIndicator E x).toExtReal } =
      if r < 0 then Set.univ else if r < 1 then E else ∅ := by
    ext x; by_cases hx : x ∈ E <;> by_cases h0 : r < 0 <;> by_cases h1 : r < 1
    · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, if_pos h0, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact show r < 1 from h1
    · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, if_pos h0, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact show r < 1 by linarith
    · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, if_neg h0, if_pos h1, Set.mem_setOf_eq]
      exact ⟨fun _ => hx, fun _ => show r < 1 from h1⟩
    · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, if_neg h0, if_neg h1, Set.mem_setOf_eq,
        Set.mem_empty_iff_false, iff_false]
      exact show ¬ r < 1 from h1
    · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, if_pos h0, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact show r < 0 from h0
    · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, if_pos h0, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact show r < 0 from h0
    · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, if_neg h0, if_pos h1, Set.mem_setOf_eq]
      exact ⟨fun h => (h0 (show r < 0 from h)).elim, fun h => (hx h).elim⟩
    · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, if_neg h0, if_neg h1, Set.mem_setOf_eq,
        Set.mem_empty_iff_false, iff_false]
      exact show ¬ r < 0 from h0
  rw [heq]; split_ifs
  · exact M.univ_mem
  · exact hE
  · exact M.empty_mem

private lemma extMeasurable_extIndicator_ftc {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00023_ExtMeasurable M (extIndicator E) := fun r => by
  have heq : { x : X | TINT_DEF_00015_ExtReal.finite r < extIndicator E x } =
      if r < 0 then Set.univ else if r < 1 then E else ∅ := by
    ext x; by_cases hx : x ∈ E <;> by_cases h0 : r < 0 <;> by_cases h1 : r < 1 <;>
      simp [extIndicator, TINT_DEF_00024_indicator, hx, h0, h1]
    all_goals first | exact h0 | exact h1 | linarith
  rw [heq]; split_ifs
  · exact M.univ_mem
  · exact hE
  · exact M.empty_mem

private lemma nnIntegral_zero_ftc {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    TINT_DEF_00026_nnIntegral μ (fun _ => 0) = 0 :=
  ((TINT_PRO_00032_zero_and_finite_ae μ (nnMeasurable_const M 0)).1).mpr
    ⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩

private lemma lebesgue1D_pair_null (p q : ℝ) :
    ({p, q} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D {p, q} = 0 := by
  have heq : ({p, q} : Set ℝ) = {p} ∪ {q} := by ext x; simp [or_comm]
  rw [heq]
  refine ⟨TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_singleton p).1 (lebesgue1D_singleton q).1, ?_⟩
  refine le_antisymm (le_trans (lebesgue1D_union_le {p} {q}) ?_) (TINT_DEF_00015_NNExtReal.zero_le _)
  change TINT_DEF_00022_lebesgueMeasure1D {p} + TINT_DEF_00022_lebesgueMeasure1D {q} ≤ 0
  rw [(lebesgue1D_singleton p).2, (lebesgue1D_singleton q).2, add_zero]

private lemma nnIntegral1D_eq_n1 (g : ℝ → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D g =
    TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure 1) (fun y => g (y 0)) := by
  have hmem_iff : ∀ A : Set ℝ,
      A ∈ TINT_DEF_00022_lebesgueSigma1D.sets ↔
      (TINT_DEF_00022_embed1D '' A) ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := fun A => by
    constructor
    · intro hA B
      let A1 : Set ℝ := { x | TINT_DEF_00022_embed1D x ∈ B }
      have hB_eq : B = TINT_DEF_00022_embed1D '' A1 := by
        ext z; exact ⟨fun hz => ⟨z 0, by
          have : TINT_DEF_00022_embed1D (z 0) = z := funext fun i => by fin_cases i; rfl
          simpa [A1, this] using hz, funext fun i => by fin_cases i; rfl⟩,
          fun ⟨x, hx, hxz⟩ => hxz ▸ hx⟩
      have hI : B ∩ (TINT_DEF_00022_embed1D '' A) = TINT_DEF_00022_embed1D '' (A1 ∩ A) := by
        rw [hB_eq]; ext z; exact ⟨fun ⟨⟨x, h1, hxz⟩, ⟨y, h2, hyz⟩⟩ => ⟨x, ⟨h1, by
            have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ h2⟩, hxz⟩,
          fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, ⟨x, h2, hxz⟩⟩⟩
      have hD : B \ (TINT_DEF_00022_embed1D '' A) = TINT_DEF_00022_embed1D '' (A1 \ A) := by
        rw [hB_eq]; ext z; exact ⟨fun ⟨⟨x, h1, hxz⟩, hn⟩ => ⟨x, ⟨h1, fun h2 => hn ⟨x, h2, hxz⟩⟩, hxz⟩,
          fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, fun ⟨y, hy, hyz⟩ => h2 (by
            have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ hy)⟩⟩
      rw [hI, hD, hB_eq]; exact hA A1
    · intro hA A1
      have hI : TINT_DEF_00022_embed1D '' (A1 ∩ A) =
          (TINT_DEF_00022_embed1D '' A1) ∩ (TINT_DEF_00022_embed1D '' A) := by
        ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, ⟨x, h2, hxz⟩⟩,
          fun ⟨⟨x, h1, hxz⟩, ⟨y, h2, hyz⟩⟩ => ⟨x, ⟨h1, by
            have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ h2⟩, hxz⟩⟩
      have hD : TINT_DEF_00022_embed1D '' (A1 \ A) =
          (TINT_DEF_00022_embed1D '' A1) \ (TINT_DEF_00022_embed1D '' A) := by
        ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, fun ⟨y, hy, hyz⟩ => h2 (by
            have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ hy)⟩,
          fun ⟨⟨x, h1, hxz⟩, hn⟩ => ⟨x, ⟨h1, fun h2 => hn ⟨x, h2, hxz⟩⟩, hxz⟩⟩
      change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' A1) =
        (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A1 ∩ A)) +
        (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A1 \ A))
      rw [hI, hD]; exact hA (TINT_DEF_00022_embed1D '' A1)
  have hpre_eq : ∀ (E : Set (Fin 1 → ℝ)), TINT_DEF_00022_embed1D '' { x : ℝ | TINT_DEF_00022_embed1D x ∈ E } = E :=
    fun E => by
      ext z; exact ⟨fun ⟨x, hx, hxz⟩ => hxz ▸ hx, fun hz => ⟨z 0, by
        have : TINT_DEF_00022_embed1D (z 0) = z := funext fun i => by fin_cases i; rfl
        rwa [Set.mem_setOf_eq, this], funext fun i => by fin_cases i; rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_; rintro _ ⟨s, hs, rfl⟩
    let s1 : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00022_lebesgueSigma 1) :=
      { toFun := fun y => s (y 0)
        nonneg := fun y => s.nonneg (y 0)
        measurable := fun r => by
          have heq : { y : Fin 1 → ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (s (y 0)) } =
              TINT_DEF_00022_embed1D '' { x : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (s x) } := by
            ext y; exact ⟨fun hy => ⟨y 0, hy, funext fun i => by fin_cases i; rfl⟩,
              fun ⟨x, hx, hxy⟩ => by
                have hy0 : y 0 = x := congrFun hxy.symm 0
                change TINT_DEF_00015_ExtReal.finite r < .finite (s (y 0))
                rwa [hy0]⟩
          rw [heq]; exact (hmem_iff _).mp (s.measurable r)
        finite_range := s.finite_range.subset fun _ ⟨y, hy⟩ => ⟨y 0, hy⟩ }
    have hs1_le : ∀ y, s1.toNNFun y ≤ g (y 0) := fun y => hs (y 0)
    have hint_eq : TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D s =
        TINT_DEF_00025_simpleIntegral (TINT_DEF_00022_lebesgueMeasure 1) s1 := by
      unfold TINT_DEF_00025_simpleIntegral
      have hrg : s.canonicalValues = s1.canonicalValues := by
        ext c
        rw [show (c ∈ s.canonicalValues) ↔ c ∈ Set.range s.toFun from s.finite_range.mem_toFinset,
            show (c ∈ s1.canonicalValues) ↔ c ∈ Set.range s1.toFun from s1.finite_range.mem_toFinset]
        exact ⟨fun ⟨x, hx⟩ => ⟨TINT_DEF_00022_embed1D x, hx⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩
      rw [hrg]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      have hlev : s1.fiber c = TINT_DEF_00022_embed1D '' s.fiber c := by
        ext y; exact ⟨fun hy => ⟨y 0, hy, funext fun i => by fin_cases i; rfl⟩,
          fun ⟨x, hx, hxy⟩ => by
            have hy0 : y 0 = x := congrFun hxy.symm 0
            change s (y 0) = c; rwa [hy0]⟩
      rw [hlev]; rfl
    rw [hint_eq]
    exact le_nnSup ⟨s1, hs1_le, rfl⟩
  · refine nnSup_le ?_; rintro _ ⟨s1, hs1, rfl⟩
    let s : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
      { toFun := fun x => s1 (TINT_DEF_00022_embed1D x)
        nonneg := fun x => s1.nonneg (TINT_DEF_00022_embed1D x)
        measurable := fun r => (hmem_iff _).mpr (by
          have hseq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (s1 (TINT_DEF_00022_embed1D x)) } =
              { x : ℝ | TINT_DEF_00022_embed1D x ∈ { y : Fin 1 → ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (s1 y) } } := rfl
          rw [hseq, hpre_eq]; exact s1.measurable r)
        finite_range := s1.finite_range.subset fun _ ⟨x, hx⟩ => ⟨TINT_DEF_00022_embed1D x, hx⟩ }
    have hs_le : ∀ x, s.toNNFun x ≤ g x := fun x => hs1 (TINT_DEF_00022_embed1D x)
    have hint_eq : TINT_DEF_00025_simpleIntegral (TINT_DEF_00022_lebesgueMeasure 1) s1 =
        TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D s := by
      unfold TINT_DEF_00025_simpleIntegral
      have hrg : s1.canonicalValues = s.canonicalValues := by
        ext c
        rw [show (c ∈ s1.canonicalValues) ↔ c ∈ Set.range s1.toFun from s1.finite_range.mem_toFinset,
            show (c ∈ s.canonicalValues) ↔ c ∈ Set.range s.toFun from s.finite_range.mem_toFinset]
        exact ⟨fun ⟨y, hy⟩ => ⟨y 0, by
          have : TINT_DEF_00022_embed1D (y 0) = y := funext fun i => by fin_cases i; rfl
          simpa [s, this] using hy⟩, fun ⟨x, hx⟩ => ⟨TINT_DEF_00022_embed1D x, hx⟩⟩
      rw [hrg]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      change TINT_DEF_00022_lebesgueMeasure 1 (TINT_DEF_00025_levelSet s1 c) =
        TINT_DEF_00022_lebesgueMeasure 1 (TINT_DEF_00022_embed1D '' TINT_DEF_00025_levelSet s c)
      congr 1; exact (hpre_eq (TINT_DEF_00025_levelSet s1 c)).symm
    rw [hint_eq]
    exact le_nnSup ⟨s, hs_le, rfl⟩

private lemma l1Integral1D_eq_n1 (f : ℝ → TINT_DEF_00015_ExtReal) :
    TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D f =
    TINT_DEF_00028_l1Integral (TINT_DEF_00022_lebesgueMeasure 1) (fun y => f (y 0)) := by
  unfold TINT_DEF_00028_l1Integral
  rw [nnIntegral1D_eq_n1 (fun x => extPosPart (f x)),
      nnIntegral1D_eq_n1 (fun x => extNegPart (f x))]

private lemma indef_integral_deriv_ae_1d {a b : ℝ} (_hab : a < b)
    {f : ℝ → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc a b) x))) :
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b →
        HasDerivAt (fun t => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a t) f)
          (extToReal (f x)) x) := by
  let fI : ℝ → TINT_DEF_00015_ExtReal := fun x =>
    TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc a b) x)
  let f1 : (Fin 1 → ℝ) → TINT_DEF_00015_ExtReal := fun y => fI (y 0)
  have hmem_n1 : ∀ A : Set ℝ,
      A ∈ TINT_DEF_00022_lebesgueSigma1D.sets →
      (TINT_DEF_00022_embed1D '' A) ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := fun A hA B => by
    let A1 : Set ℝ := { x | TINT_DEF_00022_embed1D x ∈ B }
    have hB_eq : B = TINT_DEF_00022_embed1D '' A1 := by
      ext z; exact ⟨fun hz => ⟨z 0, by
        have : TINT_DEF_00022_embed1D (z 0) = z := funext fun i => by fin_cases i; rfl
        simpa [A1, this] using hz, funext fun i => by fin_cases i; rfl⟩,
        fun ⟨x, hx, hxz⟩ => hxz ▸ hx⟩
    have hI : B ∩ (TINT_DEF_00022_embed1D '' A) = TINT_DEF_00022_embed1D '' (A1 ∩ A) := by
      rw [hB_eq]; ext z; exact ⟨fun ⟨⟨x, h1, hxz⟩, ⟨y, h2, hyz⟩⟩ => ⟨x, ⟨h1, by
          have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ h2⟩, hxz⟩,
        fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, ⟨x, h2, hxz⟩⟩⟩
    have hD : B \ (TINT_DEF_00022_embed1D '' A) = TINT_DEF_00022_embed1D '' (A1 \ A) := by
      rw [hB_eq]; ext z; exact ⟨fun ⟨⟨x, h1, hxz⟩, hn⟩ => ⟨x, ⟨h1, fun h2 => hn ⟨x, h2, hxz⟩⟩, hxz⟩,
        fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, fun ⟨y, hy, hyz⟩ => h2 (by
          have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ hy)⟩⟩
    rw [hI, hD, hB_eq]; exact hA A1
  have hf1_m : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma 1) f1 := fun r => by
    have heq : { y : Fin 1 → ℝ | TINT_DEF_00015_ExtReal.finite r < f1 y } =
        TINT_DEF_00022_embed1D '' { x : ℝ | TINT_DEF_00015_ExtReal.finite r < fI x } := by
      ext y; exact ⟨fun hy => ⟨y 0, hy, funext fun i => by fin_cases i; rfl⟩,
        fun ⟨x, hx, hxy⟩ => by
          have hy0 : y 0 = x := congrFun hxy.symm 0
          change TINT_DEF_00015_ExtReal.finite r < fI (y 0)
          rwa [hy0]⟩
    rw [heq]; exact hmem_n1 _ (hf.1 r)
  have hf1_loc : TINT_DEF_00040_InL1Loc f1 := by
    classical
    refine ⟨hf1_m, fun k => ?_⟩
    have hI_fin : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (fI x)) < posInf :=
      (TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D fI).mp hf |>.2
    refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null (TINT_DEF_00022_lebesgueMeasure 1)
      (fun y => extAbs (f1 y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((k + 1 : ℕ) : ℝ)) y)
      (fun y => extAbs (fI (y 0)))).1
      (fun y => by
        by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((k + 1 : ℕ) : ℝ)
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]; exact le_rfl
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _)) ?_
    rwa [← nnIntegral1D_eq_n1 (fun x => extAbs (fI x))]
  have hcor := (TINT_COR_00017_indefinite_integral_deriv_ae hf1_loc a).2
  obtain ⟨Z, hZm, hZ0, hZc⟩ := hcor
  let Z0 : Set ℝ := { x : ℝ | TINT_DEF_00022_embed1D x ∈ Z }
  have hZ0_img : TINT_DEF_00022_embed1D '' Z0 = Z := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨y 0, by
      have : TINT_DEF_00022_embed1D (y 0) = y := funext fun i => by fin_cases i; rfl
      simpa [Z0, this] using hy, funext fun i => by fin_cases i; rfl⟩⟩
  have hZ0_m : Z0 ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun A => by
    have hI : TINT_DEF_00022_embed1D '' (A ∩ Z0) = (TINT_DEF_00022_embed1D '' A) ∩ Z := by
      rw [← hZ0_img]; ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, ⟨x, h2, hxz⟩⟩,
        fun ⟨⟨x, h1, hxz⟩, ⟨y, h2, hyz⟩⟩ => ⟨x, ⟨h1, by
          have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ h2⟩, hxz⟩⟩
    have hD : TINT_DEF_00022_embed1D '' (A \ Z0) = (TINT_DEF_00022_embed1D '' A) \ Z := by
      rw [← hZ0_img]; ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, fun ⟨y, hy, hyz⟩ => h2 (by
          have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ hy)⟩,
        fun ⟨⟨x, h1, hxz⟩, hn⟩ => ⟨x, ⟨h1, fun h2 => hn ⟨x, h2, hxz⟩⟩, hxz⟩⟩
    change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' A) =
      (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∩ Z0)) +
      (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A \ Z0))
    rw [hI, hD]; exact hZm (TINT_DEF_00022_embed1D '' A)
  have hZ0_0 : TINT_DEF_00022_lebesgueMeasure1D Z0 = 0 := by
    change TINT_DEF_00022_lebesgueMeasure 1 (TINT_DEF_00022_embed1D '' Z0) = 0
    rwa [hZ0_img]
  have hab_n := lebesgue1D_pair_null a b
  refine ⟨Z0 ∪ {a, b}, TINT_DEF_00022_lebesgueSigma1D.union_mem hZ0_m hab_n.1,
    le_antisymm (le_trans (lebesgue1D_union_le Z0 {a, b}) (by
      change TINT_DEF_00022_lebesgueMeasure1D Z0 + TINT_DEF_00022_lebesgueMeasure1D {a, b} ≤ 0
      rw [hZ0_0, hab_n.2, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
    fun x hx hxI => ?_⟩
  have hxZ : TINT_DEF_00022_embed1D x ∉ Z := fun h => hx (Or.inl h)
  have hxa : x ≠ a := fun h => hx (Or.inr (Or.inl h))
  have hxb : x ≠ b := fun h => hx (Or.inr (Or.inr h))
  have hxO : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩
  have hd := hZc (TINT_DEF_00022_embed1D x) hxZ
  have hfx : f1 (TINT_DEF_00022_embed1D x) = f x := by
    dsimp only [f1, fI, TINT_DEF_00022_embed1D]
    change TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc a b) x) = f x
    cases f x with
    | finite r => simp [extIndicator, TINT_DEF_00024_indicator, hxI, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    | posInf => simp [extIndicator, TINT_DEF_00024_indicator, hxI, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    | negInf => simp [extIndicator, TINT_DEF_00024_indicator, hxI, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  dsimp only at hd
  rw [hfx] at hd
  have hev : (fun t => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a t) f) =ᶠ[nhds x]
      (fun t => if a ≤ t then TINT_DEF_00028_l1IntegralOn (TINT_DEF_00022_lebesgueMeasure 1)
          { y : Fin 1 → ℝ | a ≤ y 0 ∧ y 0 ≤ t } f1
        else -TINT_DEF_00028_l1IntegralOn (TINT_DEF_00022_lebesgueMeasure 1)
          { y : Fin 1 → ℝ | t ≤ y 0 ∧ y 0 ≤ a } f1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hxO] with t ht
    rw [if_pos (le_of_lt ht.1)]
    unfold TINT_DEF_00028_l1IntegralOn
    rw [l1Integral1D_eq_n1]
    congr 1; funext y
    by_cases hy : a ≤ y 0 ∧ y 0 ≤ t
    · have hyI : y 0 ∈ Set.Icc a b := ⟨hy.1, le_trans hy.2 (le_of_lt ht.2)⟩
      simp only [f1, fI, extIndicator, TINT_DEF_00024_indicator, if_pos (show y 0 ∈ Set.Icc a t from hy),
        if_pos hyI, if_pos (show y ∈ { y : Fin 1 → ℝ | a ≤ y 0 ∧ y 0 ≤ t } from hy)]
      cases f (y 0) with
      | finite r => simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      | posInf => simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      | negInf => simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    · simp only [extIndicator, TINT_DEF_00024_indicator,
        if_neg (show y 0 ∉ Set.Icc a t from hy),
        if_neg (show y ∉ { y : Fin 1 → ℝ | a ≤ y 0 ∧ y 0 ≤ t } from hy),
        TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      cases f (y 0) <;> cases f1 y <;> simp
  exact hd.congr_of_eventuallyEq hev

/-! ## `TINT-THM-00056` — Teorema Fundamental del Cálculo completo de Lebesgue (1904–1905) -/

open scoped Classical in
/-- `TINT-THM-00056`: Caracterización exacta de `AC([a, b])` como primitivas de funciones
`ℒ¹([a, b], λ₁)` (`(a) ↔ (b) ↔ (c)`) e igualdad exacta de la variación total
`T_F(x) = ∫_{[a, x]} |F'| dλ₁` (con recíproco para `F ∈ C([a, b]) ∩ BV([a, b])`). -/
theorem TINT_THM_00056_lebesgue_ftc {a b : ℝ} (hab : a < b) (F : ℝ → ℝ) :
    let fp : ℝ → ℝ := fun x =>
      if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt F L x } then deriv F x else 0
    ((TINT_DEF_00045_IsACOnIcc a b F ↔
        ∃ f : ℝ → TINT_DEF_00015_ExtReal,
          TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
            (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc a b) x)) ∧
          (∀ x ∈ Set.Icc a b,
            F x = F a + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) f)) ∧
      (∀ f : ℝ → TINT_DEF_00015_ExtReal,
        TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
          (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc a b) x)) →
        (∀ x ∈ Set.Icc a b,
          F x = F a + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) f) →
        TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
          (fun x => x ∈ Set.Icc a b → HasDerivAt F (extToReal (f x)) x)) ∧
      (TINT_DEF_00045_IsACOnIcc a b F ↔
        TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
          (fun x => x ∈ Set.Icc a b → ∃ L : ℝ, HasDerivAt F L x) ∧
        TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D (ofRealFun fp) ∧
        ∀ x ∈ Set.Icc a b,
          F x - F a = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun fp))) ∧
    ((TINT_DEF_00045_IsACOnIcc a b F →
        ∀ x ∈ Set.Icc a b,
          ofReal (TINT_DEF_00044_varCum a F x) =
            TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (fun t => ofReal |fp t|)) ∧
      (ContinuousOn F (Set.Icc a b) → TINT_DEF_00011_IsBV hab F →
        ofReal (TINT_DEF_00011_totalVar a b F) =
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun t => ofReal |fp t|) →
        TINT_DEF_00045_IsACOnIcc a b F)) := by
  classical
  intro fp
  have hfp_eq_ind : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator (Set.Icc a b) x)) =
      ofRealFun fp := funext fun x => by
    by_cases hx : x ∈ Set.Icc a b
    · simp only [ofRealFun, extIndicator, TINT_DEF_00024_indicator, if_pos hx, TINT_CNV_00002_mulMeasure,
        TINT_DEF_00015_mulPartial, mul_one]
    · simp only [ofRealFun, fp, extIndicator, TINT_DEF_00024_indicator, if_neg hx, TINT_CNV_00002_mulMeasure,
        TINT_DEF_00015_mulPartial, mul_zero]
      have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := fun h => hx h.1
      rw [if_neg hnot]
  have hb_imp_d : ∀ f : ℝ → TINT_DEF_00015_ExtReal,
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc a b) x)) →
      (∀ x ∈ Set.Icc a b,
        F x = F a + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) f) →
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → HasDerivAt F (extToReal (f x)) x) := fun f hf hFeq => by
    obtain ⟨Z, hZm, hZ0, hZc⟩ := indef_integral_deriv_ae_1d hab hf
    have hab_n := lebesgue1D_pair_null a b
    refine ⟨Z ∪ {a, b}, TINT_DEF_00022_lebesgueSigma1D.union_mem hZm hab_n.1,
      le_antisymm (le_trans (lebesgue1D_union_le Z {a, b}) (by
        change TINT_DEF_00022_lebesgueMeasure1D Z + TINT_DEF_00022_lebesgueMeasure1D {a, b} ≤ 0
        rw [hZ0, hab_n.2, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
      fun x hx hxI => ?_⟩
    have hxZ : x ∉ Z := fun h => hx (Or.inl h)
    have hxa : x ≠ a := fun h => hx (Or.inr (Or.inl h))
    have hxb : x ≠ b := fun h => hx (Or.inr (Or.inr h))
    have hxO : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩
    have hGd := (hasDerivAt_const x (F a)).add (hZc x hxZ hxI)
    rw [zero_add] at hGd
    have hev : F =ᶠ[nhds x] fun t =>
        F a + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a t) f :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxO) fun t ht => hFeq t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact hGd.congr_of_eventuallyEq hev
  have ha_imp_c_gen : ∀ (G0 : ℝ → ℝ),
      let G0p : ℝ → ℝ := fun x => if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt G0 L x } then deriv G0 x else 0
      TINT_DEF_00045_IsACOnIcc a b G0 →
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → ∃ L : ℝ, HasDerivAt G0 L x) ∧
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D (ofRealFun G0p) ∧
      ∀ x ∈ Set.Icc a b,
        G0 x - G0 a = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun G0p) := fun G0 => by
    intro G0p hAC
    have hG0p_eq_ind : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun G0p x) (extIndicator (Set.Icc a b) x)) =
        ofRealFun G0p := funext fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · simp only [ofRealFun, extIndicator, TINT_DEF_00024_indicator, if_pos hx, TINT_CNV_00002_mulMeasure,
          TINT_DEF_00015_mulPartial, mul_one]
      · simp only [ofRealFun, G0p, extIndicator, TINT_DEF_00024_indicator, if_neg hx, TINT_CNV_00002_mulMeasure,
          TINT_DEF_00015_mulPartial, mul_zero]
        have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt G0 L x } := fun h => hx h.1
        rw [if_neg hnot]
    have hbv := (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab G0).2 hAC |>.2.2
    have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hbv
    have hG0p_abs_eq : (fun x => extAbs (ofRealFun G0p x)) =
        fun x => ofReal |G0p x| * TINT_DEF_00024_nnIndicator (Set.Icc a b) x := funext fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, extAbs_ofRealFun_eq]
      · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt G0 L x } := fun h => hx h.1
        simp only [extAbs_ofRealFun_eq, G0p, TINT_DEF_00024_nnIndicator, if_neg hx, if_neg hnot, mul_zero,
          abs_zero, ofReal_zero_ftc]
    have htv_nn : 0 ≤ TINT_DEF_00011_totalVar a b G0 := totalVar_nonneg_ftc hab hbv
    have hfp_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D (ofRealFun G0p) :=
      (TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D (ofRealFun G0p)).mpr
        ⟨h54.2.2.1, by
          rw [hG0p_abs_eq]
          exact lt_of_le_of_lt h54.2.2.2.1 (by rw [ofReal_of_nonneg htv_nn]; trivial)⟩
    have hfp_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun G0p x) (extIndicator (Set.Icc a b) x)) := by
      rwa [hG0p_eq_ind]
    let G : ℝ → ℝ := fun x => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun G0p)
    have hG_ac : TINT_DEF_00045_IsACOnIcc a b G := by
      simpa [G] using (TINT_PRO_00052_lebesgue_integral_ac hab hfp_L1I).2 0
    have hG_d := indef_integral_deriv_ae_1d hab hfp_L1I
    have hH_ac : TINT_DEF_00045_IsACOnIcc a b (fun x => G0 x - G x) := by
      have heq : (fun x => G0 x - G x) = fun x => 1 * G0 x + (-1) * G x := funext fun x => by ring
      rw [heq]; exact ((TINT_PRO_00051_ac_algebra_and_closed_banach hab).1 G0 G hAC hG_ac).1 1 (-1)
    have hH_d0 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → HasDerivAt (fun t => G0 t - G t) 0 x) := by
      obtain ⟨ZG, hZGm, hZG0, hZGc⟩ := hG_d
      refine ⟨{ x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt G0 L x } ∪ ZG,
        TINT_DEF_00022_lebesgueSigma1D.union_mem h54.1 hZGm,
        le_antisymm (le_trans (lebesgue1D_union_le _ _) (by
          change TINT_DEF_00022_lebesgueMeasure1D _ + TINT_DEF_00022_lebesgueMeasure1D _ ≤ 0
          rw [h54.2.1, hZG0, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
        fun x hx hxI => ?_⟩
      have hxNF : x ∉ { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt G0 L x } := fun h => hx (Or.inl h)
      have hxZG : x ∉ ZG := fun h => hx (Or.inr h)
      obtain ⟨L, hL⟩ := not_not.mp (fun h => hxNF ⟨hxI, h⟩)
      have hfp_x : extToReal (ofRealFun G0p x) = L := by
        have hm : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt G0 L x } := ⟨hxI, hxNF⟩
        simp only [ofRealFun, extToReal, G0p, hm, ↓reduceIte, hL.deriv]
      have hGd : HasDerivAt G L x := hfp_x ▸ hZGc x hxZG hxI
      exact (hL.sub hGd).congr_deriv (sub_self L)
    have hGa : G a = 0 := by
      dsimp only [G]; unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
      have hnull : ∀ (g : ℝ → TINT_DEF_00015_NNExtReal),
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D {a} g = 0 := fun g =>
        (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D g g).2.2.2 {a}
          (lebesgue1D_singleton a).1 (lebesgue1D_singleton a).2
      have h1 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun G0p x) (extIndicator (Set.Icc a a) x))) = 0 := by
        rw [Set.Icc_self, extPosPart_mul_extIndicator_ofReal G0p {a}]; exact hnull _
      have h2 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun G0p x) (extIndicator (Set.Icc a a) x))) = 0 := by
        rw [Set.Icc_self, extNegPart_mul_extIndicator_ofReal G0p {a}]; exact hnull _
      rw [h1, h2]; simp
    have hconst := (TINT_COR_00020_const_of_lusinN_and_deriv_zero_ae hab (fun x => G0 x - G x)).2 hH_ac hH_d0
    refine ⟨⟨{ x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt G0 L x }, h54.1, h54.2.1,
      fun x hx hxI => by by_contra h; exact hx ⟨hxI, h⟩⟩, hfp_L1, fun x hx => ?_⟩
    have := hconst x hx; rw [hGa, sub_zero] at this; linarith
  have ha_imp_c := ha_imp_c_gen F
  have hb_imp_a : ∀ f : ℝ → TINT_DEF_00015_ExtReal,
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc a b) x)) →
      (∀ x ∈ Set.Icc a b,
        F x = F a + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) f) →
      TINT_DEF_00045_IsACOnIcc a b F := fun f hf hFeq => by
    have hG := (TINT_PRO_00052_lebesgue_integral_ac hab hf).2 (F a)
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := hG ε hε
    refine ⟨δ, hδ, fun m u v hI hdisj hsum => ?_⟩
    have hcongr : ∑ j : Fin m, |F (v j) - F (u j)| =
        ∑ j : Fin m, |(F a + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (v j)) f) -
          (F a + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (u j)) f)| :=
      Finset.sum_congr rfl fun j _ => by
        rw [hFeq (v j) ⟨le_trans (hI j).1 (le_of_lt (hI j).2.1), (hI j).2.2⟩,
            hFeq (u j) ⟨(hI j).1, le_trans (le_of_lt (hI j).2.1) (hI j).2.2⟩]
    rw [hcongr]; exact hδc m u v hI hdisj hsum
  refine ⟨⟨⟨fun hAC => ⟨ofRealFun fp, hfp_eq_ind.symm ▸ (ha_imp_c hAC).2.1,
      fun x hx => by linarith [(ha_imp_c hAC).2.2 x hx]⟩,
    fun ⟨f, hf, hFeq⟩ => hb_imp_a f hf hFeq⟩, hb_imp_d,
    ⟨ha_imp_c, fun ⟨_, hfp_L1, hFeq⟩ => hb_imp_a (ofRealFun fp) (hfp_eq_ind.symm ▸ hfp_L1)
      (fun x hx => by linarith [hFeq x hx])⟩⟩, ?_, ?_⟩
  · -- Parte (2a): `T_F(x) = ∫_{[a, x]} |F'| dλ₁`
    intro hAC x hx
    have hbv := (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab F).2 hAC |>.2.2
    have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hbv
    have hT_ac := (TINT_PRO_00051_ac_iff_varCum_and_jordan hab hbv).1.mp hAC
    have hT_ftc := ha_imp_c_gen (TINT_DEF_00044_varCum a F) hT_ac
    have hTa : TINT_DEF_00044_varCum a F a = 0 := TINT_DEF_00011_totalVar_self a F
    have hTeq : TINT_DEF_00044_varCum a F x =
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x)
          (ofRealFun (fun t => if t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_varCum a F) L t }
            then deriv (TINT_DEF_00044_varCum a F) t else 0)) := by
      linarith [hT_ftc.2.2 x hx]
    have hT_bv : TINT_DEF_00011_IsBV hab (TINT_DEF_00044_varCum a F) :=
      (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab _).2 hT_ac |>.2.2
    have h54T := TINT_THM_00054_bv_diff_and_var_deriv hab hT_bv
    have hae_eq : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun t => TINT_CNV_00002_mulMeasure
            (ofRealFun (fun t => if t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_varCum a F) L t }
              then deriv (TINT_DEF_00044_varCum a F) t else 0) t)
            (extIndicator (Set.Icc a x) t) =
          TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc a x) t)) := by
      obtain ⟨ZT, hZTm, hZT0, hZTc⟩ := h54.2.2.2.2
      refine ⟨{ t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L t } ∪ ZT,
        TINT_DEF_00022_lebesgueSigma1D.union_mem h54.1 hZTm,
        le_antisymm (le_trans (lebesgue1D_union_le _ _) (by
          change TINT_DEF_00022_lebesgueMeasure1D _ + TINT_DEF_00022_lebesgueMeasure1D _ ≤ 0
          rw [h54.2.1, hZT0, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
        fun t ht => ?_⟩
      by_cases htx : t ∈ Set.Icc a x
      · have htI : t ∈ Set.Icc a b := ⟨htx.1, le_trans htx.2 hx.2⟩
        have htNF : t ∉ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L t } := fun h => ht (Or.inl h)
        have htZT : t ∉ ZT := fun h => ht (Or.inr h)
        have hdT := hZTc t htZT htI
        have hm1 : t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_varCum a F) L t } :=
          ⟨htI, fun h => h.2 ⟨|deriv F t|, hdT⟩⟩
        have hm2 : t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L t } := ⟨htI, htNF⟩
        simp only [extIndicator, TINT_DEF_00024_indicator, if_pos htx, ofRealFun,
          TINT_CNV_00002_mulMeasure, hm1, hm2, fp, ↓reduceIte, hdT.deriv]
      · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg htx, TINT_CNV_00002_mulMeasure,
          TINT_DEF_00015_mulPartial, ofRealFun]
        simp
    have hL1_lhs : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun t => TINT_CNV_00002_mulMeasure
          (ofRealFun (fun t => if t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_varCum a F) L t }
            then deriv (TINT_DEF_00044_varCum a F) t else 0) t)
          (extIndicator (Set.Icc a x) t)) :=
      ⟨(TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D (fun r => h54T.2.2.1 r)
          (extMeasurable_extIndicator_ftc (lebesgue1D_Icc_mem_and_vol hx.1).1)).2.2.1,
       lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => by
         rw [congrFun (extPosPart_mul_extIndicator_ofReal _ (Set.Icc a x)) t]
         simp only [extPosPart, ofRealFun]
         by_cases ht : t ∈ Set.Icc a x
         · simp only [TINT_DEF_00024_nnIndicator, if_pos ht, mul_one, ofReal_of_nonneg (le_max_right _ _)]
           exact le_rfl
         · simp only [TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _)
         hT_ftc.2.1.2.1,
       lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => by
         rw [congrFun (extNegPart_mul_extIndicator_ofReal _ (Set.Icc a x)) t]
         simp only [extNegPart, ofRealFun]
         by_cases ht : t ∈ Set.Icc a x
         · simp only [TINT_DEF_00024_nnIndicator, if_pos ht, mul_one, ofReal_of_nonneg (le_max_right _ _)]
           exact le_rfl
         · simp only [TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _)
         hT_ftc.2.1.2.2⟩
    have hreal_eq : TINT_DEF_00044_varCum a F x =
        (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (fun t => ofReal |fp t|)).toReal := by
      have hm_abs : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (ofRealFun (fun t => |fp t|)) := by
        intro r
        have hm0 := (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D (fun q => h54.2.2.1 q) (fun q => h54.2.2.1 q)).2.2.2.1 r
        exact hm0
      have hinv := (TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hL1_lhs
        (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hm_abs
          (extMeasurable_extIndicator_ftc (lebesgue1D_Icc_mem_and_vol hx.1).1)).2.2.1
        (by obtain ⟨Z, hZm, hZ0, hZc⟩ := hae_eq; exact ⟨Z, hZm, hZ0, fun t ht => (hZc t ht).symm⟩)).2
      rw [hTeq]; change TINT_DEF_00028_l1Integral _ _ = _; rw [← hinv]
      unfold TINT_DEF_00028_l1Integral TINT_DEF_00026_nnIntegralOn
      have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc a x) t))) = 0 := by
        rw [extNegPart_mul_extIndicator_ofReal]
        have hz : (fun t => ofReal (max (-|fp t|) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a x) t) = fun _ => 0 :=
          funext fun t => by rw [max_eq_right (neg_nonpos.mpr (abs_nonneg _)), ofReal_zero_ftc, zero_mul]
        rw [hz]; exact nnIntegral_zero_ftc _
      have hpos_eq : (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc a x) t))) =
          fun t => ofReal |fp t| * TINT_DEF_00024_nnIndicator (Set.Icc a x) t := by
        rw [extPosPart_mul_extIndicator_ofReal]
        exact funext fun t => by rw [max_eq_left (abs_nonneg _)]
      rw [hpos_eq, hneg0]; change _ - (0 : TINT_DEF_00015_NNExtReal).toReal = _; rw [show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl, sub_zero]
    have hfin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (fun t => ofReal |fp t|) < posInf :=
      lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => by
        by_cases ht : t ∈ Set.Icc a x
        · have htb : t ∈ Set.Icc a b := ⟨ht.1, le_trans ht.2 hx.2⟩
          simp only [TINT_DEF_00024_nnIndicator, if_pos ht, if_pos htb, mul_one]; exact le_rfl
        · simp only [TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _)
        (lt_of_le_of_lt h54.2.2.2.1 (by
          rw [ofReal_of_nonneg (totalVar_nonneg_ftc hab hbv)]; trivial))
    obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
    rw [hreal_eq, hreq]; exact ofReal_of_nonneg hr
  · -- Parte (2b): Recíproco `F ∈ C ∩ BV ∧ V_a^b(F) = ∫_{[a, b]} |F'| ⇒ F ∈ AC`
    intro _ hbv hVeq
    have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hbv
    have hfp_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) x) (extIndicator (Set.Icc a b) x)) := by
      have hm_abs : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (ofRealFun (fun t => |fp t|)) :=
        fun r => (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D h54.2.2.1 h54.2.2.1).2.2.2.1 r
      refine ⟨(TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hm_abs
          (extMeasurable_extIndicator_ftc (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1)).2.2.1, ?_, ?_⟩
      · rw [extPosPart_mul_extIndicator_ofReal]
        have : (fun x => ofReal (max |fp x| 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) =
            fun x => ofReal |fp x| * TINT_DEF_00024_nnIndicator (Set.Icc a b) x :=
          funext fun x => by rw [max_eq_left (abs_nonneg _)]
        rw [this]; refine lt_of_le_of_lt h54.2.2.2.1 ?_
        rw [ofReal_of_nonneg (totalVar_nonneg_ftc hab hbv)]; trivial
      · rw [extNegPart_mul_extIndicator_ofReal]
        have hz : (fun x => ofReal (max (-|fp x|) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) = fun _ => 0 :=
          funext fun x => by rw [max_eq_right (neg_nonpos.mpr (abs_nonneg _)), ofReal_zero_ftc, zero_mul]
        rw [hz, nnIntegral_zero_ftc]; trivial
    let Iabs : ℝ → ℝ := fun x =>
      (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (fun t => ofReal |fp t|)).toReal
    have hIabs_eq : ∀ x ∈ Set.Icc a b,
        Iabs x = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun (fun t => |fp t|)) :=
      fun x _ => by
        unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral Iabs
        have hpos : (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc a x) t))) =
            fun t => ofReal |fp t| * TINT_DEF_00024_nnIndicator (Set.Icc a x) t := by
          rw [extPosPart_mul_extIndicator_ofReal]
          exact funext fun t => by rw [max_eq_left (abs_nonneg _)]
        have hneg : (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc a x) t))) =
            fun _ => 0 := by
          rw [extNegPart_mul_extIndicator_ofReal]
          exact funext fun t => by rw [max_eq_right (neg_nonpos.mpr (abs_nonneg _)), ofReal_zero_ftc, zero_mul]
        rw [hpos, hneg, nnIntegral_zero_ftc]
        change (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (fun t => ofReal |fp t|)).toReal =
          (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (fun t => ofReal |fp t|)).toReal -
          (0 : TINT_DEF_00015_NNExtReal).toReal
        rw [show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl, sub_zero]
    have hIabs_ac : TINT_DEF_00045_IsACOnIcc a b Iabs := by
      have hG := (TINT_PRO_00052_lebesgue_integral_ac hab hfp_L1I).2 0
      intro ε hε; obtain ⟨δ, hδ, hδc⟩ := hG ε hε
      refine ⟨δ, hδ, fun m u v hI hdisj hsum => ?_⟩
      have hcongr : ∑ j : Fin m, |Iabs (v j) - Iabs (u j)| =
          ∑ j : Fin m, |(0 + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (v j)) (ofRealFun (fun t => |fp t|))) -
            (0 + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (u j)) (ofRealFun (fun t => |fp t|)))| :=
        Finset.sum_congr rfl fun j _ => by
          rw [zero_add, zero_add,
              hIabs_eq (v j) ⟨le_trans (hI j).1 (le_of_lt (hI j).2.1), (hI j).2.2⟩,
              hIabs_eq (u j) ⟨(hI j).1, le_trans (le_of_lt (hI j).2.1) (hI j).2.2⟩]
      rw [hcongr]; exact hδc m u v hI hdisj hsum
    have hr_mono : MonotoneOn (fun x => TINT_DEF_00044_varCum a F x - Iabs x) (Set.Icc a b) := by
      intro u hu v hv huv
      rcases eq_or_lt_of_le huv with rfl | huv'
      · exact le_rfl
      have hbv_uv : TINT_DEF_00011_IsBV huv' F := by
        rcases eq_or_lt_of_le hu.1 with rfl | hau
        · rcases eq_or_lt_of_le hv.2 with rfl | hvb
          · exact hbv
          · exact (TINT_PRO_00018_interval_additivity huv' hvb hbv).1
        · have h1 := (TINT_PRO_00018_interval_additivity hau (lt_of_lt_of_le huv' hv.2) hbv).2.1
          rcases eq_or_lt_of_le hv.2 with rfl | hvb
          · exact h1
          · exact (TINT_PRO_00018_interval_additivity huv' hvb h1).1
      have hT_sub : TINT_DEF_00044_varCum a F v - TINT_DEF_00044_varCum a F u = TINT_DEF_00011_totalVar u v F := by
        unfold TINT_DEF_00044_varCum
        rcases eq_or_lt_of_le hu.1 with rfl | hau
        · rw [TINT_DEF_00011_totalVar_self, sub_zero]
        · have hbv_v : TINT_DEF_00011_IsBV (lt_of_lt_of_le hau (le_of_lt huv')) F := by
            rcases eq_or_lt_of_le hv.2 with rfl | hvb
            · exact hbv
            · exact (TINT_PRO_00018_interval_additivity (lt_of_lt_of_le hau (le_of_lt huv')) hvb hbv).1
          linarith [(TINT_PRO_00018_interval_additivity hau huv' hbv_v).2.2]
      have h54uv := TINT_THM_00054_bv_diff_and_var_deriv huv' hbv_uv
      have hI_sub : Iabs v - Iabs u =
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (ofRealFun (fun t => |fp t|)) := by
        rw [hIabs_eq v hv, hIabs_eq u hu]
        have hsub_eq_ind : ∀ {p q : ℝ}, a ≤ p → q ≤ b →
            TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc p q)
              (fun x => TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) x) (extIndicator (Set.Icc a b) x)) =
            TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc p q) (ofRealFun (fun t => |fp t|)) :=
          fun {p q} hp hq => by
            unfold TINT_DEF_00028_l1IntegralOn; congr 1; funext x
            by_cases hx : x ∈ Set.Icc p q
            · have hxI : x ∈ Set.Icc a b := ⟨le_trans hp hx.1, le_trans hx.2 hq⟩
              simp [extIndicator, TINT_DEF_00024_indicator, hx, hxI, ofRealFun,
                TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
            · simp [extIndicator, TINT_DEF_00024_indicator, hx, ofRealFun,
                TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
        have hadd := @l1IntegralOn_add_disjoint_fin a b _ hfp_L1I a u v hu.1 (le_of_lt huv')
        rw [hsub_eq_ind le_rfl hv.2, hsub_eq_ind le_rfl hu.2, hsub_eq_ind hu.1 hv.2] at hadd
        linarith [hadd]
      have hI_le : ofReal (Iabs v - Iabs u) ≤ ofReal (TINT_DEF_00011_totalVar u v F) := by
        have hpos_I : Iabs v - Iabs u =
            (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal |fp t|)).toReal := by
          rw [hI_sub]; unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
          have hp : (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc u v) t))) =
              fun t => ofReal |fp t| * TINT_DEF_00024_nnIndicator (Set.Icc u v) t := by
            rw [extPosPart_mul_extIndicator_ofReal]
            exact funext fun t => by rw [max_eq_left (abs_nonneg _)]
          have hn : (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc u v) t))) =
              fun _ => 0 := by
            rw [extNegPart_mul_extIndicator_ofReal]
            exact funext fun t => by rw [max_eq_right (neg_nonpos.mpr (abs_nonneg _)), ofReal_zero_ftc, zero_mul]
          rw [hp, hn, nnIntegral_zero_ftc]
          change (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal |fp t|)).toReal -
            (0 : TINT_DEF_00015_NNExtReal).toReal = _
          rw [show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl, sub_zero]
        have hae_uv : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
            (fun t => ofReal |fp t| * TINT_DEF_00024_nnIndicator (Set.Icc u v) t =
              ofReal |if t ∈ Set.Icc u v \ { t ∈ Set.Icc u v | ¬ ∃ L, HasDerivAt F L t } then deriv F t else 0| *
                TINT_DEF_00024_nnIndicator (Set.Icc u v) t) := by
          have hp_n := lebesgue1D_pair_null u v
          refine ⟨{ t ∈ Set.Icc u v | ¬ ∃ L, HasDerivAt F L t } ∪ {u, v},
            TINT_DEF_00022_lebesgueSigma1D.union_mem h54uv.1 hp_n.1,
            le_antisymm (le_trans (lebesgue1D_union_le _ _) (by
              change TINT_DEF_00022_lebesgueMeasure1D _ + TINT_DEF_00022_lebesgueMeasure1D _ ≤ 0
              rw [h54uv.2.1, hp_n.2, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
            fun t ht => ?_⟩
          by_cases htuv : t ∈ Set.Icc u v
          · have htd : ∃ L, HasDerivAt F L t := by by_contra hn; exact ht (Or.inl ⟨htuv, hn⟩)
            have htI : t ∈ Set.Icc a b := ⟨le_trans hu.1 htuv.1, le_trans htuv.2 hv.2⟩
            have hm1 : t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L t } := ⟨htI, fun h => h.2 htd⟩
            have hm2 : t ∈ Set.Icc u v \ { t ∈ Set.Icc u v | ¬ ∃ L, HasDerivAt F L t } := ⟨htuv, fun h => h.2 htd⟩
            simp only [TINT_DEF_00024_nnIndicator, if_pos htuv, mul_one, fp, hm1, hm2, ↓reduceIte]
          · simp [TINT_DEF_00024_nnIndicator, htuv]
        have heq_nn := (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae_uv
        have hle_nn := le_trans (le_of_eq heq_nn) h54uv.2.2.2.1
        have hfin_uv : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal |fp t|) < posInf :=
          lt_of_le_of_lt hle_nn (by rw [ofReal_of_nonneg (totalVar_nonneg_ftc huv' hbv_uv)]; trivial)
        obtain ⟨rv, hrv, hrveq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_uv
        have hle_nn' : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal |fp t|) ≤
            ofReal (TINT_DEF_00011_totalVar u v F) := hle_nn
        rw [hpos_I, hrveq]
        rw [hrveq] at hle_nn'
        rw [show (TINT_DEF_00015_NNExtReal.finite rv hrv).toReal = rv from rfl, ofReal_of_nonneg hrv]
        exact hle_nn'
      have htv_nn : 0 ≤ TINT_DEF_00011_totalVar u v F := totalVar_nonneg_ftc huv' hbv_uv
      have hIs_nn : 0 ≤ Iabs v - Iabs u := by
        by_contra hneg; push Not at hneg
        have hsub_eq : Iabs v - Iabs u =
            (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal |fp t|)).toReal := by
          rw [hI_sub]; unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
          have hp : (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc u v) t))) =
              fun t => ofReal |fp t| * TINT_DEF_00024_nnIndicator (Set.Icc u v) t := by
            rw [extPosPart_mul_extIndicator_ofReal]
            exact funext fun t => by rw [max_eq_left (abs_nonneg _)]
          have hn : (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun t => |fp t|) t) (extIndicator (Set.Icc u v) t))) =
              fun _ => 0 := by
            rw [extNegPart_mul_extIndicator_ofReal]
            exact funext fun t => by rw [max_eq_right (neg_nonpos.mpr (abs_nonneg _)), ofReal_zero_ftc, zero_mul]
          rw [hp, hn, nnIntegral_zero_ftc]
          change (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal |fp t|)).toReal -
            (0 : TINT_DEF_00015_NNExtReal).toReal = _
          rw [show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl, sub_zero]
        have hnn : 0 ≤ (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal |fp t|)).toReal := by
          cases TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) (fun t => ofReal |fp t|) with
          | finite _ hr => exact hr
          | posInf => exact le_rfl
        linarith
      rw [ofReal_of_nonneg hIs_nn, ofReal_of_nonneg htv_nn] at hI_le
      linarith [show Iabs v - Iabs u ≤ TINT_DEF_00011_totalVar u v F from hI_le]
    have hra : TINT_DEF_00044_varCum a F a - Iabs a = 0 := by
      rw [TINT_DEF_00044_varCum, TINT_DEF_00011_totalVar_self]
      have h0 : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a a) (fun t => ofReal |fp t|) = 0 := by
        rw [Set.Icc_self]
        exact (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
          (fun t => ofReal |fp t|) (fun t => ofReal |fp t|)).2.2.2 {a}
          (lebesgue1D_singleton a).1 (lebesgue1D_singleton a).2
      rw [show Iabs a = 0 by dsimp only [Iabs]; rw [h0]; rfl, sub_zero]
    have hrb : TINT_DEF_00044_varCum a F b - Iabs b = 0 := by
      have htv_nn : 0 ≤ TINT_DEF_00011_totalVar a b F := totalVar_nonneg_ftc hab hbv
      change TINT_DEF_00011_totalVar a b F - Iabs b = 0
      dsimp only [Iabs]; rw [← hVeq, ofReal_of_nonneg htv_nn]; exact sub_self _
    have hTeq_I : ∀ x ∈ Set.Icc a b, TINT_DEF_00044_varCum a F x = Iabs x := fun x hx => by
      have h1 := hr_mono ⟨le_rfl, le_of_lt hab⟩ hx hx.1
      have h2 := hr_mono hx ⟨le_of_lt hab, le_rfl⟩ hx.2
      linarith
    have hTac : TINT_DEF_00045_IsACOnIcc a b (TINT_DEF_00044_varCum a F) := fun ε hε => by
      obtain ⟨δ, hδ, hδc⟩ := hIabs_ac ε hε
      refine ⟨δ, hδ, fun m u v hI hdisj hsum => ?_⟩
      have hc : ∑ j : Fin m, |TINT_DEF_00044_varCum a F (v j) - TINT_DEF_00044_varCum a F (u j)| =
          ∑ j : Fin m, |Iabs (v j) - Iabs (u j)| := Finset.sum_congr rfl fun j _ => by
        rw [hTeq_I (v j) ⟨le_trans (hI j).1 (le_of_lt (hI j).2.1), (hI j).2.2⟩,
            hTeq_I (u j) ⟨(hI j).1, le_trans (le_of_lt (hI j).2.1) (hI j).2.2⟩]
      rw [hc]; exact hδc m u v hI hdisj hsum
    exact (TINT_PRO_00051_ac_iff_varCum_and_jordan hab hbv).1.mpr hTac

/-! ## `TINT-COR-00021` — Integración por partes en `AC([a, b])` -/

open scoped Classical in
/-- `TINT-COR-00021`: Si `F, G ∈ AC([a, b])`, entonces `F G'` y `F' G` son integrables en
`[a, b]` y `∫_{[a, b]} F G' dλ₁ = (F(b) G(b) - F(a) G(a)) - ∫_{[a, b]} F' G dλ₁`. -/
theorem TINT_COR_00021_integration_by_parts_ac {a b : ℝ} (hab : a < b) {F G : ℝ → ℝ}
    (hF : TINT_DEF_00045_IsACOnIcc a b F) (hG : TINT_DEF_00045_IsACOnIcc a b G) :
    let Fp : ℝ → ℝ := fun x =>
      if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt F L x } then deriv F x else 0
    let Gp : ℝ → ℝ := fun x =>
      if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt G L x } then deriv G x else 0
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D (ofRealFun (fun x => F x * Gp x)) ∧
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D (ofRealFun (fun x => Fp x * G x)) ∧
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun (fun x => F x * Gp x)) =
      (F b * G b - F a * G a) -
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun (fun x => Fp x * G x)) := by
  classical
  intro Fp Gp
  have hF_cb := (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab F).2 hF
  have hG_cb := (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab G).2 hG
  have hFG_ac := ((TINT_PRO_00051_ac_algebra_and_closed_banach hab).1 F G hF hG).2
  have hF_ftc := (TINT_THM_00056_lebesgue_ftc hab F).1.2.2.mp hF
  have hG_ftc := (TINT_THM_00056_lebesgue_ftc hab G).1.2.2.mp hG
  have hFG_ftc := (TINT_THM_00056_lebesgue_ftc hab (fun x => F x * G x)).1.2.2.mp hFG_ac
  have hF_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => if x ∈ Set.Icc a b then F x else 0) := fun r => by
    have hcont : ContinuousOn F (Set.Icc a b) := hF_cb.2.1
    have hS : { x : ℝ | x ∈ Set.Icc a b ∧ r < F x } ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
      have hop : IsOpen { x : ℝ | x ∈ Set.Ioo a b ∧ r < F x } := by
        refine isOpen_iff_mem_nhds.mpr fun x ⟨hxO, hrx⟩ => ?_
        have hct : ContinuousAt F x := (hcont x ⟨le_of_lt hxO.1, le_of_lt hxO.2⟩).continuousAt
          (Icc_mem_nhds hxO.1 hxO.2)
        have h1 : ∀ᶠ y in nhds x, r < F y := hct.eventually (isOpen_Ioi.mem_nhds hrx)
        filter_upwards [isOpen_Ioo.mem_nhds hxO, h1] with y hy1 hy2
        exact ⟨hy1, hy2⟩
      have heq : { x : ℝ | x ∈ Set.Icc a b ∧ r < F x } =
          { x : ℝ | x ∈ Set.Ioo a b ∧ r < F x } ∪ ({a, b} ∩ { x : ℝ | r < F x }) := by
        ext x; constructor
        · rintro ⟨hxI, hrx⟩
          by_cases hxa : x = a
          · exact Or.inr ⟨Or.inl hxa, hrx⟩
          · by_cases hxb : x = b
            · exact Or.inr ⟨Or.inr hxb, hrx⟩
            · exact Or.inl ⟨⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩, hrx⟩
        · rintro (⟨hxO, hrx⟩ | ⟨rfl | rfl, hrx⟩)
          · exact ⟨⟨le_of_lt hxO.1, le_of_lt hxO.2⟩, hrx⟩
          · exact ⟨⟨le_rfl, le_of_lt hab⟩, hrx⟩
          · exact ⟨⟨le_of_lt hab, le_rfl⟩, hrx⟩
      rw [heq]
      have hsub_null : ({a, b} ∩ { x : ℝ | r < F x }) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        (lebesgue1D_mem_of_outer_zero (le_antisymm
          (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left)
            (le_of_eq (lebesgue1D_pair_null a b).2))
          (TINT_DEF_00015_NNExtReal.zero_le _))).1
      exact TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_open_mem hop) hsub_null
    have heq2 : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Icc a b then F x else 0) } =
        if r < 0 then { x : ℝ | x ∈ Set.Icc a b ∧ r < F x } ∪ (Set.Icc a b)ᶜ
        else { x : ℝ | x ∈ Set.Icc a b ∧ r < F x } := by
      ext x; by_cases hr : r < 0
      · rw [if_pos hr]; by_cases hx : x ∈ Set.Icc a b
        · simp only [if_pos hx, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
          exact ⟨fun h => Or.inl ⟨hx, h⟩, fun h => h.elim (fun h1 => h1.2) (fun h2 => (h2 hx).elim)⟩
        · simp only [if_neg hx, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
          exact ⟨fun _ => Or.inr hx, fun _ => hr⟩
      · rw [if_neg hr]; by_cases hx : x ∈ Set.Icc a b
        · simp only [if_pos hx, Set.mem_setOf_eq]
          exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
        · simp only [if_neg hx, Set.mem_setOf_eq]
          exact ⟨fun h => (hr h).elim, fun h => (hx h.1).elim⟩
    rw [heq2]; split_ifs
    · exact TINT_DEF_00022_lebesgueSigma1D.union_mem hS
        (TINT_DEF_00022_lebesgueSigma1D.compl_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1)
    · exact hS
  have hG_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => if x ∈ Set.Icc a b then G x else 0) := fun r => by
    have hcont : ContinuousOn G (Set.Icc a b) := hG_cb.2.1
    have hS : { x : ℝ | x ∈ Set.Icc a b ∧ r < G x } ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
      have hop : IsOpen { x : ℝ | x ∈ Set.Ioo a b ∧ r < G x } := by
        refine isOpen_iff_mem_nhds.mpr fun x ⟨hxO, hrx⟩ => ?_
        have hct : ContinuousAt G x := (hcont x ⟨le_of_lt hxO.1, le_of_lt hxO.2⟩).continuousAt
          (Icc_mem_nhds hxO.1 hxO.2)
        filter_upwards [isOpen_Ioo.mem_nhds hxO, hct.eventually (isOpen_Ioi.mem_nhds hrx)] with y hy1 hy2
        exact ⟨hy1, hy2⟩
      have heq : { x : ℝ | x ∈ Set.Icc a b ∧ r < G x } =
          { x : ℝ | x ∈ Set.Ioo a b ∧ r < G x } ∪ ({a, b} ∩ { x : ℝ | r < G x }) := by
        ext x; constructor
        · rintro ⟨hxI, hrx⟩
          by_cases hxa : x = a
          · exact Or.inr ⟨Or.inl hxa, hrx⟩
          · by_cases hxb : x = b
            · exact Or.inr ⟨Or.inr hxb, hrx⟩
            · exact Or.inl ⟨⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩, hrx⟩
        · rintro (⟨hxO, hrx⟩ | ⟨rfl | rfl, hrx⟩)
          · exact ⟨⟨le_of_lt hxO.1, le_of_lt hxO.2⟩, hrx⟩
          · exact ⟨⟨le_rfl, le_of_lt hab⟩, hrx⟩
          · exact ⟨⟨le_of_lt hab, le_rfl⟩, hrx⟩
      rw [heq]
      exact TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_open_mem hop)
        (lebesgue1D_mem_of_outer_zero (le_antisymm
          (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left)
            (le_of_eq (lebesgue1D_pair_null a b).2))
          (TINT_DEF_00015_NNExtReal.zero_le _))).1
    have heq2 : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite (if x ∈ Set.Icc a b then G x else 0) } =
        if r < 0 then { x : ℝ | x ∈ Set.Icc a b ∧ r < G x } ∪ (Set.Icc a b)ᶜ
        else { x : ℝ | x ∈ Set.Icc a b ∧ r < G x } := by
      ext x; by_cases hr : r < 0
      · rw [if_pos hr]; by_cases hx : x ∈ Set.Icc a b
        · simp only [if_pos hx, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
          exact ⟨fun h => Or.inl ⟨hx, h⟩, fun h => h.elim (fun h1 => h1.2) (fun h2 => (h2 hx).elim)⟩
        · simp only [if_neg hx, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
          exact ⟨fun _ => Or.inr hx, fun _ => hr⟩
      · rw [if_neg hr]; by_cases hx : x ∈ Set.Icc a b
        · simp only [if_pos hx, Set.mem_setOf_eq]
          exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
        · simp only [if_neg hx, Set.mem_setOf_eq]
          exact ⟨fun h => (hr h).elim, fun h => (hx h.1).elim⟩
    rw [heq2]; split_ifs
    · exact TINT_DEF_00022_lebesgueSigma1D.union_mem hS
        (TINT_DEF_00022_lebesgueSigma1D.compl_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1)
    · exact hS
  let MF : ℝ := |F a| + TINT_DEF_00011_totalVar a b F
  let MG : ℝ := |G a| + TINT_DEF_00011_totalVar a b G
  have hMF_nn : 0 ≤ MF := add_nonneg (abs_nonneg _) (totalVar_nonneg_ftc hab hF_cb.2.2)
  have hMG_nn : 0 ≤ MG := add_nonneg (abs_nonneg _) (totalVar_nonneg_ftc hab hG_cb.2.2)
  have hFGp_eq : ofRealFun (fun x => F x * Gp x) =
      fun x => TINT_CNV_00002_mulMeasure (ofRealFun (fun x => if x ∈ Set.Icc a b then F x else 0) x) (ofRealFun Gp x) :=
    funext fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · simp only [ofRealFun, if_pos hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt G L x } := fun h => hx h.1
        simp only [ofRealFun, Gp, if_neg hx, if_neg hnot, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero]
  have hFpG_eq : ofRealFun (fun x => Fp x * G x) =
      fun x => TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (ofRealFun (fun x => if x ∈ Set.Icc a b then G x else 0) x) :=
    funext fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · simp only [ofRealFun, if_pos hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := fun h => hx h.1
        simp only [ofRealFun, Fp, if_neg hx, if_neg hnot, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_mul]
  have hFGp_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D (ofRealFun (fun x => F x * Gp x)) := by
    have hm : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (ofRealFun (fun x => F x * Gp x)) := by
      rw [hFGp_eq]; exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hF_m hG_ftc.2.1.1).2.2.1
    refine (TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D _).mpr ⟨hm, ?_⟩
    have hbd : ∀ x, extAbs (ofRealFun (fun x => F x * Gp x) x) ≤ ofReal MF * extAbs (ofRealFun Gp x) := fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · have hFx := (TINT_PRO_00018_bounded hab hF_cb.2.2 hx).2
        rw [extAbs_ofRealFun_eq, extAbs_ofRealFun_eq,
            ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hMF_nn, ofReal_of_nonneg (abs_nonneg _)]
        show |F x * Gp x| ≤ MF * |Gp x|
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hFx (abs_nonneg _)
      · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt G L x } := fun h => hx h.1
        rw [extAbs_ofRealFun_eq]
        have h0 : Gp x = 0 := if_neg hnot
        rw [h0, mul_zero, abs_zero, ofReal_zero_ftc]
        exact TINT_DEF_00015_NNExtReal.zero_le _
    have hGp_fin := (TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D _).mp hG_ftc.2.1 |>.2
    calc TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (ofRealFun (fun x => F x * Gp x) x))
        ≤ TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => ofReal MF * extAbs (ofRealFun Gp x)) :=
          (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hbd
      _ = ofReal MF * TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (ofRealFun Gp x)) :=
          (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
            (fun x => extAbs (ofRealFun Gp x)) (fun x => extAbs (ofRealFun Gp x))).2.2.1 MF hMF_nn
      _ < posInf := by
          obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hGp_fin
          rw [hreq, ofReal_of_nonneg hMF_nn]; trivial
  have hFpG_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D (ofRealFun (fun x => Fp x * G x)) := by
    have hm : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (ofRealFun (fun x => Fp x * G x)) := by
      rw [hFpG_eq]; exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hF_ftc.2.1.1 hG_m).2.2.1
    refine (TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D _).mpr ⟨hm, ?_⟩
    have hbd : ∀ x, extAbs (ofRealFun (fun x => Fp x * G x) x) ≤ ofReal MG * extAbs (ofRealFun Fp x) := fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · have hGx := (TINT_PRO_00018_bounded hab hG_cb.2.2 hx).2
        rw [extAbs_ofRealFun_eq, extAbs_ofRealFun_eq,
            ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hMG_nn, ofReal_of_nonneg (abs_nonneg _)]
        show |Fp x * G x| ≤ MG * |Fp x|
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hGx (abs_nonneg _)
      · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := fun h => hx h.1
        rw [extAbs_ofRealFun_eq]
        have h0 : Fp x = 0 := if_neg hnot
        rw [h0, zero_mul, abs_zero, ofReal_zero_ftc]
        exact TINT_DEF_00015_NNExtReal.zero_le _
    have hFp_fin := (TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D _).mp hF_ftc.2.1 |>.2
    calc TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (ofRealFun (fun x => Fp x * G x) x))
        ≤ TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => ofReal MG * extAbs (ofRealFun Fp x)) :=
          (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hbd
      _ = ofReal MG * TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (ofRealFun Fp x)) :=
          (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
            (fun x => extAbs (ofRealFun Fp x)) (fun x => extAbs (ofRealFun Fp x))).2.2.1 MG hMG_nn
      _ < posInf := by
          obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hFp_fin
          rw [hreq, ofReal_of_nonneg hMG_nn]; trivial
  have hlin := TINT_PRO_00033_linearity TINT_DEF_00022_lebesgueMeasure1D hFpG_L1 hFGp_L1 1 1
  have hprod_ae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_DEF_00028_l1Add (fun t => extSmul 1 (ofRealFun (fun x => Fp x * G x) t))
          (fun t => extSmul 1 (ofRealFun (fun x => F x * Gp x) t)) x =
        ofRealFun (fun t => if t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (fun s => F s * G s) L t }
          then deriv (fun s => F s * G s) t else 0) x) := by
    obtain ⟨ZF, hZFm, hZF0, hZFc⟩ := hF_ftc.1
    obtain ⟨ZG, hZGm, hZG0, hZGc⟩ := hG_ftc.1
    refine ⟨ZF ∪ ZG, TINT_DEF_00022_lebesgueSigma1D.union_mem hZFm hZGm,
      le_antisymm (le_trans (lebesgue1D_union_le ZF ZG) (by
        change TINT_DEF_00022_lebesgueMeasure1D ZF + TINT_DEF_00022_lebesgueMeasure1D ZG ≤ 0
        rw [hZF0, hZG0, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _),
      fun x hx => ?_⟩
    by_cases hxI : x ∈ Set.Icc a b
    · obtain ⟨LF, hLF⟩ := hZFc x (fun h => hx (Or.inl h)) hxI
      obtain ⟨LG, hLG⟩ := hZGc x (fun h => hx (Or.inr h)) hxI
      have hFGd : HasDerivAt (fun s => F s * G s) (LF * G x + F x * LG) x := hLF.mul hLG
      have hmF : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := ⟨hxI, fun h => h.2 ⟨LF, hLF⟩⟩
      have hmG : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt G L x } := ⟨hxI, fun h => h.2 ⟨LG, hLG⟩⟩
      have hmFG : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (fun s => F s * G s) L x } :=
        ⟨hxI, fun h => h.2 ⟨_, hFGd⟩⟩
      simp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, Fp, Gp, hmF, hmG, hmFG, ↓reduceIte,
        hLF.deriv, hLG.deriv, hFGd.deriv]
      change TINT_DEF_00015_ExtReal.finite (1 * (LF * G x) + 1 * (F x * LG)) = _
      congr 1; ring
    · have hnotF : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := fun h => hxI h.1
      have hnotG : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt G L x } := fun h => hxI h.1
      have hnotFG : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (fun s => F s * G s) L x } :=
        fun h => hxI h.1
      simp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, Fp, Gp, if_neg hnotF, if_neg hnotG, if_neg hnotFG]
      change TINT_DEF_00015_ExtReal.finite (1 * (0 * G x) + 1 * (F x * 0)) = .finite 0
      congr 1; ring
  have hinv := (TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hlin.1 hFG_ftc.2.1.1
    (by obtain ⟨Z, hZm, hZ0, hZc⟩ := hprod_ae; exact ⟨Z, hZm, hZ0, fun t ht => (hZc t ht).symm⟩)).2
  have hFG_eq := hFG_ftc.2.2 b ⟨le_of_lt hab, le_rfl⟩
  have hind_eq : ∀ (g : ℝ → ℝ), (∀ x, x ∉ Set.Icc a b → g x = 0) →
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun g) =
      TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D (ofRealFun g) := fun g hg => by
    unfold TINT_DEF_00028_l1IntegralOn; congr 1; funext x
    by_cases hx : x ∈ Set.Icc a b
    · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hx, ofRealFun, TINT_CNV_00002_mulMeasure,
        TINT_DEF_00015_mulPartial, mul_one]
    · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx, ofRealFun, hg x hx, TINT_CNV_00002_mulMeasure,
        TINT_DEF_00015_mulPartial, mul_zero]
  rw [hind_eq (fun x => F x * Gp x) (fun x hx => by
        have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt G L x } := fun h => hx h.1
        change F x * (if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt G L x } then deriv G x else 0) = 0
        rw [if_neg hnot, mul_zero]),
      hind_eq (fun x => Fp x * G x) (fun x hx => by
        have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := fun h => hx h.1
        change (if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } then deriv F x else 0) * G x = 0
        rw [if_neg hnot, zero_mul])]
  rw [hind_eq _ (fun x hx => by
        have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (fun s => F s * G s) L x } := fun h => hx h.1
        exact if_neg hnot)] at hFG_eq
  have hsum : TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D
        (TINT_DEF_00028_l1Add (fun t => extSmul 1 (ofRealFun (fun x => Fp x * G x) t))
          (fun t => extSmul 1 (ofRealFun (fun x => F x * Gp x) t))) =
      TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D (ofRealFun (fun x => Fp x * G x)) +
      TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D (ofRealFun (fun x => F x * Gp x)) := by
    have h := hlin.2; rw [one_mul, one_mul] at h; exact h
  rw [hsum] at hinv
  have hEq : TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D (ofRealFun (fun x => Fp x * G x)) +
      TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D (ofRealFun (fun x => F x * Gp x)) =
      F b * G b - F a * G a := hinv.symm.trans hFG_eq.symm
  exact ⟨hFGp_L1, hFpG_L1, eq_sub_of_add_eq' hEq⟩

/-! ## `TINT-THM-00057` — Cambio de variable monótono absolutamente continuo en `ℝ` -/

open scoped Classical in
/-- `TINT-THM-00057`: Cambio de variable monótono absolutamente continuo `φ : [a, b] → [c, d]`
(`φ(a) = c`, `φ(b) = d`): (1) caso Borel no negativo (vía unicidad `π`-`λ` en `{[c, y]}`), y
(2) caso general `ℒ¹([c, d], λ₁)` (vía representante Borel fuera de un Borel nulo). -/
theorem TINT_THM_00057_monotone_ac_change_of_variables {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Icc a b)) (hAC : TINT_DEF_00045_IsACOnIcc a b φ)
    (ha : φ a = c) (hb : φ b = d) :
    let φp : ℝ → ℝ := fun t =>
      if t ∈ Set.Icc a b \ { t ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt φ L t } then deriv φ t else 0
    (∀ g : ℝ → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00023_NNMeasurable (TINT_DEF_00019_borelSigmaR) g →
      TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun t => g (φ t) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) ∧
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) g =
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
        (fun t => g (φ t) * ofReal (max (φp t) 0))) ∧
    (∀ g : ℝ → TINT_DEF_00015_ExtReal,
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun y => TINT_CNV_00002_mulMeasure (g y) (extIndicator (Set.Icc c d) y)) →
      let h : ℝ → TINT_DEF_00015_ExtReal := fun t =>
        if φp t = 0 then .finite 0
        else TINT_CNV_00002_mulMeasure (g (φ t)) (.finite (max (φp t) 0))
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun t => TINT_CNV_00002_mulMeasure (h t) (extIndicator (Set.Icc a b) t)) ∧
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) g =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) h) := by
  classical
  intro φp
  have hφ_cb := (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab φ).2 hAC
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := hφ_cb.2.1
  have hφ_ftc := (TINT_THM_00056_lebesgue_ftc hab φ).1.2.2.mp hAC
  have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hφ_cb.2.2
  have hφp_nn : ∀ t, 0 ≤ φp t := fun t => by
    dsimp only [φp]; split_ifs with ht
    · by_contra hneg; push Not at hneg
      have hne : ¬ ∃ L : ℝ, HasDerivAt φ L t := fun ⟨L, hL⟩ => by
        rw [hL.deriv] at hneg
        have hpos : ∀ h > 0, t + h ≤ b → 0 ≤ (φ (t + h) - φ t) / h := fun h hh htb =>
          div_nonneg (sub_nonneg.mpr (hmono ht.1 ⟨le_trans ht.1.1 (by linarith), htb⟩ (by linarith))) (le_of_lt hh)
        by_cases htb : t = b
        · have hneg' : ∀ h > 0, a ≤ t - h → 0 ≤ (φ t - φ (t - h)) / h := fun h hh hat =>
            div_nonneg (sub_nonneg.mpr (hmono ⟨hat, le_trans (by linarith) ht.1.2⟩ ht.1 (by linarith))) (le_of_lt hh)
          obtain ⟨δ, hδ, hδb⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp hL) (-L / 2) (by linarith)
          let h := min δ (t - a) / 2
          have hh : 0 < h := by dsimp [h]; exact half_pos (lt_min hδ (by rw [htb]; linarith))
          have hd := hδb (show -h ≠ 0 by linarith) (by
            rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh]
            have hle : min δ (t - a) ≤ δ := min_le_left _ _
            dsimp [h]; linarith)
          rw [Real.dist_eq] at hd
          have h1 := (abs_lt.mp hd).2
          have hq : (-h)⁻¹ • (φ (t + -h) - φ t) = (φ t - φ (t - h)) / h := by
            simp only [smul_eq_mul, show t + -h = t - h by ring]; field_simp [ne_of_gt hh]; ring
          rw [hq] at h1
          have hle2 : min δ (t - a) ≤ t - a := min_le_right _ _
          have hnn := hneg' h hh (by dsimp [h]; linarith)
          linarith
        · have hlt_b : t < b := lt_of_le_of_ne ht.1.2 htb
          obtain ⟨δ, hδ, hδb⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp hL) (-L / 2) (by linarith)
          let h := min δ (b - t) / 2
          have hh : 0 < h := by dsimp [h]; exact half_pos (lt_min hδ (by linarith))
          have hd := hδb (ne_of_gt hh) (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hh]
            have hle : min δ (b - t) ≤ δ := min_le_left _ _
            dsimp [h]; linarith)
          rw [Real.dist_eq] at hd
          have h1 := (abs_lt.mp hd).2
          simp only [smul_eq_mul, ← div_eq_inv_mul] at h1
          have hle2 : min δ (b - t) ≤ b - t := min_le_right _ _
          have hnn := hpos h hh (by dsimp [h]; linarith)
          linarith
      exact ht.2 (by by_contra hn; exact hne (not_not.mp fun h => hn ⟨ht.1, h⟩))
    · exact le_rfl
  have hmax_eq : ∀ t, max (φp t) 0 = φp t := fun t => max_eq_left (hφp_nn t)
  have hφp_nn_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fun t => ofReal (φp t)) :=
    fun r => by
      have heq : { t : ℝ | TINT_DEF_00015_ExtReal.finite r < (ofReal (φp t)).toExtReal } =
          { t : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (φp t) } := by
        ext t; simp only [Set.mem_setOf_eq, ofReal_of_nonneg (hφp_nn t)]; rfl
      rw [heq]; exact h54.2.2.1 r
  -- Puente `ℬ(ℝ) ⊆ ℒ(ℝ)` y preimagen continua `φ⁻¹(B) ∩ [a, b] ∈ ℒ(ℝ)`
  have hpre_meas : ∀ B ∈ (TINT_DEF_00019_borelSigmaR).sets,
      (Set.Icc a b ∩ φ ⁻¹' B) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    let 𝒞 : TINT_DEF_00017_SigmaAlgebra ℝ :=
      { sets := { B | (Set.Icc a b ∩ φ ⁻¹' B) ∈ TINT_DEF_00022_lebesgueSigma1D.sets }
        univ_mem := by simpa using (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1
        compl_mem := fun {B} hB => by
          change (Set.Icc a b ∩ φ ⁻¹' Bᶜ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets
          have heq : Set.Icc a b ∩ φ ⁻¹' Bᶜ = Set.Icc a b ∩ (Set.Icc a b ∩ φ ⁻¹' B)ᶜ := by
            ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, not_and]; tauto
          rw [heq]
          exact TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1
            (TINT_DEF_00022_lebesgueSigma1D.compl_mem hB)
        iUnion_mem := fun B hB => by
          change (Set.Icc a b ∩ φ ⁻¹' (⋃ k, B k)) ∈ TINT_DEF_00022_lebesgueSigma1D.sets
          have heq : Set.Icc a b ∩ φ ⁻¹' (⋃ k, B k) = ⋃ k, (Set.Icc a b ∩ φ ⁻¹' B k) := by
            ext t; simp
          rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ hB }
    intro B hB
    have hgen : ∀ U : Set ℝ, IsOpen U → U ∈ 𝒞.sets := fun U hU => by
      have hop : IsOpen (Set.Ioo a b ∩ φ ⁻¹' U) := by
        refine isOpen_iff_mem_nhds.mpr fun t ⟨htO, htU⟩ => ?_
        have hct : ContinuousAt φ t := (hφ_cont t ⟨le_of_lt htO.1, le_of_lt htO.2⟩).continuousAt
          (Icc_mem_nhds htO.1 htO.2)
        filter_upwards [isOpen_Ioo.mem_nhds htO, hct.eventually (hU.mem_nhds htU)] with s hs1 hs2
        exact ⟨hs1, hs2⟩
      have heq : Set.Icc a b ∩ φ ⁻¹' U =
          (Set.Ioo a b ∩ φ ⁻¹' U) ∪ ({a, b} ∩ φ ⁻¹' U) := by
        ext t; constructor
        · rintro ⟨htI, htU⟩
          by_cases hta : t = a
          · exact Or.inr ⟨Or.inl hta, htU⟩
          · by_cases htb : t = b
            · exact Or.inr ⟨Or.inr htb, htU⟩
            · exact Or.inl ⟨⟨lt_of_le_of_ne htI.1 (Ne.symm hta), lt_of_le_of_ne htI.2 htb⟩, htU⟩
        · rintro (⟨htO, htU⟩ | ⟨rfl | rfl, htU⟩)
          · exact ⟨⟨le_of_lt htO.1, le_of_lt htO.2⟩, htU⟩
          · exact ⟨⟨le_rfl, le_of_lt hab⟩, htU⟩
          · exact ⟨⟨le_of_lt hab, le_rfl⟩, htU⟩
      change (Set.Icc a b ∩ φ ⁻¹' U) ∈ TINT_DEF_00022_lebesgueSigma1D.sets
      rw [heq]
      exact TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_open_mem hop)
        (lebesgue1D_mem_of_outer_zero (le_antisymm
          (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left)
            (le_of_eq (lebesgue1D_pair_null a b).2))
          (TINT_DEF_00015_NNExtReal.zero_le _))).1
    exact hB 𝒞 (fun U hU => hgen U hU)
  -- Igualdad de medidas `ν(B) = λ₁(B ∩ [c, d])` sobre `ℬ(ℝ)` vía `π`-`λ`
  let Ppi : Set (Set ℝ) := { S | ∃ y : ℝ, S = Set.Iic y }
  have hPpi : TINT_DEF_00029_IsPiSystem Ppi := by
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    exact ⟨min y₁ y₂, by ext x; simp⟩
  have hgen_pi : TINT_DEF_00017_generateSigmaAlgebra Ppi = TINT_DEF_00019_borelSigmaR := by
    cases h1 : TINT_DEF_00017_generateSigmaAlgebra Ppi with
    | mk s1 _ _ _ =>
      cases h2 : TINT_DEF_00019_borelSigmaR with
      | mk s2 _ _ _ =>
        congr 1; ext B; constructor
        · intro hB
          have : B ∈ (TINT_DEF_00017_generateSigmaAlgebra Ppi).sets := by rw [h1]; exact hB
          have hsub := this TINT_DEF_00019_borelSigmaR (by
            rintro _ ⟨y, rfl⟩
            have heq : Set.Iic y = (Set.Ioi y)ᶜ := by ext x; simp
            rw [heq]; exact TINT_DEF_00019_borelSigmaR.compl_mem (fun _ hN => hN (show IsOpen (Set.Ioi y) from isOpen_Ioi)))
          rw [h2] at hsub; exact hsub
        · intro hB
          have : B ∈ TINT_DEF_00019_borelSigmaR.sets := by rw [h2]; exact hB
          have hsub := this (TINT_DEF_00017_generateSigmaAlgebra Ppi) (by
            intro U (hU : IsOpen U)
            have hIoi : ∀ y : ℝ, Set.Ioi y ∈ (TINT_DEF_00017_generateSigmaAlgebra Ppi).sets := fun y => by
              have heq : Set.Ioi y = (Set.Iic y)ᶜ := by ext x; simp
              rw [heq]; exact (TINT_DEF_00017_generateSigmaAlgebra Ppi).compl_mem (fun _ h => h ⟨y, rfl⟩)
            have hIio : ∀ y : ℝ, Set.Iio y ∈ (TINT_DEF_00017_generateSigmaAlgebra Ppi).sets := fun y => by
              have heq : Set.Iio y = ⋃ k : ℕ, Set.Iic (y - 1 / ((k + 1 : ℕ) : ℝ)) := by
                ext x; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
                constructor
                · intro hlt; obtain ⟨k, hk⟩ := exists_nat_gt (1 / (y - x))
                  refine ⟨k, ?_⟩
                  have hp : 0 < y - x := by linarith
                  have hk1 : 1 / ((k + 1 : ℕ) : ℝ) < y - x := by
                    rw [div_lt_iff₀ (by positivity)]
                    have hkm : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
                    have := (div_lt_iff₀ hp).mp (lt_trans hk hkm); linarith
                  linarith
                · rintro ⟨k, hk⟩; linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity]
              rw [heq]; exact (TINT_DEF_00017_generateSigmaAlgebra Ppi).iUnion_mem _ fun k => fun _ h => h ⟨_, rfl⟩
            have hIoo : ∀ p q : ℝ, Set.Ioo p q ∈ (TINT_DEF_00017_generateSigmaAlgebra Ppi).sets := fun p q =>
              (TINT_DEF_00017_generateSigmaAlgebra Ppi).inter_mem (hIoi p) (hIio q)
            let eQ : ℕ → ℚ := fun k => (Encodable.decode (α := ℚ) k).getD 0
            have heQ : Function.Surjective eQ := fun q => ⟨Encodable.encode q, by simp [eQ, Encodable.encodek]⟩
            let S : Set (ℕ × ℕ) := { p | (eQ p.1 : ℝ) < (eQ p.2 : ℝ) ∧ Set.Ioo (eQ p.1 : ℝ) (eQ p.2 : ℝ) ⊆ U }
            let φpair : ℕ ≃ ℕ × ℕ := TINT_THM_00022_cantorEquiv.symm
            have hU_eq : U = ⋃ k : ℕ, if φpair k ∈ S then Set.Ioo (eQ (φpair k).1 : ℝ) (eQ (φpair k).2 : ℝ) else ∅ := by
              ext x; constructor
              · intro hxU
                obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
                obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show x - r < x by linarith)
                obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show x < x + r by linarith)
                obtain ⟨i₁, hi₁⟩ := heQ q₁; obtain ⟨i₂, hi₂⟩ := heQ q₂
                refine Set.mem_iUnion.mpr ⟨φpair.symm (i₁, i₂), ?_⟩
                rw [Equiv.apply_symm_apply, if_pos (by
                  refine ⟨by rw [hi₁, hi₂]; linarith, fun t ht => hball (by
                    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; rw [hi₁, hi₂] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩)]
                rw [hi₁, hi₂]; exact ⟨hq₁b, hq₂a⟩
              · intro hx; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
                split_ifs at hk with hS
                · exact hS.2 hk
                · exact hk.elim
            rw [hU_eq]
            exact (TINT_DEF_00017_generateSigmaAlgebra Ppi).iUnion_mem _ fun k => by
              split_ifs
              · exact hIoo _ _
              · exact (TINT_DEF_00017_generateSigmaAlgebra Ppi).empty_mem)
          rw [h1] at hsub; exact hsub
  have hborel_sub_leb : ∀ B ∈ (TINT_DEF_00019_borelSigmaR).sets,
      B ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun B hB =>
    hB TINT_DEF_00022_lebesgueSigma1D fun U hU => lebesgue1D_open_mem hU
  let ν : TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra Ppi) :=
    { toFun := fun B => TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
        (Set.Icc a b ∩ φ ⁻¹' B) (fun t => ofReal (φp t))
      empty := by
        have : Set.Icc a b ∩ φ ⁻¹' ∅ = ∅ := by simp
        rw [this]
        exact (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
          (fun t => ofReal (φp t)) (fun t => ofReal (φp t))).2.2.2 ∅
          TINT_DEF_00022_lebesgueSigma1D.empty_mem TINT_DEF_00022_lebesgueMeasure1D.empty
      iUnion_disjoint := fun B hB hdisj => by
        have hBm : ∀ k, Set.Icc a b ∩ φ ⁻¹' B k ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
          fun k => hpre_meas (B k) (hgen_pi ▸ hB k)
        have hBd : Pairwise fun i j => Disjoint (Set.Icc a b ∩ φ ⁻¹' B i) (Set.Icc a b ∩ φ ⁻¹' B j) :=
          fun i j hij => Set.disjoint_left.mpr fun t ht1 ht2 => Set.disjoint_left.mp (hdisj hij) ht1.2 ht2.2
        have hEq : Set.Icc a b ∩ φ ⁻¹' (⋃ k, B k) = ⋃ k, (Set.Icc a b ∩ φ ⁻¹' B k) := by ext t; simp
        rw [hEq]
        exact (TINT_COR_00007_inducedMeasure TINT_DEF_00022_lebesgueMeasure1D hφp_nn_m).iUnion_disjoint
          (fun k => Set.Icc a b ∩ φ ⁻¹' B k) hBm hBd }
  let muCD : TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra Ppi) :=
    { toFun := fun B => TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d ∩ B)
      empty := by simp [TINT_DEF_00022_lebesgueMeasure1D.empty]
      iUnion_disjoint := fun B hB hdisj => by
        have hEq : Set.Icc c d ∩ ⋃ k, B k = ⋃ k, (Set.Icc c d ∩ B k) := by ext y; simp
        rw [hEq]
        exact TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint (fun k => Set.Icc c d ∩ B k)
          (fun k => TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).1
            (hborel_sub_leb (B k) (hgen_pi ▸ hB k)))
          (fun i j hij => Set.disjoint_left.mpr fun y hy1 hy2 => Set.disjoint_left.mp (hdisj hij) hy1.2 hy2.2) }
  have hagree_pi : ∀ S ∈ Ppi, ν S = muCD S := by
    rintro _ ⟨y, rfl⟩
    by_cases hyc : y < c
    · have h1 : Set.Icc a b ∩ φ ⁻¹' Set.Iic y = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        rintro ⟨ht, hle⟩; linarith [hmono ⟨le_rfl, le_of_lt hab⟩ ht ht.1, ha]
      have h2 : Set.Icc c d ∩ Set.Iic y = ∅ := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hs, hle⟩; linarith [hs.1]
      change TINT_DEF_00026_nnIntegralOn _ _ _ = TINT_DEF_00022_lebesgueMeasure1D _
      rw [h1, h2, TINT_DEF_00022_lebesgueMeasure1D.empty]
      exact (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
        (fun t => ofReal (φp t)) (fun t => ofReal (φp t))).2.2.2 ∅
        TINT_DEF_00022_lebesgueSigma1D.empty_mem TINT_DEF_00022_lebesgueMeasure1D.empty
    · have hyc' : c ≤ y := le_of_not_gt hyc
      let y' : ℝ := min y d
      have hy'_I : y' ∈ Set.Icc c d := ⟨le_min hyc' (le_of_lt hcd), min_le_right _ _⟩
      let S_y : Set ℝ := { t ∈ Set.Icc a b | φ t ≤ y' }
      have hSy_ne : S_y.Nonempty := ⟨a, ⟨le_rfl, le_of_lt hab⟩, by rw [ha]; exact hy'_I.1⟩
      have hSy_bdd : BddAbove S_y := ⟨b, fun _ ht => ht.1.2⟩
      let ty : ℝ := sSup S_y
      have hty_I : ty ∈ Set.Icc a b :=
        ⟨le_csSup hSy_bdd ⟨⟨le_rfl, le_of_lt hab⟩, by rw [ha]; exact hy'_I.1⟩, csSup_le hSy_ne fun _ ht => ht.1.2⟩
      have hSy_cl : IsClosed S_y :=
        hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hty_mem : ty ∈ S_y := hSy_cl.csSup_mem hSy_ne hSy_bdd
      have hφty : φ ty = y' := by
        refine le_antisymm hty_mem.2 ?_
        rcases eq_or_lt_of_le hty_I.2 with htb | htb
        · rw [htb, hb]; exact hy'_I.2
        · by_contra hlt; push Not at hlt
          have hct : ContinuousWithinAt φ (Set.Icc a b) ty := hφ_cont ty hty_I
          obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp hct (y' - φ ty) (by linarith)
          let s := ty + min δ (b - ty) / 2
          have hs_gt : ty < s := by dsimp [s]; linarith [lt_min hδ (by linarith : 0 < b - ty)]
          have hs_I : s ∈ Set.Icc a b := ⟨le_trans hty_I.1 (le_of_lt hs_gt), by
            dsimp [s]; linarith [min_le_right δ (b - ty)]⟩
          have hfs : |φ s - φ ty| < y' - φ ty := by
            have := hδc hs_I (by rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp [s]; linarith [min_le_left δ (b - ty)])
            simpa [Real.dist_eq] using this
          have hs_mem : s ∈ S_y := ⟨hs_I, by linarith [(abs_lt.mp hfs).2]⟩
          linarith [le_csSup hSy_bdd hs_mem]
      have hpre_eq : Set.Icc a b ∩ φ ⁻¹' Set.Iic y = Set.Icc a ty := by
        ext t; constructor
        · rintro ⟨htI, hle⟩
          have hle' : φ t ≤ y' := le_min hle (by rw [← hb]; exact hmono htI ⟨le_of_lt hab, le_rfl⟩ htI.2)
          exact ⟨htI.1, le_csSup hSy_bdd ⟨htI, hle'⟩⟩
        · intro ht
          have htI : t ∈ Set.Icc a b := ⟨ht.1, le_trans ht.2 hty_I.2⟩
          exact ⟨htI, le_trans (hmono htI hty_I ht.2) (by rw [hφty]; exact min_le_left _ _)⟩
      have hcd_eq : Set.Icc c d ∩ Set.Iic y = Set.Icc c y' := by
        ext s; exact ⟨fun ⟨h1, h2⟩ => ⟨h1.1, le_min h2 h1.2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨h1, le_trans h2 (min_le_right _ _)⟩, le_trans h2 (min_le_left _ _)⟩⟩
      change TINT_DEF_00026_nnIntegralOn _ _ _ = TINT_DEF_00022_lebesgueMeasure1D _
      rw [hpre_eq, hcd_eq, (lebesgue1D_Icc_mem_and_vol hy'_I.1).2]
      have hftc_ty := hφ_ftc.2.2 ty hty_I
      rw [ha, hφty] at hftc_ty
      have hnn_eq : (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a ty) (fun t => ofReal (φp t))).toReal =
          y' - c := by
        have hftc_l1 : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a ty) (ofRealFun φp) = y' - c := by
          linarith [hftc_ty]
        rw [← hftc_l1]; unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        have hp : (fun t => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun φp t) (extIndicator (Set.Icc a ty) t))) =
            fun t => ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a ty) t := by
          rw [extPosPart_mul_extIndicator_ofReal]
          exact funext fun t => by rw [max_eq_left (hφp_nn t)]
        have hn : (fun t => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun φp t) (extIndicator (Set.Icc a ty) t))) =
            fun _ => 0 := by
          rw [extNegPart_mul_extIndicator_ofReal]
          exact funext fun t => by rw [max_eq_right (neg_nonpos.mpr (hφp_nn t)), ofReal_zero_ftc, zero_mul]
        rw [hp, hn, nnIntegral_zero_ftc]
        change (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a ty) (fun t => ofReal (φp t))).toReal =
          (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a ty) (fun t => ofReal (φp t))).toReal -
            (0 : TINT_DEF_00015_NNExtReal).toReal
        rw [show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl, sub_zero]
      have hfin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a ty) (fun t => ofReal (φp t)) < posInf :=
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
          (fun t => ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a ty) t)
          (fun t => ofReal |φp t| * TINT_DEF_00024_nnIndicator (Set.Icc a b) t)).1 fun t => by
          by_cases ht : t ∈ Set.Icc a ty
          · have htb : t ∈ Set.Icc a b := ⟨ht.1, le_trans ht.2 hty_I.2⟩
            simp only [TINT_DEF_00024_nnIndicator, if_pos ht, if_pos htb, mul_one, abs_of_nonneg (hφp_nn t)]
            exact le_rfl
          · simp only [TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _)
          (lt_of_le_of_lt h54.2.2.2.1 (by rw [ofReal_of_nonneg (totalVar_nonneg_ftc hab hφ_cb.2.2)]; trivial))
      obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
      rw [hreq] at hnn_eq ⊢
      have hr_eq : r = y' - c := hnn_eq
      have : TINT_DEF_00015_NNExtReal.finite r hr = TINT_DEF_00015_NNExtReal.finite (y' - c) (sub_nonneg.mpr hy'_I.1) := by
        cases hr_eq; rfl
      rw [this, ofReal_of_nonneg (sub_nonneg.mpr hy'_I.1)]
  have hmeas_eq : ∀ B ∈ (TINT_DEF_00019_borelSigmaR).sets,
      TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d ∩ B) =
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b ∩ φ ⁻¹' B) (fun t => ofReal (φp t)) := by
    intro B hB
    have hu := TINT_COR_00010_uniqueness_pi_system hPpi ν muCD hagree_pi
      (fun k : ℕ => Set.Iic (d + (k : ℝ)))
      (fun k => ⟨d + (k : ℝ), rfl⟩)
      (fun m n hmn x hx => le_trans hx (by change d + (m : ℝ) ≤ d + (n : ℝ); linarith [show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hmn]))
      (by ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
          obtain ⟨k, hk⟩ := exists_nat_ge (x - d); exact ⟨k, by linarith⟩)
      (fun k => by
        rw [hagree_pi _ ⟨d + (k : ℝ), rfl⟩]
        have hsub : Set.Icc c d ∩ Set.Iic (d + (k : ℝ)) = Set.Icc c d :=
          Set.inter_eq_left.mpr fun s hs => le_trans hs.2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
        change TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d ∩ Set.Iic (d + (k : ℝ))) < posInf
        rw [hsub, (lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).2,
            ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt hcd))]; trivial)
      B (hgen_pi.symm ▸ hB)
    exact hu.symm
  -- Parte (1): funciones Borel no negativas vía simples diádicas y MCT
  have hpart1 : ∀ g : ℝ → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00023_NNMeasurable TINT_DEF_00019_borelSigmaR g →
      TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun t => g (φ t) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) ∧
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) g =
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
        (fun t => g (φ t) * ofReal (max (φp t) 0)) := by
    intro g hg
    have hgφ_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun t => g (φ t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) := fun r => by
      have heq : { t : ℝ | TINT_DEF_00015_ExtReal.finite r < (g (φ t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t).toExtReal } =
          if r < 0 then (Set.Icc a b ∩ φ ⁻¹' { y | TINT_DEF_00015_ExtReal.finite r < (g y).toExtReal }) ∪ (Set.Icc a b)ᶜ
          else Set.Icc a b ∩ φ ⁻¹' { y | TINT_DEF_00015_ExtReal.finite r < (g y).toExtReal } := by
        ext t; by_cases ht : t ∈ Set.Icc a b <;> by_cases hr : r < 0
        · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_compl_iff, ht, true_and, not_true_eq_false, or_false, if_pos hr]
          have h1 : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 1 := if_pos ht
          rw [h1, mul_one]
        · simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, ht, true_and, if_neg hr]
          have h1 : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 1 := if_pos ht
          rw [h1, mul_one]
        · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, ht, not_false_eq_true,
            or_true, if_pos hr, iff_true]
          have h0 : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 0 := if_neg ht
          rw [h0, mul_zero]; exact hr
        · simp only [Set.mem_setOf_eq, Set.mem_inter_iff, ht, false_and, if_neg hr, iff_false]
          have h0 : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 0 := if_neg ht
          rw [h0, mul_zero]; exact not_lt.mpr (le_of_not_gt hr)
      rw [heq]; split_ifs
      · exact TINT_DEF_00022_lebesgueSigma1D.union_mem (hpre_meas _ (hg r))
          (TINT_DEF_00022_lebesgueSigma1D.compl_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1)
      · exact hpre_meas _ (hg r)
    have hprod_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun t => g (φ t) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) := by
      have heq : (fun t => g (φ t) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) =
          fun t => (g (φ t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) * ofReal (φp t) := funext fun t => by
        rw [hmax_eq t]
        by_cases ht : t ∈ Set.Icc a b <;> simp [TINT_DEF_00024_nnIndicator, ht]
      rw [heq]; exact nnMeasurable_mul hgφ_m hφp_nn_m
    refine ⟨hprod_m, ?_⟩
    -- Paso 1a: indicatrices Borel
    have h_ind : ∀ B ∈ (TINT_DEF_00019_borelSigmaR).sets,
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) (TINT_DEF_00024_nnIndicator B) =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
          (fun t => TINT_DEF_00024_nnIndicator B (φ t) * ofReal (φp t)) := fun B hB => by
      have hL : (fun y => TINT_DEF_00024_nnIndicator B y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) =
          TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ B) := funext fun y => by
        by_cases h1 : y ∈ Set.Icc c d <;> by_cases h2 : y ∈ B <;> simp [TINT_DEF_00024_nnIndicator, h1, h2]
      have hR : (fun t => TINT_DEF_00024_nnIndicator B (φ t) * ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) =
          fun t => ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' B) t := funext fun t => by
        by_cases h1 : t ∈ Set.Icc a b <;> by_cases h2 : φ t ∈ B <;> simp [TINT_DEF_00024_nnIndicator, h1, h2]
      unfold TINT_DEF_00026_nnIntegralOn; rw [hL, hR]
      rw [nnIntegral_nnIndicator_ftc TINT_DEF_00022_lebesgueMeasure1D
        (TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).1 (hborel_sub_leb B hB))]
      exact hmeas_eq B hB
    -- Paso 1b: simples Borel no negativas
    have h_simple : ∀ s : TINT_DEF_00024_SimpleNNFun TINT_DEF_00019_borelSigmaR,
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) s.toNNFun =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
          (fun t => s.toNNFun (φ t) * ofReal (φp t)) := fun s => by
      have hrepr : ∀ (vals : Finset ℝ), (∀ y, s y ∈ vals) → (∀ r ∈ vals, 0 ≤ r) →
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) s.toNNFun =
          ∑ r ∈ vals, ofReal r * TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d ∩ TINT_DEF_00025_levelSet s r) ∧
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun t => s.toNNFun (φ t) * ofReal (φp t)) =
          ∑ r ∈ vals, ofReal r * TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
            (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s r) (fun t => ofReal (φp t)) := fun vals hvals hvals_nn => by
        have hlev_m : ∀ r, TINT_DEF_00025_levelSet s r ∈ TINT_DEF_00019_borelSigmaR.sets := fun r => by
          have heq : TINT_DEF_00025_levelSet s r =
              (⋂ k : ℕ, { y : ℝ | TINT_DEF_00015_ExtReal.finite (r - 1 / ((k + 1 : ℕ) : ℝ)) < .finite (s y) }) ∩
              ({ y : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (s y) }ᶜ) := by
            ext y; simp only [TINT_DEF_00025_levelSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
            constructor
            · intro h; rw [h]; refine ⟨fun k => show r - 1 / ((k + 1 : ℕ) : ℝ) < r by
                linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity],
                fun hlt => lt_irrefl r hlt⟩
            · rintro ⟨h1, h2⟩
              have hle : s y ≤ r := le_of_not_gt h2
              have hge : r ≤ s y := by
                by_contra hlt; push Not at hlt
                obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - s y))
                have hk' : 1 / ((k + 1 : ℕ) : ℝ) < r - s y := by
                  rw [div_lt_iff₀ (by positivity)]
                  have hkm : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
                  have := (div_lt_iff₀ (by linarith : 0 < r - s y)).mp (lt_trans hk hkm); linarith
                linarith [show r - 1 / ((k + 1 : ℕ) : ℝ) < s y from h1 k]
              exact le_antisymm hle hge
          rw [heq]
          refine TINT_DEF_00019_borelSigmaR.inter_mem ?_ (TINT_DEF_00019_borelSigmaR.compl_mem (s.measurable r))
          have hU : (⋂ k : ℕ, { y : ℝ | TINT_DEF_00015_ExtReal.finite (r - 1 / ((k + 1 : ℕ) : ℝ)) < .finite (s y) }) =
              (⋃ k : ℕ, ({ y : ℝ | TINT_DEF_00015_ExtReal.finite (r - 1 / ((k + 1 : ℕ) : ℝ)) < .finite (s y) })ᶜ)ᶜ := by
            ext y; simp
          rw [hU]
          exact TINT_DEF_00019_borelSigmaR.compl_mem (TINT_DEF_00019_borelSigmaR.iUnion_mem _ fun k =>
            TINT_DEF_00019_borelSigmaR.compl_mem (s.measurable _))
        have hsum_L : ∀ (S : Finset ℝ), (∀ r ∈ S, 0 ≤ r) →
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun y => ∑ r ∈ S, ofReal r * TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s r) y) =
            ∑ r ∈ S, ofReal r * TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d ∩ TINT_DEF_00025_levelSet s r) := fun S hS_nn => by
          induction S using Finset.induction_on with
          | empty => simpa using nnIntegral_zero_ftc TINT_DEF_00022_lebesgueMeasure1D
          | @insert r S hr ih =>
            have hpt : (fun y => ∑ q ∈ insert r S, ofReal q * TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s q) y) =
                fun y => (ofReal r * TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s r) y) +
                  ∑ q ∈ S, ofReal q * TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s q) y :=
              funext fun y => Finset.sum_insert hr
            have hm_q : ∀ q, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
                (fun y => ofReal q * TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s q) y) := fun q =>
              nnMeasurable_mul (nnMeasurable_const _ _) (nnMeasurable_nnIndicator_ftc
                (TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).1
                  (hborel_sub_leb _ (hlev_m q))))
            have hm_S : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
                (fun y => ∑ q ∈ S, ofReal q * TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s q) y) := by
              clear hpt ih hr hS_nn; induction S using Finset.induction_on with
              | empty => simpa using nnMeasurable_const _ 0
              | @insert q T hq ihT =>
                have : (fun y => ∑ p ∈ insert q T, ofReal p * TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s p) y) =
                    fun y => (ofReal q * TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s q) y) +
                      ∑ p ∈ T, ofReal p * TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s p) y :=
                  funext fun y => Finset.sum_insert hq
                rw [this]; exact nnMeasurable_add (hm_q q) ihT
            rw [hpt, (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D (hm_q r) hm_S).1,
                ih (fun q hq => hS_nn q (Finset.mem_insert_of_mem hq)),
                Finset.sum_insert hr,
                (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
                  (TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s r))
                  (TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s r))).2.2.1 r (hS_nn r (Finset.mem_insert_self r S)),
                nnIntegral_nnIndicator_ftc _ (TINT_DEF_00022_lebesgueSigma1D.inter_mem
                  (lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).1 (hborel_sub_leb _ (hlev_m r)))]
        have hsum_R : ∀ (S : Finset ℝ), (∀ r ∈ S, 0 ≤ r) →
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun t => ∑ r ∈ S, ofReal r * (ofReal (φp t) *
                TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s r) t)) =
            ∑ r ∈ S, ofReal r * TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
              (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s r) (fun t => ofReal (φp t)) := fun S hS_nn => by
          induction S using Finset.induction_on with
          | empty => simpa using nnIntegral_zero_ftc TINT_DEF_00022_lebesgueMeasure1D
          | @insert r S hr ih =>
            have hpt : (fun t => ∑ q ∈ insert r S, ofReal q * (ofReal (φp t) *
                  TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s q) t)) =
                fun t => (ofReal r * (ofReal (φp t) *
                    TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s r) t)) +
                  ∑ q ∈ S, ofReal q * (ofReal (φp t) *
                    TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s q) t) :=
              funext fun t => Finset.sum_insert hr
            have hm_q : ∀ q, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
                (fun t => ofReal q * (ofReal (φp t) *
                  TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s q) t)) := fun q =>
              nnMeasurable_mul (nnMeasurable_const _ _) (nnMeasurable_mul hφp_nn_m
                (nnMeasurable_nnIndicator_ftc (hpre_meas _ (hlev_m q))))
            have hm_S : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
                (fun t => ∑ q ∈ S, ofReal q * (ofReal (φp t) *
                  TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s q) t)) := by
              clear hpt ih hr hS_nn; induction S using Finset.induction_on with
              | empty => simpa using nnMeasurable_const _ 0
              | @insert q T hq ihT =>
                have : (fun t => ∑ p ∈ insert q T, ofReal p * (ofReal (φp t) *
                      TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s p) t)) =
                    fun t => (ofReal q * (ofReal (φp t) *
                        TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s q) t)) +
                      ∑ p ∈ T, ofReal p * (ofReal (φp t) *
                        TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s p) t) :=
                  funext fun t => Finset.sum_insert hq
                rw [this]; exact nnMeasurable_add (hm_q q) ihT
            rw [hpt, (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D (hm_q r) hm_S).1,
                ih (fun q hq => hS_nn q (Finset.mem_insert_of_mem hq)),
                Finset.sum_insert hr,
                (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
                  (fun t => ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s r) t)
                  (fun t => ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s r) t)).2.2.1 r (hS_nn r (Finset.mem_insert_self r S))]
            rfl
        have hpt_L : (fun y => s.toNNFun y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) =
            fun y => ∑ r ∈ vals, ofReal r * TINT_DEF_00024_nnIndicator (Set.Icc c d ∩ TINT_DEF_00025_levelSet s r) y :=
          funext fun y => by
            rw [Finset.sum_eq_single (s y)]
            · by_cases hy : y ∈ Set.Icc c d
              · simp [TINT_DEF_00024_SimpleNNFun.toNNFun, TINT_DEF_00024_nnIndicator,
                  TINT_DEF_00025_levelSet, TINT_DEF_00024_SimpleNNFun.fiber, hy, ofReal_of_nonneg (s.nonneg y)]
              · simp [TINT_DEF_00024_nnIndicator, hy]
            · intro r _ hne; simp [TINT_DEF_00024_nnIndicator, TINT_DEF_00025_levelSet, TINT_DEF_00024_SimpleNNFun.fiber, Ne.symm hne]
            · intro hnot; exact (hnot (hvals y)).elim
        have hpt_R : (fun t => s.toNNFun (φ t) * ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) =
            fun t => ∑ r ∈ vals, ofReal r * (ofReal (φp t) *
              TINT_DEF_00024_nnIndicator (Set.Icc a b ∩ φ ⁻¹' TINT_DEF_00025_levelSet s r) t) :=
          funext fun t => by
            rw [Finset.sum_eq_single (s (φ t))]
            · by_cases ht : t ∈ Set.Icc a b
              · simp [TINT_DEF_00024_SimpleNNFun.toNNFun, TINT_DEF_00024_nnIndicator,
                  TINT_DEF_00025_levelSet, TINT_DEF_00024_SimpleNNFun.fiber, ht, ofReal_of_nonneg (s.nonneg (φ t))]
              · simp [TINT_DEF_00024_nnIndicator, ht]
            · intro r _ hne; simp [TINT_DEF_00024_nnIndicator, TINT_DEF_00025_levelSet, TINT_DEF_00024_SimpleNNFun.fiber, Ne.symm hne]
            · intro hnot; exact (hnot (hvals (φ t))).elim
        exact ⟨by unfold TINT_DEF_00026_nnIntegralOn; rw [hpt_L]; exact hsum_L vals hvals_nn,
               by unfold TINT_DEF_00026_nnIntegralOn; rw [hpt_R]; exact hsum_R vals hvals_nn⟩
      have hpair := hrepr s.finite_range.toFinset (fun y => s.finite_range.mem_toFinset.mpr ⟨y, rfl⟩)
        (fun r hr => by obtain ⟨y, rfl⟩ := s.finite_range.mem_toFinset.mp hr; exact s.nonneg y)
      rw [hpair.1, hpair.2]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hlev_m : TINT_DEF_00025_levelSet s r ∈ TINT_DEF_00019_borelSigmaR.sets := by
        have heq : TINT_DEF_00025_levelSet s r =
            (⋂ k : ℕ, { y : ℝ | TINT_DEF_00015_ExtReal.finite (r - 1 / ((k + 1 : ℕ) : ℝ)) < .finite (s y) }) ∩
            ({ y : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (s y) }ᶜ) := by
          ext y; simp only [TINT_DEF_00025_levelSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
          constructor
          · intro h; rw [h]; refine ⟨fun k => show r - 1 / ((k + 1 : ℕ) : ℝ) < r by
              linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity],
              fun hlt => lt_irrefl r hlt⟩
          · rintro ⟨h1, h2⟩
            have hle : s y ≤ r := le_of_not_gt h2
            have hge : r ≤ s y := by
              by_contra hlt; push Not at hlt
              obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - s y))
              have hk' : 1 / ((k + 1 : ℕ) : ℝ) < r - s y := by
                rw [div_lt_iff₀ (by positivity)]
                have hkm : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
                have := (div_lt_iff₀ (by linarith : 0 < r - s y)).mp (lt_trans hk hkm); linarith
              linarith [show r - 1 / ((k + 1 : ℕ) : ℝ) < s y from h1 k]
            exact le_antisymm hle hge
        rw [heq]
        refine TINT_DEF_00019_borelSigmaR.inter_mem ?_ (TINT_DEF_00019_borelSigmaR.compl_mem (s.measurable r))
        have hU : (⋂ k : ℕ, { y : ℝ | TINT_DEF_00015_ExtReal.finite (r - 1 / ((k + 1 : ℕ) : ℝ)) < .finite (s y) }) =
            (⋃ k : ℕ, ({ y : ℝ | TINT_DEF_00015_ExtReal.finite (r - 1 / ((k + 1 : ℕ) : ℝ)) < .finite (s y) })ᶜ)ᶜ := by
          ext y; simp
        rw [hU]
        exact TINT_DEF_00019_borelSigmaR.compl_mem (TINT_DEF_00019_borelSigmaR.iUnion_mem _ fun k =>
          TINT_DEF_00019_borelSigmaR.compl_mem (s.measurable _))
      exact hmeas_eq _ hlev_m
    -- Paso 1c: aproximación diádica + Beppo Levi (MCT)
    let s := TINT_THM_00028_dyadicApprox g hg
    have hs := TINT_THM_00028_simple_approximation g hg
    have hmL : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun y => (s k).toNNFun y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) := fun k =>
      nnMeasurable_mul (fun r => hborel_sub_leb _ ((s k).measurable r))
        (nnMeasurable_nnIndicator_ftc (lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).1)
    have hmR : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun t => (s k).toNNFun (φ t) * ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) := fun k => by
      have hsk_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
          (fun t => (s k).toNNFun (φ t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) := fun r => by
        have heq : { t : ℝ | TINT_DEF_00015_ExtReal.finite r < ((s k).toNNFun (φ t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t).toExtReal } =
            if r < 0 then (Set.Icc a b ∩ φ ⁻¹' { y | TINT_DEF_00015_ExtReal.finite r < ((s k).toNNFun y).toExtReal }) ∪ (Set.Icc a b)ᶜ
            else Set.Icc a b ∩ φ ⁻¹' { y | TINT_DEF_00015_ExtReal.finite r < ((s k).toNNFun y).toExtReal } := by
          ext t; by_cases ht : t ∈ Set.Icc a b <;> by_cases hr : r < 0
          · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_compl_iff, ht, true_and, not_true_eq_false, or_false, if_pos hr]
            have h1 : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 1 := if_pos ht
            rw [h1, mul_one]
          · simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, ht, true_and, if_neg hr]
            have h1 : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 1 := if_pos ht
            rw [h1, mul_one]
          · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, ht, not_false_eq_true,
              or_true, if_pos hr, iff_true]
            have h0 : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 0 := if_neg ht
            rw [h0, mul_zero]; exact hr
          · simp only [Set.mem_setOf_eq, Set.mem_inter_iff, ht, false_and, if_neg hr, iff_false]
            have h0 : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 0 := if_neg ht
            rw [h0, mul_zero]; exact not_lt.mpr (le_of_not_gt hr)
        rw [heq]; split_ifs
        · exact TINT_DEF_00022_lebesgueSigma1D.union_mem (hpre_meas _ ((s k).measurable r))
            (TINT_DEF_00022_lebesgueSigma1D.compl_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1)
        · exact hpre_meas _ ((s k).measurable r)
      have heq : (fun t => (s k).toNNFun (φ t) * ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) =
          fun t => ((s k).toNNFun (φ t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) * ofReal (φp t) :=
        funext fun t => by by_cases ht : t ∈ Set.Icc a b <;> simp [TINT_DEF_00024_nnIndicator, ht]
      rw [heq]; exact nnMeasurable_mul hsk_m hφp_nn_m
    have hmonoL : ∀ k y, (s k).toNNFun y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y ≤
        (s (k + 1)).toNNFun y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y := fun k y =>
      mul_le_mul' (hs.2.1 k y) le_rfl
    have hmonoR : ∀ k t, (s k).toNNFun (φ t) * ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t ≤
        (s (k + 1)).toNNFun (φ t) * ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t := fun k t =>
      mul_le_mul' (mul_le_mul' (hs.2.1 k (φ t)) le_rfl) le_rfl
    have hsupL : nnSeqSup (fun k y => (s k).toNNFun y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) =
        fun y => g y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y := funext fun y => by
      by_cases hy : y ∈ Set.Icc c d
      · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]; exact hs.2.2.2.1 y
      · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
        exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; exact le_rfl)) (TINT_DEF_00015_NNExtReal.zero_le _)
    have hsupR : nnSeqSup (fun k t => (s k).toNNFun (φ t) * ofReal (φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) =
        fun t => g (φ t) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t := funext fun t => by
      rw [hmax_eq t]
      by_cases ht : t ∈ Set.Icc a b
      · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_pos ht, mul_one]
        by_cases hp0 : φp t = 0
        · rw [hp0, ofReal_zero_ftc]
          simp only [mul_zero]
          exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; exact le_rfl)) (TINT_DEF_00015_NNExtReal.zero_le _)
        · have hp_pos : 0 < φp t := lt_of_le_of_ne (hφp_nn t) (Ne.symm hp0)
          refine le_antisymm (nnSup_le (by rintro _ ⟨k, rfl⟩; exact mul_le_mul' (hs.2.2.1 k (φ t)) le_rfl)) ?_
          cases hgv : g (φ t) with
          | finite r hr =>
            rw [ofReal_of_nonneg (hφp_nn t)]
            refine le_of_forall_lt fun c hc => ?_
            cases c with
            | posInf => exact (not_lt.mpr (by change TINT_DEF_00015_NNExtReal.mul _ _ ≤ .posInf; cases TINT_DEF_00015_NNExtReal.mul _ _ <;> trivial) hc).elim
            | finite rc hrc =>
              change rc < r * φp t at hc
              have hlt_s : ofReal (rc / φp t) < TINT_PRO_00023_nnSup (Set.range fun k => (s k).toNNFun (φ t)) := by
                rw [hs.2.2.2.1 (φ t), hgv, ofReal_of_nonneg (div_nonneg hrc (le_of_lt hp_pos))]
                change rc / φp t < r; rw [div_lt_iff₀ hp_pos]; exact hc
              obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_nnSup hlt_s
              refine lt_of_lt_of_le ?_ (le_nnSup ⟨k, rfl⟩)
              rw [ofReal_of_nonneg (div_nonneg hrc (le_of_lt hp_pos))] at hk
              change rc < s k (φ t) * φp t
              exact (div_lt_iff₀ hp_pos).mp hk
          | posInf =>
            have hmul_inf : posInf * ofReal (φp t) = posInf := by
              rw [ofReal_of_nonneg (hφp_nn t)]
              change TINT_DEF_00015_NNExtReal.mul .posInf (.finite (φp t) _) = .posInf
              simp [TINT_DEF_00015_NNExtReal.mul, hp_pos.ne']
            rw [hmul_inf]
            refine le_of_forall_lt fun c hc => ?_
            cases c with
            | posInf => exact (lt_irrefl _ hc).elim
            | finite rc hrc =>
              have hlt_s : ofReal (rc / φp t) < TINT_PRO_00023_nnSup (Set.range fun k => (s k).toNNFun (φ t)) := by
                rw [hs.2.2.2.1 (φ t), hgv, ofReal_of_nonneg (div_nonneg hrc (le_of_lt hp_pos))]; trivial
              obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_nnSup hlt_s
              refine lt_of_lt_of_le ?_ (le_nnSup ⟨k, rfl⟩)
              rw [ofReal_of_nonneg (hφp_nn t)]
              rw [ofReal_of_nonneg (div_nonneg hrc (le_of_lt hp_pos))] at hk
              change rc < s k (φ t) * φp t
              exact (div_lt_iff₀ hp_pos).mp hk
      · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero]
        exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; exact le_rfl)) (TINT_DEF_00015_NNExtReal.zero_le _)
    have hmctL := (TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D _ hmL hmonoL).2
    have hmctR := (TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D _ hmR hmonoR).2
    rw [hsupL] at hmctL; rw [hsupR] at hmctR
    unfold TINT_DEF_00026_nnIntegralOn; rw [hmctL, hmctR]
    congr 1; ext v; simp only [Set.mem_range]; constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (h_simple (s k)).symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, h_simple (s k)⟩
  -- Parte (2): funciones `ℒ¹([c, d], λ₁)` vía representante Borel fuera de un Borel nulo
  refine ⟨hpart1, fun g hg => ?_⟩
  intro h
  have hborel_rep : ∀ (u : ℝ → TINT_DEF_00015_NNExtReal),
      TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fun y => u y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) →
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) u < posInf →
      ∃ (uB : ℝ → TINT_DEF_00015_NNExtReal) (G : Set ℝ),
        TINT_DEF_00023_NNMeasurable TINT_DEF_00019_borelSigmaR uB ∧
        G ∈ TINT_DEF_00019_borelSigmaR.sets ∧
        TINT_DEF_00022_lebesgueMeasure1D G = 0 ∧
        (∀ y ∈ Set.Icc c d \ G, uB y = u y) := by
    intro u hum _
    -- Aproximación interior Borel para todo Lebesgue-medible `A ⊆ [c, d]` vía `G_δ` del complemento
    have hinner_Borel : ∀ A : Set ℝ, A ∈ TINT_DEF_00022_lebesgueSigma1D.sets → A ⊆ Set.Icc c d →
        ∃ F : Set ℝ, F ∈ TINT_DEF_00019_borelSigmaR.sets ∧ F ⊆ A ∧
          TINT_DEF_00022_lebesgueMeasure1D (A \ F) = 0 := fun A hAm hAsub => by
      let Ac := Set.Icc c d ∩ Aᶜ
      have hAc_m : Ac ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).1
          (TINT_DEF_00022_lebesgueSigma1D.compl_mem hAm)
      have hAc_fin : TINT_DEF_00022_lebesgueOuter1D Ac < posInf :=
        lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left)
          (by change TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) < posInf
              rw [(lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).2,
                  ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt hcd))]; trivial)
      have hU_ex : ∀ k : ℕ, ∃ U : Set ℝ, IsOpen U ∧ Ac ⊆ U ∧
          TINT_DEF_00022_lebesgueMeasure1D U < TINT_DEF_00022_lebesgueMeasure1D Ac + ofReal (1 / ((k + 1 : ℕ) : ℝ)) :=
        fun k => lebesgue1D_open_cover_of_finite (by positivity) hAc_fin
      let U : ℕ → Set ℝ := fun k => (hU_ex k).choose
      let G : Set ℝ := ⋂ k : ℕ, U k
      have hG_b : G ∈ TINT_DEF_00019_borelSigmaR.sets := by
        have heq : G = (⋃ k : ℕ, (U k)ᶜ)ᶜ := by ext y; simp [G]
        rw [heq]; exact TINT_DEF_00019_borelSigmaR.compl_mem
          (TINT_DEF_00019_borelSigmaR.iUnion_mem _ fun k =>
            TINT_DEF_00019_borelSigmaR.compl_mem (fun _ hN => hN (hU_ex k).choose_spec.1))
      have hAcG : Ac ⊆ G := Set.subset_iInter fun k => (hU_ex k).choose_spec.2.1
      have hGA_0 : TINT_DEF_00022_lebesgueMeasure1D (G \ Ac) = 0 := by
        obtain ⟨rv, hrv, hrveq⟩ := (lt_posInf_iff_exists_finite _).mp hAc_fin
        have hGm := hborel_sub_leb G hG_b
        have hle_k : ∀ k : ℕ, TINT_DEF_00022_lebesgueMeasure1D (G \ Ac) ≤ ofReal (1 / ((k + 1 : ℕ) : ℝ)) := fun k => by
          have hadd := TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hAc_m hGm hAcG
          have hle_U := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hGm
            (lebesgue1D_open_mem (hU_ex k).choose_spec.1) (Set.iInter_subset U k)).2.1
          have hlt := lt_of_le_of_lt hle_U (hU_ex k).choose_spec.2.2
          have hsplit := hadd.1
          rw [show TINT_DEF_00022_lebesgueMeasure1D Ac = .finite rv hrv from hrveq] at hsplit hlt
          cases hgv : TINT_DEF_00022_lebesgueMeasure1D (G \ Ac) with
          | posInf =>
            rw [hgv] at hsplit
            have : TINT_DEF_00022_lebesgueMeasure1D G = posInf := by rw [hsplit]; rfl
            rw [this, ofReal_of_nonneg (by positivity)] at hlt; exact (nomatch hlt)
          | finite rg hrg =>
            rw [hgv] at hsplit
            have hGeq : TINT_DEF_00022_lebesgueMeasure1D G = .finite (rv + rg) (add_nonneg hrv hrg) := by
              rw [hsplit]; rfl
            rw [hGeq, ofReal_of_nonneg (by positivity)] at hlt
            change rv + rg < rv + 1 / ((k + 1 : ℕ) : ℝ) at hlt
            rw [ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ))]
            change rg ≤ 1 / ((k + 1 : ℕ) : ℝ); linarith
        refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
        cases hgv : TINT_DEF_00022_lebesgueMeasure1D (G \ Ac) with
        | posInf => have := hle_k 0; rw [hgv, ofReal_of_nonneg (by positivity)] at this; exact (nomatch this)
        | finite rg hrg =>
          change rg ≤ 0; by_contra hpos; push Not at hpos
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / rg)
          have hbd := hle_k k; rw [hgv, ofReal_of_nonneg (by positivity)] at hbd
          change rg ≤ 1 / ((k + 1 : ℕ) : ℝ) at hbd
          have hm' : 1 / ((k + 1 : ℕ) : ℝ) < rg := by
            rw [div_lt_iff₀ (by positivity)]
            have hkm : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
            have := (div_lt_iff₀ hpos).mp (lt_trans hk hkm); linarith
          linarith
      let F : Set ℝ := Set.Icc c d ∩ Gᶜ
      have hF_b : F ∈ TINT_DEF_00019_borelSigmaR.sets := by
        have hIcc_b : Set.Icc c d ∈ TINT_DEF_00019_borelSigmaR.sets := by
          have heq : Set.Icc c d = (Set.Iio c ∪ Set.Ioi d)ᶜ := by
            ext y; simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or]
            exact ⟨fun h => ⟨not_lt_of_ge h.1, not_lt_of_ge h.2⟩, fun h => ⟨le_of_not_gt h.1, le_of_not_gt h.2⟩⟩
          rw [heq]; exact TINT_DEF_00019_borelSigmaR.compl_mem
            (TINT_DEF_00019_borelSigmaR.union_mem
              (fun _ hN => hN (show IsOpen (Set.Iio c) from isOpen_Iio))
              (fun _ hN => hN (show IsOpen (Set.Ioi d) from isOpen_Ioi)))
        exact TINT_DEF_00019_borelSigmaR.inter_mem hIcc_b (TINT_DEF_00019_borelSigmaR.compl_mem hG_b)
      have hFA : F ⊆ A := fun y ⟨hyI, hyG⟩ => by
        by_contra hyA; exact hyG (hAcG ⟨hyI, hyA⟩)
      have hAF_sub : A \ F ⊆ G \ Ac := fun y ⟨hyA, hyF⟩ => by
        refine ⟨by by_contra hyG; exact hyF ⟨hAsub hyA, hyG⟩, fun h => h.2 hyA⟩
      exact ⟨F, hF_b, hFA, le_antisymm
        (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hAF_sub) (le_of_eq hGA_0))
        (TINT_DEF_00015_NNExtReal.zero_le _)⟩
    -- Construir `uB := sup_k s̃_k` a partir de aproximación diádica interiorizada
    let uI : ℝ → TINT_DEF_00015_NNExtReal := fun y => u y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y
    let s := TINT_THM_00028_dyadicApprox uI hum
    have hs := TINT_THM_00028_simple_approximation uI hum
    let lvl : ℕ → ℕ → Set ℝ := fun k j =>
      Set.Icc c d ∩ { y : ℝ | ((j : ℝ) / 2 ^ k) ≤ (uI y).toReal ∧ (uI y).toReal < ((j + 1 : ℕ) : ℝ) / 2 ^ k ∧ uI y < posInf }
    -- Usar directamente los conjuntos de nivel de `s k` sobre su rango finito
    have hsk_rep : ∀ k : ℕ, ∃ (sB : ℝ → TINT_DEF_00015_NNExtReal) (Nk : Set ℝ),
        TINT_DEF_00023_NNMeasurable TINT_DEF_00019_borelSigmaR sB ∧
        Nk ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
        TINT_DEF_00022_lebesgueMeasure1D Nk = 0 ∧
        (∀ y ∈ Set.Icc c d \ Nk, sB y = (s k).toNNFun y) := fun k => by
      let vals := (s k).finite_range.toFinset
      have hA_m : ∀ r ∈ vals, Set.Icc c d ∩ TINT_DEF_00025_levelSet (s k) r ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        fun r _ => by
          have hlev_m : TINT_DEF_00025_levelSet (s k) r ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
            have heq : TINT_DEF_00025_levelSet (s k) r =
                (⋂ m : ℕ, { y : ℝ | TINT_DEF_00015_ExtReal.finite (r - 1 / ((m + 1 : ℕ) : ℝ)) < .finite (s k y) }) ∩
                ({ y : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (s k y) }ᶜ) := by
              ext y; simp only [TINT_DEF_00025_levelSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
              constructor
              · intro h; rw [h]; refine ⟨fun m => show r - 1 / ((m + 1 : ℕ) : ℝ) < r by
                  linarith [show (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) by positivity], fun hlt => lt_irrefl r hlt⟩
              · rintro ⟨h1, h2⟩; refine le_antisymm (le_of_not_gt h2) ?_
                by_contra hlt; push Not at hlt
                obtain ⟨m, hm⟩ := exists_nat_gt (1 / (r - s k y))
                have hm' : 1 / ((m + 1 : ℕ) : ℝ) < r - s k y := by
                  rw [div_lt_iff₀ (by positivity)]
                  have hkm : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
                  have := (div_lt_iff₀ (by linarith : 0 < r - s k y)).mp (lt_trans hm hkm); linarith
                linarith [show r - 1 / ((m + 1 : ℕ) : ℝ) < s k y from h1 m]
            rw [heq]
            refine TINT_DEF_00022_lebesgueSigma1D.inter_mem ?_
              (TINT_DEF_00022_lebesgueSigma1D.compl_mem ((s k).measurable r))
            have hU : (⋂ m : ℕ, { y : ℝ | TINT_DEF_00015_ExtReal.finite (r - 1 / ((m + 1 : ℕ) : ℝ)) < .finite (s k y) }) =
                (⋃ m : ℕ, ({ y : ℝ | TINT_DEF_00015_ExtReal.finite (r - 1 / ((m + 1 : ℕ) : ℝ)) < .finite (s k y) })ᶜ)ᶜ := by
              ext y; simp
            rw [hU]
            exact TINT_DEF_00022_lebesgueSigma1D.compl_mem (TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ fun m =>
              TINT_DEF_00022_lebesgueSigma1D.compl_mem ((s k).measurable _))
          exact TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).1 hlev_m
      have hF_ex : ∀ r : ℝ, ∃ F : Set ℝ, F ∈ TINT_DEF_00019_borelSigmaR.sets ∧
          (r ∈ vals → F ⊆ Set.Icc c d ∩ TINT_DEF_00025_levelSet (s k) r ∧
            TINT_DEF_00022_lebesgueMeasure1D ((Set.Icc c d ∩ TINT_DEF_00025_levelSet (s k) r) \ F) = 0) :=
        fun r => by
          by_cases hr : r ∈ vals
          · obtain ⟨F, hFb, hFA, hF0⟩ := hinner_Borel _ (hA_m r hr) Set.inter_subset_left
            exact ⟨F, hFb, fun _ => ⟨hFA, hF0⟩⟩
          · exact ⟨∅, TINT_DEF_00019_borelSigmaR.empty_mem, fun h => (hr h).elim⟩
      let Fr : ℝ → Set ℝ := fun r => (hF_ex r).choose
      let sB : ℝ → TINT_DEF_00015_NNExtReal := fun y =>
        ∑ r ∈ vals, ofReal r * TINT_DEF_00024_nnIndicator (Fr r) y
      let Nk : Set ℝ := ⋃ r ∈ vals, ((Set.Icc c d ∩ TINT_DEF_00025_levelSet (s k) r) \ Fr r)
      have hsB_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00019_borelSigmaR sB := by
        suffices ∀ S : Finset ℝ, TINT_DEF_00023_NNMeasurable TINT_DEF_00019_borelSigmaR
            (fun y => ∑ r ∈ S, ofReal r * TINT_DEF_00024_nnIndicator (Fr r) y) from this vals
        intro S; induction S using Finset.induction_on with
        | empty => simpa using nnMeasurable_const _ 0
        | @insert r S hr ih =>
          have hpt : (fun y => ∑ q ∈ insert r S, ofReal q * TINT_DEF_00024_nnIndicator (Fr q) y) =
              fun y => (ofReal r * TINT_DEF_00024_nnIndicator (Fr r) y) +
                ∑ q ∈ S, ofReal q * TINT_DEF_00024_nnIndicator (Fr q) y := funext fun y => Finset.sum_insert hr
          rw [hpt]; exact nnMeasurable_add
            (nnMeasurable_mul (nnMeasurable_const _ _) (nnMeasurable_nnIndicator_ftc (hF_ex r).choose_spec.1)) ih
      have hNk_null : Nk ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧ TINT_DEF_00022_lebesgueMeasure1D Nk = 0 := by
        suffices ∀ S : Finset ℝ, (∀ r ∈ S, r ∈ vals) →
            (⋃ r ∈ S, ((Set.Icc c d ∩ TINT_DEF_00025_levelSet (s k) r) \ Fr r)) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
            TINT_DEF_00022_lebesgueMeasure1D (⋃ r ∈ S, ((Set.Icc c d ∩ TINT_DEF_00025_levelSet (s k) r) \ Fr r)) = 0 from
          this vals fun _ h => h
        intro S hS; induction S using Finset.induction_on with
        | empty => simp [TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty]
        | @insert r S hr ih =>
          rw [Finset.set_biUnion_insert]
          have hr_v := hS r (Finset.mem_insert_self r S)
          have hrest := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
          have h1_0 := ((hF_ex r).choose_spec.2 hr_v).2
          have h1_m := TINT_DEF_00022_lebesgueSigma1D.sdiff_mem (hA_m r hr_v) (hborel_sub_leb _ (hF_ex r).choose_spec.1)
          exact ⟨TINT_DEF_00022_lebesgueSigma1D.union_mem h1_m hrest.1,
            le_antisymm (le_trans (lebesgue1D_union_le _ _) (by
              change TINT_DEF_00022_lebesgueMeasure1D _ + TINT_DEF_00022_lebesgueMeasure1D _ ≤ 0
              rw [h1_0, hrest.2, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _)⟩
      refine ⟨sB, Nk, hsB_m, hNk_null.1, hNk_null.2, fun y ⟨hyI, hyN⟩ => ?_⟩
      have hrv : s k y ∈ vals := (s k).finite_range.mem_toFinset.mpr ⟨y, rfl⟩
      have hy_Fr : y ∈ Fr (s k y) := by
        by_contra hn; exact hyN (Set.mem_iUnion₂.mpr ⟨s k y, hrv, ⟨hyI, rfl⟩, hn⟩)
      dsimp only [sB]; rw [Finset.sum_eq_single (s k y)]
      · simp [TINT_DEF_00024_nnIndicator, hy_Fr, TINT_DEF_00024_SimpleNNFun.toNNFun,
          ofReal_of_nonneg ((s k).nonneg y)]
      · intro r hr hne
        have hn : y ∉ Fr r := fun h => hne (((hF_ex r).choose_spec.2 hr).1 h).2.symm
        simp [TINT_DEF_00024_nnIndicator, hn]
      · intro hnot; exact (hnot hrv).elim
    let sB : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun k => (hsk_rep k).choose
    let Nk : ℕ → Set ℝ := fun k => (hsk_rep k).choose_spec.choose
    let Nall : Set ℝ := ⋃ k : ℕ, Nk k
    have hNall_0 : TINT_DEF_00022_lebesgueOuter1D Nall = 0 :=
      le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.iUnion_le Nk) (by
        have hz : ∀ k, TINT_DEF_00022_lebesgueOuter1D (Nk k) = 0 :=
          fun k => (hsk_rep k).choose_spec.choose_spec.2.2.1
        simp_rw [hz]; exact le_of_eq TINT_DEF_00016_extSeries_zero)) (TINT_DEF_00015_NNExtReal.zero_le _)
    -- Envolver `Nall` en un Borel nulo `G`
    have hG_ex : ∀ m : ℕ, ∃ U : Set ℝ, IsOpen U ∧ Nall ⊆ U ∧
        TINT_DEF_00022_lebesgueMeasure1D U < ofReal (1 / ((m + 1 : ℕ) : ℝ)) := fun m => by
      obtain ⟨U, hUo, hNU, hUlt⟩ := lebesgue1D_open_cover_of_finite (by positivity : 0 < 1 / ((m + 1 : ℕ) : ℝ))
        (by rw [hNall_0]; trivial)
      exact ⟨U, hUo, hNU, by simpa [hNall_0] using hUlt⟩
    let G : Set ℝ := ⋂ m : ℕ, (hG_ex m).choose
    have hG_b : G ∈ TINT_DEF_00019_borelSigmaR.sets := by
      have heq : G = (⋃ m : ℕ, ((hG_ex m).choose)ᶜ)ᶜ := by ext y; simp [G]
      rw [heq]; exact TINT_DEF_00019_borelSigmaR.compl_mem
        (TINT_DEF_00019_borelSigmaR.iUnion_mem _ fun m =>
          TINT_DEF_00019_borelSigmaR.compl_mem (fun _ hN => hN (hG_ex m).choose_spec.1))
    have hNall_G : Nall ⊆ G := Set.subset_iInter fun m => (hG_ex m).choose_spec.2.1
    have hG_0 : TINT_DEF_00022_lebesgueMeasure1D G = 0 := by
      refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
      have hle : ∀ m : ℕ, TINT_DEF_00022_lebesgueMeasure1D G ≤ ofReal (1 / ((m + 1 : ℕ) : ℝ)) := fun m =>
        le_trans ((TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
          (hborel_sub_leb G hG_b) (lebesgue1D_open_mem (hG_ex m).choose_spec.1)
          (Set.iInter_subset _ m)).2.1) (le_of_lt (hG_ex m).choose_spec.2.2)
      cases hgv : TINT_DEF_00022_lebesgueMeasure1D G with
      | posInf => have := hle 0; rw [hgv, ofReal_of_nonneg (by positivity)] at this; exact (nomatch this)
      | finite rg hrg =>
        change rg ≤ 0; by_contra hpos; push Not at hpos
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / rg)
        have := hle m; rw [hgv, ofReal_of_nonneg (by positivity)] at this
        change rg ≤ 1 / ((m + 1 : ℕ) : ℝ) at this
        have hm' : 1 / ((m + 1 : ℕ) : ℝ) < rg := by
          rw [div_lt_iff₀ (by positivity)]
          have hkm : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
          have := (div_lt_iff₀ hpos).mp (lt_trans hm hkm); linarith
        linarith
    let uB : ℝ → TINT_DEF_00015_NNExtReal := fun y => TINT_PRO_00023_nnSup (Set.range fun k => sB k y)
    have huB_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00019_borelSigmaR uB := fun r => by
      have heq : { y : ℝ | TINT_DEF_00015_ExtReal.finite r < (uB y).toExtReal } =
          if r < 0 then Set.univ
          else ⋃ k : ℕ, { y : ℝ | TINT_DEF_00015_ExtReal.finite r < (sB k y).toExtReal } := by
        ext y; simp only [Set.mem_setOf_eq, uB]
        by_cases hr : r < 0
        · rw [if_pos hr]; simp only [Set.mem_univ, iff_true]
          cases TINT_PRO_00023_nnSup (Set.range fun k => sB k y) with
          | posInf => trivial
          | finite v hv => exact show r < v from lt_of_lt_of_le hr hv
        · rw [if_neg hr]; simp only [Set.mem_iUnion]
          have hr_nn : 0 ≤ r := le_of_not_gt hr
          constructor
          · intro hlt
            have hlt_n : ofReal r < TINT_PRO_00023_nnSup (Set.range fun k => sB k y) := by
              rw [ofReal_of_nonneg hr_nn]
              cases hsup_v : TINT_PRO_00023_nnSup (Set.range fun k => sB k y) with
              | posInf => trivial
              | finite v hv => rw [hsup_v] at hlt; exact show r < v from hlt
            obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_nnSup hlt_n
            rw [ofReal_of_nonneg hr_nn] at hk
            refine ⟨k, ?_⟩
            change TINT_DEF_00015_ExtReal.finite r < (sB k y).toExtReal
            cases hsk : sB k y with
            | posInf => trivial
            | finite v hv =>
              change TINT_DEF_00015_NNExtReal.finite r hr_nn < sB k y at hk
              rw [hsk] at hk; exact show r < v from hk
          · rintro ⟨k, hk⟩
            have hle := le_nnSup (A := Set.range fun j => sB j y) ⟨k, rfl⟩
            dsimp only at hle
            cases hs_v : sB k y with
            | posInf =>
              rw [hs_v] at hle
              have : TINT_PRO_00023_nnSup (Set.range fun j => sB j y) = posInf :=
                le_antisymm (by cases TINT_PRO_00023_nnSup (Set.range fun j => sB j y) <;> trivial) hle
              rw [this]; trivial
            | finite v hv =>
              change TINT_DEF_00015_ExtReal.finite r < (sB k y).toExtReal at hk
              rw [hs_v] at hk
              cases hu_v : TINT_PRO_00023_nnSup (Set.range fun j => sB j y) with
              | posInf => trivial
              | finite w hw => rw [hs_v, hu_v] at hle; exact show r < w from lt_of_lt_of_le (show r < v from hk) (show v ≤ w from hle)
      rw [heq]; split_ifs
      · exact TINT_DEF_00019_borelSigmaR.univ_mem
      · exact TINT_DEF_00019_borelSigmaR.iUnion_mem _ fun k => (hsk_rep k).choose_spec.choose_spec.1 r
    refine ⟨uB, G, huB_m, hG_b, hG_0, fun y ⟨hyI, hyG⟩ => ?_⟩
    have heq_k : ∀ k, sB k y = (s k).toNNFun y := fun k =>
      (hsk_rep k).choose_spec.choose_spec.2.2.2 y ⟨hyI, fun hk => hyG (hNall_G (Set.mem_iUnion.mpr ⟨k, hk⟩))⟩
    dsimp only [uB]; simp_rw [heq_k]; rw [hs.2.2.2.1 y]
    dsimp only [uI]
    rw [show TINT_DEF_00024_nnIndicator (Set.Icc c d) y = 1 from if_pos hyI, mul_one]
  -- Aplicar `hborel_rep` a `g⁺` y `g⁻`
  let gI : ℝ → TINT_DEF_00015_ExtReal := fun y => TINT_CNV_00002_mulMeasure (g y) (extIndicator (Set.Icc c d) y)
  have hgpos_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun y => extPosPart (g y) * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) := by
    rw [← extPosPart_mul_extIndicator_gen g (Set.Icc c d)]
    exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hg.1 hg.1).2.2.2.2.1
  have hgneg_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun y => extNegPart (g y) * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) := by
    rw [← extNegPart_mul_extIndicator_gen g (Set.Icc c d)]
    exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hg.1 hg.1).2.2.2.2.2.1
  have hgpos_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) (fun y => extPosPart (g y)) < posInf := by
    change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun y => extPosPart (g y) * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) < posInf
    rw [← extPosPart_mul_extIndicator_gen g (Set.Icc c d)]; exact hg.2.1
  have hgneg_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) (fun y => extNegPart (g y)) < posInf := by
    change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun y => extNegPart (g y) * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) < posInf
    rw [← extNegPart_mul_extIndicator_gen g (Set.Icc c d)]; exact hg.2.2
  obtain ⟨gBp, Gp, hgBp_m, hGp_b, hGp_0, hgBp_eq⟩ := hborel_rep (fun y => extPosPart (g y)) hgpos_m hgpos_fin
  obtain ⟨gBn, Gn, hgBn_m, hGn_b, hGn_0, hgBn_eq⟩ := hborel_rep (fun y => extNegPart (g y)) hgneg_m hgneg_fin
  let E_inf : Set ℝ := Set.Icc c d ∩ ({ y | gBp y = posInf } ∪ { y | gBn y = posInf })
  have hEinf_b : E_inf ∈ TINT_DEF_00019_borelSigmaR.sets := by
    have hinf_m : ∀ (u : ℝ → TINT_DEF_00015_NNExtReal), TINT_DEF_00023_NNMeasurable TINT_DEF_00019_borelSigmaR u →
        { y | u y = posInf } ∈ TINT_DEF_00019_borelSigmaR.sets := fun u hu => by
      have heq : { y | u y = posInf } = ⋂ k : ℕ, { y | TINT_DEF_00015_ExtReal.finite (k : ℝ) < (u y).toExtReal } := by
        ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter]
        cases u y with
        | posInf =>
          constructor; · intro _ k; exact show TINT_DEF_00015_ExtReal.finite (k : ℝ) < .posInf from trivial
          · intro _; rfl
        | finite r hr =>
          constructor; · intro h; exact (nomatch h)
          · intro hall; obtain ⟨k, hk⟩ := exists_nat_ge r; exact absurd (hall k) (not_lt_of_ge hk)
      rw [heq]
      have hU : (⋂ k : ℕ, { y | TINT_DEF_00015_ExtReal.finite (k : ℝ) < (u y).toExtReal }) =
          (⋃ k : ℕ, ({ y | TINT_DEF_00015_ExtReal.finite (k : ℝ) < (u y).toExtReal })ᶜ)ᶜ := by ext y; simp
      rw [hU]; exact TINT_DEF_00019_borelSigmaR.compl_mem (TINT_DEF_00019_borelSigmaR.iUnion_mem _ fun k =>
        TINT_DEF_00019_borelSigmaR.compl_mem (hu k))
    have hIcc_b : Set.Icc c d ∈ TINT_DEF_00019_borelSigmaR.sets := by
      have heq : Set.Icc c d = (Set.Iio c ∪ Set.Ioi d)ᶜ := by
        ext y; simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or]
        exact ⟨fun h => ⟨not_lt_of_ge h.1, not_lt_of_ge h.2⟩, fun h => ⟨le_of_not_gt h.1, le_of_not_gt h.2⟩⟩
      rw [heq]; exact TINT_DEF_00019_borelSigmaR.compl_mem
        (TINT_DEF_00019_borelSigmaR.union_mem
          (fun _ hN => hN (show IsOpen (Set.Iio c) from isOpen_Iio))
          (fun _ hN => hN (show IsOpen (Set.Ioi d) from isOpen_Ioi)))
    exact TINT_DEF_00019_borelSigmaR.inter_mem hIcc_b
      (TINT_DEF_00019_borelSigmaR.union_mem (hinf_m gBp hgBp_m) (hinf_m gBn hgBn_m))
  let N : Set ℝ := Gp ∪ Gn ∪ E_inf
  have hN_b : N ∈ TINT_DEF_00019_borelSigmaR.sets :=
    TINT_DEF_00019_borelSigmaR.union_mem (TINT_DEF_00019_borelSigmaR.union_mem hGp_b hGn_b) hEinf_b
  have hN_0 : TINT_DEF_00022_lebesgueMeasure1D N = 0 := by
    have hG_m := TINT_DEF_00022_lebesgueSigma1D.union_mem (hborel_sub_leb Gp hGp_b) (hborel_sub_leb Gn hGn_b)
    have hG_0 : TINT_DEF_00022_lebesgueMeasure1D (Gp ∪ Gn) = 0 :=
      le_antisymm (le_trans (lebesgue1D_union_le Gp Gn) (by
        change TINT_DEF_00022_lebesgueMeasure1D Gp + TINT_DEF_00022_lebesgueMeasure1D Gn ≤ 0
        rw [hGp_0, hGn_0, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _)
    have hBp_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) gBp < posInf := by
      have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
          (fun y => gBp y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y =
            extPosPart (g y) * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) :=
        ⟨Gp, hborel_sub_leb Gp hGp_b, hGp_0, fun y hy => by
          by_cases hyI : y ∈ Set.Icc c d
          · simp [TINT_DEF_00024_nnIndicator, hyI, hgBp_eq y ⟨hyI, hy⟩]
          · simp [TINT_DEF_00024_nnIndicator, hyI]⟩
      unfold TINT_DEF_00026_nnIntegralOn
      rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae]; exact hgpos_fin
    have hBn_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) gBn < posInf := by
      have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
          (fun y => gBn y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y =
            extNegPart (g y) * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) :=
        ⟨Gn, hborel_sub_leb Gn hGn_b, hGn_0, fun y hy => by
          by_cases hyI : y ∈ Set.Icc c d
          · simp [TINT_DEF_00024_nnIndicator, hyI, hgBn_eq y ⟨hyI, hy⟩]
          · simp [TINT_DEF_00024_nnIndicator, hyI]⟩
      unfold TINT_DEF_00026_nnIntegralOn
      rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae]; exact hgneg_fin
    have hBp_inf0 := (TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D
      (nnMeasurable_mul (fun r => hborel_sub_leb _ (hgBp_m r))
        (nnMeasurable_nnIndicator_ftc (lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).1))).2 hBp_fin
    have hBn_inf0 := (TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D
      (nnMeasurable_mul (fun r => hborel_sub_leb _ (hgBn_m r))
        (nnMeasurable_nnIndicator_ftc (lebesgue1D_Icc_mem_and_vol (le_of_lt hcd)).1))).2 hBn_fin
    obtain ⟨Zp, hZpm, hZp0, hZpc⟩ := hBp_inf0
    obtain ⟨Zn, hZnm, hZn0, hZnc⟩ := hBn_inf0
    have hEinf_sub : E_inf ⊆ Zp ∪ Zn := fun y ⟨hyI, hyU⟩ => by
      by_contra hn; simp only [Set.mem_union, not_or] at hn
      rcases hyU with h1 | h2
      · have := hZpc y hn.1; simp only [TINT_DEF_00024_nnIndicator, if_pos hyI, mul_one] at this; rw [h1] at this; exact (lt_irrefl _ this).elim
      · have := hZnc y hn.2; simp only [TINT_DEF_00024_nnIndicator, if_pos hyI, mul_one] at this; rw [h2] at this; exact (lt_irrefl _ this).elim
    have hEinf_0 : TINT_DEF_00022_lebesgueMeasure1D E_inf = 0 :=
      le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hEinf_sub)
        (le_trans (lebesgue1D_union_le Zp Zn) (by
          change TINT_DEF_00022_lebesgueMeasure1D Zp + TINT_DEF_00022_lebesgueMeasure1D Zn ≤ 0
          rw [hZp0, hZn0, add_zero]))) (TINT_DEF_00015_NNExtReal.zero_le _)
    exact le_antisymm (le_trans (lebesgue1D_union_le (Gp ∪ Gn) E_inf) (by
      change TINT_DEF_00022_lebesgueMeasure1D (Gp ∪ Gn) + TINT_DEF_00022_lebesgueMeasure1D E_inf ≤ 0
      rw [hG_0, hEinf_0, add_zero])) (TINT_DEF_00015_NNExtReal.zero_le _)
  -- En `φ⁻¹(N) ∩ [a, b]`, `φ' = 0` `λ₁`-c.t.p.
  have hφp_zero_on_preN : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun t => t ∈ Set.Icc a b → φ t ∈ N → φp t = 0) := by
    have hInt0 : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b ∩ φ ⁻¹' N) (fun t => ofReal (φp t)) = 0 := by
      rw [← hmeas_eq N hN_b]
      exact le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right) (le_of_eq hN_0))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    have hzero := ((TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D
      (nnMeasurable_mul hφp_nn_m (nnMeasurable_nnIndicator_ftc (hpre_meas N hN_b)))).1).mp hInt0
    obtain ⟨Z, hZm, hZ0, hZc⟩ := hzero
    refine ⟨Z, hZm, hZ0, fun t ht htI htN => ?_⟩
    have h1 := hZc t ht
    simp only [TINT_DEF_00024_nnIndicator, if_pos (show t ∈ Set.Icc a b ∩ φ ⁻¹' N from ⟨htI, htN⟩), mul_one] at h1
    rw [ofReal_of_nonneg (hφp_nn t)] at h1
    exact congrArg TINT_DEF_00015_NNExtReal.toReal h1
  -- Representantes Borel finitos `gBp'` y `gBn'` anulados en `N`
  let gBp' : ℝ → TINT_DEF_00015_NNExtReal := fun y => gBp y * TINT_DEF_00024_nnIndicator Nᶜ y
  let gBn' : ℝ → TINT_DEF_00015_NNExtReal := fun y => gBn y * TINT_DEF_00024_nnIndicator Nᶜ y
  have hgBp'_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00019_borelSigmaR gBp' :=
    nnMeasurable_mul hgBp_m (nnMeasurable_nnIndicator_ftc (TINT_DEF_00019_borelSigmaR.compl_mem hN_b))
  have hgBn'_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00019_borelSigmaR gBn' :=
    nnMeasurable_mul hgBn_m (nnMeasurable_nnIndicator_ftc (TINT_DEF_00019_borelSigmaR.compl_mem hN_b))
  let hB : ℝ → TINT_DEF_00015_ExtReal := fun t =>
    TINT_CNV_00002_mulMeasure (.finite ((gBp' (φ t)).toReal - (gBn' (φ t)).toReal)) (.finite (φp t))
  have hhB_m : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun t => TINT_CNV_00002_mulMeasure (hB t) (extIndicator (Set.Icc a b) t)) := by
    have h1 := (hpart1 gBp' hgBp'_m).1
    have h2 := (hpart1 gBn' hgBn'_m).1
    have hfin_p : ∀ t, gBp' (φ t) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t =
        ofReal ((gBp' (φ t)).toReal * φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t := fun t => by
      rw [hmax_eq t]
      by_cases ht : t ∈ Set.Icc a b
      · have hφI : φ t ∈ Set.Icc c d :=
          ⟨by rw [← ha]; exact hmono ⟨le_rfl, le_of_lt hab⟩ ht ht.1,
           by rw [← hb]; exact hmono ht ⟨le_of_lt hab, le_rfl⟩ ht.2⟩
        by_cases hφN : φ t ∈ N
        · simp only [gBp', TINT_DEF_00024_nnIndicator, if_neg (show ¬ φ t ∈ Nᶜ from not_not.mpr hφN),
            if_pos ht, mul_zero, mul_one, zero_mul, show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl,
            ofReal_zero_ftc]
        · have hne : gBp (φ t) ≠ posInf := fun hi => hφN (Or.inr ⟨hφI, Or.inl hi⟩)
          obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (ne_posInf_iff_lt_posInf.mp hne)
          simp only [gBp', TINT_DEF_00024_nnIndicator, if_pos (show φ t ∈ Nᶜ from hφN), if_pos ht,
            mul_one, hreq, show (TINT_DEF_00015_NNExtReal.finite r hr).toReal = r from rfl,
            ofReal_of_nonneg (hφp_nn t), ofReal_of_nonneg (mul_nonneg hr (hφp_nn t))]
          rfl
      · simp [TINT_DEF_00024_nnIndicator, ht]
    have hfin_n : ∀ t, gBn' (φ t) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t =
        ofReal ((gBn' (φ t)).toReal * φp t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t := fun t => by
      rw [hmax_eq t]
      by_cases ht : t ∈ Set.Icc a b
      · have hφI : φ t ∈ Set.Icc c d :=
          ⟨by rw [← ha]; exact hmono ⟨le_rfl, le_of_lt hab⟩ ht ht.1,
           by rw [← hb]; exact hmono ht ⟨le_of_lt hab, le_rfl⟩ ht.2⟩
        by_cases hφN : φ t ∈ N
        · simp only [gBn', TINT_DEF_00024_nnIndicator, if_neg (show ¬ φ t ∈ Nᶜ from not_not.mpr hφN),
            if_pos ht, mul_zero, mul_one, zero_mul, show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl,
            ofReal_zero_ftc]
        · have hne : gBn (φ t) ≠ posInf := fun hi => hφN (Or.inr ⟨hφI, Or.inr hi⟩)
          obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (ne_posInf_iff_lt_posInf.mp hne)
          simp only [gBn', TINT_DEF_00024_nnIndicator, if_pos (show φ t ∈ Nᶜ from hφN), if_pos ht,
            mul_one, hreq, show (TINT_DEF_00015_NNExtReal.finite r hr).toReal = r from rfl,
            ofReal_of_nonneg (hφp_nn t), ofReal_of_nonneg (mul_nonneg hr (hφp_nn t))]
          rfl
      · simp [TINT_DEF_00024_nnIndicator, ht]
    have hneg_m : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun t => TINT_CNV_00002_mulMeasure (.finite (-1)) (ofRealFun (fun t =>
          ((gBn' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t) t)) :=
      (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D (extMeasurable_const _ _) (fun r => by
        have heq := h2 r; simp_rw [hfin_n] at heq; convert heq using 1; ext t
        by_cases ht : t ∈ Set.Icc a b
        · have hnn : 0 ≤ (gBn' (φ t)).toReal * φp t := mul_nonneg (by
            cases gBn' (φ t) with | finite _ hr => exact hr | posInf => exact le_rfl) (hφp_nn t)
          simp only [Set.mem_setOf_eq, ofRealFun]
          have h1 : TINT_DEF_00024_indicator (Set.Icc a b) t = 1 := if_pos ht
          have h2 : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 1 := if_pos ht
          rw [h1, h2, mul_one, mul_one, ofReal_of_nonneg hnn]
          rfl
        · simp only [Set.mem_setOf_eq, ofRealFun]
          have h1 : TINT_DEF_00024_indicator (Set.Icc a b) t = 0 := if_neg ht
          have h2 : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 0 := if_neg ht
          rw [h1, h2, mul_zero, mul_zero]
          rfl)).2.2.1
    have hpos_m : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
        (ofRealFun (fun t => ((gBp' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t)) :=
      fun r => by
        have heq := h1 r; simp_rw [hfin_p] at heq; convert heq using 1; ext t
        by_cases ht : t ∈ Set.Icc a b
        · have hnn : 0 ≤ (gBp' (φ t)).toReal * φp t := mul_nonneg (by
            cases gBp' (φ t) with | finite _ hr => exact hr | posInf => exact le_rfl) (hφp_nn t)
          simp only [Set.mem_setOf_eq, ofRealFun]
          have h1' : TINT_DEF_00024_indicator (Set.Icc a b) t = 1 := if_pos ht
          have h2' : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 1 := if_pos ht
          rw [h1', h2', mul_one, mul_one, ofReal_of_nonneg hnn]
          rfl
        · simp only [Set.mem_setOf_eq, ofRealFun]
          have h1' : TINT_DEF_00024_indicator (Set.Icc a b) t = 0 := if_neg ht
          have h2' : TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 0 := if_neg ht
          rw [h1', h2', mul_zero, mul_zero]
          rfl
    have hsum_eq : (fun t => TINT_CNV_00002_mulMeasure (hB t) (extIndicator (Set.Icc a b) t)) =
        fun t => TINT_DEF_00028_l1Add
          (ofRealFun (fun t => ((gBp' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t))
          (fun t => TINT_CNV_00002_mulMeasure (.finite (-1)) (ofRealFun (fun t =>
            ((gBn' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t) t)) t :=
      funext fun t => by
        by_cases ht : t ∈ Set.Icc a b
        · simp only [hB, extIndicator, TINT_DEF_00024_indicator, if_pos ht,
            TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, ofRealFun, TINT_DEF_00028_l1Add]
          congr 1; ring
        · simp only [hB, extIndicator, TINT_DEF_00024_indicator, if_neg ht,
            TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, ofRealFun, TINT_DEF_00028_l1Add]
          congr 1; ring
    rw [hsum_eq]; exact fun r => by
      have heq : { t : ℝ | TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00028_l1Add
            (ofRealFun (fun t => ((gBp' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t))
            (fun t => TINT_CNV_00002_mulMeasure (.finite (-1)) (ofRealFun (fun t =>
              ((gBn' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t) t)) t } =
          ⋃ q : ℚ, { t : ℝ | TINT_DEF_00015_ExtReal.finite (q : ℝ) <
            ofRealFun (fun t => ((gBp' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t) t } ∩
            ({ t : ℝ | TINT_DEF_00015_ExtReal.finite (r - (q : ℝ)) <
              TINT_CNV_00002_mulMeasure (.finite (-1)) (ofRealFun (fun t =>
                ((gBn' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t) t) }) := by
        ext t; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff,
          TINT_DEF_00028_l1Add, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
        change r < _ + _ ↔ ∃ q : ℚ, (q : ℝ) < _ ∧ r - (q : ℝ) < _
        constructor
        · intro hlt
          set A := ((gBp' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t
          set B := -1 * (((gBn' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r - B < A by linarith)
          exact ⟨q, hq2, by linarith⟩
        · rintro ⟨q, h1, h2⟩; linarith
      rw [heq]
      let eQ : ℕ → ℚ := fun k => (Encodable.decode (α := ℚ) k).getD 0
      have heQ : Function.Surjective eQ := fun q => ⟨Encodable.encode q, by simp [eQ, Encodable.encodek]⟩
      let Spos : ℝ → Set ℝ := fun c =>
        { t : ℝ | TINT_DEF_00015_ExtReal.finite c <
          ofRealFun (fun t => ((gBp' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t) t }
      let Sneg : ℝ → Set ℝ := fun c =>
        { t : ℝ | TINT_DEF_00015_ExtReal.finite c <
          TINT_CNV_00002_mulMeasure (.finite (-1)) (ofRealFun (fun t =>
            ((gBn' (φ t)).toReal * φp t) * TINT_DEF_00024_indicator (Set.Icc a b) t) t) }
      have heq_n : (⋃ q : ℚ, Spos (q : ℝ) ∩ Sneg (r - (q : ℝ))) =
          ⋃ k : ℕ, Spos (eQ k : ℝ) ∩ Sneg (r - (eQ k : ℝ)) := by
        ext t; simp only [Set.mem_iUnion]; exact ⟨fun ⟨q, hq⟩ => let ⟨k, hk⟩ := heQ q; ⟨k, hk.symm ▸ hq⟩,
          fun ⟨k, hk⟩ => ⟨eQ k, hk⟩⟩
      change (⋃ q : ℚ, Spos (q : ℝ) ∩ Sneg (r - (q : ℝ))) ∈ TINT_DEF_00022_lebesgueSigma1D.sets
      rw [heq_n]
      exact TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ fun k =>
        TINT_DEF_00022_lebesgueSigma1D.inter_mem (hpos_m _) (hneg_m _)
  -- Coincidencia `λ₁`-c.t.p. de `h` con `hB` en `[a, b]` → medibilidad por completitud de `λ₁`
  have hh_ae_hB : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (h t) (extIndicator (Set.Icc a b) t) =
        TINT_CNV_00002_mulMeasure (hB t) (extIndicator (Set.Icc a b) t)) := by
    obtain ⟨Z, hZm, hZ0, hZc⟩ := hφp_zero_on_preN
    refine ⟨Z, hZm, hZ0, fun t ht => ?_⟩
    by_cases htI : t ∈ Set.Icc a b
    · by_cases hφN : φ t ∈ N
      · have hp0 : φp t = 0 := hZc t ht htI hφN
        simp [h, hB, hp0, extIndicator, TINT_DEF_00024_indicator, htI,
          TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      · have hφI : φ t ∈ Set.Icc c d :=
          ⟨by rw [← ha]; exact hmono ⟨le_rfl, le_of_lt hab⟩ htI htI.1,
           by rw [← hb]; exact hmono htI ⟨le_of_lt hab, le_rfl⟩ htI.2⟩
        have hnotGp : φ t ∉ Gp := fun h1 => hφN (Or.inl (Or.inl h1))
        have hnotGn : φ t ∉ Gn := fun h1 => hφN (Or.inl (Or.inr h1))
        have hne_p : gBp (φ t) ≠ posInf := fun h1 => hφN (Or.inr ⟨hφI, Or.inl h1⟩)
        have hne_n : gBn (φ t) ≠ posInf := fun h1 => hφN (Or.inr ⟨hφI, Or.inr h1⟩)
        have hep : gBp (φ t) = extPosPart (g (φ t)) := hgBp_eq (φ t) ⟨hφI, hnotGp⟩
        have hen : gBn (φ t) = extNegPart (g (φ t)) := hgBn_eq (φ t) ⟨hφI, hnotGn⟩
        have hfin_g : ∃ rg : ℝ, g (φ t) = .finite rg := by
          cases hgval : g (φ t) with
          | finite rg => exact ⟨rg, rfl⟩
          | posInf => rw [hgval] at hep; exact absurd hep hne_p
          | negInf => rw [hgval] at hen; exact absurd hen hne_n
        obtain ⟨rg, hrg⟩ := hfin_g
        have hdiff_eq : (gBp' (φ t)).toReal - (gBn' (φ t)).toReal = rg := by
          simp only [gBp', gBn', TINT_DEF_00024_nnIndicator, if_pos (show φ t ∈ Nᶜ from hφN), mul_one, hep, hen, hrg,
            extPosPart_finite, extNegPart_finite, ofReal_of_nonneg (le_max_right _ _)]
          change max rg 0 - max (-rg) 0 = rg
          rcases le_total 0 rg with h0 | h0
          · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
        by_cases hp0 : φp t = 0
        · simp [h, hB, hp0, extIndicator, TINT_DEF_00024_indicator, htI,
            TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
        · simp only [h, hB, if_neg hp0, hmax_eq t, hdiff_eq, hrg, extIndicator,
            TINT_DEF_00024_indicator, if_pos htI, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    · dsimp only
      simp only [hB, extIndicator, TINT_DEF_00024_indicator, if_neg htI,
        TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      cases h t <;> simp
  have hh_m : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun t => TINT_CNV_00002_mulMeasure (h t) (extIndicator (Set.Icc a b) t)) := fun r => by
    obtain ⟨Z, hZm, hZ0, hZc⟩ := hh_ae_hB
    let A := { t : ℝ | TINT_DEF_00015_ExtReal.finite r < TINT_CNV_00002_mulMeasure (hB t) (extIndicator (Set.Icc a b) t) }
    let B := { t : ℝ | TINT_DEF_00015_ExtReal.finite r < TINT_CNV_00002_mulMeasure (h t) (extIndicator (Set.Icc a b) t) }
    have hEq : B = (A \ Z) ∪ (B ∩ Z) := by
      ext t; constructor
      · intro ht; by_cases hz : t ∈ Z
        · exact Or.inr ⟨ht, hz⟩
        · exact Or.inl ⟨by simp only [A, Set.mem_setOf_eq]; rwa [← hZc t hz], hz⟩
      · rintro (⟨h1, hz⟩ | ⟨h1, _⟩)
        · simp only [B, Set.mem_setOf_eq]; rwa [hZc t hz]
        · exact h1
    change B ∈ TINT_DEF_00022_lebesgueSigma1D.sets
    rw [hEq]
    exact TINT_DEF_00022_lebesgueSigma1D.union_mem
      (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem (hhB_m r) hZm)
      (lebesgue1D_mem_of_outer_zero (le_antisymm
        (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right) (le_of_eq hZ0))
        (TINT_DEF_00015_NNExtReal.zero_le _))).1
  have hpos_eq_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun t => extPosPart (TINT_CNV_00002_mulMeasure (h t) (extIndicator (Set.Icc a b) t))) =
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) (fun y => extPosPart (g y)) := by
    have hae1 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun t => extPosPart (TINT_CNV_00002_mulMeasure (h t) (extIndicator (Set.Icc a b) t)) =
          extPosPart (gBp' (φ t) |> fun v => .finite v.toReal) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) := by
      obtain ⟨Z, hZm, hZ0, hZc⟩ := hφp_zero_on_preN
      refine ⟨Z, hZm, hZ0, fun t ht => ?_⟩
      by_cases htI : t ∈ Set.Icc a b
      · by_cases hφN : φ t ∈ N
        · have hp0 : φp t = 0 := hZc t ht htI hφN
          simp only [h, if_pos hp0, hp0, max_self, ofReal_zero_ftc, mul_zero, zero_mul,
            extIndicator, TINT_DEF_00024_indicator, if_pos htI,
            TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart]
        · have hφI : φ t ∈ Set.Icc c d :=
            ⟨by rw [← ha]; exact hmono ⟨le_rfl, le_of_lt hab⟩ htI htI.1,
             by rw [← hb]; exact hmono htI ⟨le_of_lt hab, le_rfl⟩ htI.2⟩
          have hep : gBp (φ t) = extPosPart (g (φ t)) := hgBp_eq (φ t) ⟨hφI, fun h1 => hφN (Or.inl (Or.inl h1))⟩
          have hne_p : gBp (φ t) ≠ posInf := fun h1 => hφN (Or.inr ⟨hφI, Or.inl h1⟩)
          have hne_n : gBn (φ t) ≠ posInf := fun h1 => hφN (Or.inr ⟨hφI, Or.inr h1⟩)
          have hen : gBn (φ t) = extNegPart (g (φ t)) := hgBn_eq (φ t) ⟨hφI, fun h1 => hφN (Or.inl (Or.inr h1))⟩
          have hfin_g : ∃ rg : ℝ, g (φ t) = .finite rg := by
            cases hgval : g (φ t) with
            | finite rg => exact ⟨rg, rfl⟩
            | posInf => rw [hgval] at hep; exact absurd hep hne_p
            | negInf => rw [hgval] at hen; exact absurd hen hne_n
          obtain ⟨rg, hrg⟩ := hfin_g
          by_cases hp0 : φp t = 0
          · simp only [h, if_pos hp0, hp0, max_self, ofReal_zero_ftc, mul_zero, zero_mul,
              extIndicator, TINT_DEF_00024_indicator, if_pos htI,
              TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart]
          · simp only [h, if_neg hp0, hmax_eq t, hrg, extIndicator, TINT_DEF_00024_indicator,
              TINT_DEF_00024_nnIndicator, if_pos htI, mul_one, TINT_CNV_00002_mulMeasure,
              TINT_DEF_00015_mulPartial, gBp', if_pos (show φ t ∈ Nᶜ from hφN), hep, extPosPart_finite,
              ofReal_of_nonneg (le_max_right _ _), ofReal_of_nonneg (hφp_nn t)]
            have h1 : max (rg * φp t) 0 = max rg 0 * φp t := by
              rw [max_mul_of_nonneg rg 0 (hφp_nn t), zero_mul]
            change TINT_DEF_00015_NNExtReal.finite (max (rg * φp t) 0) _ =
              TINT_DEF_00015_NNExtReal.finite (max (max rg 0) 0 * φp t) _
            congr 1; rw [h1, max_eq_left (le_max_right rg 0)]
      · dsimp only
        rw [show TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 0 from if_neg htI, mul_zero]
        cases h t <;> simp [extIndicator, TINT_DEF_00024_indicator, htI,
          TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart] <;> rfl
    have hae2 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun y => gBp' y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y =
          extPosPart (g y) * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) :=
      ⟨N, hborel_sub_leb N hN_b, hN_0, fun y hy => by
        by_cases hyI : y ∈ Set.Icc c d
        · have hep : gBp y = extPosPart (g y) := hgBp_eq y ⟨hyI, fun h1 => hy (Or.inl (Or.inl h1))⟩
          simp only [gBp', TINT_DEF_00024_nnIndicator, if_pos hyI, if_pos (show y ∈ Nᶜ from hy), mul_one, hep]
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hyI, mul_zero]⟩
    have hEq_fun : (fun t => extPosPart (gBp' (φ t) |> fun v => .finite v.toReal) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) =
        fun t => gBp' (φ t) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t :=
      funext fun t => by
        by_cases htI : t ∈ Set.Icc a b
        · by_cases hφN : φ t ∈ N
          · simp only [gBp', TINT_DEF_00024_nnIndicator, if_neg (show ¬ φ t ∈ Nᶜ from not_not.mpr hφN),
              if_pos htI, mul_zero, mul_one, zero_mul, show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl,
              extPosPart_finite, max_self, ofReal_zero_ftc]
          · have hφI : φ t ∈ Set.Icc c d :=
              ⟨by rw [← ha]; exact hmono ⟨le_rfl, le_of_lt hab⟩ htI htI.1,
               by rw [← hb]; exact hmono htI ⟨le_of_lt hab, le_rfl⟩ htI.2⟩
            have hne : gBp (φ t) ≠ posInf := fun h1 => hφN (Or.inr ⟨hφI, Or.inl h1⟩)
            obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (ne_posInf_iff_lt_posInf.mp hne)
            simp only [gBp', TINT_DEF_00024_nnIndicator, if_pos (show φ t ∈ Nᶜ from hφN), if_pos htI,
              mul_one, hreq, show (TINT_DEF_00015_NNExtReal.finite r hr).toReal = r from rfl,
              extPosPart_finite, max_eq_left hr, ofReal_of_nonneg hr]
        · simp only [TINT_DEF_00024_nnIndicator, if_neg htI, mul_zero]
    rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae1, hEq_fun]
    change TINT_DEF_00026_nnIntegralOn _ _ _ = _
    rw [← (hpart1 gBp' hgBp'_m).2]
    exact (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae2
  have hneg_eq_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun t => extNegPart (TINT_CNV_00002_mulMeasure (h t) (extIndicator (Set.Icc a b) t))) =
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c d) (fun y => extNegPart (g y)) := by
    have hae1 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun t => extNegPart (TINT_CNV_00002_mulMeasure (h t) (extIndicator (Set.Icc a b) t)) =
          gBn' (φ t) * ofReal (max (φp t) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t) := by
      obtain ⟨Z, hZm, hZ0, hZc⟩ := hφp_zero_on_preN
      refine ⟨Z, hZm, hZ0, fun t ht => ?_⟩
      by_cases htI : t ∈ Set.Icc a b
      · by_cases hφN : φ t ∈ N
        · have hp0 : φp t = 0 := hZc t ht htI hφN
          simp only [h, if_pos hp0, hp0, max_self, ofReal_zero_ftc, mul_zero, zero_mul,
            gBn', TINT_DEF_00024_nnIndicator, if_neg (show ¬ φ t ∈ Nᶜ from not_not.mpr hφN),
            extIndicator, TINT_DEF_00024_indicator, if_pos htI,
            TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, neg_zero, ofReal_zero_ftc]
        · have hφI : φ t ∈ Set.Icc c d :=
            ⟨by rw [← ha]; exact hmono ⟨le_rfl, le_of_lt hab⟩ htI htI.1,
             by rw [← hb]; exact hmono htI ⟨le_of_lt hab, le_rfl⟩ htI.2⟩
          have hep : gBp (φ t) = extPosPart (g (φ t)) := hgBp_eq (φ t) ⟨hφI, fun h1 => hφN (Or.inl (Or.inl h1))⟩
          have hen : gBn (φ t) = extNegPart (g (φ t)) := hgBn_eq (φ t) ⟨hφI, fun h1 => hφN (Or.inl (Or.inr h1))⟩
          have hne_p : gBp (φ t) ≠ posInf := fun h1 => hφN (Or.inr ⟨hφI, Or.inl h1⟩)
          have hne_n : gBn (φ t) ≠ posInf := fun h1 => hφN (Or.inr ⟨hφI, Or.inr h1⟩)
          have hfin_g : ∃ rg : ℝ, g (φ t) = .finite rg := by
            cases hgval : g (φ t) with
            | finite rg => exact ⟨rg, rfl⟩
            | posInf => rw [hgval] at hep; exact absurd hep hne_p
            | negInf => rw [hgval] at hen; exact absurd hen hne_n
          obtain ⟨rg, hrg⟩ := hfin_g
          by_cases hp0 : φp t = 0
          · simp only [h, if_pos hp0, hp0, max_self, ofReal_zero_ftc, mul_zero, zero_mul,
              extIndicator, TINT_DEF_00024_indicator, if_pos htI,
              TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, neg_zero, ofReal_zero_ftc]
          · simp only [h, if_neg hp0, hmax_eq t, hrg, extIndicator, TINT_DEF_00024_indicator,
              TINT_DEF_00024_nnIndicator, if_pos htI, mul_one, TINT_CNV_00002_mulMeasure,
              TINT_DEF_00015_mulPartial, gBn', if_pos (show φ t ∈ Nᶜ from hφN), hen, extNegPart_finite,
              ofReal_of_nonneg (le_max_right _ _), ofReal_of_nonneg (hφp_nn t)]
            have h1 : max (-(rg * φp t)) 0 = max (-rg) 0 * φp t := by
              rw [show -(rg * φp t) = (-rg) * φp t by ring, max_mul_of_nonneg (-rg) 0 (hφp_nn t), zero_mul]
            change TINT_DEF_00015_NNExtReal.finite (max (-(rg * φp t)) 0) _ =
              TINT_DEF_00015_NNExtReal.finite (max (-rg) 0 * φp t) _
            congr 1
      · dsimp only
        rw [show TINT_DEF_00024_nnIndicator (Set.Icc a b) t = 0 from if_neg htI, mul_zero]
        cases h t <;> simp [extIndicator, TINT_DEF_00024_indicator, htI,
          TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, neg_zero] <;> rfl
    have hae2 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun y => gBn' y * TINT_DEF_00024_nnIndicator (Set.Icc c d) y =
          extNegPart (g y) * TINT_DEF_00024_nnIndicator (Set.Icc c d) y) :=
      ⟨N, hborel_sub_leb N hN_b, hN_0, fun y hy => by
        by_cases hyI : y ∈ Set.Icc c d
        · have hen : gBn y = extNegPart (g y) := hgBn_eq y ⟨hyI, fun h1 => hy (Or.inl (Or.inr h1))⟩
          simp only [gBn', TINT_DEF_00024_nnIndicator, if_pos hyI, if_pos (show y ∈ Nᶜ from hy), mul_one, hen]
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hyI, mul_zero]⟩
    rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae1]
    change TINT_DEF_00026_nnIntegralOn _ _ _ = _
    rw [← (hpart1 gBn' hgBn'_m).2]
    exact (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae2
  refine ⟨⟨hh_m, hpos_eq_int ▸ hgpos_fin, hneg_eq_int ▸ hgneg_fin⟩, ?_⟩
  unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
  rw [hpos_eq_int, hneg_eq_int, extPosPart_mul_extIndicator_gen, extNegPart_mul_extIndicator_gen]
  rfl

/-! ## `TINT-CEX-00030` — La grieta irreducible de Lebesgue: `x² sin(1 / x²)` -/

/-- Testigo `F(x) := x² sin(1 / x²)` para `x ≠ 0` y `F(0) := 0` (con `sin` propio de Cap. 4). -/
noncomputable def TINT_CEX_00030_x2SinInvX2 (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * TINT_DEF_00013_sin (1 / x ^ 2)

/-- `TINT-CEX-00030`: `F(x) = x² sin(1 / x²)` es derivable en todo `[0, 1]` con `F'(0) = 0` y
`F'(x) = 2 x sin(1 / x²) - (2 / x) cos(1 / x²)` en `(0, 1]`, pero `F ∉ BV([0, 1])`,
`F ∉ AC([0, 1])` y `∫_{[0, 1]} |F'| dλ₁ = +∞`. -/
theorem TINT_CEX_00030_lebesgue_irreducible_gap :
    (HasDerivAt TINT_CEX_00030_x2SinInvX2 0 0 ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        HasDerivAt TINT_CEX_00030_x2SinInvX2
          (2 * x * TINT_DEF_00013_sin (1 / x ^ 2) - (2 / x) * TINT_DEF_00013_cos (1 / x ^ 2)) x) ∧
    (¬ TINT_DEF_00011_IsBV zero_lt_one TINT_CEX_00030_x2SinInvX2 ∧
      ¬ TINT_DEF_00045_IsACOnIcc 0 1 TINT_CEX_00030_x2SinInvX2) ∧
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
      (fun x => ofReal |deriv TINT_CEX_00030_x2SinInvX2 x|) = posInf := by
  let F := TINT_CEX_00030_x2SinInvX2
  let π := TINT_PRO_00021_pi
  have hsq_deriv : ∀ u : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := fun u => by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε; refine ⟨ε, hε, fun h hne hhd => ?_⟩
    have hne' : h ≠ 0 := hne
    rw [Real.dist_eq, sub_zero] at hhd
    rw [Real.dist_eq]
    simp only [smul_eq_mul]
    have hcalc : h⁻¹ * ((u + h) ^ 2 - u ^ 2) - 2 * u = h := by field_simp [hne']; ring
    rw [hcalc]; exact hhd
  have hπ_pos : 0 < π := TINT_PRO_00021_pi_and_zeros.1
  -- Demostrar `2 ≤ π` usando `sin(t) ≤ t` y `cos(t) ≥ 1 - t² / 2 ≥ 1/2 > 0` en `[0, 1]`
  have hπ_ge2 : 2 ≤ π := by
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
      let h : ℝ → ℝ := fun u => TINT_DEF_00013_cos u - (1 - u ^ 2 / 2)
      have hhd : ∀ u : ℝ, HasDerivAt h (u - TINT_DEF_00013_sin u) u := fun u =>
        (TINT_PRO_00021_deriv.2.2.2.2 u).sub ((hasDerivAt_const u 1).sub ((hsq_deriv u).div_const 2))
          |>.congr_deriv (by ring)
      have hhm : MonotoneOn h (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun u _ => (hhd u).continuousAt.continuousWithinAt)
          (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            rw [(hhd u).deriv]
            linarith [hsin_le u ⟨le_of_lt hu.1, le_of_lt hu.2⟩])
      have := hhm ⟨le_rfl, zero_le_one⟩ ht ht.1
      simp only [h, TINT_PRO_00021_deriv.2.2.1] at this
      have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      linarith
    have hne : { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 }.Nonempty :=
      ⟨π / 2, by linarith, TINT_PRO_00021_pi_and_zeros.2.2.1⟩
    have hge1 : 1 ≤ sInf { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 } :=
      le_csInf hne fun x ⟨hx0, hcx⟩ => by
        by_contra hlt; push Not at hlt
        exact (ne_of_gt (hcos_pos x ⟨le_of_lt hx0, le_of_lt hlt⟩)) hcx
    change 2 ≤ 2 * sInf { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 }
    linarith
  -- Parte (1): derivabilidad en todo `[0, 1]`
  have hderiv0 : HasDerivAt F 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε; refine ⟨ε, hε, fun h hne hhd => ?_⟩
    rw [Real.dist_eq, sub_zero] at hhd ⊢
    have hne' : h ≠ 0 := hne
    simp only [smul_eq_mul, zero_add, F, TINT_CEX_00030_x2SinInvX2, if_neg hne', if_true, sub_zero]
    rw [show h⁻¹ * (h ^ 2 * TINT_DEF_00013_sin (1 / h ^ 2)) = h * TINT_DEF_00013_sin (1 / h ^ 2) by
      field_simp [hne]]
    rw [abs_mul]
    calc |h| * |TINT_DEF_00013_sin (1 / h ^ 2)|
        ≤ |h| * 1 := mul_le_mul_of_nonneg_left (TINT_PRO_00021_pythagorean _).2.1 (abs_nonneg _)
      _ = |h| := mul_one _
      _ < ε := hhd
  have hderiv_pos : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt F (2 * x * TINT_DEF_00013_sin (1 / x ^ 2) - (2 / x) * TINT_DEF_00013_cos (1 / x ^ 2)) x := by
    intro x hx
    have hinv : HasDerivAt (fun t : ℝ => 1 / t ^ 2) (-(2 / x ^ 3)) x := by
      have h1 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x :=
        (hsq_deriv x).inv (pow_ne_zero 2 hx)
      have h2 : -(2 * x) / (x ^ 2) ^ 2 = -(2 / x ^ 3) := by field_simp [hx]
      simpa [one_div, h2] using h1
    have hsin_comp : HasDerivAt (fun t : ℝ => TINT_DEF_00013_sin (1 / t ^ 2))
        (TINT_DEF_00013_cos (1 / x ^ 2) * (-(2 / x ^ 3))) x :=
      HasDerivAt.comp (h₂ := TINT_DEF_00013_sin) x (TINT_PRO_00021_deriv.2.2.2.1 (1 / x ^ 2)) hinv
    have hprod : HasDerivAt (fun t : ℝ => t ^ 2 * TINT_DEF_00013_sin (1 / t ^ 2))
        (2 * x * TINT_DEF_00013_sin (1 / x ^ 2) - (2 / x) * TINT_DEF_00013_cos (1 / x ^ 2)) x :=
      ((hsq_deriv x).mul hsin_comp).congr_deriv (by field_simp [hx]; ring)
    have hev : F =ᶠ[nhds x] fun t => t ^ 2 * TINT_DEF_00013_sin (1 / t ^ 2) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun t ht => if_neg ht
    exact hprod.congr_of_eventuallyEq hev
  -- Cota diádica elemental de la serie armónica: `j / 2 ≤ ∑_{k=1}^{2^j} 1 / k`
  have hharm : ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ j), (1 : ℝ) / (k : ℝ) := fun j hj => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
    induction d with
    | zero =>
      have : Finset.Icc (1 : ℕ) (2 ^ (1 + 0)) = {1, 2} := by decide
      rw [this, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]; norm_num
    | succ d ih =>
      let B : Finset ℕ := Finset.Icc (2 ^ (1 + d) + 1) (2 ^ (1 + (d + 1)))
      have hblk : (1 : ℝ) / 2 ≤ ∑ k ∈ B, (1 : ℝ) / (k : ℝ) := by
        have hcard : (B.card : ℝ) = (2 : ℝ) ^ (1 + d) := by
          dsimp only [B]; rw [Nat.card_Icc, show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ]
          have : 2 ^ (1 + d) * 2 + 1 - (2 ^ (1 + d) + 1) = 2 ^ (1 + d) := by omega
          rw [this]; norm_cast
        calc (1 : ℝ) / 2
            = (2 : ℝ) ^ (1 + d) * (1 / (2 : ℝ) ^ (1 + (d + 1))) := by
                rw [show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ]
                field_simp [show (2 : ℝ) ^ (1 + d) ≠ 0 by positivity]
          _ = ∑ _k ∈ B, (1 : ℝ) / (2 : ℝ) ^ (1 + (d + 1)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ k ∈ B, (1 : ℝ) / (k : ℝ) := Finset.sum_le_sum fun k hk =>
                one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k from lt_of_lt_of_le (Nat.succ_pos _) (Finset.mem_Icc.mp hk).1))
                  (by exact_mod_cast (Finset.mem_Icc.mp hk).2)
      have hunion : Finset.Icc (1 : ℕ) (2 ^ (1 + (d + 1))) = Finset.Icc (1 : ℕ) (2 ^ (1 + d)) ∪ B := by
        ext k; simp only [B, Finset.mem_Icc, Finset.mem_union]
        have h1 : 1 ≤ 2 ^ (1 + d) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 2 ^ (1 + d) < 2 ^ (1 + (d + 1)) := by rw [show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ]; omega
        omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ (1 + d))) B :=
        Finset.disjoint_left.mpr fun k h1 h2 => by have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hunion, Finset.sum_union hdisj]; push_cast at ih ⊢; linarith
  -- Parte (2): `F ∉ BV([0, 1])` y `F ∉ AC([0, 1])`
  have hnot_bv : ¬ TINT_DEF_00011_IsBV zero_lt_one F := by
    intro hbv
    let u : ℕ → ℝ := fun k => 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π + π / 2)
    let v : ℕ → ℝ := fun k => 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π)
    have hlower : ∀ m : ℕ, 1 ≤ m →
        (1 / (2 * π)) * ∑ k ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (k : ℝ) ≤ TINT_DEF_00011_totalVar 0 1 F := fun m _ => by
      have hsum_le : ∑ j : Fin m, |F (v j.val) - F (u j.val)| ≤ TINT_DEF_00011_totalVar 0 1 F := by
        -- Construir la partición `P` directamente con los nodos `0, 1, u j, v j`
        let nd : Finset ℝ := insert 0 (insert 1 ((Finset.univ.image fun j : Fin m => u j.val) ∪ (Finset.univ.image fun j : Fin m => v j.val)))
        have hu_lt_v : ∀ j : Fin m, u j.val < v j.val := fun j =>
          one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_lt_sqrt (by positivity) (by linarith))
        have hI : ∀ j : Fin m, 0 ≤ u j.val ∧ u j.val < v j.val ∧ v j.val ≤ 1 := fun j =>
          ⟨by dsimp [u]; positivity, hu_lt_v j, by
            dsimp [v]; rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
            have : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) * π := by
              have hj1 : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.val
              nlinarith
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (((j.val + 1 : ℕ) : ℝ) * π) := Real.sqrt_le_sqrt this⟩
        have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (Set.Ioo (u i.val) (v i.val)) (Set.Ioo (u j.val) (v j.val)) :=
          fun i j hne => Set.disjoint_left.mpr fun x hx1 hx2 => by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have : v j.val ≤ u i.val := by
                dsimp [u, v]
                exact le_of_lt (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_lt_sqrt (by positivity) (by
                    have hge : ((i.val + 1 : ℕ) : ℝ) + 1 ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hlt)
                    nlinarith [hπ_pos, hge])))
              linarith [hx1.1, hx2.2]
            · have : v i.val ≤ u j.val := by
                dsimp [u, v]
                exact le_of_lt (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_lt_sqrt (by positivity) (by
                    have hge : ((j.val + 1 : ℕ) : ℝ) + 1 ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hgt)
                    nlinarith [hπ_pos, hge])))
              linarith [hx1.2, hx2.1]
        -- Reusar el argumento telescópico en una partición con los extremos
        let P_ex : ∃ P : TINT_DEF_00003_Partition 0 1 zero_lt_one, P.nodes = nd :=
          ⟨{ nodes := nd, left_mem := by simp [nd], right_mem := by simp [nd],
             subset_Icc := fun z hz => by
               simp only [nd, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
               rcases hz with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
               · exact ⟨le_rfl, zero_le_one⟩
               · exact ⟨zero_le_one, le_rfl⟩
               · exact ⟨(hI j).1, le_of_lt (lt_of_lt_of_le (hI j).2.1 (hI j).2.2)⟩
               · exact ⟨le_trans (hI j).1 (le_of_lt (hI j).2.1), (hI j).2.2⟩ }, rfl⟩
        obtain ⟨P, hPn⟩ := P_ex
        classical
        let S : Fin m → Finset (Fin P.n) := fun j =>
          Finset.univ.filter fun k : Fin P.n => u j.val ≤ P.leftPt k ∧ P.rightPt k ≤ v j.val
        have hmem_pts : ∀ z ∈ P.nodes, ∃ i : Fin (P.n + 1), P.pts i = z := fun z hz => by
          have hr : Set.range P.pts = (P.nodes : Set ℝ) := by
            change Set.range (P.nodes.orderEmbOfFin P.card_eq) = _
            exact Finset.range_orderEmbOfFin P.nodes P.card_eq
          have hmem : z ∈ Set.range P.pts := by rw [hr]; exact hz
          exact hmem
        have htel : ∀ j : Fin m, |F (v j.val) - F (u j.val)| ≤ ∑ k ∈ S j, |F (P.rightPt k) - F (P.leftPt k)| := fun j => by
          obtain ⟨iL, hiL⟩ := hmem_pts (u j.val) (by rw [hPn]; simp [nd])
          obtain ⟨iR, hiR⟩ := hmem_pts (v j.val) (by rw [hPn]; simp [nd])
          have hiLR : iL.val < iR.val := P.pts.lt_iff_lt.mp (by rw [hiL, hiR]; exact (hI j).2.1)
          have hS_eq : S j = Finset.univ.filter fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iR.val := by
            ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2⟩
              have h1' : iL ≤ ⟨k.val, by omega⟩ := P.pts.le_iff_le.mp (by rw [hiL]; exact h1)
              have h2' : ⟨k.val + 1, by omega⟩ ≤ iR := P.pts.le_iff_le.mp (by rw [hiR]; exact h2)
              exact ⟨h1', by exact_mod_cast Nat.lt_of_succ_le h2'⟩
            · rintro ⟨h1, h2⟩
              exact ⟨by rw [← hiL]; exact P.pts.monotone (show iL ≤ ⟨k.val, by omega⟩ from h1),
                     by rw [← hiR]; exact P.pts.monotone (show ⟨k.val + 1, by omega⟩ ≤ iR from Nat.succ_le_of_lt h2)⟩
          have hsum_eq : ∑ k ∈ S j, (F (P.rightPt k) - F (P.leftPt k)) = F (v j.val) - F (u j.val) := by
            rw [hS_eq]
            have haux : ∀ d : ℕ, (hd : iL.val + d ≤ P.n) →
                ∑ k ∈ Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iL.val + d),
                  (F (P.rightPt k) - F (P.leftPt k)) = F (P.pts ⟨iL.val + d, by omega⟩) - F (P.pts iL) := by
              intro d hd; induction d with
              | zero =>
                have : Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iL.val + 0) = ∅ := by ext k; simp
                rw [this, Finset.sum_empty]; simp
              | succ d ih =>
                have hins : Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iL.val + (d + 1)) =
                    insert ⟨iL.val + d, by omega⟩ (Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iL.val + d)) := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
                rw [hins, Finset.sum_insert (by simp), ih (by omega)]
                change (F (P.pts ⟨iL.val + d + 1, by omega⟩) - F (P.pts ⟨iL.val + d, by omega⟩)) +
                  (F (P.pts ⟨iL.val + d, by omega⟩) - F (P.pts iL)) = _
                simp only [show iL.val + (d + 1) = iL.val + d + 1 by omega]; ring
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hiLR)
            have := haux d (by have := Nat.le_of_lt_succ iR.isLt; omega)
            have hi_eq : (⟨iL.val + d, by omega⟩ : Fin (P.n + 1)) = iR := Fin.ext hd.symm
            rw [hi_eq, hiR, hiL] at this
            simpa only [← hd] using this
          rw [← hsum_eq]; exact Finset.abs_sum_le_sum_abs _ _
        have hS_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m)) S := fun i _ j _ hij =>
          Finset.disjoint_left.mpr fun k hki hkj => by
            have hi := (Finset.mem_filter.mp hki).2; have hj := (Finset.mem_filter.mp hkj).2
            have hlt := P.leftPt_lt_rightPt k
            exact Set.disjoint_left.mp (hdisj i j hij)
              (show (P.leftPt k + P.rightPt k) / 2 ∈ Set.Ioo (u i.val) (v i.val) from
                ⟨by linarith [hi.1, hlt], by linarith [hi.2, hlt]⟩)
              (show (P.leftPt k + P.rightPt k) / 2 ∈ Set.Ioo (u j.val) (v j.val) from
                ⟨by linarith [hj.1, hlt], by linarith [hj.2, hlt]⟩)
        calc ∑ j : Fin m, |F (v j.val) - F (u j.val)|
            ≤ ∑ j : Fin m, ∑ k ∈ S j, |F (P.rightPt k) - F (P.leftPt k)| := Finset.sum_le_sum fun j _ => htel j
          _ = ∑ k ∈ Finset.univ.biUnion S, |F (P.rightPt k) - F (P.leftPt k)| := (Finset.sum_biUnion hS_disj).symm
          _ ≤ TINT_DEF_00011_partitionVar F P := by
              unfold TINT_DEF_00011_partitionVar
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
          _ ≤ TINT_DEF_00011_totalVar 0 1 F := partitionVar_le_totalVar hbv P
      have hterm : ∀ j : Fin m, (1 / (2 * π)) * (1 / ((j.val + 1 : ℕ) : ℝ)) ≤ |F (v j.val) - F (u j.val)| := fun j => by
        have hfv : F (v j.val) = 0 := by
          dsimp [F, TINT_CEX_00030_x2SinInvX2, v]
          rw [if_neg (by positivity), one_div, inv_pow, Real.sq_sqrt (by positivity), one_div, inv_inv,
              (TINT_PRO_00021_pi_and_zeros.2.2.2.2.2 (j.val + 1)).1, mul_zero]
        have hfu : |F (u j.val)| = 1 / (((j.val + 1 : ℕ) : ℝ) * π + π / 2) := by
          dsimp [F, TINT_CEX_00030_x2SinInvX2, u]
          rw [if_neg (by positivity), one_div, inv_pow, Real.sq_sqrt (by positivity), one_div, inv_inv,
              (TINT_PRO_00021_pi_and_zeros.2.2.2.2.1 (((j.val + 1 : ℕ) : ℝ) * π)).1,
              (TINT_PRO_00021_pi_and_zeros.2.2.2.2.2 (j.val + 1)).2,
              abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
              abs_of_pos (by positivity), one_div]
        rw [hfv, zero_sub, abs_neg, hfu, one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) (by
          have hj1 : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.val
          nlinarith)
      have hsum_eq : ∑ k ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (k : ℝ) = ∑ j : Fin m, (1 : ℝ) / ((j.val + 1 : ℕ) : ℝ) := by
        have : Finset.Icc (1 : ℕ) m = (Finset.univ : Finset (Fin m)).image (fun j => j.val + 1) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨k - 1, by omega⟩, by dsimp; omega⟩, fun ⟨j, hj⟩ => by omega⟩
        rw [this, Finset.sum_image fun i _ j _ h => Fin.ext (by omega)]
      rw [hsum_eq, Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum fun j _ => hterm j) hsum_le
    obtain ⟨j, hj⟩ := exists_nat_gt (4 * π * TINT_DEF_00011_totalVar 0 1 F)
    let J := max j 1
    have h1 := hharm J (le_max_right _ _)
    have h2 := hlower (2 ^ J) (Nat.one_le_pow _ _ (by norm_num))
    have h3 : 4 * π * TINT_DEF_00011_totalVar 0 1 F < (J : ℝ) :=
      lt_of_lt_of_le hj (by exact_mod_cast le_max_left j 1)
    have h4 : (1 / (2 * π)) * ((J : ℝ) / 2) ≤ TINT_DEF_00011_totalVar 0 1 F :=
      le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * π)
    field_simp [hπ_pos.ne'] at h5; linarith
  have hnot_ac : ¬ TINT_DEF_00045_IsACOnIcc 0 1 F := fun hAC =>
    hnot_bv ((TINT_PRO_00051_lip_subset_ac_subset_cont_bv zero_lt_one F).2 hAC).2.2
  -- Parte (3): `∫_{[0, 1]} |F'| dλ₁ = +∞`
  have hcos_ge_half : ∀ s ∈ Set.Icc (0 : ℝ) (π / 4), (1 / 2 : ℝ) ≤ TINT_DEF_00013_cos s := fun s hs => by
    -- `sin(π/2 - x) = cos(x)` desde `sin(x + π/2) = cos(x)` y `sin(-x) = -sin(x)`
    have hsin_odd : ∀ x : ℝ, TINT_DEF_00013_sin (-x) = -TINT_DEF_00013_sin x := fun x => by
      unfold TINT_DEF_00013_sin; rw [← tsum_neg]; congr 1; funext k
      rw [Odd.neg_pow ⟨k, rfl⟩]; ring
    have hcos_even : ∀ x : ℝ, TINT_DEF_00013_cos (-x) = TINT_DEF_00013_cos x := fun x => by
      unfold TINT_DEF_00013_cos; congr 1; funext k
      rw [Even.neg_pow ⟨k, two_mul k⟩]
    have hsin_cof : ∀ x : ℝ, TINT_DEF_00013_sin (π / 2 - x) = TINT_DEF_00013_cos x := fun x => by
      rw [show π / 2 - x = (-x) + π / 2 by ring,
          (TINT_PRO_00021_pi_and_zeros.2.2.2.2.1 (-x)).1, hcos_even]
    have hsin_pi4 : TINT_DEF_00013_sin (π / 4) = TINT_DEF_00013_cos (π / 4) := by
      have := hsin_cof (π / 4); rwa [show π / 2 - π / 4 = π / 4 by ring] at this
    have hcos_nn : ∀ u ∈ Set.Icc (0 : ℝ) (π / 2), 0 ≤ TINT_DEF_00013_cos u := fun u hu => by
      by_contra hneg; push Not at hneg
      have hcont : ContinuousOn TINT_DEF_00013_cos (Set.Icc 0 u) :=
        fun x _ => (TINT_PRO_00021_deriv.2.2.2.2 x).continuousAt.continuousWithinAt
      obtain ⟨z, hzI, hcz⟩ := intermediate_value_Icc' hu.1 hcont
        ⟨le_of_lt hneg, by rw [TINT_PRO_00021_deriv.2.2.1]; norm_num⟩
      have hz_pos : 0 < z := lt_of_le_of_ne hzI.1 fun hz0 => by
        rw [← hz0, TINT_PRO_00021_deriv.2.2.1] at hcz; norm_num at hcz
      have hlt : z < π / 2 := lt_of_le_of_lt hzI.2 (lt_of_le_of_ne hu.2 fun hu_eq => by
        rw [hu_eq, TINT_PRO_00021_pi_and_zeros.2.2.1] at hneg; linarith)
      have hle := csInf_le (show BddBelow { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 } from ⟨0, fun _ h => le_of_lt h.1⟩) ⟨hz_pos, hcz⟩
      have hpi_half : sInf { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 } = π / 2 := by
        change sInf { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 } =
          (2 * sInf { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 }) / 2
        ring
      linarith
    have hsin_nn : ∀ u ∈ Set.Icc (0 : ℝ) (π / 2), 0 ≤ TINT_DEF_00013_sin u := fun u hu => by
      rw [← show TINT_DEF_00013_cos (π / 2 - u) = TINT_DEF_00013_sin u by
        have := (TINT_PRO_00021_pi_and_zeros.2.2.2.2.1 (-u)).2
        rw [show -u + π / 2 = π / 2 - u by ring, hsin_odd, neg_neg] at this; exact this]
      exact hcos_nn (π / 2 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    let d : ℝ → ℝ := fun u => TINT_DEF_00013_cos u - TINT_DEF_00013_sin u
    have hdd : ∀ u : ℝ, HasDerivAt d (-(TINT_DEF_00013_sin u + TINT_DEF_00013_cos u)) u := fun u =>
      (TINT_PRO_00021_deriv.2.2.2.2 u).sub (TINT_PRO_00021_deriv.2.2.2.1 u) |>.congr_deriv (by ring)
    have hanti : AntitoneOn d (Set.Icc 0 (π / 4)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 4))
        (fun u _ => (hdd u).continuousAt.continuousWithinAt)
        (fun u _ => (hdd u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hdd u).deriv]
          have h1 := hsin_nn u ⟨le_of_lt hu.1, by linarith [hu.2]⟩
          have h2 := hcos_nn u ⟨le_of_lt hu.1, by linarith [hu.2]⟩
          linarith)
    have hge : 0 ≤ d s := by
      have := hanti hs ⟨by linarith, le_rfl⟩ hs.2
      dsimp only [d] at this ⊢; linarith [hsin_pi4]
    have hpyth := (TINT_PRO_00021_pythagorean s).1
    have hcs_nn : 0 ≤ TINT_DEF_00013_cos s := hcos_nn s ⟨hs.1, by linarith [hs.2]⟩
    have hsn_nn : 0 ≤ TINT_DEF_00013_sin s := hsin_nn s ⟨hs.1, by linarith [hs.2]⟩
    nlinarith
  have hcos_shift : ∀ (k : ℕ) (s : ℝ),
      |TINT_DEF_00013_cos ((k : ℝ) * π + s)| = |TINT_DEF_00013_cos s| := fun k s => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : ∀ x : ℝ, TINT_DEF_00013_cos (x + π) = -TINT_DEF_00013_cos x := fun x => by
        rw [show x + π = (x + π / 2) + π / 2 by ring,
            (TINT_PRO_00021_pi_and_zeros.2.2.2.2.1 (x + π / 2)).2,
            (TINT_PRO_00021_pi_and_zeros.2.2.2.2.1 x).1]
      rw [show ((k + 1 : ℕ) : ℝ) * π + s = ((k : ℝ) * π + s) + π by push_cast; ring, hstep, abs_neg, ih]
  have hInt_inf : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
      (fun x => ofReal |deriv F x|) = posInf := by
    -- Solo necesitamos la cota inferior sobre los intervalos disjuntos `J_k ⊂ (0, 1)`
    let J : ℕ → Set ℝ := fun k =>
      Set.Icc (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π + π / 4))
              (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π))
    have hJ_sub : ∀ k : ℕ, J k ⊆ Set.Ioc 0 1 := fun k x hx => by
      have hlo : 0 < 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π + π / 4) := by positivity
      have hhi : 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * π := by
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) * π) := Real.sqrt_le_sqrt this
      exact ⟨lt_of_lt_of_le hlo hx.1, le_trans hx.2 hhi⟩
    have hJ_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → Disjoint (J k₁) (J k₂) := fun k₁ k₂ hne =>
      Set.disjoint_left.mpr fun x hx1 hx2 => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hgap : 1 / Real.sqrt (((k₂ + 1 : ℕ) : ℝ) * π) <
              1 / Real.sqrt (((k₁ + 1 : ℕ) : ℝ) * π + π / 4) :=
            one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_lt_sqrt (by positivity) (by
                have : ((k₂ + 1 : ℕ) : ℝ) ≥ ((k₁ + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hlt)
                nlinarith))
          linarith [hx1.1, hx2.2]
        · have hgap : 1 / Real.sqrt (((k₁ + 1 : ℕ) : ℝ) * π) <
              1 / Real.sqrt (((k₂ + 1 : ℕ) : ℝ) * π + π / 4) :=
            one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_lt_sqrt (by positivity) (by
                have : ((k₁ + 1 : ℕ) : ℝ) ≥ ((k₂ + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hgt)
                nlinarith))
          linarith [hx1.2, hx2.1]
    have hJ_len : ∀ k : ℕ,
        1 / (16 * Real.sqrt (2 * π) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π + π / 4) := fun k => by
      let A : ℝ := ((k + 1 : ℕ) : ℝ) * π
      let B : ℝ := A + π / 4
      have hA : 0 < A := by dsimp [A]; positivity
      have hB : 0 < B := by dsimp [B]; positivity
      have hAB : A < B := by dsimp [B]; linarith
      have hB_le : B ≤ 2 * A := by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        dsimp [B, A]; nlinarith
      -- Racionalización: `1/√A - 1/√B = (B - A) / (√A √B (√A + √B)) ≥ (π/4) / (2 B √B)`
      have hrat : 1 / Real.sqrt A - 1 / Real.sqrt B =
          (B - A) / (Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B)) := by
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
        have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
        have hsS : Real.sqrt A + Real.sqrt B ≠ 0 := by positivity
        field_simp [hsA, hsB, hsS]
        have := Real.sq_sqrt (le_of_lt hA); have := Real.sq_sqrt (le_of_lt hB); nlinarith
      rw [show ((k + 1 : ℕ) : ℝ) * π = A from rfl, show A + π / 4 = B from rfl, hrat]
      have hden_le : Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B) ≤ 2 * B * Real.sqrt B := by
        have hle : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt (le_of_lt hAB)
        have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt (le_of_lt hB)
        calc Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B)
            ≤ Real.sqrt B * Real.sqrt B * (Real.sqrt B + Real.sqrt B) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg B))
                (add_le_add hle le_rfl) (by positivity) (by positivity)
          _ = 2 * B * Real.sqrt B := by rw [hsqB]; ring
      have hB_sq : 2 * B * Real.sqrt B ≤ 4 * Real.sqrt 2 * A * Real.sqrt A := by
        have h1 : Real.sqrt B ≤ Real.sqrt 2 * Real.sqrt A := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hB_le
        nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B, Real.sqrt_nonneg 2]
      have hstep : (π / 4) / (4 * Real.sqrt 2 * A * Real.sqrt A) ≤
          (B - A) / (Real.sqrt A * Real.sqrt B * (Real.sqrt A + Real.sqrt B)) := by
        rw [show B - A = π / 4 by dsimp [B]; ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans hden_le hB_sq)
      refine le_trans (le_of_eq ?_) hstep
      dsimp only [A]
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsqπ : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt (le_of_lt hπ_pos)
      have hne1 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr hπ_pos).ne'
      have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hne3 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne4 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne1, hne2, hne3, hne4]
      nlinarith [hsqπ]
    have hJ_int : ∀ k : ℕ,
        ofReal (1 / (16 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ))) ≤
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (J k)
            (fun x => ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|)) := fun k => by
      have hpt : ∀ x ∈ J k,
          Real.sqrt (((k + 1 : ℕ) : ℝ) * π) ≤ (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)| := fun x hx => by
        have hx_pos : 0 < x := (hJ_sub k hx).1
        have hsq_lo : ((k + 1 : ℕ) : ℝ) * π ≤ 1 / x ^ 2 := by
          have h1 : x ≤ 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π) := hx.2
          have h2 : x ^ 2 ≤ 1 / (((k + 1 : ℕ) : ℝ) * π) := by
            calc x ^ 2 ≤ (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π)) ^ 2 := pow_le_pow_left₀ (le_of_lt hx_pos) h1 2
              _ = 1 / (((k + 1 : ℕ) : ℝ) * π) := by rw [one_div, inv_pow, Real.sq_sqrt (by positivity), one_div]
          rw [le_div_iff₀ (by positivity)]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * π)).mp h2; linarith
        have hsq_hi : 1 / x ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * π + π / 4 := by
          have h1 : 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π + π / 4) ≤ x := hx.1
          have h2 : 1 / (((k + 1 : ℕ) : ℝ) * π + π / 4) ≤ x ^ 2 := by
            calc 1 / (((k + 1 : ℕ) : ℝ) * π + π / 4)
                = (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π + π / 4)) ^ 2 := by
                  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
              _ ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          rw [div_le_iff₀ (by positivity)]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * π + π / 4)).mp h2; linarith
        let s : ℝ := 1 / x ^ 2 - ((k + 1 : ℕ) : ℝ) * π
        have hcos_lb : (1 / 2 : ℝ) ≤ |TINT_DEF_00013_cos (1 / x ^ 2)| := by
          rw [show 1 / x ^ 2 = ((k + 1 : ℕ) : ℝ) * π + s by dsimp [s]; ring, hcos_shift (k + 1) s]
          exact le_trans (hcos_ge_half s ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩) (le_abs_self _)
        have hinv_x : Real.sqrt (((k + 1 : ℕ) : ℝ) * π) ≤ 1 / x := by
          have := one_div_le_one_div_of_le hx_pos hx.2
          simpa [one_div] using this
        have h2x : 2 * Real.sqrt (((k + 1 : ℕ) : ℝ) * π) ≤ 2 / x := by
          rw [show 2 / x = 2 * (1 / x) by ring]; linarith
        nlinarith [Real.sqrt_nonneg (((k + 1 : ℕ) : ℝ) * π)]
      have hJm : J k ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        (lebesgue1D_Icc_mem_and_vol (by
          exact le_of_lt (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_lt_sqrt (by positivity) (by linarith))))).1
      have hvol : TINT_DEF_00022_lebesgueMeasure1D (J k) =
          ofReal (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π + π / 4)) :=
        (lebesgue1D_Icc_mem_and_vol (le_of_lt (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_lt_sqrt (by positivity) (by linarith))))).2
      have hval_le : 1 / (16 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ)) ≤
          Real.sqrt (((k + 1 : ℕ) : ℝ) * π) *
            (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π + π / 4)) := by
        calc 1 / (16 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ))
            = Real.sqrt (((k + 1 : ℕ) : ℝ) * π) *
                (1 / (16 * Real.sqrt (2 * π) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
                rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
                have hne1 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr hπ_pos).ne'
                have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
                have hne3 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have hne4 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
                field_simp [hne1, hne2, hne3, hne4]
          _ ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) * π) *
                (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π + π / 4)) :=
                mul_le_mul_of_nonneg_left (hJ_len k) (Real.sqrt_nonneg _)
      calc ofReal (1 / (16 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ)))
          ≤ ofReal (Real.sqrt (((k + 1 : ℕ) : ℝ) * π)) * TINT_DEF_00022_lebesgueMeasure1D (J k) := by
              rw [hvol, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (Real.sqrt_nonneg _),
                  ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
                    (Real.sqrt_lt_sqrt (by positivity) (by linarith)))))]
              exact hval_le
        _ = TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun x => ofReal (Real.sqrt (((k + 1 : ℕ) : ℝ) * π)) * TINT_DEF_00024_nnIndicator (J k) x) := by
              rw [(TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
                (TINT_DEF_00024_nnIndicator (J k)) (TINT_DEF_00024_nnIndicator (J k))).2.2.1 _ (Real.sqrt_nonneg _),
                nnIntegral_nnIndicator_ftc TINT_DEF_00022_lebesgueMeasure1D hJm]
        _ ≤ TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (J k)
              (fun x => ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|)) :=
              (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
                by_cases hx : x ∈ J k
                · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
                  rw [ofReal_of_nonneg (Real.sqrt_nonneg _),
                      ofReal_of_nonneg (by have := (hJ_sub k hx).1; positivity)]
                  exact hpt x hx
                · simp [TINT_DEF_00024_nnIndicator, hx]
    -- `|F'(x)| + 2 ≥ (2 / x) |cos(1 / x²)|` en todo `(0, 1]`
    have hlow_sum : ∀ m : ℕ, 1 ≤ m →
        ofReal ((1 / (16 * Real.sqrt 2)) * ∑ k ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (k : ℝ)) ≤
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
            (fun x => ofReal |deriv F x|) + ofReal 2 := fun m _ => by
      have hJm : ∀ k : ℕ, J k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k =>
        (lebesgue1D_Icc_mem_and_vol (le_of_lt (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_lt_sqrt (by positivity) (by linarith))))).1
      have hpt_add : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (∑ k ∈ Finset.range m, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J k) x) ≤
          (ofReal |deriv F x| + ofReal 2) * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x := fun x hx => by
        by_cases hex : ∃ k ∈ Finset.range m, x ∈ J k
        · obtain ⟨k₀, hk₀, hxk₀⟩ := hex
          have hsum_eq : ∑ k ∈ Finset.range m, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J k) x =
              ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) := by
            rw [Finset.sum_eq_single k₀]
            · simp [TINT_DEF_00024_nnIndicator, hxk₀]
            · intro k _ hne
              have : x ∉ J k := Set.disjoint_left.mp (hJ_disj k₀ k hne.symm) hxk₀
              simp [TINT_DEF_00024_nnIndicator, this]
            · intro hn; exact (hn hk₀).elim
          rw [hsum_eq]; simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
          have hx_pos : 0 < x := (hJ_sub k₀ hxk₀).1
          have hfd := (hderiv_pos x (ne_of_gt hx_pos)).deriv
          rw [hfd, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (by norm_num)]
          have hsin_bd : |2 * x * TINT_DEF_00013_sin (1 / x ^ 2)| ≤ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hx_pos]
            nlinarith [(TINT_PRO_00021_pythagorean (1 / x ^ 2)).2.1, hx.2]
          have htri : |(2 / x) * TINT_DEF_00013_cos (1 / x ^ 2)| -
              |2 * x * TINT_DEF_00013_sin (1 / x ^ 2)| ≤
              |2 * x * TINT_DEF_00013_sin (1 / x ^ 2) - (2 / x) * TINT_DEF_00013_cos (1 / x ^ 2)| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / x)] at htri
          change (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)| ≤ _ + 2
          linarith
        · have hsum0 : ∑ k ∈ Finset.range m, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J k) x = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have : x ∉ J k := fun h => hex ⟨k, hk, h⟩
              simp [TINT_DEF_00024_nnIndicator, this]
          rw [hsum0]; exact TINT_DEF_00015_NNExtReal.zero_le _
      have hm_cos : ∀ k : ℕ, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
          (fun x => ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J k) x) := fun k r => by
        have hcont : ContinuousOn (fun x : ℝ => (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) (J k) := fun x hx => by
          have hx_pos : 0 < x := (hJ_sub k hx).1
          have hc_cos : Continuous TINT_DEF_00013_cos :=
            continuous_iff_continuousAt.mpr fun t => (TINT_PRO_00021_deriv.2.2.2.2 t).continuousAt
          have hsq_cont : ContinuousAt (fun t : ℝ => t ^ 2) x := (hsq_deriv x).continuousAt
          exact ((continuousAt_const.div continuousAt_id (ne_of_gt hx_pos)).mul
            (hc_cos.continuousAt.comp (continuousAt_const.div hsq_cont (pow_ne_zero 2 (ne_of_gt hx_pos)))).abs).continuousWithinAt
        let a_k := 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π + π / 4)
        let b_k := 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) * π)
        have hS : { x : ℝ | x ∈ J k ∧ r < (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)| } ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
          have hop : IsOpen { x : ℝ | x ∈ Set.Ioo a_k b_k ∧ r < (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)| } :=
            isOpen_iff_mem_nhds.mpr fun x ⟨hxO, hrx⟩ => by
              have hct := (hcont x ⟨le_of_lt hxO.1, le_of_lt hxO.2⟩).continuousAt (Icc_mem_nhds hxO.1 hxO.2)
              filter_upwards [isOpen_Ioo.mem_nhds hxO, hct.eventually (isOpen_Ioi.mem_nhds hrx)] with y hy1 hy2
              exact ⟨hy1, hy2⟩
          have heq : { x : ℝ | x ∈ J k ∧ r < (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)| } =
              { x : ℝ | x ∈ Set.Ioo a_k b_k ∧ r < (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)| } ∪
              ({a_k, b_k} ∩ { x : ℝ | r < (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)| }) := by
            ext x; constructor
            · rintro ⟨hxI, hrx⟩
              by_cases hxa : x = a_k
              · exact Or.inr ⟨Or.inl hxa, hrx⟩
              · by_cases hxb : x = b_k
                · exact Or.inr ⟨Or.inr hxb, hrx⟩
                · exact Or.inl ⟨⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩, hrx⟩
            · rintro (⟨hxO, hrx⟩ | ⟨rfl | rfl, hrx⟩)
              · exact ⟨⟨le_of_lt hxO.1, le_of_lt hxO.2⟩, hrx⟩
              · exact ⟨⟨le_rfl, le_of_lt (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_lt_sqrt (by positivity) (by linarith)))⟩, hrx⟩
              · exact ⟨⟨le_of_lt (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_lt_sqrt (by positivity) (by linarith))), le_rfl⟩, hrx⟩
          rw [heq]
          exact TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_open_mem hop)
            (lebesgue1D_mem_of_outer_zero (le_antisymm
              (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left)
                (le_of_eq (lebesgue1D_pair_null a_k b_k).2))
              (TINT_DEF_00015_NNExtReal.zero_le _))).1
        have heq2 : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J k) x).toExtReal } =
            if r < 0 then { x : ℝ | x ∈ J k ∧ r < (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)| } ∪ (J k)ᶜ
            else { x : ℝ | x ∈ J k ∧ r < (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)| } := by
          ext x; by_cases hx : x ∈ J k
          · have hnn : 0 ≤ (2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)| := by have := (hJ_sub k hx).1; positivity
            by_cases hr : r < 0
            · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, hx, true_and,
                not_true_eq_false, or_false, if_pos hr]
              have h1 : TINT_DEF_00024_nnIndicator (J k) x = 1 := if_pos hx
              rw [h1, mul_one, ofReal_of_nonneg hnn]
              rfl
            · simp only [Set.mem_setOf_eq, hx, true_and, if_neg hr]
              have h1 : TINT_DEF_00024_nnIndicator (J k) x = 1 := if_pos hx
              rw [h1, mul_one, ofReal_of_nonneg hnn]
              rfl
          · by_cases hr : r < 0
            · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, hx, false_and,
                not_false_eq_true, or_true, if_pos hr, iff_true]
              have h0 : TINT_DEF_00024_nnIndicator (J k) x = 0 := if_neg hx
              rw [h0, mul_zero]; exact hr
            · simp only [Set.mem_setOf_eq, hx, false_and, if_neg hr, iff_false]
              have h0 : TINT_DEF_00024_nnIndicator (J k) x = 0 := if_neg hx
              rw [h0, mul_zero]; exact not_lt.mpr (le_of_not_gt hr)
        rw [heq2]; split_ifs
        · exact TINT_DEF_00022_lebesgueSigma1D.union_mem hS (TINT_DEF_00022_lebesgueSigma1D.compl_mem (hJm k))
        · exact hS
      have hsum_int : ∀ S : Finset ℕ,
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun x => ∑ k ∈ S, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J k) x) =
          ∑ k ∈ S, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (J k)
            (fun x => ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|)) := fun S => by
        induction S using Finset.induction_on with
        | empty => simp [nnIntegral_zero_ftc]
        | @insert k S hk ih =>
          have hpt : (fun x => ∑ j ∈ insert k S, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J j) x) =
              fun x => (ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J k) x) +
                ∑ j ∈ S, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J j) x :=
            funext fun x => Finset.sum_insert hk
          have hm_S : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
              (fun x => ∑ j ∈ S, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J j) x) := by
            clear hpt ih hk; induction S using Finset.induction_on with
            | empty => simpa using nnMeasurable_const _ 0
            | @insert j T hj ihT =>
              have : (fun x => ∑ i ∈ insert j T, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J i) x) =
                  fun x => (ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J j) x) +
                    ∑ i ∈ T, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J i) x :=
                funext fun x => Finset.sum_insert hj
              rw [this]; exact nnMeasurable_add (hm_cos j) ihT
          rw [hpt, (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D (hm_cos k) hm_S).1, ih,
              Finset.sum_insert hk]; rfl
      have hm_fd : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
          (fun x => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x) := fun r => by
        have hcont_fd : ContinuousOn (fun x => |deriv F x|) (Set.Ioc 0 1) := fun x hx => by
          have hc_sin : Continuous TINT_DEF_00013_sin :=
            continuous_iff_continuousAt.mpr fun t => (TINT_PRO_00021_deriv.2.2.2.1 t).continuousAt
          have hc_cos : Continuous TINT_DEF_00013_cos :=
            continuous_iff_continuousAt.mpr fun t => (TINT_PRO_00021_deriv.2.2.2.2 t).continuousAt
          have hsq_cont : ContinuousAt (fun t : ℝ => t ^ 2) x := (hsq_deriv x).continuousAt
          have hc : ContinuousAt (fun t : ℝ =>
              |2 * t * TINT_DEF_00013_sin (1 / t ^ 2) - (2 / t) * TINT_DEF_00013_cos (1 / t ^ 2)|) x :=
            (((continuousAt_const.mul continuousAt_id).mul
                (hc_sin.continuousAt.comp (continuousAt_const.div hsq_cont (pow_ne_zero 2 (ne_of_gt hx.1))))).sub
              ((continuousAt_const.div continuousAt_id (ne_of_gt hx.1)).mul
                (hc_cos.continuousAt.comp (continuousAt_const.div hsq_cont (pow_ne_zero 2 (ne_of_gt hx.1)))))).abs
          have hev : (fun t => |deriv F t|) =ᶠ[nhds x] fun t =>
              |2 * t * TINT_DEF_00013_sin (1 / t ^ 2) - (2 / t) * TINT_DEF_00013_cos (1 / t ^ 2)| :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx.1) fun t ht =>
              congrArg abs (hderiv_pos t (ne_of_gt ht)).deriv
          exact (hc.congr hev.symm).continuousWithinAt
        have hS : { x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ r < |deriv F x| } ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
          have hop : IsOpen { x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ r < |deriv F x| } :=
            isOpen_iff_mem_nhds.mpr fun x ⟨hxO, hrx⟩ => by
              have hct := (hcont_fd x ⟨hxO.1, le_of_lt hxO.2⟩).continuousAt
                (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxO) fun t ht => ⟨ht.1, le_of_lt ht.2⟩)
              filter_upwards [isOpen_Ioo.mem_nhds hxO, hct.eventually (isOpen_Ioi.mem_nhds hrx)] with y hy1 hy2
              exact ⟨hy1, hy2⟩
          have heq : { x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ r < |deriv F x| } =
              { x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ r < |deriv F x| } ∪ ({0, 1} ∩ { x : ℝ | r < |deriv F x| }) := by
            ext x; constructor
            · rintro ⟨hxI, hrx⟩
              by_cases h0 : x = 0; · exact Or.inr ⟨Or.inl h0, hrx⟩
              by_cases h1 : x = 1; · exact Or.inr ⟨Or.inr h1, hrx⟩
              exact Or.inl ⟨⟨lt_of_le_of_ne hxI.1 (Ne.symm h0), lt_of_le_of_ne hxI.2 h1⟩, hrx⟩
            · rintro (⟨hxO, hrx⟩ | ⟨rfl | rfl, hrx⟩)
              · exact ⟨⟨le_of_lt hxO.1, le_of_lt hxO.2⟩, hrx⟩
              · exact ⟨⟨le_rfl, zero_le_one⟩, hrx⟩
              · exact ⟨⟨zero_le_one, le_rfl⟩, hrx⟩
          rw [heq]
          exact TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_open_mem hop)
            (lebesgue1D_mem_of_outer_zero (le_antisymm
              (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left)
                (le_of_eq (lebesgue1D_pair_null 0 1).2))
              (TINT_DEF_00015_NNExtReal.zero_le _))).1
        have heq2 : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x).toExtReal } =
            if r < 0 then { x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ r < |deriv F x| } ∪ (Set.Icc 0 1)ᶜ
            else { x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ r < |deriv F x| } := by
          ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> by_cases hr : r < 0
          · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, hx, true_and,
              not_true_eq_false, or_false, if_pos hr]
            have h1 : TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x = 1 := if_pos hx
            rw [h1, mul_one, ofReal_of_nonneg (abs_nonneg _)]
            rfl
          · simp only [Set.mem_setOf_eq, hx, true_and, if_neg hr]
            have h1 : TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x = 1 := if_pos hx
            rw [h1, mul_one, ofReal_of_nonneg (abs_nonneg _)]
            rfl
          · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, hx, false_and,
              not_false_eq_true, or_true, if_pos hr, iff_true]
            have h0 : TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x = 0 := if_neg hx
            rw [h0, mul_zero]; exact hr
          · simp only [Set.mem_setOf_eq, hx, false_and, if_neg hr, iff_false]
            have h0 : TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x = 0 := if_neg hx
            rw [h0, mul_zero]; exact not_lt.mpr (le_of_not_gt hr)
        rw [heq2]; split_ifs
        · exact TINT_DEF_00022_lebesgueSigma1D.union_mem hS
            (TINT_DEF_00022_lebesgueSigma1D.compl_mem (lebesgue1D_Icc_mem_and_vol zero_le_one).1)
        · exact hS
      have hconv_sum : ofReal ((1 / (16 * Real.sqrt 2)) * ∑ k ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (k : ℝ)) =
          ∑ k ∈ Finset.range m, ofReal (1 / (16 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ))) := by
        have hidx : ∑ k ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (k : ℝ) =
            ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          have : Finset.Icc (1 : ℕ) m = (Finset.range m).image (fun k => k + 1) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ => ⟨r - 1, by omega, by omega⟩, fun ⟨k, hk, hr⟩ => by omega⟩
          rw [this, Finset.sum_image fun _ _ _ _ h => by omega]
        rw [hidx, Finset.mul_sum]
        suffices ∀ S : Finset ℕ,
            ofReal (∑ k ∈ S, (1 / (16 * Real.sqrt 2)) * (1 / ((k + 1 : ℕ) : ℝ))) =
            ∑ k ∈ S, ofReal (1 / (16 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ))) from this (Finset.range m)
        intro S; induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, ofReal_zero_ftc]
        | @insert k S hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih,
              show (1 / (16 * Real.sqrt 2)) * (1 / ((k + 1 : ℕ) : ℝ)) =
                1 / (16 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ)) by rw [one_div_mul_one_div],
              ofReal_of_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)),
              ofReal_of_nonneg (by positivity),
              ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
          rfl
      have h2_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => ofReal 2 * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x) = ofReal 2 := by
        rw [(TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
              (TINT_DEF_00024_nnIndicator (Set.Icc 0 1))
              (TINT_DEF_00024_nnIndicator (Set.Icc 0 1))).2.2.1 2 (by norm_num),
            nnIntegral_nnIndicator_ftc _ (lebesgue1D_Icc_mem_and_vol zero_le_one).1,
            (lebesgue1D_Icc_mem_and_vol zero_le_one).2]
        rw [sub_zero, ofReal_one_ftc, mul_one]
      calc ofReal ((1 / (16 * Real.sqrt 2)) * ∑ k ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (k : ℝ))
          = ∑ k ∈ Finset.range m, ofReal (1 / (16 * Real.sqrt 2 * ((k + 1 : ℕ) : ℝ))) := hconv_sum
        _ ≤ ∑ k ∈ Finset.range m, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (J k)
              (fun x => ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|)) :=
            TINT_DEF_00015_NNExtReal.sum_le_sum (Finset.range m) fun k _ => hJ_int k
        _ = TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun x => ∑ k ∈ Finset.range m, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J k) x) :=
            (hsum_int (Finset.range m)).symm
        _ ≤ TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun x => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x +
                ofReal 2 * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x) :=
            (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
              by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
              · have := hpt_add x hx
                rwa [TINT_DEF_00015_NNExtReal.right_distrib'] at this
              · have hsum0 : ∑ k ∈ Finset.range m, ofReal ((2 / x) * |TINT_DEF_00013_cos (1 / x ^ 2)|) * TINT_DEF_00024_nnIndicator (J k) x = 0 :=
                  Finset.sum_eq_zero fun k _ => by
                    have : x ∉ J k := fun h => hx ⟨le_of_lt (hJ_sub k h).1, (hJ_sub k h).2⟩
                    simp [TINT_DEF_00024_nnIndicator, this]
                rw [hsum0]; exact TINT_DEF_00015_NNExtReal.zero_le _
        _ = TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
              (fun x => ofReal |deriv F x|) + ofReal 2 := by
            rw [(TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D hm_fd
                  (nnMeasurable_mul (nnMeasurable_const _ _)
                    (nnMeasurable_nnIndicator_ftc (lebesgue1D_Icc_mem_and_vol zero_le_one).1))).1, h2_int]
            rfl
    cases hv : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
        (fun x => ofReal |deriv F x|) with
    | posInf => rfl
    | finite r hr =>
      obtain ⟨j, hj⟩ := exists_nat_gt (64 * Real.sqrt 2 * (r + 2))
      let J := max j 1
      have h1 := hharm J (le_max_right _ _)
      have h2 := hlow_sum (2 ^ J) (Nat.one_le_pow _ _ (by norm_num))
      rw [hv, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by norm_num)] at h2
      change (1 / (16 * Real.sqrt 2)) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ J), (1 : ℝ) / (k : ℝ) ≤ r + 2 at h2
      have h3 : (1 / (16 * Real.sqrt 2)) * ((J : ℝ) / 2) ≤ r + 2 :=
        le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
      have h4 : 64 * Real.sqrt 2 * (r + 2) < (J : ℝ) :=
        lt_of_lt_of_le hj (by exact_mod_cast le_max_left j 1)
      have h5 : (J : ℝ) = (32 * Real.sqrt 2) * ((1 / (16 * Real.sqrt 2)) * ((J : ℝ) / 2)) := by
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs2]; ring
      have h6 : (J : ℝ) ≤ (32 * Real.sqrt 2) * (r + 2) := by
        rw [h5]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      have hbad : 64 * Real.sqrt 2 * (r + 2) < 32 * Real.sqrt 2 * (r + 2) := lt_of_lt_of_le h4 h6
      have hnn : 0 ≤ Real.sqrt 2 * (r + 2) := mul_nonneg (Real.sqrt_nonneg 2) (by linarith)
      linarith
  exact ⟨⟨hderiv0, fun x hx => hderiv_pos x (ne_of_gt hx.1)⟩, ⟨hnot_bv, hnot_ac⟩, hInt_inf⟩

end TratadoIntegracion.Chapter10.LebesgueFTC
