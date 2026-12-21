import TratadoIntegracion.Chapter1.Fermat
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter7.LinearLebesgue
import TratadoIntegracion.Chapter9.VitaliCovering
import TratadoIntegracion.Chapter9.HardyLittlewoodMaximal
import TratadoIntegracion.Chapter9.LebesgueDifferentiation

/-!
# Capítulo 9, Sección 9.5 — Teorema de densidad de Lebesgue y teorema de Steinhaus

Certificación en nivel `lean-structural` sobre `ℝ` de los tres resultados de §9.5 de
`TINT-C09 v1.0.0` (100 % libre de elección plena y de elección dependiente, sin importar el
conjunto no medible del Capítulo 5 ni atajos externos):

- `TINT-DEF-00042` (`choice-use: none`): Densidad de Lebesgue `D(E, x)`, puntos de densidad
  y puntos de dispersión.
- `TINT-THM-00052` (`choice-use: AC_omega`): Teorema de densidad de Lebesgue (1910) y
  contraste en un extremo `D([0, 1], 0) = 1/2`.
- `TINT-COR-00018` (`choice-use: AC_omega`): Teorema de Steinhaus (1920) sobre `E - E`.
-/

namespace TratadoIntegracion.Chapter9.DensitySteinhaus

open TratadoIntegracion.Chapter1.Fermat
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter7.LinearLebesgue
open TratadoIntegracion.Chapter9.VitaliCovering
open TratadoIntegracion.Chapter9.HardyLittlewoodMaximal
open TratadoIntegracion.Chapter9.LebesgueDifferentiation

private theorem ofReal_of_nonneg_ds {r : ℝ} (hr : 0 ≤ r) :
    ofReal r = TINT_DEF_00015_NNExtReal.finite r hr :=
  ofReal_of_nonneg hr

private theorem ofReal_mul_ds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal a * ofReal b = ofReal (a * b) := by
  rw [ofReal_of_nonneg_ds ha, ofReal_of_nonneg_ds hb, ofReal_of_nonneg_ds (mul_nonneg ha hb)]
  rfl

private theorem ofReal_mono_ds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ofReal a ≤ ofReal b := by
  rw [ofReal_of_nonneg_ds ha, ofReal_of_nonneg_ds (le_trans ha hab)]
  exact hab

private theorem nnIntegral_nnIndicator_ds {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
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

private theorem indicator_inL1Loc {n : ℕ} (hn : 1 ≤ n)
    {E : Set (Fin n → ℝ)} (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) :
    TINT_DEF_00040_InL1Loc (extIndicator E) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  refine ⟨fun a => ?_, fun N => ?_⟩
  · have heq : { x | TINT_DEF_00015_ExtReal.finite a < extIndicator E x } =
        if a < 0 then Set.univ else if a < 1 then E else ∅ := by
      ext x; by_cases hx : x ∈ E <;> by_cases ha0 : a < 0 <;> by_cases ha1 : a < 1 <;>
        (simp [extIndicator, TINT_DEF_00024_indicator, hx, ha0, ha1]; try linarith)
    rw [heq]; split_ifs
    · exact (TINT_DEF_00022_lebesgueSigma n).univ_mem
    · exact hE
    · exact (TINT_DEF_00022_lebesgueSigma n).empty_mem
  · have hle : ∀ y, extAbs (extIndicator E y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) y ≤
        TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) y := fun y => by
      by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)
      · by_cases hyE : y ∈ E
        · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hy, if_pos hyE, TratadoIntegracion.Chapter6.MeasurableFunctions.extAbs_finite, mul_one]
          show |(1 : ℝ)| ≤ 1; rw [abs_one]
        · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hy, if_neg hyE, TratadoIntegracion.Chapter6.MeasurableFunctions.extAbs_finite, mul_one]
          show |(0 : ℝ)| ≤ 1; norm_num
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, le_rfl]
    refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 hle) ?_
    rw [nnIntegral_nnIndicator_ds μ (hb.1 0 _).1,
        hb.2.2.1 0 _ (by positivity),
        ofReal_of_nonneg_ds (mul_nonneg (le_of_lt hb.2.1.2.2) (by positivity))]
    trivial

private theorem openBox_mem_lebesgue {n : ℕ} (a b : Fin n → ℝ) :
    TINT_DEF_00018_openBox a b ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
  by_cases hab : ∀ i, a i < b i
  · exact TINT_THM_00025_borel_subset_lebesgue n (by
      rw [← (TINT_PRO_00025_borel_generators_Rn n).2.1]
      exact fun _ hN => hN ⟨a, b, hab, rfl⟩)
  · have heq : TINT_DEF_00018_openBox a b = ∅ := by
      ext x; simp only [TINT_DEF_00018_openBox, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx; exact hab fun i => lt_trans (hx i).1 (hx i).2
    rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).empty_mem

private theorem translate_mem_and_measure {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : A ∈ (TINT_DEF_00022_lebesgueSigma n).sets) (h : Fin n → ℝ) :
    (fun x => fun i => x i + h i) '' A ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
    TINT_DEF_00022_lebesgueMeasure n ((fun x => fun i => x i + h i) '' A) =
      TINT_DEF_00022_lebesgueMeasure n A := by
  let I : TINT_DEF_00032_MatrixRn n := fun i j => if i = j then 1 else 0
  have hI_orth : TINT_DEF_00032_IsOrthogonalMat I := by
    funext i j
    unfold TINT_DEF_00032_matMul TINT_DEF_00032_matTranspose TINT_DEF_00032_matId I
    simp [eq_comm]
  have hcor := (TINT_COR_00012_orthogonal_isometry_invariance I hI_orth h).1 A hA
  have hmap : (fun x : Fin n → ℝ => fun i => TINT_DEF_00032_matApply I x i + h i) = fun x i => x i + h i := by
    funext x i; congr 1
    unfold TINT_DEF_00032_matApply I
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hmap] at hcor
  exact hcor

/-! ### `TINT-DEF-00042` — Densidad de Lebesgue de un conjunto medible -/

/-- `TINT-DEF-00042`: `d` es la densidad de Lebesgue de `E ∈ ℒ(ℝⁿ)` en `x ∈ ℝⁿ`. -/
def TINT_DEF_00042_HasLebesgueDensity {n : ℕ}
    (E : Set (Fin n → ℝ)) (x : Fin n → ℝ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < δ →
      |((TINT_DEF_00022_lebesgueMeasure n (E ∩ TINT_DEF_00039_euclidBall x r)).toReal /
        (TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00039_euclidBall x r)).toReal) - d| < ε

/-! ### `TINT-THM-00052` — Teorema de densidad de Lebesgue (1910) -/

/-- `TINT-THM-00052`: Para todo `E ∈ ℒ(ℝⁿ)` (`n ≥ 1`), `D(E, x) = 1_E(x)` para `λ_n`-c.t.p. `x ∈ ℝⁿ`. -/
theorem TINT_THM_00052_lebesgue_density {n : ℕ} (hn : 1 ≤ n)
    {E : Set (Fin n → ℝ)} (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) :
    TINT_DEF_00027_AlmostEverywhere (TINT_DEF_00022_lebesgueMeasure n)
      (fun x => TINT_DEF_00042_HasLebesgueDensity E x (TINT_DEF_00024_indicator E x)) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  have hloc := indicator_inL1Loc hn hE
  have hdiff := TINT_THM_00051_lebesgue_differentiation hn hloc
  refine ⟨{ x | TINT_DEF_00041_IsLebesguePoint (extIndicator E) x }ᶜ,
    (TINT_DEF_00022_lebesgueSigma n).compl_mem hdiff.1, hdiff.2.1, fun x hx => ?_⟩
  have hleb : TINT_DEF_00041_IsLebesguePoint (extIndicator E) x := not_not.mp hx
  have hlim := hdiff.2.2 x hleb
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := hlim ε hε
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  have hbm := (hb.1 x r).1
  have hvol_pos : 0 < TINT_PRO_00048_omegaN n * r ^ n := mul_pos hb.2.1.2.2 (pow_pos hr n)
  have havg_eq : TINT_DEF_00040_ballAvg (extIndicator E) x r =
      (μ (E ∩ TINT_DEF_00039_euclidBall x r)).toReal / (μ (TINT_DEF_00039_euclidBall x r)).toReal := by
    unfold TINT_DEF_00040_ballAvg; rw [if_pos hr]
    have hint_eq : TINT_DEF_00028_l1IntegralOn μ (TINT_DEF_00039_euclidBall x r) (extIndicator E) =
        (μ (E ∩ TINT_DEF_00039_euclidBall x r)).toReal := by
      unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
      have hneg0 : TINT_DEF_00026_nnIntegral μ
          (fun y => extNegPart (TINT_CNV_00002_mulMeasure (extIndicator E y) (extIndicator (TINT_DEF_00039_euclidBall x r) y))) = 0 := by
        have hz : (fun y => extNegPart (TINT_CNV_00002_mulMeasure (extIndicator E y) (extIndicator (TINT_DEF_00039_euclidBall x r) y))) =
            fun _ => 0 := funext fun y => by
          by_cases h1 : y ∈ E <;> by_cases h2 : y ∈ TINT_DEF_00039_euclidBall x r
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos h1, if_pos h2, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one, extNegPart_finite, max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num), ofReal_of_nonneg_ds le_rfl]; rfl
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos h1, if_neg h2, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero, extNegPart_finite, neg_zero, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg h1, if_pos h2, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_mul, extNegPart_finite, neg_zero, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg h1, if_neg h2, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_mul, extNegPart_finite, neg_zero, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
        rw [hz]
        refine le_antisymm (nnSup_le fun _ ⟨s, hs, he⟩ => by
          rw [he]; unfold TINT_DEF_00025_simpleIntegral
          refine le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
          by_cases hv0 : v = 0
          · rw [hv0, ofReal_of_nonneg_ds le_rfl]; exact zero_mul _
          · have hpre : s.fiber v = ∅ := by
              ext y; simp only [TINT_DEF_00024_SimpleNNFun.fiber, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              have h0 : s.toFun y ≤ 0 := hs y
              rw [le_antisymm h0 (s.nonneg y)]; exact Ne.symm hv0
            rw [hpre, μ.empty, mul_zero]) (TINT_DEF_00015_NNExtReal.zero_le _)
      have hpos_eq : (fun y => extPosPart (TINT_CNV_00002_mulMeasure (extIndicator E y) (extIndicator (TINT_DEF_00039_euclidBall x r) y))) =
          TINT_DEF_00024_nnIndicator (E ∩ TINT_DEF_00039_euclidBall x r) := funext fun y => by
        by_cases h1 : y ∈ E <;> by_cases h2 : y ∈ TINT_DEF_00039_euclidBall x r
        · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos h1, if_pos h2, if_pos (show y ∈ E ∩ TINT_DEF_00039_euclidBall x r from ⟨h1, h2⟩), TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one, extPosPart_finite, max_eq_left zero_le_one, ofReal_of_nonneg_ds zero_le_one]; rfl
        · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos h1, if_neg h2, if_neg (show y ∉ E ∩ TINT_DEF_00039_euclidBall x r from fun h => h2 h.2), TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero, extPosPart_finite, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
        · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg h1, if_pos h2, if_neg (show y ∉ E ∩ TINT_DEF_00039_euclidBall x r from fun h => h1 h.1), TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_mul, extPosPart_finite, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
        · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg h1, if_neg h2, if_neg (show y ∉ E ∩ TINT_DEF_00039_euclidBall x r from fun h => h1 h.1), TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_mul, extPosPart_finite, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
      rw [hneg0, hpos_eq, nnIntegral_nnIndicator_ds μ ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hbm)]
      exact sub_zero _
    rw [hint_eq, hb.2.2.1 x r hr, ofReal_of_nonneg_ds (le_of_lt hvol_pos)]
    change (1 / (TINT_PRO_00048_omegaN n * r ^ n)) * (μ (E ∩ TINT_DEF_00039_euclidBall x r)).toReal =
      (μ (E ∩ TINT_DEF_00039_euclidBall x r)).toReal / (TINT_PRO_00048_omegaN n * r ^ n)
    ring
  have hind_eq : extToReal (extIndicator E x) = TINT_DEF_00024_indicator E x := by
    by_cases hxE : x ∈ E <;> simp [extIndicator, TINT_DEF_00024_indicator, hxE, extToReal]
  rw [← havg_eq, ← hind_eq]
  exact hδb r hr hrδ

/-- `TINT-THM-00052` (Contraste en un extremo): `D([0, 1], 0) = 1/2` en `ℝ`. -/
theorem TINT_THM_00052_boundary_density_half :
    TINT_DEF_00042_HasLebesgueDensity
      { x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 } 0 (1 / 2) := by
  let μ := TINT_DEF_00022_lebesgueMeasure 1
  have hb := TINT_PRO_00048_ball_volume_and_doubling (n := 1) le_rfl
  have hω1 : TINT_PRO_00048_omegaN 1 = 2 := by
    have hlow := hb.2.1.1; have hup := hb.2.1.2.1; norm_num at hlow hup; linarith
  intro ε hε
  refine ⟨1, zero_lt_one, fun r hr hr1 => ?_⟩
  have hsub : TINT_DEF_00018_openBox (fun _ : Fin 1 => 0) (fun _ => r) ⊆
      { x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 } ∩ TINT_DEF_00039_euclidBall 0 r := fun x hx => by
    refine ⟨⟨le_of_lt (hx 0).1, le_of_lt (lt_trans (hx 0).2 hr1)⟩, ?_⟩
    show TINT_DEF_00039_euclidDist x 0 < r
    have hd : TINT_DEF_00039_euclidDist x 0 = |x 0| := by
      unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm
      simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
    rw [hd, abs_of_pos (hx 0).1]; exact (hx 0).2
  have hsup : { x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 } ∩ TINT_DEF_00039_euclidBall 0 r ⊆
      TINT_DEF_00018_closedBox (fun _ : Fin 1 => 0) (fun _ => r) := fun x ⟨hxI, hxB⟩ i => by
    fin_cases i
    have hd : TINT_DEF_00039_euclidDist x 0 < r := hxB
    have hnorm : TINT_DEF_00039_euclidDist x 0 = |x 0| := by
      unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm
      simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_of_nonneg hxI.1] at hd
    exact ⟨hxI.1, le_of_lt hd⟩
  have hv_open := (TINT_THM_00025_box_vol (n := 1)).2.1 (fun _ => 0) (fun _ => r) (fun _ => hr)
  have hv_closed := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => 0) (fun _ => r) (fun _ => le_of_lt hr)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, sub_zero] at hv_open hv_closed
  have hvol_inter : μ ({ x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 } ∩ TINT_DEF_00039_euclidBall 0 r) = ofReal r :=
    le_antisymm
      (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono hsup) (le_of_eq hv_closed))
      (le_trans (le_of_eq hv_open.symm) ((TINT_PRO_00027_lebesgueOuter 1).mono hsub))
  rw [hvol_inter, hb.2.2.1 0 r hr, hω1, pow_one,
      ofReal_of_nonneg_ds (le_of_lt hr), ofReal_of_nonneg_ds (by linarith)]
  change |r / (2 * r) - 1 / 2| < ε
  have : r / (2 * r) - 1 / 2 = 0 := by field_simp [ne_of_gt hr]; ring
  rw [this, abs_zero]; exact hε

/-! ### `TINT-COR-00018` — Teorema de Steinhaus (1920) -/

/-- `TINT-COR-00018`: Si `E ∈ ℒ(ℝⁿ)` (`n ≥ 1`) satisface `λ_n(E) > 0`, existe `δ > 0` tal que
`B(0, δ) ⊆ E - E := {x - y | x ∈ E, y ∈ E}`. -/
theorem TINT_COR_00018_steinhaus {n : ℕ} (hn : 1 ≤ n)
    {E : Set (Fin n → ℝ)} (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets)
    (hpos : 0 < TINT_DEF_00022_lebesgueMeasure n E) :
    ∃ δ : ℝ, 0 < δ ∧
      TINT_DEF_00039_euclidBall 0 δ ⊆ { h : Fin n → ℝ | ∃ x ∈ E, ∃ y ∈ E, h = fun i => x i - y i } := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  have hωp : 0 < TINT_PRO_00048_omegaN n := hb.2.1.2.2
  have hloc := indicator_inL1Loc hn hE
  have hdiff := TINT_THM_00051_lebesgue_differentiation hn hloc
  -- Existe `x₀ ∈ E ∩ Leb(1_E)` (de otro modo `E ⊆ Leb(1_E)ᶜ`, luego `λ_n(E) = 0`)
  have hex : ∃ x₀ ∈ E, TINT_DEF_00041_IsLebesguePoint (extIndicator E) x₀ := by
    by_contra hnone; push Not at hnone
    have hsub : E ⊆ { x | TINT_DEF_00041_IsLebesguePoint (extIndicator E) x }ᶜ := fun x hx hleb =>
      hnone x hx hleb
    have h0 : μ E ≤ 0 := le_trans ((TINT_PRO_00027_lebesgueOuter n).mono hsub) (le_of_eq hdiff.2.1)
    exact not_lt_of_ge h0 hpos
  obtain ⟨x₀, hx₀E, hx₀leb⟩ := hex
  -- Familia de cubos `Q_{s / √n} = B^∞_{s / √n}(x₀)` que se encoge regularmente hacia `x₀`
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let Q : ℝ → Set (Fin n → ℝ) := fun s =>
    TINT_DEF_00018_openBox (fun i => x₀ i - s / Real.sqrt (n : ℝ)) (fun i => x₀ i + s / Real.sqrt (n : ℝ))
  have hQvol : ∀ s : ℝ, 0 < s → μ (Q s) = ofReal ((2 * s / Real.sqrt (n : ℝ)) ^ n) := fun s hs => by
    have hv := (TINT_THM_00025_box_vol (n := n)).2.1
      (fun i => x₀ i - s / Real.sqrt (n : ℝ)) (fun i => x₀ i + s / Real.sqrt (n : ℝ))
      (fun i => by linarith [div_pos hs hsn_pos])
    have hμ_eq : μ (Q s) = TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox (fun i => x₀ i - s / Real.sqrt (n : ℝ)) (fun i => x₀ i + s / Real.sqrt (n : ℝ))) := rfl
    rw [hμ_eq, hv]
    have hprod : ∏ _i : Fin n, (x₀ _i + s / Real.sqrt (n : ℝ) - (x₀ _i - s / Real.sqrt (n : ℝ))) =
        (2 * s / Real.sqrt (n : ℝ)) ^ n := by
      calc ∏ _i : Fin n, (x₀ _i + s / Real.sqrt (n : ℝ) - (x₀ _i - s / Real.sqrt (n : ℝ)))
          = ∏ _i : Fin n, (2 * s / Real.sqrt (n : ℝ)) := Finset.prod_congr rfl fun _ _ => by ring
        _ = (2 * s / Real.sqrt (n : ℝ)) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg ofReal hprod
  let γ : ℝ := (2 / Real.sqrt (n : ℝ)) ^ n / TINT_PRO_00048_omegaN n
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]; rw [div_le_one hωp]
    exact hb.2.1.1
  have hQ_sn : TINT_DEF_00041_ShrinksNicely x₀ γ Q := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨hγ_pos, hγ_le1, fun s hs => ⟨openBox_mem_lebesgue _ _, fun y hy => ?_, ?_⟩⟩
    · show TINT_DEF_00039_euclidDist y x₀ < s
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |y i - x₀ i|) < s / Real.sqrt (n : ℝ) := by
        refine (Finset.sup'_lt_iff _).mpr fun i _ => ?_
        have hi := hy i
        rw [abs_lt]; constructor <;> linarith [hi.1, hi.2]
      have hle := ((TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := n)).2.2.2.2.1 (fun i => y i - x₀ i)).2
      calc TINT_DEF_00039_euclidDist y x₀
          ≤ Real.sqrt (n : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |y i - x₀ i|) := by
            unfold TINT_DEF_00032_vecInfNorm at hle; rw [dif_pos Finset.univ_nonempty] at hle; exact hle
        _ < Real.sqrt (n : ℝ) * (s / Real.sqrt (n : ℝ)) := mul_lt_mul_of_pos_left hsup hsn_pos
        _ = s := mul_div_cancel₀ s (ne_of_gt hsn_pos)
    · rw [hb.2.2.1 x₀ s hs, hQvol s hs, ofReal_mul_ds (le_of_lt hγ_pos) (by positivity)]
      exact ofReal_mono_ds (by positivity) (le_of_eq (by
        dsimp only [γ]
        rw [show 2 * s / Real.sqrt (n : ℝ) = (2 / Real.sqrt (n : ℝ)) * s by ring, mul_pow]
        field_simp [ne_of_gt hωp]))
  have hlim := (TINT_COR_00017_shrinking_nicely_diff hn hloc hx₀leb hQ_sn).2
  obtain ⟨δ₀, hδ₀, hδ₀b⟩ := hlim (1 / 4) (by norm_num)
  let s : ℝ := δ₀ / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hlim_s := hδ₀b s hs_pos (by dsimp only [s]; linarith)
  let r : ℝ := s / Real.sqrt (n : ℝ)
  have hr_pos : 0 < r := div_pos hs_pos hsn_pos
  have hQr_vol : (μ (Q s)).toReal = (2 * r) ^ n := by
    rw [hQvol s hs_pos, ofReal_of_nonneg_ds (by positivity)]
    change (2 * s / Real.sqrt (n : ℝ)) ^ n = (2 * (s / Real.sqrt (n : ℝ))) ^ n
    congr 1; ring
  have hA_int : TINT_DEF_00028_l1IntegralOn μ (Q s) (extIndicator E) = (μ (E ∩ Q s)).toReal := by
    unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
    have hneg0 : TINT_DEF_00026_nnIntegral μ
        (fun y => extNegPart (TINT_CNV_00002_mulMeasure (extIndicator E y) (extIndicator (Q s) y))) = 0 := by
      have hz : (fun y => extNegPart (TINT_CNV_00002_mulMeasure (extIndicator E y) (extIndicator (Q s) y))) =
          fun _ => 0 := funext fun y => by
        by_cases h1 : y ∈ E <;> by_cases h2 : y ∈ Q s
        · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos h1, if_pos h2, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one, extNegPart_finite, max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num), ofReal_of_nonneg_ds le_rfl]; rfl
        · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos h1, if_neg h2, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero, extNegPart_finite, neg_zero, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
        · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg h1, if_pos h2, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_mul, extNegPart_finite, neg_zero, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
        · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg h1, if_neg h2, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_mul, extNegPart_finite, neg_zero, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
      rw [hz]; refine le_antisymm (nnSup_le fun _ ⟨u, hu, he⟩ => by
        rw [he]; unfold TINT_DEF_00025_simpleIntegral
        refine le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
        by_cases hv0 : v = 0
        · rw [hv0, ofReal_of_nonneg_ds le_rfl]; exact zero_mul _
        · have hpre : u.fiber v = ∅ := by
            ext y; simp only [TINT_DEF_00024_SimpleNNFun.fiber, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            have h0 : u.toFun y ≤ 0 := hu y
            rw [le_antisymm h0 (u.nonneg y)]; exact Ne.symm hv0
          rw [hpre, μ.empty, mul_zero]) (TINT_DEF_00015_NNExtReal.zero_le _)
    have hpos_eq : (fun y => extPosPart (TINT_CNV_00002_mulMeasure (extIndicator E y) (extIndicator (Q s) y))) =
        TINT_DEF_00024_nnIndicator (E ∩ Q s) := funext fun y => by
      by_cases h1 : y ∈ E <;> by_cases h2 : y ∈ Q s
      · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos h1, if_pos h2, if_pos (show y ∈ E ∩ Q s from ⟨h1, h2⟩), TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one, extPosPart_finite, max_eq_left zero_le_one, ofReal_of_nonneg_ds zero_le_one]; rfl
      · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos h1, if_neg h2, if_neg (show y ∉ E ∩ Q s from fun h => h2 h.2), TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero, extPosPart_finite, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
      · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg h1, if_pos h2, if_neg (show y ∉ E ∩ Q s from fun h => h1 h.1), TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_mul, extPosPart_finite, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
      · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg h1, if_neg h2, if_neg (show y ∉ E ∩ Q s from fun h => h1 h.1), TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_mul, extPosPart_finite, max_self, ofReal_of_nonneg_ds le_rfl]; rfl
    rw [hneg0, hpos_eq, nnIntegral_nnIndicator_ds μ ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE (openBox_mem_lebesgue _ _))]
    exact sub_zero _
  have hind1 : extToReal (extIndicator E x₀) = 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hx₀E, extToReal]
  rw [hQr_vol, hA_int, hind1] at hlim_s
  let A : Set (Fin n → ℝ) := E ∩ Q s
  have hAm : A ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    (TINT_DEF_00022_lebesgueSigma n).inter_mem hE (openBox_mem_lebesgue _ _)
  have hA_gt : (3 / 4 : ℝ) * (2 * r) ^ n < (μ A).toReal := by
    have h1 := (abs_lt.mp hlim_s).1
    have h2 : (3 / 4 : ℝ) < (1 / (2 * r) ^ n) * (μ A).toReal := by linarith
    have h3 : (2 * r) ^ n > 0 := by positivity
    nlinarith [mul_lt_mul_of_pos_left h2 h3, mul_one_div_cancel (ne_of_gt h3)]
  -- `θ := (3/2)^(1/n) > 1` usando raíz `n`-ésima propia del Capítulo 1 (`TINT_DEF_00002_nthRoot`)
  let θ : ℝ := TINT_DEF_00002_nthRoot n hn (3 / 2) (by norm_num)
  have hθ_pow : θ ^ n = 3 / 2 := TINT_DEF_00002_nthRoot_pow hn (by norm_num)
  have hθ_nn : 0 ≤ θ := TINT_DEF_00002_nthRoot_nonneg hn (by norm_num)
  have hθ_gt1 : 1 < θ := by
    by_contra hle; push Not at hle
    have : θ ^ n ≤ 1 := pow_le_one₀ hθ_nn hle
    linarith
  let δ : ℝ := (θ - 1) * r
  have hδ_pos : 0 < δ := mul_pos (by linarith) hr_pos
  refine ⟨δ, hδ_pos, fun h hh => ?_⟩
  have hh_inf : ∀ i : Fin n, |h i| < δ := fun i => by
    have hd : TINT_DEF_00039_euclidNorm h < δ := by
      have h1 : TINT_DEF_00039_euclidDist h 0 < δ := hh
      have heq : TINT_DEF_00039_euclidDist h 0 = TINT_DEF_00039_euclidNorm h := by
        unfold TINT_DEF_00039_euclidDist; congr 1; funext j; simp
      rwa [heq] at h1
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hinf_le := ((TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := n)).2.2.2.2.1 h).1
    unfold TINT_DEF_00032_vecInfNorm at hinf_le; rw [dif_pos Finset.univ_nonempty] at hinf_le
    exact lt_of_le_of_lt (le_trans (Finset.le_sup' (f := fun j => |h j|) (Finset.mem_univ i)) hinf_le) hd
  let Ah : Set (Fin n → ℝ) := (fun x => fun i => x i + h i) '' A
  have htr := translate_mem_and_measure hAm h
  have hAh_m : Ah ∈ (TINT_DEF_00022_lebesgueSigma n).sets := htr.1
  have hAh_vol : μ Ah = μ A := htr.2
  let Qbig : Set (Fin n → ℝ) := TINT_DEF_00018_openBox (fun i => x₀ i - θ * r) (fun i => x₀ i + θ * r)
  have hQbig_m : Qbig ∈ (TINT_DEF_00022_lebesgueSigma n).sets := openBox_mem_lebesgue _ _
  have hQbig_vol : μ Qbig = ofReal ((3 / 2 : ℝ) * (2 * r) ^ n) := by
    have hv := (TINT_THM_00025_box_vol (n := n)).2.1
      (fun i => x₀ i - θ * r) (fun i => x₀ i + θ * r) (fun i => by linarith [mul_pos (by linarith : 0 < θ) hr_pos])
    have hμ_eq : μ Qbig = TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox (fun i => x₀ i - θ * r) (fun i => x₀ i + θ * r)) := rfl
    rw [hμ_eq, hv]; refine congrArg ofReal ?_
    calc ∏ _i : Fin n, (x₀ _i + θ * r - (x₀ _i - θ * r))
        = (2 * θ * r) ^ n := by
          rw [show (fun _i : Fin n => x₀ _i + θ * r - (x₀ _i - θ * r)) = fun _ => 2 * θ * r from funext fun _ => by ring]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = θ ^ n * (2 * r) ^ n := by rw [show 2 * θ * r = θ * (2 * r) by ring, mul_pow]
      _ = (3 / 2 : ℝ) * (2 * r) ^ n := by rw [hθ_pow]
  have hU_sub : A ∪ Ah ⊆ Qbig := by
    rintro z (hzA | ⟨x, hxA, rfl⟩) i
    · have hi := hzA.2 i
      exact ⟨by linarith [hi.1, show r < θ * r by nlinarith], by linarith [hi.2, show r < θ * r by nlinarith]⟩
    · have hi := hxA.2 i
      have hhi := abs_lt.mp (hh_inf i)
      exact ⟨by dsimp only [δ] at hhi; linarith [hi.1, hhi.1],
             by dsimp only [δ] at hhi; linarith [hi.2, hhi.2]⟩
  have hA_fin : μ A < posInf :=
    lt_of_le_of_lt ((TINT_PRO_00026_mono_and_sdiff μ hAm (openBox_mem_lebesgue _ _) Set.inter_subset_right).2.1)
      (by rw [hQvol s hs_pos, ofReal_of_nonneg_ds (by positivity)]; trivial)
  obtain ⟨mA, hmA0, hmAeq⟩ := (lt_posInf_iff_exists_finite _).mp hA_fin
  have hU_le : μ (A ∪ Ah) ≤ ofReal ((3 / 2 : ℝ) * (2 * r) ^ n) := by
    rw [← hQbig_vol]
    exact (TINT_PRO_00026_mono_and_sdiff μ ((TINT_DEF_00022_lebesgueSigma n).union_mem hAm hAh_m) hQbig_m hU_sub).2.1
  have hne : (A ∩ Ah).Nonempty := by
    by_contra hempty
    have hdisj : Disjoint A Ah := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hempty)
    have hadd : μ (A ∪ Ah) = μ A + μ Ah := by
      have hU : A ∪ Ah = ⋃ j : Fin 2, (if j = 0 then A else Ah) := by
        ext z; simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two]; simp
      rw [hU, TINT_PRO_00026_fin_additivity μ (fun j : Fin 2 => if j = 0 then A else Ah)
        (fun j => by fin_cases j <;> simp [hAm, hAh_m])
        (fun i j hij => by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · change Disjoint _ _; simpa using hdisj
          · change Disjoint _ _; simpa using hdisj.symm
          · exact absurd rfl hij),
        Fin.sum_univ_two]; simp
    rw [hadd, hAh_vol, hmAeq] at hU_le
    have hsum_le : mA + mA ≤ (3 / 2 : ℝ) * (2 * r) ^ n := by
      have h2 : TINT_DEF_00015_NNExtReal.finite mA hmA0 + TINT_DEF_00015_NNExtReal.finite mA hmA0 =
          ofReal (mA + mA) := by
        rw [ofReal_of_nonneg_ds (by linarith)]; rfl
      rw [h2, ofReal_of_nonneg_ds (by linarith), ofReal_of_nonneg_ds (by positivity)] at hU_le
      exact hU_le
    rw [hmAeq] at hA_gt
    linarith [hsum_le, show (3 / 4 : ℝ) * (2 * r) ^ n < mA from hA_gt]
  obtain ⟨x, hxA, y, hyA, hyx⟩ := hne
  exact ⟨x, hxA.1, y, hyA.1, funext fun i => by have := congrFun hyx i; linarith⟩

end TratadoIntegracion.Chapter9.DensitySteinhaus
