import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter8.RieszFischer
import TratadoIntegracion.Chapter8.HilbertDuality
import TratadoIntegracion.Chapter11.SignedMeasuresHahn
import TratadoIntegracion.Chapter11.JordanBanachComplex

/-!
# Capítulo 11, Sección 11.4 — Continuidad absoluta y teorema de Lebesgue–Radon–Nikodym

Certificación en nivel `lean-structural` de los seis resultados de §11.4 de
`TINT-C11 v1.0.0` (100 % libre de elección plena y de elección dependiente,
y sin importar ningún módulo de los Capítulos 9 o 10):

- `TINT-DEF-00049` (`choice-use: none`): Continuidad absoluta `ν ≪ μ` (positiva y con signo)
  y derivada de Radon–Nikodym `f = dν/dμ`.
- `TINT-PRO-00055` (`choice-use: AC_omega`): Equivalencias `ν ≪ μ ↔ ν⁺, ν⁻ ≪ μ ↔ |ν| ≪ μ`,
  caracterización `ε`–`δ` en el caso finito e intersección trivial con singularidad.
- `TINT-THM-00061` (`choice-use: AC_omega`): Lebesgue–Radon–Nikodym finito — demostración de
  von Neumann (1940) vía `L²(μ + ν)` y Riesz–Fréchet, demostración directa variacional sin
  espacios de Hilbert, y unicidad.
- `TINT-THM-00062` (`choice-use: AC_omega`): Extensión `σ`-finita, con signo (incluyendo
  `f ∈ ℒ¹(μ)` y `∫ |f| dμ = |ν_a|(X) ≤ |ν|(X)` si `ν` es finita) y compleja.
- `TINT-COR-00022` (`choice-use: AC_omega`): Cambio de medida (no negativo y en `ℒ¹`),
  regla de la cadena (con recíproco) y descomposición polar para medidas con signo y complejas.
- `TINT-CEX-00031` (`choice-use: AC_omega`): Necesidad de `σ`-finitud de `μ` (`λ₁ ≪ #` en
  `([0, 1], ℬ([0, 1]))`) y de finitud de `|ν|` en `ε`–`δ` (`(1/x) dλ₁` en `(0, 1)`).
-/

namespace TratadoIntegracion.Chapter11.RadonNikodym

open Function Filter
open scoped Classical
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter8.RieszFischer
open TratadoIntegracion.Chapter8.HilbertDuality
open TratadoIntegracion.Chapter11.SignedMeasuresHahn
open TratadoIntegracion.Chapter11.JordanBanachComplex

/-! ### Utilidades auxiliares sobre `NNExtReal`, `ExtReal`, medidas e integrales -/

lemma ofReal_zero_rn : ofReal 0 = (0 : TINT_DEF_00015_NNExtReal) := by
  rw [ofReal_of_nonneg le_rfl]; rfl

lemma ofReal_one_rn : ofReal 1 = (1 : TINT_DEF_00015_NNExtReal) := by
  rw [ofReal_of_nonneg zero_le_one]; rfl

private lemma nnSup_range_congr {a b : ℕ → TINT_DEF_00015_NNExtReal} (h : ∀ k, a k = b k) :
    TINT_PRO_00023_nnSup (Set.range a) = TINT_PRO_00023_nnSup (Set.range b) := by
  congr 1; ext y; simp only [Set.mem_range]; exact exists_congr fun k => by rw [h k]

private lemma rpow_one_left_rn (p : ℝ) : TINT_LEM_00011_rpow 1 p = 1 := by
  unfold TINT_LEM_00011_rpow
  rw [if_pos zero_lt_one, TINT_LEM_00011_ln_properties.2.2.1, mul_zero]
  have h0 := TINT_LEM_00011_exp_add 0 0; rw [add_zero] at h0
  nlinarith [TINT_LEM_00011_exp_pos 0]

lemma toReal_zero_rn : (0 : TINT_DEF_00015_NNExtReal).toReal = 0 := rfl

lemma ofReal_mono_rn {a b : ℝ} (h : a ≤ b) : ofReal a ≤ ofReal b :=
  max_le_max h le_rfl

lemma nn_le_add_right_rn (a b : TINT_DEF_00015_NNExtReal) : a ≤ a + b := by
  cases a with
  | posInf => cases b <;> exact le_refl _
  | finite r hr =>
    cases b with
    | posInf => exact le_posInf _
    | finite s hs => show r ≤ r + s; linarith

lemma nn_le_add_left_rn (a b : TINT_DEF_00015_NNExtReal) : b ≤ a + b := by
  rw [add_comm]; exact nn_le_add_right_rn b a

lemma ext_neg_finite_zero : -(TINT_DEF_00015_ExtReal.finite 0) = .finite 0 := by
  change TINT_DEF_00015_ExtReal.finite (-0) = .finite 0; simp

lemma partialSum_fin_eq {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    TINT_DEF_00016_partialSum (fun n => finite (a n) (ha n)) N =
      finite (∑ n ∈ Finset.range (N + 1), a n) (Finset.sum_nonneg fun n _ => ha n) := by
  unfold TINT_DEF_00016_partialSum
  suffices h : ∀ k : ℕ, ∑ n ∈ Finset.range k, finite (a n) (ha n) =
      finite (∑ n ∈ Finset.range k, a n) (Finset.sum_nonneg fun n _ => ha n) from h (N + 1)
  intro k; induction k with
  | zero => simp [zero_def]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    exact ext_finite (Finset.sum_range_succ a k).symm

lemma extSeries_hasSum_nn {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {s : ℝ} (hs : HasSum a s) :
    TINT_DEF_00016_extSeries (fun n => finite (a n) (ha n)) = finite s (hs.nonneg ha) := by
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_; rintro _ ⟨N, rfl⟩
    rw [partialSum_fin_eq ha N]
    exact (hs.summable.sum_le_tsum (Finset.range (N + 1)) fun n _ => ha n).trans_eq hs.tsum_eq
  · have htend := hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rcases lt_or_eq_of_le (le_posInf (TINT_DEF_00016_extSeries (fun n => finite (a n) (ha n)))) with hlt | heq
    · obtain ⟨L, _, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
      rw [hLeq]; show s ≤ L
      exact le_of_tendsto htend (Eventually.of_forall fun N => by
        have := TINT_DEF_00016_partialSum_le_extSeries (fun n => finite (a n) (ha n)) N
        rw [partialSum_fin_eq ha N, hLeq] at this; exact this)
    · rw [heq]; exact le_posInf _

lemma extSeries_eq_posInf_of_not_summable_rn {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hns : ¬ Summable a) :
    TINT_DEF_00016_extSeries (fun n => finite (a n) (ha n)) = posInf := by
  have htop := (not_summable_pos_tendsto_atTop ha hns).comp (tendsto_add_atTop_nat 1)
  rcases lt_or_eq_of_le (le_posInf (TINT_DEF_00016_extSeries (fun n => finite (a n) (ha n)))) with hlt | heq
  · exfalso; obtain ⟨L, _, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp htop (L + 1)).exists
    have hb := TINT_DEF_00016_partialSum_le_extSeries (fun n => finite (a n) (ha n)) N
    rw [partialSum_fin_eq ha N, hLeq] at hb
    change L + 1 ≤ ∑ n ∈ Finset.range (N + 1), a n at hN
    exact absurd (show ∑ n ∈ Finset.range (N + 1), a n ≤ L from hb) (by linarith)
  · exact heq

lemma ae_of_all_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {P : X → Prop} (h : ∀ x, P x) :
    TINT_DEF_00027_AlmostEverywhere μ P :=
  ⟨∅, M.empty_mem, μ.empty, fun x _ => h x⟩

lemma ae_inter_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ : TINT_DEF_00020_Measure M} {P Q : X → Prop}
    (hP : TINT_DEF_00027_AlmostEverywhere μ P) (hQ : TINT_DEF_00027_AlmostEverywhere μ Q) :
    TINT_DEF_00027_AlmostEverywhere μ (fun x => P x ∧ Q x) := by
  obtain ⟨Z1, hZ1, h01, h1⟩ := hP
  obtain ⟨Z2, hZ2, h02, h2⟩ := hQ
  refine ⟨Z1 ∪ Z2, M.union_mem hZ1 hZ2, ?_, fun x hx =>
    ⟨h1 x fun h => hx (Or.inl h), h2 x fun h => hx (Or.inr h)⟩⟩
  have hsub : μ (Z1 ∪ Z2) ≤ μ Z1 + μ Z2 := by
    have heq : Z1 ∪ Z2 = Z1 ∪ (Z2 \ Z1) := (Set.union_sdiff_self).symm
    rw [heq, TINT_PRO_00026_union_disjoint μ hZ1 (M.sdiff_mem hZ2 hZ1) disjoint_sdiff_self_right]
    exact add_le_add' (le_refl _) (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hZ2 hZ1) hZ2 Set.sdiff_subset).2.1
  rw [h01, h02, add_zero] at hsub
  exact le_antisymm hsub (zero_le _)

lemma measure_union_le_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A B : Set X} (hA : A ∈ M.sets) (hB : B ∈ M.sets) :
    μ (A ∪ B) ≤ μ A + μ B := by
  have heq : A ∪ B = A ∪ (B \ A) := (Set.union_sdiff_self).symm
  rw [heq, TINT_PRO_00026_union_disjoint μ hA (M.sdiff_mem hB hA) disjoint_sdiff_self_right]
  exact add_le_add' (le_refl _) (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hB hA) hB Set.sdiff_subset).2.1

lemma measure_le_univ_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets) :
    μ E ≤ μ Set.univ :=
  (TINT_PRO_00026_mono_and_sdiff μ hE M.univ_mem (Set.subset_univ _)).2.1

lemma measure_mono_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A B : Set X} (hA : A ∈ M.sets) (hB : B ∈ M.sets)
    (hAB : A ⊆ B) : μ A ≤ μ B :=
  (TINT_PRO_00026_mono_and_sdiff μ hA hB hAB).2.1

lemma measure_null_iUnion_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (E : ℕ → Set X) (hE : ∀ n, E n ∈ M.sets)
    (h0 : ∀ n, μ (E n) = 0) : μ (⋃ n, E n) = 0 := by
  have hle := TINT_PRO_00026_countable_subadditivity μ E hE
  simp_rw [h0] at hle; rw [TINT_DEF_00016_extSeries_zero] at hle
  exact le_antisymm hle (zero_le _)

lemma nnMeasurable_const_rn {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (c : TINT_DEF_00015_NNExtReal) : TINT_DEF_00023_NNMeasurable M (fun _ => c) :=
  extMeasurable_const M c.toExtReal

lemma nnMeasurable_lt_set_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {a b : X → TINT_DEF_00015_NNExtReal}
    (ha : TINT_DEF_00023_NNMeasurable M a) (hb : TINT_DEF_00023_NNMeasurable M b) :
    { x : X | a x < b x } ∈ M.sets := by
  have hrat : { x : X | a x < b x } = ⋃ q : ℚ,
      { x | (a x).toExtReal < .finite (q : ℝ) } ∩ { x | .finite (q : ℝ) < (b x).toExtReal } := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hlt
      cases ha' : a x with
      | posInf => rw [ha'] at hlt; exact False.elim (not_lt_of_ge (le_posInf _) hlt)
      | finite r hr =>
        cases hb' : b x with
        | posInf => obtain ⟨q, hq⟩ := exists_rat_gt r; exact ⟨q, hq, trivial⟩
        | finite s hs =>
          rw [ha', hb'] at hlt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < s from hlt)
          exact ⟨q, hq1, hq2⟩
    · rintro ⟨q, h1, h2⟩
      cases ha' : a x with
      | posInf => rw [ha'] at h1; exact False.elim h1
      | finite r hr =>
        cases hb' : b x with
        | posInf => exact finite_lt_posInf r hr
        | finite s hs =>
          rw [ha'] at h1; rw [hb'] at h2
          have hlt_r : r < s := lt_trans (show r < (q : ℝ) from h1) (show (q : ℝ) < s from h2)
          exact hlt_r
  rw [hrat]
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have heq_nat : (⋃ q : ℚ, { x | (a x).toExtReal < .finite (q : ℝ) } ∩ { x | .finite (q : ℝ) < (b x).toExtReal }) =
      ⋃ n : ℕ, { x | (a x).toExtReal < .finite ((e n) : ℝ) } ∩ { x | .finite ((e n) : ℝ) < (b x).toExtReal } := by
    ext x; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨q, hq⟩; obtain ⟨n, rfl⟩ := he q; exact ⟨n, hq⟩
    · rintro ⟨n, hn⟩; exact ⟨e n, hn⟩
  rw [heq_nat]
  refine M.iUnion_mem _ fun n => M.inter_mem ?_ (hb (e n))
  have hcomp : { x : X | (a x).toExtReal < .finite ((e n) : ℝ) } =
      ⋃ m : ℕ, ({ x | .finite (((e n) : ℝ) - 1 / ((m : ℝ) + 1)) < (a x).toExtReal })ᶜ := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_compl_iff, not_lt]
    cases ha' : a x with
    | posInf =>
      constructor
      · intro h; cases h
      · rintro ⟨_, hi⟩; cases hi
    | finite r hr =>
      constructor
      · intro hlt
        have hrq : r < ((e n) : ℝ) := hlt
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / (((e n) : ℝ) - r))
        refine ⟨m, ?_⟩
        show r ≤ ((e n) : ℝ) - 1 / ((m : ℝ) + 1)
        have hpos : 0 < ((e n) : ℝ) - r := by linarith
        have h1 : 1 / ((m : ℝ) + 1) < ((e n) : ℝ) - r := by
          rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hpos).mp hm]
        linarith
      · rintro ⟨m, hm⟩
        show r < ((e n) : ℝ)
        have h1 : r ≤ ((e n) : ℝ) - 1 / ((m : ℝ) + 1) := hm
        have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
  rw [hcomp]
  exact M.iUnion_mem _ fun m => M.compl_mem (ha (((e n) : ℝ) - 1 / ((m : ℝ) + 1)))

lemma nnMeasurable_le_set_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {a b : X → TINT_DEF_00015_NNExtReal}
    (ha : TINT_DEF_00023_NNMeasurable M a) (hb : TINT_DEF_00023_NNMeasurable M b) :
    { x : X | a x ≤ b x } ∈ M.sets := by
  have heq : { x : X | a x ≤ b x } = ({ x : X | b x < a x })ᶜ := by
    ext x; simp [not_lt]
  rw [heq]; exact M.compl_mem (nnMeasurable_lt_set_rn hb ha)

lemma nnMeasurable_ne_set_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {a b : X → TINT_DEF_00015_NNExtReal}
    (ha : TINT_DEF_00023_NNMeasurable M a) (hb : TINT_DEF_00023_NNMeasurable M b) :
    { x : X | a x ≠ b x } ∈ M.sets := by
  have heq : { x : X | a x ≠ b x } = { x | a x < b x } ∪ { x | b x < a x } := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union]
    exact ⟨lt_or_gt_of_ne, fun h => h.elim ne_of_lt ne_of_gt⟩
  rw [heq]; exact M.union_mem (nnMeasurable_lt_set_rn ha hb) (nnMeasurable_lt_set_rn hb ha)

lemma realMeasurable_const_rn {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) (c : ℝ) :
    TINT_DEF_00023_RealMeasurable M (fun _ => c) :=
  extMeasurable_const M (.finite c)

lemma realMeasurable_sign_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {g : X → ℝ} (hg : TINT_DEF_00023_RealMeasurable M g) :
    TINT_DEF_00023_RealMeasurable M (fun x => if 0 < g x then 1 else if g x < 0 then -1 else 0) := by
  have hpos_m : { x | 0 < g x } ∈ M.sets := hg 0
  have hneg_m : { x | g x < 0 } ∈ M.sets := by
    have h1 := realMeasurable_mul (realMeasurable_const_rn M (-1)) hg 0
    convert h1 using 1; ext x; simp only [Set.mem_setOf_eq]
    change g x < 0 ↔ 0 < (-1 : ℝ) * g x; constructor <;> intro h <;> linarith
  have heq : (fun x => if 0 < g x then (1 : ℝ) else if g x < 0 then -1 else 0) =
      fun x => TINT_DEF_00024_indicator { y | 0 < g y } x +
        (-1 : ℝ) * TINT_DEF_00024_indicator { y | g y < 0 } x := by
    funext x; unfold TINT_DEF_00024_indicator
    by_cases h1 : 0 < g x
    · simp only [if_pos h1, Set.mem_setOf_eq, if_neg (show ¬ g x < 0 by linarith)]; ring
    · by_cases h2 : g x < 0
      · simp only [if_neg h1, if_pos h2, Set.mem_setOf_eq]; ring
      · simp only [if_neg h1, if_neg h2, Set.mem_setOf_eq]; ring
  rw [heq]
  exact realMeasurable_add (realMeasurable_indicator hpos_m)
    (realMeasurable_mul (realMeasurable_const_rn M (-1)) (realMeasurable_indicator hneg_m))

lemma realMeasurable_toReal_nn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_NNExtReal} (hf : TINT_DEF_00023_NNMeasurable M f) :
    TINT_DEF_00023_RealMeasurable M (fun x => (f x).toReal) := fun r => by
  have hfin_m : { x : X | f x < posInf } ∈ M.sets :=
    nnMeasurable_lt_set_rn hf (nnMeasurable_const_rn M posInf)
  by_cases hr : r < 0
  · convert M.univ_mem using 1
    ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    show r < (f x).toReal; linarith [TINT_DEF_00015_NNExtReal.toReal_nonneg (f x)]
  · convert M.inter_mem hfin_m (hf r) using 1
    ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    cases f x with
    | posInf => simp [toReal, show ¬ r < 0 from hr]
    | finite t ht => simp [toReal, finite_lt_posInf t ht, toExtReal]

lemma nnIntegral_zero_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    TINT_DEF_00026_nnIntegral μ (fun _ => 0) = 0 :=
  (TINT_PRO_00032_zero_and_finite_ae μ (f := fun _ => 0) (nnMeasurable_const_rn M 0)).1.mpr
    (ae_of_all_rn μ fun _ => rfl)

lemma nnIntegral_indicator_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator E) = μ E := by
  let s : TINT_DEF_00024_SimpleNNFun M := {
    toFun := TINT_DEF_00024_indicator E
    nonneg := indicator_nonneg E
    measurable := realMeasurable_indicator hE
    finite_range := (({0, 1} : Set ℝ).toFinite).subset fun _ ⟨x, hx⟩ => by
      subst hx; unfold TINT_DEF_00024_indicator; split_ifs <;> simp
  }
  have hs_eq : s.toNNFun = TINT_DEF_00024_nnIndicator E := by
    funext x; unfold TINT_DEF_00024_SimpleNNFun.toNNFun TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ E
    · rw [if_pos hx]; exact ext_finite (if_pos hx)
    · rw [if_neg hx]; exact ext_finite (if_neg hx)
  rw [← hs_eq, TINT_PRO_00032_consistent_simple μ s]
  have hrepr := TINT_PRO_00031_repr_independent μ s ({0} : Finset ℕ) (fun _ => 1)
    (fun _ => E) (fun _ _ => zero_le_one) (fun _ _ => hE) fun x => by
    simp only [Finset.sum_singleton, one_mul]; rfl
  rw [hrepr, Finset.sum_singleton, ofReal_one_rn, one_mul]

lemma nnIntegralOn_const_one {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00026_nnIntegralOn μ E (fun _ => 1) = μ E := by
  have heq : (fun x => (1 : TINT_DEF_00015_NNExtReal) * TINT_DEF_00024_nnIndicator E x) =
      TINT_DEF_00024_nnIndicator E := funext fun x => one_mul _
  change TINT_DEF_00026_nnIntegral μ (fun x => 1 * TINT_DEF_00024_nnIndicator E x) = μ E
  rw [heq, nnIntegral_indicator_eq μ hE]

lemma nnIntegralOn_univ {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00026_nnIntegralOn μ Set.univ f = TINT_DEF_00026_nnIntegral μ f := by
  have heq : (fun x => f x * TINT_DEF_00024_nnIndicator Set.univ x) = f := by
    funext x; simp [TINT_DEF_00024_nnIndicator]
  change TINT_DEF_00026_nnIntegral μ (fun x => f x * TINT_DEF_00024_nnIndicator Set.univ x) = _
  rw [heq]

lemma nnIntegral_ext_of_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ ν : TINT_DEF_00020_Measure M} (hle : ∀ E ∈ M.sets, μ E ≤ ν E)
    {f : X → TINT_DEF_00015_NNExtReal} :
    TINT_DEF_00026_nnIntegral μ f ≤ TINT_DEF_00026_nnIntegral ν f := by
  refine nnSup_le ?_; rintro _ ⟨s, hs, rfl⟩
  refine le_trans ?_ (le_nnSup ⟨s, hs, rfl⟩)
  unfold TINT_DEF_00025_simpleIntegral
  have hnn_sum : ∀ t : Finset ℝ,
      ∑ c ∈ t, ofReal c * μ (s.fiber c) ≤ ∑ c ∈ t, ofReal c * ν (s.fiber c) := by
    intro t; classical
    induction t using Finset.induction with
    | empty => exact le_refl _
    | insert c t hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc]
      exact add_le_add' (mul_le_mul' (le_refl _) (hle (s.fiber c) (s.fiber_measurable c))) ih
  exact hnn_sum s.canonicalValues

lemma nnIntegral_congr_measure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ ν : TINT_DEF_00020_Measure M} (heq : ∀ E ∈ M.sets, μ E = ν E)
    (f : X → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00026_nnIntegral μ f = TINT_DEF_00026_nnIntegral ν f :=
  le_antisymm (nnIntegral_ext_of_le fun E hE => le_of_eq (heq E hE))
              (nnIntegral_ext_of_le fun E hE => le_of_eq (heq E hE).symm)

lemma l1Integrable_of_le_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ ν : TINT_DEF_00020_Measure M} (hle : ∀ E ∈ M.sets, μ E ≤ ν E)
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00028_L1Integrable ν f) :
    TINT_DEF_00028_L1Integrable μ f :=
  ⟨hf.1, lt_of_le_of_lt (nnIntegral_ext_of_le hle) hf.2.1,
         lt_of_le_of_lt (nnIntegral_ext_of_le hle) hf.2.2⟩

lemma l1Integral_ofReal_nonneg_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → ℝ) (hf_nn : ∀ x, 0 ≤ f x) :
    TINT_DEF_00028_l1Integral μ (ofRealFun f) =
      (TINT_DEF_00026_nnIntegral μ (fun x => ofReal (f x))).toReal := by
  unfold TINT_DEF_00028_l1Integral
  have hp : (fun x => extPosPart (ofRealFun f x)) = fun x => ofReal (f x) :=
    funext fun x => by simp [extPosPart, ofRealFun, hf_nn x]
  have hn : (fun x => extNegPart (ofRealFun f x)) = fun _ => 0 :=
    funext fun x => ext_finite (max_eq_right (by linarith [hf_nn x] : -f x ≤ 0))
  rw [hp, hn, nnIntegral_zero_eq μ, toReal_zero_rn, sub_zero]

lemma nnIntegral_add_measure_rn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ ν : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable M f) :
    TINT_DEF_00026_nnIntegral (addMeasure μ ν) f =
      TINT_DEF_00026_nnIntegral μ f + TINT_DEF_00026_nnIntegral ν f := by
  let s := TINT_THM_00028_dyadicApprox f hf
  have hs := TINT_THM_00028_simple_approximation f hf
  have hs_le : ∀ k x, (s k).toNNFun x ≤ (s (k + 1)).toNNFun x := fun k x => hs.2.1 k x
  have h1 := TINT_THM_00029_monotone_convergence (addMeasure μ ν)
    (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) hs_le
  have h2 := TINT_THM_00029_monotone_convergence μ
    (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) hs_le
  have h3 := TINT_THM_00029_monotone_convergence ν
    (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) hs_le
  have hsup : nnSeqSup (fun k => (s k).toNNFun) = f := funext fun x => hs.2.2.2.1 x
  rw [hsup] at h1 h2 h3
  rw [h1.2, h2.2, h3.2]
  have hsimp : ∀ k, TINT_DEF_00026_nnIntegral (addMeasure μ ν) (s k).toNNFun =
      TINT_DEF_00026_nnIntegral μ (s k).toNNFun + TINT_DEF_00026_nnIntegral ν (s k).toNNFun := by
    intro k
    rw [TINT_PRO_00032_consistent_simple (addMeasure μ ν) (s k),
        TINT_PRO_00032_consistent_simple μ (s k),
        TINT_PRO_00032_consistent_simple ν (s k)]
    unfold TINT_DEF_00025_simpleIntegral
    have : ∀ t : Finset ℝ,
        ∑ c ∈ t, ofReal c * (μ ((s k).fiber c) + ν ((s k).fiber c)) =
        (∑ c ∈ t, ofReal c * μ ((s k).fiber c)) + (∑ c ∈ t, ofReal c * ν ((s k).fiber c)) := by
      intro t; classical
      induction t using Finset.induction with
      | empty => simp [add_zero]
      | insert c t hc ih =>
        rw [Finset.sum_insert hc, Finset.sum_insert hc, Finset.sum_insert hc, ih, mul_add]; ring
    exact this (s k).canonicalValues
  simp_rw [hsimp]
  refine le_antisymm (nnSup_le fun _ h => by
    rcases h with ⟨k, rfl⟩
    exact add_le_add' (le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun) ⟨k, rfl⟩)
                      (le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral ν (s k).toNNFun) ⟨k, rfl⟩)) ?_
  have hmono_μ : ∀ j k, j ≤ k →
      TINT_DEF_00026_nnIntegral μ (s j).toNNFun ≤ TINT_DEF_00026_nnIntegral μ (s k).toNNFun := by
    intro j k hjk; induction hjk with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih ((TINT_PRO_00032_mono_homog_null μ _ _).1 (hs_le _))
  have hmono_ν : ∀ j k, j ≤ k →
      TINT_DEF_00026_nnIntegral ν (s j).toNNFun ≤ TINT_DEF_00026_nnIntegral ν (s k).toNNFun := by
    intro j k hjk; induction hjk with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih ((TINT_PRO_00032_mono_homog_null ν _ _).1 (hs_le _))
  let a := TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun)
  let b := TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral ν (s k).toNNFun)
  let c := TINT_PRO_00023_nnSup (Set.range fun k =>
      TINT_DEF_00026_nnIntegral μ (s k).toNNFun + TINT_DEF_00026_nnIntegral ν (s k).toNNFun)
  show a + b ≤ c
  cases ha : a with
  | posInf =>
    have hc_inf : c = posInf := by
      rcases lt_or_eq_of_le (le_posInf c) with hlt | heq
      · exfalso; obtain ⟨L, hL, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
        have : a ≤ finite L hL := nnSup_le fun _ h => by
          rcases h with ⟨k, rfl⟩
          calc TINT_DEF_00026_nnIntegral μ (s k).toNNFun
              ≤ TINT_DEF_00026_nnIntegral μ (s k).toNNFun + TINT_DEF_00026_nnIntegral ν (s k).toNNFun := nn_le_add_right_rn _ _
            _ ≤ c := le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun + TINT_DEF_00026_nnIntegral ν (s k).toNNFun) ⟨k, rfl⟩
            _ = finite L hL := hLeq
        rw [ha] at this; exact False.elim this
      · exact heq
    rw [hc_inf]; exact le_posInf _
  | finite ra hra =>
    cases hb : b with
    | posInf =>
      have hc_inf : c = posInf := by
        rcases lt_or_eq_of_le (le_posInf c) with hlt | heq
        · exfalso; obtain ⟨L, hL, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
          have : b ≤ finite L hL := nnSup_le fun _ h => by
            rcases h with ⟨k, rfl⟩
            calc TINT_DEF_00026_nnIntegral ν (s k).toNNFun
                ≤ TINT_DEF_00026_nnIntegral μ (s k).toNNFun + TINT_DEF_00026_nnIntegral ν (s k).toNNFun := nn_le_add_left_rn _ _
              _ ≤ c := le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun + TINT_DEF_00026_nnIntegral ν (s k).toNNFun) ⟨k, rfl⟩
              _ = finite L hL := hLeq
          rw [hb] at this; exact False.elim this
        · exact heq
      rw [hc_inf]; exact le_posInf _
    | finite rb hrb =>
      have hc_fin : c < posInf :=
        lt_of_le_of_lt (nnSup_le fun _ h => by
          rcases h with ⟨k, rfl⟩
          have h1 : TINT_DEF_00026_nnIntegral μ (s k).toNNFun ≤ a :=
            le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun) ⟨k, rfl⟩
          have h2 : TINT_DEF_00026_nnIntegral ν (s k).toNNFun ≤ b :=
            le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral ν (s k).toNNFun) ⟨k, rfl⟩
          rw [ha] at h1; rw [hb] at h2
          exact add_le_add' h1 h2)
          (finite_lt_posInf _ _)
      obtain ⟨rc, hrc, hceq⟩ := (lt_posInf_iff_exists_finite _).mp hc_fin
      rw [hceq, finite_add_finite]
      show ra + rb ≤ rc
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hpa : ∃ k, ra - ε / 2 ≤ (TINT_DEF_00026_nnIntegral μ (s k).toNNFun).toReal := by
        by_cases h0 : ra - ε / 2 ≤ 0
        · exact ⟨0, le_trans h0 (TINT_DEF_00015_NNExtReal.toReal_nonneg _)⟩
        · push Not at h0
          have hlt : finite (ra - ε / 2) (le_of_lt h0) < a := by rw [ha]; show ra - ε / 2 < ra; linarith
          obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_nnSup hlt
          have hfk : TINT_DEF_00026_nnIntegral μ (s k).toNNFun < posInf :=
            lt_of_le_of_lt (by rw [← ha]; exact le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun) ⟨k, rfl⟩) (finite_lt_posInf ra hra)
          obtain ⟨rv, _, hrv⟩ := (lt_posInf_iff_exists_finite _).mp hfk
          refine ⟨k, ?_⟩; dsimp only at hk; rw [hrv] at hk ⊢; exact le_of_lt hk
      have hpb : ∃ k, rb - ε / 2 ≤ (TINT_DEF_00026_nnIntegral ν (s k).toNNFun).toReal := by
        by_cases h0 : rb - ε / 2 ≤ 0
        · exact ⟨0, le_trans h0 (TINT_DEF_00015_NNExtReal.toReal_nonneg _)⟩
        · push Not at h0
          have hlt : finite (rb - ε / 2) (le_of_lt h0) < b := by rw [hb]; show rb - ε / 2 < rb; linarith
          obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_nnSup hlt
          have hfk : TINT_DEF_00026_nnIntegral ν (s k).toNNFun < posInf :=
            lt_of_le_of_lt (by rw [← hb]; exact le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral ν (s k).toNNFun) ⟨k, rfl⟩) (finite_lt_posInf rb hrb)
          obtain ⟨rv, _, hrv⟩ := (lt_posInf_iff_exists_finite _).mp hfk
          refine ⟨k, ?_⟩; dsimp only at hk; rw [hrv] at hk ⊢; exact le_of_lt hk
      obtain ⟨k1, hk1⟩ := hpa; obtain ⟨k2, hk2⟩ := hpb
      let k := max k1 k2
      have hle_μ := hmono_μ k1 k (le_max_left _ _)
      have hle_ν := hmono_ν k2 k (le_max_right _ _)
      have hf_μ : TINT_DEF_00026_nnIntegral μ (s k).toNNFun < posInf :=
        lt_of_le_of_lt (by rw [← ha]; exact le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun) ⟨k, rfl⟩) (finite_lt_posInf ra hra)
      have hf_ν : TINT_DEF_00026_nnIntegral ν (s k).toNNFun < posInf :=
        lt_of_le_of_lt (by rw [← hb]; exact le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral ν (s k).toNNFun) ⟨k, rfl⟩) (finite_lt_posInf rb hrb)
      have h1 : ra - ε / 2 ≤ (TINT_DEF_00026_nnIntegral μ (s k).toNNFun).toReal :=
        le_trans hk1 (toReal_le_toReal hf_μ hle_μ)
      have h2 : rb - ε / 2 ≤ (TINT_DEF_00026_nnIntegral ν (s k).toNNFun).toReal :=
        le_trans hk2 (toReal_le_toReal hf_ν hle_ν)
      have hsum_le : TINT_DEF_00026_nnIntegral μ (s k).toNNFun + TINT_DEF_00026_nnIntegral ν (s k).toNNFun ≤ finite rc hrc :=
        hceq ▸ le_nnSup (A := Set.range fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun + TINT_DEF_00026_nnIntegral ν (s k).toNNFun) ⟨k, rfl⟩
      obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp hf_μ
      obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp hf_ν
      rw [hr1] at hsum_le h1; rw [hr2] at hsum_le h2
      have h1' : ra - ε / 2 ≤ r1 := h1
      have h2' : rb - ε / 2 ≤ r2 := h2
      have h3' : r1 + r2 ≤ rc := hsum_le
      linarith

/-- Medida inducida por `g ≥ 0` medible: `E ↦ ∫_E g dμ`. -/
noncomputable def densityMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (g : X → TINT_DEF_00015_NNExtReal)
    (hg : TINT_DEF_00023_NNMeasurable M g) : TINT_DEF_00020_Measure M :=
  TINT_COR_00007_inducedMeasure μ hg

lemma densityMeasure_apply {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (g : X → TINT_DEF_00015_NNExtReal)
    (hg : TINT_DEF_00023_NNMeasurable M g) (E : Set X) :
    densityMeasure μ g hg E = TINT_DEF_00026_nnIntegralOn μ E g := rfl

/-- Restricción de una medida a un subconjunto medible `A ∈ ℳ` como medida en `(X, ℳ)`. -/
noncomputable def restrictMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (A : Set X) (hA : A ∈ M.sets) : TINT_DEF_00020_Measure M where
  toFun E := μ (E ∩ A)
  empty := by simp [μ.empty]
  iUnion_disjoint f hf hd := by
    rw [Set.iUnion_inter]
    exact μ.iUnion_disjoint (fun n => f n ∩ A) (fun n => M.inter_mem (hf n) hA)
      fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left

lemma nnIntegral_restrictMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A : Set X} (hA : A ∈ M.sets)
    {f : X → TINT_DEF_00015_NNExtReal} (hf : TINT_DEF_00023_NNMeasurable M f) :
    TINT_DEF_00026_nnIntegral (restrictMeasure μ A hA) f =
      TINT_DEF_00026_nnIntegralOn μ A f := by
  let s := TINT_THM_00028_dyadicApprox f hf
  have hs := TINT_THM_00028_simple_approximation f hf
  have hs_le : ∀ k x, (s k).toNNFun x ≤ (s (k + 1)).toNNFun x := fun k x => hs.2.1 k x
  have h1 := TINT_THM_00029_monotone_convergence (restrictMeasure μ A hA)
    (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) hs_le
  have h2 := TINT_THM_00029_monotone_convergence μ
    (fun k x => (s k).toNNFun x * TINT_DEF_00024_nnIndicator A x)
    (fun k => nnMeasurable_mul (s k).toNNFun_measurable (nnMeasurable_nnIndicator hA))
    (fun k x => mul_le_mul' (hs_le k x) (le_refl _))
  have hsup1 : nnSeqSup (fun k => (s k).toNNFun) = f := funext fun x => hs.2.2.2.1 x
  have hsup2 : nnSeqSup (fun k x => (s k).toNNFun x * TINT_DEF_00024_nnIndicator A x) =
      fun x => f x * TINT_DEF_00024_nnIndicator A x := by
    funext x; by_cases hx : x ∈ A
    · have : ∀ k, (s k).toNNFun x * TINT_DEF_00024_nnIndicator A x = (s k).toNNFun x :=
        fun k => by simp [TINT_DEF_00024_nnIndicator, hx]
      simp_rw [nnSeqSup, this]
      rw [show TINT_DEF_00024_nnIndicator A x = 1 by simp [TINT_DEF_00024_nnIndicator, hx], mul_one]
      exact hs.2.2.2.1 x
    · have : ∀ k, (s k).toNNFun x * TINT_DEF_00024_nnIndicator A x = 0 :=
        fun k => by simp [TINT_DEF_00024_nnIndicator, hx]
      simp_rw [nnSeqSup, this]
      rw [show TINT_DEF_00024_nnIndicator A x = 0 by simp [TINT_DEF_00024_nnIndicator, hx], mul_zero]
      exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; exact le_refl 0)) (zero_le _)
  rw [hsup1] at h1; rw [hsup2] at h2
  change TINT_DEF_00026_nnIntegral (restrictMeasure μ A hA) f =
    TINT_DEF_00026_nnIntegral μ (fun x => f x * TINT_DEF_00024_nnIndicator A x)
  rw [h1.2, h2.2]
  have hterm : ∀ k : ℕ,
      TINT_DEF_00026_nnIntegral (restrictMeasure μ A hA) (s k).toNNFun =
      TINT_DEF_00026_nnIntegral μ (fun x => (s k).toNNFun x * TINT_DEF_00024_nnIndicator A x) := fun k => by
    rw [TINT_PRO_00032_consistent_simple (restrictMeasure μ A hA) (s k)]
    have heq_r : ((s k).restrict hA).toNNFun =
        fun x => (s k).toNNFun x * TINT_DEF_00024_nnIndicator A x := by
      funext x
      have h1 : ((s k).restrict hA).toNNFun x = finite (s k x * TINT_DEF_00024_indicator A x)
          (mul_nonneg ((s k).nonneg x) (indicator_nonneg A x)) := rfl
      have h2 : (s k).toNNFun x = finite (s k x) ((s k).nonneg x) := rfl
      rw [h1, h2]
      by_cases hx : x ∈ A
      · have hi1 : TINT_DEF_00024_indicator A x = 1 := by simp [TINT_DEF_00024_indicator, hx]
        have hi2 : TINT_DEF_00024_nnIndicator A x = 1 := by simp [TINT_DEF_00024_nnIndicator, hx]
        rw [hi2, mul_one]; exact ext_finite (by rw [hi1, mul_one])
      · have hi1 : TINT_DEF_00024_indicator A x = 0 := by simp [TINT_DEF_00024_indicator, hx]
        have hi2 : TINT_DEF_00024_nnIndicator A x = 0 := by simp [TINT_DEF_00024_nnIndicator, hx]
        rw [hi2, mul_zero]; exact ext_finite (by rw [hi1, mul_zero])
    rw [← heq_r, TINT_PRO_00032_consistent_simple μ ((s k).restrict hA)]
    have := TINT_PRO_00031_simpleIntegralOn_eq μ hA (s k)
    unfold TINT_DEF_00025_simpleIntegralOn at this
    exact this.symm
  congr 1; ext y; simp only [Set.mem_range]; exact exists_congr fun k => by rw [hterm k]

/-- Disjuntificación estándar `D_0 := A_0`, `D_{n+1} := A_{n+1} \ ⋃_{j ≤ n} A_j`. -/
def disjointify {X : Type*} (A : ℕ → Set X) : ℕ → Set X
  | 0 => A 0
  | n + 1 => A (n + 1) \ ⋃ j ∈ Finset.range (n + 1), A j

lemma disjointify_subset {X : Type*} (A : ℕ → Set X) (n : ℕ) : disjointify A n ⊆ A n := by
  cases n with
  | zero => exact Set.Subset.rfl
  | succ n => exact Set.sdiff_subset

lemma disjointify_mem {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {A : ℕ → Set X}
    (hA : ∀ n, A n ∈ M.sets) (n : ℕ) : disjointify A n ∈ M.sets := by
  cases n with
  | zero => exact hA 0
  | succ n => exact M.sdiff_mem (hA (n + 1)) (M.biUnion_finset_mem _ _ fun j _ => hA j)

lemma disjointify_pairwise {X : Type*} (A : ℕ → Set X) :
    Pairwise (Disjoint on disjointify A) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · cases j with
    | zero => omega
    | succ j =>
      refine Set.disjoint_left.mpr fun x hxi hxj => hxj.2 ?_
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), disjointify_subset A i hxi⟩
  · cases i with
    | zero => omega
    | succ i =>
      refine Set.disjoint_left.mpr fun x hxi hxj => hxi.2 ?_
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), disjointify_subset A j hxj⟩

lemma iUnion_disjointify {X : Type*} (A : ℕ → Set X) : (⋃ n, disjointify A n) = ⋃ n, A n := by
  ext x; simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, disjointify_subset A n hn⟩
  · rintro ⟨n, hn⟩; classical
      let hex : ∃ m, x ∈ A m := ⟨n, hn⟩
      refine ⟨Nat.find hex, ?_⟩
      set k := Nat.find hex with hk_def
      have hk : x ∈ A k := Nat.find_spec hex
      by_cases hk0 : k = 0
      · rw [hk0] at hk ⊢; exact hk
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [hm] at hk ⊢
        refine ⟨hk, fun hmem => ?_⟩
        obtain ⟨j, hjr, hxj⟩ := Set.mem_iUnion₂.mp hmem
        have hjl : j < k := by rw [hm]; exact Finset.mem_range.mp hjr
        exact Nat.find_min hex hjl hxj

lemma measure_biUnion_range_lt_posInf {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (S : ℕ → Set X) (hS : ∀ n, S n ∈ M.sets)
    (hSf : ∀ n, μ (S n) < posInf) (n : ℕ) :
    μ (⋃ i ∈ Finset.range (n + 1), S i) < posInf := by
  induction n with
  | zero => simpa using hSf 0
  | succ n ih =>
    have hU : (⋃ i ∈ Finset.range (n + 2), S i) =
        (⋃ i ∈ Finset.range (n + 1), S i) ∪ S (n + 1) := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨i, hi, hxi⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · exact Or.inl ⟨i, hlt, hxi⟩
        · exact Or.inr (heq ▸ hxi)
      · rintro (⟨i, hi, hxi⟩ | hx)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
        · exact ⟨n + 1, Nat.lt_succ_self _, hx⟩
    rw [hU]
    exact lt_of_le_of_lt
      (measure_union_le_rn μ (M.biUnion_finset_mem _ _ fun i _ => hS i) (hS (n + 1)))
      (add_lt_posInf ih (hSf (n + 1)))

lemma common_sigmaFinite_partition {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ ν : TINT_DEF_00020_Measure M)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν) :
    ∃ Xn : ℕ → Set X, (∀ n, Xn n ∈ M.sets) ∧ Pairwise (Disjoint on Xn) ∧
      (⋃ n, Xn n) = Set.univ ∧ ∀ n, μ (Xn n) < posInf ∧ ν (Xn n) < posInf := by
  obtain ⟨A, hAm, hAU, hAf⟩ := hμ
  obtain ⟨B, hBm, hBU, hBf⟩ := hν
  let C : ℕ → Set X := fun n =>
    (⋃ i ∈ Finset.range (n + 1), A i) ∩ (⋃ j ∈ Finset.range (n + 1), B j)
  have hCm : ∀ n, C n ∈ M.sets := fun n =>
    M.inter_mem (M.biUnion_finset_mem _ _ fun i _ => hAm i)
                (M.biUnion_finset_mem _ _ fun j _ => hBm j)
  have hCf : ∀ n, μ (C n) < posInf ∧ ν (C n) < posInf := fun n =>
    ⟨lt_of_le_of_lt (measure_mono_rn μ (hCm n) (M.biUnion_finset_mem _ _ fun i _ => hAm i) Set.inter_subset_left)
        (measure_biUnion_range_lt_posInf μ A hAm hAf n),
     lt_of_le_of_lt (measure_mono_rn ν (hCm n) (M.biUnion_finset_mem _ _ fun j _ => hBm j) Set.inter_subset_right)
        (measure_biUnion_range_lt_posInf ν B hBm hBf n)⟩
  have hCU : (⋃ n, C n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, C, Set.mem_inter_iff]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hAU x)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hBU x)
    exact ⟨max i j,
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left i j)), hi⟩,
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right i j)), hj⟩⟩
  refine ⟨disjointify C, disjointify_mem hCm, disjointify_pairwise C,
    by rw [iUnion_disjointify, hCU], fun n =>
      ⟨lt_of_le_of_lt (measure_mono_rn μ (disjointify_mem hCm n) (hCm n) (disjointify_subset C n)) (hCf n).1,
       lt_of_le_of_lt (measure_mono_rn ν (disjointify_mem hCm n) (hCm n) (disjointify_subset C n)) (hCf n).2⟩⟩

lemma borelR_subset_lebesgue1D_rn :
    TINT_DEF_00019_borelSigmaR.sets ⊆ TINT_DEF_00022_lebesgueSigma1D.sets :=
  borelR_subset_lebesgue1D

lemma lebesgue1D_Icc_eq_rn {a b : ℝ} (hab : a ≤ b) :
    TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) = ofReal (b - a) :=
  (lebesgueMeasure1D_Icc hab).2

/-- Construye la medida con signo `p - n` cuando `n` es finita. -/
noncomputable def signedOfPosFin {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (p n : TINT_DEF_00020_Measure M) (hn : TINT_DEF_00020_IsFinite n) :
    TINT_DEF_00047_SignedMeasure M where
  toFun E := match p E with
    | posInf => .posInf
    | finite rp _ => .finite (rp - (n E).toReal)
  no_negInf E _ h := by cases hp : p E <;> rw [hp] at h <;> cases h
  empty := by simp [p.empty, n.empty, zero_def]
  sigma_add E hE hd := by
    have hp_ser := p.iUnion_disjoint E hE hd
    have hn_ser := n.iUnion_disjoint E hE hd
    have hfin_nk : ∀ k, n (E k) < posInf := fun k =>
      lt_of_le_of_lt (measure_le_univ_rn n (hE k)) hn
    have hfin_nU : n (⋃ k, E k) < posInf :=
      lt_of_le_of_lt (measure_le_univ_rn n (M.iUnion_mem E hE)) hn
    have hnsum : HasSum (fun k => (n (E k)).toReal) (n (⋃ k, E k)).toReal := by
      have hfeq : (fun k => n (E k)) =
          fun k => finite (n (E k)).toReal (TINT_DEF_00015_NNExtReal.toReal_nonneg _) :=
        funext fun k => by obtain ⟨r, _, hre⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_nk k); simp [hre]
      have hsm : Summable (fun k => (n (E k)).toReal) :=
        summable_of_sum_range_le (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _)
          (c := (n (⋃ k, E k)).toReal) fun N => by
          cases N with
          | zero => simp [TINT_DEF_00015_NNExtReal.toReal_nonneg]
          | succ N =>
            have hle := TINT_DEF_00016_partialSum_le_extSeries (fun k => n (E k)) N
            rw [← hn_ser, hfeq, partialSum_fin_eq (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) N] at hle
            exact toReal_le_toReal hfin_nU hle
      have heq_s : ∑' k, (n (E k)).toReal = (n (⋃ k, E k)).toReal := by
        rw [hn_ser, hfeq, extSeries_hasSum_nn (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) hsm.hasSum]
        rfl
      rw [← heq_s]; exact hsm.hasSum
    constructor
    · intro r hr
      cases hpU : p (⋃ k, E k) with
      | posInf => simp [hpU] at hr
      | finite rp hrp =>
        simp [hpU] at hr
        have hfin_pk : ∀ k, p (E k) < posInf := fun k =>
          lt_of_le_of_lt (measure_mono_rn p (hE k) (M.iUnion_mem E hE) (Set.subset_iUnion E k))
            (by rw [hpU]; exact finite_lt_posInf rp hrp)
        have hfeq : (fun k => p (E k)) =
            fun k => finite (p (E k)).toReal (TINT_DEF_00015_NNExtReal.toReal_nonneg _) :=
          funext fun k => by obtain ⟨rk, _, hre⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_pk k); simp [hre]
        have hsm : Summable (fun k => (p (E k)).toReal) :=
          summable_of_sum_range_le (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) (c := rp) fun N => by
            cases N with
            | zero => simp; exact hrp
            | succ N =>
              have hle := TINT_DEF_00016_partialSum_le_extSeries (fun k => p (E k)) N
              rw [← hp_ser, hfeq, partialSum_fin_eq (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) N, hpU] at hle
              exact hle
        have hpsum : HasSum (fun k => (p (E k)).toReal) rp := by
          have := hp_ser
          rw [hpU, hfeq, extSeries_hasSum_nn (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) hsm.hasSum] at this
          have heq_s : ∑' k, (p (E k)).toReal = rp := (congrArg TINT_DEF_00015_NNExtReal.toReal this).symm
          rw [← heq_s]; exact hsm.hasSum
        refine ⟨fun k => (p (E k)).toReal - (n (E k)).toReal,
          fun k => by obtain ⟨rk, _, hre⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_pk k); simp [hre],
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
            (fun k => by
              have := abs_sub (p (E k)).toReal (n (E k)).toReal
              rwa [abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _),
                   abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _)] at this)
            (hsm.add hnsum.summable),
          hr ▸ hpsum.sub hnsum⟩
    · intro hinf
      cases hpU : p (⋃ k, E k) with
      | finite _ _ => simp [hpU] at hinf
      | posInf =>
        by_cases hex : ∃ k, p (E k) = posInf
        · obtain ⟨k0, hk0⟩ := hex; exact Or.inl ⟨k0, by simp [hk0]⟩
        · push Not at hex
          have hfin_pk : ∀ k, p (E k) < posInf := fun k => ne_posInf_iff_lt_posInf.mp (hex k)
          have hfeq : (fun k => p (E k)) =
              fun k => finite (p (E k)).toReal (TINT_DEF_00015_NNExtReal.toReal_nonneg _) :=
            funext fun k => by obtain ⟨rk, _, hre⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_pk k); simp [hre]
          have hns_p : ¬ Summable (fun k => (p (E k)).toReal) := fun hs => by
            rw [hpU, hfeq, extSeries_hasSum_nn (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) hs.hasSum] at hp_ser
            cases hp_ser
          refine Or.inr ⟨fun k => (p (E k)).toReal - (n (E k)).toReal,
            fun k => by obtain ⟨rk, _, hre⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_pk k); simp [hre],
            Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
              (fun k => max_le (by linarith [TINT_DEF_00015_NNExtReal.toReal_nonneg (p (E k))])
                (TINT_DEF_00015_NNExtReal.toReal_nonneg (n (E k))))
              hnsum.summable,
            fun hsm => hns_p (Summable.of_nonneg_of_le
              (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _)
              (fun k => by linarith [le_max_left ((p (E k)).toReal - (n (E k)).toReal) 0])
              (hsm.add hnsum.summable))⟩

/-! ### `TINT-DEF-00049` (§11.4.1): Continuidad absoluta y derivada de Radon–Nikodym -/

/-- `TINT-DEF-00049` (Parte 1a): Continuidad absoluta `ν ≪ μ` entre medidas positivas. -/
def TINT_DEF_00049_AbsCont {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν μ : TINT_DEF_00020_Measure M) : Prop :=
  ∀ E ∈ M.sets, μ E = 0 → ν E = 0

/-- `TINT-DEF-00049` (Parte 1b): Continuidad absoluta `ν ≪ μ` de una medida con signo respecto de `μ`. -/
def TINT_DEF_00049_AbsContSigned {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (μ : TINT_DEF_00020_Measure M) : Prop :=
  ∀ E ∈ M.sets, μ E = 0 → ν E = .finite 0

/-- `TINT-DEF-00049` (Parte 2a): Derivada de Radon–Nikodym `f = dν/dμ` para medidas positivas. -/
def TINT_DEF_00049_IsRNDerivPos {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν μ : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_NNExtReal) : Prop :=
  TINT_DEF_00023_NNMeasurable M f ∧ ∀ E ∈ M.sets, ν E = TINT_DEF_00026_nnIntegralOn μ E f

/-- `TINT-DEF-00049` (Parte 2b): Derivada de Radon–Nikodym `f = dν/dμ` para medidas con signo
con `∫ f⁻ dμ < +∞`. -/
def TINT_DEF_00049_IsRNDerivSigned {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (μ : TINT_DEF_00020_Measure M)
    (f : X → TINT_DEF_00015_ExtReal) : Prop :=
  TINT_DEF_00023_ExtMeasurable M f ∧
    TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x)) < posInf ∧
    ∀ E ∈ M.sets,
      (TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f x)) = posInf ∧ ν E = .posInf) ∨
      (∃ (rp rn : ℝ) (hrp : 0 ≤ rp) (hrn : 0 ≤ rn),
        TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f x)) = finite rp hrp ∧
        TINT_DEF_00026_nnIntegralOn μ E (fun x => extNegPart (f x)) = finite rn hrn ∧
        ν E = .finite (rp - rn))

/-! ### `TINT-PRO-00055` (§11.4.2): Equivalencias, caracterización `ε`–`δ` e intersección trivial -/

/-- `TINT-PRO-00055`: Equivalencias `ν ≪ μ ↔ ν⁺, ν⁻ ≪ μ ↔ |ν| ≪ μ`, caracterización `ε`–`δ`
cuando `ν` es finita e intersección trivial `ν ≪ μ ∧ ν ⊥ μ ⇒ ν = 0`. -/
theorem TINT_PRO_00055_absCont_eps_delta {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (μ : TINT_DEF_00020_Measure M) :
    ((TINT_DEF_00049_AbsContSigned ν μ ↔
        TINT_DEF_00049_AbsCont (TINT_DEF_00048_posVarMeasure ν) μ ∧
        TINT_DEF_00049_AbsCont (TINT_DEF_00048_negVarMeasure ν) μ) ∧
     (TINT_DEF_00049_AbsContSigned ν μ ↔
        TINT_DEF_00049_AbsCont (TINT_DEF_00048_totalVarMeasure ν) μ)) ∧
    (TINT_DEF_00047_IsFiniteSigned ν →
      (TINT_DEF_00049_AbsContSigned ν μ ↔
        ∀ ε > 0, ∃ δ > 0, ∀ E ∈ M.sets, μ E < ofReal δ →
          TINT_DEF_00048_totalVarMeasure ν E < ofReal ε)) ∧
    (TINT_DEF_00049_AbsContSigned ν μ → TINT_DEF_00048_MutuallySingularSignedPos ν μ →
      ∀ E ∈ M.sets, ν E = .finite 0) := by
  have hj := TINT_THM_00060_jordan_decomposition ν
  have heq1 : TINT_DEF_00049_AbsContSigned ν μ ↔
      TINT_DEF_00049_AbsCont (TINT_DEF_00048_posVarMeasure ν) μ ∧
      TINT_DEF_00049_AbsCont (TINT_DEF_00048_negVarMeasure ν) μ := by
    constructor
    · intro hac
      obtain ⟨P, N, hPN⟩ := (TINT_THM_00059_hahn_decomposition ν).1
      have hind := hj.1 P N hPN
      refine ⟨fun E hE hμ0 => ?_, fun E hE hμ0 => ?_⟩
      · have hEP := M.inter_mem hE hPN.1.1
        have hμEP : μ (E ∩ P) = 0 :=
          le_antisymm (le_trans (measure_mono_rn μ hEP hE Set.inter_subset_left) (le_of_eq hμ0)) (zero_le _)
        rw [← hind.1]; classical
        change (if E ∈ M.sets then toNN_of_nonneg (ν (E ∩ P)) else 0) = 0
        rw [if_pos hE, hac (E ∩ P) hEP hμEP]; exact ofReal_zero_rn
      · have hEN := M.inter_mem hE hPN.2.1.1
        have hμEN : μ (E ∩ N) = 0 :=
          le_antisymm (le_trans (measure_mono_rn μ hEN hE Set.inter_subset_left) (le_of_eq hμ0)) (zero_le _)
        rw [← hind.2.1]; classical
        change (if E ∈ M.sets then toNN_of_nonneg (-ν (E ∩ N)) else 0) = 0
        rw [if_pos hE, hac (E ∩ N) hEN hμEN, ext_neg_finite_zero]; exact ofReal_zero_rn
    · rintro ⟨hp, hn⟩ E hE hμ0
      rcases hj.2.2.1 E hE with ⟨hpi, _⟩ | ⟨p, n, _, _, hpe, hne, hv⟩
      · rw [hp E hE hμ0] at hpi; cases hpi
      · have ep : p = 0 := by
          have := congrArg TINT_DEF_00015_NNExtReal.toReal (hpe.symm.trans (hp E hE hμ0))
          rw [toReal_zero_rn] at this; exact this
        have en : n = 0 := by
          have := congrArg TINT_DEF_00015_NNExtReal.toReal (hne.symm.trans (hn E hE hμ0))
          rw [toReal_zero_rn] at this; exact this
        rw [hv, ep, en, sub_self]
  have heq2 : TINT_DEF_00049_AbsContSigned ν μ ↔
      TINT_DEF_00049_AbsCont (TINT_DEF_00048_totalVarMeasure ν) μ := by
    rw [heq1]
    constructor
    · rintro ⟨hp, hn⟩ E hE hμ0
      change TINT_DEF_00048_posVarMeasure ν E + TINT_DEF_00048_negVarMeasure ν E = 0
      rw [hp E hE hμ0, hn E hE hμ0, add_zero]
    · intro ht
      refine ⟨fun E hE hμ0 => le_antisymm
        (le_trans (nn_le_add_right_rn _ _) (le_of_eq (ht E hE hμ0))) (zero_le _),
        fun E hE hμ0 => le_antisymm
        (le_trans (nn_le_add_left_rn _ _) (le_of_eq (ht E hE hμ0))) (zero_le _)⟩
  have heps : TINT_DEF_00047_IsFiniteSigned ν →
      (TINT_DEF_00049_AbsContSigned ν μ ↔
        ∀ ε > 0, ∃ δ > 0, ∀ E ∈ M.sets, μ E < ofReal δ →
          TINT_DEF_00048_totalVarMeasure ν E < ofReal ε) := by
    intro hfin
    rw [heq2]
    constructor
    · intro hac
      by_contra hnot; push Not at hnot
      obtain ⟨ε₀, hε₀, hbad⟩ := hnot
      choose E hE_mem hE_μ hE_tv using fun k : ℕ => hbad ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
      let B : ℕ → Set X := fun n => ⋃ k : ℕ, E (n + k)
      have hB_mem : ∀ n, B n ∈ M.sets := fun n => M.iUnion_mem _ fun k => hE_mem (n + k)
      have hB_anti : Antitone B := antitone_nat_of_succ_le fun n x hx => by
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨k + 1, by rwa [show n + (k + 1) = n + 1 + k by omega]⟩
      let A : Set X := ⋂ n : ℕ, B n
      have hA_mem : A ∈ M.sets := M.iInter_mem B hB_mem
      have hμA : μ A = 0 := by
        have hle_pow : ∀ n : ℕ, μ A ≤ ofReal ((1 / 2 : ℝ) ^ n) := fun n => by
          have h1 := measure_mono_rn μ hA_mem (hB_mem n) (Set.iInter_subset B n)
          have h2 := TINT_PRO_00026_countable_subadditivity μ (fun k => E (n + k)) (fun k => hE_mem (n + k))
          have h3 : TINT_DEF_00016_extSeries (fun k => μ (E (n + k))) ≤
              TINT_DEF_00016_extSeries (fun k => finite ((1 / 2 : ℝ) ^ (n + k + 1)) (by positivity)) :=
            TINT_THM_00022_mono fun k => by
              have := le_of_lt (hE_μ (n + k)); rwa [ofReal_of_nonneg (by positivity)] at this
          have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (n + k + 1)) ((1 / 2 : ℝ) ^ n) := by
            have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ (n + 1))
            have hval : (1 / 2 : ℝ) ^ (n + 1) * (1 - 1 / 2)⁻¹ = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
            rw [hval] at hg
            exact hg.congr_fun fun k => by rw [show n + k + 1 = n + 1 + k by omega, pow_add]
          have h4 := extSeries_hasSum_nn (fun k => by positivity) hgeom
          rw [← ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)] at h4
          exact le_trans h1 (le_trans h2 (h4 ▸ h3))
        rcases lt_or_eq_of_le (le_posInf (μ A)) with hlt | hinf
        · obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
          rw [hreq]
          have hle_r : ∀ n : ℕ, r ≤ (1 / 2 : ℝ) ^ n := fun n => by
            have := hle_pow n; rw [hreq, ofReal_of_nonneg (by positivity)] at this; exact this
          have hr0 : r ≤ 0 := ge_of_tendsto
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
            (Eventually.of_forall hle_r)
          exact ext_finite (le_antisymm hr0 hr)
        · have := hle_pow 0; rw [hinf, pow_zero, ofReal_one_rn] at this
          exact False.elim this
      have htvA_ge : ofReal ε₀ ≤ TINT_DEF_00048_totalVarMeasure ν A := by
        have htv_fin : TINT_DEF_00048_totalVarMeasure ν (B 0) < posInf :=
          lt_of_le_of_lt (measure_le_univ_rn _ (hB_mem 0)) (hj.2.2.2.2.1.mp hfin)
        rw [show A = ⋂ n, B n from rfl,
            TINT_PRO_00026_continuity_from_above (TINT_DEF_00048_totalVarMeasure ν) B hB_mem hB_anti htv_fin]
        refine le_nnInf ?_; rintro _ ⟨n, rfl⟩
        exact le_trans (hE_tv n) (measure_mono_rn _ (hE_mem n) (hB_mem n)
          fun x hx => Set.mem_iUnion.mpr ⟨0, by simpa using hx⟩)
      rw [hac A hA_mem hμA, ofReal_of_nonneg (le_of_lt hε₀)] at htvA_ge
      linarith [show ε₀ ≤ 0 from htvA_ge]
    · intro h E hE hμ0
      refine le_antisymm ?_ (zero_le _)
      rcases lt_or_eq_of_le (le_posInf (TINT_DEF_00048_totalVarMeasure ν E)) with hlt | hinf
      · obtain ⟨r, _, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
        rw [hreq]; show r ≤ 0
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨δ, hδ, hδp⟩ := h ε hε
        have hlt_ε := hδp E hE (by rw [hμ0, ofReal_of_nonneg (le_of_lt hδ)]; exact hδ)
        rw [hreq, ofReal_of_nonneg (le_of_lt hε)] at hlt_ε
        linarith [show r < ε from hlt_ε]
      · obtain ⟨δ, hδ, hδp⟩ := h 1 zero_lt_one
        have hlt1 := hδp E hE (by rw [hμ0, ofReal_of_nonneg (le_of_lt hδ)]; exact hδ)
        rw [hinf, ofReal_one_rn] at hlt1; exact False.elim hlt1
  have htriv : TINT_DEF_00049_AbsContSigned ν μ → TINT_DEF_00048_MutuallySingularSignedPos ν μ →
      ∀ E ∈ M.sets, ν E = .finite 0 := by
    intro hac ⟨A, B, hA, hB, hAB, hU, htvB, hμA⟩ E hE
    have htvA : TINT_DEF_00048_totalVarMeasure ν A = 0 := (heq2.mp hac) A hA hμA
    have htvX : TINT_DEF_00048_totalVarMeasure ν Set.univ = 0 := by
      rw [← hU, TINT_PRO_00026_union_disjoint _ hA hB hAB, htvA, htvB, add_zero]
    have htvE : TINT_DEF_00048_totalVarMeasure ν E = 0 :=
      le_antisymm (le_trans (measure_le_univ_rn _ hE) (le_of_eq htvX)) (zero_le _)
    rcases hj.2.2.1 E hE with ⟨hpi, _⟩ | ⟨p, n, hp0, hn0, hpe, hne, hv⟩
    · have : TINT_DEF_00048_totalVarMeasure ν E = posInf := by
        change TINT_DEF_00048_posVarMeasure ν E + TINT_DEF_00048_negVarMeasure ν E = posInf
        rw [hpi, posInf_add]
      rw [htvE] at this; cases this
    · have hsum0 : p + n = 0 := by
        change TINT_DEF_00048_posVarMeasure ν E + TINT_DEF_00048_negVarMeasure ν E = 0 at htvE
        rw [hpe, hne] at htvE
        have := congrArg TINT_DEF_00015_NNExtReal.toReal htvE
        rw [toReal_zero_rn] at this; exact this
      rw [hv]; congr 1; linarith
  exact ⟨⟨heq1, heq2⟩, heps, htriv⟩

/-! ### `TINT-THM-00061` (§11.4.3): Lebesgue–Radon–Nikodym finito (unicidad + von Neumann + variacional) -/

/-- `TINT-THM-00061` (Unicidad): Unicidad de la descomposición de Lebesgue `ν = ν_a + ν_s`
y unicidad `μ`-c.t.p. de la derivada de Radon–Nikodym `f`. -/
theorem TINT_THM_00061_lebesgue_radon_nikodym_unique {X : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} (μ ν : TINT_DEF_00020_Measure M)
    (hμ : TINT_DEF_00020_IsFinite μ) (hν : TINT_DEF_00020_IsFinite ν)
    {νa νs νa' νs' : TINT_DEF_00020_Measure M}
    (ha_ac : TINT_DEF_00049_AbsCont νa μ) (hs_sing : TINT_DEF_00048_MutuallySingular νs μ)
    (ha'_ac : TINT_DEF_00049_AbsCont νa' μ) (hs'_sing : TINT_DEF_00048_MutuallySingular νs' μ)
    (heq : ∀ E ∈ M.sets, νa E + νs E = ν E)
    (heq' : ∀ E ∈ M.sets, νa' E + νs' E = ν E) :
    (∀ E ∈ M.sets, νa E = νa' E ∧ νs E = νs' E) ∧
    (∀ {f f' : X → TINT_DEF_00015_NNExtReal},
      TINT_DEF_00049_IsRNDerivPos νa μ f →
      TINT_DEF_00049_IsRNDerivPos νa' μ f' →
      TINT_DEF_00027_AlmostEverywhere μ (fun x => f x = f' x)) := by
  have hdec : ∀ E ∈ M.sets, νa E = νa' E ∧ νs E = νs' E := by
    obtain ⟨A1, B1, hA1, hB1, hAB1, hU1, hs1B, hμA1⟩ := hs_sing
    obtain ⟨A2, B2, hA2, hB2, hAB2, hU2, hs2B, hμA2⟩ := hs'_sing
    let A := A1 ∪ A2; let B := B1 ∩ B2
    have hAm : A ∈ M.sets := M.union_mem hA1 hA2
    have hBm : B ∈ M.sets := M.inter_mem hB1 hB2
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB =>
      hxA.elim (fun h1 => Set.disjoint_left.mp hAB1 h1 hxB.1)
               (fun h2 => Set.disjoint_left.mp hAB2 h2 hxB.2)
    have hU : A ∪ B = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true, A, B]
      rcases Set.eq_univ_iff_forall.mp hU1 x with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases Set.eq_univ_iff_forall.mp hU2 x with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    have hμA0 : μ A = 0 := by
      have h := measure_union_le_rn μ hA1 hA2; rw [hμA1, hμA2, add_zero] at h
      exact le_antisymm h (zero_le _)
    have hs1B0 : νs B = 0 :=
      le_antisymm (le_trans (measure_mono_rn νs hBm hB1 Set.inter_subset_left) (le_of_eq hs1B)) (zero_le _)
    have hs2B0 : νs' B = 0 :=
      le_antisymm (le_trans (measure_mono_rn νs' hBm hB2 Set.inter_subset_right) (le_of_eq hs2B)) (zero_le _)
    intro E hE
    have hEA := M.inter_mem hE hAm; have hEB := M.inter_mem hE hBm
    have hμEA : μ (E ∩ A) = 0 :=
      le_antisymm (le_trans (measure_mono_rn μ hEA hAm Set.inter_subset_right) (le_of_eq hμA0)) (zero_le _)
    have hs1EB : νs (E ∩ B) = 0 :=
      le_antisymm (le_trans (measure_mono_rn νs hEB hBm Set.inter_subset_right) (le_of_eq hs1B0)) (zero_le _)
    have hs2EB : νs' (E ∩ B) = 0 :=
      le_antisymm (le_trans (measure_mono_rn νs' hEB hBm Set.inter_subset_right) (le_of_eq hs2B0)) (zero_le _)
    have hsplit : E = (E ∩ A) ∪ (E ∩ B) := by rw [← Set.inter_union_distrib_left, hU, Set.inter_univ]
    have hdAB : Disjoint (E ∩ A) (E ∩ B) := hAB.mono Set.inter_subset_right Set.inter_subset_right
    constructor
    · rw [hsplit, TINT_PRO_00026_union_disjoint νa hEA hEB hdAB,
          TINT_PRO_00026_union_disjoint νa' hEA hEB hdAB, ha_ac _ hEA hμEA, ha'_ac _ hEA hμEA]
      have h1 := heq _ hEB; have h2 := heq' _ hEB
      rw [hs1EB, add_zero] at h1; rw [hs2EB, add_zero] at h2
      rw [h1, h2]
    · rw [hsplit, TINT_PRO_00026_union_disjoint νs hEA hEB hdAB,
          TINT_PRO_00026_union_disjoint νs' hEA hEB hdAB, hs1EB, hs2EB]
      have h1 := heq _ hEA; have h2 := heq' _ hEA
      rw [ha_ac _ hEA hμEA, zero_add] at h1; rw [ha'_ac _ hEA hμEA, zero_add] at h2
      rw [h1, h2]
  refine ⟨hdec, fun {f f'} hf hf' => ?_⟩
  have hfin_a : TINT_DEF_00026_nnIntegral μ f < posInf := by
    rw [← nnIntegralOn_univ μ f, ← hf.2 Set.univ M.univ_mem]
    exact lt_of_le_of_lt (by rw [← heq Set.univ M.univ_mem]; exact nn_le_add_right_rn _ _) hν
  have hlt_zero : ∀ {a b : X → TINT_DEF_00015_NNExtReal},
      TINT_DEF_00023_NNMeasurable M a → TINT_DEF_00023_NNMeasurable M b →
      TINT_DEF_00026_nnIntegral μ a < posInf →
      (∀ E ∈ M.sets, TINT_DEF_00026_nnIntegralOn μ E a = TINT_DEF_00026_nnIntegralOn μ E b) →
      μ { x | a x < b x } = 0 := by
    intro a b ha hb hfa heqab
    let En : ℕ → Set X := fun n => { x | a x + ofReal (1 / ((n : ℝ) + 1)) ≤ b x ∧ a x < posInf }
    have hEn_m : ∀ n, En n ∈ M.sets := fun n => by
      refine M.inter_mem ?_ (nnMeasurable_lt_set_rn ha (nnMeasurable_const_rn M posInf))
      exact nnMeasurable_le_set_rn (nnMeasurable_add ha (nnMeasurable_const_rn M (ofReal (1 / ((n : ℝ) + 1))))) hb
    have hEn_0 : ∀ n, μ (En n) = 0 := fun n => by
      have hle_pt : ∀ x, a x * TINT_DEF_00024_nnIndicator (En n) x +
          ofReal (1 / ((n : ℝ) + 1)) * TINT_DEF_00024_nnIndicator (En n) x ≤
          b x * TINT_DEF_00024_nnIndicator (En n) x := fun x => by
        by_cases hx : x ∈ En n
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]; exact hx.1
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, add_zero, le_rfl]
      have hI := (TINT_PRO_00032_mono_homog_null μ _ _).1 hle_pt
      have hadd := (TINT_COR_00007_add_and_linear μ
            (nnMeasurable_mul ha (nnMeasurable_nnIndicator (hEn_m n)))
            (nnMeasurable_mul (nnMeasurable_const_rn M (ofReal (1 / ((n : ℝ) + 1)))) (nnMeasurable_nnIndicator (hEn_m n)))).1
      rw [hadd] at hI
      rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator (En n))
            (TINT_DEF_00024_nnIndicator (En n))).2.2.1 (1 / ((n : ℝ) + 1)) (by positivity)] at hI
      rw [nnIntegral_indicator_eq μ (hEn_m n)] at hI
      change TINT_DEF_00026_nnIntegralOn μ (En n) a + ofReal (1 / ((n : ℝ) + 1)) * μ (En n) ≤
        TINT_DEF_00026_nnIntegralOn μ (En n) b at hI
      rw [← heqab (En n) (hEn_m n)] at hI
      have hfa_n : TINT_DEF_00026_nnIntegralOn μ (En n) a < posInf :=
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ a a).2.1 (En n) Set.univ (Set.subset_univ _))
          (by rwa [nnIntegralOn_univ])
      have hfμ_n : μ (En n) < posInf := lt_of_le_of_lt (measure_le_univ_rn μ (hEn_m n)) hμ
      obtain ⟨ra, _, hra_e⟩ := (lt_posInf_iff_exists_finite _).mp hfa_n
      obtain ⟨rμ, hrμ, hrμ_e⟩ := (lt_posInf_iff_exists_finite _).mp hfμ_n
      rw [hra_e, hrμ_e, ofReal_of_nonneg (by positivity)] at hI
      have hr : ra + (1 / ((n : ℝ) + 1)) * rμ ≤ ra := hI
      have hrμ0 : rμ = 0 := by nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      rw [hrμ_e]; exact ext_finite hrμ0
    have hsub : { x | a x < b x } ⊆ ⋃ n, En n := fun x hx => by
      change a x < b x at hx
      cases hax : a x with
      | posInf => rw [hax] at hx; exact False.elim (not_lt_of_ge (le_posInf _) hx)
      | finite r hr =>
        cases hbx : b x with
        | posInf =>
          refine Set.mem_iUnion.mpr ⟨0, ?_, by rw [hax]; exact finite_lt_posInf r hr⟩
          rw [hax, hbx]; exact le_posInf _
        | finite s _ =>
          rw [hax, hbx] at hx
          have hrs : r < s := hx
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (s - r))
          refine Set.mem_iUnion.mpr ⟨n, ?_, by rw [hax]; exact finite_lt_posInf r hr⟩
          rw [hax, hbx, ofReal_of_nonneg (by positivity)]
          show r + 1 / ((n : ℝ) + 1) ≤ s
          have : 1 / ((n : ℝ) + 1) < s - r := by
            rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by linarith : 0 < s - r)).mp hn]
          linarith
    exact le_antisymm (le_trans (measure_mono_rn μ (nnMeasurable_lt_set_rn ha hb) (M.iUnion_mem En hEn_m) hsub)
      (le_of_eq (measure_null_iUnion_rn μ En hEn_m hEn_0))) (zero_le _)
  have heq_int : ∀ E ∈ M.sets, TINT_DEF_00026_nnIntegralOn μ E f = TINT_DEF_00026_nnIntegralOn μ E f' :=
    fun E hE => by rw [← hf.2 E hE, ← hf'.2 E hE, (hdec E hE).1]
  have hfin_a' : TINT_DEF_00026_nnIntegral μ f' < posInf := by
    rw [← nnIntegralOn_univ μ f', ← heq_int Set.univ M.univ_mem, nnIntegralOn_univ]; exact hfin_a
  have h1 := hlt_zero hf.1 hf'.1 hfin_a heq_int
  have h2 := hlt_zero hf'.1 hf.1 hfin_a' fun E hE => (heq_int E hE).symm
  refine ⟨{ x | f x ≠ f' x }, nnMeasurable_ne_set_rn hf.1 hf'.1, ?_, fun x hx => by by_contra hne; exact hx hne⟩
  have hU : { x | f x ≠ f' x } = { x | f x < f' x } ∪ { x | f' x < f x } := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union]
    exact ⟨lt_or_gt_of_ne, fun h => h.elim ne_of_lt ne_of_gt⟩
  rw [hU]
  have hle := measure_union_le_rn μ (nnMeasurable_lt_set_rn hf.1 hf'.1) (nnMeasurable_lt_set_rn hf'.1 hf.1)
  rw [h1, h2, add_zero] at hle
  exact le_antisymm hle (zero_le _)

/-- `TINT-THM-00061` (Demostración 1 — John von Neumann, 1940): vía el espacio de Hilbert
`L²(μ + ν)` y el teorema de representación de Riesz–Fréchet (Cap. 8). -/
theorem TINT_THM_00061_lebesgue_radon_nikodym_vonNeumann {X : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} (μ ν : TINT_DEF_00020_Measure M)
    (hμ : TINT_DEF_00020_IsFinite μ) (hν : TINT_DEF_00020_IsFinite ν) :
    ∃ (νa νs : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_NNExtReal),
      TINT_DEF_00020_IsFinite νa ∧
      TINT_DEF_00020_IsFinite νs ∧
      (∀ E ∈ M.sets, νa E + νs E = ν E) ∧
      TINT_DEF_00049_AbsCont νa μ ∧
      TINT_DEF_00048_MutuallySingular νs μ ∧
      TINT_DEF_00049_IsRNDerivPos νa μ f ∧
      TINT_DEF_00026_nnIntegral μ f < posInf := by
  let ρ : TINT_DEF_00020_Measure M := addMeasure μ ν
  have hρ_fin : TINT_DEF_00020_IsFinite ρ := add_lt_posInf hμ hν
  let e2 : TINT_DEF_00034_Exponent := .fin 2 (by norm_num)
  let H := TINT_PRO_00038_l2Quot_innerProductSpace ρ
  let N := innerToNormedSpace H
  have hν_le_ρ : ∀ E ∈ M.sets, ν E ≤ ρ E := fun E _ => nn_le_add_left_rn (μ E) (ν E)
  have hμ_le_ρ : ∀ E ∈ M.sets, μ E ≤ ρ E := fun E _ => nn_le_add_right_rn (μ E) (ν E)
  have hρ_to_ν : ∀ {P : X → Prop},
      TINT_DEF_00027_AlmostEverywhere ρ P → TINT_DEF_00027_AlmostEverywhere ν P :=
    fun ⟨Z, hZ, hρZ, hPZ⟩ => ⟨Z, hZ, le_antisymm (le_trans (hν_le_ρ Z hZ) (le_of_eq hρZ)) (zero_le _), hPZ⟩
  have h1_in : TINT_DEF_00034_InLp ρ e2 (ofRealFun fun _ : X => (1 : ℝ)) := by
    refine ⟨extMeasurable_const M (.finite 1), ?_⟩
    have h1e : ∀ x : X, TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun _ : X => (1 : ℝ)) x)) 2 (by norm_num) = 1 :=
      fun x => by
        rw [show extAbs (ofRealFun (fun _ : X => (1 : ℝ)) x) = 1 by
          rw [ofRealFun, extAbs_fin, abs_one, ofReal_one_rn]]
        exact ext_finite (rpow_one_left_rn _)
    have hrew : (fun x : X => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun _ : X => (1 : ℝ)) x)) 2 (by norm_num)) =
        fun _ => (1 : TINT_DEF_00015_NNExtReal) := funext h1e
    show TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral ρ _) (1 / 2) (by norm_num) < posInf
    have hI : TINT_DEF_00026_nnIntegral ρ (fun _ => (1 : TINT_DEF_00015_NNExtReal)) = ρ Set.univ := by
      rw [← nnIntegralOn_univ]; exact nnIntegralOn_const_one ρ M.univ_mem
    rw [hrew, hI]
    obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hρ_fin
    rw [hreq]; exact finite_lt_posInf _ _
  have hL2_L1 : ∀ {g : X → TINT_DEF_00015_ExtReal}, TINT_DEF_00034_InLp ρ e2 g →
      TINT_DEF_00028_L1Integrable ρ g ∧
      (TINT_DEF_00026_nnIntegral ρ (fun x => extAbs (g x))).toReal ≤
        (TINT_DEF_00034_lpNorm ρ e2 (ofRealFun fun _ : X => (1 : ℝ))).toReal *
          (TINT_DEF_00034_lpNorm ρ e2 g).toReal := by
    intro g hg
    have hcs := TINT_THM_00041_cauchy_schwarz ρ hg.1 h1_in.1
    have hprod_eq : (fun x => extAbs (g x) * extAbs (ofRealFun (fun _ => (1 : ℝ)) x)) =
        fun x => extAbs (g x) := funext fun x => by
      have : extAbs (ofRealFun (fun _ : X => (1 : ℝ)) x) = 1 := by
        rw [ofRealFun, extAbs_fin, abs_one, ofReal_one_rn]
      rw [this, mul_one]
    have hfin : TINT_DEF_00026_nnIntegral ρ (fun x => extAbs (g x)) < posInf := by
      rw [← hprod_eq]
      refine lt_of_le_of_lt hcs ?_
      obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp hg.2
      obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp h1_in.2
      rw [hr1, hr2]; exact finite_lt_posInf _ _
    refine ⟨(TINT_DEF_00028_l1Integrable_iff_abs ρ g).mpr ⟨hg.1, hfin⟩, ?_⟩
    rw [← hprod_eq]
    obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp hg.2
    obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp h1_in.2
    have hle : TINT_DEF_00026_nnIntegral ρ (fun x => extAbs (g x) * extAbs (ofRealFun (fun _ => (1 : ℝ)) x)) ≤
        TINT_DEF_00034_lpNorm ρ e2 g * TINT_DEF_00034_lpNorm ρ e2 (ofRealFun fun _ : X => (1 : ℝ)) := hcs
    rw [hr1, hr2] at hle ⊢
    rw [mul_comm]; exact toReal_le_toReal (finite_lt_posInf _ _) hle
  have hL1_rep : ∀ {g : X → TINT_DEF_00015_ExtReal} (hg : TINT_DEF_00034_InLp ρ e2 g),
      TINT_DEF_00028_L1Integrable ρ (ofRealFun (TINT_PRO_00037_realRep g)) ∧
      TINT_DEF_00026_nnIntegral ρ (fun x => extAbs (ofRealFun (TINT_PRO_00037_realRep g) x)) =
        TINT_DEF_00026_nnIntegral ρ (fun x => extAbs (g x)) := by
    intro g hg
    have hrg := TINT_PRO_00037_finite_ae_and_realRep ρ hg
    have heq_a : TINT_DEF_00026_nnIntegral ρ (fun x => extAbs (ofRealFun (TINT_PRO_00037_realRep g) x)) =
        TINT_DEF_00026_nnIntegral ρ (fun x => extAbs (g x)) :=
      (TINT_PRO_00032_ae_invariance ρ).2
        (let ⟨Z, hZ, hρZ, hPZ⟩ := hrg.2.2.1; ⟨Z, hZ, hρZ, fun x hx => by dsimp only; rw [hPZ x hx]⟩)
    exact ⟨(TINT_DEF_00028_l1Integrable_iff_abs ρ _).mpr ⟨hrg.2.1,
      heq_a ▸ ((TINT_DEF_00028_l1Integrable_iff_abs ρ g).mp (hL2_L1 hg).1).2⟩, heq_a⟩
  let C0 := (TINT_DEF_00034_lpNorm ρ e2 (ofRealFun fun _ : X => (1 : ℝ))).toReal
  let Λ_fn : TINT_DEF_00035_LpQuotient ρ e2 → ℝ :=
    Quotient.lift (fun g => TINT_DEF_00028_l1Integral ν (ofRealFun (TINT_PRO_00037_realRep g.1)))
      fun g1 g2 hrel => by
        have heq_ν := hρ_to_ν (let ⟨Z, hZ, h0, hP⟩ := hrel; ⟨Z, hZ, h0, fun x hx => by
          show ofRealFun (TINT_PRO_00037_realRep g1.1) x = ofRealFun (TINT_PRO_00037_realRep g2.1) x
          simp only [ofRealFun, TINT_PRO_00037_realRep, hP x hx]⟩)
        unfold TINT_DEF_00028_l1Integral
        have hpos_eq : TINT_DEF_00026_nnIntegral ν (fun x => extPosPart (ofRealFun (TINT_PRO_00037_realRep g1.1) x)) =
            TINT_DEF_00026_nnIntegral ν (fun x => extPosPart (ofRealFun (TINT_PRO_00037_realRep g2.1) x)) :=
          (TINT_PRO_00032_ae_invariance ν).2 (let ⟨Z, hZ, h0, hP⟩ := heq_ν; ⟨Z, hZ, h0, fun x hx => congrArg extPosPart (hP x hx)⟩)
        have hneg_eq : TINT_DEF_00026_nnIntegral ν (fun x => extNegPart (ofRealFun (TINT_PRO_00037_realRep g1.1) x)) =
            TINT_DEF_00026_nnIntegral ν (fun x => extNegPart (ofRealFun (TINT_PRO_00037_realRep g2.1) x)) :=
          (TINT_PRO_00032_ae_invariance ν).2 (let ⟨Z, hZ, h0, hP⟩ := heq_ν; ⟨Z, hZ, h0, fun x hx => congrArg extNegPart (hP x hx)⟩)
        rw [hpos_eq, hneg_eq]
  let Λ : TINT_DEF_00038_BoundedLinearFunctional N := {
    toFun := Λ_fn
    map_add := fun G1 G2 => by
      induction G1 using Quotient.inductionOn with | h g1 =>
      induction G2 using Quotient.inductionOn with | h g2 =>
      have h1r := l1Integrable_of_le_rn hν_le_ρ (hL1_rep g1.2).1
      have h2r := l1Integrable_of_le_rn hν_le_ρ (hL1_rep g2.2).1
      have hlin := (TINT_PRO_00033_linearity ν h1r h2r 1 1).2
      rw [one_mul, one_mul] at hlin
      have hr1 := TINT_PRO_00037_finite_ae_and_realRep ρ g1.2
      have hr2 := TINT_PRO_00037_finite_ae_and_realRep ρ g2.2
      have hsum_eq : TINT_DEF_00027_AlmostEverywhere ν (fun x =>
          ofRealFun (TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd g1.1 g2.1)) x =
          TINT_DEF_00028_l1Add (fun x => extSmul 1 (ofRealFun (TINT_PRO_00037_realRep g1.1) x))
                               (fun x => extSmul 1 (ofRealFun (TINT_PRO_00037_realRep g2.1) x)) x) :=
        hρ_to_ν (ae_mono (ae_inter_rn hr1.2.2.1 hr2.2.2.1) fun x ⟨h1x, h2x⟩ => by
          change TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd g1.1 g2.1) x) =
            TINT_DEF_00015_ExtReal.finite (1 * TINT_PRO_00037_realRep g1.1 x + 1 * TINT_PRO_00037_realRep g2.1 x)
          congr 1
          have hx1 : g1.1 x = .finite (TINT_PRO_00037_realRep g1.1 x) := h1x.symm
          have hx2 : g2.1 x = .finite (TINT_PRO_00037_realRep g2.1 x) := h2x.symm
          unfold TINT_PRO_00037_realRep TINT_THM_00042_lpAdd
          rw [hx1, hx2, one_mul, one_mul]
          change TINT_PRO_00037_realRep g1.1 x + TINT_PRO_00037_realRep g2.1 x =
            TINT_PRO_00037_realRep g1.1 x + TINT_PRO_00037_realRep g2.1 x
          rfl)
      change TINT_DEF_00028_l1Integral ν (ofRealFun (TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd g1.1 g2.1))) = _
      have hp_eq : TINT_DEF_00026_nnIntegral ν (fun x => extPosPart (ofRealFun (TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd g1.1 g2.1)) x)) =
          TINT_DEF_00026_nnIntegral ν (fun x => extPosPart (TINT_DEF_00028_l1Add (fun y => extSmul 1 (ofRealFun (TINT_PRO_00037_realRep g1.1) y))
            (fun y => extSmul 1 (ofRealFun (TINT_PRO_00037_realRep g2.1) y)) x)) :=
        (TINT_PRO_00032_ae_invariance ν).2 (ae_mono hsum_eq fun x hx => congrArg extPosPart hx)
      have hn_eq : TINT_DEF_00026_nnIntegral ν (fun x => extNegPart (ofRealFun (TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd g1.1 g2.1)) x)) =
          TINT_DEF_00026_nnIntegral ν (fun x => extNegPart (TINT_DEF_00028_l1Add (fun y => extSmul 1 (ofRealFun (TINT_PRO_00037_realRep g1.1) y))
            (fun y => extSmul 1 (ofRealFun (TINT_PRO_00037_realRep g2.1) y)) x)) :=
        (TINT_PRO_00032_ae_invariance ν).2 (ae_mono hsum_eq fun x hx => congrArg extNegPart hx)
      rw [show TINT_DEF_00028_l1Integral ν (ofRealFun (TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd g1.1 g2.1))) =
            TINT_DEF_00028_l1Integral ν (TINT_DEF_00028_l1Add (fun x => extSmul 1 (ofRealFun (TINT_PRO_00037_realRep g1.1) x))
              (fun x => extSmul 1 (ofRealFun (TINT_PRO_00037_realRep g2.1) x))) by
          unfold TINT_DEF_00028_l1Integral; rw [hp_eq, hn_eq], hlin]
      rfl
    map_smul := fun a G => by
      induction G using Quotient.inductionOn with | h g =>
      have hr := l1Integrable_of_le_rn hν_le_ρ (hL1_rep g.2).1
      have hlin := (TINT_PRO_00033_linearity ν hr hr a 0).2
      rw [zero_mul, add_zero] at hlin
      have hsm_eq : ofRealFun (TINT_PRO_00037_realRep (ofRealFun fun x => a * TINT_PRO_00037_realRep g.1 x)) =
          TINT_DEF_00028_l1Add (fun x => extSmul a (ofRealFun (TINT_PRO_00037_realRep g.1) x))
                               (fun x => extSmul 0 (ofRealFun (TINT_PRO_00037_realRep g.1) x)) := by
        funext x
        change TINT_DEF_00015_ExtReal.finite (a * TINT_PRO_00037_realRep g.1 x) =
          TINT_DEF_00015_ExtReal.finite (a * TINT_PRO_00037_realRep g.1 x + 0 * TINT_PRO_00037_realRep g.1 x)
        congr 1; ring
      change TINT_DEF_00028_l1Integral ν (ofRealFun (TINT_PRO_00037_realRep (ofRealFun fun x => a * TINT_PRO_00037_realRep g.1 x))) = _
      rw [hsm_eq, hlin]
      rfl
    bounded := ⟨C0, TINT_DEF_00015_NNExtReal.toReal_nonneg _, fun G => by
      induction G using Quotient.inductionOn with | h g =>
      have hrep := hL1_rep g.2
      have hL1ν := l1Integrable_of_le_rn hν_le_ρ hrep.1
      have htri := (TINT_PRO_00033_mono_and_triangle ν hL1ν hL1ν).2
      have hle := nnIntegral_ext_of_le hν_le_ρ (f := fun x => extAbs (ofRealFun (TINT_PRO_00037_realRep g.1) x))
      rw [hrep.2] at hle
      have hfin_g := ((TINT_DEF_00028_l1Integrable_iff_abs ρ g.1).mp (hL2_L1 g.2).1).2
      have h2 := (hL2_L1 g.2).2
      have hstep := toReal_le_toReal hfin_g hle
      have hn_eq : N.norm (Quotient.mk (lpSetoid ρ e2) g) = (TINT_DEF_00034_lpNorm ρ e2 g.1).toReal :=
        (TINT_PRO_00038_l2Quot_norm_and_cs ρ (Quotient.mk (lpSetoid ρ e2) g) (Quotient.mk (lpSetoid ρ e2) g)).1
      rw [hn_eq]; exact le_trans htri (le_trans hstep h2)⟩
  }
  obtain ⟨G_h, ⟨hG_eq, _⟩, _⟩ := (TINT_THM_00048_riesz_frechet_L2 ρ).2.2.2 Λ
  let h0 : X → ℝ := TINT_PRO_00037_realRep (Quotient.out G_h).1
  have hh0_m : TINT_DEF_00023_RealMeasurable M h0 :=
    (TINT_PRO_00037_finite_ae_and_realRep ρ (Quotient.out G_h).2).2.1
  have hh0_L1ρ : TINT_DEF_00028_L1Integrable ρ (ofRealFun h0) := (hL1_rep (Quotient.out G_h).2).1
  have hrep_E : ∀ E ∈ M.sets, (ν E).toReal =
      TINT_DEF_00028_l1Integral ρ (ofRealFun fun x => TINT_DEF_00024_indicator E x * h0 x) := by
    intro E hE
    have hind_in : TINT_DEF_00034_InLp ρ e2 (ofRealFun (TINT_DEF_00024_indicator E)) := by
      refine ⟨realMeasurable_indicator hE, ?_⟩
      have heq_i : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_DEF_00024_indicator E) x)) 2 (by norm_num)) =
          TINT_DEF_00024_nnIndicator E := funext fun x => by
        rw [ofRealFun, extAbs_fin]
        by_cases hx : x ∈ E
        · rw [show TINT_DEF_00024_indicator E x = 1 by simp [TINT_DEF_00024_indicator, hx],
              show TINT_DEF_00024_nnIndicator E x = 1 by simp [TINT_DEF_00024_nnIndicator, hx],
              abs_one, ofReal_one_rn]
          exact ext_finite (rpow_one_left_rn _)
        · rw [show TINT_DEF_00024_indicator E x = 0 by simp [TINT_DEF_00024_indicator, hx],
              show TINT_DEF_00024_nnIndicator E x = 0 by simp [TINT_DEF_00024_nnIndicator, hx],
              abs_zero, ofReal_zero_rn]
          exact ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])
      show TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral ρ _) (1 / 2) (by norm_num) < posInf
      rw [heq_i, nnIntegral_indicator_eq ρ hE]
      obtain ⟨r, _, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn ρ hE) hρ_fin)
      rw [hreq]; exact finite_lt_posInf _ _
    let classE : TINT_DEF_00035_LpQuotient ρ e2 := Quotient.mk (lpSetoid ρ e2) ⟨ofRealFun (TINT_DEF_00024_indicator E), hind_in⟩
    have happ := congrArg (fun φ : TINT_DEF_00038_BoundedLinearFunctional N => φ.toFun classE) hG_eq
    have hL : (TINT_THM_00048_rieszMap ρ G_h).toFun classE =
        TINT_DEF_00028_l1Integral ρ (ofRealFun fun x => TINT_DEF_00024_indicator E x * h0 x) := by
      change H.inner classE G_h = _
      conv_lhs => rw [← Quotient.out_eq G_h]
      change TINT_DEF_00028_l1Integral ρ (ofRealFun fun x =>
        TINT_PRO_00037_realRep (ofRealFun (TINT_DEF_00024_indicator E)) x * h0 x) = _
      rfl
    have hR : Λ.toFun classE = (ν E).toReal := by
      change TINT_DEF_00028_l1Integral ν (ofRealFun (TINT_PRO_00037_realRep (ofRealFun (TINT_DEF_00024_indicator E)))) = _
      have heq1 : TINT_PRO_00037_realRep (ofRealFun (TINT_DEF_00024_indicator E)) = TINT_DEF_00024_indicator E := rfl
      rw [heq1, l1Integral_ofReal_nonneg_eq ν _ (indicator_nonneg E)]
      have heq2 : (fun x => ofReal (TINT_DEF_00024_indicator E x)) = TINT_DEF_00024_nnIndicator E :=
        funext fun x => by
          by_cases hx : x ∈ E
          · rw [show TINT_DEF_00024_indicator E x = 1 by simp [TINT_DEF_00024_indicator, hx],
                show TINT_DEF_00024_nnIndicator E x = 1 by simp [TINT_DEF_00024_nnIndicator, hx],
                ofReal_one_rn]
          · rw [show TINT_DEF_00024_indicator E x = 0 by simp [TINT_DEF_00024_indicator, hx],
                show TINT_DEF_00024_nnIndicator E x = 0 by simp [TINT_DEF_00024_nnIndicator, hx],
                ofReal_zero_rn]
      rw [heq2, nnIntegral_indicator_eq ν hE]
    linarith
  have h1_ind_L1 : ∀ {E : Set X}, E ∈ M.sets →
      TINT_DEF_00028_L1Integrable ρ (ofRealFun fun x => TINT_DEF_00024_indicator E x * h0 x) := fun {E} hE =>
    (TINT_DEF_00028_l1Integrable_iff_abs ρ _).mpr ⟨realMeasurable_mul (realMeasurable_indicator hE) hh0_m,
      lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null ρ _ _).1 fun x => by
        rw [ofRealFun, extAbs_fin, ofRealFun, extAbs_fin]
        by_cases hx : x ∈ E
        · rw [show TINT_DEF_00024_indicator E x = 1 by simp [TINT_DEF_00024_indicator, hx], one_mul]
        · rw [show TINT_DEF_00024_indicator E x = 0 by simp [TINT_DEF_00024_indicator, hx], zero_mul, abs_zero, ofReal_zero_rn]
          exact zero_le _)
        ((TINT_DEF_00028_l1Integrable_iff_abs ρ _).mp hh0_L1ρ).2⟩
  have hconst_ind_L1 : ∀ {E : Set X} (c : ℝ), E ∈ M.sets →
      TINT_DEF_00028_L1Integrable ρ (ofRealFun fun x => TINT_DEF_00024_indicator E x * c) := fun {E} c hE =>
    (TINT_DEF_00028_l1Integrable_iff_abs ρ _).mpr ⟨realMeasurable_mul (realMeasurable_indicator hE) (realMeasurable_const_rn M c), by
      have heq_a : (fun x => extAbs (ofRealFun (fun y => TINT_DEF_00024_indicator E y * c) x)) =
          fun x => ofReal |c| * TINT_DEF_00024_nnIndicator E x := funext fun x => by
        rw [ofRealFun, extAbs_fin]
        by_cases hx : x ∈ E
        · rw [show TINT_DEF_00024_indicator E x = 1 by simp [TINT_DEF_00024_indicator, hx],
              show TINT_DEF_00024_nnIndicator E x = 1 by simp [TINT_DEF_00024_nnIndicator, hx],
              one_mul, mul_one]
        · rw [show TINT_DEF_00024_indicator E x = 0 by simp [TINT_DEF_00024_indicator, hx],
              show TINT_DEF_00024_nnIndicator E x = 0 by simp [TINT_DEF_00024_nnIndicator, hx],
              zero_mul, abs_zero, mul_zero, ofReal_zero_rn]
      rw [heq_a, (TINT_PRO_00032_mono_homog_null ρ (TINT_DEF_00024_nnIndicator E)
            (TINT_DEF_00024_nnIndicator E)).2.2.1 |c| (abs_nonneg c), nnIntegral_indicator_eq ρ hE]
      have hfE : ρ E < posInf := lt_of_le_of_lt (measure_le_univ_rn ρ hE) hρ_fin
      obtain ⟨r, _, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfE
      rw [hreq, ofReal_of_nonneg (abs_nonneg c)]; exact finite_lt_posInf _ _⟩
  have hconst_ind_val : ∀ {E : Set X} (c : ℝ), E ∈ M.sets →
      TINT_DEF_00028_l1Integral ρ (ofRealFun fun x => TINT_DEF_00024_indicator E x * c) = c * (ρ E).toReal := by
    intro E c hE
    have hfE : ρ E < posInf := lt_of_le_of_lt (measure_le_univ_rn ρ hE) hρ_fin
    by_cases hc : 0 ≤ c
    · rw [l1Integral_ofReal_nonneg_eq ρ _ (fun x => mul_nonneg (indicator_nonneg E x) hc)]
      have heq_a : (fun x => ofReal (TINT_DEF_00024_indicator E x * c)) =
          fun x => ofReal c * TINT_DEF_00024_nnIndicator E x := funext fun x => by
        by_cases hx : x ∈ E
        · rw [show TINT_DEF_00024_indicator E x = 1 by simp [TINT_DEF_00024_indicator, hx],
              show TINT_DEF_00024_nnIndicator E x = 1 by simp [TINT_DEF_00024_nnIndicator, hx],
              one_mul, mul_one]
        · rw [show TINT_DEF_00024_indicator E x = 0 by simp [TINT_DEF_00024_indicator, hx],
              show TINT_DEF_00024_nnIndicator E x = 0 by simp [TINT_DEF_00024_nnIndicator, hx],
              zero_mul, mul_zero, ofReal_zero_rn]
      rw [heq_a, (TINT_PRO_00032_mono_homog_null ρ (TINT_DEF_00024_nnIndicator E)
            (TINT_DEF_00024_nnIndicator E)).2.2.1 c hc, nnIntegral_indicator_eq ρ hE]
      obtain ⟨r, _, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfE
      rw [hreq, ofReal_of_nonneg hc]; rfl
    · push Not at hc
      unfold TINT_DEF_00028_l1Integral
      have hp0 : (fun x => extPosPart (ofRealFun (fun y => TINT_DEF_00024_indicator E y * c) x)) = fun _ => 0 :=
        funext fun x => by
          rw [ofRealFun, extPosPart_finite]
          by_cases hx : x ∈ E
          · simp only [TINT_DEF_00024_indicator, if_pos hx, one_mul, max_eq_right (le_of_lt hc), ofReal_zero_rn]
          · simp only [TINT_DEF_00024_indicator, if_neg hx, zero_mul, max_self, ofReal_zero_rn]
      have hn1 : (fun x => extNegPart (ofRealFun (fun y => TINT_DEF_00024_indicator E y * c) x)) =
          fun x => ofReal (-c) * TINT_DEF_00024_nnIndicator E x := funext fun x => by
        rw [ofRealFun, extNegPart_finite]
        by_cases hx : x ∈ E
        · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, one_mul, mul_one,
            max_eq_left (by linarith : 0 ≤ -c)]
        · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, zero_mul, neg_zero,
            max_self, mul_zero, ofReal_zero_rn]
      rw [hp0, hn1, nnIntegral_zero_eq ρ, toReal_zero_rn, zero_sub,
          (TINT_PRO_00032_mono_homog_null ρ (TINT_DEF_00024_nnIndicator E)
            (TINT_DEF_00024_nnIndicator E)).2.2.1 (-c) (by linarith), nnIntegral_indicator_eq ρ hE]
      obtain ⟨r, _, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfE
      rw [hreq, ofReal_of_nonneg (by linarith : 0 ≤ -c)]
      change -((-c) * r) = c * r; ring
  have hneg_null : ρ { x | h0 x < 0 } = 0 := by
    let En : ℕ → Set X := fun n => { x | h0 x ≤ -(1 / ((n : ℝ) + 1)) }
    have hEn_m : ∀ n, En n ∈ M.sets := fun n => by
      have : En n = ({ x | TINT_DEF_00015_ExtReal.finite (-(1 / ((n : ℝ) + 1))) < .finite (h0 x) })ᶜ := by
        ext x; simp [En, not_lt]
      rw [this]; exact M.compl_mem (hh0_m _)
    have hEn_0 : ∀ n, ρ (En n) = 0 := fun n => by
      have hmono := (TINT_PRO_00033_mono_and_triangle ρ (h1_ind_L1 (hEn_m n)) (hconst_ind_L1 (-(1 / ((n : ℝ) + 1))) (hEn_m n))).1
        (ae_of_all_rn ρ fun x => by
          change TINT_DEF_00024_indicator (En n) x * h0 x ≤ TINT_DEF_00024_indicator (En n) x * (-(1 / ((n : ℝ) + 1)))
          by_cases hx : x ∈ En n
          · simp only [TINT_DEF_00024_indicator, if_pos hx, one_mul]; exact hx
          · simp only [TINT_DEF_00024_indicator, if_neg hx, zero_mul, le_rfl])
      rw [← hrep_E (En n) (hEn_m n), hconst_ind_val _ (hEn_m n)] at hmono
      have hν_nn : 0 ≤ (ν (En n)).toReal := TINT_DEF_00015_NNExtReal.toReal_nonneg _
      obtain ⟨rρ, _, hrρ_e⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn ρ (hEn_m n)) hρ_fin)
      rw [hrρ_e] at hmono ⊢
      exact ext_finite (by nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity, show rρ = (finite rρ ‹_›).toReal from rfl])
    have hU : { x | h0 x < 0 } = ⋃ n : ℕ, En n := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, En]; constructor
      · intro hx; obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-h0 x))
        refine ⟨n, ?_⟩
        have : 1 / ((n : ℝ) + 1) < -h0 x := by
          rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by linarith : 0 < -h0 x)).mp hn]
        linarith
      · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [hU]; exact measure_null_iUnion_rn ρ En hEn_m hEn_0
  have hgt1_null : ρ { x | 1 < h0 x } = 0 := by
    let En : ℕ → Set X := fun n => { x | 1 + 1 / ((n : ℝ) + 1) ≤ h0 x }
    have hEn_m : ∀ n, En n ∈ M.sets := fun n => by
      have : En n = ⋂ m : ℕ, { x | TINT_DEF_00015_ExtReal.finite (1 + 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1)) < .finite (h0 x) } := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter, En]; constructor
        · intro hx m; show 1 + 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1) < h0 x
          linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
        · intro hall; by_contra hlt; push Not at hlt
          obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 + 1 / ((n : ℝ) + 1) - h0 x))
          have h1 : 1 + 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1) < h0 x := hall m
          have h2 : 1 / ((m : ℝ) + 1) < 1 + 1 / ((n : ℝ) + 1) - h0 x := by
            rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by linarith : 0 < 1 + 1 / ((n : ℝ) + 1) - h0 x)).mp hm]
          linarith
      rw [this]; exact M.iInter_mem _ fun m => hh0_m _
    have hEn_0 : ∀ n, ρ (En n) = 0 := fun n => by
      have hmono := (TINT_PRO_00033_mono_and_triangle ρ (hconst_ind_L1 (1 + 1 / ((n : ℝ) + 1)) (hEn_m n)) (h1_ind_L1 (hEn_m n))).1
        (ae_of_all_rn ρ fun x => by
          change TINT_DEF_00024_indicator (En n) x * (1 + 1 / ((n : ℝ) + 1)) ≤ TINT_DEF_00024_indicator (En n) x * h0 x
          by_cases hx : x ∈ En n
          · simp only [TINT_DEF_00024_indicator, if_pos hx, one_mul]; exact hx
          · simp only [TINT_DEF_00024_indicator, if_neg hx, zero_mul, le_rfl])
      rw [← hrep_E (En n) (hEn_m n), hconst_ind_val _ (hEn_m n)] at hmono
      have hle_ρ : (ν (En n)).toReal ≤ (ρ (En n)).toReal :=
        toReal_le_toReal (lt_of_le_of_lt (measure_le_univ_rn ρ (hEn_m n)) hρ_fin) (hν_le_ρ (En n) (hEn_m n))
      obtain ⟨rρ, _, hrρ_e⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn ρ (hEn_m n)) hρ_fin)
      rw [hrρ_e] at hmono hle_ρ ⊢
      exact ext_finite (by nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity, show rρ = (finite rρ ‹_›).toReal from rfl])
    have hU : { x | 1 < h0 x } = ⋃ n : ℕ, En n := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, En]; constructor
      · intro hx; obtain ⟨n, hn⟩ := exists_nat_gt (1 / (h0 x - 1))
        refine ⟨n, ?_⟩
        have : 1 / ((n : ℝ) + 1) < h0 x - 1 := by
          rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by linarith : 0 < h0 x - 1)).mp hn]
        linarith
      · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [hU]; exact measure_null_iUnion_rn ρ En hEn_m hEn_0
  -- Truncar `h0` a `[0, 1]`
  let h : X → ℝ := fun x => min (max (h0 x) 0) 1
  have hh_bd : ∀ x, 0 ≤ h x ∧ h x ≤ 1 := fun x =>
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hh_m : TINT_DEF_00023_RealMeasurable M h := fun r => by
    have heq : { x | TINT_DEF_00015_ExtReal.finite r < ofRealFun h x } =
        if r < 0 then Set.univ else if r < 1 then { x | TINT_DEF_00015_ExtReal.finite r < ofRealFun h0 x } else ∅ := by
      ext x; dsimp only [ofRealFun, h]; split_ifs with h0r h1r
      · simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        show r < min (max (h0 x) 0) 1; linarith [(hh_bd x).1]
      · simp only [Set.mem_setOf_eq]
        change r < min (max (h0 x) 0) 1 ↔ r < h0 x
        constructor
        · intro hlt; have := lt_of_lt_of_le hlt (min_le_left _ _)
          rcases lt_max_iff.mp this with hl | hr <;> [exact hl; linarith]
        · intro hlt; exact lt_min (lt_of_lt_of_le hlt (le_max_left _ _)) h1r
      · simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        show ¬ r < min (max (h0 x) 0) 1; linarith [(hh_bd x).2]
    change { x | TINT_DEF_00015_ExtReal.finite r < ofRealFun h x } ∈ M.sets
    rw [heq]; split_ifs
    · exact M.univ_mem
    · exact hh0_m r
    · exact M.empty_mem
  have hZ_m : ({ x | h0 x < 0 } ∪ { x | 1 < h0 x }) ∈ M.sets := by
    have h1m : { x | h0 x < 0 } ∈ M.sets := by
      have := realMeasurable_mul (realMeasurable_const_rn M (-1)) hh0_m 0
      convert this using 1; ext x; change h0 x < 0 ↔ 0 < (-1 : ℝ) * h0 x; constructor <;> intro h <;> linarith
    exact M.union_mem h1m (hh0_m 1)
  have hZ_0 : ρ ({ x | h0 x < 0 } ∪ { x | 1 < h0 x }) = 0 := by
    have h1m : { x | h0 x < 0 } ∈ M.sets := by
      have := realMeasurable_mul (realMeasurable_const_rn M (-1)) hh0_m 0
      convert this using 1; ext x; change h0 x < 0 ↔ 0 < (-1 : ℝ) * h0 x; constructor <;> intro h <;> linarith
    have h : ρ ({ x | h0 x < 0 } ∪ { x | 1 < h0 x }) ≤ ρ { x | h0 x < 0 } + ρ { x | 1 < h0 x } :=
      measure_union_le_rn ρ h1m (hh0_m 1)
    rw [hneg_null, hgt1_null, add_zero] at h
    exact le_antisymm h (zero_le _)
  have hν_eq_h : ∀ E ∈ M.sets, ν E = TINT_DEF_00026_nnIntegralOn ρ E (fun x => ofReal (h x)) := by
    intro E hE
    have hval := hrep_E E hE
    have hae : TINT_DEF_00027_AlmostEverywhere ρ (fun x =>
        ofRealFun (fun y => TINT_DEF_00024_indicator E y * h0 y) x =
        ofRealFun (fun y => TINT_DEF_00024_indicator E y * h y) x) :=
      ⟨{ x | h0 x < 0 } ∪ { x | 1 < h0 x }, hZ_m, hZ_0, fun x hx => by
        have h0x : 0 ≤ h0 x := le_of_not_gt fun hlt => hx (Or.inl hlt)
        have h1x : h0 x ≤ 1 := le_of_not_gt fun hgt => hx (Or.inr hgt)
        have hhx : h x = h0 x := by dsimp only [h]; rw [max_eq_left h0x, min_eq_left h1x]
        simp only [ofRealFun, hhx]⟩
    have hl1_eq : TINT_DEF_00028_l1Integral ρ (ofRealFun fun x => TINT_DEF_00024_indicator E x * h0 x) =
        TINT_DEF_00028_l1Integral ρ (ofRealFun fun x => TINT_DEF_00024_indicator E x * h x) := by
      unfold TINT_DEF_00028_l1Integral
      have hpos_e : TINT_DEF_00026_nnIntegral ρ (fun x => extPosPart (ofRealFun (fun y => TINT_DEF_00024_indicator E y * h0 y) x)) =
          TINT_DEF_00026_nnIntegral ρ (fun x => extPosPart (ofRealFun (fun y => TINT_DEF_00024_indicator E y * h y) x)) :=
        (TINT_PRO_00032_ae_invariance ρ).2 (let ⟨Z, hZ, h0, hP⟩ := hae; ⟨Z, hZ, h0, fun x hx => congrArg extPosPart (hP x hx)⟩)
      have hneg_e : TINT_DEF_00026_nnIntegral ρ (fun x => extNegPart (ofRealFun (fun y => TINT_DEF_00024_indicator E y * h0 y) x)) =
          TINT_DEF_00026_nnIntegral ρ (fun x => extNegPart (ofRealFun (fun y => TINT_DEF_00024_indicator E y * h y) x)) :=
        (TINT_PRO_00032_ae_invariance ρ).2 (let ⟨Z, hZ, h0, hP⟩ := hae; ⟨Z, hZ, h0, fun x hx => congrArg extNegPart (hP x hx)⟩)
      rw [hpos_e, hneg_e]
    rw [hl1_eq, l1Integral_ofReal_nonneg_eq ρ _ (fun x => mul_nonneg (indicator_nonneg E x) (hh_bd x).1)] at hval
    have heq_f : (fun x => ofReal (TINT_DEF_00024_indicator E x * h x)) =
        fun x => ofReal (h x) * TINT_DEF_00024_nnIndicator E x := funext fun x => by
      by_cases hx : x ∈ E
      · rw [show TINT_DEF_00024_indicator E x = 1 by simp [TINT_DEF_00024_indicator, hx],
            show TINT_DEF_00024_nnIndicator E x = 1 by simp [TINT_DEF_00024_nnIndicator, hx],
            one_mul, mul_one]
      · rw [show TINT_DEF_00024_indicator E x = 0 by simp [TINT_DEF_00024_indicator, hx],
            show TINT_DEF_00024_nnIndicator E x = 0 by simp [TINT_DEF_00024_nnIndicator, hx],
            zero_mul, mul_zero, ofReal_zero_rn]
    rw [heq_f] at hval
    have hν_fin_E : ν E < posInf := lt_of_le_of_lt (measure_le_univ_rn ν hE) hν
    have hr_fin_E : TINT_DEF_00026_nnIntegralOn ρ E (fun x => ofReal (h x)) < posInf :=
      lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null ρ _ _).1 fun x =>
        mul_le_mul' (by change ofReal (h x) ≤ 1; rw [ofReal_of_nonneg (hh_bd x).1]; exact (hh_bd x).2) (le_refl _))
        (by
          rw [show (fun x => (1 : TINT_DEF_00015_NNExtReal) * TINT_DEF_00024_nnIndicator E x) =
                TINT_DEF_00024_nnIndicator E from funext fun x => one_mul _,
              nnIntegral_indicator_eq ρ hE]
          exact lt_of_le_of_lt (measure_le_univ_rn ρ hE) hρ_fin)
    obtain ⟨rv, _, hrv⟩ := (lt_posInf_iff_exists_finite _).mp hν_fin_E
    obtain ⟨rr, _, hrr⟩ := (lt_posInf_iff_exists_finite _).mp hr_fin_E
    have hval' : rv = rr := by
      change (ν E).toReal = (TINT_DEF_00026_nnIntegralOn ρ E fun x => ofReal (h x)).toReal at hval
      rw [hrv, hrr] at hval; exact hval
    rw [hrv, hrr]; exact ext_finite hval'
  -- Separar `A := {h = 1}` y `B := {h < 1}`
  let A : Set X := { x | h x = 1 }
  let B : Set X := { x | h x < 1 }
  have hB_m : B ∈ M.sets := by
    have := realMeasurable_mul (realMeasurable_const_rn M (-1)) hh_m (-1)
    convert this using 1; ext x; change h x < 1 ↔ -1 < (-1 : ℝ) * h x; constructor <;> intro h <;> linarith
  have hA_m : A ∈ M.sets := by
    have hAB_c : A = Bᶜ := by
      ext x; simp only [A, B, Set.mem_setOf_eq, Set.mem_compl_iff, not_lt]
      exact ⟨fun h1 => h1.symm.le, fun hge => le_antisymm (hh_bd x).2 hge⟩
    rw [hAB_c]; exact M.compl_mem hB_m
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB => (ne_of_lt hxB) hxA
  have hABU : A ∪ B = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_setOf_eq]
    rcases eq_or_lt_of_le (hh_bd x).2 with he | hl
    · exact Or.inl he
    · exact Or.inr hl
  -- `μ(A) = 0` porque `∫_A 1 dν = ∫_A 1 dρ = μ(A) + ν(A)`
  have hμA0 : μ A = 0 := by
    have h1 := hν_eq_h A hA_m
    have h2 : TINT_DEF_00026_nnIntegralOn ρ A (fun x => ofReal (h x)) = ρ A := by
      have heq : (fun x => ofReal (h x) * TINT_DEF_00024_nnIndicator A x) =
          TINT_DEF_00024_nnIndicator A := funext fun x => by
        by_cases hx : x ∈ A
        · rw [show h x = 1 from hx, ofReal_one_rn, one_mul]
        · rw [show TINT_DEF_00024_nnIndicator A x = 0 by simp [TINT_DEF_00024_nnIndicator, hx], mul_zero]
      change TINT_DEF_00026_nnIntegral ρ _ = ρ A; rw [heq, nnIntegral_indicator_eq ρ hA_m]
    rw [h2] at h1
    change ν A = μ A + ν A at h1
    obtain ⟨rμ, hrμ, hrμe⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μ hA_m) hμ)
    obtain ⟨rν, _, hrνe⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn ν hA_m) hν)
    have h1' : finite rν ‹_› = finite rμ hrμ + finite rν ‹_› := by rw [← hrμe, ← hrνe]; exact h1
    have hre : rν = rμ + rν := congrArg toReal h1'
    rw [hrμe]; exact ext_finite (by linarith)
  -- Identidad clave: para todo `g ≥ 0` medible, `∫ g dν = ∫ g · h dρ`
  have h_id_pos : ∀ {g : X → TINT_DEF_00015_NNExtReal}, TINT_DEF_00023_NNMeasurable M g →
      TINT_DEF_00026_nnIntegral ν g = TINT_DEF_00026_nnIntegral ρ (fun x => g x * ofReal (h x)) := by
    intro g hg
    let s := TINT_THM_00028_dyadicApprox g hg
    have hs := TINT_THM_00028_simple_approximation g hg
    have hs_le : ∀ k x, (s k).toNNFun x ≤ (s (k + 1)).toNNFun x := fun k x => hs.2.1 k x
    have h1 := TINT_THM_00029_monotone_convergence ν (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) hs_le
    have h2 := TINT_THM_00029_monotone_convergence ρ (fun k x => (s k).toNNFun x * ofReal (h x))
      (fun k => nnMeasurable_mul (s k).toNNFun_measurable (hh_m |> fun hm => by
        intro r; by_cases hr : r < 0
        · convert M.univ_mem using 1; ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          show r < max (h x) 0; linarith [le_max_right (h x) 0]
        · convert hm r using 1; ext x; simp only [Set.mem_setOf_eq]
          change r < max (h x) 0 ↔ r < h x; simp [max_eq_left (hh_bd x).1]))
      (fun k x => mul_le_mul' (hs_le k x) (le_refl _))
    have hsup1 : nnSeqSup (fun k => (s k).toNNFun) = g := funext fun x => hs.2.2.2.1 x
    have hsup2 : nnSeqSup (fun k x => (s k).toNNFun x * ofReal (h x)) = fun x => g x * ofReal (h x) := by
      funext x; by_cases h0x : h x = 0
      · simp only [nnSeqSup, h0x, ofReal_zero_rn, mul_zero]
        exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; exact le_refl 0)) (zero_le _)
      · have hpos : 0 < h x := lt_of_le_of_ne (hh_bd x).1 (Ne.symm h0x)
        refine le_antisymm (nnSup_le (by rintro _ ⟨k, rfl⟩; exact mul_le_mul' (hs.2.2.1 k x) (le_refl _))) ?_
        rw [← hs.2.2.2.1 x]
        have hle : TINT_PRO_00023_nnSup (Set.range fun k => (s k).toNNFun x) ≤
            finite (h x)⁻¹ (inv_nonneg.mpr (le_of_lt hpos)) * nnSeqSup (fun k x => (s k).toNNFun x * ofReal (h x)) x := by
          refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
          have hi : (fun k => (s k).toNNFun x) k = finite (h x)⁻¹ (inv_nonneg.mpr (le_of_lt hpos)) * ((s k).toNNFun x * ofReal (h x)) := by
            dsimp only
            rw [ofReal_of_nonneg (le_of_lt hpos), mul_comm ((s k).toNNFun x), ← mul_assoc,
                show finite (h x)⁻¹ _ * finite (h x) _ = 1 from ext_finite (inv_mul_cancel₀ (ne_of_gt hpos)), one_mul]
          rw [hi]; exact mul_le_mul' (le_refl _) (le_nnSup (A := Set.range fun k => (s k).toNNFun x * ofReal (h x)) ⟨k, rfl⟩)
        have hm := mul_le_mul' hle (le_refl (ofReal (h x)))
        rw [ofReal_of_nonneg (le_of_lt hpos), mul_assoc (finite (h x)⁻¹ _), mul_comm (nnSeqSup _ x),
            ← mul_assoc (finite (h x)⁻¹ _),
            show finite (h x)⁻¹ _ * finite (h x) _ = 1 from ext_finite (inv_mul_cancel₀ (ne_of_gt hpos)), one_mul] at hm
        simpa [mul_comm, ofReal_of_nonneg (le_of_lt hpos)] using hm
    rw [hsup1] at h1; rw [hsup2] at h2; rw [h1.2, h2.2]; refine nnSup_range_congr fun k => ?_
    have hhm_nn : TINT_DEF_00023_NNMeasurable M (fun x => ofReal (h x)) := by
      intro r; by_cases hr : r < 0
      · convert M.univ_mem using 1; ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        show r < max (h x) 0; linarith [le_max_right (h x) 0]
      · convert hh_m r using 1; ext x; simp only [Set.mem_setOf_eq]
        change r < max (h x) 0 ↔ r < h x; simp [max_eq_left (hh_bd x).1]
    have hdecomp : (fun x => (s k).toNNFun x * ofReal (h x)) = fun x =>
        ∑ c ∈ (s k).canonicalValues, ofReal c * (ofReal (h x) * TINT_DEF_00024_nnIndicator ((s k).fiber c) x) := by
      funext x; by_cases hx : 0 < s k x
      · have hm : s k x ∈ (s k).canonicalValues := by
          classical rw [TINT_DEF_00024_SimpleNNFun.canonicalValues, (s k).finite_range.mem_toFinset]
          exact ⟨x, rfl⟩
        rw [Finset.sum_eq_single (s k x)]
        · simp only [TINT_DEF_00024_SimpleNNFun.toNNFun, TINT_DEF_00024_SimpleNNFun.fiber,
                     TINT_DEF_00024_nnIndicator, Set.mem_setOf_eq, if_pos trivial, mul_one]
          rw [mul_comm, ofReal_of_nonneg ((s k).nonneg x), mul_comm]
        · intro c _ hne; simp only [TINT_DEF_00024_SimpleNNFun.fiber, TINT_DEF_00024_nnIndicator, Set.mem_setOf_eq, if_neg (Ne.symm hne), mul_zero]
        · intro hnot; exact False.elim (hnot hm)
      · have hx0 : s k x = 0 := le_antisymm (le_of_not_gt hx) ((s k).nonneg x)
        by_cases h0m : (0 : ℝ) ∈ (s k).canonicalValues
        · rw [Finset.sum_eq_single (0 : ℝ)]
          · simp only [TINT_DEF_00024_SimpleNNFun.toNNFun, hx0, ofReal_zero_rn, zero_mul]
            exact show finite 0 (le_refl (0 : ℝ)) * _ = 0 from zero_mul _
          · intro c _ hne
            simp only [TINT_DEF_00024_SimpleNNFun.fiber, TINT_DEF_00024_nnIndicator, Set.mem_setOf_eq, hx0, if_neg (Ne.symm hne), mul_zero]
          · intro hnot; exact False.elim (hnot h0m)
        · rw [Finset.sum_eq_zero]
          · simp only [TINT_DEF_00024_SimpleNNFun.toNNFun, hx0]
            exact show finite 0 (le_refl (0 : ℝ)) * _ = 0 from zero_mul _
          · intro c hc
            have hne0 : c ≠ 0 := fun h0 => h0m (h0 ▸ hc)
            simp only [TINT_DEF_00024_SimpleNNFun.fiber, TINT_DEF_00024_nnIndicator, Set.mem_setOf_eq, hx0, if_neg (Ne.symm hne0), mul_zero]
    rw [TINT_PRO_00032_consistent_simple ν (s k), hdecomp]
    have hlin : ∀ t : Finset ℝ, (∀ c ∈ t, 0 ≤ c) →
        TINT_DEF_00026_nnIntegral ρ (fun x => ∑ c ∈ t, ofReal c * (ofReal (h x) * TINT_DEF_00024_nnIndicator ((s k).fiber c) x)) =
        ∑ c ∈ t, ofReal c * ν ((s k).fiber c) := by
      intro t ht; classical
      induction t using Finset.induction with
      | empty => simp [nnIntegral_zero_eq]
      | insert c t hc ih =>
        simp_rw [Finset.sum_insert hc]
        have hm_hd := nnMeasurable_mul (nnMeasurable_const_rn M (ofReal c))
          (nnMeasurable_mul hhm_nn (nnMeasurable_nnIndicator ((s k).fiber_measurable c)))
        have hm_tl : TINT_DEF_00023_NNMeasurable M
            (fun x => ∑ d ∈ t, ofReal d * (ofReal (h x) * TINT_DEF_00024_nnIndicator ((s k).fiber d) x)) := by
          clear ih hc ht; induction t using Finset.induction with
          | empty => simp [nnMeasurable_const_rn]
          | insert d t hd iht =>
            simp_rw [Finset.sum_insert hd]
            exact nnMeasurable_add (nnMeasurable_mul (nnMeasurable_const_rn M (ofReal d))
              (nnMeasurable_mul hhm_nn (nnMeasurable_nnIndicator ((s k).fiber_measurable d)))) iht
        rw [(TINT_COR_00007_add_and_linear ρ hm_hd hm_tl).1,
            ih fun d hd => ht d (Finset.mem_insert_of_mem hd),
            (TINT_PRO_00032_mono_homog_null ρ
              (fun x => ofReal (h x) * TINT_DEF_00024_nnIndicator ((s k).fiber c) x)
              (fun x => ofReal (h x) * TINT_DEF_00024_nnIndicator ((s k).fiber c) x)).2.2.1 c (ht c (Finset.mem_insert_self c t))]
        change ofReal c * TINT_DEF_00026_nnIntegralOn ρ ((s k).fiber c) (fun x => ofReal (h x)) + _ = _
        rw [← hν_eq_h ((s k).fiber c) ((s k).fiber_measurable c)]
    exact (hlin (s k).canonicalValues fun c hc => by
      classical
      have hmem : c ∈ Set.range (s k).toFun := (s k).finite_range.mem_toFinset.mp hc
      obtain ⟨y, rfl⟩ := hmem
      exact (s k).nonneg y).symm
  -- Definir `f(x) := h(x)/(1 - h(x))` en `B` y `0` en `A`
  let f : X → TINT_DEF_00015_NNExtReal := fun x =>
    if x ∈ B then ofReal (h x / (1 - h x)) else 0
  have hhm_nn : TINT_DEF_00023_NNMeasurable M (fun x => ofReal (h x)) := by
    intro r; by_cases hr : r < 0
    · convert M.univ_mem using 1; ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      show r < max (h x) 0; linarith [le_max_right (h x) 0]
    · convert hh_m r using 1; ext x; simp only [Set.mem_setOf_eq]
      change r < max (h x) 0 ↔ r < h x; simp [max_eq_left (hh_bd x).1]
  have hf_m : TINT_DEF_00023_NNMeasurable M f := by
    intro r; by_cases hr : r < 0
    · convert M.univ_mem using 1; ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, f]
      by_cases hx : x ∈ B <;> simp [hx]
      · show r < max (h x / (1 - h x)) 0; linarith [le_max_right (h x / (1 - h x)) 0]
      · show r < 0; exact hr
    · convert M.inter_mem hB_m (hh_m (r / (1 + r))) using 1; ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, f]
      by_cases hx : x ∈ B
      · have h1m : 0 < 1 - h x := by linarith [show h x < 1 from hx]
        rw [if_pos hx, ofReal_of_nonneg (div_nonneg (hh_bd x).1 (le_of_lt h1m))]
        change r < h x / (1 - h x) ↔ x ∈ B ∧ r / (1 + r) < h x
        have h1pr : 0 < 1 + r := by linarith
        constructor
        · intro hlt; refine ⟨hx, ?_⟩; rw [div_lt_iff₀ h1pr]
          have := (lt_div_iff₀ h1m).mp hlt; linarith
        · rintro ⟨_, hlt⟩; rw [lt_div_iff₀ h1m]
          have := (div_lt_iff₀ h1pr).mp hlt; linarith
      · rw [if_neg hx]; change r < 0 ↔ x ∈ B ∧ _; simp [hr, hx]
  let νa := densityMeasure μ f hf_m
  let νs := restrictMeasure ν A hA_m
  have hνa_eq : ∀ E ∈ M.sets, νa E = ν (E ∩ B) := by
    intro E hE
    have hEB := M.inter_mem hE hB_m
    -- Serie geométrica telescópica de von Neumann: `g_N := 1_{E∩B} · ∑_{k=0}^{N} h^k`
    have hpow_m : ∀ k : ℕ, TINT_DEF_00023_NNMeasurable M (fun x => ofReal (h x ^ k)) := fun k => by
      induction k with
      | zero => simp [nnMeasurable_const_rn]
      | succ k ih =>
        have : (fun x => ofReal (h x ^ (k + 1))) = fun x => ofReal (h x ^ k) * ofReal (h x) :=
          funext fun x => by
            rw [pow_succ, ofReal_of_nonneg (pow_nonneg (hh_bd x).1 k), ofReal_of_nonneg (hh_bd x).1,
                ofReal_of_nonneg (mul_nonneg (pow_nonneg (hh_bd x).1 k) (hh_bd x).1)]
            rfl
        rw [this]; exact nnMeasurable_mul ih hhm_nn
    let gN : ℕ → X → TINT_DEF_00015_NNExtReal := fun N x =>
      TINT_DEF_00024_nnIndicator (E ∩ B) x * ofReal (∑ k ∈ Finset.range (N + 1), h x ^ k)
    have hgN_m : ∀ N, TINT_DEF_00023_NNMeasurable M (gN N) := fun N =>
      nnMeasurable_mul (nnMeasurable_nnIndicator hEB) (by
        induction N with
        | zero => simpa using hpow_m 0
        | succ N ih =>
          have : (fun x => ofReal (∑ k ∈ Finset.range (N + 2), h x ^ k)) =
              fun x => ofReal (∑ k ∈ Finset.range (N + 1), h x ^ k) + ofReal (h x ^ (N + 1)) :=
            funext fun x => by
              rw [Finset.sum_range_succ,
                  ofReal_of_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg (hh_bd x).1 k),
                  ofReal_of_nonneg (pow_nonneg (hh_bd x).1 (N + 1)),
                  ofReal_of_nonneg (add_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg (hh_bd x).1 k) (pow_nonneg (hh_bd x).1 (N + 1)))]
              rfl
          rw [this]; exact nnMeasurable_add ih (hpow_m (N + 1)))
    have hgN_le : ∀ N x, gN N x ≤ gN (N + 1) x := fun N x =>
      mul_le_mul' (le_refl _) (ofReal_mono_rn (by
        have hstep := Finset.sum_range_succ (fun k => h x ^ k) (N + 1)
        linarith [hstep, pow_nonneg (hh_bd x).1 (N + 1)]))
    have hlhs_m : ∀ N, TINT_DEF_00023_NNMeasurable M
        (fun x => TINT_DEF_00024_nnIndicator (E ∩ B) x * ofReal (1 - h x ^ (N + 1))) := fun N =>
      nnMeasurable_mul (nnMeasurable_nnIndicator hEB) (fun r => by
        by_cases hr : r < 0
        · convert M.univ_mem using 1; ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          show r < max (1 - h x ^ (N + 1)) 0; linarith [le_max_right (1 - h x ^ (N + 1)) 0]
        · by_cases hr1 : r < 1
          · convert nnMeasurable_lt_set_rn (hpow_m (N + 1)) (nnMeasurable_const_rn M (ofReal (1 - r))) using 1
            ext x; simp only [Set.mem_setOf_eq]
            rw [ofReal_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (hh_bd x).1 (hh_bd x).2)),
                ofReal_of_nonneg (pow_nonneg (hh_bd x).1 _),
                ofReal_of_nonneg (by linarith : 0 ≤ 1 - r)]
            change r < 1 - h x ^ (N + 1) ↔ h x ^ (N + 1) < 1 - r; constructor <;> intro h <;> linarith
          · convert M.empty_mem using 1; ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            rw [ofReal_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (hh_bd x).1 (hh_bd x).2))]
            show ¬ r < 1 - h x ^ (N + 1); linarith [pow_nonneg (hh_bd x).1 (N + 1)])
    -- Para cada `N`: `∫ 1_{E∩B} (1 - h^{N+1}) dν = ∫ g_N · h dμ`
    have hstep : ∀ N : ℕ,
        TINT_DEF_00026_nnIntegral ν (fun x => TINT_DEF_00024_nnIndicator (E ∩ B) x * ofReal (1 - h x ^ (N + 1))) =
        TINT_DEF_00026_nnIntegral μ (fun x => gN N x * ofReal (h x)) := fun N => by
      have h1 := h_id_pos (hgN_m N)
      rw [nnIntegral_add_measure_rn μ ν (nnMeasurable_mul (hgN_m N) hhm_nn)] at h1
      have hsub_m := hlhs_m N
      have htel : (fun x => gN N x * ofReal (h x) +
            TINT_DEF_00024_nnIndicator (E ∩ B) x * ofReal (1 - h x ^ (N + 1))) = gN N :=
        funext fun x => by
          by_cases hx : x ∈ E ∩ B
          · simp only [gN, TINT_DEF_00024_nnIndicator, if_pos hx, one_mul]
            have hs0 : 0 ≤ ∑ k ∈ Finset.range (N + 1), h x ^ k := Finset.sum_nonneg fun k _ => pow_nonneg (hh_bd x).1 k
            have h10 : 0 ≤ 1 - h x ^ (N + 1) := sub_nonneg.mpr (pow_le_one₀ (hh_bd x).1 (hh_bd x).2)
            rw [ofReal_of_nonneg hs0, ofReal_of_nonneg (hh_bd x).1, ofReal_of_nonneg h10]
            refine ext_finite ?_
            have hgs : (h x - 1) * (∑ k ∈ Finset.range (N + 1), h x ^ k) = h x ^ (N + 1) - 1 :=
              mul_geom_sum (h x) (N + 1)
            nlinarith
          · simp only [gN, TINT_DEF_00024_nnIndicator, if_neg hx, zero_mul, add_zero]
      have hν_split : TINT_DEF_00026_nnIntegral ν (gN N) =
          TINT_DEF_00026_nnIntegral ν (fun x => gN N x * ofReal (h x)) +
          TINT_DEF_00026_nnIntegral ν (fun x => TINT_DEF_00024_nnIndicator (E ∩ B) x * ofReal (1 - h x ^ (N + 1))) := by
        rw [← (TINT_COR_00007_add_and_linear ν (nnMeasurable_mul (hgN_m N) hhm_nn) hsub_m).1, htel]
      rw [hν_split] at h1
      have hgh_fin : TINT_DEF_00026_nnIntegral ν (fun x => gN N x * ofReal (h x)) < posInf := by
        have hle : ∀ x, gN N x * ofReal (h x) ≤ ofReal ((N : ℝ) + 1) := fun x => by
          by_cases hx : x ∈ E ∩ B
          · simp only [gN, TINT_DEF_00024_nnIndicator, if_pos hx, one_mul]
            rw [ofReal_of_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg (hh_bd x).1 k),
                ofReal_of_nonneg (hh_bd x).1, ofReal_of_nonneg (by positivity)]
            show (∑ k ∈ Finset.range (N + 1), h x ^ k) * h x ≤ (N : ℝ) + 1
            have hsum_le : ∑ k ∈ Finset.range (N + 1), h x ^ k ≤ (N : ℝ) + 1 := by
              calc ∑ k ∈ Finset.range (N + 1), h x ^ k
                  ≤ ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ => pow_le_one₀ (hh_bd x).1 (hh_bd x).2
                _ = (N : ℝ) + 1 := by simp
            nlinarith [(hh_bd x).1, (hh_bd x).2]
          · simp only [gN, TINT_DEF_00024_nnIndicator, if_neg hx, zero_mul, ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
            exact zero_le _
        refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null ν _ _).1 hle) ?_
        have h1on : TINT_DEF_00026_nnIntegral ν (fun _ => ofReal ((N : ℝ) + 1)) = ofReal ((N : ℝ) + 1) * ν Set.univ := by
          have : (fun _ : X => ofReal ((N : ℝ) + 1)) = fun _ => ofReal ((N : ℝ) + 1) * 1 := by funext _; simp
          rw [this, (TINT_PRO_00032_mono_homog_null ν (fun _ => (1 : TINT_DEF_00015_NNExtReal)) (fun _ => 1)).2.2.1 ((N : ℝ) + 1) (by positivity),
              ← nnIntegralOn_univ, nnIntegralOn_const_one ν M.univ_mem]
        rw [h1on, ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
        obtain ⟨r, _, hr⟩ := (lt_posInf_iff_exists_finite _).mp hν
        rw [hr]; exact finite_lt_posInf _ _
      obtain ⟨rgh, _, hrgh⟩ := (lt_posInf_iff_exists_finite _).mp hgh_fin
      have hμ_fin : TINT_DEF_00026_nnIntegral μ (fun x => gN N x * ofReal (h x)) < posInf :=
        lt_of_le_of_lt (nnIntegral_ext_of_le (μ := μ) (ν := addMeasure μ ν) (fun F _ => nn_le_add_right_rn (μ F) (ν F))) (by
          rw [← h_id_pos (hgN_m N)]
          have hle : ∀ x, gN N x ≤ ofReal ((N : ℝ) + 1) := fun x => by
            by_cases hx : x ∈ E ∩ B
            · simp only [gN, TINT_DEF_00024_nnIndicator, if_pos hx, one_mul]
              exact ofReal_mono_rn (by
                calc ∑ k ∈ Finset.range (N + 1), h x ^ k
                    ≤ ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ => pow_le_one₀ (hh_bd x).1 (hh_bd x).2
                  _ = (N : ℝ) + 1 := by simp)
            · simp only [gN, TINT_DEF_00024_nnIndicator, if_neg hx, zero_mul]; exact zero_le _
          refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null ν _ _).1 hle) ?_
          have h1on : TINT_DEF_00026_nnIntegral ν (fun _ => ofReal ((N : ℝ) + 1)) = ofReal ((N : ℝ) + 1) * ν Set.univ := by
            have : (fun _ : X => ofReal ((N : ℝ) + 1)) = fun _ => ofReal ((N : ℝ) + 1) * 1 := by funext _; simp
            rw [this, (TINT_PRO_00032_mono_homog_null ν (fun _ => (1 : TINT_DEF_00015_NNExtReal)) (fun _ => 1)).2.2.1 ((N : ℝ) + 1) (by positivity),
                ← nnIntegralOn_univ, nnIntegralOn_const_one ν M.univ_mem]
          rw [h1on, ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
          obtain ⟨r, _, hr⟩ := (lt_posInf_iff_exists_finite _).mp hν
          rw [hr]; exact finite_lt_posInf _ _)
      have hsub_fin : TINT_DEF_00026_nnIntegral ν (fun x => TINT_DEF_00024_nnIndicator (E ∩ B) x * ofReal (1 - h x ^ (N + 1))) < posInf := by
        refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null ν _ (TINT_DEF_00024_nnIndicator (E ∩ B))).1 fun x => by
          by_cases hx : x ∈ E ∩ B
          · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, one_mul]
            rw [ofReal_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (hh_bd x).1 (hh_bd x).2))]
            show 1 - h x ^ (N + 1) ≤ 1; linarith [pow_nonneg (hh_bd x).1 (N + 1)]
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, zero_mul, le_refl]) ?_
        rw [nnIntegral_indicator_eq ν hEB]; exact lt_of_le_of_lt (measure_le_univ_rn ν hEB) hν
      obtain ⟨rμ, _, hrμ⟩ := (lt_posInf_iff_exists_finite _).mp hμ_fin
      obtain ⟨rs, _, hrs⟩ := (lt_posInf_iff_exists_finite _).mp hsub_fin
      change TINT_DEF_00026_nnIntegral ν (fun x => gN N x * ofReal (h x)) +
        TINT_DEF_00026_nnIntegral ν (fun x => TINT_DEF_00024_nnIndicator (E ∩ B) x * ofReal (1 - h x ^ (N + 1))) =
        TINT_DEF_00026_nnIntegral μ (fun x => gN N x * ofReal (h x)) +
        TINT_DEF_00026_nnIntegral ν (fun x => gN N x * ofReal (h x)) at h1
      rw [hrgh, hrμ, hrs] at h1
      rw [hrs, hrμ]
      exact ext_finite (by have : rgh + rs = rμ + rgh := congrArg toReal h1; linarith)
    -- Tomar `N → ∞` por convergencia monótona!
    have hlhs_le : ∀ N x,
        TINT_DEF_00024_nnIndicator (E ∩ B) x * ofReal (1 - h x ^ (N + 1)) ≤
        TINT_DEF_00024_nnIndicator (E ∩ B) x * ofReal (1 - h x ^ (N + 2)) := fun N x =>
      mul_le_mul' (le_refl _) (ofReal_mono_rn (by
        have : h x ^ (N + 2) ≤ h x ^ (N + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (hh_bd x).1 (N + 1), (hh_bd x).2]
        linarith))
    have hsup_l : nnSeqSup (fun N x => TINT_DEF_00024_nnIndicator (E ∩ B) x * ofReal (1 - h x ^ (N + 1))) =
        TINT_DEF_00024_nnIndicator (E ∩ B) := funext fun x => by
      by_cases hx : x ∈ E ∩ B
      · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_pos hx, one_mul]
        refine le_antisymm (nnSup_le fun _ ⟨N, hN⟩ => by
          rw [← hN]; dsimp only
          rw [ofReal_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (hh_bd x).1 (hh_bd x).2))]
          show 1 - h x ^ (N + 1) ≤ 1; linarith [pow_nonneg (hh_bd x).1 (N + 1)]) ?_
        rcases lt_or_eq_of_le (le_posInf (TINT_PRO_00023_nnSup _)) with hlt | heq
        · obtain ⟨L, _, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
          rw [hLeq]; show 1 ≤ L
          have hle_L : ∀ N : ℕ, 1 - h x ^ (N + 1) ≤ L := fun N => by
            have hstep := le_nnSup (A := Set.range fun N => ofReal (1 - h x ^ (N + 1))) ⟨N, rfl⟩
            change ofReal (1 - h x ^ (N + 1)) ≤ TINT_PRO_00023_nnSup _ at hstep
            rw [hLeq, ofReal_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (hh_bd x).1 (hh_bd x).2))] at hstep
            exact hstep
          have ht : Tendsto (fun N : ℕ => 1 - h x ^ (N + 1)) atTop (nhds 1) := by
            have hp : Tendsto (fun N : ℕ => h x ^ (N + 1)) atTop (nhds 0) :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (hh_bd x).1 hx.2).comp (tendsto_add_atTop_nat 1)
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)
          exact le_of_tendsto ht (Eventually.of_forall hle_L)
        · rw [heq]; exact le_posInf _
      · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_neg hx, zero_mul]
        exact le_antisymm (nnSup_le fun _ ⟨_, hN⟩ => by rw [← hN]) (zero_le _)
    have hsup_r : nnSeqSup (fun N x => gN N x * ofReal (h x)) = fun x => f x * TINT_DEF_00024_nnIndicator E x :=
      funext fun x => by
        by_cases hxE : x ∈ E
        · by_cases hxB : x ∈ B
          · simp only [nnSeqSup, gN, TINT_DEF_00024_nnIndicator, if_pos hxE, mul_one, f, if_pos hxB]
            have h1m : 0 < 1 - h x := by linarith [show h x < 1 from hxB]
            refine le_antisymm (nnSup_le fun _ ⟨N, hN⟩ => by
              rw [← hN]; dsimp only
              have hmem : x ∈ E ∩ B := ⟨hxE, hxB⟩
              simp only [hmem, if_true, one_mul]
              rw [ofReal_of_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg (hh_bd x).1 k),
                  ofReal_of_nonneg (hh_bd x).1, ofReal_of_nonneg (div_nonneg (hh_bd x).1 (le_of_lt h1m))]
              show (∑ k ∈ Finset.range (N + 1), h x ^ k) * h x ≤ h x / (1 - h x)
              have hgs : (∑ k ∈ Finset.range (N + 1), h x ^ k) * (1 - h x) = 1 - h x ^ (N + 1) := by
                have := mul_geom_sum (h x) (N + 1); nlinarith
              have hs_le : ∑ k ∈ Finset.range (N + 1), h x ^ k ≤ 1 / (1 - h x) := by
                rw [le_div_iff₀ h1m]; linarith [pow_nonneg (hh_bd x).1 (N + 1)]
              calc (∑ k ∈ Finset.range (N + 1), h x ^ k) * h x
                  ≤ (1 / (1 - h x)) * h x := mul_le_mul_of_nonneg_right hs_le (hh_bd x).1
                _ = h x / (1 - h x) := by ring) ?_
            let rng := Set.range fun N => (if x ∈ E ∩ B then (1 : TINT_DEF_00015_NNExtReal) else 0) * ofReal (∑ k ∈ Finset.range (N + 1), h x ^ k) * ofReal (h x)
            have hgoal_eq : (TINT_PRO_00023_nnSup (Set.range fun k => (if x ∈ E ∩ B then (1 : TINT_DEF_00015_NNExtReal) else 0) * ofReal (∑ k ∈ Finset.range (k + 1), h x ^ k) * ofReal (h x))) = TINT_PRO_00023_nnSup rng := rfl
            rcases lt_or_eq_of_le (le_posInf (TINT_PRO_00023_nnSup rng)) with hlt | heq
            · obtain ⟨L, _, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
              have hfin : ofReal (h x / (1 - h x)) ≤ finite L ‹_› := by
                rw [ofReal_of_nonneg (div_nonneg (hh_bd x).1 (le_of_lt h1m))]
                show h x / (1 - h x) ≤ L
                have hle_L : ∀ N : ℕ, (1 - h x ^ (N + 1)) * (h x / (1 - h x)) ≤ L := fun N => by
                  have hstep : (if x ∈ E ∩ B then (1 : TINT_DEF_00015_NNExtReal) else 0) * ofReal (∑ k ∈ Finset.range (N + 1), h x ^ k) * ofReal (h x) ≤ TINT_PRO_00023_nnSup rng :=
                    le_nnSup ⟨N, rfl⟩
                  have hxEB : x ∈ E ∩ B := ⟨hxE, hxB⟩
                  rw [hLeq, if_pos hxEB, one_mul,
                      ofReal_of_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg (hh_bd x).1 k), ofReal_of_nonneg (hh_bd x).1] at hstep
                  have hgs : (∑ k ∈ Finset.range (N + 1), h x ^ k) * (1 - h x) = 1 - h x ^ (N + 1) := by
                    have := mul_geom_sum (h x) (N + 1); nlinarith
                  have heq_t : (∑ k ∈ Finset.range (N + 1), h x ^ k) * h x = (1 - h x ^ (N + 1)) * (h x / (1 - h x)) := by
                    rw [← hgs]; field_simp [ne_of_gt h1m]
                  rw [← heq_t]; exact hstep
                have ht : Tendsto (fun N : ℕ => (1 - h x ^ (N + 1)) * (h x / (1 - h x))) atTop (nhds (h x / (1 - h x))) := by
                  have hp : Tendsto (fun N : ℕ => h x ^ (N + 1)) atTop (nhds 0) :=
                    (tendsto_pow_atTop_nhds_zero_of_lt_one (hh_bd x).1 hxB).comp (tendsto_add_atTop_nat 1)
                  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).mul_const (h x / (1 - h x))
                exact le_of_tendsto ht (Eventually.of_forall hle_L)
              exact le_trans hfin (le_of_eq (hLeq.symm.trans (nnSup_range_congr fun _ => by convert rfl)))
            · exact le_trans (le_posInf _) (le_of_eq (heq.symm.trans (nnSup_range_congr fun _ => by convert rfl)))
          · simp only [nnSeqSup, gN, TINT_DEF_00024_nnIndicator, if_neg (fun h' : x ∈ E ∩ B => hxB h'.2), if_pos hxE, zero_mul, mul_one, f, if_neg hxB]
            exact le_antisymm (nnSup_le fun _ ⟨_, hN⟩ => by rw [← hN]) (zero_le _)
        · simp only [nnSeqSup, gN, TINT_DEF_00024_nnIndicator, if_neg (fun h' : x ∈ E ∩ B => hxE h'.1), if_neg hxE, zero_mul, mul_zero]
          exact le_antisymm (nnSup_le fun _ ⟨_, hN⟩ => by rw [← hN]) (zero_le _)
    have hmct_l := TINT_THM_00029_monotone_convergence ν _ hlhs_m hlhs_le
    have hmct_r := TINT_THM_00029_monotone_convergence μ _ (fun N => nnMeasurable_mul (hgN_m N) hhm_nn)
      (fun N x => mul_le_mul' (hgN_le N x) (le_refl _))
    rw [hsup_l, nnIntegral_indicator_eq ν hEB] at hmct_l
    rw [hsup_r] at hmct_r
    change TINT_DEF_00026_nnIntegral μ (fun x => f x * TINT_DEF_00024_nnIndicator E x) = ν (E ∩ B)
    rw [hmct_r.2, hmct_l.2]; exact nnSup_range_congr fun N => (hstep N).symm
  refine ⟨νa, νs, f, ?_, ?_, ?_, ?_, ?_, ⟨hf_m, fun E _ => rfl⟩, ?_⟩
  · change νa Set.univ < posInf; rw [hνa_eq Set.univ M.univ_mem]
    exact lt_of_le_of_lt (measure_le_univ_rn ν (M.inter_mem M.univ_mem hB_m)) hν
  · change ν (Set.univ ∩ A) < posInf; exact lt_of_le_of_lt (measure_le_univ_rn ν (M.inter_mem M.univ_mem hA_m)) hν
  · intro E hE; rw [hνa_eq E hE]
    change ν (E ∩ B) + ν (E ∩ A) = ν E
    rw [add_comm, ← TINT_PRO_00026_union_disjoint ν (M.inter_mem hE hA_m) (M.inter_mem hE hB_m)
          (hAB.mono Set.inter_subset_right Set.inter_subset_right),
        ← Set.inter_union_distrib_left, hABU, Set.inter_univ]
  · intro E hE hμ0; exact (TINT_PRO_00032_mono_homog_null μ f f).2.2.2 E hE hμ0
  · exact ⟨A, B, hA_m, hB_m, hAB, hABU, by change ν (B ∩ A) = 0; rw [hAB.symm.inter_eq, ν.empty], hμA0⟩
  · rw [← nnIntegralOn_univ μ f]; change νa Set.univ < posInf; rw [hνa_eq Set.univ M.univ_mem]
    exact lt_of_le_of_lt (measure_le_univ_rn ν (M.inter_mem M.univ_mem hB_m)) hν

/-- `TINT-THM-00061` (Demostración 2 — directa variacional, sin espacios de Hilbert):
maximizar `∫ g dμ` sobre `ℱ = {g ≥ 0 medible : ∀ E, ∫_E g dμ ≤ ν(E)}`. -/
theorem TINT_THM_00061_lebesgue_radon_nikodym_variational {X : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} (μ ν : TINT_DEF_00020_Measure M)
    (hμ : TINT_DEF_00020_IsFinite μ) (hν : TINT_DEF_00020_IsFinite ν) :
    ∃ (νa νs : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_NNExtReal),
      TINT_DEF_00020_IsFinite νa ∧
      TINT_DEF_00020_IsFinite νs ∧
      (∀ E ∈ M.sets, νa E + νs E = ν E) ∧
      TINT_DEF_00049_AbsCont νa μ ∧
      TINT_DEF_00048_MutuallySingular νs μ ∧
      TINT_DEF_00049_IsRNDerivPos νa μ f ∧
      TINT_DEF_00026_nnIntegral μ f < posInf := by
  let ℱ : Set (X → TINT_DEF_00015_NNExtReal) := { g |
    TINT_DEF_00023_NNMeasurable M g ∧ ∀ E ∈ M.sets, TINT_DEF_00026_nnIntegralOn μ E g ≤ ν E }
  have h0_mem : (fun _ : X => (0 : TINT_DEF_00015_NNExtReal)) ∈ ℱ :=
    ⟨nnMeasurable_const_rn M 0, fun E _ => by
      change TINT_DEF_00026_nnIntegral μ (fun x => 0 * TINT_DEF_00024_nnIndicator E x) ≤ ν E
      simp_rw [zero_mul]; rw [nnIntegral_zero_eq μ]; exact zero_le _⟩
  have hmax_mem : ∀ {g1 g2}, g1 ∈ ℱ → g2 ∈ ℱ → (fun x => max (g1 x) (g2 x)) ∈ ℱ := by
    rintro g1 g2 ⟨h1m, h1le⟩ ⟨h2m, h2le⟩
    have hm_max : TINT_DEF_00023_NNMeasurable M (fun x => max (g1 x) (g2 x)) := by
      have hm := (TINT_PRO_00030_algebra M h1m h2m).2.2.2.2.2.2.1
      have heq : ∀ x, (max (g1 x) (g2 x)).toExtReal = max (g1 x).toExtReal (g2 x).toExtReal := fun x => by
        cases h1 : g1 x <;> cases h2 : g2 x <;> (simp [toExtReal, max_def]; try (split_ifs <;> rfl))
      intro r; convert hm r using 1; ext x; simp only [Set.mem_setOf_eq, heq x]
    refine ⟨hm_max, fun E hE => ?_⟩
    let E1 := E ∩ { x | g2 x ≤ g1 x }
    let E2 := E \ E1
    have hE1_m : E1 ∈ M.sets := M.inter_mem hE (nnMeasurable_le_set_rn h2m h1m)
    have hE2_m : E2 ∈ M.sets := M.sdiff_mem hE hE1_m
    have hU : E = E1 ∪ E2 := (Set.union_sdiff_cancel Set.inter_subset_left).symm
    have hpt : (fun x => max (g1 x) (g2 x) * TINT_DEF_00024_nnIndicator E x) =
        fun x => g1 x * TINT_DEF_00024_nnIndicator E1 x + g2 x * TINT_DEF_00024_nnIndicator E2 x := by
      funext x; by_cases hxE : x ∈ E
      · by_cases hx1 : g2 x ≤ g1 x
        · simp [E1, E2, TINT_DEF_00024_nnIndicator, hxE, hx1]
        · simp [E1, E2, TINT_DEF_00024_nnIndicator, hxE, hx1, max_eq_right (le_of_not_ge hx1)]
      · simp [E1, E2, TINT_DEF_00024_nnIndicator, hxE]
    change TINT_DEF_00026_nnIntegral μ _ ≤ ν E
    rw [hpt, (TINT_COR_00007_add_and_linear μ
          (nnMeasurable_mul h1m (nnMeasurable_nnIndicator hE1_m))
          (nnMeasurable_mul h2m (nnMeasurable_nnIndicator hE2_m))).1,
        hU, TINT_PRO_00026_union_disjoint ν hE1_m hE2_m disjoint_sdiff_self_right]
    exact add_le_add' (h1le E1 hE1_m) (h2le E2 hE2_m)
  let vals : Set TINT_DEF_00015_NNExtReal := { r | ∃ g ∈ ℱ, r = TINT_DEF_00026_nnIntegral μ g }
  let S := TINT_PRO_00023_nnSup vals
  have hS_le : S ≤ ν Set.univ := nnSup_le fun _ ⟨g, hg, he⟩ => by
    rw [he, ← nnIntegralOn_univ μ g]; exact hg.2 Set.univ M.univ_mem
  have hS_fin : S < posInf := lt_of_le_of_lt hS_le hν
  obtain ⟨sR, hsR, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hS_fin
  have hpick : ∀ k : ℕ, ∃ g ∈ ℱ, finite (max (sR - 1 / ((k : ℝ) + 1)) 0) (le_max_right _ _) ≤ TINT_DEF_00026_nnIntegral μ g := by
    intro k
    by_cases hs0 : sR = 0
    · exact ⟨fun _ => 0, h0_mem, by
        rw [nnIntegral_zero_eq μ]
        have hmx : max (sR - 1 / ((k : ℝ) + 1)) 0 = 0 := by
          rw [hs0]; exact max_eq_right (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
        exact le_of_eq (ext_finite hmx)⟩
    · have hlt : finite (max (sR - 1 / ((k : ℝ) + 1)) 0) (le_max_right _ _) < S := by
        rw [hSeq]; show max (sR - 1 / ((k : ℝ) + 1)) 0 < sR
        exact max_lt (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
                     (lt_of_le_of_ne hsR (Ne.symm hs0))
      obtain ⟨_, ⟨g, hg, hge⟩, hglt⟩ := exists_lt_of_lt_nnSup hlt
      exact ⟨g, hg, le_of_lt (hge ▸ hglt)⟩
  choose gn hgn_mem hgn_ge using hpick
  let fn : ℕ → X → TINT_DEF_00015_NNExtReal := fun k =>
    Nat.rec (gn 0) (fun j acc x => max (acc x) (gn (j + 1) x)) k
  have hfn_mem : ∀ k, fn k ∈ ℱ := fun k => by
    induction k with
    | zero => exact hgn_mem 0
    | succ k ih => exact hmax_mem ih (hgn_mem (k + 1))
  have hfn_mono : ∀ k x, fn k x ≤ fn (k + 1) x := fun k x => le_max_left _ _
  have hgn_le_fn : ∀ k x, gn k x ≤ fn k x := fun k x => by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let f : X → TINT_DEF_00015_NNExtReal := nnSeqSup fn
  have hf_m : TINT_DEF_00023_NNMeasurable M f := nnMeasurable_nnSeqSup fn (fun k => (hfn_mem k).1)
  have hf_le_ν : ∀ E ∈ M.sets, TINT_DEF_00026_nnIntegralOn μ E f ≤ ν E := fun E hE => by
    have hmct := TINT_THM_00029_monotone_convergence μ
      (fun k x => fn k x * TINT_DEF_00024_nnIndicator E x)
      (fun k => nnMeasurable_mul (hfn_mem k).1 (nnMeasurable_nnIndicator hE))
      (fun k x => mul_le_mul' (hfn_mono k x) (le_refl _))
    have hsup : nnSeqSup (fun k x => fn k x * TINT_DEF_00024_nnIndicator E x) =
        fun x => f x * TINT_DEF_00024_nnIndicator E x := by
      funext x; by_cases hx : x ∈ E
      · simp [nnSeqSup, TINT_DEF_00024_nnIndicator, hx, f]
      · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
        exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; exact le_refl 0)) (zero_le _)
    rw [hsup] at hmct
    change TINT_DEF_00026_nnIntegral μ _ ≤ ν E; rw [hmct.2]
    exact nnSup_le fun _ ⟨k, hke⟩ => hke ▸ (hfn_mem k).2 E hE
  have hf_eq_S : TINT_DEF_00026_nnIntegral μ f = S := by
    refine le_antisymm (le_nnSup ⟨f, ⟨hf_m, hf_le_ν⟩, rfl⟩) ?_
    have hmct := TINT_THM_00029_monotone_convergence μ fn (fun k => (hfn_mem k).1) hfn_mono
    rw [hmct.2, hSeq]
    rcases lt_or_eq_of_le (le_posInf (TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral μ (fn k)))) with hlt | heq
    · obtain ⟨L, _, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
      rw [hLeq]; show sR ≤ L
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have h1 : finite (max (sR - 1 / ((k : ℝ) + 1)) 0) (le_max_right _ _) ≤ finite L ‹_› :=
        le_trans (hgn_ge k) (le_trans ((TINT_PRO_00032_mono_homog_null μ _ _).1 (hgn_le_fn k)) (hLeq ▸ le_nnSup ⟨k, rfl⟩))
      have h2 : sR - 1 / ((k : ℝ) + 1) ≤ L := le_trans (le_max_left _ _) h1
      have h3 : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hk]
      linarith
    · rw [heq]; exact le_posInf _
  let νa := densityMeasure μ f hf_m
  have hνa_fin : TINT_DEF_00020_IsFinite νa := by
    change TINT_DEF_00026_nnIntegralOn μ Set.univ f < posInf
    exact lt_of_le_of_lt (hf_le_ν Set.univ M.univ_mem) hν
  let νs : TINT_DEF_00020_Measure M := {
    toFun := fun E => TINT_DEF_00015_NNExtReal.sub (ν E) (νa E)
    empty := by simp [ν.empty, νa.empty, TINT_DEF_00015_NNExtReal.sub]; rfl
    iUnion_disjoint := fun E hE hd => by
      have hU_m := M.iUnion_mem E hE
      have hν_fin_k : ∀ k, ν (E k) < posInf := fun k => lt_of_le_of_lt (measure_le_univ_rn ν (hE k)) hν
      have hνa_fin_k : ∀ k, νa (E k) < posInf := fun k => lt_of_le_of_lt (measure_le_univ_rn νa (hE k)) hνa_fin
      have hν_fin_U : ν (⋃ k, E k) < posInf := lt_of_le_of_lt (measure_le_univ_rn ν hU_m) hν
      have hνa_fin_U : νa (⋃ k, E k) < posInf := lt_of_le_of_lt (measure_le_univ_rn νa hU_m) hνa_fin
      have hle_k : ∀ k, νa (E k) ≤ ν (E k) := fun k => hf_le_ν (E k) (hE k)
      have htoR_sum : ∀ (σ : TINT_DEF_00020_Measure M), TINT_DEF_00020_IsFinite σ →
          HasSum (fun k => (σ (E k)).toReal) (σ (⋃ k, E k)).toReal := fun σ hσ => by
        have hσk : ∀ k, σ (E k) < posInf := fun k => lt_of_le_of_lt (measure_le_univ_rn σ (hE k)) hσ
        have hσU : σ (⋃ k, E k) < posInf := lt_of_le_of_lt (measure_le_univ_rn σ hU_m) hσ
        have hfeq : (fun k => σ (E k)) = fun k => finite (σ (E k)).toReal (TINT_DEF_00015_NNExtReal.toReal_nonneg _) :=
          funext fun k => by obtain ⟨r, _, hre⟩ := (lt_posInf_iff_exists_finite _).mp (hσk k); simp [hre]
        have hsm : Summable (fun k => (σ (E k)).toReal) :=
          summable_of_sum_range_le (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) (c := (σ (⋃ k, E k)).toReal) fun N => by
            cases N with
            | zero => simp [TINT_DEF_00015_NNExtReal.toReal_nonneg]
            | succ N =>
              have hle := TINT_DEF_00016_partialSum_le_extSeries (fun k => σ (E k)) N
              rw [← σ.iUnion_disjoint E hE hd, hfeq, partialSum_fin_eq (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) N] at hle
              exact toReal_le_toReal hσU hle
        have := σ.iUnion_disjoint E hE hd
        rw [hfeq, extSeries_hasSum_nn (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) hsm.hasSum] at this
        rw [← (congrArg TINT_DEF_00015_NNExtReal.toReal this).symm]; exact hsm.hasSum
      have hseq : (fun k => TINT_DEF_00015_NNExtReal.sub (ν (E k)) (νa (E k))) =
          fun k => finite ((ν (E k)).toReal - (νa (E k)).toReal)
            (sub_nonneg.mpr (toReal_le_toReal (hν_fin_k k) (hle_k k))) :=
        funext fun k => by
          obtain ⟨ra, _, rae⟩ := (lt_posInf_iff_exists_finite _).mp (hν_fin_k k)
          obtain ⟨rb, _, rbe⟩ := (lt_posInf_iff_exists_finite _).mp (hνa_fin_k k)
          simp only [rae, rbe, TINT_DEF_00015_NNExtReal.sub, TINT_DEF_00015_NNExtReal.toReal]
          exact ofReal_of_nonneg (sub_nonneg.mpr (by
            have hle := hle_k k; rw [rae, rbe] at hle; exact hle))
      have hsub_sum : HasSum (fun k => (ν (E k)).toReal - (νa (E k)).toReal) ((ν (⋃ k, E k)).toReal - (νa (⋃ k, E k)).toReal) :=
        (htoR_sum ν hν).sub (htoR_sum νa hνa_fin)
      rw [hseq, extSeries_hasSum_nn _ hsub_sum]
      obtain ⟨ra, _, rae⟩ := (lt_posInf_iff_exists_finite _).mp hν_fin_U
      obtain ⟨rb, _, rbe⟩ := (lt_posInf_iff_exists_finite _).mp hνa_fin_U
      simp only [rae, rbe, TINT_DEF_00015_NNExtReal.sub, TINT_DEF_00015_NNExtReal.toReal]
      exact ofReal_of_nonneg (sub_nonneg.mpr (by
        have hle : νa (⋃ k, E k) ≤ ν (⋃ k, E k) := hf_le_ν (⋃ k, E k) hU_m
        rw [rae, rbe] at hle; exact hle))
  }
  have hνs_fin : TINT_DEF_00020_IsFinite νs := by
    change TINT_DEF_00015_NNExtReal.sub (ν Set.univ) (νa Set.univ) < posInf
    obtain ⟨ra, _, rae⟩ := (lt_posInf_iff_exists_finite _).mp hν
    obtain ⟨rb, _, rbe⟩ := (lt_posInf_iff_exists_finite _).mp hνa_fin
    rw [rae, rbe]; exact finite_lt_posInf _ _
  have hsum : ∀ E ∈ M.sets, νa E + νs E = ν E := fun E hE =>
    add_sub_cancel_of_le (hf_le_ν E hE) (lt_of_le_of_lt (measure_le_univ_rn νa hE) hνa_fin)
  -- `νs ⊥ μ` aplicando descomposición de Hahn a `νs - (1/(n+1)) μ`
  have hsing_n : ∀ n : ℕ, ∃ An Bn : Set X, An ∈ M.sets ∧ Bn ∈ M.sets ∧ Disjoint An Bn ∧
      An ∪ Bn = Set.univ ∧ μ An = 0 ∧ νs Bn ≤ ofReal (1 / ((n : ℝ) + 1)) * μ Bn := by
    intro n
    let ε := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let εμ := densityMeasure μ (fun _ => ofReal ε) (nnMeasurable_const_rn M _)
    have hεμ_val : ∀ E ∈ M.sets, εμ E = ofReal ε * μ E := fun E hE => by
      change TINT_DEF_00026_nnIntegral μ (fun x => ofReal ε * TINT_DEF_00024_nnIndicator E x) = _
      rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator E) (TINT_DEF_00024_nnIndicator E)).2.2.1 ε (le_of_lt hε), nnIntegral_indicator_eq μ hE]
    have hεμ_fin : TINT_DEF_00020_IsFinite εμ := by
      unfold TINT_DEF_00020_IsFinite
      rw [hεμ_val Set.univ M.univ_mem, ofReal_of_nonneg (le_of_lt hε)]
      obtain ⟨r, _, hre⟩ := (lt_posInf_iff_exists_finite _).mp hμ
      rw [hre]; exact finite_lt_posInf _ _
    let σ := signedOfPosFin νs εμ hεμ_fin
    obtain ⟨P, N, hPN⟩ := (TINT_THM_00059_hahn_decomposition σ).1
    have hμP0 : μ P = 0 := by
      by_contra hne
      have hμP_pos : 0 < μ P := lt_of_le_of_ne (zero_le _) (Ne.symm hne)
      let f' : X → TINT_DEF_00015_NNExtReal := fun x => f x + ofReal ε * TINT_DEF_00024_nnIndicator P x
      have hf'_m : TINT_DEF_00023_NNMeasurable M f' :=
        nnMeasurable_add hf_m (nnMeasurable_mul (nnMeasurable_const_rn M _) (nnMeasurable_nnIndicator hPN.1.1))
      have hf'_mem : f' ∈ ℱ := ⟨hf'_m, fun E hE => by
        change TINT_DEF_00026_nnIntegral μ (fun x => (f x + ofReal ε * TINT_DEF_00024_nnIndicator P x) * TINT_DEF_00024_nnIndicator E x) ≤ ν E
        have hpt : (fun x => (f x + ofReal ε * TINT_DEF_00024_nnIndicator P x) * TINT_DEF_00024_nnIndicator E x) =
            fun x => f x * TINT_DEF_00024_nnIndicator E x + ofReal ε * TINT_DEF_00024_nnIndicator (E ∩ P) x :=
          funext fun x => by
            by_cases hxE : x ∈ E <;> by_cases hxP : x ∈ P <;>
              simp [TINT_DEF_00024_nnIndicator, hxE, hxP]
        rw [hpt, (TINT_COR_00007_add_and_linear μ
              (nnMeasurable_mul hf_m (nnMeasurable_nnIndicator hE))
              (nnMeasurable_mul (nnMeasurable_const_rn M _) (nnMeasurable_nnIndicator (M.inter_mem hE hPN.1.1)))).1,
            (TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator (E ∩ P)) (TINT_DEF_00024_nnIndicator (E ∩ P))).2.2.1 ε (le_of_lt hε),
            nnIntegral_indicator_eq μ (M.inter_mem hE hPN.1.1)]
        have hpos_EP : TINT_DEF_00015_ExtReal.finite 0 ≤ σ (E ∩ P) :=
          hPN.1.2 (E ∩ P) (M.inter_mem hE hPN.1.1) Set.inter_subset_right
        have hle_EP : ofReal ε * μ (E ∩ P) ≤ νs (E ∩ P) := by
          rw [← hεμ_val (E ∩ P) (M.inter_mem hE hPN.1.1)]
          obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn νs (M.inter_mem hE hPN.1.1)) hνs_fin)
          obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn εμ (M.inter_mem hE hPN.1.1)) hεμ_fin)
          change TINT_DEF_00015_ExtReal.finite 0 ≤ match νs (E ∩ P) with | posInf => .posInf | finite rp _ => .finite (rp - (εμ (E ∩ P)).toReal) at hpos_EP
          rw [hr1, hr2] at hpos_EP ⊢
          show r2 ≤ r1; linarith [show 0 ≤ r1 - r2 from hpos_EP]
        calc νa E + ofReal ε * μ (E ∩ P)
            ≤ νa E + νs (E ∩ P) := add_le_add' (le_refl _) hle_EP
          _ ≤ νa E + νs E := add_le_add' (le_refl _) (measure_mono_rn νs (M.inter_mem hE hPN.1.1) hE Set.inter_subset_left)
          _ = ν E := hsum E hE⟩
      have hgt_S : S < TINT_DEF_00026_nnIntegral μ f' := by
        rw [← hf_eq_S, (TINT_COR_00007_add_and_linear μ hf_m
              (nnMeasurable_mul (nnMeasurable_const_rn M _) (nnMeasurable_nnIndicator hPN.1.1))).1,
            (TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator P) (TINT_DEF_00024_nnIndicator P)).2.2.1 ε (le_of_lt hε),
            nnIntegral_indicator_eq μ hPN.1.1]
        obtain ⟨rf, _, hrf⟩ := (lt_posInf_iff_exists_finite _).mp (hf_eq_S ▸ hS_fin)
        obtain ⟨rP, _, hrP⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μ hPN.1.1) hμ)
        rw [hrP] at hμP_pos
        rw [hrf, hrP, ofReal_of_nonneg (le_of_lt hε)]
        show rf < rf + ε * rP; nlinarith [show 0 < rP from hμP_pos]
      exact absurd (le_nnSup (A := vals) ⟨f', hf'_mem, rfl⟩) (not_le_of_gt hgt_S)
    have hνs_N : νs N ≤ ofReal ε * μ N := by
      have hneg_N : σ N ≤ TINT_DEF_00015_ExtReal.finite 0 := hPN.2.1.2 N hPN.2.1.1 Set.Subset.rfl
      rw [← hεμ_val N hPN.2.1.1]
      obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn νs hPN.2.1.1) hνs_fin)
      obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn εμ hPN.2.1.1) hεμ_fin)
      change (match νs N with | posInf => TINT_DEF_00015_ExtReal.posInf | finite rp _ => TINT_DEF_00015_ExtReal.finite (rp - (εμ N).toReal)) ≤ TINT_DEF_00015_ExtReal.finite 0 at hneg_N
      rw [hr1, hr2] at hneg_N ⊢
      show r1 ≤ r2; linarith [show r1 - r2 ≤ 0 from hneg_N]
    exact ⟨P, N, hPN.1.1, hPN.2.1.1, hPN.2.2.1, hPN.2.2.2, hμP0, hνs_N⟩
  choose An Bn hAn hBn hABn hUn hμAn hνsBn using hsing_n
  let A := ⋃ n, An n
  let B := ⋂ n, Bn n
  have hAm : A ∈ M.sets := M.iUnion_mem An hAn
  have hBm : B ∈ M.sets := M.iInter_mem Bn hBn
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB => by
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxA
    exact Set.disjoint_left.mp (hABn n) hxn (Set.mem_iInter.mp hxB n)
  have hABU : A ∪ B = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_iUnion, Set.mem_iInter]
    by_cases hex : ∃ n, x ∈ An n
    · exact Or.inl hex
    · push Not at hex; exact Or.inr fun n => (Set.eq_univ_iff_forall.mp (hUn n) x).resolve_left (hex n)
  have hμA0 : μ A = 0 := measure_null_iUnion_rn μ An hAn hμAn
  have hνsB0 : νs B = 0 := by
    obtain ⟨rB, hrB, hrBe⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn νs hBm) hνs_fin)
    obtain ⟨rμ, _, hrμe⟩ := (lt_posInf_iff_exists_finite _).mp hμ
    rw [hrBe]
    refine ext_finite (le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) hrB)
    obtain ⟨n, hn⟩ := exists_nat_gt (rμ / δ)
    have hle := le_trans (measure_mono_rn νs hBm (hBn n) (Set.iInter_subset Bn n))
      (le_trans (hνsBn n) (mul_le_mul' (le_refl _) (measure_le_univ_rn μ (hBn n))))
    rw [hrBe, hrμe, ofReal_of_nonneg (by positivity)] at hle
    have h1 : rB ≤ (1 / ((n : ℝ) + 1)) * rμ := hle
    have h2 : (1 / ((n : ℝ) + 1)) * rμ ≤ δ := by
      have hn' : rμ < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
      calc (1 / ((n : ℝ) + 1)) * rμ = rμ / ((n : ℝ) + 1) := by ring
        _ ≤ δ := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
    linarith
  exact ⟨νa, νs, f, hνa_fin, hνs_fin, hsum,
    fun E hE hμ0 => (TINT_PRO_00032_mono_homog_null μ f f).2.2.2 E hE hμ0,
    ⟨A, B, hAm, hBm, hAB, hABU, hνsB0, hμA0⟩,
    ⟨hf_m, fun E _ => rfl⟩,
    by rw [hf_eq_S]; exact hS_fin⟩

/-! ### `TINT-THM-00062` (§11.4.4): Extensión `σ`-finita, con signo y compleja -/

/-- Extensión `σ`-finita positiva de Lebesgue–Radon–Nikodym (usa la prueba variacional libre de Hilbert). -/
theorem radon_nikodym_pos_sigmaFinite {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ ν : TINT_DEF_00020_Measure M)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν) :
    (∃ (νa νs : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_NNExtReal),
      TINT_DEF_00020_IsSigmaFinite νa ∧
      TINT_DEF_00020_IsSigmaFinite νs ∧
      (∀ E ∈ M.sets, νa E + νs E = ν E) ∧
      TINT_DEF_00049_AbsCont νa μ ∧
      TINT_DEF_00048_MutuallySingular νs μ ∧
      TINT_DEF_00049_IsRNDerivPos νa μ f ∧
      (TINT_DEF_00020_IsFinite ν → TINT_DEF_00026_nnIntegral μ f < posInf)) ∧
    (∀ {νa1 νs1 νa2 νs2 : TINT_DEF_00020_Measure M},
      TINT_DEF_00049_AbsCont νa1 μ → TINT_DEF_00048_MutuallySingular νs1 μ →
      TINT_DEF_00049_AbsCont νa2 μ → TINT_DEF_00048_MutuallySingular νs2 μ →
      (∀ E ∈ M.sets, νa1 E + νs1 E = ν E) →
      (∀ E ∈ M.sets, νa2 E + νs2 E = ν E) →
      ∀ E ∈ M.sets, νa1 E = νa2 E ∧ νs1 E = νs2 E) ∧
    (∀ {νa0 : TINT_DEF_00020_Measure M} {g1 g2 : X → TINT_DEF_00015_NNExtReal},
      TINT_DEF_00020_IsSigmaFinite νa0 →
      TINT_DEF_00049_IsRNDerivPos νa0 μ g1 →
      TINT_DEF_00049_IsRNDerivPos νa0 μ g2 →
      TINT_DEF_00027_AlmostEverywhere μ (fun x => g1 x = g2 x)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Xn, hXm, hXd, hXU, hXf⟩ := common_sigmaFinite_partition μ ν hμ hν
    have hpiece : ∀ n, ∃ (νan νsn : TINT_DEF_00020_Measure M) (fn : X → TINT_DEF_00015_NNExtReal),
        TINT_DEF_00020_IsFinite νan ∧ TINT_DEF_00020_IsFinite νsn ∧
        (∀ E ∈ M.sets, νan E + νsn E = ν (E ∩ Xn n)) ∧
        TINT_DEF_00049_AbsCont νan (restrictMeasure μ (Xn n) (hXm n)) ∧
        TINT_DEF_00048_MutuallySingular νsn (restrictMeasure μ (Xn n) (hXm n)) ∧
        TINT_DEF_00049_IsRNDerivPos νan (restrictMeasure μ (Xn n) (hXm n)) fn := fun n => by
      have hμn : TINT_DEF_00020_IsFinite (restrictMeasure μ (Xn n) (hXm n)) := by
        change μ (Set.univ ∩ Xn n) < posInf; rw [Set.univ_inter]; exact (hXf n).1
      have hνn : TINT_DEF_00020_IsFinite (restrictMeasure ν (Xn n) (hXm n)) := by
        change ν (Set.univ ∩ Xn n) < posInf; rw [Set.univ_inter]; exact (hXf n).2
      obtain ⟨a, s, g, ha, hs, hsum, hac, hsing, hder, _⟩ :=
        TINT_THM_00061_lebesgue_radon_nikodym_variational
          (restrictMeasure μ (Xn n) (hXm n)) (restrictMeasure ν (Xn n) (hXm n)) hμn hνn
      exact ⟨a, s, g, ha, hs, hsum, hac, hsing, hder⟩
    choose νan νsn fn hνan_f hνsn_f hsum_n hac_n hsing_n hder_n using hpiece
    let f : X → TINT_DEF_00015_NNExtReal := fun x =>
      TINT_DEF_00016_extSeries (fun n => fn n x * TINT_DEF_00024_nnIndicator (Xn n) x)
    have hf_m : TINT_DEF_00023_NNMeasurable M f := by
      have heq_f : f = nnSeqSup (fun N x => ∑ n ∈ Finset.range (N + 1), fn n x * TINT_DEF_00024_nnIndicator (Xn n) x) := rfl
      rw [heq_f]
      refine nnMeasurable_nnSeqSup
        (fun N x => ∑ n ∈ Finset.range (N + 1), fn n x * TINT_DEF_00024_nnIndicator (Xn n) x)
        (fun N => by
          induction N with
          | zero => simpa using nnMeasurable_mul (hder_n 0).1 (nnMeasurable_nnIndicator (hXm 0))
          | succ N ih =>
            have : (fun x => ∑ n ∈ Finset.range (N + 2), fn n x * TINT_DEF_00024_nnIndicator (Xn n) x) =
                fun x => (∑ n ∈ Finset.range (N + 1), fn n x * TINT_DEF_00024_nnIndicator (Xn n) x) +
                  fn (N + 1) x * TINT_DEF_00024_nnIndicator (Xn (N + 1)) x :=
              funext fun x => Finset.sum_range_succ _ (N + 1)
            rw [this]
            exact nnMeasurable_add ih (nnMeasurable_mul (hder_n (N + 1)).1 (nnMeasurable_nnIndicator (hXm (N + 1)))))
    have hf_piece : ∀ n x, x ∈ Xn n → f x = fn n x := fun n x hxn => by
      dsimp only [f]
      have hvan : ∀ m, m ≠ n → fn m x * TINT_DEF_00024_nnIndicator (Xn m) x = 0 := fun m hne => by
        have hnot : x ∉ Xn m := fun hxm => Set.disjoint_left.mp (hXd hne) hxm hxn
        simp [TINT_DEF_00024_nnIndicator, hnot]
      have h1 : ∀ N ≥ n, TINT_DEF_00016_partialSum (fun m => fn m x * TINT_DEF_00024_nnIndicator (Xn m) x) N = fn n x := by
        intro N hN; unfold TINT_DEF_00016_partialSum
        rw [Finset.sum_eq_single n]
        · simp [TINT_DEF_00024_nnIndicator, hxn]
        · intro m _ hne; exact hvan m hne
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      refine le_antisymm (nnSup_le fun _ ⟨N, hN_eq⟩ => ?_) (by
        rw [← h1 n le_rfl]; exact TINT_DEF_00016_partialSum_le_extSeries _ n)
      rw [← hN_eq]
      by_cases hN : n ≤ N
      · rw [h1 N hN]
      · unfold TINT_DEF_00016_partialSum
        rw [Finset.sum_eq_zero]
        · exact zero_le _
        · intro m hm; exact hvan m (by have := Finset.mem_range.mp hm; omega)
    let νa := densityMeasure μ f hf_m
    let νs : TINT_DEF_00020_Measure M := {
      toFun := fun E => TINT_DEF_00016_extSeries (fun n => νsn n (E ∩ Xn n))
      empty := by simp [Set.empty_inter, (νsn _).empty, TINT_DEF_00016_extSeries_zero]
      iUnion_disjoint := fun E hE hd => by
        have h1 : ∀ n, νsn n ((⋃ k, E k) ∩ Xn n) =
            TINT_DEF_00016_extSeries (fun k => νsn n (E k ∩ Xn n)) := fun n => by
          rw [Set.iUnion_inter]
          exact (νsn n).iUnion_disjoint (fun k => E k ∩ Xn n) (fun k => M.inter_mem (hE k) (hXm n))
            fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left
        simp_rw [h1]
        exact (TINT_THM_00022_discrete_tonelli (fun n k => νsn n (E k ∩ Xn n)) TINT_THM_00022_cantorEquiv.symm).1
    }
    have hνa_piece : ∀ n, ∀ E ∈ M.sets, νa (E ∩ Xn n) = νan n (E ∩ Xn n) := fun n E hE => by
      have hEX := M.inter_mem hE (hXm n)
      have heq_i : (fun x => f x * TINT_DEF_00024_nnIndicator (E ∩ Xn n) x) =
          fun x => fn n x * TINT_DEF_00024_nnIndicator (E ∩ Xn n) x := funext fun x => by
        by_cases hx : x ∈ E ∩ Xn n
        · simp [TINT_DEF_00024_nnIndicator, hx, hf_piece n x hx.2]
        · simp [TINT_DEF_00024_nnIndicator, hx]
      change TINT_DEF_00026_nnIntegral μ _ = _
      rw [heq_i, (hder_n n).2 (E ∩ Xn n) hEX]
      change _ = TINT_DEF_00026_nnIntegral (restrictMeasure μ (Xn n) (hXm n))
        (fun x => fn n x * TINT_DEF_00024_nnIndicator (E ∩ Xn n) x)
      rw [nnIntegral_restrictMeasure μ (hXm n) (nnMeasurable_mul (hder_n n).1 (nnMeasurable_nnIndicator hEX))]
      congr 1; funext x; by_cases hx : x ∈ E ∩ Xn n
      · simp [TINT_DEF_00024_nnIndicator, hx, hx.2]
      · simp [TINT_DEF_00024_nnIndicator, hx]
    have hνs_piece : ∀ n, ∀ E ∈ M.sets, νs (E ∩ Xn n) = νsn n (E ∩ Xn n) := fun n E _ => by
      change TINT_DEF_00016_extSeries (fun m => νsn m (E ∩ Xn n ∩ Xn m)) = νsn n (E ∩ Xn n)
      have hvan : ∀ m, m ≠ n → νsn m (E ∩ Xn n ∩ Xn m) = 0 := fun m hne => by
        have hem : E ∩ Xn n ∩ Xn m = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨⟨_, h1⟩, h2⟩ =>
          Set.disjoint_left.mp (hXd hne) h2 h1
        rw [hem, (νsn m).empty]
      rw [extSeries_eq_finset_sum_of_vanish (m := n + 1) (fun m hm => hvan m (by omega)),
          Finset.sum_eq_single n]
      · rw [Set.inter_assoc, Set.inter_self]
      · intro m _ hne; exact hvan m hne
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    have hνa_sf : TINT_DEF_00020_IsSigmaFinite νa :=
      ⟨Xn, hXm, hXU, fun n => by
        have h := hνa_piece n Set.univ M.univ_mem; rw [Set.univ_inter] at h
        rw [h]; exact lt_of_le_of_lt (measure_le_univ_rn (νan n) (hXm n)) (hνan_f n)⟩
    have hνs_sf : TINT_DEF_00020_IsSigmaFinite νs :=
      ⟨Xn, hXm, hXU, fun n => by
        have h := hνs_piece n Set.univ M.univ_mem; rw [Set.univ_inter] at h
        rw [h]; exact lt_of_le_of_lt (measure_le_univ_rn (νsn n) (hXm n)) (hνsn_f n)⟩
    have hsum : ∀ E ∈ M.sets, νa E + νs E = ν E := fun E hE => by
      have hU : E = ⋃ n, E ∩ Xn n := by rw [← Set.inter_iUnion, hXU, Set.inter_univ]
      have hd : Pairwise (Disjoint on fun n => E ∩ Xn n) := fun i j hij =>
        (hXd hij).mono Set.inter_subset_right Set.inter_subset_right
      conv_lhs => rw [hU]
      conv_rhs => rw [hU]
      rw [νa.iUnion_disjoint _ (fun n => M.inter_mem hE (hXm n)) hd,
          νs.iUnion_disjoint _ (fun n => M.inter_mem hE (hXm n)) hd,
          ν.iUnion_disjoint _ (fun n => M.inter_mem hE (hXm n)) hd,
          ← TINT_THM_00022_add]
      congr 1; funext n
      rw [hνa_piece n E hE, hνs_piece n E hE, hsum_n n (E ∩ Xn n) (M.inter_mem hE (hXm n)),
          Set.inter_assoc, Set.inter_self]
    have hsing : TINT_DEF_00048_MutuallySingular νs μ := by
      choose An Bn hAn hBn hABn hUn hνsnB hμnA using hsing_n
      let A := ⋃ n, An n ∩ Xn n
      let B := Aᶜ
      have hAm : A ∈ M.sets := M.iUnion_mem _ fun n => M.inter_mem (hAn n) (hXm n)
      refine ⟨A, B, hAm, M.compl_mem hAm, disjoint_compl_right, Set.union_compl_self A, ?_, ?_⟩
      · change TINT_DEF_00016_extSeries (fun n => νsn n (B ∩ Xn n)) = 0
        have hz : ∀ n, νsn n (B ∩ Xn n) = 0 := fun n =>
          le_antisymm (le_trans (measure_mono_rn (νsn n) (M.inter_mem (M.compl_mem hAm) (hXm n)) (hBn n)
            fun x ⟨hxB, hxn⟩ => (Set.eq_univ_iff_forall.mp (hUn n) x).resolve_left fun hxa =>
              hxB (Set.mem_iUnion.mpr ⟨n, hxa, hxn⟩)) (le_of_eq (hνsnB n))) (zero_le _)
        simp_rw [hz]; exact TINT_DEF_00016_extSeries_zero
      · exact measure_null_iUnion_rn μ (fun n => An n ∩ Xn n)
          (fun n => M.inter_mem (hAn n) (hXm n)) hμnA
    refine ⟨νa, νs, f, hνa_sf, hνs_sf, hsum,
      fun E hE hμ0 => (TINT_PRO_00032_mono_homog_null μ f f).2.2.2 E hE hμ0,
      hsing, ⟨hf_m, fun _ _ => rfl⟩, fun hνf => by
        rw [← nnIntegralOn_univ μ f]
        exact lt_of_le_of_lt (by rw [← hsum Set.univ M.univ_mem]; exact nn_le_add_right_rn _ _) hνf⟩
  · intro νa1 νs1 νa2 νs2 ha1 hs1 ha2 hs2 h1 h2 E hE
    obtain ⟨Xn, hXm, hXd, hXU, hXf⟩ := common_sigmaFinite_partition μ ν hμ hν
    have hpiece_eq : ∀ n, νa1 (E ∩ Xn n) = νa2 (E ∩ Xn n) ∧ νs1 (E ∩ Xn n) = νs2 (E ∩ Xn n) := fun n => by
      have hμn : TINT_DEF_00020_IsFinite (restrictMeasure μ (Xn n) (hXm n)) := by
        change μ (Set.univ ∩ Xn n) < posInf; rw [Set.univ_inter]; exact (hXf n).1
      have hνn : TINT_DEF_00020_IsFinite (restrictMeasure ν (Xn n) (hXm n)) := by
        change ν (Set.univ ∩ Xn n) < posInf; rw [Set.univ_inter]; exact (hXf n).2
      have hsing_r : ∀ {τ : TINT_DEF_00020_Measure M}, TINT_DEF_00048_MutuallySingular τ μ →
          TINT_DEF_00048_MutuallySingular (restrictMeasure τ (Xn n) (hXm n)) (restrictMeasure μ (Xn n) (hXm n)) :=
        fun {τ} ⟨A, B, hA, hB, hd, hU, hτB, hμA⟩ =>
          ⟨A, B, hA, hB, hd, hU,
            le_antisymm (le_trans (measure_mono_rn τ (M.inter_mem hB (hXm n)) hB Set.inter_subset_left) (le_of_eq hτB)) (zero_le _),
            le_antisymm (le_trans (measure_mono_rn μ (M.inter_mem hA (hXm n)) hA Set.inter_subset_left) (le_of_eq hμA)) (zero_le _)⟩
      exact (TINT_THM_00061_lebesgue_radon_nikodym_unique
        (restrictMeasure μ (Xn n) (hXm n)) (restrictMeasure ν (Xn n) (hXm n)) hμn hνn
        (νa := restrictMeasure νa1 (Xn n) (hXm n)) (νs := restrictMeasure νs1 (Xn n) (hXm n))
        (νa' := restrictMeasure νa2 (Xn n) (hXm n)) (νs' := restrictMeasure νs2 (Xn n) (hXm n))
        (fun F hF h0 => ha1 (F ∩ Xn n) (M.inter_mem hF (hXm n)) h0) (hsing_r hs1)
        (fun F hF h0 => ha2 (F ∩ Xn n) (M.inter_mem hF (hXm n)) h0) (hsing_r hs2)
        (fun F hF => h1 (F ∩ Xn n) (M.inter_mem hF (hXm n)))
        (fun F hF => h2 (F ∩ Xn n) (M.inter_mem hF (hXm n)))).1 E hE
    have hU : E = ⋃ n, E ∩ Xn n := by rw [← Set.inter_iUnion, hXU, Set.inter_univ]
    have hd : Pairwise (Disjoint on fun n => E ∩ Xn n) := fun i j hij =>
      (hXd hij).mono Set.inter_subset_right Set.inter_subset_right
    constructor
    · rw [hU]
      rw [νa1.iUnion_disjoint _ (fun n => M.inter_mem hE (hXm n)) hd,
          νa2.iUnion_disjoint _ (fun n => M.inter_mem hE (hXm n)) hd]
      congr 1; funext n; exact (hpiece_eq n).1
    · rw [hU]
      rw [νs1.iUnion_disjoint _ (fun n => M.inter_mem hE (hXm n)) hd,
          νs2.iUnion_disjoint _ (fun n => M.inter_mem hE (hXm n)) hd]
      congr 1; funext n; exact (hpiece_eq n).2
  · intro νa0 g1 g2 hνa0 hg1 hg2
    obtain ⟨Yn, hYm, _, hYU, hYf⟩ := common_sigmaFinite_partition μ νa0 hμ hνa0
    have hnull_n : ∀ n, ∃ Z ∈ M.sets, μ (Z ∩ Yn n) = 0 ∧ ∀ x ∈ Yn n, x ∉ Z → g1 x = g2 x := fun n => by
      have hμn : TINT_DEF_00020_IsFinite (restrictMeasure μ (Yn n) (hYm n)) := by
        change μ (Set.univ ∩ Yn n) < posInf; rw [Set.univ_inter]; exact (hYf n).1
      have hνn : TINT_DEF_00020_IsFinite (restrictMeasure νa0 (Yn n) (hYm n)) := by
        change νa0 (Set.univ ∩ Yn n) < posInf; rw [Set.univ_inter]; exact (hYf n).2
      have hder_r : ∀ {g : X → TINT_DEF_00015_NNExtReal}, TINT_DEF_00049_IsRNDerivPos νa0 μ g →
          TINT_DEF_00049_IsRNDerivPos (restrictMeasure νa0 (Yn n) (hYm n)) (restrictMeasure μ (Yn n) (hYm n)) g :=
        fun {g} ⟨hgm, hgeq⟩ => ⟨hgm, fun F hF => by
          change νa0 (F ∩ Yn n) = TINT_DEF_00026_nnIntegral (restrictMeasure μ (Yn n) (hYm n))
            (fun x => g x * TINT_DEF_00024_nnIndicator F x)
          rw [nnIntegral_restrictMeasure μ (hYm n) (nnMeasurable_mul hgm (nnMeasurable_nnIndicator hF))]
          rw [hgeq (F ∩ Yn n) (M.inter_mem hF (hYm n))]
          exact congrArg (TINT_DEF_00026_nnIntegral μ) (funext fun x => by
            by_cases hxF : x ∈ F <;> by_cases hxY : x ∈ Yn n <;>
              simp [TINT_DEF_00024_nnIndicator, hxF, hxY])⟩
      let zeroM : TINT_DEF_00020_Measure M := {
        toFun := fun _ => 0, empty := rfl,
        iUnion_disjoint := fun _ _ _ => TINT_DEF_00016_extSeries_zero.symm
      }
      obtain ⟨Z, hZ, h0, hPZ⟩ := (TINT_THM_00061_lebesgue_radon_nikodym_unique
        (restrictMeasure μ (Yn n) (hYm n)) (restrictMeasure νa0 (Yn n) (hYm n)) hμn hνn
        (νa := restrictMeasure νa0 (Yn n) (hYm n)) (νs := zeroM)
        (νa' := restrictMeasure νa0 (Yn n) (hYm n)) (νs' := zeroM)
        (fun F hF hμ0 => by change νa0 (F ∩ Yn n) = 0; rw [hg1.2 (F ∩ Yn n) (M.inter_mem hF (hYm n))]
                            exact (TINT_PRO_00032_mono_homog_null μ g1 g1).2.2.2 _ (M.inter_mem hF (hYm n)) hμ0)
        ⟨∅, Set.univ, M.empty_mem, M.univ_mem, disjoint_bot_left, Set.empty_union _, rfl, by
          change μ (∅ ∩ Yn n) = 0; simp [μ.empty]⟩
        (fun F hF hμ0 => by change νa0 (F ∩ Yn n) = 0; rw [hg1.2 (F ∩ Yn n) (M.inter_mem hF (hYm n))]
                            exact (TINT_PRO_00032_mono_homog_null μ g1 g1).2.2.2 _ (M.inter_mem hF (hYm n)) hμ0)
        ⟨∅, Set.univ, M.empty_mem, M.univ_mem, disjoint_bot_left, Set.empty_union _, rfl, by
          change μ (∅ ∩ Yn n) = 0; simp [μ.empty]⟩
        (fun _ _ => add_zero _) (fun _ _ => add_zero _)).2 (hder_r hg1) (hder_r hg2)
      exact ⟨Z, hZ, h0, fun x _ hx => hPZ x hx⟩
    choose Zn hZn_m hZn_0 hZn_eq using hnull_n
    refine ⟨⋃ n, Zn n ∩ Yn n, M.iUnion_mem _ fun n => M.inter_mem (hZn_m n) (hYm n),
      measure_null_iUnion_rn μ (fun n => Zn n ∩ Yn n) (fun n => M.inter_mem (hZn_m n) (hYm n)) hZn_0,
      fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hYU x)
    exact hZn_eq n x hn fun hz => hx (Set.mem_iUnion.mpr ⟨n, hz, hn⟩)

/-- `TINT-THM-00062`: Teorema general de Lebesgue–Radon–Nikodym para medidas con signo
`σ`-finitas (incluyendo `f ∈ ℒ¹(μ)` y `∫ |f| dμ = |ν_a|(X) ≤ |ν|(X)` cuando `ν` es finita)
y para medidas complejas `λ = ν₁ + i ν₂`. -/
theorem TINT_THM_00062_radon_nikodym_signed_and_complex {X : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} (μ : TINT_DEF_00020_Measure M)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) :
    (∀ (ν : TINT_DEF_00047_SignedMeasure M), TINT_DEF_00047_IsSigmaFiniteSigned ν →
      ∃ (νa νs : TINT_DEF_00047_SignedMeasure M) (f : X → TINT_DEF_00015_ExtReal),
        TINT_DEF_00047_IsSigmaFiniteSigned νa ∧
        TINT_DEF_00047_IsSigmaFiniteSigned νs ∧
        TINT_DEF_00049_AbsContSigned νa μ ∧
        TINT_DEF_00048_MutuallySingularSignedPos νs μ ∧
        TINT_DEF_00049_IsRNDerivSigned νa μ f ∧
        (∀ E ∈ M.sets,
          (νa E = .posInf ∧ ν E = .posInf) ∨
          (νs E = .posInf ∧ ν E = .posInf) ∨
          (∃ r1 r2 : ℝ, νa E = .finite r1 ∧ νs E = .finite r2 ∧ ν E = .finite (r1 + r2))) ∧
        (TINT_DEF_00047_IsFiniteSigned ν →
          TINT_DEF_00028_L1Integrable μ f ∧
          TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f x)) =
            TINT_DEF_00048_totalVarMeasure νa Set.univ ∧
          TINT_DEF_00048_totalVarMeasure νa Set.univ ≤
            TINT_DEF_00048_totalVarMeasure ν Set.univ)) ∧
    (∀ (lam : TINT_PRO_00054_ComplexMeasure M),
      ∃ (νa1 νs1 νa2 νs2 : TINT_DEF_00047_SignedMeasure M) (f1 f2 : X → TINT_DEF_00015_ExtReal),
        TINT_DEF_00049_AbsContSigned νa1 μ ∧ TINT_DEF_00048_MutuallySingularSignedPos νs1 μ ∧
        TINT_DEF_00049_IsRNDerivSigned νa1 μ f1 ∧ TINT_DEF_00028_L1Integrable μ f1 ∧
        TINT_DEF_00049_AbsContSigned νa2 μ ∧ TINT_DEF_00048_MutuallySingularSignedPos νs2 μ ∧
        TINT_DEF_00049_IsRNDerivSigned νa2 μ f2 ∧ TINT_DEF_00028_L1Integrable μ f2 ∧
        (∀ E ∈ M.sets, ∃ r1 r2 : ℝ, νa1 E = .finite r1 ∧ νs1 E = .finite r2 ∧ lam.re.toSigned E = .finite (r1 + r2)) ∧
        (∀ E ∈ M.sets, ∃ r1 r2 : ℝ, νa2 E = .finite r1 ∧ νs2 E = .finite r2 ∧ lam.im.toSigned E = .finite (r1 + r2))) := by
  have hsigned : ∀ (ν : TINT_DEF_00047_SignedMeasure M), TINT_DEF_00047_IsSigmaFiniteSigned ν →
      ∃ (νa νs : TINT_DEF_00047_SignedMeasure M) (f : X → TINT_DEF_00015_ExtReal),
        TINT_DEF_00047_IsSigmaFiniteSigned νa ∧
        TINT_DEF_00047_IsSigmaFiniteSigned νs ∧
        TINT_DEF_00049_AbsContSigned νa μ ∧
        TINT_DEF_00048_MutuallySingularSignedPos νs μ ∧
        TINT_DEF_00049_IsRNDerivSigned νa μ f ∧
        (∀ E ∈ M.sets,
          (νa E = .posInf ∧ ν E = .posInf) ∨
          (νs E = .posInf ∧ ν E = .posInf) ∨
          (∃ r1 r2 : ℝ, νa E = .finite r1 ∧ νs E = .finite r2 ∧ ν E = .finite (r1 + r2))) ∧
        (TINT_DEF_00047_IsFiniteSigned ν →
          TINT_DEF_00028_L1Integrable μ f ∧
          TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f x)) =
            TINT_DEF_00048_totalVarMeasure νa Set.univ ∧
          TINT_DEF_00048_totalVarMeasure νa Set.univ ≤
            TINT_DEF_00048_totalVarMeasure ν Set.univ) := by
    intro ν hν_sf
    have hj := TINT_THM_00060_jordan_decomposition ν
    have hp_sf : TINT_DEF_00020_IsSigmaFinite (TINT_DEF_00048_posVarMeasure ν) := by
      obtain ⟨Xk, hX, hU, hfin⟩ := hj.2.2.2.2.2.1.mp hν_sf
      exact ⟨Xk, hX, hU, fun k => lt_of_le_of_lt (nn_le_add_right_rn _ _) (hfin k)⟩
    have hn_fin : TINT_DEF_00020_IsFinite (TINT_DEF_00048_negVarMeasure ν) := hj.2.1
    have hn_sf : TINT_DEF_00020_IsSigmaFinite (TINT_DEF_00048_negVarMeasure ν) :=
      ⟨fun _ => Set.univ, fun _ => M.univ_mem, Set.iUnion_const _, fun _ => hn_fin⟩
    obtain ⟨⟨νpa, νps, f1, hpa_sf, hps_sf, hp_sum, hpa_ac, hps_s, hpa_der, hf1_lt⟩, _, _⟩ :=
      radon_nikodym_pos_sigmaFinite μ (TINT_DEF_00048_posVarMeasure ν) hμ hp_sf
    obtain ⟨⟨νna, νns, f2, _, _, hn_sum, hna_ac, hns_s, hna_der, hf2_lt⟩, _, _⟩ :=
      radon_nikodym_pos_sigmaFinite μ (TINT_DEF_00048_negVarMeasure ν) hμ hn_sf
    have hna_fin : TINT_DEF_00020_IsFinite νna :=
      lt_of_le_of_lt (by rw [← hn_sum Set.univ M.univ_mem]; exact nn_le_add_right_rn _ _) hn_fin
    have hns_fin : TINT_DEF_00020_IsFinite νns :=
      lt_of_le_of_lt (by rw [← hn_sum Set.univ M.univ_mem]; exact nn_le_add_left_rn _ _) hn_fin
    let νa := signedOfPosFin νpa νna hna_fin
    let νs := signedOfPosFin νps νns hns_fin
    have hf2_fin : TINT_DEF_00026_nnIntegral μ f2 < posInf := hf2_lt hn_fin
    have hf2_ae := (TINT_PRO_00032_zero_and_finite_ae μ hna_der.1).2 hf2_fin
    let f : X → TINT_DEF_00015_ExtReal := fun x =>
      match f1 x with
      | posInf => .posInf
      | finite r1 _ => .finite (r1 - (f2 x).toReal)
    have hf_em : TINT_DEF_00023_ExtMeasurable M f := by
      intro r
      have hEinf : { x | f1 x = posInf } ∈ M.sets := by
        have := (((TINT_PRO_00029_borel_characterization M).1 _).mp hpa_der.1).2.1
        convert this using 1; ext x; simp only [Set.mem_setOf_eq]
        cases h1x : f1 x with
        | posInf => simp [TINT_DEF_00015_NNExtReal.toExtReal]
        | finite r hr => simp [TINT_DEF_00015_NNExtReal.toExtReal]
      have hf_diff_m : TINT_DEF_00023_RealMeasurable M (fun x => (f1 x).toReal - (f2 x).toReal) :=
        realMeasurable_sub (realMeasurable_toReal_nn hpa_der.1) (realMeasurable_toReal_nn hna_der.1)
      have heq : { x | TINT_DEF_00015_ExtReal.finite r < f x } =
          { x | f1 x = posInf } ∪ ({ x | f1 x = posInf }ᶜ ∩ { x | TINT_DEF_00015_ExtReal.finite r < ofRealFun (fun y => (f1 y).toReal - (f2 y).toReal) x }) := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, f]
        cases h1 : f1 x with
        | posInf => exact ⟨fun _ => Or.inl rfl, fun _ => trivial⟩
        | finite r1 hr1 =>
          simp only [ofRealFun, reduceCtorEq, not_false_eq_true, true_and, false_or]
          rw [h1, toReal_finite]
      rw [heq]; exact M.union_mem hEinf (M.inter_mem (M.compl_mem hEinf) (hf_diff_m r))
    have hf_pos_le : ∀ x, extPosPart (f x) ≤ f1 x := fun x => by
      cases h1 : f1 x with
      | posInf => exact le_posInf _
      | finite r1 hr1 =>
        simp only [f, h1, extPosPart_finite]
        rw [ofReal_of_nonneg (le_max_right _ _)]
        show max (r1 - (f2 x).toReal) 0 ≤ r1
        exact max_le (by linarith [TINT_DEF_00015_NNExtReal.toReal_nonneg (f2 x)]) hr1
    have hf_neg_le : ∀ x, extNegPart (f x) ≤ f2 x := fun x => by
      cases h1 : f1 x with
      | posInf => simp [f, h1, extNegPart]
      | finite r1 hr1 =>
        cases h2 : f2 x with
        | posInf => exact le_posInf _
        | finite r2 hr2 =>
          simp only [f, h1, h2, extNegPart_finite, toReal_finite]
          rw [ofReal_of_nonneg (le_max_right _ _)]
          show max (-(r1 - r2)) 0 ≤ r2; exact max_le (by linarith) hr2
    have hfp_m : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (f x)) :=
      (TINT_PRO_00030_algebra M hf_em hf_em).2.2.2.2.1
    have hfn_m : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (f x)) :=
      (TINT_PRO_00030_algebra M hf_em hf_em).2.2.2.2.2.1
    have hfn_fin : TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x)) < posInf :=
      lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ (fun x => extNegPart (f x)) f2).1 hf_neg_le) hf2_fin
    have hrn_diff : ∀ E ∈ M.sets,
        (TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f x)) = posInf ∧ νa E = .posInf) ∨
        (∃ (rp rn : ℝ) (hrp : 0 ≤ rp) (hrn : 0 ≤ rn),
          TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f x)) = finite rp hrp ∧
          TINT_DEF_00026_nnIntegralOn μ E (fun x => extNegPart (f x)) = finite rn hrn ∧
          νa E = .finite (rp - rn)) := fun E hE => by
      have hbal_ae : TINT_DEF_00027_AlmostEverywhere μ (fun x =>
          extPosPart (f x) * TINT_DEF_00024_nnIndicator E x + f2 x * TINT_DEF_00024_nnIndicator E x =
          f1 x * TINT_DEF_00024_nnIndicator E x + extNegPart (f x) * TINT_DEF_00024_nnIndicator E x) :=
        ae_mono hf2_ae fun x hx => by
          by_cases hxE : x ∈ E
          · simp only [TINT_DEF_00024_nnIndicator, if_pos hxE, mul_one]
            cases h1 : f1 x with
            | posInf => simp [f, h1, extPosPart, extNegPart, posInf_add]
            | finite r1 hr1 =>
              obtain ⟨r2, hr2, h2e⟩ := (lt_posInf_iff_exists_finite _).mp hx
              simp only [f, h1, h2e, extPosPart_finite, extNegPart_finite, toReal_finite]
              rw [ofReal_of_nonneg (le_max_right _ _), ofReal_of_nonneg (le_max_right _ _)]
              apply ext_finite
              rcases le_or_gt r2 r1 with h | h
              · rw [max_eq_left (by linarith : 0 ≤ r1 - r2), max_eq_right (by linarith : -(r1 - r2) ≤ 0)]; ring
              · rw [max_eq_right (by linarith : r1 - r2 ≤ 0), max_eq_left (by linarith : 0 ≤ -(r1 - r2))]; ring
          · simp [TINT_DEF_00024_nnIndicator, hxE]
      have hbal : TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f x)) + νna E =
          νpa E + TINT_DEF_00026_nnIntegralOn μ E (fun x => extNegPart (f x)) := by
        rw [hpa_der.2 E hE, hna_der.2 E hE]
        change TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x) * TINT_DEF_00024_nnIndicator E x) +
          TINT_DEF_00026_nnIntegral μ (fun x => f2 x * TINT_DEF_00024_nnIndicator E x) =
          TINT_DEF_00026_nnIntegral μ (fun x => f1 x * TINT_DEF_00024_nnIndicator E x) +
          TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x) * TINT_DEF_00024_nnIndicator E x)
        rw [← (TINT_COR_00007_add_and_linear μ (nnMeasurable_mul hfp_m (nnMeasurable_nnIndicator hE))
                                              (nnMeasurable_mul hna_der.1 (nnMeasurable_nnIndicator hE))).1,
            ← (TINT_COR_00007_add_and_linear μ (nnMeasurable_mul hpa_der.1 (nnMeasurable_nnIndicator hE))
                                              (nnMeasurable_mul hfn_m (nnMeasurable_nnIndicator hE))).1]
        exact (TINT_PRO_00032_ae_invariance μ).2 hbal_ae
      have hnaE_f : νna E < posInf := lt_of_le_of_lt (measure_le_univ_rn νna hE) hna_fin
      have hfnE_f : TINT_DEF_00026_nnIntegralOn μ E (fun x => extNegPart (f x)) < posInf :=
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ (fun x => extNegPart (f x)) (fun x => extNegPart (f x))).2.1 E Set.univ (Set.subset_univ _))
          (by rwa [nnIntegralOn_univ])
      cases hp : TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f x)) with
      | posInf =>
        left; refine ⟨rfl, ?_⟩
        rw [hp] at hbal
        have hpa_inf : νpa E = posInf := by
          cases hpa : νpa E with
          | posInf => rfl
          | finite r1 _ =>
            obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp hfnE_f
            rw [hpa, hr2, posInf_add] at hbal; cases hbal
        show (match νpa E with | posInf => TINT_DEF_00015_ExtReal.posInf | finite rp _ => TINT_DEF_00015_ExtReal.finite (rp - (νna E).toReal)) = TINT_DEF_00015_ExtReal.posInf
        rw [hpa_inf]
      | finite rp hrp =>
        right
        obtain ⟨rn, hrn, hrne⟩ := (lt_posInf_iff_exists_finite _).mp hfnE_f
        obtain ⟨rna, _, hrnae⟩ := (lt_posInf_iff_exists_finite _).mp hnaE_f
        have hpa_f : νpa E < posInf := by
          cases hpa : νpa E with
          | posInf =>
            rw [hpa, posInf_add, hp, hrnae] at hbal
            cases hbal
          | finite r1 hr1 => exact finite_lt_posInf r1 hr1
        obtain ⟨rpa, _, hrpae⟩ := (lt_posInf_iff_exists_finite _).mp hpa_f
        rw [hp, hrnae, hrpae, hrne] at hbal
        refine ⟨rp, rn, hrp, hrn, rfl, hrne, ?_⟩
        show (match νpa E with | posInf => TINT_DEF_00015_ExtReal.posInf | finite r _ => TINT_DEF_00015_ExtReal.finite (r - (νna E).toReal)) = TINT_DEF_00015_ExtReal.finite (rp - rn)
        rw [hrpae, hrnae]; dsimp only [toReal]; congr 1
        have htr : rp + rna = rpa + rn := congrArg toReal hbal
        linarith
    have hνa_sf : TINT_DEF_00047_IsSigmaFiniteSigned νa := by
      obtain ⟨Xk, hX, hU, hf⟩ := hpa_sf
      exact ⟨Xk, hX, hU, fun k => by
        obtain ⟨rp, _, hrp⟩ := (lt_posInf_iff_exists_finite _).mp (hf k)
        exact ⟨rp - (νna (Xk k)).toReal, by dsimp [νa, signedOfPosFin]; rw [hrp]⟩⟩
    have hνs_sf : TINT_DEF_00047_IsSigmaFiniteSigned νs := by
      obtain ⟨Xk, hX, hU, hf⟩ := hps_sf
      exact ⟨Xk, hX, hU, fun k => by
        obtain ⟨rp, _, hrp⟩ := (lt_posInf_iff_exists_finite _).mp (hf k)
        exact ⟨rp - (νns (Xk k)).toReal, by dsimp [νs, signedOfPosFin]; rw [hrp]⟩⟩
    have hνa_ac : TINT_DEF_00049_AbsContSigned νa μ := fun E hE hμ0 => by
      dsimp [νa, signedOfPosFin]; rw [hpa_ac E hE hμ0, hna_ac E hE hμ0]; simp [zero_def]
    have hνs_sing : TINT_DEF_00048_MutuallySingularSignedPos νs μ := by
      obtain ⟨A1, B1, hA1, hB1, hd1, hU1, hs1B, hμA1⟩ := hps_s
      obtain ⟨A2, B2, hA2, hB2, hd2, hU2, hs2B, hμA2⟩ := hns_s
      let A := A1 ∪ A2; let B := B1 ∩ B2
      have hAm := M.union_mem hA1 hA2; have hBm := M.inter_mem hB1 hB2
      have hmin := (TINT_THM_00060_jordan_decomposition νs).2.2.2.2.2.2.1 νps νns hns_fin fun E hE => by
        cases h : νps E with
        | posInf => exact Or.inl ⟨rfl, by dsimp [νs, signedOfPosFin]; rw [h]⟩
        | finite r1 hr1 =>
          obtain ⟨r2, hr2, h2e⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn νns hE) hns_fin)
          exact Or.inr ⟨r1, r2, hr1, hr2, rfl, h2e, by dsimp [νs, signedOfPosFin]; rw [h, h2e]; rfl⟩
      refine ⟨A, B, hAm, hBm,
        Set.disjoint_left.mpr fun x hA hB => hA.elim (fun h1 => Set.disjoint_left.mp hd1 h1 hB.1) (fun h2 => Set.disjoint_left.mp hd2 h2 hB.2),
        by ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true, A, B]
           rcases Set.eq_univ_iff_forall.mp hU1 x with h1 | h1
           · exact Or.inl (Or.inl h1)
           · rcases Set.eq_univ_iff_forall.mp hU2 x with h2 | h2
             · exact Or.inl (Or.inr h2)
             · exact Or.inr ⟨h1, h2⟩,
        le_antisymm (le_trans (add_le_add' (hmin.1 B hBm).1 (hmin.1 B hBm).2)
          (by rw [le_antisymm (le_trans (measure_mono_rn νps hBm hB1 Set.inter_subset_left) (le_of_eq hs1B)) (zero_le _),
                  le_antisymm (le_trans (measure_mono_rn νns hBm hB2 Set.inter_subset_right) (le_of_eq hs2B)) (zero_le _), add_zero])) (zero_le _),
        by have h := measure_union_le_rn μ hA1 hA2; rw [hμA1, hμA2, add_zero] at h; exact le_antisymm h (zero_le _)⟩
    have hadd_all : ∀ E ∈ M.sets,
        (νa E = .posInf ∧ ν E = .posInf) ∨
        (νs E = .posInf ∧ ν E = .posInf) ∨
        (∃ r1 r2 : ℝ, νa E = .finite r1 ∧ νs E = .finite r2 ∧ ν E = .finite (r1 + r2)) := fun E hE => by
      have hp_E := hp_sum E hE; have hn_E := hn_sum E hE
      have hjE := hj.2.2.1 E hE
      cases hpa : νpa E with
      | posInf =>
        left; refine ⟨by dsimp [νa, signedOfPosFin]; rw [hpa], ?_⟩
        rw [hpa, posInf_add] at hp_E
        rcases hjE with ⟨_, hνi⟩ | ⟨p, _, _, _, hpe, _, _⟩
        · exact hνi
        · rw [hpe] at hp_E; cases hp_E
      | finite rpa hrpa =>
        cases hps : νps E with
        | posInf =>
          right; left; refine ⟨by dsimp [νs, signedOfPosFin]; rw [hps], ?_⟩
          rw [hps, add_posInf] at hp_E
          rcases hjE with ⟨_, hνi⟩ | ⟨p, _, _, _, hpe, _, _⟩
          · exact hνi
          · rw [hpe] at hp_E; cases hp_E
        | finite rps hrps =>
          right; right
          obtain ⟨rna, _, hrnae⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn νna hE) hna_fin)
          obtain ⟨rns, _, hrnse⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn νns hE) hns_fin)
          refine ⟨rpa - rna, rps - rns,
            by dsimp [νa, signedOfPosFin]; rw [hpa, hrnae]; rfl,
            by dsimp [νs, signedOfPosFin]; rw [hps, hrnse]; rfl, ?_⟩
          rcases hjE with ⟨hpi, _⟩ | ⟨p, n, _, _, hpe, hne, hv⟩
          · rw [hpa, hps, hpi] at hp_E; cases hp_E
          · rw [hpa, hps, hpe] at hp_E; rw [hrnae, hrnse, hne] at hn_E
            rw [hv]; congr 1
            have h1 : rpa + rps = p := congrArg toReal hp_E
            have h2 : rna + rns = n := congrArg toReal hn_E
            linarith
    refine ⟨νa, νs, f, hνa_sf, hνs_sf, hνa_ac, hνs_sing, ⟨hf_em, hfn_fin, hrn_diff⟩, hadd_all, fun hνf => ?_⟩
    have htv_f := hj.2.2.2.2.1.mp hνf
    have hp_f : TINT_DEF_00020_IsFinite (TINT_DEF_00048_posVarMeasure ν) := lt_of_le_of_lt (nn_le_add_right_rn _ _) htv_f
    have hpa_f : TINT_DEF_00020_IsFinite νpa := lt_of_le_of_lt (by rw [← hp_sum Set.univ M.univ_mem]; exact nn_le_add_right_rn _ _) hp_f
    have hfp_f : TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x)) < posInf :=
      lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 hf_pos_le) (hf1_lt hp_f)
    have hf_L1 : TINT_DEF_00028_L1Integrable μ f := ⟨hf_em, hfp_f, hfn_fin⟩
    let P : Set X := { x | TINT_DEF_00015_ExtReal.finite 0 ≤ f x }
    let N : Set X := Pᶜ
    have hP_m : P ∈ M.sets := by
      have : P = ⋂ m : ℕ, { x | TINT_DEF_00015_ExtReal.finite (-(1 / ((m : ℝ) + 1))) < f x } := by
        ext x; simp only [P, Set.mem_setOf_eq, Set.mem_iInter]
        cases hfx : f x with
        | posInf => exact ⟨fun _ _ => trivial, fun _ => trivial⟩
        | negInf =>
          refine ⟨fun h => False.elim (by cases h), fun h => ?_⟩
          have h0 : TINT_DEF_00015_ExtReal.finite (-(1 / ((0 : ℕ) + 1 : ℝ))) < .negInf := h 0
          cases h0
        | finite r =>
          constructor
          · intro hr m; show -(1 / ((m : ℝ) + 1)) < r; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity, show 0 ≤ r from hr]
          · intro hall; show 0 ≤ r; by_contra hlt; push Not at hlt
            obtain ⟨m, hm⟩ := exists_nat_gt (1 / (-r))
            have h1 : -(1 / ((m : ℝ) + 1)) < r := hall m
            have h2 : 1 / ((m : ℝ) + 1) < -r := by
              rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by linarith : 0 < -r)).mp hm]
            linarith
      rw [this]; exact M.iInter_mem _ fun m => hf_em _
    have hN_m : N ∈ M.sets := M.compl_mem hP_m
    have hPN : TINT_DEF_00047_IsHahnDecomp νa P N := by
      refine ⟨⟨hP_m, fun E hE hEP => ?_⟩, ⟨hN_m, fun E hE hEN => ?_⟩, disjoint_compl_right, Set.union_compl_self P⟩
      · rcases hrn_diff E hE with ⟨_, hvi⟩ | ⟨rp, rn, hrp, _, _, hrne, hv⟩
        · rw [hvi]; trivial
        · have h0 : TINT_DEF_00026_nnIntegralOn μ E (fun x => extNegPart (f x)) = 0 := by
            have : (fun x => extNegPart (f x) * TINT_DEF_00024_nnIndicator E x) = fun _ => 0 := funext fun x => by
              by_cases hx : x ∈ E
              · have hxP := hEP hx; cases hf' : f x with
                | posInf => simp [extNegPart]
                | negInf => exact False.elim (by change TINT_DEF_00015_ExtReal.finite 0 ≤ f x at hxP; rw [hf'] at hxP; cases hxP)
                | finite r =>
                  have hr : 0 ≤ r := by simpa [P, hf'] using hxP
                  rw [show TINT_DEF_00024_nnIndicator E x = 1 by simp [TINT_DEF_00024_nnIndicator, hx], mul_one, extNegPart_finite, max_eq_right (by linarith : -r ≤ 0), ofReal_zero_rn]
              · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
            change TINT_DEF_00026_nnIntegral μ _ = 0; rw [this, nnIntegral_zero_eq μ]
          have ern0 : rn = 0 := by
            have := congrArg TINT_DEF_00015_NNExtReal.toReal (hrne.symm.trans h0)
            rw [toReal_zero_rn] at this; exact this
          rw [hv, ern0, sub_zero]; exact hrp
      · rcases hrn_diff E hE with ⟨hpi, _⟩ | ⟨rp, rn, _, hrn, hrpe, _, hv⟩
        · have h0 : TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f x)) = 0 := by
            have : (fun x => extPosPart (f x) * TINT_DEF_00024_nnIndicator E x) = fun _ => 0 := funext fun x => by
              by_cases hx : x ∈ E
              · have hxN := hEN hx; cases hf' : f x with
                | posInf => simp [N, P, hf'] at hxN
                | negInf => simp [extPosPart]
                | finite r =>
                  have hr : r < 0 := by simpa [N, P, hf'] using hxN
                  rw [show TINT_DEF_00024_nnIndicator E x = 1 by simp [TINT_DEF_00024_nnIndicator, hx], mul_one, extPosPart_finite, max_eq_right (le_of_lt hr), ofReal_zero_rn]
              · simp [TINT_DEF_00024_nnIndicator, hx]
            change TINT_DEF_00026_nnIntegral μ _ = 0; rw [this, nnIntegral_zero_eq μ]
          rw [h0] at hpi; cases hpi
        · have h0 : TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f x)) = 0 := by
            have : (fun x => extPosPart (f x) * TINT_DEF_00024_nnIndicator E x) = fun _ => 0 := funext fun x => by
              by_cases hx : x ∈ E
              · have hxN := hEN hx; cases hf' : f x with
                | posInf => simp [N, P, hf'] at hxN
                | negInf => simp [extPosPart]
                | finite r =>
                  have hr : r < 0 := by simpa [N, P, hf'] using hxN
                  rw [show TINT_DEF_00024_nnIndicator E x = 1 by simp [TINT_DEF_00024_nnIndicator, hx], mul_one, extPosPart_finite, max_eq_right (le_of_lt hr), ofReal_zero_rn]
              · simp [TINT_DEF_00024_nnIndicator, hx]
            change TINT_DEF_00026_nnIntegral μ _ = 0; rw [this, nnIntegral_zero_eq μ]
          have erp0 : rp = 0 := by
            have := congrArg TINT_DEF_00015_NNExtReal.toReal (hrpe.symm.trans h0)
            rw [toReal_zero_rn] at this; exact this
          rw [hv, erp0, zero_sub]; show -rn ≤ 0; linarith
    have hj_a := (TINT_THM_00060_jordan_decomposition νa).1 P N hPN
    have htv_eq : TINT_DEF_00048_totalVarMeasure νa Set.univ =
        TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f x)) := by
      rw [← hj_a.2.2]
      change posVarMeasureOf νa P N hPN Set.univ + negVarMeasureOf νa P N hPN Set.univ = _
      classical simp only [posVarMeasureOf, negVarMeasureOf, if_pos M.univ_mem, Set.univ_inter]
      have hP_val : toNN_of_nonneg (νa P) = TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x)) := by
        rcases hrn_diff P hP_m with ⟨hpi, _⟩ | ⟨rp, rn, hrp, _, hrpe, hrne, hv⟩
        · have h1 : TINT_DEF_00026_nnIntegralOn μ P (fun x => extPosPart (f x)) =
              TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x)) :=
            congrArg (TINT_DEF_00026_nnIntegral μ) (funext fun x => by
              by_cases hx : x ∈ P
              · simp [TINT_DEF_00024_nnIndicator, hx]
              · cases hf' : f x with
                | posInf => simp [P, hf'] at hx
                | negInf => rw [show TINT_DEF_00024_nnIndicator P x = 0 by simp [TINT_DEF_00024_nnIndicator, hx], mul_zero]; rfl
                | finite r =>
                  have hr : r < 0 := by simpa [P, hf'] using hx
                  rw [show TINT_DEF_00024_nnIndicator P x = 0 by simp [TINT_DEF_00024_nnIndicator, hx], mul_zero, extPosPart_finite, max_eq_right (le_of_lt hr), ofReal_zero_rn])
          rw [h1] at hpi; exact False.elim (ne_of_lt hfp_f hpi)
        · have h0 : TINT_DEF_00026_nnIntegralOn μ P (fun x => extNegPart (f x)) = 0 := by
            have : (fun x => extNegPart (f x) * TINT_DEF_00024_nnIndicator P x) = fun _ => 0 := funext fun x => by
              by_cases hx : x ∈ P
              · cases hf' : f x with
                | posInf => simp [extNegPart]
                | negInf => exact False.elim (by change TINT_DEF_00015_ExtReal.finite 0 ≤ f x at hx; rw [hf'] at hx; cases hx)
                | finite r =>
                  have hr : 0 ≤ r := by simpa [P, hf'] using hx
                  rw [show TINT_DEF_00024_nnIndicator P x = 1 by simp [TINT_DEF_00024_nnIndicator, hx], mul_one, extNegPart_finite, max_eq_right (by linarith : -r ≤ 0), ofReal_zero_rn]
              · simp [TINT_DEF_00024_nnIndicator, hx]
            change TINT_DEF_00026_nnIntegral μ _ = 0; rw [this, nnIntegral_zero_eq μ]
          have ern0 : rn = 0 := by
            have := congrArg TINT_DEF_00015_NNExtReal.toReal (hrne.symm.trans h0)
            rw [toReal_zero_rn] at this; exact this
          rw [hv, ern0, sub_zero, toNN_eq_finite hrp, ← hrpe]
          exact congrArg (TINT_DEF_00026_nnIntegral μ) (funext fun x => by
            by_cases hx : x ∈ P
            · simp [TINT_DEF_00024_nnIndicator, hx]
            · cases hf' : f x with
              | posInf => simp [P, hf'] at hx
              | negInf => rw [show TINT_DEF_00024_nnIndicator P x = 0 by simp [TINT_DEF_00024_nnIndicator, hx], mul_zero]; rfl
              | finite r =>
                have hr : r < 0 := by simpa [P, hf'] using hx
                rw [show TINT_DEF_00024_nnIndicator P x = 0 by simp [TINT_DEF_00024_nnIndicator, hx], mul_zero, extPosPart_finite, max_eq_right (le_of_lt hr), ofReal_zero_rn])
      have hN_val : toNN_of_nonneg (-νa N) = TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x)) := by
        rcases hrn_diff N hN_m with ⟨hpi, _⟩ | ⟨rp, rn, _, hrn, hrpe, hrne, hv⟩
        · have h0 : TINT_DEF_00026_nnIntegralOn μ N (fun x => extPosPart (f x)) = 0 := by
            have : (fun x => extPosPart (f x) * TINT_DEF_00024_nnIndicator N x) = fun _ => 0 := funext fun x => by
              by_cases hx : x ∈ N
              · cases hf' : f x with
                | posInf => simp [N, P, hf'] at hx
                | negInf => simp [extPosPart]
                | finite r =>
                  have hr : r < 0 := by simpa [N, P, hf'] using hx
                  rw [show TINT_DEF_00024_nnIndicator N x = 1 by simp [TINT_DEF_00024_nnIndicator, hx], mul_one, extPosPart_finite, max_eq_right (le_of_lt hr), ofReal_zero_rn]
              · simp [TINT_DEF_00024_nnIndicator, hx]
            change TINT_DEF_00026_nnIntegral μ _ = 0; rw [this, nnIntegral_zero_eq μ]
          rw [h0] at hpi; cases hpi
        · have h0 : TINT_DEF_00026_nnIntegralOn μ N (fun x => extPosPart (f x)) = 0 := by
            have : (fun x => extPosPart (f x) * TINT_DEF_00024_nnIndicator N x) = fun _ => 0 := funext fun x => by
              by_cases hx : x ∈ N
              · cases hf' : f x with
                | posInf => simp [N, P, hf'] at hx
                | negInf => simp [extPosPart]
                | finite r =>
                  have hr : r < 0 := by simpa [N, P, hf'] using hx
                  rw [show TINT_DEF_00024_nnIndicator N x = 1 by simp [TINT_DEF_00024_nnIndicator, hx], mul_one, extPosPart_finite, max_eq_right (le_of_lt hr), ofReal_zero_rn]
              · simp [TINT_DEF_00024_nnIndicator, hx]
            change TINT_DEF_00026_nnIntegral μ _ = 0; rw [this, nnIntegral_zero_eq μ]
          have erp0 : rp = 0 := by
            have := congrArg TINT_DEF_00015_NNExtReal.toReal (hrpe.symm.trans h0)
            rw [toReal_zero_rn] at this; exact this
          rw [hv, erp0, zero_sub]
          change toNN_of_nonneg (.finite (- -rn)) = _
          rw [neg_neg, toNN_eq_finite hrn, ← hrne]
          refine congrArg (TINT_DEF_00026_nnIntegral μ) (funext fun x => ?_)
          by_cases hx : x ∈ N
          · simp [TINT_DEF_00024_nnIndicator, hx]
          · have hxP : x ∈ P := not_not.mp hx
            cases hf' : f x with
            | posInf => rw [show TINT_DEF_00024_nnIndicator N x = 0 by simp [TINT_DEF_00024_nnIndicator, hx], mul_zero]; rfl
            | negInf => exact False.elim (by cases (show TINT_DEF_00015_ExtReal.finite 0 ≤ .negInf from by simpa [P, hf'] using hxP))
            | finite r =>
              have hr : 0 ≤ r := by simpa [P, hf'] using hxP
              rw [show TINT_DEF_00024_nnIndicator N x = 0 by simp [TINT_DEF_00024_nnIndicator, hx], mul_zero, extNegPart_finite, max_eq_right (by linarith : -r ≤ 0), ofReal_zero_rn]
      rw [hP_val, hN_val, ← (TINT_COR_00007_add_and_linear μ hfp_m hfn_m).1]
      exact congrArg (TINT_DEF_00026_nnIntegral μ) (funext fun x => (extPosPart_add_extNegPart (f x)))
    have htv_le : TINT_DEF_00048_totalVarMeasure νa Set.univ ≤ TINT_DEF_00048_totalVarMeasure ν Set.univ := by
      have hmin_a := (TINT_THM_00060_jordan_decomposition νa).2.2.2.2.2.2.1 νpa νna hna_fin fun E hE => by
        obtain ⟨r1, hr1, e1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn νpa hE) hpa_f)
        obtain ⟨r2, hr2, e2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn νna hE) hna_fin)
        exact Or.inr ⟨r1, r2, hr1, hr2, e1, e2, by dsimp [νa, signedOfPosFin]; simp [e1, e2]⟩
      have h1 := (hmin_a.1 Set.univ M.univ_mem).1
      have h2 := (hmin_a.1 Set.univ M.univ_mem).2
      have h3 : νpa Set.univ ≤ TINT_DEF_00048_posVarMeasure ν Set.univ := by
        rw [← hp_sum Set.univ M.univ_mem]; exact nn_le_add_right_rn _ _
      have h4 : νna Set.univ ≤ TINT_DEF_00048_negVarMeasure ν Set.univ := by
        rw [← hn_sum Set.univ M.univ_mem]; exact nn_le_add_right_rn _ _
      exact add_le_add' (le_trans h1 h3) (le_trans h2 h4)
    exact ⟨hf_L1, htv_eq.symm, htv_le⟩
  refine ⟨hsigned, fun lam => ?_⟩
  have hre_sf : TINT_DEF_00047_IsSigmaFiniteSigned lam.re.toSigned :=
    ⟨fun _ => Set.univ, fun _ => M.univ_mem, Set.iUnion_const _, fun _ => lam.re.isFinite Set.univ M.univ_mem⟩
  have him_sf : TINT_DEF_00047_IsSigmaFiniteSigned lam.im.toSigned :=
    ⟨fun _ => Set.univ, fun _ => M.univ_mem, Set.iUnion_const _, fun _ => lam.im.isFinite Set.univ M.univ_mem⟩
  obtain ⟨νa1, νs1, f1, _, _, hac1, hs1, hder1, hadd1, hfin1⟩ := hsigned lam.re.toSigned hre_sf
  obtain ⟨νa2, νs2, f2, _, _, hac2, hs2, hder2, hadd2, hfin2⟩ := hsigned lam.im.toSigned him_sf
  refine ⟨νa1, νs1, νa2, νs2, f1, f2, hac1, hs1, hder1, (hfin1 lam.re.isFinite).1,
    hac2, hs2, hder2, (hfin2 lam.im.isFinite).1, ?_, ?_⟩
  · intro E hE; rcases hadd1 E hE with ⟨_, hi⟩ | ⟨_, hi⟩ | hok
    · obtain ⟨r, hr⟩ := lam.re.isFinite E hE; rw [hr] at hi; cases hi
    · obtain ⟨r, hr⟩ := lam.re.isFinite E hE; rw [hr] at hi; cases hi
    · exact hok
  · intro E hE; rcases hadd2 E hE with ⟨_, hi⟩ | ⟨_, hi⟩ | hok
    · obtain ⟨r, hr⟩ := lam.im.isFinite E hE; rw [hr] at hi; cases hi
    · obtain ⟨r, hr⟩ := lam.im.isFinite E hE; rw [hr] at hi; cases hi
    · exact hok

/-! ### `TINT-COR-00022` (§11.4.5): Cambio de medida, regla de la cadena y descomposición polar -/

/-- `TINT-COR-00022` (Parte 1a): Cambio de medida para funciones no negativas medibles. -/
theorem TINT_COR_00022_change_of_measure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ ν : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00049_IsRNDerivPos ν μ f)
    {g : X → TINT_DEF_00015_NNExtReal} (hg : TINT_DEF_00023_NNMeasurable M g) :
    TINT_DEF_00026_nnIntegral ν g = TINT_DEF_00026_nnIntegral μ (fun x => g x * f x) := by
  let s := TINT_THM_00028_dyadicApprox g hg
  have hs := TINT_THM_00028_simple_approximation g hg
  have hs_le : ∀ k x, (s k).toNNFun x ≤ (s (k + 1)).toNNFun x := fun k x => hs.2.1 k x
  have h1 := TINT_THM_00029_monotone_convergence ν (fun k => (s k).toNNFun)
    (fun k => (s k).toNNFun_measurable) hs_le
  have h2 := TINT_THM_00029_monotone_convergence μ (fun k x => (s k).toNNFun x * f x)
    (fun k => nnMeasurable_mul (s k).toNNFun_measurable hf.1)
    (fun k x => mul_le_mul' (hs_le k x) (le_refl _))
  have hsup1 : nnSeqSup (fun k => (s k).toNNFun) = g := funext fun x => hs.2.2.2.1 x
  have hsup2 : nnSeqSup (fun k x => (s k).toNNFun x * f x) = fun x => g x * f x := by
    funext x; cases hfx : f x with
    | finite c hc =>
      by_cases hc0 : c = 0
      · subst hc0
        have he0 : finite 0 hc = 0 := rfl
        have hzero : (fun k => (s k).toNNFun x * f x) = fun _ => 0 :=
          funext fun k => by rw [hfx, he0, mul_zero]
        have hgoal_r : g x * finite 0 hc = 0 := by rw [he0, mul_zero]
        rw [hgoal_r]; unfold nnSeqSup; rw [hzero]
        exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; exact le_refl 0)) (zero_le _)
      · refine le_antisymm (nnSup_le (by rintro _ ⟨k, rfl⟩; exact mul_le_mul' (hs.2.2.1 k x) (by rw [hfx]))) ?_
        rw [← hs.2.2.2.1 x]
        have hle : TINT_PRO_00023_nnSup (Set.range fun k => (s k).toNNFun x) ≤
            finite c⁻¹ (inv_nonneg.mpr hc) * nnSeqSup (fun k x => (s k).toNNFun x * f x) x := by
          refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
          have hi : (fun k => (s k).toNNFun x) k = finite c⁻¹ (inv_nonneg.mpr hc) * ((s k).toNNFun x * finite c hc) := by
            dsimp only
            rw [mul_comm ((s k).toNNFun x), ← mul_assoc,
                show finite c⁻¹ (inv_nonneg.mpr hc) * finite c hc = 1 from ext_finite (inv_mul_cancel₀ hc0), one_mul]
          rw [hi]; exact mul_le_mul' (le_refl _) (by rw [← hfx]; exact le_nnSup ⟨k, rfl⟩)
        have hm := mul_le_mul' hle (le_refl (finite c hc))
        rw [mul_assoc (finite c⁻¹ _), mul_comm (nnSeqSup _ x), ← mul_assoc (finite c⁻¹ _),
            show finite c⁻¹ (inv_nonneg.mpr hc) * finite c hc = 1 from ext_finite (inv_mul_cancel₀ hc0), one_mul] at hm
        simpa [mul_comm] using hm
    | posInf =>
      by_cases hg0 : g x = 0
      · simp only [nnSeqSup, hg0, zero_mul]
        have : ∀ k, (s k).toNNFun x = 0 := fun k => le_antisymm (hg0 ▸ hs.2.2.1 k x) (zero_le _)
        simp_rw [this]; exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; simp only [zero_mul]; exact le_refl 0)) (zero_le _)
      · have hex : ∃ k, 0 < (s k).toNNFun x := by
          by_contra h0; push Not at h0
          exact hg0 (by rw [← hs.2.2.2.1 x]; exact le_antisymm (nnSup_le (by rintro _ ⟨k, rfl⟩; exact h0 k)) (zero_le _))
        obtain ⟨k0, hk0⟩ := hex
        have htop : (s k0).toNNFun x * posInf = posInf := by
          cases he : (s k0).toNNFun x with
          | finite r hr =>
            rw [he] at hk0
            have hpos : 0 < r := hk0
            show (if r = 0 then (0 : TINT_DEF_00015_NNExtReal) else posInf) = posInf
            exact if_neg (ne_of_gt hpos)
          | posInf => rfl
        have htop_g : g x * posInf = posInf := by
          cases hgx : g x with
          | finite r hr =>
            rw [hgx] at hg0
            have hne0 : r ≠ 0 := fun h0 => hg0 (by subst h0; rfl)
            show (if r = 0 then (0 : TINT_DEF_00015_NNExtReal) else posInf) = posInf
            exact if_neg hne0
          | posInf => rfl
        have hge : posInf ≤ nnSeqSup (fun k x => (s k).toNNFun x * f x) x := by
          rw [← htop]; exact le_nnSup (A := Set.range fun k => (s k).toNNFun x * f x) ⟨k0, by rw [hfx]⟩
        rw [htop_g]; exact le_antisymm (le_posInf _) hge
  rw [hsup1] at h1; rw [hsup2] at h2; rw [h1.2, h2.2]; refine nnSup_range_congr fun k => ?_
  rw [TINT_PRO_00032_consistent_simple ν (s k)]
  have hdecomp : (fun x => (s k).toNNFun x * f x) = fun x =>
      ∑ c ∈ (s k).canonicalValues, ofReal c * (f x * TINT_DEF_00024_nnIndicator ((s k).fiber c) x) := by
    funext x; by_cases hx : 0 < s k x
    · have hm : s k x ∈ (s k).canonicalValues := by
        classical rw [TINT_DEF_00024_SimpleNNFun.canonicalValues, (s k).finite_range.mem_toFinset]; exact ⟨x, rfl⟩
      rw [Finset.sum_eq_single (s k x)]
      · simp only [TINT_DEF_00024_SimpleNNFun.toNNFun, TINT_DEF_00024_SimpleNNFun.fiber,
                   TINT_DEF_00024_nnIndicator, Set.mem_setOf_eq, if_pos trivial, mul_one]
        rw [mul_comm, ofReal_of_nonneg ((s k).nonneg x), mul_comm]
      · intro c _ hne; simp only [TINT_DEF_00024_SimpleNNFun.fiber, TINT_DEF_00024_nnIndicator, Set.mem_setOf_eq, if_neg (Ne.symm hne), mul_zero]
      · intro hnot; exact False.elim (hnot hm)
    · have hx0 : s k x = 0 := le_antisymm (le_of_not_gt hx) ((s k).nonneg x)
      by_cases h0m : (0 : ℝ) ∈ (s k).canonicalValues
      · rw [Finset.sum_eq_single (0 : ℝ)]
        · simp only [TINT_DEF_00024_SimpleNNFun.toNNFun, hx0, ofReal_zero_rn, zero_mul]
          exact show finite 0 (le_refl (0 : ℝ)) * _ = 0 from zero_mul _
        · intro c _ hne
          simp only [TINT_DEF_00024_SimpleNNFun.fiber, TINT_DEF_00024_nnIndicator, Set.mem_setOf_eq, hx0, if_neg (Ne.symm hne), mul_zero]
        · intro hnot; exact False.elim (hnot h0m)
      · rw [Finset.sum_eq_zero]
        · simp only [TINT_DEF_00024_SimpleNNFun.toNNFun, hx0]
          exact show finite 0 (le_refl (0 : ℝ)) * _ = 0 from zero_mul _
        · intro c hc
          have hne0 : c ≠ 0 := fun h0 => h0m (h0 ▸ hc)
          simp only [TINT_DEF_00024_SimpleNNFun.fiber, TINT_DEF_00024_nnIndicator, Set.mem_setOf_eq, hx0, if_neg (Ne.symm hne0), mul_zero]
  have hlin : ∀ t : Finset ℝ, (∀ c ∈ t, 0 ≤ c) →
      TINT_DEF_00026_nnIntegral μ (fun x => ∑ c ∈ t, ofReal c * (f x * TINT_DEF_00024_nnIndicator ((s k).fiber c) x)) =
      ∑ c ∈ t, ofReal c * ν ((s k).fiber c) := by
    intro t ht; classical
    induction t using Finset.induction with
    | empty => simp [nnIntegral_zero_eq]
    | insert c t hc ih =>
      simp_rw [Finset.sum_insert hc]
      have hm_hd := nnMeasurable_mul (nnMeasurable_const_rn M (ofReal c))
        (nnMeasurable_mul hf.1 (nnMeasurable_nnIndicator ((s k).fiber_measurable c)))
      have hm_tl : TINT_DEF_00023_NNMeasurable M
          (fun x => ∑ d ∈ t, ofReal d * (f x * TINT_DEF_00024_nnIndicator ((s k).fiber d) x)) := by
        clear ih hc ht; induction t using Finset.induction with
        | empty => simp [nnMeasurable_const_rn]
        | insert d t hd iht =>
          simp_rw [Finset.sum_insert hd]
          exact nnMeasurable_add (nnMeasurable_mul (nnMeasurable_const_rn M (ofReal d))
            (nnMeasurable_mul hf.1 (nnMeasurable_nnIndicator ((s k).fiber_measurable d)))) iht
      rw [(TINT_COR_00007_add_and_linear μ hm_hd hm_tl).1,
          ih fun d hd => ht d (Finset.mem_insert_of_mem hd),
          (TINT_PRO_00032_mono_homog_null μ
            (fun x => f x * TINT_DEF_00024_nnIndicator ((s k).fiber c) x)
            (fun x => f x * TINT_DEF_00024_nnIndicator ((s k).fiber c) x)).2.2.1 c (ht c (Finset.mem_insert_self c t))]
      change ofReal c * TINT_DEF_00026_nnIntegralOn μ ((s k).fiber c) f + _ = _
      rw [← hf.2 ((s k).fiber c) ((s k).fiber_measurable c)]
  rw [hdecomp]
  exact (hlin (s k).canonicalValues fun c hc => by
    classical
    obtain ⟨y, rfl⟩ := (s k).finite_range.mem_toFinset.mp hc
    exact (s k).nonneg y).symm

/-- `TINT-COR-00022` (Parte 1b): Cambio de medida en `ℒ¹`. -/
theorem TINT_COR_00022_change_of_measure_L1 {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ ν : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00049_IsRNDerivPos ν μ f)
    {g : X → TINT_DEF_00015_ExtReal} (hg : TINT_DEF_00023_ExtMeasurable M g) :
    let gf := fun x => TINT_CNV_00002_mulMeasure (g x) (f x).toExtReal
    (TINT_DEF_00028_L1Integrable ν g ↔ TINT_DEF_00028_L1Integrable μ gf) ∧
    (TINT_DEF_00028_L1Integrable ν g →
      TINT_DEF_00028_l1Integral ν g = TINT_DEF_00028_l1Integral μ gf) := by
  intro gf
  have hgp_m := (TINT_PRO_00030_algebra M hg hg).2.2.2.2.1
  have hgn_m := (TINT_PRO_00030_algebra M hg hg).2.2.2.2.2.1
  have hgf_m := (TINT_PRO_00030_algebra M hg hf.1).2.2.1
  have hp_eq : (fun x => extPosPart (gf x)) = fun x => extPosPart (g x) * f x := funext fun x => by
    cases hgx : g x with
    | posInf => cases hfx : f x with
      | posInf => simp [gf, hgx, hfx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart, toExtReal]
      | finite r hr =>
        by_cases hr0 : r = 0
        · subst hr0; simp [gf, hgx, hfx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart, toExtReal, zero_def]
        · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
          simp [gf, hgx, hfx, hr0, hrp, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart, toExtReal]
    | negInf => cases hfx : f x with
      | posInf => simp [gf, hgx, hfx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart, toExtReal]
      | finite r hr =>
        by_cases hr0 : r = 0
        · subst hr0; simp [gf, hgx, hfx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart, toExtReal, zero_def]
        · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
          simp [gf, hgx, hfx, hrp, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart, toExtReal]
    | finite a => cases hfx : f x with
      | posInf =>
        by_cases ha : 0 < a
        · simp [gf, hgx, hfx, ha, ne_of_gt ha, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart, toExtReal, ofReal_of_nonneg (le_of_lt ha)]
        · by_cases ha0 : a = 0
          · subst ha0; simp [gf, hgx, hfx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart, toExtReal, zero_def]
          · have han : a < 0 := lt_of_le_of_ne (le_of_not_gt ha) ha0
            simp only [gf, hgx, hfx, toExtReal, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
              not_lt_of_ge (le_of_lt han), han, if_false, if_true, extPosPart]
            have hof0 : ofReal a = (0 : TINT_DEF_00015_NNExtReal) := by
              rw [ofReal]; exact ext_finite (max_eq_right (le_of_lt han))
            rw [hof0, zero_mul]
      | finite r hr =>
        dsimp only [gf]; rw [hgx, hfx]
        change extPosPart (.finite (a * r)) = extPosPart (.finite a) * finite r hr
        rw [extPosPart_finite, extPosPart_finite, ofReal_of_nonneg (le_max_right _ _), ofReal_of_nonneg (le_max_right _ _)]
        apply ext_finite
        by_cases h : 0 ≤ a
        · rw [max_eq_left h, max_eq_left (mul_nonneg h hr)]
        · rw [max_eq_right (le_of_not_ge h), max_eq_right (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hr), zero_mul]
  have hn_eq : (fun x => extNegPart (gf x)) = fun x => extNegPart (g x) * f x := funext fun x => by
    cases hgx : g x with
    | posInf => cases hfx : f x with
      | posInf => simp [gf, hgx, hfx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, toExtReal]
      | finite r hr =>
        by_cases hr0 : r = 0
        · subst hr0; simp [gf, hgx, hfx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, toExtReal, zero_def]
        · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
          simp [gf, hgx, hfx, hrp, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, toExtReal]
    | negInf => cases hfx : f x with
      | posInf => simp [gf, hgx, hfx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, toExtReal]
      | finite r hr =>
        by_cases hr0 : r = 0
        · subst hr0; simp [gf, hgx, hfx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, toExtReal, zero_def]
        · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
          simp [gf, hgx, hfx, hr0, hrp, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, toExtReal]
    | finite a => cases hfx : f x with
      | posInf =>
        by_cases ha : a < 0
        · simp [gf, hgx, hfx, ha, not_lt_of_ge (le_of_lt ha), TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, toExtReal, ofReal_of_nonneg (by linarith : 0 ≤ -a), show -a ≠ 0 by linarith]
        · by_cases ha0 : a = 0
          · subst ha0; simp [gf, hgx, hfx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, toExtReal, zero_def]
          · have hap : 0 < a := lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm ha0)
            simp only [gf, hgx, hfx, toExtReal, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
              hap, if_true, extNegPart]
            have hof0 : ofReal (-a) = (0 : TINT_DEF_00015_NNExtReal) := by
              rw [ofReal]; exact ext_finite (max_eq_right (by linarith))
            rw [hof0, zero_mul]
      | finite r hr =>
        dsimp only [gf]; rw [hgx, hfx]
        change extNegPart (.finite (a * r)) = extNegPart (.finite a) * finite r hr
        rw [extNegPart_finite, extNegPart_finite, ofReal_of_nonneg (le_max_right _ _), ofReal_of_nonneg (le_max_right _ _)]
        apply ext_finite
        by_cases h : a ≤ 0
        · rw [max_eq_left (by linarith : 0 ≤ -a), max_eq_left (by nlinarith : 0 ≤ -(a * r))]; ring
        · rw [max_eq_right (by linarith : -a ≤ 0), max_eq_right (by nlinarith : -(a * r) ≤ 0), zero_mul]
  have hI_p : TINT_DEF_00026_nnIntegral ν (fun x => extPosPart (g x)) =
      TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (gf x)) := by
    rw [hp_eq]; exact TINT_COR_00022_change_of_measure μ ν hf hgp_m
  have hI_n : TINT_DEF_00026_nnIntegral ν (fun x => extNegPart (g x)) =
      TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (gf x)) := by
    rw [hn_eq]; exact TINT_COR_00022_change_of_measure μ ν hf hgn_m
  exact ⟨⟨fun ⟨_, hp, hn⟩ => ⟨hgf_m, hI_p ▸ hp, hI_n ▸ hn⟩,
          fun ⟨_, hp, hn⟩ => ⟨hg, hI_p.symm ▸ hp, hI_n.symm ▸ hn⟩⟩,
         fun _ => by unfold TINT_DEF_00028_l1Integral; rw [hI_p, hI_n]⟩

/-- `TINT-COR-00022` (Partes 2–3): Regla de la cadena (con recíproco) y descomposición polar
de medidas con signo y complejas. -/
private lemma polar_rat_approx_rn (u v : ℝ) (hr1 : 1 < Real.sqrt (u ^ 2 + v ^ 2)) :
    ∃ a b ρ : ℚ, (0 < ρ ∧ 1 < Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - (ρ : ℝ)) ∧
      (u - (a : ℝ)) ^ 2 + (v - (b : ℝ)) ^ 2 < (ρ : ℝ) ^ 2 := by
  set r := Real.sqrt (u ^ 2 + v ^ 2) with hr_def
  obtain ⟨ρ, hρ0, hρl⟩ := exists_rat_btwn (show (0 : ℝ) < (r - 1) / 3 by linarith)
  have hρp : (0 : ℝ) < (ρ : ℝ) := hρ0
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show u - (ρ : ℝ) / 2 < u + (ρ : ℝ) / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show v - (ρ : ℝ) / 2 < v + (ρ : ℝ) / 2 by linarith)
  have hρ2 : (0 : ℝ) < (ρ : ℝ) / 2 := by linarith
  have hda : (u - (a : ℝ)) ^ 2 < ((ρ : ℝ) / 2) ^ 2 := by
    rw [sq_lt_sq, abs_of_pos hρ2]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdb : (v - (b : ℝ)) ^ 2 < ((ρ : ℝ) / 2) ^ 2 := by
    rw [sq_lt_sq, abs_of_pos hρ2]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdist : (u - (a : ℝ)) ^ 2 + (v - (b : ℝ)) ^ 2 < (ρ : ℝ) ^ 2 := by linarith [hda, hdb, sq_nonneg (ρ : ℝ)]
  have hnn_h : 0 ≤ u ^ 2 + v ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnn_a : 0 ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcs_sq : ((a : ℝ) * (u - (a : ℝ)) + (b : ℝ) * (v - (b : ℝ))) ^ 2 ≤
      (Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (ρ : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn_a]
    have h1cs : ((a : ℝ) * (u - (a : ℝ)) + (b : ℝ) * (v - (b : ℝ))) ^ 2 ≤
        ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * ((u - (a : ℝ)) ^ 2 + (v - (b : ℝ)) ^ 2) := by
      linarith [sq_nonneg ((a : ℝ) * (v - (b : ℝ)) - (b : ℝ) * (u - (a : ℝ)))]
    exact le_trans h1cs (mul_le_mul_of_nonneg_left (le_of_lt hdist) hnn_a)
  have hcs_lin : (a : ℝ) * (u - (a : ℝ)) + (b : ℝ) * (v - (b : ℝ)) ≤
      Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (ρ : ℝ) := by
    have hnn_r : 0 ≤ Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (ρ : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hρp)
    exact (abs_le.mp ((sq_le_sq.mp hcs_sq).trans_eq (abs_of_nonneg hnn_r))).2
  have hsq : r ^ 2 ≤ (Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) + (ρ : ℝ)) ^ 2 := by
    rw [hr_def, Real.sq_sqrt hnn_h, add_sq, Real.sq_sqrt hnn_a]
    have h1' : u ^ 2 + v ^ 2 = ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) +
        2 * ((a : ℝ) * (u - (a : ℝ)) + (b : ℝ) * (v - (b : ℝ))) +
        ((u - (a : ℝ)) ^ 2 + (v - (b : ℝ)) ^ 2) := by ring
    linarith [h1', hcs_lin, hdist]
  have hle : r ≤ Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) + (ρ : ℝ) := by
    have hnn_l : 0 ≤ r := by rw [hr_def]; exact Real.sqrt_nonneg _
    have hnn_r : 0 ≤ Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) + (ρ : ℝ) :=
      add_nonneg (Real.sqrt_nonneg _) (le_of_lt hρp)
    calc r = |r| := (abs_of_nonneg hnn_l).symm
      _ ≤ |Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) + (ρ : ℝ)| := sq_le_sq.mp hsq
      _ = Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) + (ρ : ℝ) := abs_of_nonneg hnn_r
  exact ⟨a, b, ρ, ⟨by exact_mod_cast hρ0, by linarith⟩, hdist⟩

set_option maxHeartbeats 400000 in
theorem TINT_COR_00022_rn_calculus {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} :
    (∀ (μ ν ρ : TINT_DEF_00020_Measure M) {f g : X → TINT_DEF_00015_NNExtReal},
      TINT_DEF_00049_IsRNDerivPos ν μ f →
      TINT_DEF_00049_IsRNDerivPos ρ ν g →
      TINT_DEF_00049_AbsCont ρ μ ∧
      TINT_DEF_00049_IsRNDerivPos ρ μ (fun x => g x * f x)) ∧
    (∀ (μ ν : TINT_DEF_00020_Measure M) {f g : X → TINT_DEF_00015_NNExtReal},
      TINT_DEF_00020_IsSigmaFinite μ →
      TINT_DEF_00049_IsRNDerivPos ν μ f →
      TINT_DEF_00049_IsRNDerivPos μ ν g →
      TINT_DEF_00027_AlmostEverywhere μ (fun x => g x * f x = 1)) ∧
    (∀ (ν : TINT_DEF_00048_FiniteSignedSpace M) (P N : Set X),
      TINT_DEF_00047_IsHahnDecomp ν.toSigned P N →
      TINT_DEF_00049_AbsContSigned ν.toSigned (TINT_DEF_00048_totalVarMeasure ν.toSigned) ∧
      TINT_DEF_00049_IsRNDerivSigned ν.toSigned (TINT_DEF_00048_totalVarMeasure ν.toSigned)
        (ofRealFun fun x => (if x ∈ P then (1 : ℝ) else 0) - (if x ∈ N then (1 : ℝ) else 0))) ∧
    (∀ (lam : TINT_PRO_00054_ComplexMeasure M) (lamVar : TINT_DEF_00020_Measure M),
      (∀ E ∈ M.sets, lamVar E = TINT_PRO_00054_complexTotalVar lam E) →
      TINT_DEF_00020_IsFinite lamVar →
      ∃ h1 h2 : X → ℝ,
        TINT_DEF_00028_L1Integrable lamVar (ofRealFun h1) ∧
        TINT_DEF_00028_L1Integrable lamVar (ofRealFun h2) ∧
        (∀ E ∈ M.sets,
          fval lam.re E = TINT_DEF_00028_l1IntegralOn lamVar E (ofRealFun h1) ∧
          fval lam.im E = TINT_DEF_00028_l1IntegralOn lamVar E (ofRealFun h2)) ∧
        TINT_DEF_00027_AlmostEverywhere lamVar (fun x => h1 x ^ 2 + h2 x ^ 2 = 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ ν ρ f g hf hg
    refine ⟨fun E hE hμ0 => by
      rw [hg.2 E hE]; change TINT_DEF_00026_nnIntegral ν (fun x => g x * TINT_DEF_00024_nnIndicator E x) = 0
      rw [TINT_COR_00022_change_of_measure μ ν hf (nnMeasurable_mul hg.1 (nnMeasurable_nnIndicator hE))]
      have heq : (fun x => g x * TINT_DEF_00024_nnIndicator E x * f x) =
          fun x => (g x * f x) * TINT_DEF_00024_nnIndicator E x := funext fun x => by ring
      rw [heq]; exact (TINT_PRO_00032_mono_homog_null μ (fun x => g x * f x)
        (fun x => g x * f x)).2.2.2 E hE hμ0,
      nnMeasurable_mul hg.1 hf.1, fun E hE => by
      rw [hg.2 E hE]; change TINT_DEF_00026_nnIntegral ν (fun x => g x * TINT_DEF_00024_nnIndicator E x) = _
      rw [TINT_COR_00022_change_of_measure μ ν hf (nnMeasurable_mul hg.1 (nnMeasurable_nnIndicator hE))]
      exact congrArg (TINT_DEF_00026_nnIntegral μ) (funext fun x => by ring)⟩
  · intro μ ν f g hμ hf hg
    have hcomp : TINT_DEF_00049_IsRNDerivPos μ μ (fun x => g x * f x) :=
      ⟨nnMeasurable_mul hg.1 hf.1, fun E hE => by
        rw [hg.2 E hE]; change TINT_DEF_00026_nnIntegral ν (fun x => g x * TINT_DEF_00024_nnIndicator E x) = _
        rw [TINT_COR_00022_change_of_measure μ ν hf (nnMeasurable_mul hg.1 (nnMeasurable_nnIndicator hE))]
        exact congrArg (TINT_DEF_00026_nnIntegral μ) (funext fun x => by ring)⟩
    have h1 : TINT_DEF_00049_IsRNDerivPos μ μ (fun _ => 1) :=
      ⟨nnMeasurable_const_rn M 1, fun E hE => (nnIntegralOn_const_one μ hE).symm⟩
    exact (radon_nikodym_pos_sigmaFinite μ μ hμ hμ).2.2 hμ hcomp h1
  · intro ν P N hPN
    have htv_f := (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.2.2.1.mp ν.isFinite
    have hj := (TINT_THM_00060_jordan_decomposition ν.toSigned).1 P N hPN
    let u : X → ℝ := fun x => by classical exact (if x ∈ P then 1 else 0) - (if x ∈ N then 1 else 0)
    have hp_eq : (fun x => extPosPart (ofRealFun u x)) = TINT_DEF_00024_nnIndicator P :=
      funext fun x => by
        classical
        by_cases hxP : x ∈ P
        · have hxN : x ∉ N := Set.disjoint_left.mp hPN.2.2.1 hxP
          simp only [ofRealFun, u, if_pos hxP, if_neg hxN, sub_zero, extPosPart_finite,
            max_eq_left zero_le_one, TINT_DEF_00024_nnIndicator, ofReal_one_rn]
        · have hxN : x ∈ N := (Set.eq_univ_iff_forall.mp hPN.2.2.2 x).resolve_left hxP
          simp only [ofRealFun, u, if_neg hxP, if_pos hxN, zero_sub, extPosPart_finite,
            max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num), TINT_DEF_00024_nnIndicator, ofReal_zero_rn]
    have hn_eq : (fun x => extNegPart (ofRealFun u x)) = TINT_DEF_00024_nnIndicator N :=
      funext fun x => by
        classical
        by_cases hxN : x ∈ N
        · have hxP : x ∉ P := fun hp => Set.disjoint_left.mp hPN.2.2.1 hp hxN
          simp only [ofRealFun, u, if_neg hxP, if_pos hxN, zero_sub, extNegPart_finite, neg_neg,
            max_eq_left zero_le_one, TINT_DEF_00024_nnIndicator, ofReal_one_rn]
        · have hxP : x ∈ P := (Set.eq_univ_iff_forall.mp hPN.2.2.2 x).resolve_right hxN
          simp only [ofRealFun, u, if_pos hxP, if_neg hxN, sub_zero, extNegPart_finite,
            max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num), TINT_DEF_00024_nnIndicator, ofReal_zero_rn]
    have hu_em : TINT_DEF_00023_ExtMeasurable M (ofRealFun u) := fun r => by
      have : { x | TINT_DEF_00015_ExtReal.finite r < ofRealFun u x } =
          if r < -1 then Set.univ else if r < 1 then P else ∅ := by
        ext x; classical
        by_cases hxP : x ∈ P
        · have hxN : x ∉ N := Set.disjoint_left.mp hPN.2.2.1 hxP
          have hux : ofRealFun u x = TINT_DEF_00015_ExtReal.finite 1 := by
            simp only [ofRealFun, u, if_pos hxP, if_neg hxN, sub_zero]
          change TINT_DEF_00015_ExtReal.finite r < ofRealFun u x ↔ _
          rw [hux]
          by_cases h1 : r < -1
          · simp only [if_pos h1, Set.mem_univ, iff_true]; show r < 1; linarith
          · by_cases h2 : r < 1
            · simp only [if_neg h1, if_pos h2, hxP, iff_true]; exact h2
            · simp only [if_neg h1, if_neg h2, Set.mem_empty_iff_false, iff_false]; exact h2
        · have hxN : x ∈ N := (Set.eq_univ_iff_forall.mp hPN.2.2.2 x).resolve_left hxP
          have hux : ofRealFun u x = TINT_DEF_00015_ExtReal.finite (-1) := by
            simp only [ofRealFun, u, if_neg hxP, if_pos hxN, zero_sub]
          change TINT_DEF_00015_ExtReal.finite r < ofRealFun u x ↔ _
          rw [hux]
          by_cases h1 : r < -1
          · simp only [if_pos h1, Set.mem_univ, iff_true]; exact h1
          · by_cases h2 : r < 1
            · simp only [if_neg h1, if_pos h2, hxP, iff_false]; exact h1
            · simp only [if_neg h1, if_neg h2, Set.mem_empty_iff_false, iff_false]; exact h1
      rw [this]; split_ifs; exact M.univ_mem; exact hPN.1.1; exact M.empty_mem
    refine ⟨((TINT_PRO_00055_absCont_eps_delta ν.toSigned _).1.2).mpr fun _ _ h0 => h0,
      hu_em, ?_, fun E hE => ?_⟩
    · rw [hn_eq, nnIntegral_indicator_eq _ hPN.2.1.1]
      exact lt_of_le_of_lt (measure_le_univ_rn _ hPN.2.1.1) htv_f
    · right
      have hEP := M.inter_mem hE hPN.1.1; have hEN := M.inter_mem hE hPN.2.1.1
      have hμP : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00048_totalVarMeasure ν.toSigned) E
          (fun x => extPosPart (ofRealFun u x)) = TINT_DEF_00048_posVarMeasure ν.toSigned E := by
        rw [hp_eq]
        have : (fun x => TINT_DEF_00024_nnIndicator P x * TINT_DEF_00024_nnIndicator E x) =
            TINT_DEF_00024_nnIndicator (E ∩ P) := funext fun x => by
          by_cases hxP : x ∈ P <;> by_cases hxE : x ∈ E <;> simp [TINT_DEF_00024_nnIndicator, hxP, hxE]
        change TINT_DEF_00026_nnIntegral _ _ = _; rw [this, nnIntegral_indicator_eq _ hEP]
        change TINT_DEF_00048_posVarMeasure ν.toSigned (E ∩ P) + TINT_DEF_00048_negVarMeasure ν.toSigned (E ∩ P) = _
        rw [← hj.2.1, ← hj.1]; classical
        simp only [posVarMeasureOf, negVarMeasureOf, if_pos hEP, if_pos hE,
          Set.inter_assoc, Set.inter_self, hPN.2.2.1.inter_eq, Set.inter_empty, ν.toSigned.empty,
          ext_neg_finite_zero, toNN_of_nonneg, ofReal_zero_rn, add_zero]
      have hμN : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00048_totalVarMeasure ν.toSigned) E
          (fun x => extNegPart (ofRealFun u x)) = TINT_DEF_00048_negVarMeasure ν.toSigned E := by
        rw [hn_eq]
        have : (fun x => TINT_DEF_00024_nnIndicator N x * TINT_DEF_00024_nnIndicator E x) =
            TINT_DEF_00024_nnIndicator (E ∩ N) := funext fun x => by
          by_cases hxN : x ∈ N <;> by_cases hxE : x ∈ E <;> simp [TINT_DEF_00024_nnIndicator, hxN, hxE]
        change TINT_DEF_00026_nnIntegral _ _ = _; rw [this, nnIntegral_indicator_eq _ hEN]
        change TINT_DEF_00048_posVarMeasure ν.toSigned (E ∩ N) + TINT_DEF_00048_negVarMeasure ν.toSigned (E ∩ N) = _
        rw [← hj.2.1, ← hj.1]; classical
        simp only [posVarMeasureOf, negVarMeasureOf, if_pos hEN, if_pos hE,
          Set.inter_assoc, Set.inter_self, hPN.2.2.1.symm.inter_eq, Set.inter_empty, ν.toSigned.empty,
          toNN_of_nonneg, ofReal_zero_rn, zero_add]
      rcases (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.1 E hE with ⟨_, hi⟩ | ⟨rp, rn, hrp, hrn, hpe, hne, hv⟩
      · rw [fval_spec ν E] at hi; cases hi
      · exact ⟨rp, rn, hrp, hrn, by rw [hμP, hpe], by rw [hμN, hne], hv⟩
  · intro lam lamVar hlam_eq hlam_fin
    have hsf : TINT_DEF_00020_IsSigmaFinite lamVar :=
      ⟨fun _ => Set.univ, fun _ => M.univ_mem, Set.iUnion_const _, fun _ => hlam_fin⟩
    have hre_ac : TINT_DEF_00049_AbsContSigned lam.re.toSigned lamVar := fun E hE h0 => by
      obtain ⟨lv, hlv_eq, _, hbd⟩ := TINT_PRO_00054_complexTotalVar_measure lam
      have htv0 : TINT_DEF_00048_totalVarMeasure lam.re.toSigned E = 0 := by
        have h1 : TINT_DEF_00048_totalVarMeasure lam.re.toSigned E ≤ lamVar E := by
          rw [hlam_eq E hE, ← hlv_eq E hE]; exact le_trans (le_max_left _ _) (hbd E hE).1
        rw [h0] at h1; exact le_antisymm h1 (zero_le _)
      rcases (TINT_THM_00060_jordan_decomposition lam.re.toSigned).2.2.1 E hE with ⟨hpi, _⟩ | ⟨p, n, hp0, hn0, hpe, hne, hv⟩
      · have : TINT_DEF_00048_totalVarMeasure lam.re.toSigned E = posInf := by
          change _ + _ = posInf; rw [hpi]; exact posInf_add _
        rw [htv0] at this; cases this
      · have hsum0 : p + n = 0 := by
          change _ + _ = 0 at htv0; rw [hpe, hne] at htv0
          have := congrArg TINT_DEF_00015_NNExtReal.toReal htv0
          rw [toReal_zero_rn] at this; exact this
        rw [hv]; congr 1; linarith
    have him_ac : TINT_DEF_00049_AbsContSigned lam.im.toSigned lamVar := fun E hE h0 => by
      obtain ⟨lv, hlv_eq, _, hbd⟩ := TINT_PRO_00054_complexTotalVar_measure lam
      have htv0 : TINT_DEF_00048_totalVarMeasure lam.im.toSigned E = 0 := by
        have h1 : TINT_DEF_00048_totalVarMeasure lam.im.toSigned E ≤ lamVar E := by
          rw [hlam_eq E hE, ← hlv_eq E hE]; exact le_trans (le_max_right _ _) (hbd E hE).1
        rw [h0] at h1; exact le_antisymm h1 (zero_le _)
      rcases (TINT_THM_00060_jordan_decomposition lam.im.toSigned).2.2.1 E hE with ⟨hpi, _⟩ | ⟨p, n, hp0, hn0, hpe, hne, hv⟩
      · have : TINT_DEF_00048_totalVarMeasure lam.im.toSigned E = posInf := by
          change _ + _ = posInf; rw [hpi]; exact posInf_add _
        rw [htv0] at this; cases this
      · have hsum0 : p + n = 0 := by
          change _ + _ = 0 at htv0; rw [hpe, hne] at htv0
          have := congrArg TINT_DEF_00015_NNExtReal.toReal htv0
          rw [toReal_zero_rn] at this; exact this
        rw [hv]; congr 1; linarith
    have hre_rn := (TINT_THM_00062_radon_nikodym_signed_and_complex lamVar hsf).1 lam.re.toSigned
      ⟨fun _ => Set.univ, fun _ => M.univ_mem, Set.iUnion_const _, fun _ => lam.re.isFinite Set.univ M.univ_mem⟩
    have him_rn := (TINT_THM_00062_radon_nikodym_signed_and_complex lamVar hsf).1 lam.im.toSigned
      ⟨fun _ => Set.univ, fun _ => M.univ_mem, Set.iUnion_const _, fun _ => lam.im.isFinite Set.univ M.univ_mem⟩
    obtain ⟨νa1, νs1, g1, _, _, hac1, hs1, hder1, hadd1, hfin1⟩ := hre_rn
    obtain ⟨νa2, νs2, g2, _, _, hac2, hs2, hder2, hadd2, hfin2⟩ := him_rn
    have hνs1_0 : ∀ E ∈ M.sets, νs1 E = .finite 0 := fun E hE => by
      have hs1_ac : TINT_DEF_00049_AbsContSigned νs1 lamVar := fun F hF h0 => by
        have hre0 := hre_ac F hF h0; have ha0 := hac1 F hF h0
        rcases hadd1 F hF with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨r1, r2, e1, e2, e3⟩
        · rw [hre0] at hi; cases hi
        · rw [hre0] at hi; cases hi
        · rw [e2]; rw [ha0] at e1; rw [hre0] at e3; congr 1
          have h10 : r1 = 0 := (by injection e1 : (0 : ℝ) = r1).symm
          have h120 : r1 + r2 = 0 := (by injection e3 : (0 : ℝ) = r1 + r2).symm
          linarith
      exact (TINT_PRO_00055_absCont_eps_delta νs1 lamVar).2.2 hs1_ac hs1 E hE
    have hνs2_0 : ∀ E ∈ M.sets, νs2 E = .finite 0 := fun E hE => by
      have hs2_ac : TINT_DEF_00049_AbsContSigned νs2 lamVar := fun F hF h0 => by
        have him0 := him_ac F hF h0; have ha0 := hac2 F hF h0
        rcases hadd2 F hF with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨r1, r2, e1, e2, e3⟩
        · rw [him0] at hi; cases hi
        · rw [him0] at hi; cases hi
        · rw [e2]; rw [ha0] at e1; rw [him0] at e3; congr 1
          have h10 : r1 = 0 := (by injection e1 : (0 : ℝ) = r1).symm
          have h120 : r1 + r2 = 0 := (by injection e3 : (0 : ℝ) = r1 + r2).symm
          linarith
      exact (TINT_PRO_00055_absCont_eps_delta νs2 lamVar).2.2 hs2_ac hs2 E hE
    let h1 := TINT_PRO_00037_realRep g1
    let h2 := TINT_PRO_00037_realRep g2
    have hg1_L1 := (hfin1 lam.re.isFinite).1
    have hg2_L1 := (hfin2 lam.im.isFinite).1
    have hrep_eq : ∀ {ν : TINT_DEF_00048_FiniteSignedSpace M} {νa νs : TINT_DEF_00047_SignedMeasure M}
        {g : X → TINT_DEF_00015_ExtReal},
        TINT_DEF_00049_IsRNDerivSigned νa lamVar g → TINT_DEF_00028_L1Integrable lamVar g →
        (∀ E ∈ M.sets, νs E = .finite 0) →
        (∀ E ∈ M.sets, (νa E = .posInf ∧ ν.toSigned E = .posInf) ∨
          (νs E = .posInf ∧ ν.toSigned E = .posInf) ∨
          (∃ r1 r2 : ℝ, νa E = .finite r1 ∧ νs E = .finite r2 ∧ ν.toSigned E = .finite (r1 + r2))) →
        TINT_DEF_00028_L1Integrable lamVar (ofRealFun (TINT_PRO_00037_realRep g)) ∧
        ∀ E ∈ M.sets, fval ν E = TINT_DEF_00028_l1IntegralOn lamVar E (ofRealFun (TINT_PRO_00037_realRep g)) := by
      intro ν νa νs g hder hgL1 hns0 hadd
      have hfin_g : TINT_DEF_00027_AlmostEverywhere lamVar (fun x => extAbs (g x) < posInf) :=
        (TINT_PRO_00032_zero_and_finite_ae lamVar (TINT_PRO_00030_algebra M hgL1.1 hgL1.1).2.2.2.1).2
          ((TINT_DEF_00028_l1Integrable_iff_abs lamVar g).mp hgL1).2
      have hae_g : TINT_DEF_00027_AlmostEverywhere lamVar (fun x => ofRealFun (TINT_PRO_00037_realRep g) x = g x) :=
        ae_mono hfin_g fun x hx => by
          cases hgx : g x with
          | posInf => rw [hgx] at hx; cases hx
          | negInf => rw [hgx] at hx; cases hx
          | finite r => simp only [ofRealFun, TINT_PRO_00037_realRep, hgx]; rfl
      have hrm : TINT_DEF_00023_RealMeasurable M (TINT_PRO_00037_realRep g) := fun r => by
        have hpos : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (g x)) := (TINT_PRO_00030_algebra M hgL1.1 hgL1.1).2.2.2.2.1
        have hneg : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (g x)) := (TINT_PRO_00030_algebra M hgL1.1 hgL1.1).2.2.2.2.2.1
        have hsub_m := realMeasurable_sub (realMeasurable_toReal_nn hpos) (realMeasurable_toReal_nn hneg)
        have heq_s : TINT_PRO_00037_realRep g = fun x => (extPosPart (g x)).toReal - (extNegPart (g x)).toReal :=
          funext fun x => by
            cases hgx : g x with
            | posInf => simp [TINT_PRO_00037_realRep, hgx, extPosPart, extNegPart, toReal_zero_rn]; rfl
            | negInf => simp [TINT_PRO_00037_realRep, hgx, extPosPart, extNegPart, toReal_zero_rn]; rfl
            | finite t =>
              simp only [TINT_PRO_00037_realRep, hgx, extPosPart_finite, extNegPart_finite]
              rw [ofReal_of_nonneg (le_max_right _ _), ofReal_of_nonneg (le_max_right _ _), toReal_finite, toReal_finite]
              change t = max t 0 - max (-t) 0
              by_cases ht : 0 ≤ t
              · rw [max_eq_left ht, max_eq_right (by linarith : -t ≤ 0)]; ring
              · rw [max_eq_right (le_of_not_ge ht), max_eq_left (by linarith : 0 ≤ -t)]; ring
        rw [heq_s]; exact hsub_m r
      refine ⟨(TINT_DEF_00028_l1Integrable_iff_abs lamVar _).mpr ⟨hrm, by
        rw [(TINT_PRO_00032_ae_invariance lamVar).2 (ae_mono hae_g fun x hx => by rw [hx])]
        exact ((TINT_DEF_00028_l1Integrable_iff_abs lamVar g).mp hgL1).2⟩, fun E hE => ?_⟩
      rcases hadd E hE with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨r1, r2, e1, e2, e3⟩
      · rw [fval_spec ν E] at hi; cases hi
      · rw [fval_spec ν E] at hi; cases hi
      · have hr2 : r2 = 0 := (by injection (hns0 E hE).symm.trans e2 : (0 : ℝ) = r2).symm
        have hfv : fval ν E = r1 := by
          have := (fval_spec ν E).symm.trans e3
          have h' : fval ν E = r1 + r2 := by injection this
          linarith
        rw [hfv]
        rcases hder.2.2 E hE with ⟨_, hvi⟩ | ⟨rp, rn, _, _, hrpe, hrne, hv⟩
        · rw [e1] at hvi; cases hvi
        · have hr1 : r1 = rp - rn := by have := e1.symm.trans hv; cases this; rfl
          rw [hr1]; unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
          have hpos_i : TINT_DEF_00026_nnIntegral lamVar (fun x => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun (TINT_PRO_00037_realRep g) x) (extIndicator E x))) =
              TINT_DEF_00026_nnIntegralOn lamVar E (fun x => extPosPart (g x)) :=
            (TINT_PRO_00032_ae_invariance lamVar).2 (ae_mono hae_g fun x hx => by
              by_cases hxE : x ∈ E
              · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hxE, mul_one, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
                change extPosPart (ofRealFun (TINT_PRO_00037_realRep g) x) = extPosPart (g x); rw [hx]
              · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hxE, mul_zero, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart_finite, max_self, ofReal_zero_rn])
          have hneg_i : TINT_DEF_00026_nnIntegral lamVar (fun x => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun (TINT_PRO_00037_realRep g) x) (extIndicator E x))) =
              TINT_DEF_00026_nnIntegralOn lamVar E (fun x => extNegPart (g x)) :=
            (TINT_PRO_00032_ae_invariance lamVar).2 (ae_mono hae_g fun x hx => by
              by_cases hxE : x ∈ E
              · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hxE, mul_one, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
                change extNegPart (ofRealFun (TINT_PRO_00037_realRep g) x) = extNegPart (g x); rw [hx]
              · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hxE, mul_zero, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart_finite, neg_zero, max_self, ofReal_zero_rn])
          rw [hpos_i, hneg_i, hrpe, hrne]; rfl
    obtain ⟨hh1_L1, hh1_eq⟩ := hrep_eq hder1 hg1_L1 hνs1_0 hadd1
    obtain ⟨hh2_L1, hh2_eq⟩ := hrep_eq hder2 hg2_L1 hνs2_0 hadd2
    have hind_em : ∀ {E : Set X}, E ∈ M.sets → TINT_DEF_00023_ExtMeasurable M (extIndicator E) :=
      fun {E} hE r => by
        have : { x | TINT_DEF_00015_ExtReal.finite r < extIndicator E x } =
            if r < 0 then Set.univ else if r < 1 then E else ∅ := by
          ext x; by_cases hx : x ∈ E <;> by_cases h0 : r < 0 <;> by_cases h1 : r < 1 <;>
            (simp [extIndicator, TINT_DEF_00024_indicator, hx, h0, h1]; try linarith)
        rw [this]; split_ifs
        · exact M.univ_mem
        · exact hE
        · exact M.empty_mem
    have hconst_ind_L1_v : ∀ {E : Set X} (c : ℝ), E ∈ M.sets →
        TINT_DEF_00028_L1Integrable lamVar (ofRealFun fun x => c * TINT_DEF_00024_indicator E x) ∧
        TINT_DEF_00028_l1Integral lamVar (ofRealFun fun x => c * TINT_DEF_00024_indicator E x) = c * (lamVar E).toReal := by
      intro E c hE
      have hfE : lamVar E < posInf := lt_of_le_of_lt (measure_le_univ_rn lamVar hE) hlam_fin
      obtain ⟨t, _, hte⟩ := (lt_posInf_iff_exists_finite _).mp hfE
      refine ⟨(TINT_DEF_00028_l1Integrable_iff_abs lamVar _).mpr ⟨realMeasurable_smul (realMeasurable_indicator hE) c, by
        have heq_a : (fun x => extAbs (ofRealFun (fun y => c * TINT_DEF_00024_indicator E y) x)) =
            fun x => ofReal |c| * TINT_DEF_00024_nnIndicator E x := funext fun x => by
          by_cases hx : x ∈ E
          · simp only [ofRealFun, extAbs_fin, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
          · simp only [ofRealFun, extAbs_fin, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, abs_zero, ofReal_zero_rn]
        rw [heq_a, (TINT_PRO_00032_mono_homog_null lamVar (TINT_DEF_00024_nnIndicator E) (TINT_DEF_00024_nnIndicator E)).2.2.1 |c| (abs_nonneg _),
            nnIntegral_indicator_eq lamVar hE, hte, ofReal_of_nonneg (abs_nonneg _)]
        exact finite_lt_posInf _ _⟩, ?_⟩
      by_cases hcp : 0 ≤ c
      · rw [l1Integral_ofReal_nonneg_eq lamVar _ (fun x => mul_nonneg hcp (indicator_nonneg E x))]
        have heq_a : (fun x => ofReal (c * TINT_DEF_00024_indicator E x)) =
            fun x => ofReal c * TINT_DEF_00024_nnIndicator E x := funext fun x => by
          by_cases hx : x ∈ E
          · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
          · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, ofReal_zero_rn]
        rw [heq_a, (TINT_PRO_00032_mono_homog_null lamVar (TINT_DEF_00024_nnIndicator E) (TINT_DEF_00024_nnIndicator E)).2.2.1 c hcp,
            nnIntegral_indicator_eq lamVar hE, hte, ofReal_of_nonneg hcp]; rfl
      · push Not at hcp
        unfold TINT_DEF_00028_l1Integral
        have hp0 : (fun x => extPosPart (ofRealFun (fun y => c * TINT_DEF_00024_indicator E y) x)) = fun _ => 0 :=
          funext fun x => by
            by_cases hx : x ∈ E
            · simp only [ofRealFun, extPosPart_finite, TINT_DEF_00024_indicator, if_pos hx, mul_one, max_eq_right (le_of_lt hcp), ofReal_zero_rn]
            · simp only [ofRealFun, extPosPart_finite, TINT_DEF_00024_indicator, if_neg hx, mul_zero, max_self, ofReal_zero_rn]
        have hn1 : (fun x => extNegPart (ofRealFun (fun y => c * TINT_DEF_00024_indicator E y) x)) =
            fun x => ofReal (-c) * TINT_DEF_00024_nnIndicator E x := funext fun x => by
          by_cases hx : x ∈ E
          · simp only [ofRealFun, extNegPart_finite, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, max_eq_left (by linarith : 0 ≤ -c)]
          · simp only [ofRealFun, extNegPart_finite, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, neg_zero, max_self, ofReal_zero_rn]
        rw [hp0, hn1, nnIntegral_zero_eq lamVar, toReal_zero_rn, zero_sub,
            (TINT_PRO_00032_mono_homog_null lamVar (TINT_DEF_00024_nnIndicator E) (TINT_DEF_00024_nnIndicator E)).2.2.1 (-c) (by linarith),
            nnIntegral_indicator_eq lamVar hE, hte, ofReal_of_nonneg (by linarith : 0 ≤ -c)]
        change -((-c) * t) = c * t; ring
    have hbdd_ind_L1_v : ∀ {E : Set X} {f : X → ℝ} (B : ℝ), E ∈ M.sets →
        TINT_DEF_00023_RealMeasurable M f → 0 ≤ B → (∀ x ∈ E, |f x| ≤ B) →
        TINT_DEF_00028_L1Integrable lamVar (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator E x)) := by
      intro E f B hE hfm hB hbd
      have hfE : lamVar E < posInf := lt_of_le_of_lt (measure_le_univ_rn lamVar hE) hlam_fin
      obtain ⟨t, _, hte⟩ := (lt_posInf_iff_exists_finite _).mp hfE
      refine (TINT_DEF_00028_l1Integrable_iff_abs lamVar _).mpr ⟨(TINT_PRO_00030_algebra M hfm (hind_em hE)).2.2.1, ?_⟩
      refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null lamVar _ (fun x => ofReal B * TINT_DEF_00024_nnIndicator E x)).1 fun x => ?_) ?_
      · by_cases hx : x ∈ E
        · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, ofRealFun,
            TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one, extAbs_fin]
          exact ofReal_mono_rn (hbd x hx)
        · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, ofRealFun,
            TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero, extAbs_fin, abs_zero, ofReal_zero_rn, le_refl]
      · rw [(TINT_PRO_00032_mono_homog_null lamVar (TINT_DEF_00024_nnIndicator E) (TINT_DEF_00024_nnIndicator E)).2.2.1 B hB,
            nnIntegral_indicator_eq lamVar hE, hte, ofReal_of_nonneg hB]
        exact finite_lt_posInf _ _
    -- Prove `h1^2 + h2^2 = 1` `|λ|`-a.e. (lower bound + upper bound)
    have hmod_le_int : ∀ E ∈ M.sets, ∀ u1 u2 : ℝ, u1 ^ 2 + u2 ^ 2 = 1 →
        u1 * fval lam.re E + u2 * fval lam.im E =
          TINT_DEF_00028_l1IntegralOn lamVar E (ofRealFun fun x => u1 * h1 x + u2 * h2 x) := by
      intro E hE u1 u2 _
      rw [hh1_eq E hE, hh2_eq E hE]
      have h1E : TINT_DEF_00028_L1Integrable lamVar (fun x => TINT_CNV_00002_mulMeasure (ofRealFun h1 x) (extIndicator E x)) :=
        (TINT_DEF_00028_l1Integrable_iff_abs lamVar _).mpr ⟨
          (TINT_PRO_00030_algebra M hh1_L1.1 (hind_em hE)).2.2.1,
          lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null lamVar _ (fun x => extAbs (ofRealFun h1 x))).1 fun x => by
            by_cases hx : x ∈ E
            · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hx, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one, le_refl]
            · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero, extAbs_fin, abs_zero, ofReal_zero_rn]; exact zero_le _)
            ((TINT_DEF_00028_l1Integrable_iff_abs lamVar _).mp hh1_L1).2⟩
      have h2E : TINT_DEF_00028_L1Integrable lamVar (fun x => TINT_CNV_00002_mulMeasure (ofRealFun h2 x) (extIndicator E x)) :=
        (TINT_DEF_00028_l1Integrable_iff_abs lamVar _).mpr ⟨
          (TINT_PRO_00030_algebra M hh2_L1.1 (hind_em hE)).2.2.1,
          lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null lamVar _ (fun x => extAbs (ofRealFun h2 x))).1 fun x => by
            by_cases hx : x ∈ E
            · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hx, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one, le_refl]
            · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero, extAbs_fin, abs_zero, ofReal_zero_rn]; exact zero_le _)
            ((TINT_DEF_00028_l1Integrable_iff_abs lamVar _).mp hh2_L1).2⟩
      have hlin := (TINT_PRO_00033_linearity lamVar h1E h2E u1 u2).2
      change u1 * TINT_DEF_00028_l1Integral lamVar _ + u2 * TINT_DEF_00028_l1Integral lamVar _ = _
      rw [← hlin]; unfold TINT_DEF_00028_l1IntegralOn; congr 1; funext x
      by_cases hx : x ∈ E <;>
        simp [TINT_DEF_00028_l1Add, extSmul, extIndicator, TINT_DEF_00024_indicator, hx, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    have hnorm_m : TINT_DEF_00023_RealMeasurable M (fun x => Real.sqrt (h1 x ^ 2 + h2 x ^ 2)) := by
      have hsq_m := realMeasurable_add (realMeasurable_sq hh1_L1.1) (realMeasurable_sq hh2_L1.1)
      intro r; by_cases hr : r < 0
      · convert M.univ_mem using 1; ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        show r < Real.sqrt (h1 x ^ 2 + h2 x ^ 2); linarith [Real.sqrt_nonneg (h1 x ^ 2 + h2 x ^ 2)]
      · convert hsq_m (r ^ 2) using 1; ext x; simp only [Set.mem_setOf_eq]
        change r < Real.sqrt (h1 x ^ 2 + h2 x ^ 2) ↔ r ^ 2 < h1 x ^ 2 + h2 x ^ 2
        have hnn : 0 ≤ h1 x ^ 2 + h2 x ^ 2 := by positivity
        exact ⟨fun h => by nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (h1 x ^ 2 + h2 x ^ 2)],
               fun h => by
                 by_contra hle; push Not at hle
                 nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (h1 x ^ 2 + h2 x ^ 2), show 0 ≤ r from le_of_not_gt hr]⟩
    -- Lower bound: `|h| ≥ 1` `|λ|`-a.e.
    have hlow : ∀ r : ℝ, 0 < r → r < 1 → lamVar { x | Real.sqrt (h1 x ^ 2 + h2 x ^ 2) ≤ r } = 0 := by
      intro r hr0 hr1
      let Br := { x | Real.sqrt (h1 x ^ 2 + h2 x ^ 2) ≤ r }
      have hBr_m : Br ∈ M.sets := by
        have : Br = ({ x | TINT_DEF_00015_ExtReal.finite r < .finite (Real.sqrt (h1 x ^ 2 + h2 x ^ 2)) })ᶜ := by
          ext x; simp [Br, not_lt]
        rw [this]; exact M.compl_mem (hnorm_m r)
      have hmod_E : ∀ E ∈ M.sets, E ⊆ Br → complexMod lam E ≤ r * (lamVar E).toReal := fun E hE hEBr => by
        by_cases hm0 : complexMod lam E = 0
        · rw [hm0]; exact mul_nonneg (le_of_lt hr0) (TINT_DEF_00015_NNExtReal.toReal_nonneg _)
        · have hm_pos : 0 < complexMod lam E := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hm0)
          let u1 := fval lam.re E / complexMod lam E
          let u2 := fval lam.im E / complexMod lam E
          have hu : u1 ^ 2 + u2 ^ 2 = 1 := by
            dsimp [u1, u2]; rw [div_pow, div_pow, ← add_div]
            have hsq : fval lam.re E ^ 2 + fval lam.im E ^ 2 = complexMod lam E ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
            rw [hsq, div_self (ne_of_gt (pow_pos hm_pos 2))]
          have heq_m : complexMod lam E = u1 * fval lam.re E + u2 * fval lam.im E := by
            dsimp [u1, u2]
            have hsq : fval lam.re E ^ 2 + fval lam.im E ^ 2 = complexMod lam E ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
            field_simp [ne_of_gt hm_pos]; linarith
          rw [heq_m, hmod_le_int E hE u1 u2 hu]
          have hcs_pt : ∀ x ∈ E, |u1 * h1 x + u2 * h2 x| ≤ r := fun x hx => by
            have h1' : Real.sqrt (h1 x ^ 2 + h2 x ^ 2) ≤ r := hEBr hx
            have hsq_le : h1 x ^ 2 + h2 x ^ 2 ≤ r ^ 2 := by
              have := Real.sq_sqrt (by positivity : 0 ≤ h1 x ^ 2 + h2 x ^ 2)
              nlinarith [Real.sqrt_nonneg (h1 x ^ 2 + h2 x ^ 2)]
            have hcs2 : (u1 * h1 x + u2 * h2 x) ^ 2 ≤ (u1 ^ 2 + u2 ^ 2) * (h1 x ^ 2 + h2 x ^ 2) := by
              nlinarith [sq_nonneg (u1 * h2 x - u2 * h1 x)]
            rw [hu, one_mul] at hcs2
            exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          have hlhs_L1 := hbdd_ind_L1_v r hE
            (realMeasurable_add (realMeasurable_smul hh1_L1.1 u1) (realMeasurable_smul hh2_L1.1 u2))
            (le_of_lt hr0) hcs_pt
          obtain ⟨hrhs_L1, hr_val⟩ := hconst_ind_L1_v r hE
          have hmono := (TINT_PRO_00033_mono_and_triangle lamVar hlhs_L1 hrhs_L1).1 (ae_of_all_rn lamVar fun x => by
            by_cases hx : x ∈ E
            · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hx, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one]
              show u1 * h1 x + u2 * h2 x ≤ r
              exact (abs_le.mp (hcs_pt x hx)).2
            · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero, le_refl])
          exact hmono.trans_eq hr_val
      have htv_le : lamVar Br ≤ ofReal r * lamVar Br := by
        conv_lhs => rw [hlam_eq Br hBr_m]
        refine nnSup_le ?_; rintro _ ⟨m, P, ⟨hPm, hPd, hPU⟩, rfl⟩
        calc ofReal (∑ i : Fin m, complexMod lam (P i))
            ≤ ofReal (∑ i : Fin m, r * (lamVar (P i)).toReal) :=
              ofReal_mono_rn (Finset.sum_le_sum fun i _ => hmod_E (P i) (hPm i) (hPU ▸ Set.subset_iUnion P i))
          _ = ofReal r * ofReal (∑ i : Fin m, (lamVar (P i)).toReal) := by
              rw [← Finset.mul_sum, ofReal_of_nonneg (le_of_lt hr0),
                  ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _),
                  ofReal_of_nonneg (mul_nonneg (le_of_lt hr0) (Finset.sum_nonneg fun _ _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _))]
              rfl
          _ = ofReal r * lamVar Br := by
              congr 1; rw [← hPU, TINT_PRO_00026_fin_additivity lamVar P hPm hPd]
              have hfin_i : ∀ i : Fin m, lamVar (P i) < posInf := fun i =>
                lt_of_le_of_lt (measure_le_univ_rn lamVar (hPm i)) hlam_fin
              suffices h : ∀ s : Finset (Fin m),
                  ofReal (∑ i ∈ s, (lamVar (P i)).toReal) = ∑ i ∈ s, lamVar (P i) from h Finset.univ
              intro s; classical induction s using Finset.induction with
              | empty => rw [Finset.sum_empty, Finset.sum_empty, ofReal_zero_rn]
              | insert i s hi ih =>
                rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
                obtain ⟨ti, hti, htie⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_i i)
                have hs0 : 0 ≤ ∑ j ∈ s, (lamVar (P j)).toReal := Finset.sum_nonneg fun _ _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _
                rw [htie, toReal_finite, ofReal_of_nonneg hs0, ofReal_of_nonneg (add_nonneg hti hs0)]; rfl
      obtain ⟨t, ht, hte⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn lamVar hBr_m) hlam_fin)
      rw [hte, ofReal_of_nonneg (le_of_lt hr0)] at htv_le
      rw [hte]
      exact ext_finite (by nlinarith [show t ≤ r * t from htv_le])
    -- Upper bound: `|h| ≤ 1` `|λ|`-a.e. via rational open disks `D(w, ρ)` with `|w| - ρ > 1`
    have hup : lamVar { x | 1 < Real.sqrt (h1 x ^ 2 + h2 x ^ 2) } = 0 := by
      let D : ℚ × ℚ × ℚ → Set X := fun ⟨a, b, ρ⟩ =>
        { x | (h1 x - (a : ℝ)) ^ 2 + (h2 x - (b : ℝ)) ^ 2 < (ρ : ℝ) ^ 2 }
      let idx : Set (ℚ × ℚ × ℚ) := { ⟨a, b, ρ⟩ | 0 < (ρ : ℝ) ∧ 1 < Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - (ρ : ℝ) }
      have hDm : ∀ p : ℚ × ℚ × ℚ, D p ∈ M.sets := fun ⟨a, b, ρ⟩ => by
        have hm := realMeasurable_add
          (realMeasurable_sq (realMeasurable_sub hh1_L1.1 (realMeasurable_const_rn M (a : ℝ))))
          (realMeasurable_sq (realMeasurable_sub hh2_L1.1 (realMeasurable_const_rn M (b : ℝ))))
        have heq : D (a, b, ρ) = { x | -((ρ : ℝ) ^ 2) < -((h1 x - (a : ℝ)) ^ 2 + (h2 x - (b : ℝ)) ^ 2) } := by
          ext x; simp [D]
        rw [heq]; convert realMeasurable_mul (realMeasurable_const_rn M (-1)) hm (-((ρ : ℝ) ^ 2)) using 1
        ext x; change -((ρ : ℝ) ^ 2) < -((h1 x - (a : ℝ)) ^ 2 + (h2 x - (b : ℝ)) ^ 2) ↔
          -((ρ : ℝ) ^ 2) < (-1) * ((h1 x - (a : ℝ)) ^ 2 + (h2 x - (b : ℝ)) ^ 2)
        constructor <;> intro hh <;> linarith
      have hD0 : ∀ p ∈ idx, lamVar (D p) = 0 := fun ⟨a, b, ρ⟩ ⟨hρp, hgt1⟩ => by
        by_contra hne
        have hpos : 0 < (lamVar (D (a, b, ρ))).toReal := by
          obtain ⟨t, ht, hte⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn lamVar (hDm (a, b, ρ))) hlam_fin)
          rw [hte] at hne ⊢
          exact lt_of_le_of_ne ht (fun h0 => hne (ext_finite h0.symm))
        let E := D (a, b, ρ); have hEm := hDm (a, b, ρ)
        let d1 := fval lam.re E - (a : ℝ) * (lamVar E).toReal
        let d2 := fval lam.im E - (b : ℝ) * (lamVar E).toReal
        have hdiff_le : Real.sqrt (d1 ^ 2 + d2 ^ 2) ≤ (ρ : ℝ) * (lamVar E).toReal := by
          by_cases hd0 : Real.sqrt (d1 ^ 2 + d2 ^ 2) = 0
          · rw [hd0]; exact mul_nonneg (le_of_lt hρp) (le_of_lt hpos)
          · have hd_pos : 0 < Real.sqrt (d1 ^ 2 + d2 ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
            let u1 := d1 / Real.sqrt (d1 ^ 2 + d2 ^ 2)
            let u2 := d2 / Real.sqrt (d1 ^ 2 + d2 ^ 2)
            have hu : u1 ^ 2 + u2 ^ 2 = 1 := by
              dsimp [u1, u2]
              rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity : 0 ≤ d1 ^ 2 + d2 ^ 2),
                  div_self (ne_of_gt (show 0 < d1 ^ 2 + d2 ^ 2 by
                    by_contra h0; push Not at h0
                    have : d1 ^ 2 + d2 ^ 2 = 0 := le_antisymm h0 (by positivity)
                    exact hd0 (by rw [this, Real.sqrt_zero])))]
            have heq_d : Real.sqrt (d1 ^ 2 + d2 ^ 2) = u1 * d1 + u2 * d2 := by
              dsimp [u1, u2]
              have hsq : Real.sqrt (d1 ^ 2 + d2 ^ 2) ^ 2 = d1 ^ 2 + d2 ^ 2 := Real.sq_sqrt (by positivity)
              field_simp [ne_of_gt hd_pos]; linarith
            rw [heq_d]
            have hlin_c : u1 * d1 + u2 * d2 =
                TINT_DEF_00028_l1IntegralOn lamVar E (ofRealFun fun x => u1 * (h1 x - (a : ℝ)) + u2 * (h2 x - (b : ℝ))) := by
              dsimp [d1, d2]
              have hc : u1 * (fval lam.re E - (a : ℝ) * (lamVar E).toReal) + u2 * (fval lam.im E - (b : ℝ) * (lamVar E).toReal) =
                  (u1 * fval lam.re E + u2 * fval lam.im E) - (u1 * (a : ℝ) + u2 * (b : ℝ)) * (lamVar E).toReal := by ring
              rw [hc, hmod_le_int E hEm u1 u2 hu]
              let c := u1 * (a : ℝ) + u2 * (b : ℝ)
              have hcs_d : ∀ x ∈ E, |u1 * (h1 x - (a : ℝ)) + u2 * (h2 x - (b : ℝ))| ≤ (ρ : ℝ) := fun x hx => by
                have hpt : (h1 x - (a : ℝ)) ^ 2 + (h2 x - (b : ℝ)) ^ 2 < (ρ : ℝ) ^ 2 := hx
                have hcs2 : (u1 * (h1 x - (a : ℝ)) + u2 * (h2 x - (b : ℝ))) ^ 2 ≤
                    (u1 ^ 2 + u2 ^ 2) * ((h1 x - (a : ℝ)) ^ 2 + (h2 x - (b : ℝ)) ^ 2) := by
                  nlinarith [sq_nonneg (u1 * (h2 x - (b : ℝ)) - u2 * (h1 x - (a : ℝ)))]
                rw [hu, one_mul] at hcs2
                exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
              have hf1_L1 := hbdd_ind_L1_v ((ρ : ℝ) + |c|) hEm
                (realMeasurable_add (realMeasurable_smul hh1_L1.1 u1) (realMeasurable_smul hh2_L1.1 u2))
                (by positivity) fun x hx => by
                  have he : u1 * h1 x + u2 * h2 x = (u1 * (h1 x - (a : ℝ)) + u2 * (h2 x - (b : ℝ))) + c := by dsimp [c]; ring
                  rw [he]; exact le_trans (abs_add_le _ _) (by linarith [hcs_d x hx])
              obtain ⟨hc_L1, hc_val⟩ := hconst_ind_L1_v c hEm
              have hlin := (TINT_PRO_00033_linearity lamVar hf1_L1 hc_L1 1 (-1)).2
              rw [hc_val] at hlin
              have hstep_l : TINT_DEF_00028_l1IntegralOn lamVar E (ofRealFun fun y => u1 * h1 y + u2 * h2 y) - c * (lamVar E).toReal =
                  TINT_DEF_00028_l1Integral lamVar (TINT_DEF_00028_l1Add
                    (fun x => extSmul 1 (TINT_CNV_00002_mulMeasure (ofRealFun (fun y => u1 * h1 y + u2 * h2 y) x) (extIndicator E x)))
                    (fun x => extSmul (-1) (ofRealFun (fun x => c * TINT_DEF_00024_indicator E x) x))) := by
                rw [hlin, one_mul, neg_one_mul]; unfold TINT_DEF_00028_l1IntegralOn; ring
              rw [hstep_l]; unfold TINT_DEF_00028_l1IntegralOn; congr 1; funext x
              by_cases hx : x ∈ E <;>
                (simp [TINT_DEF_00028_l1Add, extSmul, extIndicator, TINT_DEF_00024_indicator, hx, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, c]; try ring)
            rw [hlin_c]
            have hcs_d : ∀ x ∈ E, |u1 * (h1 x - (a : ℝ)) + u2 * (h2 x - (b : ℝ))| ≤ (ρ : ℝ) := fun x hx => by
              have hpt : (h1 x - (a : ℝ)) ^ 2 + (h2 x - (b : ℝ)) ^ 2 < (ρ : ℝ) ^ 2 := hx
              have hcs2 : (u1 * (h1 x - (a : ℝ)) + u2 * (h2 x - (b : ℝ))) ^ 2 ≤
                  (u1 ^ 2 + u2 ^ 2) * ((h1 x - (a : ℝ)) ^ 2 + (h2 x - (b : ℝ)) ^ 2) := by
                nlinarith [sq_nonneg (u1 * (h2 x - (b : ℝ)) - u2 * (h1 x - (a : ℝ)))]
              rw [hu, one_mul] at hcs2
              exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            have hL1_lhs := hbdd_ind_L1_v (ρ : ℝ) hEm
              (realMeasurable_add (realMeasurable_smul (realMeasurable_sub hh1_L1.1 (realMeasurable_const_rn M _)) u1)
                                  (realMeasurable_smul (realMeasurable_sub hh2_L1.1 (realMeasurable_const_rn M _)) u2))
              (le_of_lt hρp) hcs_d
            obtain ⟨hL1_rhs, hρ_val⟩ := hconst_ind_L1_v (ρ : ℝ) hEm
            have hmono := (TINT_PRO_00033_mono_and_triangle lamVar hL1_lhs hL1_rhs).1 (ae_of_all_rn lamVar fun x => by
              by_cases hx : x ∈ E
              · simp only [extIndicator, TINT_DEF_00024_indicator, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
                rw [if_pos hx, mul_one, mul_one]
                exact (abs_le.mp (hcs_d x hx)).2
              · simp only [extIndicator, TINT_DEF_00024_indicator, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
                rw [if_neg hx]; simp only [mul_zero]; exact le_refl _)
            exact hmono.trans_eq hρ_val
        have htri_rev : (Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - (ρ : ℝ)) * (lamVar E).toReal ≤ complexMod lam E := by
          have hsq_nn_ab : 0 ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hsq_nn_f : 0 ≤ fval lam.re E ^ 2 + fval lam.im E ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hsq_nn_d : 0 ≤ d1 ^ 2 + d2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hcs_real : ∀ p q r s : ℝ, p * r + q * s ≤ Real.sqrt (p ^ 2 + q ^ 2) * Real.sqrt (r ^ 2 + s ^ 2) :=
            fun p q r s => by
              have h2 : (p * r + q * s) ^ 2 ≤ (Real.sqrt (p ^ 2 + q ^ 2) * Real.sqrt (r ^ 2 + s ^ 2)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg p) (sq_nonneg q)),
                    Real.sq_sqrt (add_nonneg (sq_nonneg r) (sq_nonneg s))]
                linarith [sq_nonneg (p * s - q * r)]
              have hnn : 0 ≤ Real.sqrt (p ^ 2 + q ^ 2) * Real.sqrt (r ^ 2 + s ^ 2) :=
                mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              exact (abs_le.mp ((sq_le_sq.mp h2).trans_eq (abs_of_nonneg hnn))).2
          have hcs : fval lam.re E * (-d1) + fval lam.im E * (-d2) ≤
              complexMod lam E * Real.sqrt (d1 ^ 2 + d2 ^ 2) := by
            have := hcs_real (fval lam.re E) (fval lam.im E) (-d1) (-d2)
            rwa [neg_sq, neg_sq] at this
          have h1 : Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (lamVar E).toReal ≤
              complexMod lam E + Real.sqrt (d1 ^ 2 + d2 ^ 2) := by
            have hrew1 : (a : ℝ) * (lamVar E).toReal = fval lam.re E - d1 := by dsimp [d1]; ring
            have hrew2 : (b : ℝ) * (lamVar E).toReal = fval lam.im E - d2 := by dsimp [d2]; ring
            have hsum_sq : (Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (lamVar E).toReal) ^ 2 ≤
                (complexMod lam E + Real.sqrt (d1 ^ 2 + d2 ^ 2)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hsq_nn_ab]
              have hlhs : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (lamVar E).toReal ^ 2 =
                  (fval lam.re E - d1) ^ 2 + (fval lam.im E - d2) ^ 2 := by
                rw [← hrew1, ← hrew2]; ring
              rw [hlhs, add_sq]
              have hs1 : complexMod lam E ^ 2 = fval lam.re E ^ 2 + fval lam.im E ^ 2 := Real.sq_sqrt hsq_nn_f
              have hs2 : Real.sqrt (d1 ^ 2 + d2 ^ 2) ^ 2 = d1 ^ 2 + d2 ^ 2 := Real.sq_sqrt hsq_nn_d
              linarith [hs1, hs2, hcs]
            have hnn_l : 0 ≤ Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (lamVar E).toReal :=
              mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hpos)
            have hnn_r : 0 ≤ complexMod lam E + Real.sqrt (d1 ^ 2 + d2 ^ 2) :=
              add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            exact abs_of_nonneg hnn_l ▸ (sq_le_sq.mp hsum_sq).trans_eq (abs_of_nonneg hnn_r)
          linarith
        have hmod_le_tv : complexMod lam E ≤ (lamVar E).toReal := by
          have h1 : ofReal (complexMod lam E) ≤ lamVar E := by
            rw [hlam_eq E hEm]
            refine le_nnSup ⟨1, fun _ => E, ⟨fun _ => hEm, fun i j hij => absurd (Subsingleton.elim i j) hij, Set.iUnion_const E⟩, by simp⟩
          obtain ⟨t, _, hte⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn lamVar hEm) hlam_fin)
          rw [hte, ofReal_of_nonneg (show 0 ≤ complexMod lam E from Real.sqrt_nonneg _)] at h1
          rw [hte]; exact h1
        nlinarith
      have hsub : { x | 1 < Real.sqrt (h1 x ^ 2 + h2 x ^ 2) } ⊆ ⋃ p : idx, D p.1 := fun x hx => by
        obtain ⟨a, b, ρ, hp_idx, hdist⟩ := polar_rat_approx_rn (h1 x) (h2 x) hx
        exact Set.mem_iUnion.mpr ⟨⟨(a, b, ρ), ⟨by exact_mod_cast hp_idx.1, hp_idx.2⟩⟩, hdist⟩
      haveI : Countable idx := Set.to_countable idx
      have hU_m : (⋃ p : idx, D p.1) ∈ M.sets := by
        by_cases hne : Nonempty idx
        · obtain ⟨e, he⟩ := exists_surjective_nat idx
          have : (⋃ p : idx, D p.1) = ⋃ n : ℕ, D (e n).1 := by
            ext x; simp only [Set.mem_iUnion]; constructor
            · rintro ⟨p, hp⟩; obtain ⟨n, rfl⟩ := he p; exact ⟨n, hp⟩
            · rintro ⟨n, hn⟩; exact ⟨e n, hn⟩
          rw [this]; exact M.iUnion_mem _ fun n => hDm (e n).1
        · have : (⋃ p : idx, D p.1) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
            let ⟨p, _⟩ := Set.mem_iUnion.mp hx; hne ⟨p⟩
          rw [this]; exact M.empty_mem
      have hU_0 : lamVar (⋃ p : idx, D p.1) = 0 := by
        by_cases hne : Nonempty idx
        · obtain ⟨e, he⟩ := exists_surjective_nat idx
          have : (⋃ p : idx, D p.1) = ⋃ n : ℕ, D (e n).1 := by
            ext x; simp only [Set.mem_iUnion]; constructor
            · rintro ⟨p, hp⟩; obtain ⟨n, rfl⟩ := he p; exact ⟨n, hp⟩
            · rintro ⟨n, hn⟩; exact ⟨e n, hn⟩
          rw [this]; exact measure_null_iUnion_rn lamVar (fun n => D (e n).1) (fun n => hDm (e n).1) fun n => hD0 (e n).1 (e n).2
        · have : (⋃ p : idx, D p.1) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
            let ⟨p, _⟩ := Set.mem_iUnion.mp hx; hne ⟨p⟩
          rw [this, lamVar.empty]
      exact le_antisymm (le_trans (measure_mono_rn lamVar (hnorm_m 1) hU_m hsub) (le_of_eq hU_0)) (zero_le _)
    refine ⟨h1, h2, hh1_L1, hh2_L1, fun E hE => ⟨hh1_eq E hE, hh2_eq E hE⟩, ?_⟩
    let LowSet : ℕ → Set X := fun n => { x | Real.sqrt (h1 x ^ 2 + h2 x ^ 2) ≤ 1 - 1 / ((n : ℝ) + 2) }
    let Zlow := ⋃ n : ℕ, LowSet n
    let Zup := { x | 1 < Real.sqrt (h1 x ^ 2 + h2 x ^ 2) }
    have hZlow_nm : ∀ n : ℕ, LowSet n ∈ M.sets := fun n => by
      have : LowSet n =
          ({ x | TINT_DEF_00015_ExtReal.finite (1 - 1 / ((n : ℝ) + 2)) < .finite (Real.sqrt (h1 x ^ 2 + h2 x ^ 2)) })ᶜ := by
        ext x; simp only [LowSet, Set.mem_setOf_eq, Set.mem_compl_iff]
        exact ⟨fun h hlt => not_le_of_gt hlt h, fun h => le_of_not_gt h⟩
      rw [this]; exact M.compl_mem (hnorm_m _)
    have hZlow_m : Zlow ∈ M.sets := M.iUnion_mem LowSet hZlow_nm
    have hZlow_0 : lamVar Zlow = 0 :=
      measure_null_iUnion_rn lamVar LowSet hZlow_nm fun n => by
        have hpos_n : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
        have hle2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
        exact hlow (1 - 1 / ((n : ℝ) + 2)) (by linarith only [hle2]) (sub_lt_self 1 (one_div_pos.mpr hpos_n))
    refine ⟨Zlow ∪ Zup, M.union_mem hZlow_m (hnorm_m 1), ?_, fun x hx => ?_⟩
    · have hle := measure_union_le_rn lamVar hZlow_m (hnorm_m 1)
      have hup' : lamVar { x | TINT_DEF_00015_ExtReal.finite 1 < (fun x => TINT_DEF_00015_ExtReal.finite ((fun x => Real.sqrt (h1 x ^ 2 + h2 x ^ 2)) x)) x } = 0 := hup
      rw [hZlow_0, hup', add_zero] at hle; exact le_antisymm hle (zero_le _)
    · have hle1 : Real.sqrt (h1 x ^ 2 + h2 x ^ 2) ≤ 1 := le_of_not_gt fun hgt => hx (Or.inr hgt)
      have hge1 : 1 ≤ Real.sqrt (h1 x ^ 2 + h2 x ^ 2) := by
        by_contra hlt; push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - Real.sqrt (h1 x ^ 2 + h2 x ^ 2)))
        refine hx (Or.inl (Set.mem_iUnion.mpr ⟨n, ?_⟩))
        have hpos_d : 0 < 1 - Real.sqrt (h1 x ^ 2 + h2 x ^ 2) := by linarith only [hlt]
        have hpos_n : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
        have : 1 / ((n : ℝ) + 2) < 1 - Real.sqrt (h1 x ^ 2 + h2 x ^ 2) := by
          rw [div_lt_iff₀ hpos_n]; linarith only [(div_lt_iff₀ hpos_d).mp hn, hpos_d]
        change Real.sqrt (h1 x ^ 2 + h2 x ^ 2) ≤ 1 - 1 / ((n : ℝ) + 2)
        linarith only [this]
      have h1eq : Real.sqrt (h1 x ^ 2 + h2 x ^ 2) = 1 := le_antisymm hle1 hge1
      have := Real.sq_sqrt (add_nonneg (sq_nonneg (h1 x)) (sq_nonneg (h2 x)))
      rw [h1eq, one_pow] at this; exact this.symm

/-! ### `TINT-CEX-00031` (§11.4.6): Necesidad de `σ`-finitud en RN y finitud en `ε`–`δ` -/

/-- Medida de conteo sobre `(ℝ, ℬ(ℝ))`. -/
noncomputable def countingMeasureR : TINT_DEF_00020_Measure TINT_DEF_00019_borelSigmaR where
  toFun E := by
    classical
    exact if h : E.Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf
  empty := by simp [Set.finite_empty, zero_def]
  iUnion_disjoint E _ hd := by
    classical
    by_cases hinf : ∃ n, ¬ (E n).Finite
    · obtain ⟨n₀, hn₀⟩ := hinf
      have hU_inf : ¬ (⋃ n, E n).Finite := fun hU => hn₀ (hU.subset (Set.subset_iUnion E n₀))
      rw [dif_neg hU_inf]
      have hterm := TINT_DEF_00016_term_le_extSeries
        (fun n => if h : (E n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) n₀
      rw [dif_neg hn₀] at hterm
      exact (le_antisymm (le_posInf _) hterm).symm
    · push Not at hinf
      have hfeq : (fun n => if h : (E n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) =
          fun n => finite ((hinf n).toFinset.card : ℝ) (Nat.cast_nonneg _) :=
        funext fun n => dif_pos (hinf n)
      by_cases hU_fin : (⋃ n, E n).Finite
      · rw [dif_pos hU_fin, hfeq]
        have hvan : { n | (E n).Nonempty }.Finite := by
          let f : ℕ → ℝ := fun n => if h : (E n).Nonempty then h.some else 0
          have hsub : (f '' { n | (E n).Nonempty }) ⊆ ⋃ n, E n := by
            rintro _ ⟨n, hn, rfl⟩
            have hn' : (E n).Nonempty := hn
            dsimp [f]; rw [dif_pos hn']; exact Set.mem_iUnion.mpr ⟨n, hn'.some_mem⟩
          refine (hU_fin.subset hsub).of_finite_image fun i hi j hj heq => ?_
          have hi' : (E i).Nonempty := hi
          have hj' : (E j).Nonempty := hj
          dsimp [f] at heq; rw [dif_pos hi', dif_pos hj'] at heq
          by_contra hne
          exact Set.disjoint_left.mp (hd hne) hi'.some_mem (heq ▸ hj'.some_mem)
        have hcard : ∀ n, n ∉ hvan.toFinset → ((hinf n).toFinset.card : ℝ) = 0 := fun n hn => by
          have : ¬ (E n).Nonempty := by simpa [hvan.mem_toFinset] using hn
          simp [Set.not_nonempty_iff_eq_empty.mp this]
        have hsum_eq : ∑ n ∈ hvan.toFinset, ((hinf n).toFinset.card : ℝ) = (hU_fin.toFinset.card : ℝ) := by
          norm_cast
          have hbij : hU_fin.toFinset = hvan.toFinset.biUnion (fun n => (hinf n).toFinset) := by
            ext x; simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion]
            exact ⟨fun ⟨n, hx⟩ => ⟨n, ⟨x, hx⟩, hx⟩, fun ⟨n, _, hx⟩ => ⟨n, hx⟩⟩
          rw [hbij, Finset.card_biUnion]
          intro i _ j _ hne
          exact Finset.disjoint_left.mpr fun x hxi hxj =>
            Set.disjoint_left.mp (hd hne) ((hinf i).mem_toFinset.mp hxi) ((hinf j).mem_toFinset.mp hxj)
        exact (extSeries_hasSum_nn (fun _ => Nat.cast_nonneg _)
          (hsum_eq ▸ hasSum_sum_of_ne_finset_zero hcard)).symm
      · rw [dif_neg hU_fin, hfeq]
        have hns : ¬ Summable (fun n => ((hinf n).toFinset.card : ℝ)) := fun hs => by
          by_cases hfn : { n | (E n).Nonempty }.Finite
          · refine hU_fin ((hfn.biUnion fun n _ => hinf n).subset fun x hx => ?_)
            obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
            exact Set.mem_iUnion₂.mpr ⟨n, ⟨x, hn⟩, hn⟩
          · have ht0 : Tendsto (fun n => ((hinf n).toFinset.card : ℝ)) atTop (nhds 0) := hs.tendsto_atTop_zero
            obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ht0) (1 / 2) (by norm_num)
            obtain ⟨m, hm_ne, hm_gt⟩ := (Set.infinite_iff_exists_gt.mp hfn) K
            have hge1 : (1 : ℝ) ≤ ((hinf m).toFinset.card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨hm_ne.some, (hinf m).mem_toFinset.mpr hm_ne.some_mem⟩
            have := hK m (le_of_lt hm_gt); rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at this
            linarith
        exact (extSeries_eq_posInf_of_not_summable_rn (fun _ => Nat.cast_nonneg _) hns).symm

/-- `TINT-CEX-00031`: Necesidad de la `σ`-finitud de `μ` en Radon–Nikodym (`λ₁ ≪ #` en `[0, 1]`)
y de la finitud de `|ν|` en la caracterización `ε`–`δ` (`dν = (1/x) dλ₁` en `(0, 1)`). -/
theorem TINT_CEX_00031_no_rn_without_sigma_finite :
    let lamB : TINT_DEF_00020_Measure TINT_DEF_00019_borelSigmaR := {
      toFun := fun E => TINT_DEF_00022_lebesgueMeasure1D (E ∩ Set.Icc 0 1)
      empty := by simp [TINT_DEF_00022_lebesgueMeasure1D.empty]
      iUnion_disjoint := fun E hE hd => by
        rw [Set.iUnion_inter]
        exact TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint (fun n => E n ∩ Set.Icc 0 1)
          (fun n => TINT_DEF_00022_lebesgueSigma1D.inter_mem (borelR_subset_lebesgue1D_rn (hE n))
            (borelR_subset_lebesgue1D_rn (by
              have hc : (Set.Icc (0 : ℝ) 1)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
                fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
              simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem hc)))
          (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left)
    }
    let gInv : ℝ → TINT_DEF_00015_NNExtReal := fun x =>
      if 0 < x ∧ x < 1 then ofReal (1 / x) else 0
    (TINT_DEF_00049_AbsCont lamB countingMeasureR ∧
      (¬ ∃ f : ℝ → TINT_DEF_00015_NNExtReal, TINT_DEF_00049_IsRNDerivPos lamB countingMeasureR f) ∧
      (¬ ∃ (νa νs : TINT_DEF_00020_Measure TINT_DEF_00019_borelSigmaR) (f : ℝ → TINT_DEF_00015_NNExtReal),
        (∀ E ∈ TINT_DEF_00019_borelSigmaR.sets, νa E + νs E = lamB E) ∧
        TINT_DEF_00049_IsRNDerivPos νa countingMeasureR f ∧
        TINT_DEF_00048_MutuallySingular νs countingMeasureR)) ∧
    (∃ (hg : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D gInv),
      let ν := densityMeasure TINT_DEF_00022_lebesgueMeasure1D gInv hg
      TINT_DEF_00020_IsSigmaFinite ν ∧
      TINT_DEF_00049_AbsCont ν TINT_DEF_00022_lebesgueMeasure1D ∧
      ¬ (∀ ε > 0, ∃ δ > 0, ∀ E ∈ TINT_DEF_00022_lebesgueSigma1D.sets,
        TINT_DEF_00022_lebesgueMeasure1D E < ofReal δ → ν E < ofReal ε)) := by
  intro lamB gInv
  have hsingle_b : ∀ x : ℝ, ({x} : Set ℝ) ∈ TINT_DEF_00019_borelSigmaR.sets := fun x => by
    have hcomp : ({x} : Set ℝ)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_singleton.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hcomp
  have hcnt0 : ∀ E ∈ TINT_DEF_00019_borelSigmaR.sets, countingMeasureR E = 0 → E = ∅ := fun E _ h0 => by
    classical
    change (if h : E.Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) = 0 at h0
    split_ifs at h0 with hfin
    · have hc : hfin.toFinset.card = 0 := by
        have := congrArg TINT_DEF_00015_NNExtReal.toReal h0
        rw [toReal_zero_rn] at this
        have hcr : (hfin.toFinset.card : ℝ) = 0 := this
        exact_mod_cast hcr
      exact hfin.toFinset_eq_empty.mp (Finset.card_eq_zero.mp hc)
  have hac : TINT_DEF_00049_AbsCont lamB countingMeasureR := fun E hE h0 => by
    rw [hcnt0 E hE h0, lamB.empty]
  have hno_f : ¬ ∃ f : ℝ → TINT_DEF_00015_NNExtReal, TINT_DEF_00049_IsRNDerivPos lamB countingMeasureR f := by
    rintro ⟨f, _, hf_eq⟩
    have hf0 : ∀ x : ℝ, f x = 0 := fun x => by
      have h1 := hf_eq {x} (hsingle_b x)
      have hIcc_m : Set.Icc (0 : ℝ) 1 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        borelR_subset_lebesgue1D_rn (by
          have hcomp : (Set.Icc (0 : ℝ) 1)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
            fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
          simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem hcomp)
      have hlam0 : lamB {x} = 0 := by
        change TINT_DEF_00022_lebesgueMeasure1D ({x} ∩ Set.Icc 0 1) = 0
        have hs0 : TINT_DEF_00022_lebesgueMeasure1D {x} = 0 := by
          rw [show ({x} : Set ℝ) = Set.Icc x x by ext t; simp [le_antisymm_iff],
              lebesgue1D_Icc_eq_rn le_rfl, sub_self, ofReal_zero_rn]
        exact le_antisymm (le_trans (measure_mono_rn TINT_DEF_00022_lebesgueMeasure1D
          (TINT_DEF_00022_lebesgueSigma1D.inter_mem (borelR_subset_lebesgue1D_rn (hsingle_b x)) hIcc_m)
          (borelR_subset_lebesgue1D_rn (hsingle_b x)) Set.inter_subset_left) (le_of_eq hs0)) (zero_le _)
      have hc1 : countingMeasureR {x} = 1 := by
        classical change (if h : ({x} : Set ℝ).Finite then _ else _) = 1
        rw [dif_pos (Set.finite_singleton x)]; simp [one_def]
      have hI : TINT_DEF_00026_nnIntegralOn countingMeasureR {x} f = f x := by
        have heq_s : (fun y => f y * TINT_DEF_00024_nnIndicator {x} y) =
            fun y => f x * TINT_DEF_00024_nnIndicator {x} y := funext fun y => by
          by_cases hy : y = x <;> simp [TINT_DEF_00024_nnIndicator, hy]
        change TINT_DEF_00026_nnIntegral countingMeasureR _ = f x; rw [heq_s]
        cases hfx : f x with
        | finite r hr =>
          rw [show (fun y => finite r hr * TINT_DEF_00024_nnIndicator {x} y) =
                fun y => ofReal r * TINT_DEF_00024_nnIndicator {x} y by simp [ofReal_of_nonneg hr],
              (TINT_PRO_00032_mono_homog_null countingMeasureR (TINT_DEF_00024_nnIndicator {x}) (TINT_DEF_00024_nnIndicator {x})).2.2.1 r hr,
              nnIntegral_indicator_eq countingMeasureR (hsingle_b x), hc1, mul_one, ofReal_of_nonneg hr]
        | posInf =>
          have hge : ∀ M : ℕ, finite (M : ℝ) (Nat.cast_nonneg M) ≤
              TINT_DEF_00026_nnIntegral countingMeasureR (fun y => posInf * TINT_DEF_00024_nnIndicator {x} y) := fun M =>
            calc finite (M : ℝ) (Nat.cast_nonneg M)
                = ofReal (M : ℝ) * countingMeasureR {x} := by rw [hc1, mul_one, ofReal_of_nonneg (Nat.cast_nonneg M)]
              _ = TINT_DEF_00026_nnIntegral countingMeasureR (fun y => ofReal (M : ℝ) * TINT_DEF_00024_nnIndicator {x} y) := by
                  rw [(TINT_PRO_00032_mono_homog_null countingMeasureR (TINT_DEF_00024_nnIndicator {x}) (TINT_DEF_00024_nnIndicator {x})).2.2.1 (M : ℝ) (Nat.cast_nonneg M),
                      nnIntegral_indicator_eq countingMeasureR (hsingle_b x)]
              _ ≤ _ := (TINT_PRO_00032_mono_homog_null countingMeasureR _ _).1 fun y => by
                  by_cases hy : y = x <;> simp [TINT_DEF_00024_nnIndicator, hy]
          rcases lt_or_eq_of_le (le_posInf (TINT_DEF_00026_nnIntegral countingMeasureR (fun y => posInf * TINT_DEF_00024_nnIndicator {x} y))) with hlt | heq
          · obtain ⟨R, _, hR⟩ := (lt_posInf_iff_exists_finite _).mp hlt
            obtain ⟨M, hM⟩ := exists_nat_gt R
            have hgeM := hge M; rw [hR] at hgeM; linarith [show (M : ℝ) ≤ R from hgeM]
          · exact heq
      rw [hlam0, hI] at h1; exact h1.symm
    have h1 := hf_eq Set.univ TINT_DEF_00019_borelSigmaR.univ_mem
    have h0 : TINT_DEF_00026_nnIntegralOn countingMeasureR Set.univ f = 0 := by
      rw [nnIntegralOn_univ, show f = fun _ => 0 from funext hf0]; exact nnIntegral_zero_eq countingMeasureR
    have hlam1 : lamB Set.univ = 1 := by
      change TINT_DEF_00022_lebesgueMeasure1D (Set.univ ∩ Set.Icc 0 1) = 1
      rw [Set.univ_inter, lebesgue1D_Icc_eq_rn zero_le_one, sub_zero, ofReal_one_rn]
    rw [h0, hlam1] at h1
    have h1r := congrArg TINT_DEF_00015_NNExtReal.toReal h1
    rw [toReal_zero_rn] at h1r
    change (1 : ℝ) = 0 at h1r
    norm_num at h1r
  refine ⟨⟨hac, hno_f, ?_⟩, ?_⟩
  · rintro ⟨νa, νs, f, hsum, hf, A, B, hA, hB, _, hU, hνsB, hcntA⟩
    have hA0 : A = ∅ := hcnt0 A hA hcntA
    have hB1 : B = Set.univ := by rw [hA0, Set.empty_union] at hU; exact hU
    rw [hB1] at hνsB
    exact hno_f ⟨f, hf.1, fun E hE => by
      have hνsE : νs E = 0 := le_antisymm (le_trans (measure_le_univ_rn νs hE) (le_of_eq hνsB)) (zero_le _)
      have := hsum E hE; rw [hνsE, add_zero] at this; rw [← this, hf.2 E hE]⟩
  · -- Parte (2): `dν = (1/x) dλ₁` en `(0, 1)` es `σ`-finita, `ν ≪ λ₁`, pero falla `ε`–`δ` con `ε = 1`
    have hIoo_m : ∀ a b : ℝ, Set.Ioo a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun a b =>
      borelR_subset_lebesgue1D_rn fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioo)
    have hIco_m : ∀ a b : ℝ, Set.Ico a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun a b => by
      by_cases hab : a < b
      · rw [show Set.Ico a b = Set.Ioo a b ∪ {a} by
          ext x; simp only [Set.mem_Ico, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
          constructor
          · intro h; exact (eq_or_lt_of_le h.1).elim (fun e => Or.inr e.symm) (fun l => Or.inl ⟨l, h.2⟩)
          · rintro (h | rfl); exact ⟨le_of_lt h.1, h.2⟩; exact ⟨le_rfl, hab⟩]
        exact TINT_DEF_00022_lebesgueSigma1D.union_mem (hIoo_m a b)
          (borelR_subset_lebesgue1D_rn (hsingle_b a))
      · rw [Set.Ico_eq_empty hab]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
    have hg_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D gInv := fun r => by
      by_cases hr : r < 0
      · convert TINT_DEF_00022_lebesgueSigma1D.univ_mem using 1
        ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, gInv]
        by_cases hx : 0 < x ∧ x < 1
        · simp only [if_pos hx]; rw [ofReal_of_nonneg (div_nonneg zero_le_one (le_of_lt hx.1))]
          show r < 1 / x; exact lt_of_lt_of_le hr (div_nonneg zero_le_one (le_of_lt hx.1))
        · simp [hx]; exact hr
      · by_cases hr1 : r < 1
        · convert hIoo_m 0 1 using 1; ext x
          simp only [Set.mem_setOf_eq, Set.mem_Ioo, gInv]
          by_cases hx : 0 < x ∧ x < 1
          · rw [if_pos hx, ofReal_of_nonneg (div_nonneg zero_le_one (le_of_lt hx.1))]
            exact ⟨fun _ => hx, fun _ => show r < 1 / x by have : 1 < 1 / x := (one_lt_div hx.1).mpr hx.2; linarith⟩
          · rw [if_neg hx]; exact ⟨fun h => absurd (show r < 0 from h) (not_lt_of_ge (le_of_not_gt hr)), fun h => absurd h hx⟩
        · convert hIoo_m 0 (1 / r) using 1; ext x
          simp only [Set.mem_setOf_eq, Set.mem_Ioo, gInv]
          have hrp : 0 < r := by linarith
          by_cases hx : 0 < x ∧ x < 1
          · rw [if_pos hx, ofReal_of_nonneg (div_nonneg zero_le_one (le_of_lt hx.1))]
            change r < 1 / x ↔ 0 < x ∧ x < 1 / r
            constructor
            · intro hlt; exact ⟨hx.1, (lt_div_iff₀ hrp).mpr (by linarith [(lt_div_iff₀ hx.1).mp hlt])⟩
            · rintro ⟨_, hlt⟩; exact (lt_div_iff₀ hx.1).mpr (by linarith [(lt_div_iff₀ hrp).mp hlt])
          · rw [if_neg hx]; refine ⟨fun h => absurd (show r < 0 from h) (not_lt_of_ge (le_of_lt hrp)), fun h => ?_⟩
            exact absurd ⟨h.1, lt_of_lt_of_le h.2 (div_le_one_of_le₀ (le_of_not_gt hr1) (le_of_lt hrp))⟩ hx
    refine ⟨hg_m, ?_, ?_, ?_⟩
    · let ν := densityMeasure TINT_DEF_00022_lebesgueMeasure1D gInv hg_m
      let Xk : ℕ → Set ℝ := fun k => match k with
        | 0 => (Set.Ioo 0 1)ᶜ
        | m + 1 => Set.Ico (1 / ((m : ℝ) + 2)) 1
      have hXk_m : ∀ k, Xk k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => by
        cases k with
        | zero => exact TINT_DEF_00022_lebesgueSigma1D.compl_mem (hIoo_m 0 1)
        | succ m => exact hIco_m _ 1
      have hXk_U : (⋃ k, Xk k) = Set.univ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hx : 0 < x ∧ x < 1
        · obtain ⟨m, hm⟩ := exists_nat_gt (1 / x)
          refine ⟨m + 1, ?_, hx.2⟩
          rw [div_le_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ hx.1).mp hm]
        · exact ⟨0, hx⟩
      refine ⟨Xk, hXk_m, hXk_U, fun k => ?_⟩
      cases k with
      | zero =>
        change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => gInv x * TINT_DEF_00024_nnIndicator (Set.Ioo 0 1)ᶜ x) < posInf
        have h0 : (fun x => gInv x * TINT_DEF_00024_nnIndicator (Set.Ioo 0 1)ᶜ x) = fun _ => 0 :=
          funext fun x => by
            by_cases hx : 0 < x ∧ x < 1
            · simp [TINT_DEF_00024_nnIndicator, hx]
            · simp [gInv, TINT_DEF_00024_nnIndicator, hx]
        rw [h0, nnIntegral_zero_eq]; exact finite_lt_posInf 0 le_rfl
      | succ m =>
        change TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => gInv x * TINT_DEF_00024_nnIndicator (Set.Ico (1 / ((m : ℝ) + 2)) 1) x) < posInf
        have hle : ∀ x, gInv x * TINT_DEF_00024_nnIndicator (Set.Ico (1 / ((m : ℝ) + 2)) 1) x ≤
            ofReal ((m : ℝ) + 2) * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x := fun x => by
          by_cases hx : x ∈ Set.Ico (1 / ((m : ℝ) + 2)) 1
          · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
            have hxI : x ∈ Set.Icc 0 1 := ⟨le_of_lt hx0, le_of_lt hx.2⟩
            simp only [TINT_DEF_00024_nnIndicator, if_pos hx, if_pos hxI, mul_one]
            dsimp only [gInv]; rw [if_pos ⟨hx0, hx.2⟩]
            exact ofReal_mono_rn ((div_le_iff₀ hx0).mpr (by linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)).mp hx.1]))
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; exact zero_le _
        refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null _ _ _).1 hle) ?_
        rw [(TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00024_nnIndicator (Set.Icc 0 1)) (TINT_DEF_00024_nnIndicator (Set.Icc 0 1))).2.2.1 ((m : ℝ) + 2) (by positivity),
            nnIntegral_indicator_eq _ (borelR_subset_lebesgue1D_rn (by
              have hcomp : (Set.Icc (0 : ℝ) 1)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
                fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
              simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem hcomp)),
            lebesgue1D_Icc_eq_rn zero_le_one, ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2),
            ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)]
        exact finite_lt_posInf _ _
    · intro E hE hμ0; exact (TINT_PRO_00032_mono_homog_null _ gInv gInv).2.2.2 E hE hμ0
    · intro hall
      obtain ⟨δ, hδ, hδp⟩ := hall 1 zero_lt_one
      let δ' := min δ 1
      have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
      have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
      let Eδ := Set.Ioo 0 (δ' / 2)
      have hμ_E : TINT_DEF_00022_lebesgueMeasure1D Eδ < ofReal δ := by
        have hle := measure_mono_rn TINT_DEF_00022_lebesgueMeasure1D (hIoo_m 0 (δ' / 2))
          (borelR_subset_lebesgue1D_rn (by
            have hcomp : (Set.Icc (0 : ℝ) (δ' / 2))ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
              fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
            simpa using TINT_DEF_00019_borelSigmaR.compl_mem hcomp)) Set.Ioo_subset_Icc_self
        rw [lebesgue1D_Icc_eq_rn (by linarith), ofReal_of_nonneg (by linarith)] at hle
        rw [ofReal_of_nonneg (le_of_lt hδ)]
        exact lt_of_le_of_lt hle (show δ' / 2 - 0 < δ by linarith [min_le_left δ 1])
      have hν_lt1 := hδp Eδ (hIoo_m 0 (δ' / 2)) hμ_E
      -- Sin embargo `ν(Eδ) ≥ 2` usando 4 intervalos disjuntos `I_k = (δ'/2^{k+1}, δ'/2^k)` (`k = 1..4`)
      let Ik : ℕ → Set ℝ := fun k => Set.Ioo (δ' / (2 : ℝ) ^ (k + 2)) (δ' / (2 : ℝ) ^ (k + 1))
      have hIk_m : ∀ k, Ik k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => hIoo_m _ _
      have hIk_sub : ∀ k, Ik k ⊆ Eδ := fun k x ⟨hx1, hx2⟩ =>
        ⟨lt_trans (by positivity) hx1, lt_of_lt_of_le hx2 (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
              _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith)⟩
      have hIk_disj : Pairwise (Disjoint on Ik) := fun i j hij => by
        wlog hlt : i < j generalizing i j
        · exact (this j i hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
        refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
        have h1 : δ' / (2 : ℝ) ^ (j + 1) ≤ δ' / (2 : ℝ) ^ (i + 2) :=
          div_le_div_of_nonneg_left (le_of_lt hδ'_pos) (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        linarith [hx1.1, hx2.2]
      have hIk_vol : ∀ k, TINT_DEF_00022_lebesgueMeasure1D (Ik k) = ofReal (δ' / (2 : ℝ) ^ (k + 2)) := fun k => by
        have h1 : Set.Ioo (δ' / (2 : ℝ) ^ (k + 2)) (δ' / (2 : ℝ) ^ (k + 1)) =
            Set.Icc (δ' / (2 : ℝ) ^ (k + 2)) (δ' / (2 : ℝ) ^ (k + 1)) \
              ({δ' / (2 : ℝ) ^ (k + 2)} ∪ {δ' / (2 : ℝ) ^ (k + 1)}) := by
          ext x; simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨le_of_lt h1, le_of_lt h2⟩, fun h => h.elim (fun e => ne_of_gt h1 e) (fun e => ne_of_lt h2 e)⟩,
                 fun ⟨⟨h1, h2⟩, hn⟩ => ⟨lt_of_le_of_ne h1 (fun e => hn (Or.inl e.symm)), lt_of_le_of_ne h2 (fun e => hn (Or.inr e))⟩⟩
        have hpair_0 : TINT_DEF_00022_lebesgueMeasure1D ({δ' / (2 : ℝ) ^ (k + 2)} ∪ {δ' / (2 : ℝ) ^ (k + 1)}) = 0 := by
          have hfin_p : (TINT_DEF_00022_embed1D '' ({δ' / (2 : ℝ) ^ (k + 2)} ∪ {δ' / (2 : ℝ) ^ (k + 1)})).Finite :=
            ((Set.finite_singleton _).union (Set.finite_singleton _)).image TINT_DEF_00022_embed1D
          exact (TINT_PRO_00027_countable_null (show (1 : ℕ) ≤ 1 by decide) hfin_p.countable).1
        have hpair_m : ({δ' / (2 : ℝ) ^ (k + 2)} ∪ {δ' / (2 : ℝ) ^ (k + 1)}) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
          TINT_DEF_00022_lebesgueSigma1D.union_mem (borelR_subset_lebesgue1D_rn (hsingle_b (δ' / (2 : ℝ) ^ (k + 2))))
            (borelR_subset_lebesgue1D_rn (hsingle_b (δ' / (2 : ℝ) ^ (k + 1))))
        have hcc_m : Set.Icc (δ' / (2 : ℝ) ^ (k + 2)) (δ' / (2 : ℝ) ^ (k + 1)) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
          borelR_subset_lebesgue1D_rn (by
            have hcomp : (Set.Icc (δ' / (2 : ℝ) ^ (k + 2)) (δ' / (2 : ℝ) ^ (k + 1)))ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
              fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
            simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem hcomp)
        have hsub_cc : ({δ' / (2 : ℝ) ^ (k + 2)} ∪ {δ' / (2 : ℝ) ^ (k + 1)}) ⊆ Set.Icc (δ' / (2 : ℝ) ^ (k + 2)) (δ' / (2 : ℝ) ^ (k + 1)) := by
          have hle_ab : δ' / (2 : ℝ) ^ (k + 2) ≤ δ' / (2 : ℝ) ^ (k + 1) :=
            div_le_div_of_nonneg_left (le_of_lt hδ'_pos) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
          rintro x (rfl | rfl) <;> [exact ⟨le_rfl, hle_ab⟩; exact ⟨hle_ab, le_rfl⟩]
        have hsp := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hpair_m hcc_m hsub_cc).1
        rw [hpair_0, zero_add, ← h1] at hsp
        rw [← hsp, lebesgue1D_Icc_eq_rn (div_le_div_of_nonneg_left (le_of_lt hδ'_pos) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))]
        congr 1; rw [pow_succ]; ring
      have hge_half : ∀ k, ofReal (1 / 2 : ℝ) ≤ TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Ik k) gInv := fun k => by
        have hpt : ∀ x, ofReal ((2 : ℝ) ^ (k + 1) / δ') * TINT_DEF_00024_nnIndicator (Ik k) x ≤
            gInv x * TINT_DEF_00024_nnIndicator (Ik k) x := fun x => by
          by_cases hx : x ∈ Ik k
          · have hxE := hIk_sub k hx
            simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
            dsimp only [gInv]; rw [if_pos ⟨hxE.1, lt_of_lt_of_le hxE.2 (by linarith)⟩]
            exact ofReal_mono_rn (by
              rw [div_le_div_iff₀ hδ'_pos hxE.1]
              have hlt' : x * (2 : ℝ) ^ (k + 1) < δ' := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))).mp hx.2
              linarith)
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; exact zero_le _
        have hI := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
          (fun x => ofReal ((2 : ℝ) ^ (k + 1) / δ') * TINT_DEF_00024_nnIndicator (Ik k) x)
          (fun x => gInv x * TINT_DEF_00024_nnIndicator (Ik k) x)).1 hpt
        rw [(TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00024_nnIndicator (Ik k)) (TINT_DEF_00024_nnIndicator (Ik k))).2.2.1 _ (by positivity), nnIntegral_indicator_eq _ (hIk_m k),
            hIk_vol k, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity)] at hI
        calc ofReal (1 / 2 : ℝ)
            = finite ((2 : ℝ) ^ (k + 1) / δ' * (δ' / (2 : ℝ) ^ (k + 2))) (by positivity) := by
              rw [ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              exact ext_finite (by
                rw [show (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) * 2 from pow_succ 2 (k + 1)]
                field_simp [ne_of_gt hδ'_pos])
          _ ≤ _ := hI
      have hge_2 : ofReal (1 : ℝ) ≤ densityMeasure TINT_DEF_00022_lebesgueMeasure1D gInv hg_m Eδ := by
        let ν := densityMeasure TINT_DEF_00022_lebesgueMeasure1D gInv hg_m
        have hsub_2 : Ik 0 ∪ Ik 1 ⊆ Eδ := Set.union_subset (hIk_sub 0) (hIk_sub 1)
        calc ofReal (1 : ℝ)
            = ofReal (1 / 2 : ℝ) + ofReal (1 / 2 : ℝ) := by
              rw [ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              exact ext_finite (by norm_num)
          _ ≤ ν (Ik 0) + ν (Ik 1) := add_le_add' (hge_half 0) (hge_half 1)
          _ = ν (Ik 0 ∪ Ik 1) := (TINT_PRO_00026_union_disjoint ν (hIk_m 0) (hIk_m 1) (hIk_disj (by decide))).symm
          _ ≤ ν Eδ := measure_mono_rn ν (TINT_DEF_00022_lebesgueSigma1D.union_mem (hIk_m 0) (hIk_m 1)) (hIoo_m 0 (δ' / 2)) hsub_2
      exact absurd hν_lt1 (not_lt_of_ge hge_2)

end TratadoIntegracion.Chapter11.RadonNikodym
