/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.RiemannEquiv
import TratadoIntegracion.Chapter2.AlgebraProperties
import TratadoIntegracion.Chapter2.Pathologies
import TratadoIntegracion.Chapter3.RiemannStieltjes
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter6.RiemannComparisonVolterra
import TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
import TratadoIntegracion.Chapter12.AbsoluteObstruction
import TratadoIntegracion.Chapter13.CousinGauge
import TratadoIntegracion.Chapter13.HKIntegralBasic
import TratadoIntegracion.Chapter13.NullSetsAndExamples
import TratadoIntegracion.Chapter13.UniversalFTC
import TratadoIntegracion.Chapter14.AbsoluteHKLattice

/-!
# Capítulo 14 (§§14.3–14.4) — Convergencia en `ℋ𝒦`, inclusión estricta `ℛ ⊂neq ℒ¹ ⊂neq ℋ𝒦` y caracterización cuádruple

Certificación formal de nivel `lean-structural` sobre `ℝ` (100 % `choice-use: AC_omega`,
cero `AC` pleno y cero `DC`) para los cinco resultados de las Secciones 14.3 y 14.4 del
*Tratado de integración* (`TINT-C14 v1.0.0`):

- `TINT-THM-00073` (`Teorema 14.3.1`, `AC_omega`): convergencia monótona creciente y
  decreciente en `ℋ𝒦([a, b])` vía calibre diagonal determinista (`Nat.find`) y
  el lema de Henstock–Saks;
- `TINT-COR-00024` (`Corolario 14.3.2`, `AC_omega`): lema de Fatou inferior y superior en
  `ℋ𝒦([a, b])`;
- `TINT-THM-00074` (`Teorema 14.3.3`, `AC_omega`): convergencia dominada en `ℋ𝒦([a, b])`;
- `TINT-THM-00075` (`Teorema 14.4.1`, `AC_omega`): prolongación `ℒ¹([a, b], λ₁) ⊆ ℋ𝒦([a, b])`
  con igualdad de valores (escalera de 5 pasos sin el módulo de Vitali del Cap. 5) e inclusiones estrictas
  `ℛ([a, b]) ⊂neq ℒ¹([a, b], λ₁) ⊂neq ℋ𝒦([a, b])`;
- `TINT-THM-00076` (`Teorema 14.4.2`, `AC_omega`): caracterización cuádruple
  `|f| ∈ ℋ𝒦 ↔ f ∈ ℒ¹ ↔ F ∈ BV ↔ F ∈ AC` e igualdad exacta `∫ |f| dλ₁ = ℋ𝒦∫ |f| = V_a^b(F)`.

Aislamiento fundacional (`DQA-18`): cero importaciones directas del módulo de Vitali del Cap. 5.
-/

namespace TratadoIntegracion.Chapter14.HKConvergenceLebesgue

open Filter Topology
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.RiemannEquiv
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.Pathologies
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
open TratadoIntegracion.Chapter6.RiemannComparisonVolterra
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
open TratadoIntegracion.Chapter12.AbsoluteObstruction
open TratadoIntegracion.Chapter13.CousinGauge
open TratadoIntegracion.Chapter13.HKIntegralBasic
open TratadoIntegracion.Chapter13.NullSetsAndExamples
open TratadoIntegracion.Chapter13.UniversalFTC
open TratadoIntegracion.Chapter14.AbsoluteHKLattice

/-! ## Auxiliares de medida nula, uniones numerables y subparticiones filtradas -/

private lemma lebesgueOuter1D_iUnion_zero {E : ℕ → Set ℝ}
    (hE : ∀ n, TINT_DEF_00022_lebesgueOuter1D (E n) = 0) :
    TINT_DEF_00022_lebesgueOuter1D (⋃ n, E n) = 0 := by
  refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
  calc TINT_DEF_00022_lebesgueOuter1D (⋃ n, E n)
      ≤ TINT_DEF_00016_extSeries (fun n => TINT_DEF_00022_lebesgueOuter1D (E n)) :=
        TINT_DEF_00022_lebesgueOuter1D.iUnion_le E
    _ = TINT_DEF_00016_extSeries (fun _ => 0) := by simp [hE]
    _ = 0 := TINT_DEF_00016_extSeries_zero

private lemma mulMeasure_finite (x y : ℝ) :
    TINT_CNV_00002_mulMeasure (.finite x) (.finite y) = .finite (x * y) := by
  simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]

private lemma extAbs_L1_of_L1 {a b : ℝ} {f : ℝ → ℝ}
    (hL1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x))) :
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun (fun y => |f y|) x) (extIndicator (Set.Icc a b) x)) := by
  rw [TINT_DEF_00028_l1Integrable_iff_abs] at hL1 ⊢
  have heq_abs : (fun x => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun (fun y => |f y|) x)
      (extIndicator (Set.Icc a b) x))) =
      fun x => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) := by
    ext x
    rw [extAbs_mulIndicator, extAbs_mulIndicator, ofRealFun, ofRealFun,
      TratadoIntegracion.Chapter6.DominatedConvergence.extAbs_finite,
      TratadoIntegracion.Chapter6.DominatedConvergence.extAbs_finite, abs_abs]
  have heq_e : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun (fun y => |f y|) x)
      (extIndicator (Set.Icc a b) x)) =
      fun x => (extAbs (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x))).toExtReal := by
    ext x
    unfold ofRealFun extIndicator TINT_DEF_00024_indicator
    by_cases hx : x ∈ Set.Icc a b
    · rw [if_pos hx, mulMeasure_finite, mulMeasure_finite, mul_one, mul_one,
        TratadoIntegracion.Chapter6.DominatedConvergence.extAbs_finite,
        ofReal_of_nonneg (abs_nonneg _), TINT_DEF_00015_NNExtReal.toExtReal]
    · rw [if_neg hx, mulMeasure_finite, mulMeasure_finite, mul_zero, mul_zero,
        TratadoIntegracion.Chapter6.DominatedConvergence.extAbs_finite, abs_zero,
        ofReal_of_nonneg le_rfl, TINT_DEF_00015_NNExtReal.toExtReal]
  refine ⟨?_, by rw [heq_abs]; exact hL1.2⟩
  rw [heq_e]
  exact (TINT_PRO_00030_algebra _ hL1.1 hL1.1).2.2.2.1

private lemma meas1D_eq_outer (s : Set ℝ) :
    TINT_DEF_00022_lebesgueMeasure1D s = TINT_DEF_00022_lebesgueOuter1D s := rfl

private lemma ofReal_add_nn_eq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ofReal r + ofReal s = ofReal (r + s) := by
  rw [ofReal_of_nonneg hr, ofReal_of_nonneg hs, ofReal_of_nonneg (add_nonneg hr hs)]
  rfl

private lemma dyadicApprox_le_nat {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (f : X → TINT_DEF_00015_NNExtReal) (hf : TINT_DEF_00023_NNMeasurable M f)
    (k : ℕ) (x : X) :
    (TINT_THM_00028_dyadicApprox f hf k).toFun x ≤ (k : ℝ) := by
  by_cases htop : x ∈ TINT_THM_00028_dyadicTop f k
  · rw [dyadicApprox_eval_top hf k htop]
  · have hlt : f x < finite (k : ℝ) (Nat.cast_nonneg k) := lt_of_not_ge htop
    obtain ⟨j, hj, hxj⟩ := exists_dyadicLevel_of_lt f k hlt
    rw [dyadicApprox_eval_level hf k hj hxj]
    have hj_le : j ≤ k * 2 ^ k := by omega
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    exact (div_le_iff₀ h2pos).mpr (by exact_mod_cast hj_le)

private lemma ae_iff_outer_zero {P : ℝ → Prop} :
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D P ↔
      TINT_DEF_00022_lebesgueOuter1D { x : ℝ | ¬ P x } = 0 := by
  constructor
  · rintro ⟨N, _, hN0, hsub⟩
    have hle : TINT_DEF_00022_lebesgueOuter1D { x : ℝ | ¬ P x } ≤
        TINT_DEF_00022_lebesgueOuter1D N :=
      TINT_DEF_00022_lebesgueOuter1D.mono (fun x hx => by
        by_contra hmem; exact hx (hsub x hmem))
    exact le_antisymm (le_trans hle (le_of_eq (by rw [← meas1D_eq_outer]; exact hN0)))
      (TINT_DEF_00015_NNExtReal.zero_le _)
  · intro h0
    have hm := lebesgue1D_mem_of_outer_zero h0
    exact ⟨{ x : ℝ | ¬ P x }, hm.1, hm.2, fun _ hnot => not_not.mp hnot⟩

private lemma ae_mono {P Q : ℝ → Prop} (hPQ : ∀ x, P x → Q x)
    (hP : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D P) :
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D Q := by
  rw [ae_iff_outer_zero] at hP ⊢
  exact le_antisymm
    (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono (fun x hQ hP' => hQ (hPQ x hP')))
      (le_of_eq hP))
    (TINT_DEF_00015_NNExtReal.zero_le _)

private lemma ae_of_forall {P : ℝ → Prop} (hP : ∀ x, P x) :
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D P := by
  rw [ae_iff_outer_zero]
  have he : { x : ℝ | ¬ P x } = ∅ := by ext x; simp [hP x]
  rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty

private lemma ae_all_nat {P : ℕ → ℝ → Prop}
    (h : ∀ n, TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D (P n)) :
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D (fun x => ∀ n, P n x) := by
  rw [ae_iff_outer_zero]
  have hsub : { x : ℝ | ¬ ∀ n, P n x } ⊆ ⋃ n, { x : ℝ | ¬ P n x } := by
    intro x hx
    push Not at hx
    exact Set.mem_iUnion.mpr hx
  have hzero : TINT_DEF_00022_lebesgueOuter1D (⋃ n, { x : ℝ | ¬ P n x }) = 0 :=
    lebesgueOuter1D_iUnion_zero (fun n => (ae_iff_outer_zero.mp (h n)))
  exact le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hsub) (le_of_eq hzero))
    (TINT_DEF_00015_NNExtReal.zero_le _)

private lemma ae_and {P Q : ℝ → Prop}
    (hP : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D P)
    (hQ : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D Q) :
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D (fun x => P x ∧ Q x) := by
  rw [ae_iff_outer_zero]
  have hsub : { x : ℝ | ¬ (P x ∧ Q x) } ⊆ { x : ℝ | ¬ P x } ∪ { x : ℝ | ¬ Q x } := by
    intro x hx
    simp only [Set.mem_setOf_eq, not_and_or] at hx
    exact hx
  refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
  calc TINT_DEF_00022_lebesgueOuter1D { x : ℝ | ¬ (P x ∧ Q x) }
      ≤ TINT_DEF_00022_lebesgueOuter1D { x : ℝ | ¬ P x } +
        TINT_DEF_00022_lebesgueOuter1D { x : ℝ | ¬ Q x } :=
        le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hsub) (lebesgue1D_union_le _ _)
    _ = 0 + 0 := by rw [ae_iff_outer_zero.mp hP, ae_iff_outer_zero.mp hQ]
    _ = 0 := zero_add 0

/-- Subpartición construida a partir de un subconjunto `S` de índices de una partición `(P, tag)`. -/
private noncomputable def filterSubpartition {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
    (S : Finset (Fin P.n)) : TINT_DEF_00053_TaggedSubpartition a b where
  m := S.card
  u j := P.leftPt (S.equivFin.symm j).val
  v j := P.rightPt (S.equivFin.symm j).val
  ξ j := tag.ξ (S.equivFin.symm j).val
  left_ge _ := (P.subset_Icc _ (P.pts_mem _)).1
  lt_right _ := P.leftPt_lt_rightPt _
  right_le _ := (P.subset_Icc _ (P.pts_mem _)).2
  tag_mem _ := tag.mem_sub _
  disjoint_Ioo _ _ hne :=
    partition_Ioo_disjoint P (fun heq => hne (S.equivFin.symm.injective (Subtype.ext heq)))

private lemma filterSubpartition_sum_eq {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
    (S : Finset (Fin P.n)) (g : Fin P.n → ℝ) :
    ∑ j : Fin (filterSubpartition P tag S).m, g (S.equivFin.symm j).val =
      ∑ i ∈ S, g i := by
  rw [← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv S.equivFin.symm
    (fun j => g (S.equivFin.symm j).val)
    (fun s => g s.val)
    (fun _ => rfl)

/-! ## `TINT-THM-00073` — Teorema 14.3.1: Convergencia monótona en `ℋ𝒦([a, b])` (`AC_omega`) -/

/-- Núcleo puntual de convergencia monótona creciente en `ℋ𝒦([a, b])` con `0 ≤ f_k ↑ f`. -/
private theorem hk_mct_inc_pointwise {a b I : ℝ} (hab : a < b)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hfk : ∀ k, TINT_DEF_00054_HKIntegrable a b (f k))
    (_hnn : ∀ k x, x ∈ Set.Icc a b → 0 ≤ f k x)
    (hmono : ∀ k x, x ∈ Set.Icc a b → f k x ≤ f (k + 1) x)
    (hlim : ∀ x ∈ Set.Icc a b, Tendsto (fun k => f k x) atTop (nhds (g x)))
    (hle_I : ∀ k, TINT_DEF_00054_hkIntegral a b (f k) ≤ I)
    (hI_lim : Tendsto (fun k => TINT_DEF_00054_hkIntegral a b (f k)) atTop (nhds I)) :
    TINT_DEF_00054_HasHKIntegral a b g I := by
  classical
  have hmono_le : ∀ {j k : ℕ} {x : ℝ}, j ≤ k → x ∈ Set.Icc a b → f j x ≤ f k x := by
    intro j k x hjk hx
    induction k with
    | zero =>
      have : j = 0 := by omega
      subst this; exact le_rfl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (hmono k x hx)
  have hle_g : ∀ k x, x ∈ Set.Icc a b → f k x ≤ g x := fun k x hx =>
    ge_of_tendsto (hlim x hx) (Filter.eventually_atTop.mpr ⟨k, fun j hj => hmono_le (j := k) (k := j) hj hx⟩)
  simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab]
  intro ε hε
  -- Elegir N tal que 0 ≤ I - I_k < ε / 4 para todo k ≥ N
  have hN_ev := (Metric.tendsto_atTop.mp hI_lim) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := hN_ev
  have hIN : 0 ≤ I - TINT_DEF_00054_hkIntegral a b (f N) ∧
      I - TINT_DEF_00054_hkIntegral a b (f N) < ε / 4 := by
    have hd := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨by linarith [hle_I N], by linarith⟩
  -- Selección numerable (AC_omega) de calibres δ_k para cada k : ℕ
  have hδ_ex : ∀ k : ℕ, ∃ δ : ℝ → ℝ, TINT_DEF_00053_IsGauge a b δ ∧
      ∀ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
        TINT_DEF_00053_IsDeltaFine δ P tag →
          |TINT_DEF_00003_riemannSum (f k) P tag - TINT_DEF_00054_hkIntegral a b (f k)| <
            ε / (2 : ℝ) ^ (k + 3) := by
    intro k
    have hs := TINT_DEF_00054_hkIntegral_spec (hfk k)
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab] at hs
    exact hs (ε / (2 : ℝ) ^ (k + 3)) (by positivity)
  let δseq : ℕ → ℝ → ℝ := fun k => (hδ_ex k).choose
  have hδseq_g : ∀ k, TINT_DEF_00053_IsGauge a b (δseq k) := fun k => (hδ_ex k).choose_spec.1
  have hδseq_fine : ∀ k (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
      TINT_DEF_00053_IsDeltaFine (δseq k) P tag →
        |TINT_DEF_00003_riemannSum (f k) P tag - TINT_DEF_00054_hkIntegral a b (f k)| <
          ε / (2 : ℝ) ^ (k + 3) := fun k => (hδ_ex k).choose_spec.2
  -- Índice determinista k(t) vía Nat.find y calibre diagonal δ(t) := δ_{k(t)}(t)
  have hk_ex : ∀ t ∈ Set.Icc a b,
      ∃ k : ℕ, N ≤ k ∧ g t - f k t < ε / (4 * (b - a)) := by
    intro t ht
    have hpos_b : 0 < b - a := sub_pos.mpr hab
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hlim t ht)) (ε / (4 * (b - a))) (by positivity)
    refine ⟨max N K, le_max_left _ _, ?_⟩
    have hd := hK (max N K) (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  let kfun : ℝ → ℕ := fun t =>
    if ht : t ∈ Set.Icc a b then Nat.find (hk_ex t ht) else N
  let δ : ℝ → ℝ := fun t => δseq (kfun t) t
  have hδ_gauge : TINT_DEF_00053_IsGauge a b δ := fun t ht => hδseq_g (kfun t) t ht
  refine ⟨δ, hδ_gauge, fun P tag hfine => ?_⟩
  -- Descomposición en tres términos: T₁ + T₂ + T₃
  let T₁ : ℝ := ∑ i : Fin P.n, (g (tag.ξ i) - f (kfun (tag.ξ i)) (tag.ξ i)) * (P.rightPt i - P.leftPt i)
  let T₂ : ℝ := ∑ i : Fin P.n,
    |f (kfun (tag.ξ i)) (tag.ξ i) * (P.rightPt i - P.leftPt i) -
      TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i)))|
  let S₃ : ℝ := ∑ i : Fin P.n,
    TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i)))
  have htri : |TINT_DEF_00003_riemannSum g P tag - I| ≤ |T₁| + T₂ + |S₃ - I| := by
    have hdecomp : TINT_DEF_00003_riemannSum g P tag - I =
        T₁ + (∑ i : Fin P.n,
          (f (kfun (tag.ξ i)) (tag.ξ i) * (P.rightPt i - P.leftPt i) -
            TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i))))) +
        (S₃ - I) := by
      unfold TINT_DEF_00003_riemannSum
      dsimp only [T₁, S₃]
      rw [← Finset.sum_add_distrib]
      have hrew : ∑ i : Fin P.n, g (tag.ξ i) * (P.rightPt i - P.leftPt i) =
          ∑ i : Fin P.n,
            ((g (tag.ξ i) - f (kfun (tag.ξ i)) (tag.ξ i)) * (P.rightPt i - P.leftPt i) +
              (f (kfun (tag.ξ i)) (tag.ξ i) * (P.rightPt i - P.leftPt i) -
                TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i))))) +
          ∑ i : Fin P.n,
            TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      show ∑ i : Fin P.n, g (tag.ξ i) * (P.rightPt i - P.leftPt i) - I = _
      rw [hrew]; ring
    rw [hdecomp]
    have htri1 : |T₁ + ∑ i : Fin P.n,
        (f (kfun (tag.ξ i)) (tag.ξ i) * (P.rightPt i - P.leftPt i) -
          TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i)))) + (S₃ - I)| ≤
        |T₁| + |∑ i : Fin P.n,
        (f (kfun (tag.ξ i)) (tag.ξ i) * (P.rightPt i - P.leftPt i) -
          TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i))))| + |S₃ - I| := by
      linarith [abs_add_le (T₁ + ∑ i : Fin P.n,
        (f (kfun (tag.ξ i)) (tag.ξ i) * (P.rightPt i - P.leftPt i) -
          TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i))))) (S₃ - I),
        abs_add_le T₁ (∑ i : Fin P.n,
        (f (kfun (tag.ξ i)) (tag.ξ i) * (P.rightPt i - P.leftPt i) -
          TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i)))))]
    have htri2 : |∑ i : Fin P.n,
        (f (kfun (tag.ξ i)) (tag.ξ i) * (P.rightPt i - P.leftPt i) -
          TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i))))| ≤ T₂ :=
      Finset.abs_sum_le_sum_abs _ _
    linarith
  -- Cota del primer término: |T₁| < ε / 4
  have hT₁ : |T₁| < ε / 4 := by
    have hnn_T₁ : 0 ≤ T₁ := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (le_of_lt (sub_pos.mpr (P.leftPt_lt_rightPt i)))
      have ht := P.subinterval_subset_Icc i (tag.mem_sub i)
      exact sub_nonneg.mpr (hle_g _ _ ht)
    rw [abs_of_nonneg hnn_T₁]
    have hlt_each : ∀ i : Fin P.n,
        (g (tag.ξ i) - f (kfun (tag.ξ i)) (tag.ξ i)) * (P.rightPt i - P.leftPt i) <
          (ε / (4 * (b - a))) * (P.rightPt i - P.leftPt i) := by
      intro i
      have ht := P.subinterval_subset_Icc i (tag.mem_sub i)
      have hspec : g (tag.ξ i) - f (kfun (tag.ξ i)) (tag.ξ i) < ε / (4 * (b - a)) := by
        dsimp only [kfun]; rw [dif_pos ht]
        exact (Nat.find_spec (hk_ex (tag.ξ i) ht)).2
      exact mul_lt_mul_of_pos_right hspec (sub_pos.mpr (P.leftPt_lt_rightPt i))
    have hne : (Finset.univ : Finset (Fin P.n)).Nonempty :=
      ⟨⟨0, P.n_pos⟩, Finset.mem_univ _⟩
    calc T₁
        < ∑ i : Fin P.n, (ε / (4 * (b - a))) * (P.rightPt i - P.leftPt i) :=
          Finset.sum_lt_sum_of_nonempty hne (fun i _ => hlt_each i)
      _ = (ε / (4 * (b - a))) * ∑ i : Fin P.n, (P.rightPt i - P.leftPt i) :=
          (Finset.mul_sum _ _ _).symm
      _ = (ε / (4 * (b - a))) * (b - a) := by
          congr 1; exact TINT_LEM_00003_sum_widths P
      _ = ε / 4 := by
          have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
          field_simp [hba]
  -- Cota del segundo término: T₂ < ε / 2 vía Henstock–Saks por fibras
  let M : ℕ := Finset.univ.sup (fun i : Fin P.n => kfun (tag.ξ i))
  have hT₂ : T₂ < ε / 2 := by
    have hfib : T₂ = ∑ r ∈ Finset.range (M + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin P.n => kfun (tag.ξ i) = r),
          |f r (tag.ξ i) * (P.rightPt i - P.leftPt i) -
            TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f r)| := by
      have h1 : T₂ = ∑ r ∈ Finset.range (M + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin P.n => kfun (tag.ξ i) = r),
            |f (kfun (tag.ξ i)) (tag.ξ i) * (P.rightPt i - P.leftPt i) -
              TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f (kfun (tag.ξ i)))| := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))) _
      rw [h1]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i hi => ?_
      have heq : kfun (tag.ξ i) = r := (Finset.mem_filter.mp hi).2
      rw [heq]
    rw [hfib]
    have hbound_r : ∀ r ∈ Finset.range (M + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin P.n => kfun (tag.ξ i) = r),
          |f r (tag.ξ i) * (P.rightPt i - P.leftPt i) -
            TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f r)| ≤
          ε / (2 : ℝ) ^ (r + 2) := by
      intro r _
      let S := Finset.univ.filter (fun i : Fin P.n => kfun (tag.ξ i) = r)
      let Q := filterSubpartition P tag S
      have hQfine : TINT_DEF_00053_IsDeltaFineSub (δseq r) Q := by
        intro j
        have hmem := (S.equivFin.symm j).property
        have heq : kfun (tag.ξ (S.equivFin.symm j).val) = r := (Finset.mem_filter.mp hmem).2
        have hj := hfine (S.equivFin.symm j).val
        dsimp only [δ] at hj
        rw [heq] at hj
        exact hj
      have hHS := (TINT_LEM_00018_henstock_saks hab (TINT_DEF_00054_hkIntegral_spec (hfk r))
        (by positivity : 0 < ε / (2 : ℝ) ^ (r + 3)) (hδseq_g r) (hδseq_fine r) Q hQfine).2
      have hsum_eq := filterSubpartition_sum_eq P tag S
        (fun i => |f r (tag.ξ i) * (P.rightPt i - P.leftPt i) -
          TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f r)|)
      have hrewrite : ε / (2 : ℝ) ^ (r + 2) = 2 * (ε / (2 : ℝ) ^ (r + 3)) := by
        have hp : (2 : ℝ) ^ (r + 3) = 2 * (2 : ℝ) ^ (r + 2) := by ring
        rw [hp]
        have hpos : (2 : ℝ) ^ (r + 2) ≠ 0 := by positivity
        field_simp [hpos]
      rw [hrewrite, ← hsum_eq]
      exact hHS
    calc ∑ r ∈ Finset.range (M + 1), _
        ≤ ∑ r ∈ Finset.range (M + 1), ε / (2 : ℝ) ^ (r + 2) := Finset.sum_le_sum hbound_r
      _ = ε * ∑ r ∈ Finset.range (M + 1), (1 : ℝ) / (2 : ℝ) ^ (r + 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ < ε * (1 / 2) := mul_lt_mul_of_pos_left (geom_half_sum_lt M) hε
      _ = ε / 2 := by ring
  -- Cota del tercer término: |S₃ - I| < ε / 4
  have hS₃_lo : TINT_DEF_00054_hkIntegral a b (f N) ≤ S₃ := by
    have htel : TINT_DEF_00054_hkIntegral a b (f N) =
        ∑ i : Fin P.n, TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f N) := by
      let G : ℕ → ℝ := fun t =>
        if ht : t < P.n + 1 then TINT_DEF_00054_hkIntegral a (P.pts ⟨t, ht⟩) (f N)
        else TINT_DEF_00054_hkIntegral a b (f N)
      have hrew : ∑ i : Fin P.n, TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f N) =
          ∑ t ∈ Finset.range P.n, (G (t + 1) - G t) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi1 : i.val + 1 < P.n + 1 := Nat.succ_lt_succ i.isLt
        have hi0 : i.val < P.n + 1 := Nat.lt_succ_of_lt i.isLt
        simp only [G, dif_pos hi1, dif_pos hi0]
        have haL : a ≤ P.leftPt i := (P.subset_Icc _ (P.pts_mem i.castSucc)).1
        have hLR : P.leftPt i ≤ P.rightPt i := le_of_lt (P.leftPt_lt_rightPt i)
        have hRb : P.rightPt i ≤ b := (P.subset_Icc _ (P.pts_mem i.succ)).2
        have hadd := TINT_PRO_00063_add_le
          (TINT_PRO_00063_subinterval (hfk N) le_rfl (le_trans haL hLR) hRb) haL hLR
        change TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f N) =
          TINT_DEF_00054_hkIntegral a (P.rightPt i) (f N) -
          TINT_DEF_00054_hkIntegral a (P.leftPt i) (f N)
        linarith
      rw [hrew, Finset.sum_range_sub G P.n]
      simp only [G, dif_pos (Nat.lt_succ_self P.n), dif_pos (Nat.zero_lt_succ P.n)]
      have hlast : P.pts ⟨P.n, Nat.lt_succ_self P.n⟩ = b := P.pts_last
      have hfirst : P.pts ⟨0, Nat.zero_lt_succ P.n⟩ = a := P.pts_zero
      rw [hlast, hfirst, TINT_DEF_00054_hkIntegral_self, sub_zero]
    rw [htel]
    refine Finset.sum_le_sum fun i _ => ?_
    have haL : a ≤ P.leftPt i := (P.subset_Icc _ (P.pts_mem i.castSucc)).1
    have hLR : P.leftPt i ≤ P.rightPt i := le_of_lt (P.leftPt_lt_rightPt i)
    have hRb : P.rightPt i ≤ b := (P.subset_Icc _ (P.pts_mem i.succ)).2
    have hN_le_k : N ≤ kfun (tag.ξ i) := by
      have ht := P.subinterval_subset_Icc i (tag.mem_sub i)
      dsimp only [kfun]; rw [dif_pos ht]
      exact (Nat.find_spec (hk_ex (tag.ξ i) ht)).1
    exact TINT_PRO_00062_mono hLR
      (fun x hx => hmono_le hN_le_k ⟨le_trans haL hx.1, le_trans hx.2 hRb⟩)
      (TINT_PRO_00063_subinterval (hfk N) haL hLR hRb)
      (TINT_PRO_00063_subinterval (hfk (kfun (tag.ξ i))) haL hLR hRb)
  have hS₃_hi : S₃ ≤ I := by
    have htel : TINT_DEF_00054_hkIntegral a b (f M) =
        ∑ i : Fin P.n, TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f M) := by
      let G : ℕ → ℝ := fun t =>
        if ht : t < P.n + 1 then TINT_DEF_00054_hkIntegral a (P.pts ⟨t, ht⟩) (f M)
        else TINT_DEF_00054_hkIntegral a b (f M)
      have hrew : ∑ i : Fin P.n, TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f M) =
          ∑ t ∈ Finset.range P.n, (G (t + 1) - G t) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi1 : i.val + 1 < P.n + 1 := Nat.succ_lt_succ i.isLt
        have hi0 : i.val < P.n + 1 := Nat.lt_succ_of_lt i.isLt
        simp only [G, dif_pos hi1, dif_pos hi0]
        have haL : a ≤ P.leftPt i := (P.subset_Icc _ (P.pts_mem i.castSucc)).1
        have hLR : P.leftPt i ≤ P.rightPt i := le_of_lt (P.leftPt_lt_rightPt i)
        have hRb : P.rightPt i ≤ b := (P.subset_Icc _ (P.pts_mem i.succ)).2
        have hadd := TINT_PRO_00063_add_le
          (TINT_PRO_00063_subinterval (hfk M) le_rfl (le_trans haL hLR) hRb) haL hLR
        change TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f M) =
          TINT_DEF_00054_hkIntegral a (P.rightPt i) (f M) -
          TINT_DEF_00054_hkIntegral a (P.leftPt i) (f M)
        linarith
      rw [hrew, Finset.sum_range_sub G P.n]
      simp only [G, dif_pos (Nat.lt_succ_self P.n), dif_pos (Nat.zero_lt_succ P.n)]
      have hlast : P.pts ⟨P.n, Nat.lt_succ_self P.n⟩ = b := P.pts_last
      have hfirst : P.pts ⟨0, Nat.zero_lt_succ P.n⟩ = a := P.pts_zero
      rw [hlast, hfirst, TINT_DEF_00054_hkIntegral_self, sub_zero]
    calc S₃
        ≤ ∑ i : Fin P.n, TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) (f M) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have haL : a ≤ P.leftPt i := (P.subset_Icc _ (P.pts_mem i.castSucc)).1
          have hLR : P.leftPt i ≤ P.rightPt i := le_of_lt (P.leftPt_lt_rightPt i)
          have hRb : P.rightPt i ≤ b := (P.subset_Icc _ (P.pts_mem i.succ)).2
          have hk_le_M : kfun (tag.ξ i) ≤ M :=
            Finset.le_sup (f := fun j : Fin P.n => kfun (tag.ξ j)) (Finset.mem_univ i)
          exact TINT_PRO_00062_mono hLR
            (fun x hx => hmono_le hk_le_M ⟨le_trans haL hx.1, le_trans hx.2 hRb⟩)
            (TINT_PRO_00063_subinterval (hfk (kfun (tag.ξ i))) haL hLR hRb)
            (TINT_PRO_00063_subinterval (hfk M) haL hLR hRb)
      _ = TINT_DEF_00054_hkIntegral a b (f M) := htel.symm
      _ ≤ I := hle_I M
  have hT₃ : |S₃ - I| < ε / 4 := by
    rw [abs_lt]; constructor <;> linarith [hIN.2]
  linarith

/-- `TINT-THM-00073` Parte (1) (`choice-use: AC_omega`):
Teorema de convergencia monótona creciente en `ℋ𝒦([a, b])`. -/
theorem TINT_THM_00073_hk_monotone_convergence_inc {a b : ℝ} (hab : a < b)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hfk : ∀ k, TINT_DEF_00054_HKIntegrable a b (f k))
    (hmono : ∀ k, TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → f k x ≤ f (k + 1) x))
    (hlim : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → Tendsto (fun k => f k x) atTop (nhds (g x))))
    (hbdd : BddAbove (Set.range fun k => TINT_DEF_00054_hkIntegral a b (f k))) :
    TINT_DEF_00054_HKIntegrable a b g ∧
    TINT_DEF_00054_hkIntegral a b g = sSup (Set.range fun k => TINT_DEF_00054_hkIntegral a b (f k)) ∧
    Tendsto (fun k => TINT_DEF_00054_hkIntegral a b (f k)) atTop
      (nhds (TINT_DEF_00054_hkIntegral a b g)) := by
  classical
  have hae_all : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => (∀ k, x ∈ Set.Icc a b → f k x ≤ f (k + 1) x) ∧
                (x ∈ Set.Icc a b → Tendsto (fun k => f k x) atTop (nhds (g x)))) :=
    ae_and (ae_all_nat hmono) hlim
  set E : Set ℝ := { x : ℝ | ¬ ((∀ k, x ∈ Set.Icc a b → f k x ≤ f (k + 1) x) ∧
    (x ∈ Set.Icc a b → Tendsto (fun k => f k x) atTop (nhds (g x)))) }
  have hE0 : TINT_DEF_00022_lebesgueOuter1D E = 0 := ae_iff_outer_zero.mp hae_all
  let f' : ℕ → ℝ → ℝ := fun k x => if x ∈ E then 0 else f k x - f 0 x
  let g' : ℝ → ℝ := fun x => if x ∈ E then 0 else g x - f 0 x
  have hI_mono : Monotone (fun k => TINT_DEF_00054_hkIntegral a b (f k)) := by
    refine monotone_nat_of_le_succ fun k => ?_
    have h1 := TINT_PRO_00064_ae_invariance hab (hfk k)
      (g := fun x => if x ∈ E then 0 else f k x)
      (by
        rw [ae_iff_outer_zero]
        refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono ?_) (le_of_eq hE0))
          (TINT_DEF_00015_NNExtReal.zero_le _)
        intro x hx; simp only [Set.mem_setOf_eq] at hx; by_contra hn; exact hx (fun _ => by simp [hn]))
    have h2 := TINT_PRO_00064_ae_invariance hab (hfk (k + 1))
      (g := fun x => if x ∈ E then 0 else f (k + 1) x)
      (by
        rw [ae_iff_outer_zero]
        refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono ?_) (le_of_eq hE0))
          (TINT_DEF_00015_NNExtReal.zero_le _)
        intro x hx; simp only [Set.mem_setOf_eq] at hx; by_contra hn; exact hx (fun _ => by simp [hn]))
    rw [← h1.2, ← h2.2]
    refine TINT_PRO_00062_mono (le_of_lt hab) (fun x hx => ?_) h1.1 h2.1
    by_cases hxE : x ∈ E
    · simp [hxE]
    · simp only [hxE, ↓reduceIte]
      have hgood : (∀ k, x ∈ Set.Icc a b → f k x ≤ f (k + 1) x) ∧ _ := not_not.mp hxE
      exact hgood.1 k hx
  set I0 := TINT_DEF_00054_hkIntegral a b (f 0)
  set I := sSup (Set.range fun k => TINT_DEF_00054_hkIntegral a b (f k))
  have hI_lim : Tendsto (fun k => TINT_DEF_00054_hkIntegral a b (f k)) atTop (nhds I) :=
    tendsto_atTop_ciSup hI_mono hbdd
  have hf'_hk : ∀ k, TINT_DEF_00054_HKIntegrable a b (f' k) ∧
      TINT_DEF_00054_hkIntegral a b (f' k) = TINT_DEF_00054_hkIntegral a b (f k) - I0 := by
    intro k
    have hdiff : TINT_DEF_00054_HasHKIntegral a b (fun x => f k x - f 0 x)
        (TINT_DEF_00054_hkIntegral a b (f k) - I0) := by
      simpa [sub_eq_add_neg, I0] using TINT_PRO_00062_linearity (α := 1) (β := -1)
        (TINT_DEF_00054_hkIntegral_spec (hfk k)) (TINT_DEF_00054_hkIntegral_spec (hfk 0))
    have hinv := TINT_PRO_00064_ae_invariance hab ⟨_, hdiff⟩ (g := f' k) (by
      rw [ae_iff_outer_zero]
      refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono ?_) (le_of_eq hE0))
        (TINT_DEF_00015_NNExtReal.zero_le _)
      intro x hx; simp only [Set.mem_setOf_eq] at hx; by_contra hn; exact hx (fun _ => by simp [f', hn]))
    exact ⟨hinv.1, by rw [hinv.2, TINT_DEF_00054_hkIntegral_eq hdiff]⟩
  have hle_I : ∀ k, TINT_DEF_00054_hkIntegral a b (f' k) ≤ I - I0 := fun k => by
    rw [(hf'_hk k).2]; exact sub_le_sub_right (le_csSup hbdd ⟨k, rfl⟩) I0
  have hI'_lim : Tendsto (fun k => TINT_DEF_00054_hkIntegral a b (f' k)) atTop (nhds (I - I0)) := by
    have : (fun k => TINT_DEF_00054_hkIntegral a b (f' k)) =
        fun k => TINT_DEF_00054_hkIntegral a b (f k) - I0 := funext fun k => (hf'_hk k).2
    rw [this]; exact hI_lim.sub_const I0
  have hmono_le : ∀ {k : ℕ} {x : ℝ}, x ∉ E → x ∈ Set.Icc a b → f 0 x ≤ f k x := by
    intro k x hxE hx
    have hgood : (∀ k, x ∈ Set.Icc a b → f k x ≤ f (k + 1) x) ∧ _ := not_not.mp hxE
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans ih (hgood.1 k hx)
  have hg'_has : TINT_DEF_00054_HasHKIntegral a b g' (I - I0) :=
    hk_mct_inc_pointwise hab (fun k => (hf'_hk k).1)
      (fun k x hx => by
        dsimp only [f']
        split_ifs with hxE
        · exact le_rfl
        · exact sub_nonneg.mpr (hmono_le hxE hx))
      (fun k x hx => by
        dsimp only [f']
        split_ifs with hxE
        · exact le_rfl
        · have hgood : (∀ k, x ∈ Set.Icc a b → f k x ≤ f (k + 1) x) ∧ _ := not_not.mp hxE
          linarith [hgood.1 k hx])
      (fun x hx => by
        dsimp only [f', g']
        split_ifs with hxE
        · exact tendsto_const_nhds
        · have hgood : _ ∧ (x ∈ Set.Icc a b → Tendsto (fun k => f k x) atTop (nhds (g x))) :=
            not_not.mp hxE
          exact (hgood.2 hx).sub_const (f 0 x))
      hle_I hI'_lim
  -- Revertir la modificación nula y el desplazamiento por f 0
  have hg_sub_inv := TINT_PRO_00064_ae_invariance hab ⟨_, hg'_has⟩ (g := fun x => g x - f 0 x) (by
    rw [ae_iff_outer_zero]
    refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono ?_) (le_of_eq hE0))
      (TINT_DEF_00015_NNExtReal.zero_le _)
    intro x hx; simp only [Set.mem_setOf_eq] at hx; by_contra hn; exact hx (fun _ => by simp [g', hn]))
  have hg_has : TINT_DEF_00054_HasHKIntegral a b g I := by
    have hsum := TINT_PRO_00062_linearity (α := 1) (β := 1)
      (TINT_DEF_00054_hkIntegral_spec hg_sub_inv.1) (TINT_DEF_00054_hkIntegral_spec (hfk 0))
    have hval : TINT_DEF_00054_hkIntegral a b (fun x => g x - f 0 x) + I0 = I := by
      rw [hg_sub_inv.2, TINT_DEF_00054_hkIntegral_eq hg'_has]; ring
    have heq_f : (fun x => 1 * (g x - f 0 x) + 1 * f 0 x) = g := by ext x; ring
    have heq_v : 1 * TINT_DEF_00054_hkIntegral a b (fun x => g x - f 0 x) +
        1 * TINT_DEF_00054_hkIntegral a b (f 0) = I := by simpa [I0] using hval
    rwa [heq_f, heq_v] at hsum
  have hg_eq : TINT_DEF_00054_hkIntegral a b g = I := TINT_DEF_00054_hkIntegral_eq hg_has
  exact ⟨⟨I, hg_has⟩, hg_eq, by rwa [hg_eq]⟩

/-- `TINT-THM-00073` Parte (2) (`choice-use: AC_omega`):
Teorema de convergencia monótona decreciente en `ℋ𝒦([a, b])`. -/
theorem TINT_THM_00073_hk_monotone_convergence_dec {a b : ℝ} (hab : a < b)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hfk : ∀ k, TINT_DEF_00054_HKIntegrable a b (f k))
    (hanti : ∀ k, TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → f (k + 1) x ≤ f k x))
    (hlim : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → Tendsto (fun k => f k x) atTop (nhds (g x))))
    (hbdd : BddBelow (Set.range fun k => TINT_DEF_00054_hkIntegral a b (f k))) :
    TINT_DEF_00054_HKIntegrable a b g ∧
    TINT_DEF_00054_hkIntegral a b g = sInf (Set.range fun k => TINT_DEF_00054_hkIntegral a b (f k)) ∧
    Tendsto (fun k => TINT_DEF_00054_hkIntegral a b (f k)) atTop
      (nhds (TINT_DEF_00054_hkIntegral a b g)) := by
  have hneg_hk : ∀ k, TINT_DEF_00054_HKIntegrable a b (fun x => -f k x) ∧
      TINT_DEF_00054_hkIntegral a b (fun x => -f k x) = -TINT_DEF_00054_hkIntegral a b (f k) := by
    intro k
    have h := TINT_PRO_00062_linearity (α := -1) (β := 0)
      (TINT_DEF_00054_hkIntegral_spec (hfk k)) (TINT_PRO_00062_zero (le_of_lt hab))
    have h' : TINT_DEF_00054_HasHKIntegral a b (fun x => -f k x)
        (-TINT_DEF_00054_hkIntegral a b (f k)) := by simpa using h
    exact ⟨⟨_, h'⟩, TINT_DEF_00054_hkIntegral_eq h'⟩
  have hbdd_neg : BddAbove (Set.range fun k => TINT_DEF_00054_hkIntegral a b (fun x => -f k x)) := by
    obtain ⟨L, hL⟩ := hbdd
    refine ⟨-L, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [(hneg_hk k).2]
    exact neg_le_neg (hL ⟨k, rfl⟩)
  have hres := TINT_THM_00073_hk_monotone_convergence_inc hab
    (fun k => (hneg_hk k).1)
    (fun k => ae_mono (fun _ hg hxI => neg_le_neg (hg hxI)) (hanti k))
    (g := fun x => -g x)
    (ae_mono (fun _ hg hxI => (hg hxI).neg) hlim)
    hbdd_neg
  have hg_has : TINT_DEF_00054_HasHKIntegral a b g
      (-TINT_DEF_00054_hkIntegral a b (fun x => -g x)) := by
    have h := TINT_PRO_00062_linearity (α := -1) (β := 0)
      (TINT_DEF_00054_hkIntegral_spec hres.1) (TINT_PRO_00062_zero (le_of_lt hab))
    simpa using h
  have hg_eq : TINT_DEF_00054_hkIntegral a b g =
      sInf (Set.range fun k => TINT_DEF_00054_hkIntegral a b (f k)) := by
    rw [TINT_DEF_00054_hkIntegral_eq hg_has, hres.2.1]
    have hrange : (Set.range fun k => TINT_DEF_00054_hkIntegral a b (fun x => -f k x)) =
        -(Set.range fun k => TINT_DEF_00054_hkIntegral a b (f k)) := by
      ext y; simp only [Set.mem_range, Set.mem_neg]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k, by rw [(hneg_hk k).2, neg_neg]⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by rw [(hneg_hk k).2, hk, neg_neg]⟩
    rw [hrange, Real.sSup_neg, neg_neg]
  have htend : Tendsto (fun k => TINT_DEF_00054_hkIntegral a b (f k)) atTop
      (nhds (TINT_DEF_00054_hkIntegral a b g)) := by
    have hneg := hres.2.2.neg
    have hfn : (fun k => -TINT_DEF_00054_hkIntegral a b (fun x => -f k x)) =
        fun k => TINT_DEF_00054_hkIntegral a b (f k) := funext fun k => by rw [(hneg_hk k).2, neg_neg]
    rwa [hfn, ← TINT_DEF_00054_hkIntegral_eq hg_has] at hneg
  exact ⟨⟨_, hg_has⟩, hg_eq, htend⟩

/-! ## `TINT-COR-00024` — Corolario 14.3.2: Lema de Fatou en `ℋ𝒦([a, b])` (`AC_omega`) -/

/-- Mínimo finito `min(f k, f (k+1), ..., f (k+m))`. -/
private def tailMin (f : ℕ → ℝ → ℝ) (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => f k
  | m + 1 => fun x => min (tailMin f k m x) (f (k + m + 1) x)

/-- `TINT-COR-00024` Parte (1) (`choice-use: AC_omega`): versión inferior del lema de Fatou
en `ℋ𝒦([a, b])`. -/
theorem TINT_COR_00024_hk_fatou_inf {a b : ℝ} (hab : a < b)
    {f : ℕ → ℝ → ℝ} {g limf : ℝ → ℝ}
    (hfk : ∀ k, TINT_DEF_00054_HKIntegrable a b (f k))
    (hg : TINT_DEF_00054_HKIntegrable a b g)
    (hge : ∀ k, TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → g x ≤ f k x))
    (hfin : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b →
        BddAbove (Set.range fun k => sInf (Set.range fun r => f (k + r) x))))
    (hlimf : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b →
        limf x = sSup (Set.range fun k => sInf (Set.range fun r => f (k + r) x))))
    (hliminf_bdd : BddAbove (Set.range fun k =>
      sInf (Set.range fun r => TINT_DEF_00054_hkIntegral a b (f (k + r))))) :
    TINT_DEF_00054_HKIntegrable a b limf ∧
    TINT_DEF_00054_hkIntegral a b limf ≤
      sSup (Set.range fun k => sInf (Set.range fun r => TINT_DEF_00054_hkIntegral a b (f (k + r)))) := by
  classical
  have hae_all := ae_and (ae_all_nat hge) (ae_and hfin hlimf)
  set E : Set ℝ := { x : ℝ | ¬ ((∀ k, x ∈ Set.Icc a b → g x ≤ f k x) ∧
    ((x ∈ Set.Icc a b → BddAbove (Set.range fun k => sInf (Set.range fun r => f (k + r) x))) ∧
     (x ∈ Set.Icc a b → limf x = sSup (Set.range fun k => sInf (Set.range fun r => f (k + r) x))))) }
  have hE0 : TINT_DEF_00022_lebesgueOuter1D E = 0 := ae_iff_outer_zero.mp hae_all
  let f' : ℕ → ℝ → ℝ := fun k x => if x ∈ E then g x else f k x
  let h_seq : ℕ → ℝ → ℝ := fun k x => sInf (Set.range fun r => f' (k + r) x)
  have hf'_hk : ∀ k, TINT_DEF_00054_HKIntegrable a b (f' k) ∧
      TINT_DEF_00054_hkIntegral a b (f' k) = TINT_DEF_00054_hkIntegral a b (f k) := by
    intro k
    refine TINT_PRO_00064_ae_invariance hab (hfk k) ?_
    rw [ae_iff_outer_zero]
    refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono ?_) (le_of_eq hE0))
      (TINT_DEF_00015_NNExtReal.zero_le _)
    intro x hx; simp only [Set.mem_setOf_eq] at hx; by_contra hn; exact hx (fun _ => by simp [f', hn])
  have hf'_ge : ∀ k x, x ∈ Set.Icc a b → g x ≤ f' k x := by
    intro k x hx; dsimp only [f']
    split_ifs with hxE
    · exact le_rfl
    · exact (not_not.mp hxE).1 k hx
  have hI_ge : ∀ k, TINT_DEF_00054_hkIntegral a b g ≤ TINT_DEF_00054_hkIntegral a b (f' k) :=
    fun k => TINT_PRO_00062_mono (le_of_lt hab) (hf'_ge k) hg (hf'_hk k).1
  have htm_props : ∀ k m,
      TINT_DEF_00054_HKIntegrable a b (tailMin f' k m) ∧
      (∀ x ∈ Set.Icc a b, g x ≤ tailMin f' k m x) ∧
      (∀ r ≤ m, ∀ x, tailMin f' k m x ≤ f' (k + r) x) := by
    intro k m
    induction m with
    | zero =>
      exact ⟨(hf'_hk k).1, hf'_ge k, fun r hr x => by
        have : r = 0 := by omega
        subst this; simp [tailMin]⟩
    | succ m ih =>
      have hmin := (TINT_PRO_00065_lattice_max_min hab ih.1 (hf'_hk (k + m + 1)).1 hg
        (Or.inl fun x hx => ⟨ih.2.1 x hx, hf'_ge (k + m + 1) x hx⟩)).2
      refine ⟨hmin, fun x hx => le_min (ih.2.1 x hx) (hf'_ge (k + m + 1) x hx), ?_⟩
      intro r hr x
      rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (ih.2.2 r (Nat.lt_succ_iff.mp hlt) x)
  have h_hk : ∀ k, TINT_DEF_00054_HKIntegrable a b (h_seq k) ∧
      TINT_DEF_00054_hkIntegral a b (h_seq k) ≤
        sInf (Set.range fun r => TINT_DEF_00054_hkIntegral a b (f (k + r))) := by
    intro k
    have hanti_pt : ∀ m x, x ∈ Set.Icc a b → tailMin f' k (m + 1) x ≤ tailMin f' k m x :=
      fun m x _ => min_le_left _ _
    have hanti_seq : ∀ m x, x ∈ Set.Icc a b →
        tailMin f' k m x = sInf ((fun r => f' (k + r) x) '' Set.Iic m) := by
      intro m x hx
      induction m with
      | zero =>
        simp only [tailMin]
        have : (fun r => f' (k + r) x) '' Set.Iic 0 = {f' k x} := by
          ext y; simp only [Set.mem_image, Set.mem_Iic, Nat.le_zero, Set.mem_singleton_iff]
          exact ⟨fun ⟨r, hr, hy⟩ => by subst hr; simpa using hy.symm, fun hy => ⟨0, rfl, by simpa using hy.symm⟩⟩
        rw [this, csInf_singleton]
      | succ m ih =>
        have hbdd_m : BddBelow (Set.range fun r => f' (k + r) x) :=
          ⟨g x, by rintro _ ⟨r, rfl⟩; exact hf'_ge (k + r) x hx⟩
        have hsplit : ((fun r => f' (k + r) x) '' Set.Iic (m + 1)) =
            insert (f' (k + m + 1) x) ((fun r => f' (k + r) x) '' Set.Iic m) := by
          ext y; simp only [Set.mem_image, Set.mem_Iic, Set.mem_insert_iff]
          constructor
          · rintro ⟨r, hr, rfl⟩
            rcases Nat.eq_or_lt_of_le hr with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨r, Nat.lt_succ_iff.mp hlt, rfl⟩
          · rintro (rfl | ⟨r, hr, rfl⟩)
            · exact ⟨m + 1, le_rfl, rfl⟩
            · exact ⟨r, Nat.le_succ_of_le hr, rfl⟩
        rw [show tailMin f' k (m + 1) x = min (tailMin f' k m x) (f' (k + m + 1) x) from rfl,
          ih, hsplit, csInf_insert
          (hbdd_m.mono (Set.image_subset_range _ _))
          ⟨f' k x, 0, Nat.zero_le m, rfl⟩, min_comm]
    have hlim_k : ∀ x ∈ Set.Icc a b,
        Tendsto (fun m => tailMin f' k m x) atTop (nhds (h_seq k x)) := by
      intro x hx
      have hbdd_x : BddBelow (Set.range fun r => f' (k + r) x) :=
        ⟨g x, by rintro _ ⟨r, rfl⟩; exact hf'_ge (k + r) x hx⟩
      have hanti_m : Antitone (fun m => tailMin f' k m x) :=
        antitone_nat_of_succ_le (fun m => hanti_pt m x hx)
      have hbdd_tm : BddBelow (Set.range fun m => tailMin f' k m x) :=
        ⟨g x, by rintro _ ⟨m, rfl⟩; exact (htm_props k m).2.1 x hx⟩
      have heq_inf : sInf (Set.range fun m => tailMin f' k m x) = h_seq k x := by
        apply le_antisymm
        · refine le_csInf ⟨f' k x, 0, rfl⟩ ?_
          rintro _ ⟨r, rfl⟩
          exact le_trans (csInf_le hbdd_tm ⟨r, rfl⟩) ((htm_props k r).2.2 r le_rfl x)
        · refine le_csInf ⟨f' k x, 0, rfl⟩ ?_
          rintro _ ⟨m, rfl⟩
          dsimp only
          rw [hanti_seq m x hx]
          exact csInf_le_csInf hbdd_x ⟨f' k x, 0, Nat.zero_le m, rfl⟩ (Set.image_subset_range _ _)
      rw [← heq_inf]
      exact tendsto_atTop_ciInf hanti_m hbdd_tm
    have hbdd_I : BddBelow (Set.range fun m => TINT_DEF_00054_hkIntegral a b (tailMin f' k m)) :=
      ⟨TINT_DEF_00054_hkIntegral a b g, by
        rintro _ ⟨m, rfl⟩
        exact TINT_PRO_00062_mono (le_of_lt hab) (htm_props k m).2.1 hg (htm_props k m).1⟩
    have hdec := TINT_THM_00073_hk_monotone_convergence_dec hab
      (fun m => (htm_props k m).1)
      (fun m => ae_iff_outer_zero.mpr (by
        have he : { x : ℝ | ¬ (x ∈ Set.Icc a b → tailMin f' k (m + 1) x ≤ tailMin f' k m x) } = ∅ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact hanti_pt m x
        rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
      (ae_iff_outer_zero.mpr (by
        have he : { x : ℝ | ¬ (x ∈ Set.Icc a b → Tendsto (fun m => tailMin f' k m x) atTop (nhds (h_seq k x))) } = ∅ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact hlim_k x
        rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
      hbdd_I
    refine ⟨hdec.1, ?_⟩
    rw [hdec.2.1]
    refine le_csInf ⟨TINT_DEF_00054_hkIntegral a b (f k), 0, rfl⟩ ?_
    rintro _ ⟨r, rfl⟩
    calc sInf (Set.range fun m => TINT_DEF_00054_hkIntegral a b (tailMin f' k m))
        ≤ TINT_DEF_00054_hkIntegral a b (tailMin f' k r) := csInf_le hbdd_I ⟨r, rfl⟩
      _ ≤ TINT_DEF_00054_hkIntegral a b (f' (k + r)) :=
          TINT_PRO_00062_mono (le_of_lt hab) (fun x _ => (htm_props k r).2.2 r le_rfl x)
            (htm_props k r).1 (hf'_hk (k + r)).1
      _ = TINT_DEF_00054_hkIntegral a b (f (k + r)) := (hf'_hk (k + r)).2
  let limf' : ℝ → ℝ := fun x => sSup (Set.range fun k => h_seq k x)
  have hmono_h : ∀ k x, x ∈ Set.Icc a b → h_seq k x ≤ h_seq (k + 1) x := by
    intro k x hx
    have hbdd_k : BddBelow (Set.range fun r => f' (k + r) x) :=
      ⟨g x, by rintro _ ⟨r, rfl⟩; exact hf'_ge (k + r) x hx⟩
    exact csInf_le_csInf hbdd_k ⟨f' (k + 1) x, 0, rfl⟩ (by
      rintro _ ⟨r, rfl⟩; exact ⟨r + 1, by ring_nf⟩)
  have hlim_h : ∀ x ∈ Set.Icc a b, Tendsto (fun k => h_seq k x) atTop (nhds (limf' x)) := by
    intro x hx
    have hbdd_x : BddAbove (Set.range fun k => h_seq k x) := by
      by_cases hxE : x ∈ E
      · have hconst : ∀ k, h_seq k x = g x := fun k => by
          have : (Set.range fun r => f' (k + r) x) = {g x} := by
            ext y; simp only [Set.mem_range, Set.mem_singleton_iff, f', hxE, ↓reduceIte]
            exact ⟨fun ⟨_, hy⟩ => hy.symm, fun hy => ⟨0, hy.symm⟩⟩
          dsimp only [h_seq]; rw [this, csInf_singleton]
        exact ⟨g x, by rintro _ ⟨k, rfl⟩; dsimp only; rw [hconst k]⟩
      · have hgood := (not_not.mp hxE).2.1 hx
        have heq_f : ∀ k r, f' (k + r) x = f (k + r) x := fun k r => by simp [f', hxE]
        obtain ⟨U, hU⟩ := hgood
        exact ⟨U, by
          rintro _ ⟨k, rfl⟩
          dsimp only
          have : h_seq k x = sInf (Set.range fun r => f (k + r) x) := by
            dsimp only [h_seq]; simp only [heq_f]
          rw [this]; exact hU ⟨k, rfl⟩⟩
    exact tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => hmono_h k x hx) hbdd_x
  have hbdd_hI : BddAbove (Set.range fun k => TINT_DEF_00054_hkIntegral a b (h_seq k)) := by
    obtain ⟨U, hU⟩ := hliminf_bdd
    exact ⟨U, by rintro _ ⟨k, rfl⟩; exact le_trans (h_hk k).2 (hU ⟨k, rfl⟩)⟩
  have hinc := TINT_THM_00073_hk_monotone_convergence_inc hab
    (fun k => (h_hk k).1)
    (fun k => ae_iff_outer_zero.mpr (by
      have he : { x : ℝ | ¬ (x ∈ Set.Icc a b → h_seq k x ≤ h_seq (k + 1) x) } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact hmono_h k x
      rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
    (ae_iff_outer_zero.mpr (by
      have he : { x : ℝ | ¬ (x ∈ Set.Icc a b → Tendsto (fun k => h_seq k x) atTop (nhds (limf' x))) } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact hlim_h x
      rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
    hbdd_hI
  have hinv := TINT_PRO_00064_ae_invariance hab hinc.1 (g := limf) (by
    rw [ae_iff_outer_zero]
    refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono ?_) (le_of_eq hE0))
      (TINT_DEF_00015_NNExtReal.zero_le _)
    intro x hx; simp only [Set.mem_setOf_eq] at hx; by_contra hn; exact hx (fun hxI => by
      have heq_f : ∀ k r, f' (k + r) x = f (k + r) x := fun k r => by simp [f', hn]
      dsimp only [limf', h_seq]
      simp only [heq_f]
      exact (not_not.mp hn).2.2 hxI))
  refine ⟨hinv.1, ?_⟩
  rw [hinv.2, hinc.2.1]
  refine csSup_le ⟨TINT_DEF_00054_hkIntegral a b (h_seq 0), 0, rfl⟩ ?_
  rintro _ ⟨k, rfl⟩
  exact le_trans (h_hk k).2 (le_csSup hliminf_bdd ⟨k, rfl⟩)

/-- `TINT-COR-00024` Parte (2) (`choice-use: AC_omega`): versión superior del lema de Fatou
en `ℋ𝒦([a, b])`. -/
theorem TINT_COR_00024_hk_fatou_sup {a b : ℝ} (hab : a < b)
    {f : ℕ → ℝ → ℝ} {h limf : ℝ → ℝ}
    (hfk : ∀ k, TINT_DEF_00054_HKIntegrable a b (f k))
    (hh : TINT_DEF_00054_HKIntegrable a b h)
    (hle : ∀ k, TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → f k x ≤ h x))
    (hfin : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b →
        BddBelow (Set.range fun k => sSup (Set.range fun r => f (k + r) x))))
    (hlimf : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b →
        limf x = sInf (Set.range fun k => sSup (Set.range fun r => f (k + r) x))))
    (hlimsup_bdd : BddBelow (Set.range fun k =>
      sSup (Set.range fun r => TINT_DEF_00054_hkIntegral a b (f (k + r))))) :
    TINT_DEF_00054_HKIntegrable a b limf ∧
    sInf (Set.range fun k => sSup (Set.range fun r => TINT_DEF_00054_hkIntegral a b (f (k + r)))) ≤
      TINT_DEF_00054_hkIntegral a b limf := by
  have hneg_hk : ∀ k, TINT_DEF_00054_HKIntegrable a b (fun x => -f k x) ∧
      TINT_DEF_00054_hkIntegral a b (fun x => -f k x) = -TINT_DEF_00054_hkIntegral a b (f k) := by
    intro k
    have hs := TINT_PRO_00062_linearity (α := -1) (β := 0)
      (TINT_DEF_00054_hkIntegral_spec (hfk k)) (TINT_PRO_00062_zero (le_of_lt hab))
    have hs' : TINT_DEF_00054_HasHKIntegral a b (fun x => -f k x)
        (-TINT_DEF_00054_hkIntegral a b (f k)) := by simpa using hs
    exact ⟨⟨_, hs'⟩, TINT_DEF_00054_hkIntegral_eq hs'⟩
  have hneg_h : TINT_DEF_00054_HKIntegrable a b (fun x => -h x) := by
    have hs := TINT_PRO_00062_linearity (α := -1) (β := 0)
      (TINT_DEF_00054_hkIntegral_spec hh) (TINT_PRO_00062_zero (le_of_lt hab))
    exact ⟨_, by simpa using hs⟩
  have hrange_eq : ∀ (u : ℕ → ℝ) (k : ℕ),
      sInf (Set.range fun r => -u (k + r)) = -sSup (Set.range fun r => u (k + r)) := by
    intro u k
    have hset : (Set.range fun r => -u (k + r)) = -(Set.range fun r => u (k + r)) := by
      ext y; simp only [Set.mem_range, Set.mem_neg]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨r, by ring⟩
      · rintro ⟨r, hr⟩; exact ⟨r, by linarith⟩
    rw [hset, Real.sInf_neg]
  have hres := TINT_COR_00024_hk_fatou_inf hab
    (fun k => (hneg_hk k).1) hneg_h
    (fun k => ae_mono (fun _ hgood hxI => neg_le_neg (hgood hxI)) (hle k))
    (ae_mono (fun x hgood hxI => by
      obtain ⟨L, hL⟩ := hgood hxI
      refine ⟨-L, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [hrange_eq (fun j => f j x) k]
      exact neg_le_neg (hL ⟨k, rfl⟩)) hfin)
    (limf := fun x => -limf x)
    (ae_mono (fun x hgood hxI => by
      have heq_s : (Set.range fun k => sInf (Set.range fun r => -f (k + r) x)) =
          -(Set.range fun k => sSup (Set.range fun r => f (k + r) x)) := by
        ext y; simp only [Set.mem_range, Set.mem_neg]
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨k, by rw [hrange_eq (fun j => f j x) k, neg_neg]⟩
        · rintro ⟨k, hk⟩; exact ⟨k, by rw [hrange_eq (fun j => f j x) k, hk, neg_neg]⟩
      rw [heq_s, Real.sSup_neg, hgood hxI]) hlimf)
    (by
      obtain ⟨L, hL⟩ := hlimsup_bdd
      refine ⟨-L, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      have heq_k : (fun r => TINT_DEF_00054_hkIntegral a b (fun x => -f (k + r) x)) =
          fun r => -TINT_DEF_00054_hkIntegral a b (f (k + r)) := funext fun r => (hneg_hk (k + r)).2
      rw [heq_k, hrange_eq (fun j => TINT_DEF_00054_hkIntegral a b (f j)) k]
      exact neg_le_neg (hL ⟨k, rfl⟩))
  have hlimf_has : TINT_DEF_00054_HasHKIntegral a b limf
      (-TINT_DEF_00054_hkIntegral a b (fun x => -limf x)) := by
    have hs := TINT_PRO_00062_linearity (α := -1) (β := 0)
      (TINT_DEF_00054_hkIntegral_spec hres.1) (TINT_PRO_00062_zero (le_of_lt hab))
    simpa using hs
  refine ⟨⟨_, hlimf_has⟩, ?_⟩
  rw [TINT_DEF_00054_hkIntegral_eq hlimf_has]
  have hset : (Set.range fun k => sInf (Set.range fun r => TINT_DEF_00054_hkIntegral a b (fun x => -f (k + r) x))) =
      -(Set.range fun k => sSup (Set.range fun r => TINT_DEF_00054_hkIntegral a b (f (k + r)))) := by
    ext y; simp only [Set.mem_range, Set.mem_neg]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      have heq_k : (fun r => TINT_DEF_00054_hkIntegral a b (fun x => -f (k + r) x)) =
          fun r => -TINT_DEF_00054_hkIntegral a b (f (k + r)) := funext fun r => (hneg_hk (k + r)).2
      rw [heq_k, hrange_eq (fun j => TINT_DEF_00054_hkIntegral a b (f j)) k, neg_neg]
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have heq_k : (fun r => TINT_DEF_00054_hkIntegral a b (fun x => -f (k + r) x)) =
          fun r => -TINT_DEF_00054_hkIntegral a b (f (k + r)) := funext fun r => (hneg_hk (k + r)).2
      rw [heq_k, hrange_eq (fun j => TINT_DEF_00054_hkIntegral a b (f j)) k, hk, neg_neg]
  have hbound := hres.2
  rw [hset, Real.sSup_neg] at hbound
  linarith

/-! ## `TINT-THM-00074` — Teorema 14.3.3: Convergencia dominada en `ℋ𝒦([a, b])` (`AC_omega`) -/

/-- `TINT-THM-00074` (`choice-use: AC_omega`): Teorema de convergencia dominada en `ℋ𝒦([a, b])`
(sin exigir integrabilidad absoluta de las cotas `g, h ∈ ℋ𝒦([a, b])`). -/
theorem TINT_THM_00074_hk_dominated_convergence {a b : ℝ} (hab : a < b)
    {f : ℕ → ℝ → ℝ} {g h limf : ℝ → ℝ}
    (hfk : ∀ k, TINT_DEF_00054_HKIntegrable a b (f k))
    (hg : TINT_DEF_00054_HKIntegrable a b g)
    (hh : TINT_DEF_00054_HKIntegrable a b h)
    (hbound : ∀ k, TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → g x ≤ f k x ∧ f k x ≤ h x))
    (hlim : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → Tendsto (fun k => f k x) atTop (nhds (limf x)))) :
    TINT_DEF_00054_HKIntegrable a b limf ∧
    Tendsto (fun k => TINT_DEF_00054_hkIntegral a b (f k)) atTop
      (nhds (TINT_DEF_00054_hkIntegral a b limf)) := by
  have hge : ∀ k, TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → g x ≤ f k x) :=
    fun k => ae_mono (fun _ hgood hxI => (hgood hxI).1) (hbound k)
  have hle : ∀ k, TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → f k x ≤ h x) :=
    fun k => ae_mono (fun _ hgood hxI => (hgood hxI).2) (hbound k)
  have hI_bounds : ∀ k,
      TINT_DEF_00054_hkIntegral a b g ≤ TINT_DEF_00054_hkIntegral a b (f k) ∧
      TINT_DEF_00054_hkIntegral a b (f k) ≤ TINT_DEF_00054_hkIntegral a b h := by
    intro k
    have ha := hbound k
    set N := { x : ℝ | ¬ (x ∈ Set.Icc a b → g x ≤ f k x ∧ f k x ≤ h x) }
    have hN0 : TINT_DEF_00022_lebesgueOuter1D N = 0 := ae_iff_outer_zero.mp ha
    have hf' := TINT_PRO_00064_ae_invariance hab (hfk k) (g := fun x => if x ∈ N then g x else f k x)
      (ae_iff_outer_zero.mpr (le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono
        (fun x hx => by by_contra hn; exact hx (fun _ => by simp [hn]))) (le_of_eq hN0))
        (TINT_DEF_00015_NNExtReal.zero_le _)))
    have hh' := TINT_PRO_00064_ae_invariance hab hh (g := fun x => if x ∈ N then g x else h x)
      (ae_iff_outer_zero.mpr (le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono
        (fun x hx => by by_contra hn; exact hx (fun _ => by simp [hn]))) (le_of_eq hN0))
        (TINT_DEF_00015_NNExtReal.zero_le _)))
    constructor
    · rw [← hf'.2]
      refine TINT_PRO_00062_mono (le_of_lt hab) (fun x hx => ?_) hg hf'.1
      by_cases hxN : x ∈ N
      · simp [hxN]
      · simp only [hxN, ↓reduceIte]; exact (not_not.mp hxN hx).1
    · rw [← hf'.2, ← hh'.2]
      refine TINT_PRO_00062_mono (le_of_lt hab) (fun x hx => ?_) hf'.1 hh'.1
      by_cases hxN : x ∈ N
      · simp [hxN]
      · simp only [hxN, ↓reduceIte]; exact (not_not.mp hxN hx).2
  -- Si f_k(x) → limf(x) y g(x) ≤ f_k(x) ≤ h(x), entonces liminf = limsup = limf(x)
  let seqI : ℕ → ℝ := fun k => TINT_DEF_00054_hkIntegral a b (f k)
  let loSeq : ℕ → ℝ := fun k => sInf (Set.range fun r => seqI (k + r))
  let hiSeq : ℕ → ℝ := fun k => sSup (Set.range fun r => seqI (k + r))
  have hbdd_lo : ∀ k, BddBelow (Set.range fun r => seqI (k + r)) := fun k =>
    ⟨TINT_DEF_00054_hkIntegral a b g, by rintro _ ⟨r, rfl⟩; exact (hI_bounds (k + r)).1⟩
  have hbdd_hi : ∀ k, BddAbove (Set.range fun r => seqI (k + r)) := fun k =>
    ⟨TINT_DEF_00054_hkIntegral a b h, by rintro _ ⟨r, rfl⟩; exact (hI_bounds (k + r)).2⟩
  have hlo_le_hi : ∀ k, loSeq k ≤ hiSeq k := fun k =>
    le_trans (csInf_le (hbdd_lo k) ⟨0, rfl⟩) (le_csSup (hbdd_hi k) ⟨0, rfl⟩)
  have hlo_bdd : BddAbove (Set.range loSeq) :=
    ⟨TINT_DEF_00054_hkIntegral a b h, by
      rintro _ ⟨k, rfl⟩
      exact le_trans (csInf_le (hbdd_lo k) ⟨0, rfl⟩) (hI_bounds (k + 0)).2⟩
  have hhi_bdd : BddBelow (Set.range hiSeq) :=
    ⟨TINT_DEF_00054_hkIntegral a b g, by
      rintro _ ⟨k, rfl⟩
      exact le_trans (hI_bounds (k + 0)).1 (le_csSup (hbdd_hi k) ⟨0, rfl⟩)⟩
  have hae_both := ae_and (ae_all_nat hbound) hlim
  have hpt_liminf : ∀ {x : ℝ},
      (∀ k, x ∈ Set.Icc a b → g x ≤ f k x ∧ f k x ≤ h x) →
      (x ∈ Set.Icc a b → Tendsto (fun k => f k x) atTop (nhds (limf x))) →
      x ∈ Set.Icc a b →
      BddAbove (Set.range fun k => sInf (Set.range fun r => f (k + r) x)) ∧
      limf x = sSup (Set.range fun k => sInf (Set.range fun r => f (k + r) x)) := by
    intro x hb hl hx
    have hbl : ∀ k, BddBelow (Set.range fun r => f (k + r) x) := fun k =>
      ⟨g x, by rintro _ ⟨r, rfl⟩; exact (hb (k + r) hx).1⟩
    have hba : BddAbove (Set.range fun k => sInf (Set.range fun r => f (k + r) x)) :=
      ⟨h x, by rintro _ ⟨k, rfl⟩; exact le_trans (csInf_le (hbl k) ⟨0, rfl⟩) (hb (k + 0) hx).2⟩
    refine ⟨hba, ?_⟩
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      set ε := (limf x - sSup (Set.range fun k => sInf (Set.range fun r => f (k + r) x))) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hl hx)) ε hε
      have hle_K : limf x - ε ≤ sInf (Set.range fun r => f (K + r) x) := by
        refine le_csInf ⟨f K x, 0, rfl⟩ ?_
        rintro _ ⟨r, rfl⟩
        have hd := hK (K + r) (Nat.le_add_right K r)
        rw [Real.dist_eq, abs_lt] at hd
        linarith
      have hle_S : sInf (Set.range fun r => f (K + r) x) ≤
          sSup (Set.range fun k => sInf (Set.range fun r => f (k + r) x)) :=
        le_csSup hba ⟨K, rfl⟩
      dsimp only [ε] at hle_K; linarith
    · refine csSup_le ⟨sInf (Set.range fun r => f (0 + r) x), 0, rfl⟩ ?_
      rintro _ ⟨k, rfl⟩
      by_contra hlt; push Not at hlt
      set ε := (sInf (Set.range fun r => f (k + r) x) - limf x) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hl hx)) ε hε
      have h1 : sInf (Set.range fun r => f (k + r) x) ≤ f (k + K) x := csInf_le (hbl k) ⟨K, rfl⟩
      have hd := hK (k + K) (Nat.le_add_left K k)
      rw [Real.dist_eq, abs_lt] at hd
      dsimp only [ε] at hd; linarith
  have hpt_limsup : ∀ {x : ℝ},
      (∀ k, x ∈ Set.Icc a b → g x ≤ f k x ∧ f k x ≤ h x) →
      (x ∈ Set.Icc a b → Tendsto (fun k => f k x) atTop (nhds (limf x))) →
      x ∈ Set.Icc a b →
      BddBelow (Set.range fun k => sSup (Set.range fun r => f (k + r) x)) ∧
      limf x = sInf (Set.range fun k => sSup (Set.range fun r => f (k + r) x)) := by
    intro x hb hl hx
    have hba : ∀ k, BddAbove (Set.range fun r => f (k + r) x) := fun k =>
      ⟨h x, by rintro _ ⟨r, rfl⟩; exact (hb (k + r) hx).2⟩
    have hbb : BddBelow (Set.range fun k => sSup (Set.range fun r => f (k + r) x)) :=
      ⟨g x, by rintro _ ⟨k, rfl⟩; exact le_trans (hb (k + 0) hx).1 (le_csSup (hba k) ⟨0, rfl⟩)⟩
    refine ⟨hbb, ?_⟩
    apply le_antisymm
    · refine le_csInf ⟨sSup (Set.range fun r => f (0 + r) x), 0, rfl⟩ ?_
      rintro _ ⟨k, rfl⟩
      by_contra hlt; push Not at hlt
      set ε := (limf x - sSup (Set.range fun r => f (k + r) x)) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hl hx)) ε hε
      have h1 : f (k + K) x ≤ sSup (Set.range fun r => f (k + r) x) := le_csSup (hba k) ⟨K, rfl⟩
      have hd := hK (k + K) (Nat.le_add_left K k)
      rw [Real.dist_eq, abs_lt] at hd
      dsimp only [ε] at hd; linarith
    · by_contra hlt; push Not at hlt
      set ε := (sInf (Set.range fun k => sSup (Set.range fun r => f (k + r) x)) - limf x) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hl hx)) ε hε
      have hle_K : sSup (Set.range fun r => f (K + r) x) ≤ limf x + ε := by
        refine csSup_le ⟨f K x, 0, rfl⟩ ?_
        rintro _ ⟨r, rfl⟩
        have hd := hK (K + r) (Nat.le_add_right K r)
        rw [Real.dist_eq, abs_lt] at hd
        linarith
      have hle_I : sInf (Set.range fun k => sSup (Set.range fun r => f (k + r) x)) ≤
          sSup (Set.range fun r => f (K + r) x) :=
        csInf_le hbb ⟨K, rfl⟩
      dsimp only [ε] at hle_K; linarith
  have hfin_inf : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → BddAbove (Set.range fun k => sInf (Set.range fun r => f (k + r) x))) :=
    ae_mono (fun _ hgood hxI => (hpt_liminf hgood.1 hgood.2 hxI).1) hae_both
  have heq_inf : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → limf x = sSup (Set.range fun k => sInf (Set.range fun r => f (k + r) x))) :=
    ae_mono (fun _ hgood hxI => (hpt_liminf hgood.1 hgood.2 hxI).2) hae_both
  have hfin_sup : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → BddBelow (Set.range fun k => sSup (Set.range fun r => f (k + r) x))) :=
    ae_mono (fun _ hgood hxI => (hpt_limsup hgood.1 hgood.2 hxI).1) hae_both
  have heq_sup : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → limf x = sInf (Set.range fun k => sSup (Set.range fun r => f (k + r) x))) :=
    ae_mono (fun _ hgood hxI => (hpt_limsup hgood.1 hgood.2 hxI).2) hae_both
  have hF1 := TINT_COR_00024_hk_fatou_inf hab hfk hg hge hfin_inf heq_inf hlo_bdd
  have hF2 := TINT_COR_00024_hk_fatou_sup hab hfk hh hle hfin_sup heq_sup hhi_bdd
  have hs_le_hi : sSup (Set.range loSeq) ≤ sInf (Set.range hiSeq) := by
    refine csSup_le ⟨loSeq 0, 0, rfl⟩ ?_
    rintro _ ⟨j, rfl⟩
    refine le_csInf ⟨hiSeq 0, 0, rfl⟩ ?_
    rintro _ ⟨k, rfl⟩
    let m := max j k
    have h1 : loSeq j ≤ loSeq m :=
      csInf_le_csInf (hbdd_lo j) ⟨seqI m, 0, rfl⟩ (by
        rintro _ ⟨r, rfl⟩
        refine ⟨(m - j) + r, ?_⟩
        dsimp only
        rw [show j + (m - j + r) = m + r by omega])
    have h2 : hiSeq m ≤ hiSeq k :=
      csSup_le_csSup (hbdd_hi k) ⟨seqI m, 0, rfl⟩ (by
        rintro _ ⟨r, rfl⟩
        refine ⟨(m - k) + r, ?_⟩
        dsimp only
        rw [show k + (m - k + r) = m + r by omega])
    exact le_trans h1 (le_trans (hlo_le_hi m) h2)
  have hlo_eq : sSup (Set.range loSeq) = TINT_DEF_00054_hkIntegral a b limf :=
    le_antisymm (le_trans hs_le_hi hF2.2) hF1.2
  have hhi_eq : sInf (Set.range hiSeq) = TINT_DEF_00054_hkIntegral a b limf :=
    le_antisymm hF2.2 (le_trans hF1.2 hs_le_hi)
  refine ⟨hF1.1, ?_⟩
  have hlo_t : Tendsto loSeq atTop (nhds (TINT_DEF_00054_hkIntegral a b limf)) := by
    rw [← hlo_eq]
    refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => ?_) hlo_bdd
    exact csInf_le_csInf (hbdd_lo k) ⟨seqI (k + 1), 0, rfl⟩ (by
      rintro _ ⟨r, rfl⟩
      exact ⟨r + 1, by dsimp only; rw [show k + (r + 1) = k + 1 + r by omega]⟩)
  have hhi_t : Tendsto hiSeq atTop (nhds (TINT_DEF_00054_hkIntegral a b limf)) := by
    rw [← hhi_eq]
    refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k => ?_) hhi_bdd
    exact csSup_le_csSup (hbdd_hi k) ⟨seqI (k + 1), 0, rfl⟩ (by
      rintro _ ⟨r, rfl⟩
      exact ⟨r + 1, by dsimp only; rw [show k + (r + 1) = k + 1 + r by omega]⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_t hhi_t
    (fun k => csInf_le (hbdd_lo k) ⟨0, rfl⟩)
    (fun k => le_csSup (hbdd_hi k) ⟨0, rfl⟩)

/-! ## `TINT-THM-00075` — Teorema 14.4.1: `ℛ([a, b]) ⊂neq ℒ¹([a, b]) ⊂neq ℋ𝒦([a, b])` (`AC_omega`) -/

/-- Paso 1: indicatriz de cualquier subintervalo cerrado `[u, v] ⊆ [a, b]`. -/
private lemma hk_indicator_Icc {a b u v : ℝ} (_hab : a < b)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    TINT_DEF_00054_HKIntegrable a b (TINT_DEF_00024_indicator (Set.Icc u v)) ∧
    TINT_DEF_00054_hkIntegral a b (TINT_DEF_00024_indicator (Set.Icc u v)) = v - u := by
  have hcongr_zero : ∀ {p q : ℝ}, p ≤ q → (∀ x ∈ Set.Ioo p q, TINT_DEF_00024_indicator (Set.Icc u v) x = 0) →
      TINT_DEF_00054_HKIntegrable p q (TINT_DEF_00024_indicator (Set.Icc u v)) ∧
      TINT_DEF_00054_hkIntegral p q (TINT_DEF_00024_indicator (Set.Icc u v)) = 0 := by
    intro p q hpq hz
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact ⟨TINT_DEF_00054_hkIntegrable_self p _, TINT_DEF_00054_hkIntegral_self p _⟩
    · refine TINT_EXA_00007_zero_outside_enumerated hlt
        (Z := {p, q})
        (Or.inr ⟨fun n => if n = 0 then p else q, fun x hx => by
          rcases hx with rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩⟩)
        (fun x hx hnot => hz x ⟨lt_of_le_of_ne hx.1 (fun he => hnot (by simp [he.symm])),
          lt_of_le_of_ne hx.2 (fun he => hnot (by simp [he]))⟩)
  have hleft := hcongr_zero hau (fun x hx => by
    simp [TINT_DEF_00024_indicator, Set.mem_Icc, show ¬ u ≤ x by linarith [hx.2]])
  have hmid : TINT_DEF_00054_HKIntegrable u v (TINT_DEF_00024_indicator (Set.Icc u v)) ∧
      TINT_DEF_00054_hkIntegral u v (TINT_DEF_00024_indicator (Set.Icc u v)) = v - u := by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact ⟨TINT_DEF_00054_hkIntegrable_self u _, by simp⟩
    · have hc := TINT_PRO_00062_const (le_of_lt hlt) (1 : ℝ)
      have hdiff : TINT_DEF_00054_HKIntegrable u v
          (fun x => TINT_DEF_00024_indicator (Set.Icc u v) x - 1) ∧
          TINT_DEF_00054_hkIntegral u v
            (fun x => TINT_DEF_00024_indicator (Set.Icc u v) x - 1) = 0 :=
        TINT_EXA_00007_zero_outside_enumerated hlt (Z := ∅) (Or.inl rfl)
          (fun x hx _ => by simp [TINT_DEF_00024_indicator, hx])
      have hsum := TINT_PRO_00062_linearity (α := 1) (β := 1)
        (TINT_DEF_00054_hkIntegral_spec hdiff.1) hc
      have hsum' : TINT_DEF_00054_HasHKIntegral u v (TINT_DEF_00024_indicator (Set.Icc u v)) (v - u) := by
        have h1 : (fun x => 1 * (TINT_DEF_00024_indicator (Set.Icc u v) x - 1) + 1 * (1 : ℝ)) =
            TINT_DEF_00024_indicator (Set.Icc u v) := by ext x; ring
        have h2 : 1 * TINT_DEF_00054_hkIntegral u v (fun x => TINT_DEF_00024_indicator (Set.Icc u v) x - 1) +
            1 * (1 * (v - u)) = v - u := by rw [hdiff.2]; ring
        rwa [h1, h2] at hsum
      exact ⟨⟨_, hsum'⟩, TINT_DEF_00054_hkIntegral_eq hsum'⟩
  have hright := hcongr_zero hvb (fun x hx => by
    simp [TINT_DEF_00024_indicator, Set.mem_Icc, show ¬ x ≤ v by linarith [hx.1]])
  have glue : ∀ {p q r : ℝ} {f : ℝ → ℝ}, p ≤ q → q ≤ r →
      TINT_DEF_00054_HKIntegrable p q f → TINT_DEF_00054_HKIntegrable q r f →
      TINT_DEF_00054_HKIntegrable p r f ∧
      TINT_DEF_00054_hkIntegral p r f = TINT_DEF_00054_hkIntegral p q f + TINT_DEF_00054_hkIntegral q r f := by
    intro p q r f hpq hqr h1 h2
    rcases eq_or_lt_of_le hpq with rfl | hpq'
    · exact ⟨h2, by simp⟩
    · rcases eq_or_lt_of_le hqr with rfl | hqr'
      · exact ⟨h1, by simp⟩
      · have hadd := TINT_PRO_00063_interval_additivity hpq' hqr' f
        exact ⟨hadd.1.mpr ⟨h1, h2⟩, hadd.2 (hadd.1.mpr ⟨h1, h2⟩)⟩
  have h1 := glue hau huv hleft.1 hmid.1
  have h2 := glue (le_trans hau huv) hvb h1.1 hright.1
  exact ⟨h2.1, by rw [h2.2, h1.2, hleft.2, hmid.2, hright.2]; ring⟩

/-- Paso 1b: indicatriz de cualquier subintervalo abierto `(u, v) ⊆ [a, b]`. -/
private lemma hk_indicator_Ioo {a b u v : ℝ} (hab : a < b)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    TINT_DEF_00054_HKIntegrable a b (TINT_DEF_00024_indicator (Set.Ioo u v)) ∧
    TINT_DEF_00054_hkIntegral a b (TINT_DEF_00024_indicator (Set.Ioo u v)) = v - u := by
  have hcc := hk_indicator_Icc hab hau huv hvb
  have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b →
        TINT_DEF_00024_indicator (Set.Ioo u v) x = TINT_DEF_00024_indicator (Set.Icc u v) x) := by
    rw [ae_iff_outer_zero]
    have hsub : { x : ℝ | ¬ (x ∈ Set.Icc a b →
        TINT_DEF_00024_indicator (Set.Ioo u v) x = TINT_DEF_00024_indicator (Set.Icc u v) x) } ⊆
        ({u, v} : Set ℝ) := by
      intro x hx
      by_contra hnot
      apply hx
      intro _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      by_cases hmem : x ∈ Set.Icc u v
      · have hmem' : x ∈ Set.Ioo u v :=
          ⟨lt_of_le_of_ne hmem.1 (Ne.symm hnot.1), lt_of_le_of_ne hmem.2 hnot.2⟩
        simp [TINT_DEF_00024_indicator, hmem, hmem']
      · have hnot' : x ∉ Set.Ioo u v := fun h => hmem ⟨le_of_lt h.1, le_of_lt h.2⟩
        simp [TINT_DEF_00024_indicator, hmem, hnot']
    have hp0 : TINT_DEF_00022_lebesgueOuter1D ({u, v} : Set ℝ) = 0 := by
      refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
      have hsu : TINT_DEF_00022_lebesgueOuter1D {u} = 0 := by
        rw [← meas1D_eq_outer]; exact (lebesgue1D_singleton u).2
      have hsv : TINT_DEF_00022_lebesgueOuter1D {v} = 0 := by
        rw [← meas1D_eq_outer]; exact (lebesgue1D_singleton v).2
      have h := lebesgue1D_union_le ({u} : Set ℝ) ({v} : Set ℝ)
      rw [show ({u} : Set ℝ) ∪ {v} = {u, v} by ext x; simp [or_comm]] at h
      calc TINT_DEF_00022_lebesgueOuter1D {u, v}
          ≤ TINT_DEF_00022_lebesgueOuter1D {u} + TINT_DEF_00022_lebesgueOuter1D {v} := h
        _ = 0 + 0 := by rw [hsu, hsv]
        _ = 0 := zero_add 0
    exact le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hsub) (le_of_eq hp0))
      (TINT_DEF_00015_NNExtReal.zero_le _)
  have hinv := TINT_PRO_00064_ae_invariance hab hcc.1 hae
  exact ⟨hinv.1, by rw [hinv.2, hcc.2]⟩

/-- Paso 2: indicatriz de `U ∩ [a, b]` para todo abierto `U ⊆ ℝ`, vía componentes conexas
indexadas por `ℕ` (vía `Encodable.decode ℚ`). -/
private lemma hk_indicator_open {a b : ℝ} (hab : a < b) {U : Set ℝ} (hU : IsOpen U) :
    TINT_DEF_00054_HKIntegrable a b (TINT_DEF_00024_indicator (U ∩ Set.Icc a b)) ∧
    TINT_DEF_00054_hkIntegral a b (TINT_DEF_00024_indicator (U ∩ Set.Icc a b)) =
      (TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a b)).toReal := by
  classical
  -- Trabajar con el abierto acotado V = U ∩ (a - 1, b + 1)
  let V : Set ℝ := U ∩ Set.Ioo (a - 1) (b + 1)
  have hV_open : IsOpen V := hU.inter isOpen_Ioo
  have hV_eq : V ∩ Set.Icc a b = U ∩ Set.Icc a b := by
    ext x; constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩, h2⟩
  -- Componente conexa de x ∈ V: intervalo abierto (α x, β x) ⊆ V
  let α : ℝ → ℝ := fun x => sInf { t : ℝ | Set.Ioc t x ⊆ V }
  let β : ℝ → ℝ := fun x => sSup { t : ℝ | Set.Ico x t ⊆ V }
  have hcomp_props : ∀ x ∈ V,
      a - 1 ≤ α x ∧ α x < x ∧ x < β x ∧ β x ≤ b + 1 ∧
      Set.Ioo (α x) (β x) ⊆ V ∧ x ∈ Set.Ioo (α x) (β x) ∧
      (∀ y ∈ Set.Ioo (α x) (β x), α y = α x ∧ β y = β x) := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open x hx
    have hlo_mem : x - r / 2 ∈ { t : ℝ | Set.Ioc t x ⊆ V } := fun y hy =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have hhi_mem : x + r / 2 ∈ { t : ℝ | Set.Ico x t ⊆ V } := fun y hy =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have hlo_bdd : BddBelow { t : ℝ | Set.Ioc t x ⊆ V } :=
      ⟨a - 1, fun t ht => by
        by_contra hlt; push Not at hlt
        have hmem : a - 1 ∈ Set.Ioc t x := ⟨hlt, le_of_lt hx.2.1⟩
        have := (ht hmem).2.1; linarith⟩
    have hhi_bdd : BddAbove { t : ℝ | Set.Ico x t ⊆ V } :=
      ⟨b + 1, fun t ht => by
        by_contra hgt; push Not at hgt
        have hmem : b + 1 ∈ Set.Ico x t := ⟨le_of_lt hx.2.2, hgt⟩
        have := (ht hmem).2.2; linarith⟩
    have hα_ge : a - 1 ≤ α x := le_csInf ⟨x - r / 2, hlo_mem⟩ (fun t ht => by
      by_contra hlt; push Not at hlt
      have := (ht ⟨hlt, le_of_lt hx.2.1⟩).2.1; linarith)
    have hβ_le : β x ≤ b + 1 := csSup_le ⟨x + r / 2, hhi_mem⟩ (fun t ht => by
      by_contra hgt; push Not at hgt
      have := (ht ⟨le_of_lt hx.2.2, hgt⟩).2.2; linarith)
    have hα_lt : α x < x := lt_of_le_of_lt (csInf_le hlo_bdd hlo_mem) (by linarith)
    have hβ_gt : x < β x := lt_of_lt_of_le (by linarith) (le_csSup hhi_bdd hhi_mem)
    have hsub : Set.Ioo (α x) (β x) ⊆ V := by
      intro y hy
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · obtain ⟨t, ht, hty⟩ := exists_lt_of_csInf_lt ⟨x - r / 2, hlo_mem⟩ hy.1
        exact ht ⟨hty, le_of_lt hlt⟩
      · exact hx
      · obtain ⟨t, ht, hyt⟩ := exists_lt_of_lt_csSup ⟨x + r / 2, hhi_mem⟩ hy.2
        exact ht ⟨le_of_lt hgt, hyt⟩
    have heq_end : ∀ y ∈ Set.Ioo (α x) (β x), α y = α x ∧ β y = β x := by
      intro y hy
      have hyV := hsub hy
      have hα_not : α x ∉ V := by
        intro hmem
        obtain ⟨ρ, hρ, hbρ⟩ := Metric.isOpen_iff.mp hV_open (α x) hmem
        have hinc : Set.Ioc (α x - ρ / 2) x ⊆ V := fun z hz => by
          rcases le_or_gt z (α x) with hzα | hzα
          · exact hbρ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1])
          · exact hsub ⟨hzα, lt_of_le_of_lt hz.2 hβ_gt⟩
        have := csInf_le hlo_bdd hinc
        linarith
      have hβ_not : β x ∉ V := by
        intro hmem
        obtain ⟨ρ, hρ, hbρ⟩ := Metric.isOpen_iff.mp hV_open (β x) hmem
        have hinc : Set.Ico x (β x + ρ / 2) ⊆ V := fun z hz => by
          rcases lt_or_ge z (β x) with hzβ | hzβ
          · exact hsub ⟨lt_of_lt_of_le hα_lt hz.1, hzβ⟩
          · exact hbρ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.2])
        have := le_csSup hhi_bdd hinc
        linarith
      have hlo_y : BddBelow { t : ℝ | Set.Ioc t y ⊆ V } :=
        ⟨a - 1, fun t ht => by
          by_contra hlt; push Not at hlt
          have := (ht ⟨hlt, le_of_lt hyV.2.1⟩).2.1; linarith⟩
      have hhi_y : BddAbove { t : ℝ | Set.Ico y t ⊆ V } :=
        ⟨b + 1, fun t ht => by
          by_contra hgt; push Not at hgt
          have := (ht ⟨le_of_lt hyV.2.2, hgt⟩).2.2; linarith⟩
      have hα_eq : α y = α x := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          set t := min ((α x + α y) / 2) y
          have hsub_t : Set.Ioc t y ⊆ V := fun z hz =>
            hsub ⟨lt_of_lt_of_le (lt_min (by linarith) hy.1) (le_of_lt hz.1), lt_of_le_of_lt hz.2 hy.2⟩
          have hle_t : α y ≤ t := csInf_le hlo_y hsub_t
          have hlt_min : t ≤ (α x + α y) / 2 := min_le_left _ _
          linarith
        · by_contra hlt; push Not at hlt
          obtain ⟨r', hr', hb'⟩ := Metric.isOpen_iff.mp hV_open y hyV
          obtain ⟨t, ht, htα⟩ := exists_lt_of_csInf_lt (s := { t : ℝ | Set.Ioc t y ⊆ V })
            ⟨y - r' / 2, fun z hz => hb' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])⟩ hlt
          exact hα_not (ht ⟨htα, le_of_lt hy.1⟩)
      have hβ_eq : β y = β x := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          obtain ⟨r', hr', hb'⟩ := Metric.isOpen_iff.mp hV_open y hyV
          obtain ⟨t, ht, hβt⟩ := exists_lt_of_lt_csSup (s := { t : ℝ | Set.Ico y t ⊆ V })
            ⟨y + r' / 2, fun z hz => hb' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])⟩ hgt
          exact hβ_not (ht ⟨le_of_lt hy.2, hβt⟩)
        · by_contra hlt; push Not at hlt
          set t := max ((β x + β y) / 2) y
          have hsub_t : Set.Ico y t ⊆ V := fun z hz =>
            hsub ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_lt_of_le hz.2 (max_le (by linarith) (le_of_lt hy.2))⟩
          have hle_t : t ≤ β y := le_csSup hhi_y hsub_t
          have hge_max : (β x + β y) / 2 ≤ t := le_max_left _ _
          linarith
      exact ⟨hα_eq, hβ_eq⟩
    exact ⟨hα_ge, hα_lt, hβ_gt, hβ_le, hsub, ⟨hα_lt, hβ_gt⟩, heq_end⟩
  -- Enumerar los intervalos componentes vía Encodable ℚ
  let comp (n : ℕ) : Set ℝ :=
    match Encodable.decode (α := ℚ) n with
    | none => ∅
    | some q =>
      if hq : (q : ℝ) ∈ V then
        if ∀ m < n, ∀ q' : ℚ, Encodable.decode (α := ℚ) m = some q' →
            (q' : ℝ) ∉ Set.Ioo (α (q : ℝ)) (β (q : ℝ))
        then Set.Ioo (α (q : ℝ)) (β (q : ℝ))
        else ∅
      else ∅
  have hcomp_disj : ∀ n₁ n₂ : ℕ, n₁ ≠ n₂ → Disjoint (comp n₁) (comp n₂) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have extract : ∀ n, x ∈ comp n →
        ∃ q : ℚ, Encodable.decode (α := ℚ) n = some q ∧ (q : ℝ) ∈ V ∧
          x ∈ Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∧
          (∀ m < n, ∀ q' : ℚ, Encodable.decode (α := ℚ) m = some q' →
            (q' : ℝ) ∉ Set.Ioo (α (q : ℝ)) (β (q : ℝ))) := by
      intro n hxn
      dsimp only [comp] at hxn
      cases hd : Encodable.decode (α := ℚ) n with
      | none => simp [hd] at hxn
      | some q =>
        simp only [hd] at hxn
        by_cases hq : (q : ℝ) ∈ V
        · rw [dif_pos hq] at hxn
          by_cases hmin : ∀ m < n, ∀ q' : ℚ, Encodable.decode (α := ℚ) m = some q' →
              (q' : ℝ) ∉ Set.Ioo (α (q : ℝ)) (β (q : ℝ))
          · rw [if_pos hmin] at hxn
            exact ⟨q, rfl, hq, hxn, hmin⟩
          · rw [if_neg hmin] at hxn; exact absurd hxn (Set.notMem_empty _)
        · rw [dif_neg hq] at hxn; exact absurd hxn (Set.notMem_empty _)
    obtain ⟨q₁, hd₁, hq₁, hx₁, hmin₁⟩ := extract n₁ hx1
    obtain ⟨q₂, hd₂, hq₂, hx₂, hmin₂⟩ := extract n₂ hx2
    have hαβ1 := (hcomp_props (q₁ : ℝ) hq₁).2.2.2.2.2.2 x hx₁
    have hαβ2 := (hcomp_props (q₂ : ℝ) hq₂).2.2.2.2.2.2 x hx₂
    have hq₁_in_2 : (q₁ : ℝ) ∈ Set.Ioo (α (q₂ : ℝ)) (β (q₂ : ℝ)) := by
      rw [← hαβ2.1, ← hαβ2.2, hαβ1.1, hαβ1.2]
      exact (hcomp_props (q₁ : ℝ) hq₁).2.2.2.2.2.1
    have hq₂_in_1 : (q₂ : ℝ) ∈ Set.Ioo (α (q₁ : ℝ)) (β (q₁ : ℝ)) := by
      rw [← hαβ1.1, ← hαβ1.2, hαβ2.1, hαβ2.2]
      exact (hcomp_props (q₂ : ℝ) hq₂).2.2.2.2.2.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin₂ n₁ hlt q₁ hd₁ hq₁_in_2
    · exact hmin₁ n₂ hgt q₂ hd₂ hq₂_in_1
  have hcomp_union : (⋃ n : ℕ, comp n) = V := by
    ext x; constructor
    · rintro ⟨_, ⟨n, rfl⟩, hxn⟩
      dsimp only [comp] at hxn
      cases hd : Encodable.decode (α := ℚ) n with
      | none => simp [hd] at hxn
      | some q =>
        simp only [hd] at hxn
        split_ifs at hxn with hq hmin
        · exact (hcomp_props (q : ℝ) hq).2.2.2.2.1 hxn
        · exact absurd hxn (Set.notMem_empty _)
        · exact absurd hxn (Set.notMem_empty _)
    · intro hx
      have hαβ := hcomp_props x hx
      have hex : ∃ n : ℕ, ∃ q : ℚ, Encodable.decode (α := ℚ) n = some q ∧
          (q : ℝ) ∈ Set.Ioo (α x) (β x) := by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hαβ.2.2.2.2.2.1.1
        exact ⟨Encodable.encode q, q, Encodable.encodek q, ⟨hq1, lt_trans hq2 hαβ.2.2.2.2.2.1.2⟩⟩
      let n₀ := Nat.find hex
      obtain ⟨q₀, hd₀, hq₀⟩ := Nat.find_spec hex
      have hq₀V : (q₀ : ℝ) ∈ V := hαβ.2.2.2.2.1 hq₀
      have heq0 := hαβ.2.2.2.2.2.2 (q₀ : ℝ) hq₀
      have hmin0 : ∀ m < n₀, ∀ q' : ℚ, Encodable.decode (α := ℚ) m = some q' →
          (q' : ℝ) ∉ Set.Ioo (α (q₀ : ℝ)) (β (q₀ : ℝ)) := by
        intro m hm q' hd' hmem'
        rw [heq0.1, heq0.2] at hmem'
        exact Nat.find_min hex hm ⟨q', hd', hmem'⟩
      refine Set.mem_iUnion.mpr ⟨n₀, ?_⟩
      change x ∈ match Encodable.decode (α := ℚ) n₀ with
        | none => ∅
        | some q =>
          if hq : (q : ℝ) ∈ V then
            if ∀ m < n₀, ∀ q' : ℚ, Encodable.decode (α := ℚ) m = some q' →
                (q' : ℝ) ∉ Set.Ioo (α (q : ℝ)) (β (q : ℝ))
            then Set.Ioo (α (q : ℝ)) (β (q : ℝ))
            else ∅
          else ∅
      rw [hd₀]
      simp only
      rw [dif_pos hq₀V, if_pos hmin0, heq0.1, heq0.2]
      exact hαβ.2.2.2.2.2.1
  -- Cada comp n ∩ [a, b] es vacío o un intervalo (u, v) ⊆ [a, b]
  have hcomp_hk : ∀ n : ℕ,
      TINT_DEF_00054_HKIntegrable a b (TINT_DEF_00024_indicator (comp n ∩ Set.Icc a b)) ∧
      TINT_DEF_00054_hkIntegral a b (TINT_DEF_00024_indicator (comp n ∩ Set.Icc a b)) =
        (TINT_DEF_00022_lebesgueMeasure1D (comp n ∩ Set.Icc a b)).toReal ∧
      (comp n ∩ Set.Icc a b) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    intro n
    dsimp only [comp]
    cases hd : Encodable.decode (α := ℚ) n with
    | none =>
      simp only [Set.empty_inter]
      have hz := TINT_PRO_00062_zero (le_of_lt hab)
      have he : TINT_DEF_00024_indicator (∅ : Set ℝ) = fun _ => 0 := by ext x; simp [TINT_DEF_00024_indicator]
      rw [he]
      exact ⟨⟨0, hz⟩, by rw [TINT_DEF_00054_hkIntegral_eq hz, TINT_DEF_00022_lebesgueMeasure1D.empty]; rfl,
        TINT_DEF_00022_lebesgueSigma1D.empty_mem⟩
    | some q =>
      simp only
      by_cases hq : (q : ℝ) ∈ V
      · rw [dif_pos hq]
        by_cases hmin : ∀ m < n, ∀ q' : ℚ, Encodable.decode (α := ℚ) m = some q' →
            (q' : ℝ) ∉ Set.Ioo (α (q : ℝ)) (β (q : ℝ))
        · rw [if_pos hmin]
          set u := max a (α (q : ℝ))
          set v := min b (β (q : ℝ))
          by_cases huv : u < v
          · have hau : a ≤ u := le_max_left _ _
            have hvb : v ≤ b := min_le_left _ _
            have hset_eq : Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ Set.Icc a b =
                Set.Ioo u v ∪ (Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ ({u, v} : Set ℝ)) := by
              ext x; constructor
              · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
                by_cases hx : x ∈ Set.Ioo u v
                · exact Or.inl hx
                · right; refine ⟨⟨h1, h2⟩, ?_⟩
                  simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
                  rcases hx with hxu | hxv
                  · left; exact le_antisymm hxu (max_le h3 (le_of_lt h1))
                  · right; exact le_antisymm (le_min h4 (le_of_lt h2)) hxv
              · rintro (⟨h1, h2⟩ | ⟨h1, rfl | rfl⟩)
                · exact ⟨⟨lt_of_le_of_lt (le_max_right _ _) h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩,
                    ⟨le_of_lt (lt_of_le_of_lt hau h1), le_of_lt (lt_of_lt_of_le h2 hvb)⟩⟩
                · exact ⟨h1, ⟨hau, le_trans (le_of_lt huv) hvb⟩⟩
                · exact ⟨h1, ⟨le_trans hau (le_of_lt huv), hvb⟩⟩
            have hIoo_mv := lebesgue1D_Ioo_mem_and_vol (le_of_lt huv)
            have hnull_end : TINT_DEF_00022_lebesgueOuter1D
                (Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ ({u, v} : Set ℝ)) = 0 := by
              refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
              have hsu : TINT_DEF_00022_lebesgueOuter1D {u} = 0 := by
                rw [← meas1D_eq_outer]; exact (lebesgue1D_singleton u).2
              have hsv : TINT_DEF_00022_lebesgueOuter1D {v} = 0 := by
                rw [← meas1D_eq_outer]; exact (lebesgue1D_singleton v).2
              calc TINT_DEF_00022_lebesgueOuter1D (Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ {u, v})
                  ≤ TINT_DEF_00022_lebesgueOuter1D {u, v} := TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right
                _ ≤ TINT_DEF_00022_lebesgueOuter1D {u} + TINT_DEF_00022_lebesgueOuter1D {v} := by
                    rw [show ({u, v} : Set ℝ) = {u} ∪ {v} by ext x; simp [or_comm]]; exact lebesgue1D_union_le _ _
                _ = 0 := by rw [hsu, hsv, zero_add]
            have hnull_m := lebesgue1D_mem_of_outer_zero hnull_end
            have hmem_s : (Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ Set.Icc a b) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
              rw [hset_eq]; exact TINT_DEF_00022_lebesgueSigma1D.union_mem hIoo_mv.1 hnull_m.1
            have hvol_s : TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ Set.Icc a b) =
                ofReal (v - u) := by
              have hIoo_o : TINT_DEF_00022_lebesgueOuter1D (Set.Ioo u v) = ofReal (v - u) := by
                rw [← meas1D_eq_outer]; exact hIoo_mv.2
              apply le_antisymm
              · rw [meas1D_eq_outer, hset_eq]
                calc TINT_DEF_00022_lebesgueOuter1D _
                    ≤ TINT_DEF_00022_lebesgueOuter1D (Set.Ioo u v) +
                      TINT_DEF_00022_lebesgueOuter1D (Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ {u, v}) :=
                      lebesgue1D_union_le _ _
                  _ = ofReal (v - u) + 0 := by rw [hIoo_o, hnull_end]
                  _ = ofReal (v - u) := add_zero _
              · rw [meas1D_eq_outer, ← hIoo_o]
                exact TINT_DEF_00022_lebesgueOuter1D.mono (by rw [hset_eq]; exact Set.subset_union_left)
            have hhk_oo := hk_indicator_Ioo hab hau (le_of_lt huv) hvb
            have hae_eq : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
                (fun x => x ∈ Set.Icc a b →
                  TINT_DEF_00024_indicator (Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ Set.Icc a b) x =
                  TINT_DEF_00024_indicator (Set.Ioo u v) x) := by
              rw [ae_iff_outer_zero]
              refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono ?_) (le_of_eq hnull_end))
                (TINT_DEF_00015_NNExtReal.zero_le _)
              intro x hx
              by_contra hnot
              apply hx; intro _
              rw [hset_eq]
              by_cases hxo : x ∈ Set.Ioo u v
              · simp [TINT_DEF_00024_indicator, hxo]
              · simp [TINT_DEF_00024_indicator, hxo, hnot]
            have hinv := TINT_PRO_00064_ae_invariance hab hhk_oo.1 hae_eq
            refine ⟨hinv.1, ?_, hmem_s⟩
            rw [hinv.2, hhk_oo.2, hvol_s, ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt huv))]
            rfl
          · have hsub_null : TINT_DEF_00022_lebesgueOuter1D
                (Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ Set.Icc a b) = 0 := by
              have hsub_u : Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ Set.Icc a b ⊆ {u} := by
                intro x ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
                have hu_le : u ≤ x := max_le h3 (le_of_lt h1)
                have hx_le : x ≤ v := le_min h4 (le_of_lt h2)
                exact le_antisymm (le_trans hx_le (not_lt.mp huv)) hu_le
              have hsu : TINT_DEF_00022_lebesgueOuter1D {u} = 0 := by
                rw [← meas1D_eq_outer]; exact (lebesgue1D_singleton u).2
              exact le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hsub_u) (le_of_eq hsu))
                (TINT_DEF_00015_NNExtReal.zero_le _)
            have hm := lebesgue1D_mem_of_outer_zero hsub_null
            have hae0 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
                (fun x => x ∈ Set.Icc a b →
                  TINT_DEF_00024_indicator (Set.Ioo (α (q : ℝ)) (β (q : ℝ)) ∩ Set.Icc a b) x = 0) := by
              rw [ae_iff_outer_zero]
              refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono ?_) (le_of_eq hsub_null))
                (TINT_DEF_00015_NNExtReal.zero_le _)
              intro x hx; by_contra hnot; apply hx; intro _; simp [TINT_DEF_00024_indicator, hnot]
            have hz := TINT_PRO_00062_zero (le_of_lt hab)
            have hinv := TINT_PRO_00064_ae_invariance hab ⟨0, hz⟩ hae0
            exact ⟨hinv.1, by rw [hinv.2, TINT_DEF_00054_hkIntegral_eq hz, hm.2]; rfl, hm.1⟩
        · rw [if_neg hmin]; simp only [Set.empty_inter]
          have hz := TINT_PRO_00062_zero (le_of_lt hab)
          have he : TINT_DEF_00024_indicator (∅ : Set ℝ) = fun _ => 0 := by ext x; simp [TINT_DEF_00024_indicator]
          rw [he]
          exact ⟨⟨0, hz⟩, by rw [TINT_DEF_00054_hkIntegral_eq hz, TINT_DEF_00022_lebesgueMeasure1D.empty]; rfl,
            TINT_DEF_00022_lebesgueSigma1D.empty_mem⟩
      · rw [dif_neg hq]; simp only [Set.empty_inter]
        have hz := TINT_PRO_00062_zero (le_of_lt hab)
        have he : TINT_DEF_00024_indicator (∅ : Set ℝ) = fun _ => 0 := by ext x; simp [TINT_DEF_00024_indicator]
        rw [he]
        exact ⟨⟨0, hz⟩, by rw [TINT_DEF_00054_hkIntegral_eq hz, TINT_DEF_00022_lebesgueMeasure1D.empty]; rfl,
          TINT_DEF_00022_lebesgueSigma1D.empty_mem⟩
  -- Sumas parciales s_m ↑ indicator (U ∩ [a, b])
  let s : ℕ → ℝ → ℝ := fun m x =>
    ∑ n ∈ Finset.range (m + 1), TINT_DEF_00024_indicator (comp n ∩ Set.Icc a b) x
  let A : ℕ → Set ℝ := fun m => ⋃ n ∈ Finset.range (m + 1), (comp n ∩ Set.Icc a b)
  have hs_hk : ∀ m, TINT_DEF_00054_HKIntegrable a b (s m) ∧
      TINT_DEF_00054_hkIntegral a b (s m) = (TINT_DEF_00022_lebesgueMeasure1D (A m)).toReal := by
    intro m
    induction m with
    | zero =>
      have hs0 : s 0 = TINT_DEF_00024_indicator (comp 0 ∩ Set.Icc a b) := by ext x; simp [s]
      have hA0 : A 0 = comp 0 ∩ Set.Icc a b := by ext x; simp [A]
      rw [hs0, hA0]
      exact ⟨(hcomp_hk 0).1, (hcomp_hk 0).2.1⟩
    | succ m ih =>
      have hs_eq : s (m + 1) = fun x => 1 * s m x + 1 * TINT_DEF_00024_indicator (comp (m + 1) ∩ Set.Icc a b) x := by
        ext x; dsimp only [s]; rw [Finset.sum_range_succ]; ring
      have hlin := TINT_PRO_00062_linearity (α := 1) (β := 1)
        (TINT_DEF_00054_hkIntegral_spec ih.1) (TINT_DEF_00054_hkIntegral_spec (hcomp_hk (m + 1)).1)
      rw [← hs_eq] at hlin
      refine ⟨⟨_, hlin⟩, ?_⟩
      have hdisj : Disjoint (A m) (comp (m + 1) ∩ Set.Icc a b) := by
        rw [Set.disjoint_left]
        rintro x hxA hxC
        simp only [A, Set.mem_iUnion, Finset.mem_range] at hxA
        obtain ⟨n, hn, hxN⟩ := hxA
        exact Set.disjoint_left.mp (hcomp_disj n (m + 1) (by omega)) hxN.1 hxC.1
      have hAm_mem : A m ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
        have : ∀ k, (⋃ n ∈ Finset.range (k + 1), (comp n ∩ Set.Icc a b)) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
          intro k; induction k with
          | zero => simpa using (hcomp_hk 0).2.2
          | succ k ihk =>
            rw [show (⋃ n ∈ Finset.range (k + 2), (comp n ∩ Set.Icc a b)) =
                (⋃ n ∈ Finset.range (k + 1), (comp n ∩ Set.Icc a b)) ∪ (comp (k + 1) ∩ Set.Icc a b) by
              ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
              exact ⟨fun ⟨n, hn, hx⟩ => by
                rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hn) with rfl | hlt
                · exact Or.inr hx
                · exact Or.inl ⟨n, hlt, hx⟩,
                fun h => h.elim (fun ⟨n, hn, hx⟩ => ⟨n, Nat.lt_succ_of_lt hn, hx⟩)
                  (fun hx => ⟨k + 1, Nat.lt_succ_self _, hx⟩)⟩]
            exact TINT_DEF_00022_lebesgueSigma1D.union_mem ihk (hcomp_hk (k + 1)).2.2
        exact this m
      have hA_succ : A (m + 1) = A m ∪ (comp (m + 1) ∩ Set.Icc a b) := by
        ext x; simp only [A, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
        exact ⟨fun ⟨n, hn, hx⟩ => by
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hn) with rfl | hlt
          · exact Or.inr hx
          · exact Or.inl ⟨n, hlt, hx⟩,
          fun h => h.elim (fun ⟨n, hn, hx⟩ => ⟨n, Nat.lt_succ_of_lt hn, hx⟩)
            (fun hx => ⟨m + 1, Nat.lt_succ_self _, hx⟩)⟩
      have hadd := TINT_PRO_00026_union_disjoint TINT_DEF_00022_lebesgueMeasure1D
        hAm_mem (hcomp_hk (m + 1)).2.2 hdisj
      have hfin1 : TINT_DEF_00022_lebesgueMeasure1D (A m) < posInf :=
        lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono (fun x hx => by
          simp only [A, Set.mem_iUnion, Finset.mem_range] at hx
          obtain ⟨_, _, _, hxI⟩ := hx; exact hxI))
          (by rw [← meas1D_eq_outer, (lebesgueMeasure1D_Icc (le_of_lt hab)).2]; exact finite_lt_posInf _ _)
      have hfin2 : TINT_DEF_00022_lebesgueMeasure1D (comp (m + 1) ∩ Set.Icc a b) < posInf :=
        lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right)
          (by rw [← meas1D_eq_outer, (lebesgueMeasure1D_Icc (le_of_lt hab)).2]; exact finite_lt_posInf _ _)
      rw [TINT_DEF_00054_hkIntegral_eq hlin, one_mul, one_mul, ih.2, (hcomp_hk (m + 1)).2.1, hA_succ, hadd]
      cases hμ1 : TINT_DEF_00022_lebesgueMeasure1D (A m) with
      | posInf => rw [hμ1] at hfin1; exact (lt_irrefl _ hfin1).elim
      | finite r₁ hr₁ =>
        cases hμ2 : TINT_DEF_00022_lebesgueMeasure1D (comp (m + 1) ∩ Set.Icc a b) with
        | posInf => rw [hμ2] at hfin2; exact (lt_irrefl _ hfin2).elim
        | finite r₂ hr₂ => rfl
  have hA_mono : Monotone A := fun m₁ m₂ hm x hx => by
    simp only [A, Set.mem_iUnion, Finset.mem_range] at hx ⊢
    obtain ⟨n, hn, hx'⟩ := hx
    exact ⟨n, lt_of_lt_of_le hn (Nat.succ_le_succ hm), hx'⟩
  have hA_union : (⋃ m, A m) = U ∩ Set.Icc a b := by
    rw [← hV_eq, ← hcomp_union]
    ext x; simp only [A, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
    exact ⟨fun ⟨_, n, _, h1, h2⟩ => ⟨⟨n, h1⟩, h2⟩, fun ⟨⟨n, h1⟩, h2⟩ => ⟨n, n, Nat.lt_succ_self n, h1, h2⟩⟩
  have hA_mem : ∀ m, A m ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    intro m; induction m with
    | zero => simpa [A] using (hcomp_hk 0).2.2
    | succ m ih =>
      rw [show A (m + 1) = A m ∪ (comp (m + 1) ∩ Set.Icc a b) by
        ext x; simp only [A, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
        exact ⟨fun ⟨n, hn, hx⟩ => by
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hn) with rfl | hlt
          · exact Or.inr hx
          · exact Or.inl ⟨n, hlt, hx⟩,
          fun h => h.elim (fun ⟨n, hn, hx⟩ => ⟨n, Nat.lt_succ_of_lt hn, hx⟩)
            (fun hx => ⟨m + 1, Nat.lt_succ_self _, hx⟩)⟩]
      exact TINT_DEF_00022_lebesgueSigma1D.union_mem ih (hcomp_hk (m + 1)).2.2
  have hs_lim : ∀ x ∈ Set.Icc a b,
      Tendsto (fun m => s m x) atTop (nhds (TINT_DEF_00024_indicator (U ∩ Set.Icc a b) x)) := by
    intro x hx
    rw [← hV_eq]
    by_cases hxV : x ∈ V
    · rw [← hcomp_union] at hxV
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hxV
      have hev : ∀ m ≥ n₀, s m x = 1 := fun m hm => by
        dsimp only [s]
        have hmem_r : n₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
        rw [Finset.sum_eq_single n₀]
        · simp [TINT_DEF_00024_indicator, hn₀, hx]
        · intro n _ hne
          have hnot : x ∉ comp n := Set.disjoint_left.mp (hcomp_disj n₀ n (Ne.symm hne)) hn₀
          simp [TINT_DEF_00024_indicator, hnot]
        · intro h; exact (h hmem_r).elim
      have hval : TINT_DEF_00024_indicator (V ∩ Set.Icc a b) x = 1 := by
        rw [← hcomp_union]; simp [TINT_DEF_00024_indicator, hxV, hx]
      rw [hval]
      exact tendsto_atTop_of_eventually_const hev
    · have hzero : ∀ m, s m x = 0 := fun m => by
        dsimp only [s]; refine Finset.sum_eq_zero fun n _ => ?_
        have hnot : x ∉ comp n := fun hn => hxV (by rw [← hcomp_union]; exact Set.mem_iUnion.mpr ⟨n, hn⟩)
        simp [TINT_DEF_00024_indicator, hnot]
      simp [TINT_DEF_00024_indicator, hxV, hzero]
  have hsup_μ : TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a b) =
      TINT_PRO_00023_nnSup (Set.range fun m => TINT_DEF_00022_lebesgueMeasure1D (A m)) := by
    rw [← hA_union]
    exact TINT_PRO_00026_continuity_from_below TINT_DEF_00022_lebesgueMeasure1D A hA_mem hA_mono
  have hbdd : BddAbove (Set.range fun m => TINT_DEF_00054_hkIntegral a b (s m)) :=
    ⟨b - a, by
      rintro _ ⟨m, rfl⟩
      dsimp only
      rw [(hs_hk m).2]
      have hle : TINT_DEF_00022_lebesgueMeasure1D (A m) ≤ ofReal (b - a) := by
        rw [← (lebesgueMeasure1D_Icc (le_of_lt hab)).2]
        exact TINT_DEF_00022_lebesgueOuter1D.mono (fun x hx => by
          simp only [A, Set.mem_iUnion, Finset.mem_range] at hx
          obtain ⟨_, _, _, hxI⟩ := hx; exact hxI)
      cases hμ : TINT_DEF_00022_lebesgueMeasure1D (A m) with
      | posInf => rw [hμ] at hle; exact (not_le_of_gt (finite_lt_posInf _ _) hle).elim
      | finite r hr =>
        rw [hμ, ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt hab))] at hle
        exact hle⟩
  have hmct := TINT_THM_00073_hk_monotone_convergence_inc hab
    (fun m => (hs_hk m).1)
    (fun m => ae_iff_outer_zero.mpr (by
      have he : { x : ℝ | ¬ (x ∈ Set.Icc a b → s m x ≤ s (m + 1) x) } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        intro _; dsimp only [s]
        have hstep : ∑ n ∈ Finset.range (m + 1 + 1), TINT_DEF_00024_indicator (comp n ∩ Set.Icc a b) x =
            (∑ n ∈ Finset.range (m + 1), TINT_DEF_00024_indicator (comp n ∩ Set.Icc a b) x) +
            TINT_DEF_00024_indicator (comp (m + 1) ∩ Set.Icc a b) x := Finset.sum_range_succ _ _
        rw [hstep]
        exact le_add_of_nonneg_right (indicator_nonneg _ _)
      rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
    (ae_iff_outer_zero.mpr (by
      have he : { x : ℝ | ¬ (x ∈ Set.Icc a b → Tendsto (fun m => s m x) atTop
          (nhds (TINT_DEF_00024_indicator (U ∩ Set.Icc a b) x))) } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact hs_lim x
      rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
    hbdd
  refine ⟨hmct.1, ?_⟩
  rw [hmct.2.1]
  have hU_fin : TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a b) ≤ ofReal (b - a) := by
    rw [← (lebesgueMeasure1D_Icc (le_of_lt hab)).2]
    exact TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right
  have hval_eq : sSup (Set.range fun m => TINT_DEF_00054_hkIntegral a b (s m)) =
      (TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a b)).toReal := by
    have hr : (Set.range fun m => TINT_DEF_00054_hkIntegral a b (s m)) =
        Set.range fun m => (TINT_DEF_00022_lebesgueMeasure1D (A m)).toReal := by
      ext y; constructor
      · rintro ⟨m, rfl⟩; exact ⟨m, ((hs_hk m).2).symm⟩
      · rintro ⟨m, rfl⟩; exact ⟨m, (hs_hk m).2⟩
    have hbdd_r : BddAbove (Set.range fun m => (TINT_DEF_00022_lebesgueMeasure1D (A m)).toReal) := by
      rwa [← hr]
    rw [hr]
    cases hμU : TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a b) with
    | posInf => rw [hμU] at hU_fin; exact (not_le_of_gt (finite_lt_posInf _ _) hU_fin).elim
    | finite R hR =>
      have hsup_eq : TINT_PRO_00023_nnSup (Set.range fun m => TINT_DEF_00022_lebesgueMeasure1D (A m)) =
          finite R hR := by rw [← hsup_μ, hμU]
      apply le_antisymm
      · refine csSup_le ⟨(TINT_DEF_00022_lebesgueMeasure1D (A 0)).toReal, 0, rfl⟩ ?_
        rintro _ ⟨m, rfl⟩
        have hle : TINT_DEF_00022_lebesgueMeasure1D (A m) ≤ finite R hR := by
          rw [← hsup_eq]; exact le_nnSup ⟨m, rfl⟩
        cases hμm : TINT_DEF_00022_lebesgueMeasure1D (A m) with
        | posInf => rw [hμm] at hle; exact (not_le_of_gt (finite_lt_posInf _ _) hle).elim
        | finite r hr =>
          dsimp only; rw [hμm] at hle ⊢
          exact hle
      · by_contra hlt; push Not at hlt
        set S := sSup (Set.range fun m => (TINT_DEF_00022_lebesgueMeasure1D (A m)).toReal)
        have hSnn : 0 ≤ S := le_trans (TINT_DEF_00015_NNExtReal.toReal_nonneg _) (le_csSup hbdd_r ⟨0, rfl⟩)
        have hle_S : TINT_PRO_00023_nnSup (Set.range fun m => TINT_DEF_00022_lebesgueMeasure1D (A m)) ≤
            finite S hSnn := by
          refine nnSup_le ?_
          rintro _ ⟨m, rfl⟩
          have hle_m : TINT_DEF_00022_lebesgueMeasure1D (A m) ≤ finite R hR := by
            rw [← hsup_eq]; exact le_nnSup ⟨m, rfl⟩
          cases hμm : TINT_DEF_00022_lebesgueMeasure1D (A m) with
          | posInf => rw [hμm] at hle_m; exact (not_le_of_gt (finite_lt_posInf _ _) hle_m).elim
          | finite r hr =>
            have hrS : r ≤ S := by
              have := le_csSup hbdd_r ⟨m, rfl⟩
              simpa [hμm] using this
            dsimp only; rw [hμm]
            exact hrS
        rw [hsup_eq] at hle_S
        have hRS : R ≤ S := hle_S
        have hSR : S < R := hlt
        linarith
  exact hval_eq

/-- Paso 3: indicatriz de un conjunto `G = ⋂ k, U k` con cada `U k` abierto. -/
private lemma hk_indicator_gDelta {a b : ℝ} (hab : a < b) {U : ℕ → Set ℝ}
    (hU : ∀ k, IsOpen (U k)) :
    let G := (⋂ k, U k) ∩ Set.Icc a b
    TINT_DEF_00054_HKIntegrable a b (TINT_DEF_00024_indicator G) ∧
    TINT_DEF_00054_hkIntegral a b (TINT_DEF_00024_indicator G) =
      (TINT_DEF_00022_lebesgueMeasure1D G).toReal := by
  intro G
  let W : ℕ → Set ℝ := fun m => ⋂ k ∈ Finset.range (m + 1), U k
  have hW_open : ∀ m, IsOpen (W m) := fun m => isOpen_biInter_finset (fun k _ => hU k)
  have hW_anti : Antitone (fun m => W m ∩ Set.Icc a b) := fun m₁ m₂ hm x ⟨hxW, hxI⟩ =>
    ⟨Set.mem_iInter₂.mpr fun k hk => Set.mem_iInter₂.mp hxW k (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hm))), hxI⟩
  have hW_inter : (⋂ m, W m ∩ Set.Icc a b) = G := by
    ext x; simp only [G, W, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
    exact ⟨fun hx => ⟨fun k => (hx k).1 k (Nat.lt_succ_self k), (hx 0).2⟩,
      fun ⟨hU', hI⟩ m => ⟨fun k _ => hU' k, hI⟩⟩
  have hW_hk : ∀ m, TINT_DEF_00054_HKIntegrable a b (TINT_DEF_00024_indicator (W m ∩ Set.Icc a b)) ∧
      TINT_DEF_00054_hkIntegral a b (TINT_DEF_00024_indicator (W m ∩ Set.Icc a b)) =
        (TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b)).toReal :=
    fun m => hk_indicator_open hab (hW_open m)
  have hW_mem : ∀ m, W m ∩ Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun m =>
    TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_open_mem (hW_open m)) (lebesgueMeasure1D_Icc (le_of_lt hab)).1
  have hW0_fin : TINT_DEF_00022_lebesgueMeasure1D (W 0 ∩ Set.Icc a b) < posInf :=
    lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right)
      (by rw [← meas1D_eq_outer, (lebesgueMeasure1D_Icc (le_of_lt hab)).2]; exact finite_lt_posInf _ _)
  have hinf_μ : TINT_DEF_00022_lebesgueMeasure1D G =
      TINT_PRO_00023_nnInf (Set.range fun m => TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b)) := by
    rw [← hW_inter]
    exact TINT_PRO_00026_continuity_from_above TINT_DEF_00022_lebesgueMeasure1D
      (fun m => W m ∩ Set.Icc a b) hW_mem hW_anti hW0_fin
  have hdec := TINT_THM_00073_hk_monotone_convergence_dec hab
    (fun m => (hW_hk m).1)
    (fun m => ae_iff_outer_zero.mpr (by
      have he : { x : ℝ | ¬ (x ∈ Set.Icc a b →
          TINT_DEF_00024_indicator (W (m + 1) ∩ Set.Icc a b) x ≤
          TINT_DEF_00024_indicator (W m ∩ Set.Icc a b) x) } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        intro _; unfold TINT_DEF_00024_indicator
        by_cases h1 : x ∈ W (m + 1) ∩ Set.Icc a b
        · rw [if_pos h1, if_pos (hW_anti (Nat.le_succ m) h1)]
        · rw [if_neg h1]; split_ifs <;> norm_num
      rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
    (ae_iff_outer_zero.mpr (by
      have he : { x : ℝ | ¬ (x ∈ Set.Icc a b →
          Tendsto (fun m => TINT_DEF_00024_indicator (W m ∩ Set.Icc a b) x) atTop
            (nhds (TINT_DEF_00024_indicator G x))) } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        intro _
        by_cases hxG : x ∈ G
        · have hall : ∀ m, TINT_DEF_00024_indicator (W m ∩ Set.Icc a b) x = 1 := fun m => by
            have hm : x ∈ W m ∩ Set.Icc a b := (Set.mem_iInter.mp (hW_inter.symm ▸ hxG)) m
            simp [TINT_DEF_00024_indicator, hm]
          rw [show TINT_DEF_00024_indicator G x = 1 from if_pos hxG]
          simp_rw [hall]; exact tendsto_const_nhds
        · have : ∃ m₀, x ∉ W m₀ ∩ Set.Icc a b := by
            by_contra hall; push Not at hall
            exact hxG (hW_inter ▸ Set.mem_iInter.mpr hall)
          obtain ⟨m₀, hm₀⟩ := this
          have hev : ∀ m ≥ m₀, TINT_DEF_00024_indicator (W m ∩ Set.Icc a b) x = 0 := fun m hm => by
            have hnot : x ∉ W m ∩ Set.Icc a b := fun h => hm₀ (hW_anti hm h)
            exact if_neg hnot
          rw [show TINT_DEF_00024_indicator G x = 0 from if_neg hxG]
          exact tendsto_atTop_of_eventually_const hev
      rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
    ⟨0, by rintro _ ⟨m, rfl⟩; dsimp only; rw [(hW_hk m).2]; exact TINT_DEF_00015_NNExtReal.toReal_nonneg _⟩
  refine ⟨hdec.1, ?_⟩
  rw [hdec.2.1]
  have hr : (Set.range fun m => TINT_DEF_00054_hkIntegral a b (TINT_DEF_00024_indicator (W m ∩ Set.Icc a b))) =
      Set.range fun m => (TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b)).toReal := by
    ext y; exact ⟨fun ⟨m, hm⟩ => ⟨m, ((hW_hk m).2).symm.trans hm⟩, fun ⟨m, hm⟩ => ⟨m, (hW_hk m).2.trans hm⟩⟩
  rw [hr]
  have hG_fin : TINT_DEF_00022_lebesgueMeasure1D G ≤ ofReal (b - a) := by
    rw [← (lebesgueMeasure1D_Icc (le_of_lt hab)).2]
    exact TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right
  have hbdd_inf : BddBelow (Set.range fun m => (TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b)).toReal) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact TINT_DEF_00015_NNExtReal.toReal_nonneg _⟩
  cases hμG : TINT_DEF_00022_lebesgueMeasure1D G with
  | posInf => rw [hμG] at hG_fin; exact (not_le_of_gt (finite_lt_posInf _ _) hG_fin).elim
  | finite R hR =>
    have hinf_eq : TINT_PRO_00023_nnInf (Set.range fun m => TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b)) =
        finite R hR := by rw [← hinf_μ, hμG]
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      set S := sInf (Set.range fun m => (TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b)).toReal)
      have hSnn : 0 ≤ S := le_csInf ⟨_, 0, rfl⟩ (by
        rintro _ ⟨m, rfl⟩; exact TINT_DEF_00015_NNExtReal.toReal_nonneg _)
      have hge_S : finite S hSnn ≤
          TINT_PRO_00023_nnInf (Set.range fun m => TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b)) := by
        refine le_nnInf ?_
        rintro _ ⟨m, rfl⟩
        have hfin_m : TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b) < posInf :=
          lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono (hW_anti (Nat.zero_le m))) hW0_fin
        cases hμm : TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b) with
        | posInf => rw [hμm] at hfin_m; exact (lt_irrefl _ hfin_m).elim
        | finite r hr =>
          have hle_r : S ≤ r := by
            have := csInf_le hbdd_inf ⟨m, rfl⟩
            simpa [hμm] using this
          dsimp only; rw [hμm]; exact hle_r
      rw [hinf_eq] at hge_S
      have hSR : S ≤ R := hge_S
      have hRS : R < S := hgt
      linarith
    · refine le_csInf ⟨_, 0, rfl⟩ ?_
      rintro _ ⟨m, rfl⟩
      have hle : finite R hR ≤ TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b) := by
        rw [← hinf_eq]; exact nnInf_le ⟨m, rfl⟩
      have hfin_m : TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b) < posInf :=
        lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono (hW_anti (Nat.zero_le m))) hW0_fin
      cases hμm : TINT_DEF_00022_lebesgueMeasure1D (W m ∩ Set.Icc a b) with
      | posInf => rw [hμm] at hfin_m; exact (lt_irrefl _ hfin_m).elim
      | finite r hr => dsimp only; rw [hμm] at hle ⊢; exact hle

/-- Paso 4: indicatriz de cualquier `E ∈ lebesgueSigma1D.sets` con `E ⊆ [a, b]`
(usando `lebesgue1D_open_cover_of_finite`). -/
private lemma hk_indicator_measurable {a b : ℝ} (hab : a < b) {E : Set ℝ}
    (hE : E ∈ TINT_DEF_00022_lebesgueSigma1D.sets) (hsub : E ⊆ Set.Icc a b) :
    TINT_DEF_00054_HKIntegrable a b (TINT_DEF_00024_indicator E) ∧
    TINT_DEF_00054_hkIntegral a b (TINT_DEF_00024_indicator E) =
      (TINT_DEF_00022_lebesgueMeasure1D E).toReal := by
  have hE_fin : TINT_DEF_00022_lebesgueOuter1D E < posInf :=
    lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono hsub)
      (by rw [← meas1D_eq_outer, (lebesgueMeasure1D_Icc (le_of_lt hab)).2]; exact finite_lt_posInf _ _)
  have hcover : ∀ n : ℕ, ∃ U : Set ℝ, IsOpen U ∧ E ⊆ U ∧
      TINT_DEF_00022_lebesgueMeasure1D U < TINT_DEF_00022_lebesgueOuter1D E + ofReal (1 / ((n : ℝ) + 1)) :=
    fun n => lebesgue1D_open_cover_of_finite (by positivity) hE_fin
  let U : ℕ → Set ℝ := fun n => (hcover n).choose
  have hU_open : ∀ n, IsOpen (U n) := fun n => (hcover n).choose_spec.1
  have hE_sub_U : ∀ n, E ⊆ U n := fun n => (hcover n).choose_spec.2.1
  have hU_lt : ∀ n, TINT_DEF_00022_lebesgueMeasure1D (U n) <
      TINT_DEF_00022_lebesgueOuter1D E + ofReal (1 / ((n : ℝ) + 1)) := fun n => (hcover n).choose_spec.2.2
  let G : Set ℝ := (⋂ n, U n) ∩ Set.Icc a b
  have hE_sub_G : E ⊆ G := fun x hx => ⟨Set.mem_iInter.mpr fun n => hE_sub_U n hx, hsub hx⟩
  have hG_mem : G ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    TINT_DEF_00022_lebesgueSigma1D.inter_mem
      (TINT_DEF_00022_lebesgueSigma1D.iInter_mem U (fun n => lebesgue1D_open_mem (hU_open n)))
      (lebesgueMeasure1D_Icc (le_of_lt hab)).1
  have hGE_zero : TINT_DEF_00022_lebesgueMeasure1D (G \ E) = 0 := by
    have hEq_G : TINT_DEF_00022_lebesgueMeasure1D G = TINT_DEF_00022_lebesgueMeasure1D E := by
      apply le_antisymm
      · cases hμE : TINT_DEF_00022_lebesgueOuter1D E with
        | posInf => rw [hμE] at hE_fin; exact (lt_irrefl _ hE_fin).elim
        | finite r hr =>
          have hG_le : ∀ n : ℕ, TINT_DEF_00022_lebesgueMeasure1D G ≤ ofReal (r + 1 / ((n : ℝ) + 1)) := by
            intro n
            have h1 := TINT_DEF_00022_lebesgueOuter1D.mono (show G ⊆ U n from fun x hx => Set.mem_iInter.mp hx.1 n)
            have h2 := le_of_lt (hU_lt n)
            rw [hμE, ← ofReal_of_nonneg hr, ofReal_add_nn_eq hr (by positivity)] at h2
            exact le_trans h1 h2
          cases hμG : TINT_DEF_00022_lebesgueMeasure1D G with
          | posInf =>
            have := hG_le 0; rw [hμG] at this
            exact (not_le_of_gt (finite_lt_posInf _ _) this).elim
          | finite s hs =>
            have hsr : s ≤ r := by
              by_contra hlt; push Not at hlt
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
              have hle := hG_le n
              rw [hμG, ofReal_of_nonneg (by positivity)] at hle
              have hsr' : s ≤ r + 1 / ((n : ℝ) + 1) := hle
              linarith
            have hsr_nn : finite s hs ≤ finite r hr := hsr
            rw [meas1D_eq_outer, hμE]; exact hsr_nn
      · exact TINT_DEF_00022_lebesgueOuter1D.mono hE_sub_G
    have hE_fin_m : TINT_DEF_00022_lebesgueMeasure1D E < posInf := hE_fin
    have hEq_G' : TINT_DEF_00022_lebesgueMeasure1D G = TINT_DEF_00022_lebesgueMeasure1D E := hEq_G
    have hsum : TINT_DEF_00022_lebesgueMeasure1D E + TINT_DEF_00022_lebesgueMeasure1D (G \ E) =
        TINT_DEF_00022_lebesgueMeasure1D E + 0 := by
      have hu_eq := TINT_PRO_00026_union_disjoint TINT_DEF_00022_lebesgueMeasure1D (A := E) (B := G \ E) hE
        (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hG_mem hE) disjoint_sdiff_self_right
      rw [Set.union_sdiff_cancel hE_sub_G, hEq_G'] at hu_eq
      rw [← hu_eq, add_zero]
    cases hμE : TINT_DEF_00022_lebesgueMeasure1D E with
    | posInf => rw [hμE] at hE_fin_m; exact (lt_irrefl _ hE_fin_m).elim
    | finite r hr =>
      rw [hμE] at hsum
      cases hμD : TINT_DEF_00022_lebesgueMeasure1D (G \ E) with
      | posInf =>
        rw [hμD] at hsum
        exact nomatch hsum
      | finite d hd =>
        rw [hμD] at hsum
        have hdr : r + d = r + 0 := congrArg TINT_DEF_00015_NNExtReal.toReal hsum
        have hd0 : d = 0 := by linarith
        exact ext_finite hd0
  have hG_hk := hk_indicator_gDelta hab hU_open
  have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → TINT_DEF_00024_indicator E x = TINT_DEF_00024_indicator G x) := by
    rw [ae_iff_outer_zero]
    refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono ?_) (le_of_eq hGE_zero))
      (TINT_DEF_00015_NNExtReal.zero_le _)
    intro x hx; by_contra hnot; apply hx; intro _
    by_cases hxE : x ∈ E
    · simp [TINT_DEF_00024_indicator, hxE, hE_sub_G hxE]
    · have hxG : x ∉ G := fun h => hnot ⟨h, hxE⟩
      simp [TINT_DEF_00024_indicator, hxE, hxG]
  have hinv := TINT_PRO_00064_ae_invariance hab hG_hk.1 hae
  have hμ_eq : TINT_DEF_00022_lebesgueMeasure1D G = TINT_DEF_00022_lebesgueMeasure1D E := by
    have hG_union : G = E ∪ (G \ E) := (Set.union_sdiff_cancel hE_sub_G).symm
    rw [hG_union, TINT_PRO_00026_union_disjoint TINT_DEF_00022_lebesgueMeasure1D hE
      (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hG_mem hE) disjoint_sdiff_self_right, hGE_zero, add_zero]
  exact ⟨hinv.1, by rw [hinv.2, hG_hk.2, hμ_eq]⟩

/-- Paso 5a: toda función simple medible no negativa cumple `s ∈ ℋ𝒦([a, b])` con igualdad de integral. -/
private lemma hk_simple_nn {a b : ℝ} (hab : a < b)
    (s : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D) :
    TINT_DEF_00054_HKIntegrable a b s.toFun ∧
    TINT_DEF_00054_hkIntegral a b s.toFun =
      (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) s.toNNFun).toReal := by
  classical
  have hIcc_m := (lebesgueMeasure1D_Icc (le_of_lt hab)).1
  have hlin_sum : ∀ (S : Finset ℝ),
      TINT_DEF_00054_HKIntegrable a b
        (fun x => ∑ c ∈ S, c * TINT_DEF_00024_indicator (s.fiber c ∩ Set.Icc a b) x) ∧
      TINT_DEF_00054_hkIntegral a b
        (fun x => ∑ c ∈ S, c * TINT_DEF_00024_indicator (s.fiber c ∩ Set.Icc a b) x) =
        ∑ c ∈ S, c * (TINT_DEF_00022_lebesgueMeasure1D (s.fiber c ∩ Set.Icc a b)).toReal := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz := TINT_PRO_00062_zero (le_of_lt hab)
      exact ⟨⟨0, hz⟩, TINT_DEF_00054_hkIntegral_eq hz⟩
    | @insert c T hc ih =>
      have hfm : s.fiber c ∩ Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        TINT_DEF_00022_lebesgueSigma1D.inter_mem (s.fiber_measurable c) hIcc_m
      have hterm := hk_indicator_measurable hab hfm Set.inter_subset_right
      have hsc := TINT_PRO_00062_linearity (α := c) (β := 0)
        (TINT_DEF_00054_hkIntegral_spec hterm.1) (TINT_PRO_00062_zero (le_of_lt hab))
      have hadd := TINT_PRO_00062_linearity (α := 1) (β := 1) hsc (TINT_DEF_00054_hkIntegral_spec ih.1)
      have hf_eq : (fun x => 1 * (c * TINT_DEF_00024_indicator (s.fiber c ∩ Set.Icc a b) x + 0 * 0) +
          1 * ∑ d ∈ T, d * TINT_DEF_00024_indicator (s.fiber d ∩ Set.Icc a b) x) =
          fun x => ∑ d ∈ insert c T, d * TINT_DEF_00024_indicator (s.fiber d ∩ Set.Icc a b) x := by
        ext x; rw [Finset.sum_insert hc]; ring
      rw [hf_eq] at hadd
      refine ⟨⟨_, hadd⟩, ?_⟩
      rw [TINT_DEF_00054_hkIntegral_eq hadd, Finset.sum_insert hc, hterm.2, ih.2]; ring
  have hs_eq : ∀ x ∈ Set.Icc a b,
      s.toFun x = ∑ c ∈ s.canonicalValues, c * TINT_DEF_00024_indicator (s.fiber c ∩ Set.Icc a b) x := by
    intro x hx
    have hcan := s.canonical_repr x
    rw [hcan]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [TINT_DEF_00024_indicator, hx]
  have hS := hlin_sum s.canonicalValues
  have hinv := TINT_PRO_00064_ae_invariance hab hS.1 (g := s.toFun)
    (ae_iff_outer_zero.mpr (by
      have he : { x : ℝ | ¬ (x ∈ Set.Icc a b →
          s.toFun x = ∑ c ∈ s.canonicalValues, c * TINT_DEF_00024_indicator (s.fiber c ∩ Set.Icc a b) x) } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact hs_eq x
      rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
  refine ⟨hinv.1, ?_⟩
  rw [hinv.2, hS.2]
  -- Relacionar con TINT_DEF_00026_nnIntegralOn vía simpleIntegralOn
  have hnn_eq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) s.toNNFun =
      ∑ c ∈ s.canonicalValues, ofReal c * TINT_DEF_00022_lebesgueMeasure1D (s.fiber c ∩ Set.Icc a b) := by
    have hfun : (fun x => s.toNNFun x * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) = (s.restrict hIcc_m).toNNFun := by
      ext x; unfold TINT_DEF_00024_nnIndicator
      by_cases hx : x ∈ Set.Icc a b
      · rw [if_pos hx, mul_one]; exact ext_finite (by dsimp [TINT_DEF_00024_SimpleNNFun.restrict, TINT_DEF_00024_indicator]; simp [hx])
      · rw [if_neg hx, mul_zero]; exact ext_finite (by dsimp [TINT_DEF_00024_SimpleNNFun.restrict, TINT_DEF_00024_indicator]; simp [hx])
    unfold TINT_DEF_00026_nnIntegralOn
    rw [hfun, TINT_PRO_00032_consistent_simple]
    exact TINT_PRO_00031_simpleIntegralOn_eq TINT_DEF_00022_lebesgueMeasure1D hIcc_m s
  rw [hnn_eq]
  have hsum_toReal : ∀ (S : Finset ℝ),
      (∀ c ∈ S, 0 ≤ c) →
      (∑ c ∈ S, ofReal c * TINT_DEF_00022_lebesgueMeasure1D (s.fiber c ∩ Set.Icc a b)).toReal =
      ∑ c ∈ S, c * (TINT_DEF_00022_lebesgueMeasure1D (s.fiber c ∩ Set.Icc a b)).toReal := by
    intro S hSnn
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert c T hc ih =>
      have hc_nn : 0 ≤ c := hSnn c (Finset.mem_insert_self _ _)
      have hfin_c : TINT_DEF_00022_lebesgueMeasure1D (s.fiber c ∩ Set.Icc a b) < posInf :=
        lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right)
          (by rw [← meas1D_eq_outer, (lebesgueMeasure1D_Icc (le_of_lt hab)).2]; exact finite_lt_posInf _ _)
      have hfin_T : ∑ d ∈ T, ofReal d * TINT_DEF_00022_lebesgueMeasure1D (s.fiber d ∩ Set.Icc a b) < posInf := by
        have hsub_ih : ∀ (R : Finset ℝ), (∀ d ∈ R, 0 ≤ d) →
            ∑ d ∈ R, ofReal d * TINT_DEF_00022_lebesgueMeasure1D (s.fiber d ∩ Set.Icc a b) < posInf := by
          intro R hRnn; induction R using Finset.induction_on with
          | empty => exact finite_lt_posInf 0 le_rfl
          | @insert d R' hd ihR =>
            rw [Finset.sum_insert hd]
            have hfd : TINT_DEF_00022_lebesgueMeasure1D (s.fiber d ∩ Set.Icc a b) < posInf :=
              lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right)
                (by rw [← meas1D_eq_outer, (lebesgueMeasure1D_Icc (le_of_lt hab)).2]; exact finite_lt_posInf _ _)
            have hR' := ihR (fun e he => hRnn e (Finset.mem_insert_of_mem he))
            cases hμd : TINT_DEF_00022_lebesgueMeasure1D (s.fiber d ∩ Set.Icc a b) with
            | posInf => rw [hμd] at hfd; exact (lt_irrefl _ hfd).elim
            | finite r hr =>
              cases hS' : ∑ e ∈ R', ofReal e * TINT_DEF_00022_lebesgueMeasure1D (s.fiber e ∩ Set.Icc a b) with
              | posInf => rw [hS'] at hR'; exact (lt_irrefl _ hR').elim
              | finite q hq =>
                rw [ofReal_of_nonneg (hRnn d (Finset.mem_insert_self _ _))]
                exact finite_lt_posInf _ _
        exact hsub_ih T (fun d hd => hSnn d (Finset.mem_insert_of_mem hd))
      rw [Finset.sum_insert hc, Finset.sum_insert hc, ← ih (fun d hd => hSnn d (Finset.mem_insert_of_mem hd))]
      cases hμc : TINT_DEF_00022_lebesgueMeasure1D (s.fiber c ∩ Set.Icc a b) with
      | posInf => rw [hμc] at hfin_c; exact (lt_irrefl _ hfin_c).elim
      | finite r hr =>
        cases hST : ∑ d ∈ T, ofReal d * TINT_DEF_00022_lebesgueMeasure1D (s.fiber d ∩ Set.Icc a b) with
        | posInf => rw [hST] at hfin_T; exact (lt_irrefl _ hfin_T).elim
        | finite q hq =>
          rw [ofReal_of_nonneg hc_nn]; rfl
  exact (hsum_toReal s.canonicalValues (fun c hc => s.mem_canonicalValues_nonneg hc)).symm

/-- Paso 5b: toda función no negativa `g : ℝ → ℝ` Lebesgue-integrable en `[a, b]` pertenece a `ℋ𝒦([a, b])`
con `ℋ𝒦∫_a^b g = (nnIntegralOn [a, b] (ofReal ∘ g)).toReal`. -/
private lemma hk_nonneg_L1 {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hm : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fun x => ofReal (g x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x))
    (hfin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => ofReal (g x)) < posInf) :
    TINT_DEF_00054_HKIntegrable a b g ∧
    TINT_DEF_00054_hkIntegral a b g =
      (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => ofReal (g x))).toReal := by
  let gn : ℝ → TINT_DEF_00015_NNExtReal := fun x => ofReal (g x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x
  let s := TINT_THM_00028_dyadicApprox gn hm
  have hsapp := TINT_THM_00028_simple_approximation gn hm
  have hs_hk : ∀ k, TINT_DEF_00054_HKIntegrable a b (s k).toFun ∧
      TINT_DEF_00054_hkIntegral a b (s k).toFun =
        (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (s k).toNNFun).toReal :=
    fun k => hk_simple_nn hab (s k)
  have hI_val : ∀ k, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (s k).toNNFun =
      TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun := by
    intro k; unfold TINT_DEF_00026_nnIntegralOn
    congr 1; ext x
    by_cases hx : x ∈ Set.Icc a b
    · simp [TINT_DEF_00024_nnIndicator, hx]
    · have h0 : (s k).toNNFun x ≤ 0 := by
        have hle := hsapp.2.2.1 k x
        have hgn0 : gn x = 0 := by
          dsimp only [gn]; unfold TINT_DEF_00024_nnIndicator; rw [if_neg hx]; simp
        rwa [hgn0] at hle
      have heq0 : (s k).toNNFun x = 0 := le_antisymm h0 (TINT_DEF_00015_NNExtReal.zero_le _)
      simp [heq0, TINT_DEF_00024_nnIndicator, hx]
  have hbl := TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D
    (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) (fun k x => hsapp.2.1 k x)
  have hsup_gn : nnSeqSup (fun k => (s k).toNNFun) = gn := funext fun x => hsapp.2.2.2.1 x
  rw [hsup_gn] at hbl
  set I := TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => ofReal (g x))
  have hI_eq : I = TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun) := hbl.2
  cases hIv : I with
  | posInf => rw [hIv] at hfin; exact (lt_irrefl _ hfin).elim
  | finite R hR =>
    have hbdd : BddAbove (Set.range fun k => TINT_DEF_00054_hkIntegral a b (s k).toFun) :=
      ⟨R, by
        rintro _ ⟨k, rfl⟩
        dsimp only; rw [(hs_hk k).2, hI_val k]
        have hle : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun ≤ finite R hR := by
          rw [← hIv, hI_eq]; exact le_nnSup ⟨k, rfl⟩
        cases hμk : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun with
        | posInf => rw [hμk] at hle; exact (not_le_of_gt (finite_lt_posInf _ _) hle).elim
        | finite r hr => rw [hμk] at hle; exact hle⟩
    have hmct := TINT_THM_00073_hk_monotone_convergence_inc hab
      (fun k => (hs_hk k).1)
      (fun k => ae_iff_outer_zero.mpr (by
        have he : { x : ℝ | ¬ (x ∈ Set.Icc a b → (s k).toFun x ≤ (s (k + 1)).toFun x) } = ∅ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact fun _ => hsapp.2.1 k x
        rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
      (ae_iff_outer_zero.mpr (by
        have he : { x : ℝ | ¬ (x ∈ Set.Icc a b → Tendsto (fun k => (s k).toFun x) atTop (nhds (g x))) } = ∅ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
          intro hx
          exact hsapp.2.2.2.2.1 x (g x) (hnn x hx) (by
            dsimp only [gn]; unfold TINT_DEF_00024_nnIndicator
            rw [if_pos hx, mul_one, ofReal_of_nonneg (hnn x hx)])
        rw [he]; exact TINT_DEF_00022_lebesgueOuter1D.empty))
      hbdd
    refine ⟨hmct.1, ?_⟩
    rw [hmct.2.1]
    change sSup (Set.range fun k => TINT_DEF_00054_hkIntegral a b (s k).toFun) = R
    apply le_antisymm
    · refine csSup_le ⟨TINT_DEF_00054_hkIntegral a b (s 0).toFun, 0, rfl⟩ ?_
      rintro _ ⟨k, rfl⟩
      dsimp only; rw [(hs_hk k).2, hI_val k]
      have hle : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun ≤ finite R hR := by
        rw [← hIv, hI_eq]; exact le_nnSup ⟨k, rfl⟩
      cases hμk : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun with
      | posInf => rw [hμk] at hle; exact (not_le_of_gt (finite_lt_posInf _ _) hle).elim
      | finite r hr => rw [hμk] at hle; exact hle
    · by_contra hlt; push Not at hlt
      set S := sSup (Set.range fun k => TINT_DEF_00054_hkIntegral a b (s k).toFun)
      have hSnn : 0 ≤ S := le_trans (by
        have : 0 ≤ TINT_DEF_00054_hkIntegral a b (s 0).toFun := by
          rw [(hs_hk 0).2]; exact TINT_DEF_00015_NNExtReal.toReal_nonneg _
        exact this) (le_csSup hbdd ⟨0, rfl⟩)
      have hle_S : I ≤ finite S hSnn := by
        rw [hI_eq]; refine nnSup_le ?_
        rintro _ ⟨k, rfl⟩
        have hle_k : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun ≤ finite R hR := by
          rw [← hIv, hI_eq]; exact le_nnSup ⟨k, rfl⟩
        cases hμk : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun with
        | posInf => rw [hμk] at hle_k; exact (not_le_of_gt (finite_lt_posInf _ _) hle_k).elim
        | finite r hr =>
          have hle_r : r ≤ S := by
            have := le_csSup hbdd ⟨k, rfl⟩
            dsimp only at this
            rwa [(hs_hk k).2, hI_val k, hμk] at this
          dsimp only; rw [hμk]
          exact hle_r
      rw [hIv] at hle_S
      have hRS : R ≤ S := hle_S
      have hSR : S < R := hlt
      linarith

/-- `TINT-THM-00075` Parte (1) (`choice-use: AC_omega`): toda función real `f ∈ ℒ¹([a, b], λ₁)`
pertenece a `ℋ𝒦([a, b])` con igualdad exacta de integrales. -/
theorem TINT_THM_00075_lebesgue_subset_hk {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x))) :
    TINT_DEF_00054_HKIntegrable a b f ∧
    TINT_DEF_00054_hkIntegral a b f =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun f) := by
  have hm_pos : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => ofReal (max (f x) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) := by
    have heq : (fun x => ofReal (max (f x) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) =
        fun x => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) := by
      ext x; rw [extPosPart_mulIndicator, ofRealFun, extPosPart_finite]
    rw [heq]; exact (TINT_PRO_00030_algebra _ hf.1 hf.1).2.2.2.2.1
  have hm_neg : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => ofReal (max (-f x) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) := by
    have heq : (fun x => ofReal (max (-f x) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) =
        fun x => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) := by
      ext x; rw [extNegPart_eq_posPart_neg]
      unfold TINT_DEF_00024_nnIndicator extIndicator TINT_DEF_00024_indicator
      by_cases hx : x ∈ Set.Icc a b
      · rw [if_pos hx, if_pos hx, ofRealFun, mulMeasure_finite, mul_one, mul_one,
          show -TINT_DEF_00015_ExtReal.finite (f x) = .finite (-f x) from rfl,
          extPosPart_finite, ofReal_of_nonneg (le_max_right _ _)]
      · rw [if_neg hx, if_neg hx, ofRealFun, mulMeasure_finite, mul_zero, mul_zero,
          show -TINT_DEF_00015_ExtReal.finite 0 = .finite 0 from by
            change TINT_DEF_00015_ExtReal.neg (.finite 0) = .finite 0; simp [TINT_DEF_00015_ExtReal.neg],
          extPosPart_finite]; exact ext_finite (by simp)
    rw [heq]; exact (TINT_PRO_00030_algebra _ hf.1 hf.1).2.2.2.2.2.1
  have hfin_pos : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
      (fun x => ofReal (max (f x) 0)) < posInf := by
    have heq : (fun x => ofReal (max (f x) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) =
        fun x => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) := by
      ext x; rw [extPosPart_mulIndicator, ofRealFun, extPosPart_finite]
    unfold TINT_DEF_00026_nnIntegralOn; rw [heq]; exact hf.2.1
  have hfin_neg : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
      (fun x => ofReal (max (-f x) 0)) < posInf := by
    have heq : (fun x => ofReal (max (-f x) 0) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) =
        fun x => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) := by
      ext x; rw [extNegPart_eq_posPart_neg]
      unfold TINT_DEF_00024_nnIndicator extIndicator TINT_DEF_00024_indicator
      by_cases hx : x ∈ Set.Icc a b
      · rw [if_pos hx, if_pos hx, ofRealFun, mulMeasure_finite, mul_one, mul_one,
          show -TINT_DEF_00015_ExtReal.finite (f x) = .finite (-f x) from rfl,
          extPosPart_finite, ofReal_of_nonneg (le_max_right _ _)]
      · rw [if_neg hx, if_neg hx, ofRealFun, mulMeasure_finite, mul_zero, mul_zero,
          show -TINT_DEF_00015_ExtReal.finite 0 = .finite 0 from by
            change TINT_DEF_00015_ExtReal.neg (.finite 0) = .finite 0; simp [TINT_DEF_00015_ExtReal.neg],
          extPosPart_finite]; exact ext_finite (by simp)
    unfold TINT_DEF_00026_nnIntegralOn; rw [heq]; exact hf.2.2
  have hp := hk_nonneg_L1 hab (fun x _ => le_max_right (f x) 0) hm_pos hfin_pos
  have hn := hk_nonneg_L1 hab (fun x _ => le_max_right (-f x) 0) hm_neg hfin_neg
  have hlin := TINT_PRO_00062_linearity (α := 1) (β := -1)
    (TINT_DEF_00054_hkIntegral_spec hp.1) (TINT_DEF_00054_hkIntegral_spec hn.1)
  have hfeq : (fun x => 1 * max (f x) 0 + (-1) * max (-f x) 0) = f := by
    ext x
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [hfeq] at hlin
  refine ⟨⟨_, hlin⟩, ?_⟩
  rw [TINT_DEF_00054_hkIntegral_eq hlin, one_mul, neg_one_mul, ← sub_eq_add_neg,
    hp.2, hn.2, l1IntegralOn_eq_nnIntegralOn]
  have hp_eq : (fun x => ofReal (max (f x) 0)) = fun x => extPosPart (ofRealFun f x) := by
    ext x; simp [ofRealFun, extPosPart_finite]
  have hn_eq : (fun x => ofReal (max (-f x) 0)) = fun x => extNegPart (ofRealFun f x) := by
    ext x; simp [ofRealFun, extNegPart_eq_posPart_neg, extPosPart_finite]
  rw [hp_eq, hn_eq]

/-- `TINT-THM-00075` Parte (2) (`choice-use: AC_omega`): cadena estricta
`ℛ([a, b]) ⊂neq ℒ¹([a, b], λ₁) ⊂neq ℋ𝒦([a, b])` para todo `a < b`. -/
theorem TINT_THM_00075_strict_chain {a b : ℝ} (hab : a < b) :
    (∃ d : ℝ → ℝ,
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun d x) (extIndicator (Set.Icc a b) x)) ∧
      d ∉ TINT_NOT_00002_RiemannSet hab) ∧
    (∃ g : ℝ → ℝ,
      TINT_DEF_00054_HKIntegrable a b g ∧
      ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Icc a b) x))) := by
  classical
  constructor
  · -- Testigo 1: función de Dirichlet d = 1_ℚ ∈ ℒ¹([a, b]) \ ℛ([a, b])
    let d : ℝ → ℝ := fun x => if ∃ q : ℚ, (q : ℝ) = x then 1 else 0
    have hQ0 : TINT_DEF_00022_lebesgueOuter1D { x : ℝ | ∃ q : ℚ, (q : ℝ) = x } = 0 := by
      have hcnt : (Set.range (fun q : ℚ => (fun _ : Fin 1 => (q : ℝ)))).Countable :=
        Set.countable_range _
      have h := (TINT_PRO_00027_countable_null (n := 1) le_rfl hcnt).1
      have himg : TINT_DEF_00022_embed1D '' { x : ℝ | ∃ q : ℚ, (q : ℝ) = x } =
          Set.range (fun q : ℚ => (fun _ : Fin 1 => (q : ℝ))) := by
        ext z; constructor
        · rintro ⟨x, ⟨q, rfl⟩, rfl⟩; exact ⟨q, funext fun i => by fin_cases i; rfl⟩
        · rintro ⟨q, rfl⟩; exact ⟨q, ⟨q, rfl⟩, funext fun i => by fin_cases i; rfl⟩
      change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' { x : ℝ | ∃ q : ℚ, (q : ℝ) = x }) = 0
      rwa [himg]
    have hae0 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun d x) (extIndicator (Set.Icc a b) x) =
          TINT_DEF_00015_ExtReal.finite 0) := by
      rw [ae_iff_outer_zero]
      refine le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono ?_) (le_of_eq hQ0))
        (TINT_DEF_00015_NNExtReal.zero_le _)
      intro x hx; by_contra hnot; apply hx
      have hd0 : d x = 0 := by
        dsimp only [d]; exact if_neg hnot
      change TINT_CNV_00002_mulMeasure (.finite (d x)) (.finite (TINT_DEF_00024_indicator (Set.Icc a b) x)) = .finite 0
      rw [mulMeasure_finite, hd0, zero_mul]
    have hd_meas : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun d x) (extIndicator (Set.Icc a b) x)) := by
      intro r
      have hset_eq : ∀ s : Set ℝ, (s ⊆ { x : ℝ | ∃ q : ℚ, (q : ℝ) = x }) → s ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        fun s hs => (lebesgue1D_mem_of_outer_zero (le_antisymm
          (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hs) (le_of_eq hQ0))
          (TINT_DEF_00015_NNExtReal.zero_le _))).1
      have hmul_val : ∀ x : ℝ,
          TINT_CNV_00002_mulMeasure (ofRealFun d x) (extIndicator (Set.Icc a b) x) =
            TINT_DEF_00015_ExtReal.finite (d x * TINT_DEF_00024_indicator (Set.Icc a b) x) :=
        fun x => mulMeasure_finite (d x) (TINT_DEF_00024_indicator (Set.Icc a b) x)
      by_cases h0 : r < 0
      · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
            TINT_CNV_00002_mulMeasure (ofRealFun d x) (extIndicator (Set.Icc a b) x) } = Set.univ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, hmul_val]
          change r < d x * TINT_DEF_00024_indicator (Set.Icc a b) x
          have hnn_p : 0 ≤ d x * TINT_DEF_00024_indicator (Set.Icc a b) x :=
            mul_nonneg (by dsimp [d]; split_ifs <;> norm_num) (indicator_nonneg _ _)
          linarith
        rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
      · by_cases h1 : r < 1
        · exact hset_eq _ (fun x hx => by
            by_contra hnot
            have hd0 : d x = 0 := if_neg hnot
            simp only [Set.mem_setOf_eq, hmul_val, hd0, zero_mul] at hx
            change r < 0 at hx; linarith)
        · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
              TINT_CNV_00002_mulMeasure (ofRealFun d x) (extIndicator (Set.Icc a b) x) } = ∅ := by
            ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, hmul_val]
            change ¬ r < d x * TINT_DEF_00024_indicator (Set.Icc a b) x
            have hle1 : d x * TINT_DEF_00024_indicator (Set.Icc a b) x ≤ 1 := by
              dsimp only [d, TINT_DEF_00024_indicator]; split_ifs <;> norm_num
            linarith
          rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
    have hz_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun _ => TINT_DEF_00015_ExtReal.finite 0) := by
      have hz_nn : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => 0) = 0 := by
        let s0 : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
          { toFun := fun _ => 0
            nonneg := fun _ => le_rfl
            measurable := fun r => by
              by_cases hr : r < 0
              · have he : { x : ℝ | r < (0 : ℝ) } = Set.univ := by ext; exact ⟨fun _ => trivial, fun _ => hr⟩
                change { x : ℝ | r < (0 : ℝ) } ∈ _
                rw [he]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
              · have he : { x : ℝ | r < (0 : ℝ) } = ∅ := by ext; simp [hr]
                change { x : ℝ | r < (0 : ℝ) } ∈ _
                rw [he]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
            finite_range := (Set.finite_singleton 0).subset (by rintro _ ⟨_, rfl⟩; rfl) }
        have h0s : s0.toNNFun = fun _ => 0 := rfl
        rw [← h0s, TINT_PRO_00032_consistent_simple]
        unfold TINT_DEF_00025_simpleIntegral
        refine Finset.sum_eq_zero fun c hc => ?_
        have hc0 : c = 0 := by
          obtain ⟨_, hx⟩ := s0.finite_range.mem_toFinset.mp hc
          exact hx.symm
        subst hc0; rw [ofReal_of_nonneg le_rfl, show finite 0 le_rfl = 0 from rfl, zero_mul]
      refine ⟨fun r => ?_, ?_, ?_⟩
      · by_cases hr : r < 0
        · have he : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite 0 } = Set.univ := by
            ext; exact ⟨fun _ => trivial, fun _ => hr⟩
          change { x : ℝ | TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite 0 } ∈ _
          rw [he]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
        · have he : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite 0 } = ∅ := by
            ext; simp [show ¬ TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite 0 from hr]
          change { x : ℝ | TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite 0 } ∈ _
          rw [he]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
      · have he : (fun _ : ℝ => extPosPart (TINT_DEF_00015_ExtReal.finite 0)) = fun _ => 0 := by
          ext; rw [extPosPart_finite]; exact ext_finite (by simp)
        rw [he, hz_nn]; exact finite_lt_posInf 0 le_rfl
      · have he : (fun _ : ℝ => extNegPart (TINT_DEF_00015_ExtReal.finite 0)) = fun _ => 0 := by
          ext; rw [extNegPart_eq_posPart_neg, show -(TINT_DEF_00015_ExtReal.finite 0) = .finite 0 from by simp,
            extPosPart_finite]; exact ext_finite (by simp)
        rw [he, hz_nn]; exact finite_lt_posInf 0 le_rfl
    refine ⟨d, (TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hz_L1 hd_meas hae0).1, ?_⟩
    intro hdR
    obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion hab (m := 0) (M := 1)
      (fun x _ => by dsimp [d]; split_ifs <;> norm_num)).mp hdR (b - a) (sub_pos.mpr hab)
    have hlow : TINT_DEF_00004_lowerSum d P = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hsub : TINT_DEF_00004_subInf d P k = 0 := by
        apply le_antisymm
        · obtain ⟨r, hr_irr, hr1, hr2⟩ := exists_irrational_btwn (P.leftPt_lt_rightPt k)
          have hbdd : BddBelow (d '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
            ⟨0, by rintro _ ⟨x, _, rfl⟩; unfold d; split_ifs <;> norm_num⟩
          have hle := csInf_le hbdd ⟨r, ⟨le_of_lt hr1, le_of_lt hr2⟩, rfl⟩
          have hdr : d r = 0 := if_neg (fun ⟨q, heq⟩ => hr_irr ⟨q, heq⟩)
          rwa [hdr] at hle
        · exact le_csInf ⟨d (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
            (by rintro _ ⟨x, _, rfl⟩; unfold d; split_ifs <;> norm_num)
      rw [hsub, zero_mul]
    have hupp : TINT_DEF_00004_upperSum d P = b - a := by
      have : ∀ k : Fin P.n, TINT_DEF_00004_subSup d P k = 1 := fun k => by
        apply le_antisymm
        · exact csSup_le ⟨d (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
            (by rintro _ ⟨x, _, rfl⟩; unfold d; split_ifs <;> norm_num)
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (P.leftPt_lt_rightPt k)
          have hbdd : BddAbove (d '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
            ⟨1, by rintro _ ⟨x, _, rfl⟩; unfold d; split_ifs <;> norm_num⟩
          have hge := le_csSup hbdd ⟨(q : ℝ), ⟨le_of_lt hq1, le_of_lt hq2⟩, rfl⟩
          have hdq : d (q : ℝ) = 1 := if_pos ⟨q, rfl⟩
          rwa [hdq] at hge
      unfold TINT_DEF_00004_upperSum
      simp only [this, one_mul]
      exact TINT_LEM_00003_sum_widths P
    rw [hupp, hlow, sub_zero] at hP
    exact lt_irrefl _ hP
  · -- Testigo 2: reescalado afín de F'_{2, 2} ∈ ℋ𝒦([a, b]) \ ℒ¹([a, b])
    let F0 := TINT_EXA_00006_oscFamily 2 2
    let F0p := TINT_EXA_00006_oscFamilyDeriv 2 2
    have hcl := (TINT_CEX_00033_oscFamily_classification (α := 2) (β := 2) (by norm_num) (by norm_num)).2.1
      ⟨by norm_num, by norm_num⟩
    let F : ℝ → ℝ := fun x => (b - a) * F0 ((x - a) / (b - a))
    let g : ℝ → ℝ := fun x => F0p ((x - a) / (b - a))
    have hba : 0 < b - a := sub_pos.mpr hab
    have hF_deriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (g x) (Set.Icc a b) x := by
      intro x hx
      have ht_mem : (x - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hba),
         (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
      have haff : HasDerivWithinAt (fun y => (y - a) / (b - a)) (1 / (b - a)) (Set.Icc a b) x := by
        simpa [one_div] using ((hasDerivAt_id x).sub_const a).div_const (b - a) |>.hasDerivWithinAt
      have hmaps : Set.MapsTo (fun y => (y - a) / (b - a)) (Set.Icc a b) (Set.Icc 0 1) :=
        fun y hy => ⟨div_nonneg (sub_nonneg.mpr hy.1) (le_of_lt hba),
          (div_le_one hba).mpr (sub_le_sub_right hy.2 a)⟩
      have hcomp := (hcl.1 ((x - a) / (b - a)) ht_mem).comp x haff hmaps
      have hmul := hcomp.const_mul (b - a)
      exact hmul.congr_deriv (by field_simp [ne_of_gt hba]; ring)
    have hg_hk : TINT_DEF_00054_HKIntegrable a b g := (TINT_THM_00070_hk_ftc2 hab hF_deriv).1
    have hF_not_bv : ¬ TINT_DEF_00011_IsBV hab F := by
      intro ⟨M, hM⟩
      apply hcl.2.2.1
      refine ⟨M / (b - a), ?_⟩
      rintro _ ⟨P, rfl⟩
      -- Trasladar partición P de [0, 1] a partición Q de [a, b]
      let φ : ℝ → ℝ := fun t => a + (b - a) * t
      let Q : TINT_DEF_00003_Partition a b hab :=
        { nodes := P.nodes.image φ
          left_mem := Finset.mem_image.mpr ⟨0, P.left_mem, by simp [φ]⟩
          right_mem := Finset.mem_image.mpr ⟨1, P.right_mem, by simp [φ]⟩
          subset_Icc := fun y hy => by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
            have hI := P.subset_Icc t ht
            exact ⟨by dsimp [φ]; nlinarith [hI.1], by dsimp [φ]; nlinarith [hI.2]⟩ }
      have hMQ : TINT_DEF_00011_partitionVar F Q ≤ M := hM ⟨Q, rfl⟩
      have hscale : TINT_DEF_00011_partitionVar F Q = (b - a) * TINT_DEF_00011_partitionVar F0 P := by
        have hφ_mono : StrictMono φ := fun x y hxy => by dsimp [φ]; nlinarith
        have hQ_n : Q.n = P.n := by
          dsimp only [TINT_DEF_00003_Partition.n, Q]
          rw [Finset.card_image_of_injective _ hφ_mono.injective]
        have hQ_pts : ∀ i : Fin (P.n + 1), Q.pts (i.cast (by rw [hQ_n])) = φ (P.pts i) := by
          have hcomp_strict : StrictMono (fun j : Fin (Q.n + 1) => φ (P.pts (j.cast (by rw [hQ_n])))) :=
            fun _ _ hxy => hφ_mono (P.pts_strictMono (by exact hxy))
          have hrange : Set.range Q.pts = Set.range (fun j : Fin (Q.n + 1) => φ (P.pts (j.cast (by rw [hQ_n])))) := by
            rw [Q.range_pts]
            ext y; simp only [Finset.mem_coe, Q, Finset.mem_image, Set.mem_range]
            constructor
            · rintro ⟨t, ht, rfl⟩
              obtain ⟨k, rfl⟩ := P.exists_pts_eq ht
              exact ⟨k.cast (by rw [hQ_n]), rfl⟩
            · rintro ⟨j, rfl⟩
              exact ⟨P.pts (j.cast (by rw [hQ_n])), P.pts_mem _, rfl⟩
          have heq_fn : Q.pts = fun j : Fin (Q.n + 1) => φ (P.pts (j.cast (by rw [hQ_n]))) :=
            (Q.pts_strictMono.range_inj hcomp_strict).mp hrange
          intro i
          have := congrFun heq_fn (i.cast (by rw [hQ_n]))
          simpa using this
        unfold TINT_DEF_00011_partitionVar
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun i : Fin Q.n => i.cast hQ_n)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨j.cast hQ_n.symm, Finset.mem_univ _, by ext; simp⟩)
          (fun i _ => ?_)
        have hL := hQ_pts (i.cast hQ_n).castSucc
        have hR := hQ_pts (i.cast hQ_n).succ
        have hFL : F (Q.leftPt i) = (b - a) * F0 (P.leftPt (i.cast hQ_n)) := by
          have h1 : Q.leftPt i = Q.pts ((i.cast hQ_n).castSucc.cast (by rw [hQ_n])) := by
            unfold TINT_DEF_00003_Partition.leftPt; congr 1
          rw [h1, hL]; dsimp only [F, φ]; unfold TINT_DEF_00003_Partition.leftPt
          congr 2; field_simp [ne_of_gt hba]; ring
        have hFR : F (Q.rightPt i) = (b - a) * F0 (P.rightPt (i.cast hQ_n)) := by
          have h1 : Q.rightPt i = Q.pts ((i.cast hQ_n).succ.cast (by rw [hQ_n])) := by
            unfold TINT_DEF_00003_Partition.rightPt; congr 1
          rw [h1, hR]; dsimp only [F, φ]; unfold TINT_DEF_00003_Partition.rightPt
          congr 2; field_simp [ne_of_gt hba]; ring
        rw [hFL, hFR, ← mul_sub, abs_mul, abs_of_pos hba]
      rw [hscale] at hMQ
      exact (le_div_iff₀' hba).mpr hMQ
    have hg_not_L1 : ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Icc a b) x)) := by
      intro hL1
      exact hF_not_bv ((TINT_THM_00065_everywhere_deriv_equiv hab F g hF_deriv).1.mp hL1)
    exact ⟨g, hg_hk, hg_not_L1⟩

/-! ## `TINT-THM-00076` — Teorema 14.4.2: Caracterización cuádruple de `ℒ¹` en `ℋ𝒦` (`AC_omega`) -/

/-- `TINT-THM-00076` (`choice-use: AC_omega`): caracterización cuádruple de `ℒ¹([a, b], λ₁)`
dentro de `ℋ𝒦([a, b])` e igualdad exacta `∫ |f| dλ₁ = ℋ𝒦∫ |f| = V_a^b(F)`. -/
theorem TINT_THM_00076_abs_hk_equiv_L1_bv_ac {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f) :
    let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
    let fL : ℝ → TINT_DEF_00015_ExtReal := fun x =>
      TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)
    (TINT_DEF_00054_HKIntegrable a b (fun x => |f x|) ↔
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D fL) ∧
    (TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D fL ↔
      TINT_DEF_00011_IsBV hab F) ∧
    (TINT_DEF_00011_IsBV hab F ↔ TINT_DEF_00045_IsACOnIcc a b F) ∧
    (TINT_DEF_00054_HKIntegrable a b (fun x => |f x|) →
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
        (ofRealFun (fun x => |f x|)) = TINT_DEF_00054_hkIntegral a b (fun x => |f x|) ∧
      TINT_DEF_00054_hkIntegral a b (fun x => |f x|) = TINT_DEF_00011_totalVar a b F) := by
  intro F fL
  have h13 := (TINT_THM_00072_abs_hk_iff_bv hab hf).1
  have h12 : TINT_DEF_00054_HKIntegrable a b (fun x => |f x|) ↔
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D fL := by
    constructor
    · intro habs
      have hm_f : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D fL :=
        (TINT_THM_00071_hk_ftc1_ae_and_measurable hab hf).2
      rw [TINT_DEF_00028_l1Integrable_iff_abs]
      refine ⟨hm_f, ?_⟩
      have hm_abs : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
          (fun x => extAbs (fL x)) :=
        (TINT_PRO_00030_algebra _ hm_f hm_f).2.2.2.1
      let s := TINT_THM_00028_dyadicApprox (fun x => extAbs (fL x)) hm_abs
      have hsapp := TINT_THM_00028_simple_approximation (fun x => extAbs (fL x)) hm_abs
      have hbl := TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D
        (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) (fun k x => hsapp.2.1 k x)
      have hsup : nnSeqSup (fun k => (s k).toNNFun) = fun x => extAbs (fL x) :=
        funext fun x => hsapp.2.2.2.1 x
      rw [hsup] at hbl
      rw [hbl.2]
      have hle_each : ∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun ≤
          ofReal (TINT_DEF_00054_hkIntegral a b (fun x => |f x|)) := by
        intro k
        have hsk_hk := hk_simple_nn hab (s k)
        have hI_eq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (s k).toNNFun =
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun := by
          unfold TINT_DEF_00026_nnIntegralOn; congr 1; ext x
          by_cases hx : x ∈ Set.Icc a b
          · simp [TINT_DEF_00024_nnIndicator, hx]
          · have h0 : (s k).toNNFun x ≤ 0 := by
              have hle := hsapp.2.2.1 k x
              have hzero : extAbs (fL x) = 0 := by
                dsimp only [fL]
                rw [extAbs_mulIndicator]; unfold TINT_DEF_00024_nnIndicator; rw [if_neg hx]; simp
              rwa [hzero] at hle
            have heq0 : (s k).toNNFun x = 0 := le_antisymm h0 (TINT_DEF_00015_NNExtReal.zero_le _)
            simp [heq0, TINT_DEF_00024_nnIndicator, hx]
        have hfin_k : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun < posInf := by
          rw [← hI_eq]
          -- s_k está acotada superiormente por k y soportada en [a, b]
          have hle_k : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (s k).toNNFun ≤
              ofReal (k : ℝ) * TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) := by
            have h1 := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
              (fun x => (s k).toNNFun x * TINT_DEF_00024_nnIndicator (Set.Icc a b) x)
              (fun x => ofReal (k : ℝ) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x)).1
              (fun x => by
                have hsk_le : (s k).toFun x ≤ k := dyadicApprox_le_nat _ _ k x
                have hsk_nn : (s k).toNNFun x ≤ ofReal (k : ℝ) := by
                  rw [ofReal_of_nonneg (Nat.cast_nonneg k)]; exact hsk_le
                unfold TINT_DEF_00024_nnIndicator
                by_cases hx : x ∈ Set.Icc a b
                · rw [if_pos hx, mul_one, mul_one]; exact hsk_nn
                · rw [if_neg hx, mul_zero, mul_zero])
            have hconst := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
              (TINT_DEF_00024_nnIndicator (Set.Icc a b)) (TINT_DEF_00024_nnIndicator (Set.Icc a b))).2.2.1
              (k : ℝ) (Nat.cast_nonneg k)
            have hind_eq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
                (TINT_DEF_00024_nnIndicator (Set.Icc a b)) =
                TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) := by
              let sI : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
                { toFun := TINT_DEF_00024_indicator (Set.Icc a b)
                  nonneg := fun x => indicator_nonneg _ x
                  measurable := realMeasurable_indicator (lebesgueMeasure1D_Icc (le_of_lt hab)).1
                  finite_range := ({0, 1} : Set ℝ).toFinite.subset (by
                    rintro _ ⟨x, rfl⟩; unfold TINT_DEF_00024_indicator; split_ifs <;> simp) }
              have hsI : sI.toNNFun = TINT_DEF_00024_nnIndicator (Set.Icc a b) := by
                ext x; unfold TINT_DEF_00024_SimpleNNFun.toNNFun TINT_DEF_00024_nnIndicator
                by_cases hx : x ∈ Set.Icc a b
                · rw [if_pos hx]; exact ext_finite (by simp [sI, TINT_DEF_00024_indicator, hx])
                · rw [if_neg hx]; exact ext_finite (by simp [sI, TINT_DEF_00024_indicator, hx])
              rw [← hsI, TINT_PRO_00032_consistent_simple]
              unfold TINT_DEF_00025_simpleIntegral
              have hvals_sub : ∀ (S : Finset ℝ),
                  (∀ c ∈ S, c = 0 ∨ c = 1) →
                  ∑ c ∈ S, ofReal c * TINT_DEF_00022_lebesgueMeasure1D (sI.fiber c) =
                    if (1 : ℝ) ∈ S then TINT_DEF_00022_lebesgueMeasure1D (sI.fiber 1) else 0 := by
                intro S hS
                induction S using Finset.induction_on with
                | empty => simp
                | @insert c T hc ih =>
                  rw [Finset.sum_insert hc, ih (fun d hd => hS d (Finset.mem_insert_of_mem hd))]
                  rcases hS c (Finset.mem_insert_self _ _) with rfl | rfl
                  · simp [ofReal, show finite 0 le_rfl = 0 from rfl]
                  · have h1not : (1 : ℝ) ∉ T := hc
                    simp [h1not, show finite 1 (by norm_num : (0 : ℝ) ≤ 1) = 1 from rfl]
              have hmem1 : (1 : ℝ) ∈ sI.canonicalValues :=
                sI.finite_range.mem_toFinset.mpr ⟨a, by simp [sI, TINT_DEF_00024_indicator, le_of_lt hab]⟩
              rw [hvals_sub sI.canonicalValues (fun c hc => by
                obtain ⟨x, hx⟩ := sI.finite_range.mem_toFinset.mp hc
                dsimp only [sI, TINT_DEF_00024_indicator] at hx
                by_cases hxm : x ∈ Set.Icc a b
                · rw [if_pos hxm] at hx; exact Or.inr hx.symm
                · rw [if_neg hxm] at hx; exact Or.inl hx.symm), if_pos hmem1]
              congr 1; ext x; simp [TINT_DEF_00024_SimpleNNFun.fiber, sI, TINT_DEF_00024_indicator]
            rw [hconst, hind_eq] at h1
            simpa [TINT_DEF_00026_nnIntegralOn] using h1
          rw [(lebesgueMeasure1D_Icc (le_of_lt hab)).2] at hle_k
          exact lt_of_le_of_lt hle_k (by
            rw [ofReal_of_nonneg (Nat.cast_nonneg k), ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt hab))]
            exact finite_lt_posInf _ _)
        have hmono_k : TINT_DEF_00054_hkIntegral a b (s k).toFun ≤
            TINT_DEF_00054_hkIntegral a b (fun x => |f x|) :=
          TINT_PRO_00062_mono (le_of_lt hab) (fun x hx => by
            have hle := hsapp.2.2.1 k x
            have hval : extAbs (fL x) = ofReal |f x| := by
              dsimp only [fL]; rw [extAbs_mulIndicator]
              unfold TINT_DEF_00024_nnIndicator; rw [if_pos hx, mul_one, ofRealFun,
                TratadoIntegracion.Chapter6.DominatedConvergence.extAbs_finite]
            rw [hval, ofReal_of_nonneg (abs_nonneg _)] at hle
            exact hle)
            hsk_hk.1 habs
        rw [hsk_hk.2, hI_eq] at hmono_k
        cases hμk : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (s k).toNNFun with
        | posInf => rw [hμk] at hfin_k; exact (lt_irrefl _ hfin_k).elim
        | finite r hr =>
          rw [hμk] at hmono_k
          have hI_nn : 0 ≤ TINT_DEF_00054_hkIntegral a b (fun x => |f x|) := le_trans hr hmono_k
          rw [ofReal_of_nonneg hI_nn]
          exact hmono_k
      have hI_nn : 0 ≤ TINT_DEF_00054_hkIntegral a b (fun x => |f x|) := by
        have hz := TINT_PRO_00062_zero (le_of_lt hab)
        have h := TINT_PRO_00062_mono (le_of_lt hab) (fun x _ => abs_nonneg (f x)) ⟨0, hz⟩ habs
        rwa [TINT_DEF_00054_hkIntegral_eq hz] at h
      exact lt_of_le_of_lt (nnSup_le (by rintro _ ⟨k, rfl⟩; exact hle_each k))
        (by rw [ofReal_of_nonneg hI_nn]; exact finite_lt_posInf _ _)
    · intro hL1
      have habs_L1 := extAbs_L1_of_L1 hL1
      exact (TINT_THM_00075_lebesgue_subset_hk hab habs_L1).1
  have h24 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D fL →
      TINT_DEF_00045_IsACOnIcc a b F := by
    intro hL1
    have hF_eq : ∀ x ∈ Set.Icc a b,
        F x = 0 + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun f) := by
      intro x hx
      rw [zero_add]
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · dsimp only [F]
        rw [TINT_DEF_00054_hkIntegral_self, l1IntegralOn_eq_nnIntegralOn]
        have h0 : TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a a) = 0 := by
          rw [Set.Icc_self]; exact (lebesgue1D_singleton a).2
        rw [(TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
              (fun x => extPosPart (ofRealFun f x)) (fun x => extPosPart (ofRealFun f x))).2.2.2
            (Set.Icc a a) (lebesgueMeasure1D_Icc le_rfl).1 h0,
            (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
              (fun x => extNegPart (ofRealFun f x)) (fun x => extNegPart (ofRealFun f x))).2.2.2
            (Set.Icc a a) (lebesgueMeasure1D_Icc le_rfl).1 h0]
        rw [show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl, sub_self]
      · have hL1_x : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
            (fun t => TINT_CNV_00002_mulMeasure (ofRealFun f t) (extIndicator (Set.Icc a x) t)) := by
          rw [TINT_DEF_00028_l1Integrable_iff_abs] at hL1 ⊢
          have hIx_m := (lebesgueMeasure1D_Icc (le_of_lt hax)).1
          refine ⟨by
            have heq : (fun t => TINT_CNV_00002_mulMeasure (ofRealFun f t) (extIndicator (Set.Icc a x) t)) =
                fun t => TINT_CNV_00002_mulMeasure (fL t) (extIndicator (Set.Icc a x) t) := by
              ext t; dsimp only [fL]
              unfold TINT_CNV_00002_mulMeasure extIndicator TINT_DEF_00024_indicator
              by_cases ht : t ∈ Set.Icc a x
              · have htab : t ∈ Set.Icc a b := ⟨ht.1, le_trans ht.2 hx.2⟩
                rw [if_pos ht, if_pos htab]; unfold ofRealFun
                simp [TINT_DEF_00015_mulPartial]
              · rw [if_neg ht]; unfold ofRealFun
                simp [TINT_DEF_00015_mulPartial]
            have hIx_ext_m : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
                (extIndicator (Set.Icc a x)) := by
              intro r
              by_cases h0 : r < 0
              · rw [show { t : ℝ | TINT_DEF_00015_ExtReal.finite r < extIndicator (Set.Icc a x) t } = Set.univ by
                  ext t; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, extIndicator, TINT_DEF_00024_indicator]
                  split_ifs <;> change r < _ <;> linarith]
                exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
              · by_cases h1 : r < 1
                · rw [show { t : ℝ | TINT_DEF_00015_ExtReal.finite r < extIndicator (Set.Icc a x) t } = Set.Icc a x by
                    ext t; simp only [Set.mem_setOf_eq, extIndicator, TINT_DEF_00024_indicator]
                    split_ifs with ht <;> simp [ht] <;> change r < _ at * <;> linarith]
                  exact hIx_m
                · rw [show { t : ℝ | TINT_DEF_00015_ExtReal.finite r < extIndicator (Set.Icc a x) t } = ∅ by
                    ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, extIndicator, TINT_DEF_00024_indicator]
                    split_ifs <;> change ¬ r < _ <;> linarith]
                  exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
            rw [heq]; exact extMeasurable_mul hL1.1 hIx_ext_m, ?_⟩
          refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1
            (fun t => by
              dsimp only [fL]
              rw [extAbs_mulIndicator, extAbs_mulIndicator]
              by_cases ht : t ∈ Set.Icc a x
              · have htab : t ∈ Set.Icc a b := ⟨ht.1, le_trans ht.2 hx.2⟩
                unfold TINT_DEF_00024_nnIndicator; rw [if_pos ht, if_pos htab]
              · unfold TINT_DEF_00024_nnIndicator; rw [if_neg ht, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _)) hL1.2
        exact (TINT_THM_00075_lebesgue_subset_hk hax hL1_x).2
    have hAC := (TINT_PRO_00052_lebesgue_integral_ac hab hL1).2 0
    intro ε hε
    obtain ⟨δ, hδ, hspec⟩ := hAC ε hε
    refine ⟨δ, hδ, fun m u v hI hdisj hsum => ?_⟩
    have := hspec m u v hI hdisj hsum
    have heq_s : ∑ j : Fin m, |F (v j) - F (u j)| =
        ∑ j : Fin m, |(0 + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (v j)) (ofRealFun f)) -
          (0 + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (u j)) (ofRealFun f))| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hF_eq (v j) ⟨le_trans (hI j).1 (le_of_lt (hI j).2.1), (hI j).2.2⟩,
          hF_eq (u j) ⟨(hI j).1, le_trans (le_of_lt (hI j).2.1) (hI j).2.2⟩]
    rwa [heq_s]
  have h43 : TINT_DEF_00045_IsACOnIcc a b F → TINT_DEF_00011_IsBV hab F :=
    fun hAC => ((TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab F).2 hAC).2.2
  have h23 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D fL ↔ TINT_DEF_00011_IsBV hab F :=
    h12.symm.trans h13
  have h34 : TINT_DEF_00011_IsBV hab F ↔ TINT_DEF_00045_IsACOnIcc a b F :=
    ⟨fun hbv => h24 (h23.mpr hbv), h43⟩
  refine ⟨h12, h23, h34, ?_⟩
  intro habs
  have hL1 := h12.mp habs
  have habs_L1 := extAbs_L1_of_L1 hL1
  exact ⟨((TINT_THM_00075_lebesgue_subset_hk hab habs_L1).2).symm,
         (TINT_THM_00072_abs_hk_iff_bv hab hf).2.2 habs b ⟨le_of_lt hab, le_rfl⟩⟩

end TratadoIntegracion.Chapter14.HKConvergenceLebesgue

