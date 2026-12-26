/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.RiemannEquiv
import TratadoIntegracion.Chapter2.AlgebraProperties
import TratadoIntegracion.Chapter2.FTC
import TratadoIntegracion.Chapter3.RiemannStieltjes
import TratadoIntegracion.Chapter3.LebesgueVitaliCantor
import TratadoIntegracion.Chapter4.Volterra
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter6.RiemannComparisonVolterra
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter9.VitaliCovering
import TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
import TratadoIntegracion.Chapter10.LebesgueFTC
import TratadoIntegracion.Chapter12.AbsoluteObstruction
import TratadoIntegracion.Chapter12.ImproperLebesgue
import TratadoIntegracion.Chapter12.CantorSingularDenjoy
import TratadoIntegracion.Chapter12.StraddleGauge
import TratadoIntegracion.Chapter13.CousinGauge
import TratadoIntegracion.Chapter13.HKIntegralBasic
import TratadoIntegracion.Chapter13.NullSetsAndExamples

/-!
# Capítulo 13 (§13.6) — TFC II universal, rescate del Cap. 12, TFC I c.t.p., medibilidad y no absolutidad

Certificación formal de nivel `lean-structural` sobre `ℝ` para los cuatro resultados de la
Sección 13.6 del *Tratado de integración* (`TINT-C13 v1.0.0`):

- `TINT-THM-00070` (`Teorema 13.6.1`, `choice-use: none`): Teorema Fundamental del Cálculo II
  universal para toda función continua derivable fuera de un conjunto enumerado `E`, y caso
  `E = ∅` para toda función derivable en todo `[a, b]`;
- `TINT-COR-00023` (`Corolario 13.6.2`, `choice-use: AC_omega`): rescate completo de `F'_{α,β}`
  (`1 < α ≤ β`), de `G'` con singularidades no numerables en Cantor y de la escalera armónica
  alternada (valor exacto `1 - ln 2`);
- `TINT-THM-00071` (`Teorema 13.6.3`, `choice-use: AC_omega`): TFC I `λ₁`-c.t.p. vía
  Henstock–Saks y Vitali `5r` en dimensión `1`, y medibilidad de Lebesgue de toda función
  en `ℋ𝒦([a, b])`;
- `TINT-CEX-00036` (`Contraejemplo 13.6.4`, `choice-use: AC_omega`): no absolutidad de `ℋ𝒦`
  (escalera armónica y `F'_{2,2}`) y salida de la integral indefinida de `BV([0, 1])` y `AC([0, 1])`.

Aislamiento fundacional (`DQA-18`): cero `AC` pleno y cero `DC` (`AC_LEAKS_C13=0`).
-/

namespace TratadoIntegracion.Chapter13.UniversalFTC

open Filter Topology
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.RiemannEquiv
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.FTC
open TratadoIntegracion.Chapter3.RiemannStieltjes
open TratadoIntegracion.Chapter3
open TratadoIntegracion.Chapter4.Volterra
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter6.RiemannComparisonVolterra
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter9.VitaliCovering
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
open TratadoIntegracion.Chapter10.LebesgueFTC
open TratadoIntegracion.Chapter12.AbsoluteObstruction
open TratadoIntegracion.Chapter12.ImproperLebesgue
open TratadoIntegracion.Chapter12.CantorSingularDenjoy
open TratadoIntegracion.Chapter12.StraddleGauge
open TratadoIntegracion.Chapter13.CousinGauge
open TratadoIntegracion.Chapter13.HKIntegralBasic
open TratadoIntegracion.Chapter13.NullSetsAndExamples

/-! ## `TINT-THM-00070` — Teorema 13.6.1: TFC II universal (`choice-use: none`) -/

/-- Suma telescópica `F b - F a = ∑ (F (x_i) - F (x_{i-1}))` sobre una partición. -/
private lemma partition_telescope {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (F : ℝ → ℝ) :
    F b - F a = ∑ i : Fin P.n, (F (P.rightPt i) - F (P.leftPt i)) := by
  let g : ℕ → ℝ := fun k => if hk : k < P.n + 1 then F (P.pts ⟨k, hk⟩) else F b
  have hsum : ∑ i : Fin P.n, (F (P.rightPt i) - F (P.leftPt i)) = g P.n - g 0 := by
    have hrew : ∑ i : Fin P.n, (F (P.rightPt i) - F (P.leftPt i)) =
        ∑ k ∈ Finset.range P.n, (g (k + 1) - g k) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi1 : i.val + 1 < P.n + 1 := Nat.succ_lt_succ i.isLt
      have hi0 : i.val < P.n + 1 := Nat.lt_succ_of_lt i.isLt
      simp only [g, dif_pos hi1, dif_pos hi0, TINT_DEF_00003_Partition.rightPt,
        TINT_DEF_00003_Partition.leftPt]
      rfl
    rw [hrew, Finset.sum_range_sub g P.n]
  rw [hsum]
  have hgn : g P.n = F b := by
    simp only [g, dif_pos (Nat.lt_succ_self P.n)]
    have hlast : P.pts ⟨P.n, Nat.lt_succ_self P.n⟩ = b := P.pts_last
    rw [hlast]
  have hg0 : g 0 = F a := by
    simp only [g, dif_pos (Nat.zero_lt_succ P.n)]
    have hfirst : P.pts ⟨0, Nat.zero_lt_succ P.n⟩ = a := P.pts_zero
    rw [hfirst]
  rw [hgn, hg0]

/-- `TINT-THM-00070` Parte (2) (`choice-use: none`): si `F` es continua en `[a, b]`,
`E` es vacío o enumerado (`∃ z : ℕ → ℝ, E ⊆ Set.range z`), y `F` tiene derivada finita
`f t` relativa a `[a, b]` en todo `t ∈ [a, b] \ E`, entonces `f ∈ ℋ𝒦([a, b])` y
`ℋ𝒦∫_a^x f = F x - F a` para todo `x ∈ [a, b]`. -/
theorem TINT_THM_00070_hk_ftc2_countable_exceptional {a b : ℝ} (hab : a < b)
    {F f : ℝ → ℝ} {E : Set ℝ}
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hE_enum : E = ∅ ∨ ∃ z : ℕ → ℝ, E ⊆ Set.range z)
    (hF_deriv : ∀ t ∈ Set.Icc a b, t ∉ E → HasDerivWithinAt F (f t) (Set.Icc a b) t) :
    TINT_DEF_00054_HKIntegrable a b f ∧
    ∀ x ∈ Set.Icc a b, TINT_DEF_00054_hkIntegral a x f = F x - F a := by
  classical
  have hmain : ∀ {u v : ℝ} (huv : u < v), a ≤ u → v ≤ b →
      TINT_DEF_00054_HasHKIntegral u v f (F v - F u) := by
    intro u v huv hau hvb
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos huv]
    intro ε hε
    let η : ℝ := ε / (3 * (v - u))
    have hη_pos : 0 < η := by
      have : 0 < v - u := sub_pos.mpr huv
      positivity
    let Aset : ℝ → Set ℝ := fun t => straddleRadiusSet F f u v η t
    have hA_props : ∀ t ∈ Set.Icc u v, t ∉ E →
        (Aset t).Nonempty ∧ BddAbove (Aset t) ∧
        0 < (1 / 2 : ℝ) * sSup (Aset t) := by
      intro t ht hnotE
      have ht_ab : t ∈ Set.Icc a b := ⟨le_trans hau ht.1, le_trans ht.2 hvb⟩
      have hd_uv : HasDerivWithinAt F (f t) (Set.Icc u v) t :=
        (hF_deriv t ht_ab hnotE).mono (Set.Icc_subset_Icc hau hvb)
      obtain ⟨r₀, hr₀, hstr⟩ := TINT_LEM_00017_straddle_lemma huv ht hd_uv hη_pos
      let r₁ := min r₀ 1
      have hr₁_mem : r₁ ∈ Aset t :=
        ⟨lt_min hr₀ zero_lt_one, min_le_right _ _, fun x y hx hy htx hxt hty hyt =>
          hstr x y hx hy (by linarith [min_le_left r₀ 1]) hxt hty (by linarith [min_le_left r₀ 1])⟩
      have hbdd : BddAbove (Aset t) := ⟨1, fun _ hr => hr.2.1⟩
      have hsup_ge : r₁ ≤ sSup (Aset t) := le_csSup hbdd hr₁_mem
      exact ⟨⟨r₁, hr₁_mem⟩, hbdd, by linarith [lt_min hr₀ zero_lt_one]⟩
    rcases hE_enum with rfl | ⟨z, hEsub⟩
    · let δ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * sSup (Aset t)
      have hδ : TINT_DEF_00053_IsGauge u v δ := fun t ht => (hA_props t ht (Set.notMem_empty _)).2.2
      refine ⟨δ, hδ, fun P tag hfine => ?_⟩
      rw [partition_telescope P F, show TINT_DEF_00003_riemannSum f P tag =
        ∑ i : Fin P.n, f (tag.ξ i) * P.width i from rfl, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin P.n,
          |f (tag.ξ i) * P.width i - (F (P.rightPt i) - F (P.leftPt i))| ≤ η * P.width i := by
        intro i
        have ht_mem : tag.ξ i ∈ Set.Icc u v := P.subinterval_subset_Icc i (tag.mem_sub i)
        have hp := hA_props (tag.ξ i) ht_mem (Set.notMem_empty _)
        have hlt_sup : δ (tag.ξ i) < sSup (Aset (tag.ξ i)) := by
          have hpos := hp.2.2; dsimp only [δ] at hpos ⊢; linarith
        obtain ⟨rᵢ, hrᵢ_mem, hrᵢ_gt⟩ := exists_lt_of_lt_csSup hp.1 hlt_sup
        have hf := hfine i
        have hL_mem : P.leftPt i ∈ Set.Icc u v :=
          P.subinterval_subset_Icc i ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt i)⟩
        have hR_mem : P.rightPt i ∈ Set.Icc u v :=
          P.subinterval_subset_Icc i ⟨le_of_lt (P.leftPt_lt_rightPt i), le_rfl⟩
        have hest := hrᵢ_mem.2.2 (P.leftPt i) (P.rightPt i) hL_mem hR_mem
          (by linarith [hf.1, hrᵢ_gt]) (tag.mem_sub i).1 (tag.mem_sub i).2
          (by linarith [hf.2, hrᵢ_gt])
        rwa [abs_sub_comm]
      calc |∑ i : Fin P.n, (f (tag.ξ i) * P.width i - (F (P.rightPt i) - F (P.leftPt i)))|
          ≤ ∑ i : Fin P.n, |f (tag.ξ i) * P.width i - (F (P.rightPt i) - F (P.leftPt i))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin P.n, η * P.width i := Finset.sum_le_sum fun i _ => hterm i
        _ = η * ∑ i : Fin P.n, P.width i := (Finset.mul_sum _ _ _).symm
        _ = η * (v - u) := by rw [TINT_LEM_00003_sum_widths P]
        _ = ε / 3 := by dsimp only [η]; field_simp [ne_of_gt (sub_pos.mpr huv)]
        _ < ε := by linarith
    · let idx : ℝ → ℕ := fun t => if h : ∃ k : ℕ, z k = t then Nat.find h else 0
      have hidx_eq : ∀ t ∈ E, z (idx t) = t := by
        intro t ht
        have hex : ∃ k : ℕ, z k = t := hEsub ht
        dsimp only [idx]; rw [dif_pos hex]; exact Nat.find_spec hex
      let Bset : ℝ → Set ℝ := fun t =>
        { r : ℝ | 0 < r ∧ r ≤ 1 ∧
          |f t| * r ≤ ε / (2 : ℝ) ^ (idx t + 5) ∧
          ∀ s ∈ Set.Icc u v, |s - t| < r → |F s - F t| ≤ ε / (2 : ℝ) ^ (idx t + 5) }
      have hB_props : ∀ t ∈ Set.Icc u v,
          (Bset t).Nonempty ∧ BddAbove (Bset t) ∧
          0 < (1 / 2 : ℝ) * sSup (Bset t) := by
        intro t ht
        have ht_ab : t ∈ Set.Icc a b := ⟨le_trans hau ht.1, le_trans ht.2 hvb⟩
        have hcont_t : ContinuousWithinAt F (Set.Icc u v) t :=
          (hF_cont t ht_ab).mono (Set.Icc_subset_Icc hau hvb)
        have htol : (0 : ℝ) < ε / (2 : ℝ) ^ (idx t + 5) := by positivity
        obtain ⟨r₁, hr₁, hcr⟩ := Metric.continuousWithinAt_iff.mp hcont_t _ htol
        let r₀ := min 1 (min r₁ (ε / ((2 : ℝ) ^ (idx t + 5) * (|f t| + 1))))
        have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (lt_min hr₁ (by positivity))
        have hr₀_mem : r₀ ∈ Bset t := by
          refine ⟨hr₀_pos, min_le_left _ _, ?_, fun s hs hst => ?_⟩
          · have hr₀_le : r₀ ≤ ε / ((2 : ℝ) ^ (idx t + 5) * (|f t| + 1)) :=
              le_trans (min_le_right _ _) (min_le_right _ _)
            calc |f t| * r₀
                ≤ |f t| * (ε / ((2 : ℝ) ^ (idx t + 5) * (|f t| + 1))) :=
                  mul_le_mul_of_nonneg_left hr₀_le (abs_nonneg _)
              _ ≤ (|f t| + 1) * (ε / ((2 : ℝ) ^ (idx t + 5) * (|f t| + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = ε / (2 : ℝ) ^ (idx t + 5) := by
                  have h1 : (2 : ℝ) ^ (idx t + 5) ≠ 0 := by positivity
                  have h2 : |f t| + 1 ≠ 0 := by positivity
                  field_simp [h1, h2]
          · have hdist : dist s t < r₁ := by
              rw [Real.dist_eq]
              exact lt_of_lt_of_le hst (le_trans (min_le_right _ _) (min_le_left _ _))
            have h := hcr hs hdist
            rw [Real.dist_eq] at h
            exact le_of_lt h
        have hbdd : BddAbove (Bset t) := ⟨1, fun _ hr => hr.2.1⟩
        have hsup_ge : r₀ ≤ sSup (Bset t) := le_csSup hbdd hr₀_mem
        exact ⟨⟨r₀, hr₀_mem⟩, hbdd, by linarith⟩
      let δ : ℝ → ℝ := fun t =>
        if t ∈ E then (1 / 2 : ℝ) * sSup (Bset t) else (1 / 2 : ℝ) * sSup (Aset t)
      have hδ : TINT_DEF_00053_IsGauge u v δ := by
        intro t ht
        dsimp only [δ]
        split_ifs with hE
        · exact (hB_props t ht).2.2
        · exact (hA_props t ht hE).2.2
      refine ⟨δ, hδ, fun P tag hfine => ?_⟩
      rw [partition_telescope P F, show TINT_DEF_00003_riemannSum f P tag =
        ∑ i : Fin P.n, f (tag.ξ i) * P.width i from rfl, ← Finset.sum_sub_distrib]
      let err : Fin P.n → ℝ := fun i =>
        f (tag.ξ i) * P.width i - (F (P.rightPt i) - F (P.leftPt i))
      let I1 : Finset (Fin P.n) := Finset.univ.filter fun i => tag.ξ i ∉ E
      let I2 : Finset (Fin P.n) := Finset.univ.filter fun i => tag.ξ i ∈ E
      have hsplit : ∑ i : Fin P.n, |err i| = (∑ i ∈ I1, |err i|) + (∑ i ∈ I2, |err i|) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin P.n => tag.ξ i ∈ E),
            add_comm]
      have hI1_le : ∑ i ∈ I1, |err i| ≤ ε / 3 := by
        calc ∑ i ∈ I1, |err i|
            ≤ ∑ i ∈ I1, η * P.width i := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hnotE : tag.ξ i ∉ E := (Finset.mem_filter.mp hi).2
              have ht_mem : tag.ξ i ∈ Set.Icc u v := P.subinterval_subset_Icc i (tag.mem_sub i)
              have hp := hA_props (tag.ξ i) ht_mem hnotE
              have hlt_sup : δ (tag.ξ i) < sSup (Aset (tag.ξ i)) := by
                have hpos := hp.2.2; dsimp only [δ]; rw [if_neg hnotE]; linarith
              obtain ⟨rᵢ, hrᵢ_mem, hrᵢ_gt⟩ := exists_lt_of_lt_csSup hp.1 hlt_sup
              have hf := hfine i
              have hL_mem : P.leftPt i ∈ Set.Icc u v :=
                P.subinterval_subset_Icc i ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt i)⟩
              have hR_mem : P.rightPt i ∈ Set.Icc u v :=
                P.subinterval_subset_Icc i ⟨le_of_lt (P.leftPt_lt_rightPt i), le_rfl⟩
              have hest := hrᵢ_mem.2.2 (P.leftPt i) (P.rightPt i) hL_mem hR_mem
                (by linarith [hf.1, hrᵢ_gt]) (tag.mem_sub i).1 (tag.mem_sub i).2
                (by linarith [hf.2, hrᵢ_gt])
              dsimp only [err]; rwa [abs_sub_comm]
          _ ≤ ∑ i : Fin P.n, η * P.width i :=
              Finset.sum_le_univ_sum_of_nonneg fun i =>
                mul_nonneg (le_of_lt hη_pos) (le_of_lt (P.width_pos i))
          _ = η * ∑ i : Fin P.n, P.width i := (Finset.mul_sum _ _ _).symm
          _ = η * (v - u) := by rw [TINT_LEM_00003_sum_widths P]
          _ = ε / 3 := by dsimp only [η]; field_simp [ne_of_gt (sub_pos.mpr huv)]
      have hI2_le : ∑ i ∈ I2, |err i| ≤ ε / 2 := by
        by_cases hne : I2.Nonempty
        · let N : ℕ := I2.sup fun i => idx (tag.ξ i)
          have hmaps : ∀ i ∈ I2, idx (tag.ξ i) ∈ Finset.range (N + 1) := by
            intro i hi
            rw [Finset.mem_range]
            exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => idx (tag.ξ j)) hi)
          have hterm2 : ∀ i ∈ I2, |err i| ≤ ε / (2 : ℝ) ^ (idx (tag.ξ i) + 3) := by
            intro i hi
            have hmemE : tag.ξ i ∈ E := (Finset.mem_filter.mp hi).2
            have ht_mem : tag.ξ i ∈ Set.Icc u v := P.subinterval_subset_Icc i (tag.mem_sub i)
            have hp := hB_props (tag.ξ i) ht_mem
            have hlt_sup : δ (tag.ξ i) < sSup (Bset (tag.ξ i)) := by
              have hpos := hp.2.2; dsimp only [δ]; rw [if_pos hmemE]; linarith
            obtain ⟨rᵢ, hrᵢ_mem, hrᵢ_gt⟩ := exists_lt_of_lt_csSup hp.1 hlt_sup
            have hf := hfine i
            have hL_mem : P.leftPt i ∈ Set.Icc u v :=
              P.subinterval_subset_Icc i ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt i)⟩
            have hR_mem : P.rightPt i ∈ Set.Icc u v :=
              P.subinterval_subset_Icc i ⟨le_of_lt (P.leftPt_lt_rightPt i), le_rfl⟩
            have hdL : |P.leftPt i - tag.ξ i| < rᵢ := by
              rw [abs_lt]; constructor <;> linarith [hf.1, (tag.mem_sub i).1, hrᵢ_gt]
            have hdR : |P.rightPt i - tag.ξ i| < rᵢ := by
              rw [abs_lt]; constructor <;> linarith [hf.2, (tag.mem_sub i).2, hrᵢ_gt]
            have hFL := hrᵢ_mem.2.2.2 (P.leftPt i) hL_mem hdL
            have hFR := hrᵢ_mem.2.2.2 (P.rightPt i) hR_mem hdR
            have hw_lt : P.width i ≤ 2 * rᵢ := by
              dsimp only [TINT_DEF_00003_Partition.width]; linarith [hf.1, hf.2, hrᵢ_gt]
            have hfr : |f (tag.ξ i)| * rᵢ ≤ ε / (2 : ℝ) ^ (idx (tag.ξ i) + 5) := hrᵢ_mem.2.2.1
            have htri : |err i| ≤ |f (tag.ξ i)| * P.width i +
                |F (P.rightPt i) - F (tag.ξ i)| + |F (P.leftPt i) - F (tag.ξ i)| := by
              dsimp only [err]
              have hrew : f (tag.ξ i) * P.width i - (F (P.rightPt i) - F (P.leftPt i)) =
                  (f (tag.ξ i) * P.width i - (F (P.rightPt i) - F (tag.ξ i))) +
                  (F (P.leftPt i) - F (tag.ξ i)) := by ring
              rw [hrew]
              have h1 := abs_add_le
                (f (tag.ξ i) * P.width i - (F (P.rightPt i) - F (tag.ξ i)))
                (F (P.leftPt i) - F (tag.ξ i))
              have h2 := abs_sub (f (tag.ξ i) * P.width i) (F (P.rightPt i) - F (tag.ξ i))
              rw [abs_mul, abs_of_pos (P.width_pos i)] at h2
              linarith
            have hfp : |f (tag.ξ i)| * P.width i ≤ 2 * (ε / (2 : ℝ) ^ (idx (tag.ξ i) + 5)) := by
              have h1 := mul_le_mul_of_nonneg_left hw_lt (abs_nonneg (f (tag.ξ i)))
              linarith
            have h4eq : 4 * (ε / (2 : ℝ) ^ (idx (tag.ξ i) + 5)) =
                ε / (2 : ℝ) ^ (idx (tag.ξ i) + 3) := by
              have hp4 : (2 : ℝ) ^ (idx (tag.ξ i) + 5) = 4 * (2 : ℝ) ^ (idx (tag.ξ i) + 3) := by ring
              rw [hp4]
              have h2p : (2 : ℝ) ^ (idx (tag.ξ i) + 3) ≠ 0 := by positivity
              field_simp [h2p]
            linarith
          have hfiber_le : ∀ k ∈ Finset.range (N + 1),
              (∑ i ∈ I2.filter (fun i => idx (tag.ξ i) = k), |err i|) ≤
                2 * (ε / (2 : ℝ) ^ (k + 3)) := by
            intro k _
            have hcard : (I2.filter fun i => idx (tag.ξ i) = k).card ≤ 2 := by
              have hsub : I2.filter (fun i => idx (tag.ξ i) = k) ⊆
                  Finset.univ.filter fun i : Fin P.n => tag.ξ i = z k := by
                intro i hi
                rw [Finset.mem_filter] at hi ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                have hmemE : tag.ξ i ∈ E := (Finset.mem_filter.mp hi.1).2
                rw [← hi.2, hidx_eq (tag.ξ i) hmemE]
              exact le_trans (Finset.card_le_card hsub)
                ((TINT_PRO_00061_cut_and_multiplicity (hab := huv)).2.2 P tag (z k))
            calc ∑ i ∈ I2.filter (fun i => idx (tag.ξ i) = k), |err i|
                ≤ ∑ _i ∈ I2.filter (fun i => idx (tag.ξ i) = k), (ε / (2 : ℝ) ^ (k + 3)) :=
                  Finset.sum_le_sum fun i hi => by
                    have h1 := hterm2 i (Finset.mem_filter.mp hi).1
                    rwa [(Finset.mem_filter.mp hi).2] at h1
              _ = ((I2.filter fun i => idx (tag.ξ i) = k).card : ℝ) * (ε / (2 : ℝ) ^ (k + 3)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 2 * (ε / (2 : ℝ) ^ (k + 3)) := by
                  have hc : ((I2.filter fun i => idx (tag.ξ i) = k).card : ℝ) ≤ 2 := by
                    exact_mod_cast hcard
                  exact mul_le_mul_of_nonneg_right hc (by positivity)
          calc ∑ i ∈ I2, |err i|
              = ∑ k ∈ Finset.range (N + 1),
                  ∑ i ∈ I2.filter (fun i => idx (tag.ξ i) = k), |err i| := by
                rw [Finset.sum_fiberwise_of_maps_to hmaps]
            _ ≤ ∑ k ∈ Finset.range (N + 1), 2 * (ε / (2 : ℝ) ^ (k + 3)) :=
                Finset.sum_le_sum hfiber_le
            _ = (2 * ε) * ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (2 : ℝ) ^ (k + 3) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
            _ ≤ (2 * ε) * (1 / 4) :=
                mul_le_mul_of_nonneg_left (le_of_lt (geom_half_shift3_lt N)) (by positivity)
            _ = ε / 2 := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          linarith
      calc |∑ i : Fin P.n, err i|
          ≤ ∑ i : Fin P.n, |err i| := Finset.abs_sum_le_sum_abs _ _
        _ = (∑ i ∈ I1, |err i|) + (∑ i ∈ I2, |err i|) := hsplit
        _ ≤ ε / 3 + ε / 2 := add_le_add hI1_le hI2_le
        _ < ε := by linarith
  refine ⟨⟨_, hmain hab le_rfl le_rfl⟩, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · exact TINT_DEF_00054_hkIntegral_eq (hmain hax le_rfl hx.2)

/-- `TINT-THM-00070` Parte (1) (`choice-use: none`): inversión universal de toda derivada
finita en `[a, b]`. -/
theorem TINT_THM_00070_hk_ftc2 {a b : ℝ} (hab : a < b) {F F' : ℝ → ℝ}
    (hF_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt F (F' t) (Set.Icc a b) t) :
    TINT_DEF_00054_HKIntegrable a b F' ∧
    ∀ x ∈ Set.Icc a b, TINT_DEF_00054_hkIntegral a x F' = F x - F a :=
  TINT_THM_00070_hk_ftc2_countable_exceptional hab
    (fun t ht => (hF_deriv t ht).continuousWithinAt)
    (Or.inl rfl)
    (fun t ht _ => hF_deriv t ht)

/-! ## `TINT-COR-00023` — Corolario 13.6.2: Rescate de derivadas y escalera armónica (`AC_omega`) -/

/-- `TINT-COR-00023` Parte (1) (`choice-use: AC_omega`): rescate de la familia oscilante
`F'_{α,β}` para `1 < α ≤ β`, con valor exacto `sin 1` y fuera de `L¹([0, 1], λ₁)`. -/
theorem TINT_COR_00023_oscFamily_rescue {α β : ℝ} (hα : 1 < α) (hαβ : α ≤ β) :
    TINT_DEF_00054_HKIntegrable 0 1 (TINT_EXA_00006_oscFamilyDeriv α β) ∧
    TINT_DEF_00054_hkIntegral 0 1 (TINT_EXA_00006_oscFamilyDeriv α β) = TINT_DEF_00013_sin 1 ∧
    ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure
          (ofRealFun (TINT_EXA_00006_oscFamilyDeriv α β) x)
          (extIndicator (Set.Icc 0 1) x)) := by
  have hcls := (TINT_CEX_00033_oscFamily_classification (by linarith) (by linarith)).2.1 ⟨hα, hαβ⟩
  have hftc := TINT_THM_00070_hk_ftc2 zero_lt_one hcls.1
  have hF0 : TINT_EXA_00006_oscFamily α β 0 = 0 := by
    simp [TINT_EXA_00006_oscFamily]
  have hF1 : TINT_EXA_00006_oscFamily α β 1 = TINT_DEF_00013_sin 1 := by
    have hln := TINT_LEM_00011_ln_properties
    have hexp0 : TINT_LEM_00011_exp 0 = 1 := by
      have h := TINT_LEM_00011_exp_add 0 0; rw [add_zero] at h
      have hp := TINT_LEM_00011_exp_pos 0; nlinarith
    have hrp1 : ∀ p : ℝ, TINT_LEM_00011_rpow 1 p = 1 := fun p => by
      unfold TINT_LEM_00011_rpow; rw [if_pos zero_lt_one, hln.2.2.1, mul_zero]; exact hexp0
    unfold TINT_EXA_00006_oscFamily
    rw [if_pos zero_lt_one, hrp1 α, hrp1 (-β), one_mul]
  refine ⟨hftc.1, ?_, hcls.2.2.2.2.1⟩
  rw [hftc.2 1 ⟨zero_le_one, le_rfl⟩, hF1, hF0, sub_zero]

/-- `TINT-COR-00023` Parte (2) (`choice-use: AC_omega`): rescate de `G'` con singularidades
no numerables en el conjunto de Cantor, con valor exacto `0` y fuera de `L¹([0, 1], λ₁)`. -/
theorem TINT_COR_00023_cantorSingular_rescue :
    TINT_DEF_00054_HKIntegrable 0 1 TINT_CEX_00035_cantorSingularDeriv ∧
    TINT_DEF_00054_hkIntegral 0 1 TINT_CEX_00035_cantorSingularDeriv = 0 ∧
    ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure
          (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
          (extIndicator (Set.Icc 0 1) x)) := by
  have hsing := TINT_CEX_00035_uncountable_singularities
  have hftc := TINT_THM_00070_hk_ftc2 zero_lt_one hsing.1
  have h0_mem : (0 : ℝ) ∈ TINT_EXA_00003_cantorSet := by
    rw [TINT_EXA_00003_cantorSet]
    refine Set.mem_iInter.mpr fun m => ?_
    induction m with
    | zero => exact ⟨le_rfl, zero_le_one⟩
    | succ m ih => exact Or.inl ⟨0, ih, by norm_num⟩
  have h1_mem : (1 : ℝ) ∈ TINT_EXA_00003_cantorSet := by
    rw [TINT_EXA_00003_cantorSet]
    refine Set.mem_iInter.mpr fun m => ?_
    induction m with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ m ih => exact Or.inr ⟨1, ih, by norm_num⟩
  have hcantorLeft_bd : ∀ n j : ℕ, j < 2 ^ n →
      0 ≤ TINT_PRO_00015_cantorLeft n j ∧
      TINT_PRO_00015_cantorLeft n j + (1 / 3 : ℝ) ^ n ≤ 1 := by
    intro n; induction n with
    | zero =>
      intro j hj
      have : j = 0 := by omega
      subst this; norm_num [TINT_PRO_00015_cantorLeft]
    | succ n ih =>
      intro j hj
      dsimp only [TINT_PRO_00015_cantorLeft]
      split_ifs with hlt
      · obtain ⟨h1, h2⟩ := ih j hlt
        constructor
        · linarith
        · rw [pow_succ]; linarith
      · have hj' : j - 2 ^ n < 2 ^ n := by
          have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega
        obtain ⟨h1, h2⟩ := ih (j - 2 ^ n) hj'
        constructor
        · linarith
        · rw [pow_succ]; linarith
  have hG0 : TINT_CEX_00035_cantorSingularFun 0 = 0 := by
    unfold TINT_CEX_00035_cantorSingularFun
    rw [dif_neg]
    rintro ⟨⟨m, j⟩, h⟩
    have hbd := (hcantorLeft_bd m j.val j.isLt).1
    have hL : 0 < cantorGapLeft m j := by
      unfold cantorGapLeft
      have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ (m + 1) := by positivity
      linarith
    linarith [h.1]
  have hG1 : TINT_CEX_00035_cantorSingularFun 1 = 0 := by
    unfold TINT_CEX_00035_cantorSingularFun
    rw [dif_neg]
    rintro ⟨⟨m, j⟩, h⟩
    have hbd := (hcantorLeft_bd m j.val j.isLt).2
    have hR : cantorGapRight m j < 1 := by
      unfold cantorGapRight
      have hp : (1 / 3 : ℝ) ^ m = 3 * (1 / 3 : ℝ) ^ (m + 1) := by ring
      have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (m + 1) := by positivity
      linarith
    linarith [h.2]
  have hnotL1 : ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure
        (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
        (extIndicator (Set.Icc 0 1) x)) := by
    intro hL1
    have h0S : (0 : ℝ) ∈ TINT_DEF_00051_nonLocalL1Set (a := 0) (b := 1)
        TINT_CEX_00035_cantorSingularDeriv := hsing.2.2.2.2.1 (Or.inl h0_mem)
    have hloc : TINT_DEF_00051_IsLocallyL1At (a := 0) (b := 1)
        TINT_CEX_00035_cantorSingularDeriv 0 := by
      refine ⟨1, zero_lt_one, ?_⟩
      have heq_set : Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (0 - 1) (0 + 1) = Set.Ico 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioo, Set.mem_Ico]
        constructor
        · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_of_lt h2⟩, ⟨by linarith, by linarith⟩⟩
      have hI_meas : Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (0 - 1) (0 + 1) ∈
          TINT_DEF_00022_lebesgueSigma1D.sets :=
        TINT_DEF_00022_lebesgueSigma1D.inter_mem
          (TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki.lebesgue1D_Icc_mem_and_vol zero_le_one).1
          (lebesgue1D_Ioo_mem_and_vol (by norm_num)).1
      refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨?_, ?_⟩
      · have h_ind_eq :
            (fun x => TINT_CNV_00002_mulMeasure
              (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
              (extIndicator (Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (0 - 1) (0 + 1)) x)) =
            (fun x => TINT_CNV_00002_mulMeasure
              (TINT_CNV_00002_mulMeasure
                (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
                (extIndicator (Set.Icc 0 1) x))
              (extIndicator (Set.Ioo (0 - 1) (0 + 1)) x)) := by
          ext x
          by_cases h1 : x ∈ Set.Icc (0 : ℝ) 1 <;> by_cases h2 : x ∈ Set.Ioo (0 - 1) (0 + 1)
          · have h12 : x ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (0 - 1) (0 + 1) := ⟨h1, h2⟩
            rw [mulMeasure_indicator_pos h12, mulMeasure_indicator_pos h2, mulMeasure_indicator_pos h1]
          · rw [mulMeasure_indicator_neg (fun h => h2 h.2), mulMeasure_indicator_neg h2]
          · rw [mulMeasure_indicator_neg (fun h => h1 h.1), mulMeasure_indicator_pos h2, mulMeasure_indicator_neg h1]
          · rw [mulMeasure_indicator_neg (fun h => h1 h.1), mulMeasure_indicator_neg h2]
        rw [h_ind_eq]
        have hind_meas : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
            (extIndicator (Set.Ioo (0 - 1) (0 + 1))) := by
          intro c
          have hIoo_m : Set.Ioo (0 - 1 : ℝ) (0 + 1) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
            (lebesgue1D_Ioo_mem_and_vol (by norm_num)).1
          have hmem : ∀ x, TINT_DEF_00015_ExtReal.finite c <
              extIndicator (Set.Ioo (0 - 1 : ℝ) (0 + 1)) x ↔
              c < (if x ∈ Set.Ioo (0 - 1 : ℝ) (0 + 1) then (1 : ℝ) else 0) := fun x => by
            unfold extIndicator TINT_DEF_00024_indicator
            by_cases hx : x ∈ Set.Ioo (0 - 1 : ℝ) (0 + 1)
            · rw [if_pos hx, if_pos hx]; rfl
            · rw [if_neg hx, if_neg hx]; rfl
          by_cases h0 : c < 0
          · have h1 : c < 1 := by linarith
            have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite c <
                extIndicator (Set.Ioo (0 - 1 : ℝ) (0 + 1)) x } = Set.univ := by
              ext x; rw [Set.mem_setOf_eq, hmem]
              constructor
              · intro _; trivial
              · intro _; split_ifs <;> assumption
            rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
          · by_cases h1 : c < 1
            · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite c <
                  extIndicator (Set.Ioo (0 - 1 : ℝ) (0 + 1)) x } = Set.Ioo (0 - 1 : ℝ) (0 + 1) := by
                ext x; rw [Set.mem_setOf_eq, hmem]
                by_cases hx : x ∈ Set.Ioo (0 - 1 : ℝ) (0 + 1)
                · rw [if_pos hx]; exact ⟨fun _ => hx, fun _ => h1⟩
                · rw [if_neg hx]; exact ⟨fun h => absurd h h0, fun h => absurd h hx⟩
              rw [heq]; exact hIoo_m
            · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite c <
                  extIndicator (Set.Ioo (0 - 1 : ℝ) (0 + 1)) x } = ∅ := by
                ext x; rw [Set.mem_setOf_eq, hmem]; split_ifs
                · exact ⟨fun h => absurd h h1, False.elim⟩
                · exact ⟨fun h => absurd h h0, False.elim⟩
              rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
        exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hL1.1 hind_meas).2.2.1
      · refine lt_of_le_of_lt
          ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
            (fun x => extAbs (TINT_CNV_00002_mulMeasure
              (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
              (extIndicator (Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (0 - 1) (0 + 1)) x)))
            (fun x => extAbs (TINT_CNV_00002_mulMeasure
              (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
              (extIndicator (Set.Icc 0 1) x)))).1 fun x => ?_)
          ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hL1).2
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (0 - 1) (0 + 1)
        · rw [mulMeasure_indicator_pos hx, mulMeasure_indicator_pos hx.1]
        · rw [mulMeasure_indicator_neg hx,
              TratadoIntegracion.Chapter6.DominatedConvergence.extAbs_finite, abs_zero,
              ofReal_of_nonneg le_rfl, ← zero_def]
          exact TINT_DEF_00015_NNExtReal.zero_le _
    exact h0S.2 hloc
  refine ⟨hftc.1, ?_, hnotL1⟩
  rw [hftc.2 1 ⟨zero_le_one, le_rfl⟩, hG1, hG0, sub_zero]

/-! ### Colas alternadas de la serie armónica (para `TINT-COR-00023` Parte 3) -/

/-- Suma parcial par de la cola armónica alternada a partir de `k + 2`. -/
private noncomputable def altTailEven (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j / ((k + j : ℕ) + 2 : ℝ)

/-- Suma parcial impar de la cola armónica alternada a partir de `k + 2`. -/
private noncomputable def altTailOdd (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j / ((k + j : ℕ) + 2 : ℝ)

/-- Cola alternada positiva `1/(k+2) - 1/(k+3) + 1/(k+4) - ...`. -/
private noncomputable def altTail (k : ℕ) : ℝ :=
  sSup (Set.range (altTailEven k))

private lemma altTail_props (k : ℕ) :
    0 ≤ altTail k ∧
    altTail k ≤ 1 / ((k : ℝ) + 2) ∧
    altTail k = 1 / ((k : ℝ) + 2) - altTail (k + 1) ∧
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / ((k + j : ℕ) + 2 : ℝ))
      atTop (𝓝 (altTail k)) := by
  let s : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / ((k + j : ℕ) + 2 : ℝ)
  have heven_mono : Monotone (altTailEven k) := by
    refine monotone_nat_of_le_succ fun m => ?_
    dsimp only [altTailEven]
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, h1]; ring
    rw [h1, h2]
    have hle : 1 / ((k + (2 * m + 1) : ℕ) + 2 : ℝ) ≤ 1 / ((k + 2 * m : ℕ) + 2 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    ring_nf at hle ⊢; linarith
  have hodd_anti : Antitone (altTailOdd k) := by
    refine antitone_nat_of_succ_le fun m => ?_
    dsimp only [altTailOdd]
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
    have h2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, h1]; ring
    rw [h1, h2]
    have hle : 1 / ((k + (2 * m + 2) : ℕ) + 2 : ℝ) ≤ 1 / ((k + (2 * m + 1) : ℕ) + 2 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    ring_nf at hle ⊢; linarith
  have heven_le_odd : ∀ m : ℕ, altTailEven k m ≤ altTailOdd k m := fun m => by
    dsimp only [altTailEven, altTailOdd]; rw [Finset.sum_range_succ]
    have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    rw [h1]; linarith [show (0 : ℝ) < 1 / ((k + 2 * m : ℕ) + 2 : ℝ) by positivity]
  have heven_bdd : ∀ m : ℕ, altTailEven k m ≤ 1 / ((k : ℝ) + 2) := fun m => by
    have h1 := heven_le_odd m
    have h2 := hodd_anti (Nat.zero_le m)
    have h0 : altTailOdd k 0 = 1 / ((k : ℝ) + 2) := by simp [altTailOdd]
    linarith
  have hBdd : BddAbove (Set.range (altTailEven k)) := ⟨1 / ((k : ℝ) + 2), by rintro _ ⟨m, rfl⟩; exact heven_bdd m⟩
  have h0_le : 0 ≤ altTail k :=
    le_trans (by simp [altTailEven]) (le_csSup hBdd ⟨0, rfl⟩)
  have hle_c0 : altTail k ≤ 1 / ((k : ℝ) + 2) :=
    csSup_le ⟨altTailEven k 0, 0, rfl⟩ (by rintro _ ⟨m, rfl⟩; exact heven_bdd m)
  have heven_lim : Tendsto (altTailEven k) atTop (𝓝 (altTail k)) := by
    simpa [altTail, sSup_range] using tendsto_atTop_ciSup heven_mono hBdd
  have hodd_lim : Tendsto (altTailOdd k) atTop (𝓝 (altTail k)) := by
    have hdiff : altTailOdd k = fun m => altTailEven k m + 1 / ((k + 2 * m : ℕ) + 2 : ℝ) := by
      ext m; dsimp only [altTailOdd, altTailEven]; rw [Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
      rw [h1]
    rw [hdiff]
    have ht0 : Tendsto (fun m : ℕ => 1 / ((k + 2 * m : ℕ) + 2 : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun m => by positivity) (fun m => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    simpa using heven_lim.add ht0
  have hs_lim : Tendsto s atTop (𝓝 (altTail k)) := by
    rw [Metric.tendsto_atTop] at heven_lim hodd_lim ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := heven_lim ε hε
    obtain ⟨N₂, hN₂⟩ := hodd_lim ε hε
    refine ⟨2 * max N₁ N₂ + 1, fun n hn => ?_⟩
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega]; exact hN₁ m (by omega)
    · exact hN₂ m (by omega)
  have hrec : altTail k = 1 / ((k : ℝ) + 2) - altTail (k + 1) := by
    have hs_shift : ∀ n : ℕ, s (n + 1) = 1 / ((k : ℝ) + 2) -
        ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / ((k + 1 + j : ℕ) + 2 : ℝ) := by
      intro n
      dsimp only [s]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.add_zero]
      have hsum_neg : (∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) / ((k + (j + 1) : ℕ) + 2 : ℝ)) =
          -(∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / ((k + 1 + j : ℕ) + 2 : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ, show k + (j + 1) = k + 1 + j by omega]; ring
      rw [hsum_neg]; ring
    have heven_next : Monotone (altTailEven (k + 1)) := by
      refine monotone_nat_of_le_succ fun m => ?_
      dsimp only [altTailEven]
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
      have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, h1]; ring
      rw [h1, h2]
      have hle : 1 / ((k + 1 + (2 * m + 1) : ℕ) + 2 : ℝ) ≤ 1 / ((k + 1 + 2 * m : ℕ) + 2 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      ring_nf at hle ⊢; linarith
    have hodd_next_anti : Antitone (altTailOdd (k + 1)) := by
      refine antitone_nat_of_succ_le fun m => ?_
      dsimp only [altTailOdd]
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
      have h2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
        rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, h1]; ring
      rw [h1, h2]
      have hle : 1 / ((k + 1 + (2 * m + 2) : ℕ) + 2 : ℝ) ≤ 1 / ((k + 1 + (2 * m + 1) : ℕ) + 2 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      ring_nf at hle ⊢; linarith
    have hbdd_next : BddAbove (Set.range (altTailEven (k + 1))) :=
      ⟨1 / ((k + 1 : ℝ) + 2), by
        rintro _ ⟨m, rfl⟩
        have h1 : altTailEven (k + 1) m ≤ altTailOdd (k + 1) m := by
          dsimp only [altTailEven, altTailOdd]; rw [Finset.sum_range_succ]
          rw [show (-1 : ℝ) ^ (2 * m) = 1 by simp [pow_mul]]
          linarith [show (0 : ℝ) < 1 / ((k + 1 + 2 * m : ℕ) + 2 : ℝ) by positivity]
        have h2 := hodd_next_anti (Nat.zero_le m)
        have h0 : altTailOdd (k + 1) 0 = 1 / ((k + 1 : ℝ) + 2) := by simp [altTailOdd]
        linarith⟩
    have hlim_next_even : Tendsto (altTailEven (k + 1)) atTop (𝓝 (altTail (k + 1))) := by
      simpa [altTail, sSup_range] using tendsto_atTop_ciSup heven_next hbdd_next
    have hlim_lhs : Tendsto (fun m : ℕ => s (2 * m + 1)) atTop (𝓝 (altTail k)) := hodd_lim
    have hlim_rhs : Tendsto (fun m : ℕ => 1 / ((k : ℝ) + 2) - altTailEven (k + 1) m)
        atTop (𝓝 (1 / ((k : ℝ) + 2) - altTail (k + 1))) :=
      tendsto_const_nhds.sub hlim_next_even
    have heq_seq : (fun m : ℕ => s (2 * m + 1)) =
        fun m : ℕ => 1 / ((k : ℝ) + 2) - altTailEven (k + 1) m := by
      ext m; exact hs_shift (2 * m)
    rw [heq_seq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  exact ⟨h0_le, hle_c0, hrec, hs_lim⟩

/-- Identidad exacta `altTail 0 = 1 - ln 2` (vía `TINT_THM_00010_ftc2` y geométrica). -/
private lemma altTail_zero_eq : altTail 0 = 1 - TINT_LEM_00011_ln 2 := by
  have hln := TINT_LEM_00011_ln_properties
  have hpow_d : ∀ (m : ℕ) (t : ℝ), HasDerivAt (fun x : ℝ => x ^ m) ((m : ℝ) * t ^ (m - 1)) t := by
    intro m t; induction m with
    | zero => simp [hasDerivAt_const]
    | succ m ih =>
      rw [show (fun x : ℝ => x ^ (m + 1)) = fun x => x ^ m * x by ext x; rw [pow_succ]]
      exact (ih.mul (hasDerivAt_id t)).congr_deriv (by
        cases m with
        | zero => simp
        | succ m =>
          have h1 : (m + 1) - 1 = m := by omega
          have h2 : (m + 1 + 1) - 1 = m + 1 := by omega
          rw [h1, h2, pow_succ]
          change ((m + 1 : ℕ) : ℝ) * t ^ m * t + t ^ (m + 1) * 1 =
            ((m + 1 + 1 : ℕ) : ℝ) * (t ^ m * t)
          push_cast; rw [pow_succ]; ring)
  have hbound : ∀ M : ℕ,
      |TINT_LEM_00011_ln 2 - ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n / ((n : ℝ) + 1)| ≤
        1 / ((M : ℝ) + 1) := by
    intro M
    let f1 : ℝ → ℝ := fun t => 1 / (1 + t)
    let f2 : ℝ → ℝ := fun t => ∑ n ∈ Finset.range M, (-t) ^ n
    let f3 : ℝ → ℝ := fun t => (-t) ^ M / (1 + t)
    have h1c : ContinuousOn f1 (Set.Icc 0 1) :=
      continuousOn_const.div (continuous_const.add continuous_id).continuousOn fun t ht => by linarith [ht.1]
    have h2c : ContinuousOn f2 (Set.Icc 0 1) :=
      (continuous_finsetSum _ fun n _ => continuous_neg.pow n).continuousOn
    have h3c : ContinuousOn f3 (Set.Icc 0 1) :=
      (continuous_neg.pow M).continuousOn.div (continuous_const.add continuous_id).continuousOn
        fun t ht => by linarith [ht.1]
    have h1r := (TINT_THM_00008_continuous_integrable zero_lt_one h1c).1
    have h2r := (TINT_THM_00008_continuous_integrable zero_lt_one h2c).1
    have h3r := (TINT_THM_00008_continuous_integrable zero_lt_one h3c).1
    have hI1 : TINT_NOT_00002_integral zero_lt_one f1 = TINT_LEM_00011_ln 2 := by
      have hftc := TINT_THM_00010_ftc2 h1r
        (fun t ht => ((hln.2.2.2.2.2 (1 + t) (by linarith [ht.1])).comp t
          ((hasDerivAt_id t).const_add 1)).continuousAt.continuousWithinAt)
        (fun t ht => ((hln.2.2.2.2.2 (1 + t) (by linarith [ht.1])).comp t
          ((hasDerivAt_id t).const_add 1)).congr_deriv (by simp [f1, one_div]))
      rw [hftc]
      change TINT_LEM_00011_ln (1 + 1) - TINT_LEM_00011_ln (1 + 0) = _
      rw [show (1 : ℝ) + 1 = 2 by norm_num, add_zero, hln.2.2.1, sub_zero]
    have hI2 : TINT_NOT_00002_integral zero_lt_one f2 =
        ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
      let P : ℝ → ℝ := fun t => ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * t ^ (n + 1) / ((n : ℝ) + 1)
      have hPd : ∀ t : ℝ, HasDerivAt P (f2 t) t := fun t =>
        HasDerivAt.fun_sum (u := Finset.range M) fun n _ =>
          (((hpow_d (n + 1) t).const_mul ((-1 : ℝ) ^ n)).div_const ((n : ℝ) + 1)).congr_deriv (by
            have hn : (n : ℝ) + 1 ≠ 0 := by positivity
            change (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) * t ^ n) / ((n : ℝ) + 1) = (-t) ^ n
            rw [Nat.cast_add, Nat.cast_one, show -t = (-1 : ℝ) * t by ring, mul_pow]
            field_simp [hn])
      have hftc := TINT_THM_00010_ftc2 h2r (fun t _ => (hPd t).continuousAt.continuousWithinAt)
        (fun t _ => hPd t)
      rw [hftc]
      unfold TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_NOT_00001_evalBar
      simp [P]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, f1 t - f2 t = f3 t := fun t ht => by
      dsimp only [f1, f2, f3]
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have hmul : ∀ m : ℕ, (1 + t) * ∑ n ∈ Finset.range m, (-t) ^ n = 1 - (-t) ^ m := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      specialize hmul M
      field_simp [hpos.ne']; linarith
    have hIeq : TINT_NOT_00002_integral zero_lt_one f1 - TINT_NOT_00002_integral zero_lt_one f2 =
        TINT_NOT_00002_integral zero_lt_one f3 := by
      have h23 := TINT_PRO_00010_add h2r h3r
      have h1_eq : TINT_NOT_00002_integral zero_lt_one f1 =
          TINT_NOT_00002_integral zero_lt_one (fun t => f2 t + f3 t) := by
        have hdiff_r := (TINT_PRO_00010_add h1r (TINT_PRO_00010_smul h23.1 (-1)).1).1
        have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, f1 t + (-1) * (f2 t + f3 t) = 0 := fun t ht => by
          linarith [hpt t ht]
        have hbd := TINT_PRO_00010_bounds hdiff_r (fun t ht => by rw [hz t ht]; exact ⟨le_rfl, le_rfl⟩)
        have h0_le : 0 ≤ TINT_NOT_00002_integral zero_lt_one (fun t => f1 t + (-1) * (f2 t + f3 t)) := by
          simpa using hbd.1
        have hle_0 : TINT_NOT_00002_integral zero_lt_one (fun t => f1 t + (-1) * (f2 t + f3 t)) ≤ 0 := by
          simpa using hbd.2
        have hlin := (TINT_PRO_00010_add h1r (TINT_PRO_00010_smul h23.1 (-1)).1).2
        linarith [hlin, (TINT_PRO_00010_smul h23.1 (-1)).2]
      linarith [h1_eq, h23.2]
    rw [← hI1, ← hI2, hIeq]
    have htm_r := (TINT_THM_00008_continuous_integrable zero_lt_one (continuous_pow M).continuousOn).1
    have htm_val : TINT_NOT_00002_integral zero_lt_one (fun t : ℝ => t ^ M) = 1 / ((M : ℝ) + 1) := by
      have hftc := TINT_THM_00010_ftc2 htm_r
        (((continuous_pow (M + 1)).div_const ((M : ℝ) + 1)).continuousOn)
        (fun t _ => ((hpow_d (M + 1) t).div_const ((M : ℝ) + 1)).congr_deriv (by
          have : (M : ℝ) + 1 ≠ 0 := by positivity
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [this]))
      rw [hftc]
      unfold TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_NOT_00001_evalBar
      simp [one_div]
    have h3abs := TINT_PRO_00010_abs h3r
    have hmono := TINT_PRO_00010_mono h3abs.1 htm_r (fun t ht => by
      dsimp only [f3]
      rw [abs_div, abs_pow, abs_neg, abs_of_nonneg ht.1, abs_of_pos (by linarith [ht.1])]
      exact div_le_self (pow_nonneg ht.1 M) (by linarith [ht.1]))
    linarith [h3abs.2, htm_val]
  have hlim_alt : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, (-1 : ℝ) ^ n / ((n : ℝ) + 1))
      atTop (𝓝 (TINT_LEM_00011_ln 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun M hM => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    refine lt_of_le_of_lt (hbound M) ?_
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hM))
    linarith
  have hlim_tail : Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j / ((0 + j : ℕ) + 2 : ℝ))
      atTop (𝓝 (altTail 0)) := (altTail_props 0).2.2.2
  have hrel : (fun M : ℕ => ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j / ((0 + j : ℕ) + 2 : ℝ)) =
      fun M : ℕ => 1 - ∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
    ext M
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.cast_zero, zero_add, div_one]
    have hneg : (∑ j ∈ Finset.range M, (-1 : ℝ) ^ (j + 1) / (((j + 1 : ℕ) : ℝ) + 1)) =
        -(∑ j ∈ Finset.range M, (-1 : ℝ) ^ j / ((0 + j : ℕ) + 2 : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; push_cast
      have : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
      rw [this]; ring_nf
    rw [hneg]; ring
  rw [hrel] at hlim_tail
  have hlim_rhs : Tendsto (fun M : ℕ => 1 - ∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n / ((n : ℝ) + 1))
      atTop (𝓝 (1 - TINT_LEM_00011_ln 2)) :=
    tendsto_const_nhds.sub (hlim_alt.comp (tendsto_add_atTop_nat 1))
  exact tendsto_nhds_unique hlim_tail hlim_rhs

/-- `TINT-COR-00023` Parte (3) (`choice-use: AC_omega`): rescate de la escalera armónica
alternada con valor exacto `1 - ln 2` y fuera de `L¹([0, 1], λ₁)`. -/
theorem TINT_COR_00023_harmonicStaircase_rescue :
    TINT_DEF_00054_HKIntegrable 0 1 harmonicStaircase ∧
    TINT_DEF_00054_hkIntegral 0 1 harmonicStaircase = 1 - TINT_LEM_00011_ln 2 ∧
    ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure
          (ofRealFun harmonicStaircase x)
          (extIndicator (Set.Icc 0 1) x)) := by
  let S : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * altTail k
  have hS_abs : ∀ k : ℕ, |S k| ≤ 1 / ((k : ℝ) + 2) := fun k => by
    dsimp only [S]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (altTail_props k).1]
    exact (altTail_props k).2.1
  have hS_rec : ∀ k : ℕ, S k = S (k + 1) + (-1 : ℝ) ^ k / ((k : ℝ) + 2) := fun k => by
    dsimp only [S]
    rw [(altTail_props k).2.2.1, pow_succ]
    ring
  have hS0 : S 0 = 1 - TINT_LEM_00011_ln 2 := by
    dsimp only [S]; simp [altTail_zero_eq]
  -- Primitiva continua lineal a trozos H en [0, 1]
  let H : ℝ → ℝ := fun x =>
    if 0 < x ∧ x ≤ 1 then
      let k := Nat.floor (1 / x) - 1
      S (k + 1) + (-1 : ℝ) ^ k * ((k : ℝ) + 1) * (x - 1 / ((k : ℝ) + 2))
    else 0
  have hfl_bounds : ∀ {k : ℕ} {x : ℝ},
      1 / ((k : ℝ) + 2) < x → x ≤ 1 / ((k : ℝ) + 1) →
      (0 < x ∧ x ≤ 1) ∧ Nat.floor (1 / x) - 1 = k := by
    intro k x h1 h2
    have hx_pos : 0 < x := lt_trans (by positivity) h1
    have hx_le1 : x ≤ 1 := le_trans h2 (div_le_self zero_le_one (by linarith))
    have hfl : Nat.floor (1 / x) = k + 1 := by
      rw [Nat.floor_eq_iff (div_nonneg zero_le_one (le_of_lt hx_pos))]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hx_pos]; push_cast
        have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
        have hcan : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp
        linarith
      · push_cast
        have hm := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (k : ℝ) + 2)
        have hcan : ((k : ℝ) + 2) * (1 / ((k : ℝ) + 2)) = 1 := by field_simp
        have hd : 1 / x < (k : ℝ) + 2 := (div_lt_iff₀ hx_pos).mpr (by linarith)
        linarith
    exact ⟨⟨hx_pos, hx_le1⟩, by omega⟩
  have hH_piece : ∀ {k : ℕ} {x : ℝ},
      1 / ((k : ℝ) + 2) < x → x ≤ 1 / ((k : ℝ) + 1) →
      H x = S (k + 1) + (-1 : ℝ) ^ k * ((k : ℝ) + 1) * (x - 1 / ((k : ℝ) + 2)) := by
    intro k x h1 h2
    obtain ⟨hx, hfl⟩ := hfl_bounds h1 h2
    dsimp only [H]; rw [if_pos hx, hfl]
  have hf_piece : ∀ {k : ℕ} {x : ℝ},
      1 / ((k : ℝ) + 2) < x → x ≤ 1 / ((k : ℝ) + 1) →
      harmonicStaircase x = (-1 : ℝ) ^ k * ((k : ℝ) + 1) := by
    intro k x h1 h2
    obtain ⟨hx, hfl⟩ := hfl_bounds h1 h2
    unfold harmonicStaircase
    simp only [hx.1, hx.2, Set.mem_Ioc, and_self, if_true]
    have hfl' : Nat.floor (1 / x) = k + 1 := by
      have : 1 ≤ Nat.floor (1 / x) := Nat.le_floor (by rw [Nat.cast_one, one_le_div hx.1]; exact hx.2)
      omega
    rw [hfl']; push_cast; simp
  have hH_at_node : ∀ k : ℕ, H (1 / ((k : ℝ) + 1)) = S k := fun k => by
    have h1 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    rw [hH_piece h1 le_rfl, hS_rec k]
    have hdiff : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 1 / ((k : ℝ) + 2) := by
      have h1' : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2' : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1', h2']; ring
    rw [mul_assoc, hdiff]; ring
  have hH0 : H 0 = 0 := by simp [H]
  have hH1 : H 1 = 1 - TINT_LEM_00011_ln 2 := by
    have h := hH_at_node 0
    simp only [Nat.cast_zero, zero_add, div_one] at h
    rw [h, hS0]
  -- Conjunto excepcional numerable E = {0} ∪ {1/(k+1) | k : ℕ}
  let z : ℕ → ℝ := fun n => if n = 0 then 0 else 1 / ((n : ℝ))
  let E : Set ℝ := Set.range z
  have hH_cont : ContinuousOn H (Set.Icc 0 1) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨ε, hε, fun y hy hdist => ?_⟩
      rw [Real.dist_eq, hH0, sub_zero]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1] at hdist
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · rw [hH0, abs_zero]; exact hε
      · let k := Nat.floor (1 / y) - 1
        have hfl_ge1 : 1 ≤ Nat.floor (1 / y) := Nat.le_floor (by rw [Nat.cast_one, one_le_div hy_pos]; exact hy.2)
        have hfl_eq : Nat.floor (1 / y) = k + 1 := by omega
        have hlo_y : 1 / ((k : ℝ) + 2) < y := by
          have h := Nat.lt_floor_add_one (1 / y)
          rw [hfl_eq] at h; push_cast at h
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
          have := (div_lt_iff₀ hy_pos).mp h
          linarith
        have hhi_y : y ≤ 1 / ((k : ℝ) + 1) := by
          have h := Nat.floor_le (div_nonneg zero_le_one (le_of_lt hy_pos))
          rw [hfl_eq] at h; push_cast at h
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have := (le_div_iff₀ hy_pos).mp h
          linarith
        have hHy := hH_piece hlo_y hhi_y
        let lam : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 2) * (y - 1 / ((k : ℝ) + 2))
        have hlam0 : 0 ≤ lam := mul_nonneg (by positivity) (by linarith)
        have hlam1 : lam ≤ 1 := by
          have hm : y - 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by linarith
          calc lam ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
                mul_le_mul_of_nonneg_left hm (by positivity)
            _ = 1 := by
                have h1' : (k : ℝ) + 1 ≠ 0 := by positivity
                have h2' : (k : ℝ) + 2 ≠ 0 := by positivity
                field_simp [h1', h2']; ring
        have hconv : H y = (1 - lam) * S (k + 1) + lam * S k := by
          rw [hHy, hS_rec k]
          dsimp only [lam]
          have h2' : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp [h2']; ring
        have habs_y : |H y| ≤ 1 / ((k : ℝ) + 2) := by
          rw [hconv]
          calc |(1 - lam) * S (k + 1) + lam * S k|
              ≤ (1 - lam) * |S (k + 1)| + lam * |S k| := by
                calc _ ≤ |(1 - lam) * S (k + 1)| + |lam * S k| := abs_add_le _ _
                  _ = (1 - lam) * |S (k + 1)| + lam * |S k| := by
                      rw [abs_mul (1 - lam), abs_mul lam, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
            _ ≤ (1 - lam) * (1 / ((k : ℝ) + 2)) + lam * (1 / ((k : ℝ) + 2)) := by
                apply add_le_add
                · apply mul_le_mul_of_nonneg_left _ (by linarith)
                  refine le_trans (hS_abs (k + 1)) ?_
                  exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
                · exact mul_le_mul_of_nonneg_left (hS_abs k) hlam0
            _ = 1 / ((k : ℝ) + 2) := by ring
        linarith
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      let k := Nat.floor (1 / x) - 1
      have hfl_ge1 : 1 ≤ Nat.floor (1 / x) := Nat.le_floor (by rw [Nat.cast_one, one_le_div hx_pos]; exact hx.2)
      have hfl_eq : Nat.floor (1 / x) = k + 1 := by omega
      have hlo_x : 1 / ((k : ℝ) + 2) < x := by
        have h := Nat.lt_floor_add_one (1 / x); rw [hfl_eq] at h; push_cast at h
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        linarith [(div_lt_iff₀ hx_pos).mp h]
      have hhi_x : x ≤ 1 / ((k : ℝ) + 1) := by
        have h := Nat.floor_le (div_nonneg zero_le_one (le_of_lt hx_pos)); rw [hfl_eq] at h; push_cast at h
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        linarith [(le_div_iff₀ hx_pos).mp h]
      rcases eq_or_lt_of_le hhi_x with hx_node | hx_int
      · -- x = 1 / (k + 1): continuidad bilateral (o izquierda si k = 0)
        rw [hx_node, hH_at_node k]
        cases k with
        | zero =>
          let r := min (1 / 2 : ℝ) (ε / 2)
          refine ⟨r, by positivity, fun y hy hdist => ?_⟩
          rw [Real.dist_eq, abs_lt] at hdist ⊢
          have h1y : 1 / (((0 : ℕ) : ℝ) + 2) < y := by
            have : r ≤ 1 / 2 := min_le_left _ _
            simp only [Nat.cast_zero, zero_add, div_one] at hdist ⊢
            linarith
          have h2y : y ≤ 1 / (((0 : ℕ) : ℝ) + 1) := by simpa [Nat.cast_zero] using hy.2
          rw [hH_piece h1y h2y, hS_rec 0]
          have hdiff : S 1 + (-1 : ℝ) ^ 0 * (((0 : ℕ) : ℝ) + 1) * (y - 1 / (((0 : ℕ) : ℝ) + 2)) -
              (S 1 + (-1 : ℝ) ^ 0 / (((0 : ℕ) : ℝ) + 2)) = y - 1 := by simp; ring
          rw [hdiff]
          simp only [Nat.cast_zero, zero_add, div_one] at hdist
          have : r ≤ ε / 2 := min_le_right _ _
          constructor <;> linarith
        | succ k' =>
          have hlo_gap : 1 / ((k' : ℝ) + 3) < 1 / ((k' : ℝ) + 2) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
          have hhi_gap : 1 / ((k' : ℝ) + 2) < 1 / ((k' : ℝ) + 1) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
          let r := min (min (1 / ((k' : ℝ) + 2) - 1 / ((k' : ℝ) + 3))
                            (1 / ((k' : ℝ) + 1) - 1 / ((k' : ℝ) + 2)))
                       (ε / ((k' : ℝ) + 3))
          refine ⟨r, lt_min (lt_min (sub_pos.mpr hlo_gap) (sub_pos.mpr hhi_gap)) (by positivity),
            fun y hy hdist => ?_⟩
          rw [Real.dist_eq, abs_lt] at hdist
          have hnode_eq : 1 / (((k' + 1 : ℕ) : ℝ) + 1) = 1 / ((k' : ℝ) + 2) := by push_cast; ring
          rw [hnode_eq] at hdist
          rw [Real.dist_eq]
          by_cases hyle : y ≤ 1 / ((k' : ℝ) + 2)
          · have h1y : 1 / (((k' + 1 : ℕ) : ℝ) + 2) < y := by
              have hr1 : r ≤ 1 / ((k' : ℝ) + 2) - 1 / ((k' : ℝ) + 3) :=
                le_trans (min_le_left _ _) (min_le_left _ _)
              rw [show (((k' + 1 : ℕ) : ℝ) + 2) = (k' : ℝ) + 3 by push_cast; ring]
              linarith
            have h2y : y ≤ 1 / (((k' + 1 : ℕ) : ℝ) + 1) := by
              rw [show (((k' + 1 : ℕ) : ℝ) + 1) = (k' : ℝ) + 2 by push_cast; ring]
              linarith
            rw [hH_piece h1y h2y, hS_rec (k' + 1)]
            have hdiff :
                S (k' + 1 + 1) + (-1 : ℝ) ^ (k' + 1) * (((k' + 1 : ℕ) : ℝ) + 1) *
                    (y - 1 / (((k' + 1 : ℕ) : ℝ) + 2)) -
                  (S (k' + 1 + 1) + (-1 : ℝ) ^ (k' + 1) / (((k' + 1 : ℕ) : ℝ) + 2)) =
                (-1 : ℝ) ^ (k' + 1) * ((k' : ℝ) + 2) * (y - 1 / ((k' : ℝ) + 2)) := by
              have hc : (k' : ℝ) + 2 ≠ 0 := by positivity
              push_cast; field_simp [hc]; ring
            rw [hdiff, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos (by positivity : (0 : ℝ) < (k' : ℝ) + 2)]
            have hr3 : r ≤ ε / ((k' : ℝ) + 3) := min_le_right _ _
            have hdy : |y - 1 / ((k' : ℝ) + 2)| < ε / ((k' : ℝ) + 3) :=
              lt_of_lt_of_le (abs_lt.mpr hdist) hr3
            calc ((k' : ℝ) + 2) * |y - 1 / ((k' : ℝ) + 2)|
                ≤ ((k' : ℝ) + 2) * (ε / ((k' : ℝ) + 3)) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hdy) (by positivity)
              _ < ((k' : ℝ) + 3) * (ε / ((k' : ℝ) + 3)) :=
                  mul_lt_mul_of_pos_right (by linarith) (by positivity)
              _ = ε := by field_simp [show (k' : ℝ) + 3 ≠ 0 by positivity]
          · have h1y : 1 / ((k' : ℝ) + 2) < y := lt_of_not_ge hyle
            have h2y : y ≤ 1 / ((k' : ℝ) + 1) := by
              have hr2 : r ≤ 1 / ((k' : ℝ) + 1) - 1 / ((k' : ℝ) + 2) :=
                le_trans (min_le_left _ _) (min_le_right _ _)
              linarith
            rw [hH_piece h1y h2y]
            have hdiff : S (k' + 1) + (-1 : ℝ) ^ k' * ((k' : ℝ) + 1) * (y - 1 / ((k' : ℝ) + 2)) -
                S (k' + 1) = (-1 : ℝ) ^ k' * ((k' : ℝ) + 1) * (y - 1 / ((k' : ℝ) + 2)) := by ring
            rw [hdiff, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos (by positivity : (0 : ℝ) < (k' : ℝ) + 1)]
            have hr3 : r ≤ ε / ((k' : ℝ) + 3) := min_le_right _ _
            have hdy : |y - 1 / ((k' : ℝ) + 2)| < ε / ((k' : ℝ) + 3) :=
              lt_of_lt_of_le (abs_lt.mpr hdist) hr3
            calc ((k' : ℝ) + 1) * |y - 1 / ((k' : ℝ) + 2)|
                ≤ ((k' : ℝ) + 1) * (ε / ((k' : ℝ) + 3)) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hdy) (by positivity)
              _ < ((k' : ℝ) + 3) * (ε / ((k' : ℝ) + 3)) :=
                  mul_lt_mul_of_pos_right (by linarith) (by positivity)
              _ = ε := by field_simp [show (k' : ℝ) + 3 ≠ 0 by positivity]
      · -- x ∈ (1/(k+2), 1/(k+1)): H es afín cerca de x
        let r := min (min (x - 1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1) - x)) (ε / ((k : ℝ) + 2))
        refine ⟨r, lt_min (lt_min (sub_pos.mpr hlo_x) (sub_pos.mpr hx_int)) (by positivity),
          fun y _ hdist => ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have h1y : 1 / ((k : ℝ) + 2) < y := by
          have hr1 : r ≤ x - 1 / ((k : ℝ) + 2) :=
            le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        have h2y : y ≤ 1 / ((k : ℝ) + 1) := by
          have hr2 : r ≤ 1 / ((k : ℝ) + 1) - x :=
            le_trans (min_le_left _ _) (min_le_right _ _)
          linarith
        rw [Real.dist_eq, hH_piece h1y h2y, hH_piece hlo_x hhi_x]
        have hdiff : S (k + 1) + (-1 : ℝ) ^ k * ((k : ℝ) + 1) * (y - 1 / ((k : ℝ) + 2)) -
            (S (k + 1) + (-1 : ℝ) ^ k * ((k : ℝ) + 1) * (x - 1 / ((k : ℝ) + 2))) =
            (-1 : ℝ) ^ k * ((k : ℝ) + 1) * (y - x) := by ring
        rw [hdiff, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have hdy : |y - x| < ε / ((k : ℝ) + 2) :=
          lt_of_lt_of_le (abs_lt.mpr hdist) (min_le_right _ _)
        calc ((k : ℝ) + 1) * |y - x|
            ≤ ((k : ℝ) + 1) * (ε / ((k : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hdy) (by positivity)
          _ < ((k : ℝ) + 2) * (ε / ((k : ℝ) + 2)) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε := by field_simp [show (k : ℝ) + 2 ≠ 0 by positivity]
  have hH_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ E →
      HasDerivWithinAt H (harmonicStaircase t) (Set.Icc 0 1) t := by
    intro t ht hnotE
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h => hnotE ⟨0, by simp [z, h]⟩
    let k := Nat.floor (1 / t) - 1
    have hfl_ge1 : 1 ≤ Nat.floor (1 / t) := Nat.le_floor (by rw [Nat.cast_one, one_le_div ht_pos]; exact ht.2)
    have hfl_eq : Nat.floor (1 / t) = k + 1 := by omega
    have hlo_t : 1 / ((k : ℝ) + 2) < t := by
      have h := Nat.lt_floor_add_one (1 / t); rw [hfl_eq] at h; push_cast at h
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      linarith [(div_lt_iff₀ ht_pos).mp h]
    have hhi_t : t ≤ 1 / ((k : ℝ) + 1) := by
      have h := Nat.floor_le (div_nonneg zero_le_one (le_of_lt ht_pos)); rw [hfl_eq] at h; push_cast at h
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith [(le_div_iff₀ ht_pos).mp h]
    have hlt_t : t < 1 / ((k : ℝ) + 1) := lt_of_le_of_ne hhi_t fun heq =>
      hnotE ⟨k + 1, by simp [z, heq]⟩
    rw [hf_piece hlo_t hhi_t, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let r := min (t - 1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1) - t)
    refine ⟨r, lt_min (sub_pos.mpr hlo_t) (sub_pos.mpr hlt_t), fun y hy hdist => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have h1y : 1 / ((k : ℝ) + 2) < y := by linarith [min_le_left (t - 1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1) - t)]
    have h2y : y ≤ 1 / ((k : ℝ) + 1) := by linarith [min_le_right (t - 1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1) - t)]
    rw [Real.dist_eq]
    have hne : y - t ≠ 0 := sub_ne_zero.mpr hy.2
    change |(y - t)⁻¹ * (H y - H t) - (-1 : ℝ) ^ k * ((k : ℝ) + 1)| < ε
    rw [hH_piece h1y h2y, hH_piece hlo_t hhi_t]
    have heq0 : (y - t)⁻¹ *
        ((S (k + 1) + (-1 : ℝ) ^ k * ((k : ℝ) + 1) * (y - 1 / ((k : ℝ) + 2))) -
         (S (k + 1) + (-1 : ℝ) ^ k * ((k : ℝ) + 1) * (t - 1 / ((k : ℝ) + 2)))) -
        (-1 : ℝ) ^ k * ((k : ℝ) + 1) = 0 := by
      field_simp [hne]; ring
    rw [heq0, abs_zero]; exact hε
  have hftc := TINT_THM_00070_hk_ftc2_countable_exceptional zero_lt_one hH_cont
    (Or.inr ⟨z, subset_rfl⟩) hH_deriv
  refine ⟨hftc.1, ?_, TINT_CEX_00034_harmonic_staircase_cond_conv.2.2⟩
  rw [hftc.2 1 ⟨zero_le_one, le_rfl⟩, hH1, hH0, sub_zero]

/-! ## `TINT-THM-00071` — Teorema 13.6.3: TFC I `λ₁`-c.t.p. y medibilidad de `ℋ𝒦` (`AC_omega`) -/

/-- Medida exterior 1D de una bola abierta `(c - r, c + r)` es `2r` (`r ≥ 0`). -/
private lemma outer1D_ball_vol (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    TINT_DEF_00022_lebesgueOuter1D (Set.Ioo (c - r) (c + r)) = ofReal (2 * r) := by
  have h := (lebesgue1D_Ioo_mem_and_vol (show c - r ≤ c + r by linarith)).2
  change TINT_DEF_00022_lebesgueOuter1D (Set.Ioo (c - r) (c + r)) = _ at h
  rw [h]; congr 1; ring

/-- Versión exacta y limpia para bolas abiertas `(c j - r j, c j + r j)` indexadas por `J : Set ℕ`. -/
private lemma outer1D_biUnion_balls_le (J : Set ℕ) (c r : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hr_nn : ∀ j ∈ J, 0 ≤ r j)
    (hfin : ∀ K : Finset ℕ, (∀ j ∈ K, j ∈ J) → ∑ j ∈ K, r j ≤ C) :
    TINT_DEF_00022_lebesgueOuter1D (⋃ j ∈ J, Set.Ioo (c j - r j) (c j + r j)) ≤
      ofReal (2 * C) := by
  classical
  let s : ℕ → TINT_DEF_00015_NNExtReal := fun j => if j ∈ J then ofReal (2 * r j) else 0
  have hsub : TINT_DEF_00022_lebesgueOuter1D (⋃ j ∈ J, Set.Ioo (c j - r j) (c j + r j)) ≤
      TINT_DEF_00022_lebesgueOuter1D (⋃ j : ℕ, if j ∈ J then Set.Ioo (c j - r j) (c j + r j) else ∅) :=
    TINT_DEF_00022_lebesgueOuter1D.mono fun x hx => by
      obtain ⟨j, hjJ, hxj⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨j, by rw [if_pos hjJ]; exact hxj⟩
  have hiu := TINT_DEF_00022_lebesgueOuter1D.iUnion_le
    (fun j : ℕ => if j ∈ J then Set.Ioo (c j - r j) (c j + r j) else ∅)
  have hterm : ∀ j : ℕ,
      TINT_DEF_00022_lebesgueOuter1D (if j ∈ J then Set.Ioo (c j - r j) (c j + r j) else ∅) = s j := by
    intro j; dsimp only [s]
    split_ifs with hj
    · exact outer1D_ball_vol (c j) (hr_nn j hj)
    · exact TINT_DEF_00022_lebesgueOuter1D.empty
  simp_rw [hterm] at hiu
  have hser : TINT_DEF_00016_extSeries s ≤ ofReal (2 * C) := by
    unfold TINT_DEF_00016_extSeries
    refine nnSup_le ?_
    rintro _ ⟨N, rfl⟩
    unfold TINT_DEF_00016_partialSum
    let K := (Finset.range (N + 1)).filter (· ∈ J)
    have hK_eq : ∑ j ∈ Finset.range (N + 1), s j = ∑ j ∈ K, ofReal (2 * r j) := by
      dsimp only [s, K]
      rw [Finset.sum_filter]
    rw [hK_eq]
    have hsum_of : ∀ S : Finset ℕ, (∀ j ∈ S, 0 ≤ 2 * r j) →
        ∑ j ∈ S, ofReal (2 * r j) = ofReal (∑ j ∈ S, 2 * r j) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp [zero_def, ofReal_of_nonneg]
      | @insert k t hk ih =>
        intro hpos
        rw [Finset.sum_insert hk, Finset.sum_insert hk,
            ih (fun j hj => hpos j (Finset.mem_insert_of_mem hj)),
            ofReal_of_nonneg (hpos k (Finset.mem_insert_self k t)),
            ofReal_of_nonneg (Finset.sum_nonneg fun j hj => hpos j (Finset.mem_insert_of_mem hj)),
            ofReal_of_nonneg (add_nonneg (hpos k (Finset.mem_insert_self k t))
              (Finset.sum_nonneg fun j hj => hpos j (Finset.mem_insert_of_mem hj)))]
        rfl
    rw [hsum_of K (fun j hj => by linarith [hr_nn j (Finset.mem_filter.mp hj).2]),
        ofReal_of_nonneg (Finset.sum_nonneg fun j hj => by
          linarith [hr_nn j (Finset.mem_filter.mp hj).2]),
        ofReal_of_nonneg (by linarith : 0 ≤ 2 * C)]
    change ∑ j ∈ K, 2 * r j ≤ 2 * C
    rw [← Finset.mul_sum]
    have hle := hfin K (fun j hj => (Finset.mem_filter.mp hj).2)
    linarith
  exact le_trans hsub (le_trans hiu hser)

/-- `TINT-THM-00071` (`choice-use: AC_omega`): Teorema Fundamental del Cálculo I `λ₁`-c.t.p.
y medibilidad de Lebesgue de toda función Henstock–Kurzweil integrable. -/
theorem TINT_THM_00071_hk_ftc1_ae_and_measurable {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f) :
    let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → HasDerivAt F (f x) x) ∧
    TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) := by
  classical
  intro F
  have hF_diff : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      F v - F u = TINT_DEF_00054_hkIntegral u v f := fun hau huv hvb => by
    have hadd := TINT_PRO_00063_add_le
      (TINT_PRO_00063_subinterval hf le_rfl (le_trans hau huv) hvb) hau huv
    dsimp only [F]; linarith
  -- Parte (1): Conjuntos de fallo derecho E⁺ e izquierdo E⁻
  let EnPlus : ℕ → Set ℝ := fun n =>
    { t ∈ Set.Ioo a b | ∀ s > 0, ∃ x ∈ Set.Ioo t (min b (t + s)),
        (1 / ((n : ℝ) + 1)) * (x - t) < |F x - F t - f t * (x - t)| }
  let EnMinus : ℕ → Set ℝ := fun n =>
    { t ∈ Set.Ioo a b | ∀ s > 0, ∃ x ∈ Set.Ioo (max a (t - s)) t,
        (1 / ((n : ℝ) + 1)) * (t - x) < |F t - F x - f t * (t - x)| }
  have hEnPlus_null : ∀ n : ℕ, TINT_DEF_00022_lebesgueOuter1D (EnPlus n) = 0 := by
    intro n
    refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
    have hle_eps : ∀ ε > 0, TINT_DEF_00022_lebesgueOuter1D (EnPlus n) ≤ ofReal ε := by
      intro ε hε
      by_cases hneE : (EnPlus n).Nonempty
      · have hspec := TINT_DEF_00054_hkIntegral_spec hf
        simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab] at hspec
        have htol : (0 : ℝ) < ε / (20 * ((n : ℝ) + 1)) := by positivity
        obtain ⟨δ, hδ, hfine_A⟩ := hspec _ htol
        -- Familia por comprensión de bolas 1D (sin ninguna selección simultánea)
        let ℱ : Set ((Fin 1 → ℝ) × ℝ) :=
          { p | p.1 0 ∈ EnPlus n ∧ 0 < p.2 ∧ p.2 < δ (p.1 0) ∧ p.1 0 + p.2 < b ∧
            (1 / ((n : ℝ) + 1)) * p.2 < |F (p.1 0 + p.2) - F (p.1 0) - f (p.1 0) * p.2| }
        have hℱ_ne : ℱ.Nonempty := by
          obtain ⟨t, ht⟩ := hneE
          have htI : t ∈ Set.Icc a b := ⟨le_of_lt ht.1.1, le_of_lt ht.1.2⟩
          obtain ⟨x, hx, hbad⟩ := ht.2 (δ t) (hδ t htI)
          refine ⟨(fun _ => t, x - t), ht, sub_pos.mpr hx.1, ?_, ?_, ?_⟩
          · linarith [hx.2, min_le_right b (t + δ t)]
          · linarith [hx.2, min_le_left b (t + δ t)]
          · simpa [add_sub_cancel] using hbad
        have hr_pos : ∀ p ∈ ℱ, 0 < p.2 := fun _ hp => hp.2.1
        have hr_le : ∀ p ∈ ℱ, p.2 ≤ b - a := fun p hp => by
          linarith [hp.1.1.1, hp.2.2.2.1]
        obtain ⟨J, sel, hsel_mem, hdisj, hcov⟩ :=
          TINT_COR_00015_vitali_arbitrary_5r ℱ hℱ_ne (b - a) hr_pos hr_le
        let c : ℕ → ℝ := fun j => (sel j).1 0
        let r : ℕ → ℝ := fun j => (sel j).2
        have hE_sub : EnPlus n ⊆ ⋃ j ∈ J, Set.Ioo (c j - 5 * r j) (c j + 5 * r j) := by
          intro t ht
          have htI : t ∈ Set.Icc a b := ⟨le_of_lt ht.1.1, le_of_lt ht.1.2⟩
          obtain ⟨x, hx, hbad⟩ := ht.2 (δ t) (hδ t htI)
          let p : (Fin 1 → ℝ) × ℝ := (fun _ => t, x - t)
          have hp_mem : p ∈ ℱ := ⟨ht, sub_pos.mpr hx.1,
            by linarith [hx.2, min_le_right b (t + δ t)],
            by linarith [hx.2, min_le_left b (t + δ t)],
            by simpa [p, one_div, add_sub_cancel] using hbad⟩
          have ht_in_ball : (fun _ : Fin 1 => t) ∈ TINT_DEF_00039_euclidBall p.1 p.2 := by
            show TINT_DEF_00039_euclidDist (fun _ : Fin 1 => t) p.1 < p.2
            simp [p, TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm, sub_pos.mpr hx.1]
          have h5 := hcov (Set.mem_iUnion₂.mpr ⟨p, hp_mem, ht_in_ball⟩)
          obtain ⟨j, hjJ, htj⟩ := Set.mem_iUnion₂.mp h5
          refine Set.mem_iUnion₂.mpr ⟨j, hjJ, ?_⟩
          have hdist : |t - c j| < 5 * r j := by
            have h := htj
            simp only [TINT_DEF_00039_dilateBall, TINT_DEF_00039_euclidBall,
              TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm,
              Set.mem_setOf_eq, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton] at h
            have hsq : Real.sqrt ((t - c j) ^ 2) = |t - c j| := Real.sqrt_sq_eq_abs _
            rwa [hsq] at h
          rw [abs_lt] at hdist
          constructor <;> linarith
        have hfin_bound : ∀ K : Finset ℕ, (∀ j ∈ K, j ∈ J) → ∑ j ∈ K, 5 * r j ≤ ε / 2 := by
          intro K hKJ
          let eqv : Fin K.card ≃ {j : ℕ // j ∈ K} := (Fintype.equivFinOfCardEq (by simp)).symm
          let Q : TINT_DEF_00053_TaggedSubpartition a b :=
            { m := K.card
              u i := c (eqv i).1
              v i := c (eqv i).1 + r (eqv i).1
              ξ i := c (eqv i).1
              left_ge i := le_of_lt (hsel_mem _ (hKJ _ (eqv i).2)).1.1.1
              lt_right i := by linarith [(hsel_mem _ (hKJ _ (eqv i).2)).2.1]
              right_le i := le_of_lt (hsel_mem _ (hKJ _ (eqv i).2)).2.2.2.1
              tag_mem i := ⟨le_rfl, by linarith [(hsel_mem _ (hKJ _ (eqv i).2)).2.1]⟩
              disjoint_Ioo i₁ i₂ hne := by
                rw [Set.disjoint_left]
                intro x hx1 hx2
                have hne_val : (eqv i₁).1 ≠ (eqv i₂).1 :=
                  fun h => hne (eqv.injective (Subtype.ext h))
                have hd := Set.disjoint_left.mp
                  (hdisj _ (hKJ _ (eqv i₁).2) _ (hKJ _ (eqv i₂).2) hne_val)
                have hball1 : (fun _ : Fin 1 => x) ∈
                    TINT_DEF_00039_euclidBall (sel (eqv i₁).1).1 (sel (eqv i₁).1).2 := by
                  simp only [TINT_DEF_00039_euclidBall, TINT_DEF_00039_euclidDist,
                    TINT_DEF_00039_euclidNorm, Set.mem_setOf_eq, Finset.univ_unique,
                    Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_sq_eq_abs, abs_lt]
                  constructor <;> linarith [hx1.1, hx1.2, (hsel_mem _ (hKJ _ (eqv i₁).2)).2.1]
                have hball2 : (fun _ : Fin 1 => x) ∈
                    TINT_DEF_00039_euclidBall (sel (eqv i₂).1).1 (sel (eqv i₂).1).2 := by
                  simp only [TINT_DEF_00039_euclidBall, TINT_DEF_00039_euclidDist,
                    TINT_DEF_00039_euclidNorm, Set.mem_setOf_eq, Finset.univ_unique,
                    Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_sq_eq_abs, abs_lt]
                  constructor <;> linarith [hx2.1, hx2.2, (hsel_mem _ (hKJ _ (eqv i₂).2)).2.1]
                exact hd hball1 hball2 }
          have hQ_fine : TINT_DEF_00053_IsDeltaFineSub δ Q := fun i => by
            have hm := hsel_mem _ (hKJ _ (eqv i).2)
            have htI : c (eqv i).1 ∈ Set.Icc a b := ⟨le_of_lt hm.1.1.1, le_of_lt hm.1.1.2⟩
            exact ⟨by dsimp only [Q]; linarith [hδ _ htI],
                   by dsimp only [Q]; linarith [hm.2.2.1]⟩
          have hHS := (TINT_LEM_00018_henstock_saks hab (TINT_DEF_00054_hkIntegral_spec hf)
            htol hδ hfine_A Q hQ_fine).2
          have hsum_lo : (1 / ((n : ℝ) + 1)) * ∑ i : Fin K.card, r (eqv i).1 ≤
              ∑ i : Fin Q.m,
                |f (Q.ξ i) * (Q.v i - Q.u i) - TINT_DEF_00054_hkIntegral (Q.u i) (Q.v i) f| := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            have hm := hsel_mem _ (hKJ _ (eqv i).2)
            have hfd := hF_diff (le_of_lt hm.1.1.1) (by linarith [hm.2.1]) (le_of_lt hm.2.2.2.1)
            dsimp only [Q]
            rw [← hfd, show c (eqv i).1 + r (eqv i).1 - c (eqv i).1 = r (eqv i).1 by ring,
                abs_sub_comm]
            exact le_of_lt hm.2.2.2.2
          have hsum_eq : ∑ i : Fin K.card, r (eqv i).1 = ∑ j ∈ K, r j := by
            rw [Equiv.sum_comp eqv (fun x : {j : ℕ // j ∈ K} => r x.1)]
            exact Finset.sum_coe_sort K r
          have hbd : (1 / ((n : ℝ) + 1)) * ∑ j ∈ K, r j ≤ ε / (10 * ((n : ℝ) + 1)) := by
            calc (1 / ((n : ℝ) + 1)) * ∑ j ∈ K, r j
                = (1 / ((n : ℝ) + 1)) * ∑ i : Fin K.card, r (eqv i).1 := by rw [hsum_eq]
              _ ≤ 2 * (ε / (20 * ((n : ℝ) + 1))) := le_trans hsum_lo hHS
              _ = ε / (10 * ((n : ℝ) + 1)) := by field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
          have hsum_r : ∑ j ∈ K, r j ≤ ε / 10 := by
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hm := mul_le_mul_of_nonneg_left hbd (le_of_lt hn1)
            field_simp [ne_of_gt hn1] at hm
            linarith
          rw [← Finset.mul_sum]
          linarith
        have hvol := outer1D_biUnion_balls_le J c (fun j => 5 * r j) (ε / 2) (by linarith)
          (fun j hj => by linarith [(hsel_mem j hj).2.1]) hfin_bound
        rw [show 2 * (ε / 2) = ε by ring] at hvol
        exact le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hE_sub) hvol
      · rw [Set.not_nonempty_iff_eq_empty.mp hneE, TINT_DEF_00022_lebesgueOuter1D.empty, zero_def,
            ofReal_of_nonneg (le_of_lt hε)]
        exact le_of_lt hε
    cases hval : TINT_DEF_00022_lebesgueOuter1D (EnPlus n) with
    | finite y hy =>
      rw [zero_def]
      show y ≤ 0
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have h := hle_eps (ε / 2) (half_pos hε)
      rw [hval, ofReal_of_nonneg (by linarith)] at h
      change y ≤ ε / 2 at h; linarith
    | posInf =>
      have h := hle_eps 1 zero_lt_one
      rw [hval, ofReal_of_nonneg zero_le_one] at h
      exact absurd h (not_le_of_gt (TINT_DEF_00015_NNExtReal.finite_lt_posInf 1 zero_le_one))
  have hEnMinus_null : ∀ n : ℕ, TINT_DEF_00022_lebesgueOuter1D (EnMinus n) = 0 := by
    intro n
    refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
    have hle_eps : ∀ ε > 0, TINT_DEF_00022_lebesgueOuter1D (EnMinus n) ≤ ofReal ε := by
      intro ε hε
      by_cases hneE : (EnMinus n).Nonempty
      · have hspec := TINT_DEF_00054_hkIntegral_spec hf
        simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab] at hspec
        have htol : (0 : ℝ) < ε / (20 * ((n : ℝ) + 1)) := by positivity
        obtain ⟨δ, hδ, hfine_A⟩ := hspec _ htol
        let ℱ : Set ((Fin 1 → ℝ) × ℝ) :=
          { p | p.1 0 ∈ EnMinus n ∧ 0 < p.2 ∧ p.2 < δ (p.1 0) ∧ a < p.1 0 - p.2 ∧
            (1 / ((n : ℝ) + 1)) * p.2 < |F (p.1 0) - F (p.1 0 - p.2) - f (p.1 0) * p.2| }
        have hℱ_ne : ℱ.Nonempty := by
          obtain ⟨t, ht⟩ := hneE
          have htI : t ∈ Set.Icc a b := ⟨le_of_lt ht.1.1, le_of_lt ht.1.2⟩
          obtain ⟨x, hx, hbad⟩ := ht.2 (δ t) (hδ t htI)
          refine ⟨(fun _ => t, t - x), ht, sub_pos.mpr hx.2, ?_, ?_, ?_⟩
          · linarith [hx.1, le_max_right a (t - δ t)]
          · linarith [hx.1, le_max_left a (t - δ t)]
          · simpa [sub_sub_cancel] using hbad
        obtain ⟨J, sel, hsel_mem, hdisj, hcov⟩ :=
          TINT_COR_00015_vitali_arbitrary_5r ℱ hℱ_ne (b - a)
            (fun _ hp => hp.2.1) (fun p hp => by linarith [hp.1.1.2, hp.2.2.2.1])
        let c : ℕ → ℝ := fun j => (sel j).1 0
        let r : ℕ → ℝ := fun j => (sel j).2
        have hE_sub : EnMinus n ⊆ ⋃ j ∈ J, Set.Ioo (c j - 5 * r j) (c j + 5 * r j) := by
          intro t ht
          have htI : t ∈ Set.Icc a b := ⟨le_of_lt ht.1.1, le_of_lt ht.1.2⟩
          obtain ⟨x, hx, hbad⟩ := ht.2 (δ t) (hδ t htI)
          let p : (Fin 1 → ℝ) × ℝ := (fun _ => t, t - x)
          have hp_mem : p ∈ ℱ := ⟨ht, sub_pos.mpr hx.2,
            by linarith [hx.1, le_max_right a (t - δ t)],
            by linarith [hx.1, le_max_left a (t - δ t)],
            by simpa [p, one_div, sub_sub_cancel] using hbad⟩
          have ht_in_ball : (fun _ : Fin 1 => t) ∈ TINT_DEF_00039_euclidBall p.1 p.2 := by
            show TINT_DEF_00039_euclidDist (fun _ : Fin 1 => t) p.1 < p.2
            simp [p, TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm, sub_pos.mpr hx.2]
          obtain ⟨j, hjJ, htj⟩ := Set.mem_iUnion₂.mp
            (hcov (Set.mem_iUnion₂.mpr ⟨p, hp_mem, ht_in_ball⟩))
          refine Set.mem_iUnion₂.mpr ⟨j, hjJ, ?_⟩
          have hdist : |t - c j| < 5 * r j := by
            have h := htj
            simp only [TINT_DEF_00039_dilateBall, TINT_DEF_00039_euclidBall,
              TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm,
              Set.mem_setOf_eq, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton, Real.sqrt_sq_eq_abs] at h
            exact h
          rw [abs_lt] at hdist; constructor <;> linarith
        have hfin_bound : ∀ K : Finset ℕ, (∀ j ∈ K, j ∈ J) → ∑ j ∈ K, 5 * r j ≤ ε / 2 := by
          intro K hKJ
          let eqv : Fin K.card ≃ {j : ℕ // j ∈ K} := (Fintype.equivFinOfCardEq (by simp)).symm
          let Q : TINT_DEF_00053_TaggedSubpartition a b :=
            { m := K.card
              u i := c (eqv i).1 - r (eqv i).1
              v i := c (eqv i).1
              ξ i := c (eqv i).1
              left_ge i := le_of_lt (hsel_mem _ (hKJ _ (eqv i).2)).2.2.2.1
              lt_right i := by linarith [(hsel_mem _ (hKJ _ (eqv i).2)).2.1]
              right_le i := le_of_lt (hsel_mem _ (hKJ _ (eqv i).2)).1.1.2
              tag_mem i := ⟨by linarith [(hsel_mem _ (hKJ _ (eqv i).2)).2.1], le_rfl⟩
              disjoint_Ioo i₁ i₂ hne := by
                rw [Set.disjoint_left]
                intro x hx1 hx2
                have hne_val : (eqv i₁).1 ≠ (eqv i₂).1 :=
                  fun h => hne (eqv.injective (Subtype.ext h))
                have hd := Set.disjoint_left.mp
                  (hdisj _ (hKJ _ (eqv i₁).2) _ (hKJ _ (eqv i₂).2) hne_val)
                have hball1 : (fun _ : Fin 1 => x) ∈
                    TINT_DEF_00039_euclidBall (sel (eqv i₁).1).1 (sel (eqv i₁).1).2 := by
                  simp only [TINT_DEF_00039_euclidBall, TINT_DEF_00039_euclidDist,
                    TINT_DEF_00039_euclidNorm, Set.mem_setOf_eq, Finset.univ_unique,
                    Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_sq_eq_abs, abs_lt]
                  constructor <;> linarith [hx1.1, hx1.2, (hsel_mem _ (hKJ _ (eqv i₁).2)).2.1]
                have hball2 : (fun _ : Fin 1 => x) ∈
                    TINT_DEF_00039_euclidBall (sel (eqv i₂).1).1 (sel (eqv i₂).1).2 := by
                  simp only [TINT_DEF_00039_euclidBall, TINT_DEF_00039_euclidDist,
                    TINT_DEF_00039_euclidNorm, Set.mem_setOf_eq, Finset.univ_unique,
                    Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_sq_eq_abs, abs_lt]
                  constructor <;> linarith [hx2.1, hx2.2, (hsel_mem _ (hKJ _ (eqv i₂).2)).2.1]
                exact hd hball1 hball2 }
          have hQ_fine : TINT_DEF_00053_IsDeltaFineSub δ Q := fun i => by
            have hm := hsel_mem _ (hKJ _ (eqv i).2)
            have htI : c (eqv i).1 ∈ Set.Icc a b := ⟨le_of_lt hm.1.1.1, le_of_lt hm.1.1.2⟩
            exact ⟨by dsimp only [Q]; linarith [hm.2.2.1],
                   by dsimp only [Q]; linarith [hδ _ htI]⟩
          have hHS := (TINT_LEM_00018_henstock_saks hab (TINT_DEF_00054_hkIntegral_spec hf)
            htol hδ hfine_A Q hQ_fine).2
          have hsum_lo : (1 / ((n : ℝ) + 1)) * ∑ i : Fin K.card, r (eqv i).1 ≤
              ∑ i : Fin Q.m,
                |f (Q.ξ i) * (Q.v i - Q.u i) - TINT_DEF_00054_hkIntegral (Q.u i) (Q.v i) f| := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            have hm := hsel_mem _ (hKJ _ (eqv i).2)
            have hfd := hF_diff (le_of_lt hm.2.2.2.1) (by linarith [hm.2.1]) (le_of_lt hm.1.1.2)
            dsimp only [Q]
            rw [← hfd, show c (eqv i).1 - (c (eqv i).1 - r (eqv i).1) = r (eqv i).1 by ring,
                abs_sub_comm]
            exact le_of_lt hm.2.2.2.2
          have hsum_eq : ∑ i : Fin K.card, r (eqv i).1 = ∑ j ∈ K, r j := by
            rw [Equiv.sum_comp eqv (fun x : {j : ℕ // j ∈ K} => r x.1)]
            exact Finset.sum_coe_sort K r
          have hbd : (1 / ((n : ℝ) + 1)) * ∑ j ∈ K, r j ≤ ε / (10 * ((n : ℝ) + 1)) := by
            calc (1 / ((n : ℝ) + 1)) * ∑ j ∈ K, r j
                = (1 / ((n : ℝ) + 1)) * ∑ i : Fin K.card, r (eqv i).1 := by rw [hsum_eq]
              _ ≤ 2 * (ε / (20 * ((n : ℝ) + 1))) := le_trans hsum_lo hHS
              _ = ε / (10 * ((n : ℝ) + 1)) := by field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
          have hsum_r : ∑ j ∈ K, r j ≤ ε / 10 := by
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hm := mul_le_mul_of_nonneg_left hbd (le_of_lt hn1)
            field_simp [ne_of_gt hn1] at hm
            linarith
          rw [← Finset.mul_sum]
          linarith
        have hvol := outer1D_biUnion_balls_le J c (fun j => 5 * r j) (ε / 2) (by linarith)
          (fun j hj => by linarith [(hsel_mem j hj).2.1]) hfin_bound
        rw [show 2 * (ε / 2) = ε by ring] at hvol
        exact le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hE_sub) hvol
      · rw [Set.not_nonempty_iff_eq_empty.mp hneE, TINT_DEF_00022_lebesgueOuter1D.empty, zero_def,
            ofReal_of_nonneg (le_of_lt hε)]
        exact le_of_lt hε
    cases hval : TINT_DEF_00022_lebesgueOuter1D (EnMinus n) with
    | finite y hy =>
      rw [zero_def]
      show y ≤ 0
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have h := hle_eps (ε / 2) (half_pos hε)
      rw [hval, ofReal_of_nonneg (by linarith)] at h
      change y ≤ ε / 2 at h; linarith
    | posInf =>
      have h := hle_eps 1 zero_lt_one
      rw [hval, ofReal_of_nonneg zero_le_one] at h
      exact absurd h (not_le_of_gt (TINT_DEF_00015_NNExtReal.finite_lt_posInf 1 zero_le_one))
  let N : Set ℝ := {a, b} ∪ (⋃ n : ℕ, EnPlus n) ∪ (⋃ n : ℕ, EnMinus n)
  have hN_zero : TINT_DEF_00022_lebesgueOuter1D N = 0 := by
    refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
    have hp0 : TINT_DEF_00022_lebesgueOuter1D (⋃ n : ℕ, EnPlus n) = 0 :=
      le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.iUnion_le EnPlus) (by
        simp_rw [hEnPlus_null]; rw [TINT_DEF_00016_extSeries_zero]))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    have hm0 : TINT_DEF_00022_lebesgueOuter1D (⋃ n : ℕ, EnMinus n) = 0 :=
      le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.iUnion_le EnMinus) (by
        simp_rw [hEnMinus_null]; rw [TINT_DEF_00016_extSeries_zero]))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    have hab0 : TINT_DEF_00022_lebesgueOuter1D {a, b} = 0 := by
      rw [show ({a, b} : Set ℝ) = {a} ∪ {b} by ext x; simp [or_comm]]
      exact le_antisymm (le_trans (lebesgue1D_union_le _ _)
        (by
          have ha : TINT_DEF_00022_lebesgueOuter1D {a} = 0 := (lebesgue1D_singleton a).2
          have hb : TINT_DEF_00022_lebesgueOuter1D {b} = 0 := (lebesgue1D_singleton b).2
          rw [ha, hb, add_zero]))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    calc TINT_DEF_00022_lebesgueOuter1D N
        ≤ TINT_DEF_00022_lebesgueOuter1D ({a, b} ∪ ⋃ n, EnPlus n) +
          TINT_DEF_00022_lebesgueOuter1D (⋃ n, EnMinus n) := lebesgue1D_union_le _ _
      _ ≤ (TINT_DEF_00022_lebesgueOuter1D {a, b} +
          TINT_DEF_00022_lebesgueOuter1D (⋃ n, EnPlus n)) +
          TINT_DEF_00022_lebesgueOuter1D (⋃ n, EnMinus n) :=
          add_le_add' (lebesgue1D_union_le _ _) (le_refl _)
      _ = 0 := by rw [hab0, hp0, hm0, add_zero, add_zero]
  have hN_meas := lebesgue1D_mem_of_outer_zero hN_zero
  have hderiv_outside : ∀ t : ℝ, t ∉ N → t ∈ Set.Icc a b → HasDerivAt F (f t) t := by
    intro t htN htI
    have ht_ab : t ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne htI.1 fun h => htN (Or.inl (Or.inl (Or.inl h.symm))),
       lt_of_le_of_ne htI.2 fun h => htN (Or.inl (Or.inl (Or.inr h)))⟩
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hinv_lt : 1 / ((n : ℝ) + 1) < ε := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hn1]
      have h1 := (div_lt_iff₀ hε).mp hn
      linarith
    have hnotP : t ∉ EnPlus n := fun h => htN (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨n, h⟩)))
    have hnotM : t ∉ EnMinus n := fun h => htN (Or.inr (Set.mem_iUnion.mpr ⟨n, h⟩))
    have hpos_ex : ∃ sp > 0, ∀ x ∈ Set.Ioo t (min b (t + sp)),
        |F x - F t - f t * (x - t)| ≤ (1 / ((n : ℝ) + 1)) * (x - t) := by
      by_contra hno
      exact hnotP ⟨ht_ab, fun sp hsp => by
        by_contra hno2; push Not at hno2
        exact hno ⟨sp, hsp, hno2⟩⟩
    have hneg_ex : ∃ sm > 0, ∀ x ∈ Set.Ioo (max a (t - sm)) t,
        |F t - F x - f t * (t - x)| ≤ (1 / ((n : ℝ) + 1)) * (t - x) := by
      by_contra hno
      exact hnotM ⟨ht_ab, fun sm hsm => by
        by_contra hno2; push Not at hno2
        exact hno ⟨sm, hsm, hno2⟩⟩
    obtain ⟨sp, hsp, hP⟩ := hpos_ex
    obtain ⟨sm, hsm, hM⟩ := hneg_ex
    let ρ := min (min sp sm) (min (t - a) (b - t))
    have hρ_sp : ρ ≤ sp := le_trans (min_le_left _ _) (min_le_left _ _)
    have hρ_sm : ρ ≤ sm := le_trans (min_le_left _ _) (min_le_right _ _)
    have hρ_a : ρ ≤ t - a := le_trans (min_le_right _ _) (min_le_left _ _)
    have hρ_b : ρ ≤ b - t := le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨ρ, lt_min (lt_min hsp hsm) (lt_min (sub_pos.mpr ht_ab.1) (sub_pos.mpr ht_ab.2)),
      fun x hx hdist => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    rw [Real.dist_eq]
    have hne : x - t ≠ 0 := sub_ne_zero.mpr hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hxm : x ∈ Set.Ioo (max a (t - sm)) t :=
        ⟨max_lt (by linarith) (by linarith), hlt⟩
      have hbd := hM x hxm
      have hrew : (x - t)⁻¹ * (F x - F t) - f t =
          (F t - F x - f t * (t - x)) / (t - x) := by
        have hpos : t - x ≠ 0 := by linarith
        field_simp [hne, hpos]; ring
      change |(x - t)⁻¹ * (F x - F t) - f t| < ε
      rw [hrew, abs_div, abs_of_pos (sub_pos.mpr hlt)]
      have hle : |F t - F x - f t * (t - x)| / (t - x) ≤ 1 / ((n : ℝ) + 1) :=
        (div_le_iff₀ (sub_pos.mpr hlt)).mpr hbd
      linarith
    · have hxp : x ∈ Set.Ioo t (min b (t + sp)) :=
        ⟨hgt, lt_min (by linarith) (by linarith)⟩
      have hbd := hP x hxp
      have hrew : (x - t)⁻¹ * (F x - F t) - f t =
          (F x - F t - f t * (x - t)) / (x - t) := by
        field_simp [hne]
      change |(x - t)⁻¹ * (F x - F t) - f t| < ε
      rw [hrew, abs_div, abs_of_pos (sub_pos.mpr hgt)]
      have hle : |F x - F t - f t * (x - t)| / (x - t) ≤ 1 / ((n : ℝ) + 1) :=
        (div_le_iff₀ (sub_pos.mpr hgt)).mpr hbd
      linarith
  -- Parte (2): Medibilidad de Lebesgue vía liminf de cocientes continuos
  have hmeas : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) := by
    let Fext : ℝ → ℝ := fun x => if x < a then F a else if b < x then F b else F x
    have hF_cont := (TINT_THM_00069_indef_continuous_and_ftc1_cont hab hf).1
    have hFext_cont : Continuous Fext := by
      rw [continuous_iff_continuousAt]
      intro x
      rw [Metric.continuousAt_iff]
      intro ε hε
      by_cases hlt : x < a
      · refine ⟨a - x, sub_pos.mpr hlt, fun y hy => ?_⟩
        rw [Real.dist_eq, abs_lt] at hy
        dsimp only [Fext]; rw [if_pos hlt, if_pos (by linarith), dist_self]; exact hε
      · by_cases hgt : b < x
        · refine ⟨x - b, sub_pos.mpr hgt, fun y hy => ?_⟩
          rw [Real.dist_eq, abs_lt] at hy
          dsimp only [Fext]
          rw [if_neg hlt, if_pos hgt, if_neg (by linarith), if_pos (by linarith), dist_self]; exact hε
        · have hxI : x ∈ Set.Icc a b := ⟨le_of_not_gt hlt, le_of_not_gt hgt⟩
          obtain ⟨r, hr, hcr⟩ := Metric.continuousWithinAt_iff.mp (hF_cont x hxI) ε hε
          refine ⟨r, hr, fun y hy => ?_⟩
          have hclamp : Fext y = F (max a (min b y)) := by
            dsimp only [Fext]
            by_cases h1 : y < a
            · rw [if_pos h1, min_eq_right (le_trans (le_of_lt h1) (le_of_lt hab)),
                max_eq_left (le_of_lt h1)]
            · rw [if_neg h1]
              by_cases h2 : b < y
              · rw [if_pos h2, min_eq_left (le_of_lt h2), max_eq_right (le_of_lt hab)]
              · rw [if_neg h2, min_eq_right (le_of_not_gt h2), max_eq_right (le_of_not_gt h1)]
          have hFx : Fext x = F x := by dsimp only [Fext]; rw [if_neg hlt, if_neg hgt]
          rw [hclamp, hFx]
          have hmem : max a (min b y) ∈ Set.Icc a b :=
            ⟨le_max_left _ _, max_le (le_of_lt hab) (min_le_left _ _)⟩
          have hdist : dist (max a (min b y)) x < r := by
            rw [Real.dist_eq, abs_lt] at hy ⊢
            constructor
            · have : a ≤ max a (min b y) := le_max_left _ _
              by_cases h2 : b < y
              · rw [min_eq_left (le_of_lt h2), max_eq_right (le_of_lt hab)]; linarith [hxI.2]
              · rw [min_eq_right (le_of_not_gt h2)]
                have := le_max_right a y; linarith
            · have : max a (min b y) ≤ b := max_le (le_of_lt hab) (min_le_left _ _)
              by_cases h1 : y < a
              · rw [min_eq_right (le_trans (le_of_lt h1) (le_of_lt hab)),
                    max_eq_left (le_of_lt h1)]; linarith [hxI.1]
              · by_cases h2 : y ≤ b
                · rw [min_eq_right h2, max_eq_right (le_of_not_gt h1)]; linarith
                · rw [min_eq_left (le_of_not_ge h2), max_eq_right (le_of_lt hab)]; linarith [hxI.2]
          exact hcr hmem hdist
    let g : ℕ → ℝ → TINT_DEF_00015_ExtReal := fun m x =>
      ofRealFun (fun y => ((m : ℝ) + 1) * (Fext (y + 1 / ((m : ℝ) + 1)) - Fext y)) x
    have hg_meas : ∀ m : ℕ, TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (g m) := by
      intro m c
      have hcont_m : Continuous (fun y : ℝ =>
          ((m : ℝ) + 1) * (Fext (y + 1 / ((m : ℝ) + 1)) - Fext y)) :=
        continuous_const.mul ((hFext_cont.comp (continuous_id.add continuous_const)).sub hFext_cont)
      change { y : ℝ | c < ((m : ℝ) + 1) * (Fext (y + 1 / ((m : ℝ) + 1)) - Fext y) } ∈
        TINT_DEF_00022_lebesgueSigma1D.sets
      exact lebesgue1D_open_mem (isOpen_lt continuous_const hcont_m)
    have hlim_meas : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (extLimInf g) :=
      (TINT_PRO_00030_countable_limits TINT_DEF_00022_lebesgueSigma1D g hg_meas).2.2.2.1
    have hagree : ∀ x ∈ Set.Icc a b, x ∉ N →
        extLimInf g x = TINT_DEF_00015_ExtReal.finite (f x) := by
      intro x hxI hxN
      have hx_ab : x ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hxI.1 fun h => hxN (Or.inl (Or.inl (Or.inl h.symm))),
         lt_of_le_of_ne hxI.2 fun h => hxN (Or.inl (Or.inl (Or.inr h)))⟩
      have hd := hderiv_outside x hxN hxI
      have htend_q : Tendsto (fun m : ℕ =>
          ((m : ℝ) + 1) * (Fext (x + 1 / ((m : ℝ) + 1)) - Fext x)) atTop (𝓝 (f x)) := by
        rw [hasDerivAt_iff_tendsto_slope_zero] at hd
        have hseq : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun m => Set.mem_compl_singleton_iff.mpr (by positivity))
        have hcomp := hd.comp hseq
        refine hcomp.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / (b - x))
        filter_upwards [Filter.eventually_ge_atTop M] with m hm
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hlt_b : x + 1 / ((m : ℝ) + 1) < b := by
          have h1 : 1 / ((m : ℝ) + 1) < b - x := by
            rw [div_lt_iff₀ hpos]
            have h2 : 1 < (b - x) * (m : ℝ) := by
              have h3 := (div_lt_iff₀ (sub_pos.mpr hx_ab.2)).mp (lt_of_lt_of_le hM (Nat.cast_le.mpr hm))
              linarith
            linarith [sub_pos.mpr hx_ab.2]
          linarith
        have hF1 : Fext (x + 1 / ((m : ℝ) + 1)) = F (x + 1 / ((m : ℝ) + 1)) := by
          dsimp only [Fext]
          rw [if_neg (by linarith [hx_ab.1, show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]),
              if_neg (by linarith)]
        have hF0 : Fext x = F x := by
          dsimp only [Fext]; rw [if_neg (by linarith [hx_ab.1]), if_neg (by linarith [hx_ab.2])]
        simp only [Function.comp_apply, smul_eq_mul, hF1, hF0]
        rw [show (1 / ((m : ℝ) + 1))⁻¹ = (m : ℝ) + 1 by field_simp]
      -- Para toda sucesión real que converge a f x, extLimInf = finite (f x)
      have hge : TINT_DEF_00015_ExtReal.finite (f x) ≤ extLimInf g x := by
        cases hv : extLimInf g x with
        | negInf =>
          obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_q 1 zero_lt_one
          have hinf_ge : TINT_DEF_00015_ExtReal.finite (f x - 1) ≤ extSeqInf (fun k => g (M + k)) x :=
            (TINT_PRO_00023_isGLB_extInf _).2 (by
              rintro _ ⟨k, rfl⟩
              have h := hM (M + k) (by omega); rw [Real.dist_eq, abs_lt] at h
              change f x - 1 ≤ ((M + k : ℕ) + 1 : ℝ) * (Fext (x + 1 / ((M + k : ℕ) + 1 : ℝ)) - Fext x)
              push_cast at h ⊢; linarith)
          have hsup_ge : extSeqInf (fun k => g (M + k)) x ≤ extLimInf g x :=
            (TINT_PRO_00023_isLUB_extSup (Set.range fun m => extSeqInf (fun k => g (m + k)) x)).1
              (Set.mem_range.mpr ⟨M, rfl⟩)
          have hcomb := le_trans hinf_ge hsup_ge
          rw [hv] at hcomb
          exact False.elim hcomb
        | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
        | finite y =>
          show f x ≤ y
          refine le_of_forall_pos_lt_add fun ε hε => ?_
          obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_q (ε / 2) (half_pos hε)
          have hinf_ge : TINT_DEF_00015_ExtReal.finite (f x - ε / 2) ≤ extSeqInf (fun k => g (M + k)) x :=
            (TINT_PRO_00023_isGLB_extInf _).2 (by
              rintro _ ⟨k, rfl⟩
              have h := hM (M + k) (by omega); rw [Real.dist_eq, abs_lt] at h
              change f x - ε / 2 ≤ ((M + k : ℕ) + 1 : ℝ) * (Fext (x + 1 / ((M + k : ℕ) + 1 : ℝ)) - Fext x)
              push_cast at h ⊢; linarith)
          have hsup_ge : extSeqInf (fun k => g (M + k)) x ≤ extLimInf g x :=
            (TINT_PRO_00023_isLUB_extSup (Set.range fun m => extSeqInf (fun k => g (m + k)) x)).1
              (Set.mem_range.mpr ⟨M, rfl⟩)
          have hcomb := le_trans hinf_ge hsup_ge
          rw [hv] at hcomb
          have hle_y : f x - ε / 2 ≤ y := hcomb
          linarith
      have hle : extLimInf g x ≤ TINT_DEF_00015_ExtReal.finite (f x) := by
        cases hv : extLimInf g x with
        | negInf => exact TINT_DEF_00015_ExtReal.negInf_le _
        | posInf =>
          obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_q 1 zero_lt_one
          have hsup_le : extLimInf g x ≤ TINT_DEF_00015_ExtReal.finite (f x + 1) :=
            (TINT_PRO_00023_isLUB_extSup _).2 (by
              rintro _ ⟨m, rfl⟩
              let k := max m M
              refine le_trans ((TINT_PRO_00023_isGLB_extInf _).1 (Set.mem_range.mpr ⟨k - m, rfl⟩)) ?_
              have hidx : m + (k - m) = k := by omega
              dsimp only
              rw [hidx]
              have h := hM k (le_max_right m M); rw [Real.dist_eq, abs_lt] at h
              change ((k : ℝ) + 1) * (Fext (x + 1 / ((k : ℝ) + 1)) - Fext x) ≤ f x + 1; linarith)
          rw [hv] at hsup_le
          exact False.elim hsup_le
        | finite y =>
          show y ≤ f x
          refine le_of_forall_pos_lt_add fun ε hε => ?_
          obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_q (ε / 2) (half_pos hε)
          have hsup_le : extLimInf g x ≤ TINT_DEF_00015_ExtReal.finite (f x + ε / 2) :=
            (TINT_PRO_00023_isLUB_extSup _).2 (by
              rintro _ ⟨m, rfl⟩
              let k := max m M
              refine le_trans ((TINT_PRO_00023_isGLB_extInf _).1 (Set.mem_range.mpr ⟨k - m, rfl⟩)) ?_
              have hidx : m + (k - m) = k := by omega
              dsimp only
              rw [hidx]
              have h := hM k (le_max_right m M); rw [Real.dist_eq, abs_lt] at h
              change ((k : ℝ) + 1) * (Fext (x + 1 / ((k : ℝ) + 1)) - Fext x) ≤ f x + ε / 2; linarith)
          rw [hv] at hsup_le
          have hy_le : y ≤ f x + ε / 2 := hsup_le
          linarith
      exact le_antisymm hle hge
    intro c
    let hfun : ℝ → TINT_DEF_00015_ExtReal := fun x =>
      TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)
    have hIcc_m : Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
      (TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki.lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1
    have hN_sub_m : ∀ S : Set ℝ, S ⊆ N → S ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun S hS =>
      (lebesgue1D_mem_of_outer_zero
        (le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hS) (le_of_eq hN_zero))
          (TINT_DEF_00015_NNExtReal.zero_le _))).1
    have heq_set : { x : ℝ | TINT_DEF_00015_ExtReal.finite c < hfun x } =
        ((Set.Icc a b ∩ { x : ℝ | TINT_DEF_00015_ExtReal.finite c < extLimInf g x }) \ N) ∪
        ({ x ∈ Set.Icc a b ∩ N | TINT_DEF_00015_ExtReal.finite c < hfun x } ∪
         { x ∈ (Set.Icc a b)ᶜ | c < 0 }) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]
      by_cases hxI : x ∈ Set.Icc a b
      · by_cases hxN : x ∈ N
        · simp [hxI, hxN]
        · have hag := hagree x hxI hxN
          have hfval : hfun x = TINT_DEF_00015_ExtReal.finite (f x) := by
            dsimp only [hfun]; rw [mulMeasure_indicator_pos hxI]; rfl
          simp [hxI, hxN, hfval, hag]
      · have hfval : hfun x = TINT_DEF_00015_ExtReal.finite 0 := by
          dsimp only [hfun]; rw [mulMeasure_indicator_neg hxI]
        simp [hxI, hfval]
    rw [heq_set]
    refine TINT_DEF_00022_lebesgueSigma1D.union_mem ?_
      (TINT_DEF_00022_lebesgueSigma1D.union_mem ?_ ?_)
    · exact TINT_DEF_00022_lebesgueSigma1D.sdiff_mem
        (TINT_DEF_00022_lebesgueSigma1D.inter_mem hIcc_m (hlim_meas c)) hN_meas.1
    · exact hN_sub_m _ fun _ hx => hx.1.2
    · by_cases hc : c < 0
      · convert TINT_DEF_00022_lebesgueSigma1D.compl_mem hIcc_m using 1; ext x; simp [hc]
      · convert TINT_DEF_00022_lebesgueSigma1D.empty_mem using 1; ext x; simp [hc]
  exact ⟨⟨N, hN_meas.1, hN_meas.2, hderiv_outside⟩, hmeas⟩

/-! ## `TINT-CEX-00036` — Contraejemplo 13.6.4: No absolutidad y salida de `BV` y `AC` (`AC_omega`) -/

/-- `TINT-CEX-00036` (`choice-use: AC_omega`): la integral de Henstock–Kurzweil no es
absoluta (escalera armónica y `F'_{2,2}`) y su integral indefinida puede salirse de `BV([0, 1])`
y de `AC([0, 1])`. -/
theorem TINT_CEX_00036_not_absolute_and_breaks_bv_ac :
    (TINT_DEF_00054_HKIntegrable 0 1 harmonicStaircase ∧
      ¬ TINT_DEF_00054_HKIntegrable 0 1 (fun x => |harmonicStaircase x|)) ∧
    (TINT_DEF_00054_HKIntegrable 0 1 (TINT_EXA_00006_oscFamilyDeriv 2 2) ∧
      ¬ TINT_DEF_00054_HKIntegrable 0 1 (fun x => |TINT_EXA_00006_oscFamilyDeriv 2 2 x|)) ∧
    (let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral 0 x (TINT_EXA_00006_oscFamilyDeriv 2 2)
     (∀ x ∈ Set.Icc (0 : ℝ) 1, F x = TINT_EXA_00006_oscFamily 2 2 x) ∧
     ContinuousOn F (Set.Icc 0 1) ∧
     ¬ TINT_DEF_00011_IsBV zero_lt_one F ∧
     ¬ TINT_DEF_00045_IsACOnIcc 0 1 F) := by
  -- Parte (1a): |harmonicStaircase| no es HK-integrable por divergencia de la serie armónica
  have hharm_not_abs : ¬ TINT_DEF_00054_HKIntegrable 0 1 (fun x => |harmonicStaircase x|) := by
    intro hAbs
    have hstep_le : ∀ m : ℕ,
        (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 2)) ≤
          TINT_DEF_00054_hkIntegral 0 1 (fun x => |harmonicStaircase x|) := by
      intro m
      let ind : ℕ → ℝ → ℝ := fun k x =>
        if 1 / ((k : ℝ) + 2) < x ∧ x ≤ 1 / ((k : ℝ) + 1) then (k : ℝ) + 1 else 0
      have hind_hk : ∀ k : ℕ,
          TINT_DEF_00054_HasHKIntegral 0 1 (ind k) (1 / ((k : ℝ) + 2)) := by
        intro k
        let u := 1 / ((k : ℝ) + 2)
        let v := 1 / ((k : ℝ) + 1)
        have h0u : (0 : ℝ) < u := by dsimp only [u]; positivity
        have huv : u < v := one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hv1 : v ≤ 1 := div_le_self zero_le_one (by linarith)
        -- Construir por aditividad sobre [0, u], [u, v] y [v, 1]
        have h_0u : TINT_DEF_00054_HasHKIntegral 0 u (ind k) 0 := by
          have h := TINT_EXA_00007_zero_outside_enumerated h0u (Z := ∅) (f := ind k)
            (Or.inl rfl) (fun x hx _ => by
              dsimp only [ind]; rw [if_neg]; rintro ⟨h1, _⟩; linarith [hx.2])
          have hsp := TINT_DEF_00054_hkIntegral_spec h.1
          rwa [h.2] at hsp
        have h_uv : TINT_DEF_00054_HasHKIntegral u v (ind k) (1 / ((k : ℝ) + 2)) := by
          have hc := TINT_PRO_00062_const (le_of_lt huv) ((k : ℝ) + 1)
          have hval : ((k : ℝ) + 1) * (v - u) = 1 / ((k : ℝ) + 2) := by
            dsimp only [u, v]
            have h1' : (k : ℝ) + 1 ≠ 0 := by positivity
            have h2' : (k : ℝ) + 2 ≠ 0 := by positivity
            field_simp [h1', h2']; ring
          rw [hval] at hc
          have heq := TINT_EXA_00007_zero_outside_enumerated huv (Z := {u}) (f := fun x => ind k x - ((k : ℝ) + 1))
            (Or.inr ⟨fun _ => u, by intro x hx; exact ⟨0, hx.symm⟩⟩)
            (fun x hx hxu => by
              have hlt : u < x := lt_of_le_of_ne hx.1 (Ne.symm hxu)
              dsimp only [ind]; rw [if_pos ⟨hlt, hx.2⟩, sub_self])
          have heq_sp := TINT_DEF_00054_hkIntegral_spec heq.1
          rw [heq.2] at heq_sp
          have hlin := TINT_PRO_00062_linearity (α := 1) (β := 1) hc heq_sp
          have hfn : (fun x => 1 * ((k : ℝ) + 1) + 1 * (ind k x - ((k : ℝ) + 1))) = ind k := by
            ext x; ring
          have hv : 1 * (1 / ((k : ℝ) + 2)) + 1 * 0 = 1 / ((k : ℝ) + 2) := by ring
          rwa [hfn, hv] at hlin
        have h_0v : TINT_DEF_00054_HasHKIntegral 0 v (ind k) (1 / ((k : ℝ) + 2)) := by
          have hadd := TINT_PRO_00063_interval_additivity h0u huv (ind k)
          have hi : TINT_DEF_00054_HKIntegrable 0 v (ind k) := hadd.1.mpr ⟨⟨_, h_0u⟩, ⟨_, h_uv⟩⟩
          have heq := hadd.2 hi
          rw [TINT_DEF_00054_hkIntegral_eq h_0u, TINT_DEF_00054_hkIntegral_eq h_uv, zero_add] at heq
          have hsp := TINT_DEF_00054_hkIntegral_spec hi
          rwa [heq] at hsp
        rcases eq_or_lt_of_le hv1 with hv_eq | hv_lt
        · rwa [hv_eq] at h_0v
        · have h_v1 : TINT_DEF_00054_HasHKIntegral v 1 (ind k) 0 := by
            have h := TINT_EXA_00007_zero_outside_enumerated hv_lt (Z := {v}) (f := ind k)
              (Or.inr ⟨fun _ => v, by intro x hx; exact ⟨0, hx.symm⟩⟩) (fun x hx hxv => by
                dsimp only [ind]; rw [if_neg]; rintro ⟨_, h2⟩
                exact hxv (le_antisymm h2 hx.1))
            have hsp := TINT_DEF_00054_hkIntegral_spec h.1
            rwa [h.2] at hsp
          have hadd := TINT_PRO_00063_interval_additivity (lt_trans h0u huv) hv_lt (ind k)
          have hi : TINT_DEF_00054_HKIntegrable 0 1 (ind k) := hadd.1.mpr ⟨⟨_, h_0v⟩, ⟨_, h_v1⟩⟩
          have heq := hadd.2 hi
          rw [TINT_DEF_00054_hkIntegral_eq h_0v, TINT_DEF_00054_hkIntegral_eq h_v1, add_zero] at heq
          have hsp := TINT_DEF_00054_hkIntegral_spec hi
          rwa [heq] at hsp
      let sm : ℝ → ℝ := fun x => ∑ k ∈ Finset.range m, ind k x
      have hsm_has : TINT_DEF_00054_HasHKIntegral 0 1 sm
          (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 2)) := by
        induction m with
        | zero =>
          simpa [sm] using TINT_PRO_00062_zero (zero_le_one : (0 : ℝ) ≤ 1)
        | succ m ihm =>
          have hlin := TINT_PRO_00062_linearity (α := 1) (β := 1) ihm (hind_hk m)
          have hfn : (fun x => 1 * ∑ k ∈ Finset.range m, ind k x + 1 * ind m x) =
              fun x => ∑ k ∈ Finset.range (m + 1), ind k x := by
            ext x; rw [Finset.sum_range_succ]; ring
          have hval : 1 * (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 2)) +
              1 * (1 / ((m : ℝ) + 2)) =
              ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 2) := by
            rw [Finset.sum_range_succ]; ring
          rwa [hfn, hval] at hlin
      have hsm_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, sm x ≤ |harmonicStaircase x| := by
        intro x _
        by_cases hx : ∃ k ∈ Finset.range m, 1 / ((k : ℝ) + 2) < x ∧ x ≤ 1 / ((k : ℝ) + 1)
        · obtain ⟨k0, hk0, h1, h2⟩ := hx
          have hsum_eq : sm x = (k0 : ℝ) + 1 := by
            dsimp only [sm]
            rw [Finset.sum_eq_single k0]
            · dsimp only [ind]; rw [if_pos ⟨h1, h2⟩]
            · intro j _ hne
              dsimp only [ind]; rw [if_neg]
              rintro ⟨hj1, hj2⟩
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : 1 / ((k0 : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
                  one_div_le_one_div_of_le (by positivity) (by
                    have : j + 1 ≤ k0 := hlt; exact_mod_cast (by omega : j + 2 ≤ k0 + 1))
                linarith
              · have : 1 / ((j : ℝ) + 1) ≤ 1 / ((k0 : ℝ) + 2) :=
                  one_div_le_one_div_of_le (by positivity) (by
                    have : k0 + 1 ≤ j := hgt; exact_mod_cast (by omega : k0 + 2 ≤ j + 1))
                linarith
            · intro h; exact absurd hk0 h
          rw [hsum_eq]
          have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 :=
            ⟨lt_trans (by positivity) h1, le_trans h2 (div_le_self zero_le_one (by linarith))⟩
          have hfl : Nat.floor (1 / x) = k0 + 1 := by
            rw [Nat.floor_eq_iff (div_nonneg zero_le_one (le_of_lt hxIoc.1))]
            refine ⟨?_, ?_⟩
            · rw [le_div_iff₀ hxIoc.1]; push_cast
              have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (k0 : ℝ) + 1)
              have hc : ((k0 : ℝ) + 1) * (1 / ((k0 : ℝ) + 1)) = 1 := by field_simp
              linarith
            · push_cast
              have hm := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (k0 : ℝ) + 2)
              have hc : ((k0 : ℝ) + 2) * (1 / ((k0 : ℝ) + 2)) = 1 := by field_simp
              exact (div_lt_iff₀ hxIoc.1).mpr (by linarith)
          unfold harmonicStaircase
          rw [if_pos hxIoc, hfl]
          simp only [Nat.add_sub_cancel, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            Nat.cast_add, Nat.cast_one]
          rw [abs_of_pos (by positivity : (0 : ℝ) < (k0 : ℝ) + 1)]
        · push Not at hx
          have hz : sm x = 0 := Finset.sum_eq_zero fun k hk => by
            dsimp only [ind]; rw [if_neg]; rintro ⟨h1, h2⟩; exact not_le_of_gt (hx k hk h1) h2
          rw [hz]; exact abs_nonneg _
      have hmo := TINT_PRO_00062_mono zero_le_one hsm_le ⟨_, hsm_has⟩ hAbs
      rwa [TINT_DEF_00054_hkIntegral_eq hsm_has] at hmo
    -- Contradicción con la divergencia de la serie armónica
    have hdiv : ∀ B : ℝ, ∃ m : ℕ, B < ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 2) := by
      intro B
      have hdyad : ∀ n : ℕ, (n : ℝ) / 4 ≤ ∑ k ∈ Finset.range (2 ^ n), (1 : ℝ) / ((k : ℝ) + 2) := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih =>
          have hpow_le : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
          have hsplit : (∑ k ∈ Finset.range (2 ^ (n + 1)), (1 : ℝ) / ((k : ℝ) + 2)) =
              (∑ k ∈ Finset.range (2 ^ n), (1 : ℝ) / ((k : ℝ) + 2)) +
              (∑ k ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 2)) := by
            rw [Finset.sum_range_add_sum_Ico _ hpow_le]
          have htail : (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 2) := by
            have hcard : (Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ)).card = 2 ^ n := by
              rw [Nat.card_Ico]
              have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
              omega
            have hbound_k : ∀ k ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ),
                (1 : ℝ) / (4 * (2 : ℝ) ^ n) ≤ (1 : ℝ) / ((k : ℝ) + 2) := by
              intro k hk
              have hklt : k < 2 ^ (n + 1) := (Finset.mem_Ico.mp hk).2
              refine one_div_le_one_div_of_le (by positivity) ?_
              have h1 : (k : ℝ) + 2 ≤ ((2 ^ (n + 1) : ℕ) : ℝ) + 2 := by
                exact_mod_cast (by omega : k + 2 ≤ 2 ^ (n + 1) + 2)
              have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
              have h2p : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ n := by
                push_cast; ring
              linarith
            calc (1 / 4 : ℝ)
                = ((2 ^ n : ℕ) : ℝ) * ((1 : ℝ) / (4 * (2 : ℝ) ^ n)) := by
                  push_cast; field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
              _ = ∑ _k ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), (1 : ℝ) / (4 * (2 : ℝ) ^ n) := by
                  rw [Finset.sum_const, hcard, nsmul_eq_mul]
              _ ≤ ∑ k ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 2) :=
                  Finset.sum_le_sum hbound_k
          rw [hsplit]; push_cast; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * max B 0)
      refine ⟨2 ^ N, lt_of_lt_of_le ?_ (hdyad N)⟩
      have := le_max_left B 0
      linarith
    obtain ⟨m, hm⟩ := hdiv (TINT_DEF_00054_hkIntegral 0 1 (fun x => |harmonicStaircase x|))
    linarith [hstep_le m]
  -- Parte (1b): F'_{2,2} es HK-integrable pero |F'_{2,2}| NO lo es
  have h22_cls := (TINT_CEX_00033_oscFamily_classification (α := 2) (β := 2)
    (by norm_num) (by norm_num)).2.1 ⟨by norm_num, le_rfl⟩
  have h22_ftc := TINT_THM_00070_hk_ftc2 zero_lt_one h22_cls.1
  have h22_not_abs : ¬ TINT_DEF_00054_HKIntegrable 0 1
      (fun x => |TINT_EXA_00006_oscFamilyDeriv 2 2 x|) := by
    intro hAbs
    let g : ℝ → ℝ := fun x => |TINT_EXA_00006_oscFamilyDeriv 2 2 x|
    have hgap := TINT_CEX_00030_lebesgue_irreducible_gap
    have heq_pos : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        TINT_EXA_00006_oscFamily 2 2 x = TINT_CEX_00030_x2SinInvX2 x := by
      intro x hx
      unfold TINT_EXA_00006_oscFamily TINT_CEX_00030_x2SinInvX2
      rw [if_pos hx.1, if_neg (ne_of_gt hx.1)]
      have hln := TINT_LEM_00011_ln_properties
      have hrp2 : TINT_LEM_00011_rpow x 2 = x ^ 2 := by
        unfold TINT_LEM_00011_rpow; rw [if_pos hx.1]
        have h1 : 2 * TINT_LEM_00011_ln x = TINT_LEM_00011_ln x + TINT_LEM_00011_ln x := by ring
        rw [h1, TINT_LEM_00011_exp_add, hln.1 x hx.1]; ring
      have hrpm2 : TINT_LEM_00011_rpow x (-2) = 1 / x ^ 2 := by
        unfold TINT_LEM_00011_rpow; rw [if_pos hx.1]
        have hexp0 : TINT_LEM_00011_exp 0 = 1 := by
          have h := TINT_LEM_00011_exp_add 0 0; rw [add_zero] at h
          have hp := TINT_LEM_00011_exp_pos 0; nlinarith
        have hinv : TINT_LEM_00011_exp (-2 * TINT_LEM_00011_ln x) =
            (TINT_LEM_00011_exp (2 * TINT_LEM_00011_ln x))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by
            rw [← TINT_LEM_00011_exp_add, show -2 * TINT_LEM_00011_ln x + 2 * TINT_LEM_00011_ln x = 0 by ring, hexp0])
        rw [hinv, one_div]
        have hpos_eq : TINT_LEM_00011_exp (2 * TINT_LEM_00011_ln x) = x ^ 2 := by
          have h1 : 2 * TINT_LEM_00011_ln x = TINT_LEM_00011_ln x + TINT_LEM_00011_ln x := by ring
          rw [h1, TINT_LEM_00011_exp_add, hln.1 x hx.1]; ring
        rw [hpos_eq]
      rw [hrp2, hrpm2]
    have hderiv_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        TINT_EXA_00006_oscFamilyDeriv 2 2 x = deriv TINT_CEX_00030_x2SinInvX2 x := by
      intro x hx
      have h1 : HasDerivWithinAt (TINT_EXA_00006_oscFamily 2 2)
          (TINT_EXA_00006_oscFamilyDeriv 2 2 x) (Set.Icc 0 1) x := h22_cls.1 x ⟨le_of_lt hx.1, hx.2⟩
      have h2 := (hgap.1.2 x hx).deriv
      have hd_at : HasDerivAt TINT_CEX_00030_x2SinInvX2
          (TINT_EXA_00006_oscFamilyDeriv 2 2 x) x := by
        have : TINT_EXA_00006_oscFamilyDeriv 2 2 x =
            2 * x * TINT_DEF_00013_sin (1 / x ^ 2) - (2 / x) * TINT_DEF_00013_cos (1 / x ^ 2) := by
          unfold TINT_EXA_00006_oscFamilyDeriv; rw [if_pos hx.1]
          have hln := TINT_LEM_00011_ln_properties
          have hexp0 : TINT_LEM_00011_exp 0 = 1 := by
            have h := TINT_LEM_00011_exp_add 0 0; rw [add_zero] at h
            have hp := TINT_LEM_00011_exp_pos 0; nlinarith
          have hr1 : TINT_LEM_00011_rpow x (2 - 1) = x := by
            unfold TINT_LEM_00011_rpow; rw [if_pos hx.1, show (2 : ℝ) - 1 = 1 by norm_num, one_mul, hln.1 x hx.1]
          have hrm1 : TINT_LEM_00011_rpow x (2 - 2 - 1) = 1 / x := by
            unfold TINT_LEM_00011_rpow; rw [if_pos hx.1, show (2 : ℝ) - 2 - 1 = -1 by norm_num]
            have hinv : TINT_LEM_00011_exp (-1 * TINT_LEM_00011_ln x) =
                (TINT_LEM_00011_exp (TINT_LEM_00011_ln x))⁻¹ :=
              eq_inv_of_mul_eq_one_left (by
                rw [← TINT_LEM_00011_exp_add, show -1 * TINT_LEM_00011_ln x + TINT_LEM_00011_ln x = 0 by ring, hexp0])
            rw [hinv, hln.1 x hx.1, one_div]
          have hrpm2 : TINT_LEM_00011_rpow x (-2) = 1 / x ^ 2 := by
            unfold TINT_LEM_00011_rpow; rw [if_pos hx.1]
            have hinv : TINT_LEM_00011_exp (-2 * TINT_LEM_00011_ln x) =
                (TINT_LEM_00011_exp (2 * TINT_LEM_00011_ln x))⁻¹ :=
              eq_inv_of_mul_eq_one_left (by
                rw [← TINT_LEM_00011_exp_add, show -2 * TINT_LEM_00011_ln x + 2 * TINT_LEM_00011_ln x = 0 by ring, hexp0])
            rw [hinv, one_div, show 2 * TINT_LEM_00011_ln x = TINT_LEM_00011_ln x + TINT_LEM_00011_ln x by ring,
                TINT_LEM_00011_exp_add, hln.1 x hx.1]; ring
          rw [hr1, hrm1, hrpm2]; ring
        rw [this]; exact hgap.1.2 x hx
      rw [hd_at.deriv]
    -- Por monotonía en [η, 1] y convergencia monótona, ∫_{[0, 1]} |F'_{2,2}| dλ₁ ≤ HK∫_0^1 |F'_{2,2}| < +∞
    let M : ℝ := TINT_DEF_00054_hkIntegral 0 1 g
    have hM_nn : 0 ≤ M := by
      have hz := TINT_PRO_00062_zero (zero_le_one : (0 : ℝ) ≤ 1)
      have hm := TINT_PRO_00062_mono zero_le_one (fun x _ => abs_nonneg _) ⟨_, hz⟩ hAbs
      rwa [TINT_DEF_00054_hkIntegral_eq hz] at hm
    let φ : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun m x =>
      nnMulIndicator (Set.Icc (1 / ((m : ℝ) + 2)) 1)
        (fun y => ofReal |deriv TINT_CEX_00030_x2SinInvX2 y|) x
    have hφ_props : ∀ m : ℕ,
        TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (φ m) ∧
        TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (φ m) ≤ ofReal M := by
      intro m
      let η := 1 / ((m : ℝ) + 2)
      have h0η : 0 < η := by dsimp only [η]; positivity
      have hη1 : η < 1 := by dsimp only [η]; rw [div_lt_one (by positivity)]; linarith
      have hg_cont : ContinuousOn g (Set.Icc η 1) := by
        have hsin_c : Continuous TINT_DEF_00013_sin :=
          continuous_iff_continuousAt.mpr fun t => (TINT_PRO_00021_deriv.2.2.2.1 t).continuousAt
        have hcos_c : Continuous TINT_DEF_00013_cos :=
          continuous_iff_continuousAt.mpr fun t => (TINT_PRO_00021_deriv.2.2.2.2 t).continuousAt
        have heq_on : Set.EqOn g (fun x =>
            |2 * x * TINT_DEF_00013_sin (1 / x ^ 2) - (2 / x) * TINT_DEF_00013_cos (1 / x ^ 2)|)
            (Set.Icc η 1) := fun x hx => by
          have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le h0η hx.1, hx.2⟩
          dsimp only [g]; rw [hderiv_eq x hxIoc, (hgap.1.2 x hxIoc).deriv]
        refine ContinuousOn.congr ?_ heq_on
        exact (((continuous_const.mul continuous_id).continuousOn.mul
          (hsin_c.continuousOn.comp (continuousOn_const.div (continuous_pow 2).continuousOn
            fun x hx => ne_of_gt (pow_pos (lt_of_lt_of_le h0η hx.1) 2)) (Set.mapsTo_univ _ _))).sub
          ((continuousOn_const.div continuous_id.continuousOn
            fun x hx => ne_of_gt (lt_of_lt_of_le h0η hx.1)).mul
          (hcos_c.continuousOn.comp (continuousOn_const.div (continuous_pow 2).continuousOn
            fun x hx => ne_of_gt (pow_pos (lt_of_lt_of_le h0η hx.1) 2)) (Set.mapsTo_univ _ _)))).abs
      have hg_riem := (TINT_THM_00008_continuous_integrable hη1 hg_cont).1
      have hg_leb := TINT_THM_00032_riemann_subset_lebesgue hη1 hg_riem
      have hg_hk_eq : TINT_NOT_00002_integral hη1 g = TINT_DEF_00054_hkIntegral η 1 g :=
        (TINT_PRO_00062_extends_riemann hη1 hg_riem).2.symm
      have hhk_le : TINT_DEF_00054_hkIntegral η 1 g ≤ M := by
        have hadd := TINT_PRO_00063_add_le hAbs (le_of_lt h0η) (le_of_lt hη1)
        have h0η_nn : 0 ≤ TINT_DEF_00054_hkIntegral 0 η g := by
          have hz := TINT_PRO_00062_zero (le_of_lt h0η)
          have hm := TINT_PRO_00062_mono (le_of_lt h0η) (fun x _ => abs_nonneg _)
            ⟨_, hz⟩ (TINT_PRO_00063_subinterval hAbs le_rfl (le_of_lt h0η) (le_of_lt hη1))
          rwa [TINT_DEF_00054_hkIntegral_eq hz] at hm
        dsimp only [M]; linarith
      have hφ_eq_real : φ m = fun x =>
          ofReal (g x * TINT_DEF_00024_indicator (Set.Icc η 1) x) := by
        ext x; dsimp only [φ]; unfold TINT_DEF_00024_indicator
        by_cases hx : x ∈ Set.Icc η 1
        · rw [nnMulIndicator_pos hx, if_pos hx, mul_one]
          have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le h0η hx.1, hx.2⟩
          dsimp only [g]; rw [hderiv_eq x hxIoc]
        · rw [nnMulIndicator_neg hx, if_neg hx, mul_zero, ofReal_of_nonneg le_rfl, zero_def]
      have hφ_meas : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (φ m) := by
        intro c
        have hprod_nn : ∀ x, 0 ≤ g x * TINT_DEF_00024_indicator (Set.Icc η 1) x := fun x =>
          mul_nonneg (abs_nonneg _) (by unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num)
        have hset_eq : { x : ℝ | TINT_DEF_00015_ExtReal.finite c < (φ m x).toExtReal } =
            { x : ℝ | TINT_DEF_00015_ExtReal.finite c <
              TINT_DEF_00015_ExtReal.finite (g x * TINT_DEF_00024_indicator (Set.Icc η 1) x) } := by
          ext x; rw [hφ_eq_real]; simp [ofReal_of_nonneg (hprod_nn x), TINT_DEF_00015_NNExtReal.toExtReal]
        rw [hset_eq]; exact hg_leb.1 c
      have hprod_nn : ∀ x, 0 ≤ g x * TINT_DEF_00024_indicator (Set.Icc η 1) x := fun x =>
        mul_nonneg (abs_nonneg _) (by unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num)
      have hfin_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (φ m) < posInf := by
        have h1 := ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hg_leb.2.1).2
        have hEq_abs : (fun x => extAbs (ofRealFun (fun y => g y * TINT_DEF_00024_indicator (Set.Icc η 1) y) x)) =
            φ m := by
          ext x; rw [hφ_eq_real]
          unfold ofRealFun
          dsimp only
          rw [TratadoIntegracion.Chapter6.DominatedConvergence.extAbs_finite, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (hprod_nn x)]
          exact ext_finite (abs_of_nonneg (hprod_nn x))
        rwa [hEq_abs] at h1
      have hreal_eq : (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (φ m)).toReal =
          TINT_NOT_00002_integral hη1 g := by
        rw [hφ_eq_real, ← l1IntegralR_of_nonneg TINT_DEF_00022_lebesgueMeasure1D hprod_nn,
            ← l1IntegralOnR_eq_mul_indicator, hg_leb.2.2]
      have hnn_le : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (φ m) ≤ ofReal M := by
        obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_int
        rw [hreq] at hreal_eq ⊢
        rw [ofReal_of_nonneg hM_nn]
        change r ≤ M
        rw [toReal_finite] at hreal_eq
        linarith [hreal_eq, hg_hk_eq, hhk_le]
      exact ⟨hφ_meas, hnn_le⟩
    have hφ_mono : ∀ m x, φ m x ≤ φ (m + 1) x := by
      intro m x; dsimp only [φ]
      by_cases hx : x ∈ Set.Icc (1 / ((m : ℝ) + 2)) 1
      · have hx' : x ∈ Set.Icc (1 / (((m + 1 : ℕ) : ℝ) + 2)) 1 :=
          ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) hx.1, hx.2⟩
        rw [nnMulIndicator_pos hx, nnMulIndicator_pos hx']
      · rw [nnMulIndicator_neg hx]; exact TINT_DEF_00015_NNExtReal.zero_le _
    have hMCT := TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D
      φ (fun m => (hφ_props m).1) hφ_mono
    have hsup_int_le : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (nnSeqSup φ) ≤
        ofReal M := by
      rw [hMCT.2]
      refine nnSup_le ?_
      rintro _ ⟨m, rfl⟩
      exact (hφ_props m).2
    have hdom : ∀ x : ℝ,
        ofReal |deriv TINT_CEX_00030_x2SinInvX2 x| * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x ≤
          nnSeqSup φ x +
          ofReal |deriv TINT_CEX_00030_x2SinInvX2 0| * TINT_DEF_00024_nnIndicator {0} x := by
      intro x
      unfold TINT_DEF_00024_nnIndicator
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [if_pos hx, mul_one]
        by_cases hx0 : x = 0
        · subst hx0
          simp only [Set.mem_singleton_iff, if_true, mul_one]
          simpa [zero_add] using add_le_add' (TINT_DEF_00015_NNExtReal.zero_le (nnSeqSup φ 0))
            (le_refl (ofReal |deriv TINT_CEX_00030_x2SinInvX2 0|))
        · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          obtain ⟨m, hm⟩ := exists_nat_gt (1 / x)
          have hxm : x ∈ Set.Icc (1 / ((m : ℝ) + 2)) 1 := by
            refine ⟨?_, hx.2⟩
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
            have h1 := (div_lt_iff₀ hx_pos).mp hm
            linarith
          have hφm : φ m x = ofReal |deriv TINT_CEX_00030_x2SinInvX2 x| := by
            dsimp only [φ]; exact nnMulIndicator_pos hxm
          rw [if_neg (Set.notMem_singleton_iff.mpr hx0), mul_zero, add_zero, ← hφm]
          exact le_nnSup ⟨m, rfl⟩
      · rw [if_neg hx, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _
    have h0_meas : ({0} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
        TINT_DEF_00022_lebesgueMeasure1D {0} = 0 := lebesgue1D_singleton 0
    have hsing_zero : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun x => ofReal |deriv TINT_CEX_00030_x2SinInvX2 0| * TINT_DEF_00024_nnIndicator {0} x) = 0 :=
      (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
        (fun _ => ofReal |deriv TINT_CEX_00030_x2SinInvX2 0|)
        (fun _ => 0)).2.2.2 {0} h0_meas.1 h0_meas.2
    have hsing_meas : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun x => ofReal |deriv TINT_CEX_00030_x2SinInvX2 0| * TINT_DEF_00024_nnIndicator {0} x) := by
      intro c
      have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite c <
            (ofReal |deriv TINT_CEX_00030_x2SinInvX2 0| * TINT_DEF_00024_nnIndicator {0} x).toExtReal } =
          (if c < 0 then Set.univ else if c < |deriv TINT_CEX_00030_x2SinInvX2 0| then {0} else ∅) := by
        ext x; unfold TINT_DEF_00024_nnIndicator
        by_cases hx0 : x = 0 <;> by_cases hc0 : c < 0 <;> by_cases hcd : c < |deriv TINT_CEX_00030_x2SinInvX2 0|
        · simp [hx0, hc0, hcd, TINT_DEF_00015_NNExtReal.toExtReal]
        · simp [hx0, hc0]; linarith [abs_nonneg (deriv TINT_CEX_00030_x2SinInvX2 0)]
        · simp [hx0, hc0, hcd, TINT_DEF_00015_NNExtReal.toExtReal]
        · simp [hx0, hc0, hcd, TINT_DEF_00015_NNExtReal.toExtReal]
        · simp [hx0, hc0, TINT_DEF_00015_NNExtReal.toExtReal, zero_def]
        · simp [hx0, hc0, TINT_DEF_00015_NNExtReal.toExtReal, zero_def]
        · simp [hx0, hc0, hcd, TINT_DEF_00015_NNExtReal.toExtReal, zero_def]
        · simp [hx0, hc0, hcd, TINT_DEF_00015_NNExtReal.toExtReal, zero_def]
      rw [heq]; split_ifs
      · exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
      · exact h0_meas.1
      · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
    have hfin_bound : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
        (fun x => ofReal |deriv TINT_CEX_00030_x2SinInvX2 x|) ≤ ofReal M := by
      calc TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
              (fun x => ofReal |deriv TINT_CEX_00030_x2SinInvX2 x|)
          ≤ TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun x => nnSeqSup φ x +
                ofReal |deriv TINT_CEX_00030_x2SinInvX2 0| * TINT_DEF_00024_nnIndicator {0} x) :=
            (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hdom
        _ = TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (nnSeqSup φ) +
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun x => ofReal |deriv TINT_CEX_00030_x2SinInvX2 0| * TINT_DEF_00024_nnIndicator {0} x) := by
            exact (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D
              hMCT.1 hsing_meas).1
        _ = TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (nnSeqSup φ) := by
            rw [hsing_zero, add_zero]
        _ ≤ ofReal M := hsup_int_le
    rw [hgap.2.2, ofReal_of_nonneg hM_nn] at hfin_bound
    exact not_le_of_gt (TINT_DEF_00015_NNExtReal.finite_lt_posInf M hM_nn) hfin_bound
  -- Parte (2): F(x) = F_{2,2}(x) en [0, 1], continua, ¬ BV y ¬ AC
  have hF_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      TINT_DEF_00054_hkIntegral 0 x (TINT_EXA_00006_oscFamilyDeriv 2 2) =
        TINT_EXA_00006_oscFamily 2 2 x := fun x hx => by
    rw [h22_ftc.2 x hx, show TINT_EXA_00006_oscFamily 2 2 0 = 0 by simp [TINT_EXA_00006_oscFamily],
        sub_zero]
  have hF_cont : ContinuousOn
      (fun x => TINT_DEF_00054_hkIntegral 0 x (TINT_EXA_00006_oscFamilyDeriv 2 2))
      (Set.Icc 0 1) :=
    (TINT_THM_00069_indef_continuous_and_ftc1_cont zero_lt_one h22_ftc.1).1
  have hF_not_bv : ¬ TINT_DEF_00011_IsBV zero_lt_one
      (fun x => TINT_DEF_00054_hkIntegral 0 x (TINT_EXA_00006_oscFamilyDeriv 2 2)) := by
    intro hbv
    exact h22_cls.2.2.1 (by
      obtain ⟨M, hM⟩ := hbv
      refine ⟨M, ?_⟩
      rintro _ ⟨P, rfl⟩
      have heq_sum : TINT_DEF_00011_partitionVar
          (fun x => TINT_DEF_00054_hkIntegral 0 x (TINT_EXA_00006_oscFamilyDeriv 2 2)) P =
          TINT_DEF_00011_partitionVar (TINT_EXA_00006_oscFamily 2 2) P := by
        unfold TINT_DEF_00011_partitionVar
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [hF_eq _ (P.subinterval_subset_Icc i ⟨le_of_lt (P.leftPt_lt_rightPt i), le_rfl⟩),
            hF_eq _ (P.subinterval_subset_Icc i ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt i)⟩)]
      rw [← heq_sum]; exact hM ⟨P, rfl⟩)
  have hF_not_ac : ¬ TINT_DEF_00045_IsACOnIcc 0 1
      (fun x => TINT_DEF_00054_hkIntegral 0 x (TINT_EXA_00006_oscFamilyDeriv 2 2)) := by
    intro hac
    exact h22_cls.2.2.2.1 fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := hac ε hε
      refine ⟨δ, hδ, fun m u v h1 h2 h3 => ?_⟩
      have heq_sum : (∑ i : Fin m, |TINT_EXA_00006_oscFamily 2 2 (v i) -
            TINT_EXA_00006_oscFamily 2 2 (u i)|) =
          ∑ i : Fin m,
            |TINT_DEF_00054_hkIntegral 0 (v i) (TINT_EXA_00006_oscFamilyDeriv 2 2) -
             TINT_DEF_00054_hkIntegral 0 (u i) (TINT_EXA_00006_oscFamilyDeriv 2 2)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hF_eq _ ⟨le_trans (h1 i).1 (le_of_lt (h1 i).2.1), (h1 i).2.2⟩,
            hF_eq _ ⟨(h1 i).1, le_trans (le_of_lt (h1 i).2.1) (h1 i).2.2⟩]
      rw [heq_sum]; exact h m u v h1 h2 h3
  exact ⟨⟨TINT_COR_00023_harmonicStaircase_rescue.1, hharm_not_abs⟩,
    ⟨h22_ftc.1, h22_not_abs⟩,
    ⟨hF_eq, hF_cont, hF_not_bv, hF_not_ac⟩⟩

end TratadoIntegracion.Chapter13.UniversalFTC
