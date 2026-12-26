/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter1.BarrowDirichlet
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.Pathologies
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
import TratadoIntegracion.Chapter13.CousinGauge
import TratadoIntegracion.Chapter13.HKIntegralBasic

/-!
# Capítulo 13 (§13.4) — Funciones nulas fuera de conjuntos enumerados o nulos y la función de Dirichlet

Certificación formal de nivel `lean-structural` sobre `ℝ` para los dos resultados de la
Sección 13.4 del *Tratado de integración* (`TINT-C13 v1.0.0`):

- `TINT-EXA-00007` (`Ejemplo 13.4.1`, `choice-use: none`): funciones nulas fuera de un
  conjunto enumerado (o vacío), integrabilidad de la función de Dirichlet con integral `0`
  e inclusión estricta `ℛ([0, 1]) ⊂neq ℋ𝒦([0, 1])`;
- `TINT-PRO-00064` (`Proposición 13.4.2`, `choice-use: AC_omega`): funciones nulas fuera
  de un conjunto de medida exterior nula `λ₁*(E) = 0` e invariancia de la integral
  `ℋ𝒦` bajo modificaciones `λ₁`-c.t.p.

Aislamiento fundacional (`DQA-18`): cero `AC` pleno y cero `DC` (`AC_LEAKS_C13=0`).
-/

namespace TratadoIntegracion.Chapter13.NullSetsAndExamples

open TratadoIntegracion.Chapter1.BarrowDirichlet
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.Pathologies
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
open TratadoIntegracion.Chapter13.CousinGauge
open TratadoIntegracion.Chapter13.HKIntegralBasic

/-- Cota elemental de suma geométrica: `∑_{k=0}^N (1 / 2)^(k + 2) < 1 / 2`. -/
lemma geom_half_sum_lt (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (2 : ℝ) ^ (k + 2)) < 1 / 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hclosed : ∀ m : ℕ,
        (∑ k ∈ Finset.range (m + 1), (1 : ℝ) / (2 : ℝ) ^ (k + 2)) =
          1 / 2 - 1 / (2 : ℝ) ^ (m + 2) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        have hp : (2 : ℝ) ^ (m + 1 + 2) = 2 * (2 : ℝ) ^ (m + 2) := by ring
        rw [hp]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
        field_simp [ne_of_gt hpos]
        ring
    rw [hclosed N]
    have hp : (2 : ℝ) ^ (N + 1 + 2) = 2 * (2 : ℝ) ^ (N + 2) := by ring
    rw [hp]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + 2) := by positivity
    have hlt : 1 / (2 * (2 : ℝ) ^ (N + 2)) < 1 / (2 : ℝ) ^ (N + 2) := by
      have : (2 : ℝ) ^ (N + 2) < 2 * (2 : ℝ) ^ (N + 2) := by linarith
      exact one_div_lt_one_div_of_lt hpos this
    linarith

/-- Variante desplazada: `∑_{k=0}^N 1 / 2^(k + 3) < 1 / 4`. -/
lemma geom_half_shift3_lt (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (2 : ℝ) ^ (k + 3)) < 1 / 4 := by
  have h := geom_half_sum_lt N
  have hrew : (∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (2 : ℝ) ^ (k + 3)) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (2 : ℝ) ^ (k + 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
    rw [hp]; ring
  rw [hrew]
  linarith

/-! ## `TINT-EXA-00007` — Ejemplo 13.4.1: Conjuntos enumerados y función de Dirichlet (`none`) -/

/-- `TINT-EXA-00007` Parte (1) (`choice-use: none`): si `Z ⊆ [a, b]` es vacío o enumerado
(`∃ z : ℕ → ℝ, Z ⊆ Set.range z`) y `f` se anula en `[a, b] \ Z`, entonces `f ∈ ℋ𝒦([a, b])`
y `ℋ𝒦∫_a^b f = 0`. -/
theorem TINT_EXA_00007_zero_outside_enumerated {a b : ℝ} (hab : a < b)
    {Z : Set ℝ} {f : ℝ → ℝ}
    (hEnum : Z = ∅ ∨ ∃ z : ℕ → ℝ, Z ⊆ Set.range z)
    (hzero : ∀ x ∈ Set.Icc a b, x ∉ Z → f x = 0) :
    TINT_DEF_00054_HKIntegrable a b f ∧ TINT_DEF_00054_hkIntegral a b f = 0 := by
  classical
  have hhas : TINT_DEF_00054_HasHKIntegral a b f 0 := by
    rcases hEnum with rfl | ⟨z, hZsub⟩
    · simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab]
      intro ε hε
      refine ⟨fun _ => 1, fun _ _ => zero_lt_one, fun P tag _ => ?_⟩
      have hs : TINT_DEF_00003_riemannSum f P tag = 0 := by
        unfold TINT_DEF_00003_riemannSum
        refine Finset.sum_eq_zero fun i _ => ?_
        have hfx : f (tag.ξ i) = 0 :=
          hzero (tag.ξ i) (P.subinterval_subset_Icc i (tag.mem_sub i)) (Set.notMem_empty _)
        rw [hfx, zero_mul]
      rw [hs, sub_zero, abs_zero]
      exact hε
    · simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab]
      intro ε hε
      let idx : ℝ → ℕ := fun t => if h : ∃ k : ℕ, z k = t then Nat.find h else 0
      have hidx_eq : ∀ t ∈ Z, z (idx t) = t := by
        intro t ht
        have hex : ∃ k : ℕ, z k = t := hZsub ht
        dsimp only [idx]
        rw [dif_pos hex]
        exact Nat.find_spec hex
      let δ : ℝ → ℝ := fun t =>
        if t ∈ Z then ε / ((2 : ℝ) ^ (idx t + 4) * (|f t| + 1)) else 1
      have hδ : TINT_DEF_00053_IsGauge a b δ := by
        intro t _
        dsimp only [δ]
        split_ifs
        · positivity
        · exact zero_lt_one
      refine ⟨δ, hδ, fun P tag hfine => ?_⟩
      rw [sub_zero]
      let IZ : Finset (Fin P.n) := Finset.univ.filter fun i => tag.ξ i ∈ Z
      have hsum_eq : TINT_DEF_00003_riemannSum f P tag =
          ∑ i ∈ IZ, f (tag.ξ i) * P.width i := by
        unfold TINT_DEF_00003_riemannSum
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin P.n => tag.ξ i ∈ Z)]
        have hrest : (∑ i ∈ Finset.univ.filter (fun i : Fin P.n => tag.ξ i ∉ Z),
            f (tag.ξ i) * P.width i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hnot : tag.ξ i ∉ Z := (Finset.mem_filter.mp hi).2
          rw [hzero (tag.ξ i) (P.subinterval_subset_Icc i (tag.mem_sub i)) hnot, zero_mul]
        rw [hrest, add_zero]
      rw [hsum_eq]
      by_cases hne : IZ.Nonempty
      · let N : ℕ := IZ.sup fun i => idx (tag.ξ i)
        have hmaps : ∀ i ∈ IZ, idx (tag.ξ i) ∈ Finset.range (N + 1) := by
          intro i hi
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => idx (tag.ξ j)) hi)
        have hterm : ∀ i ∈ IZ,
            |f (tag.ξ i) * P.width i| ≤ ε / (2 : ℝ) ^ (idx (tag.ξ i) + 3) := by
          intro i hi
          have hmemZ : tag.ξ i ∈ Z := (Finset.mem_filter.mp hi).2
          have hf := hfine i
          have hw_lt : P.width i < 2 * δ (tag.ξ i) := by
            dsimp only [TINT_DEF_00003_Partition.width]; linarith [hf.1, hf.2]
          dsimp only [δ] at hw_lt
          rw [if_pos hmemZ] at hw_lt
          rw [abs_mul, abs_of_pos (P.width_pos i)]
          have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (idx (tag.ξ i) + 4) * (|f (tag.ξ i)| + 1) := by
            positivity
          calc |f (tag.ξ i)| * P.width i
              ≤ |f (tag.ξ i)| * (2 * (ε / ((2 : ℝ) ^ (idx (tag.ξ i) + 4) * (|f (tag.ξ i)| + 1)))) :=
                mul_le_mul_of_nonneg_left (le_of_lt hw_lt) (abs_nonneg _)
            _ ≤ (|f (tag.ξ i)| + 1) * (2 * (ε / ((2 : ℝ) ^ (idx (tag.ξ i) + 4) * (|f (tag.ξ i)| + 1)))) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = ε / (2 : ℝ) ^ (idx (tag.ξ i) + 3) := by
                have hp : (2 : ℝ) ^ (idx (tag.ξ i) + 4) = 2 * (2 : ℝ) ^ (idx (tag.ξ i) + 3) := by ring
                rw [hp]
                have h2p : (2 : ℝ) ^ (idx (tag.ξ i) + 3) ≠ 0 := by positivity
                have hfa : |f (tag.ξ i)| + 1 ≠ 0 := by positivity
                field_simp [h2p, hfa]
        have hfiber_le : ∀ k ∈ Finset.range (N + 1),
            (∑ i ∈ IZ.filter (fun i => idx (tag.ξ i) = k), |f (tag.ξ i) * P.width i|) ≤
              2 * (ε / (2 : ℝ) ^ (k + 3)) := by
          intro k _
          have hcard : (IZ.filter fun i => idx (tag.ξ i) = k).card ≤ 2 := by
            have hsub : IZ.filter (fun i => idx (tag.ξ i) = k) ⊆
                Finset.univ.filter fun i : Fin P.n => tag.ξ i = z k := by
              intro i hi
              rw [Finset.mem_filter] at hi ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              have hmemZ : tag.ξ i ∈ Z := (Finset.mem_filter.mp hi.1).2
              rw [← hi.2, hidx_eq (tag.ξ i) hmemZ]
            exact le_trans (Finset.card_le_card hsub)
              ((TINT_PRO_00061_cut_and_multiplicity (hab := hab)).2.2 P tag (z k))
          calc ∑ i ∈ IZ.filter (fun i => idx (tag.ξ i) = k), |f (tag.ξ i) * P.width i|
              ≤ ∑ _i ∈ IZ.filter (fun i => idx (tag.ξ i) = k), (ε / (2 : ℝ) ^ (k + 3)) :=
                Finset.sum_le_sum fun i hi => by
                  have h1 := hterm i (Finset.mem_filter.mp hi).1
                  rwa [(Finset.mem_filter.mp hi).2] at h1
            _ = ((IZ.filter fun i => idx (tag.ξ i) = k).card : ℝ) * (ε / (2 : ℝ) ^ (k + 3)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * (ε / (2 : ℝ) ^ (k + 3)) := by
                have hc : ((IZ.filter fun i => idx (tag.ξ i) = k).card : ℝ) ≤ 2 := by
                  exact_mod_cast hcard
                exact mul_le_mul_of_nonneg_right hc (by positivity)
        calc |∑ i ∈ IZ, f (tag.ξ i) * P.width i|
            ≤ ∑ i ∈ IZ, |f (tag.ξ i) * P.width i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ Finset.range (N + 1),
                ∑ i ∈ IZ.filter (fun i => idx (tag.ξ i) = k), |f (tag.ξ i) * P.width i| := by
              rw [Finset.sum_fiberwise_of_maps_to hmaps]
          _ ≤ ∑ k ∈ Finset.range (N + 1), 2 * (ε / (2 : ℝ) ^ (k + 3)) :=
              Finset.sum_le_sum hfiber_le
          _ = (2 * ε) * ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (2 : ℝ) ^ (k + 3) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ < (2 * ε) * (1 / 4) :=
              mul_lt_mul_of_pos_left (geom_half_shift3_lt N) (by positivity)
          _ < ε := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
        exact hε
  exact ⟨⟨0, hhas⟩, TINT_DEF_00054_hkIntegral_eq hhas⟩

/-- `TINT-EXA-00007` Parte (2) (`choice-use: none`): la función de Dirichlet es
Henstock–Kurzweil integrable en `[0, 1]` con integral `0`, y `ℛ([0, 1]) ⊂neq ℋ𝒦([0, 1])`. -/
theorem TINT_EXA_00007_dirichlet_hk_and_strict_inclusion :
    TINT_DEF_00054_HKIntegrable 0 1 TINT_EXA_00001_dirichlet ∧
    TINT_DEF_00054_hkIntegral 0 1 TINT_EXA_00001_dirichlet = 0 ∧
    (∀ f : ℝ → ℝ, f ∈ TINT_NOT_00002_RiemannSet zero_lt_one →
      TINT_DEF_00054_HKIntegrable 0 1 f) ∧
    (∃ g : ℝ → ℝ, TINT_DEF_00054_HKIntegrable 0 1 g ∧
      g ∉ TINT_NOT_00002_RiemannSet zero_lt_one) := by
  let z : ℕ → ℝ := fun n => ((Encodable.decode (α := ℚ) n).getD 0 : ℝ)
  have hD := TINT_EXA_00007_zero_outside_enumerated zero_lt_one
    (Z := Set.range z) (f := TINT_EXA_00001_dirichlet) (Or.inr ⟨z, subset_rfl⟩)
    (fun x _ hx => by
      unfold TINT_EXA_00001_dirichlet
      rw [if_neg]
      rintro ⟨q, rfl⟩
      exact hx ⟨Encodable.encode q, by simp [z, Encodable.encodek]⟩)
  exact ⟨hD.1, hD.2,
    fun f hf => (TINT_PRO_00062_extends_riemann zero_lt_one hf).1,
    ⟨TINT_EXA_00001_dirichlet, hD.1, TINT_CEX_00004_dirichlet_not_integrable.2.2.2⟩⟩

/-! ## `TINT-PRO-00064` — Proposición 13.4.2: Invariancia en conjuntos de medida nula (`AC_omega`) -/

/-- `TINT-PRO-00064` Parte (1) (`choice-use: AC_omega`): si `E ⊆ [a, b]` satisface
`λ₁*(E) = 0` y `f` se anula en `[a, b] \ E`, entonces `f ∈ ℋ𝒦([a, b])` y `ℋ𝒦∫_a^b f = 0`. -/
theorem TINT_PRO_00064_zero_outside_null {a b : ℝ} (hab : a < b)
    {E : Set ℝ} {f : ℝ → ℝ}
    (hE_null : TINT_DEF_00022_lebesgueOuter1D E = 0)
    (hzero : ∀ x ∈ Set.Icc a b, x ∉ E → f x = 0) :
    TINT_DEF_00054_HKIntegrable a b f ∧ TINT_DEF_00054_hkIntegral a b f = 0 := by
  classical
  have hhas : TINT_DEF_00054_HasHKIntegral a b f 0 := by
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab]
    intro ε hε
    let En : ℕ → Set ℝ := fun n => { x ∈ E | Nat.floor |f x| = n }
    have hEn_zero : ∀ n : ℕ, TINT_DEF_00022_lebesgueOuter1D (En n) = 0 := fun n =>
      le_antisymm
        (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono fun _ hx => hx.1) (le_of_eq hE_null))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    have hcover_ex : ∀ n : ℕ, ∃ G : Set ℝ, IsOpen G ∧ En n ⊆ G ∧
        TINT_DEF_00022_lebesgueMeasure1D G <
          ofReal (ε / (((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2))) := fun n => by
      have hfin : TINT_DEF_00022_lebesgueOuter1D (En n) < posInf := by
        rw [hEn_zero n, zero_def]; exact TINT_DEF_00015_NNExtReal.finite_lt_posInf _ _
      obtain ⟨G, hGo, hsub, hlt⟩ := lebesgue1D_open_cover_of_finite
        (show (0 : ℝ) < ε / (((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2)) by positivity) hfin
      rw [hEn_zero n, zero_add] at hlt
      exact ⟨G, hGo, hsub, hlt⟩
    choose G hG_open hG_sub hG_lt using hcover_ex
    -- Calibre determinista (1/2) sup {r ∈ (0, 1] | (t - r, t + r) ⊆ G (⌊|f t|⌋)} sin AC pleno
    let Rset : ℝ → Set ℝ := fun t =>
      { r : ℝ | 0 < r ∧ r ≤ 1 ∧ Set.Ioo (t - r) (t + r) ⊆ G (Nat.floor |f t|) }
    let δ : ℝ → ℝ := fun t => if t ∈ E then (1 / 2 : ℝ) * sSup (Rset t) else 1
    have hR_props : ∀ t ∈ E, (Rset t).Nonempty ∧ BddAbove (Rset t) ∧ 0 < δ t := by
      intro t ht
      have htG : t ∈ G (Nat.floor |f t|) := hG_sub (Nat.floor |f t|) ⟨ht, rfl⟩
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (hG_open (Nat.floor |f t|)) t htG
      let r₁ := min r₀ 1
      have hr₁_mem : r₁ ∈ Rset t :=
        ⟨lt_min hr₀ zero_lt_one, min_le_right _ _, fun x hx => hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hx.1, hx.2, min_le_left r₀ 1])⟩
      have hbdd : BddAbove (Rset t) := ⟨1, fun _ hr => hr.2.1⟩
      have hsup_ge : r₁ ≤ sSup (Rset t) := le_csSup hbdd hr₁_mem
      refine ⟨⟨r₁, hr₁_mem⟩, hbdd, ?_⟩
      dsimp only [δ]; rw [if_pos ht]
      linarith [lt_min hr₀ zero_lt_one]
    have hδ : TINT_DEF_00053_IsGauge a b δ := by
      intro t _
      by_cases ht : t ∈ E
      · exact (hR_props t ht).2.2
      · dsimp only [δ]; rw [if_neg ht]; exact zero_lt_one
    refine ⟨δ, hδ, fun P tag hfine => ?_⟩
    rw [sub_zero]
    let IE : Finset (Fin P.n) := Finset.univ.filter fun i => tag.ξ i ∈ E
    have hsum_eq : TINT_DEF_00003_riemannSum f P tag = ∑ i ∈ IE, f (tag.ξ i) * P.width i := by
      unfold TINT_DEF_00003_riemannSum
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin P.n => tag.ξ i ∈ E)]
      have hrest : (∑ i ∈ Finset.univ.filter (fun i : Fin P.n => tag.ξ i ∉ E),
          f (tag.ξ i) * P.width i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hzero (tag.ξ i) (P.subinterval_subset_Icc i (tag.mem_sub i))
          (Finset.mem_filter.mp hi).2, zero_mul]
      rw [hrest, add_zero]
    rw [hsum_eq]
    by_cases hne : IE.Nonempty
    · let N : ℕ := IE.sup fun i => Nat.floor |f (tag.ξ i)|
      have hmaps : ∀ i ∈ IE, Nat.floor |f (tag.ξ i)| ∈ Finset.range (N + 1) := by
        intro i hi
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => Nat.floor |f (tag.ξ j)|) hi)
      have hfiber_le : ∀ n ∈ Finset.range (N + 1),
          (∑ i ∈ IE.filter (fun i => Nat.floor |f (tag.ξ i)| = n),
            |f (tag.ξ i) * P.width i|) ≤ ε / (2 : ℝ) ^ (n + 2) := by
        intro n _
        let Jn := IE.filter fun i => Nat.floor |f (tag.ξ i)| = n
        have hIoo_sub : ∀ i ∈ Jn, Set.Ioo (P.leftPt i) (P.rightPt i) ⊆ G n := by
          intro i hi
          have hmemE : tag.ξ i ∈ E := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hfl : Nat.floor |f (tag.ξ i)| = n := (Finset.mem_filter.mp hi).2
          have hp := hR_props (tag.ξ i) hmemE
          have hlt_sup : δ (tag.ξ i) < sSup (Rset (tag.ξ i)) := by
            have hpos := hp.2.2
            dsimp only [δ] at hpos ⊢
            rw [if_pos hmemE] at hpos ⊢; linarith
          obtain ⟨rᵢ, hrᵢ_mem, hrᵢ_gt⟩ := exists_lt_of_lt_csSup hp.1 hlt_sup
          have hf := hfine i
          intro x hx
          have hx_in : x ∈ Set.Ioo (tag.ξ i - rᵢ) (tag.ξ i + rᵢ) :=
            ⟨by linarith [hx.1, hf.1, hrᵢ_gt], by linarith [hx.2, hf.2, hrᵢ_gt]⟩
          have hsub_G := hrᵢ_mem.2.2 hx_in
          rwa [hfl] at hsub_G
        have hbiU := lebesgue1D_measure_biUnion_finset Jn
          (fun i => Set.Ioo (P.leftPt i) (P.rightPt i))
          (fun i _ => (lebesgue1D_Ioo_mem_and_vol (le_of_lt (P.leftPt_lt_rightPt i))).1)
          (fun i _ j _ hne_ij => partition_Ioo_disjoint P hne_ij)
        have hsum_vol : ∑ i ∈ Jn, TINT_DEF_00022_lebesgueMeasure1D
            (Set.Ioo (P.leftPt i) (P.rightPt i)) = ofReal (∑ i ∈ Jn, P.width i) := by
          have h1 : ∀ i ∈ Jn, TINT_DEF_00022_lebesgueMeasure1D
              (Set.Ioo (P.leftPt i) (P.rightPt i)) = ofReal (P.width i) := fun i _ =>
            (lebesgue1D_Ioo_mem_and_vol (le_of_lt (P.leftPt_lt_rightPt i))).2
          rw [Finset.sum_congr rfl h1]
          clear h1 hbiU hIoo_sub
          induction Jn using Finset.induction_on with
          | empty => simp [zero_def, ofReal_of_nonneg]
          | @insert k s hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk, ih,
                ofReal_of_nonneg (le_of_lt (P.width_pos k)),
                ofReal_of_nonneg (Finset.sum_nonneg fun i _ => le_of_lt (P.width_pos i)),
                ofReal_of_nonneg (add_nonneg (le_of_lt (P.width_pos k))
                  (Finset.sum_nonneg fun i _ => le_of_lt (P.width_pos i)))]
            rfl
        have hw_le : ∑ i ∈ Jn, P.width i ≤ ε / (((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2)) := by
          have hmeas_le : ofReal (∑ i ∈ Jn, P.width i) <
              ofReal (ε / (((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2))) := by
            rw [← hsum_vol, ← hbiU.2]
            exact lt_of_le_of_lt
              (TINT_DEF_00022_lebesgueOuter1D.mono (Set.iUnion₂_subset hIoo_sub))
              (hG_lt n)
          rw [ofReal_of_nonneg (Finset.sum_nonneg fun i _ => le_of_lt (P.width_pos i)),
              ofReal_of_nonneg (by positivity)] at hmeas_le
          exact le_of_lt hmeas_le
        calc ∑ i ∈ Jn, |f (tag.ξ i) * P.width i|
            ≤ ∑ i ∈ Jn, ((n : ℝ) + 1) * P.width i := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [abs_mul, abs_of_pos (P.width_pos i)]
              have hfl : Nat.floor |f (tag.ξ i)| = n := (Finset.mem_filter.mp hi).2
              have hlt : |f (tag.ξ i)| < (n : ℝ) + 1 := by
                have := Nat.lt_floor_add_one |f (tag.ξ i)|
                rw [hfl] at this; exact this
              exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt (P.width_pos i))
          _ = ((n : ℝ) + 1) * ∑ i ∈ Jn, P.width i := (Finset.mul_sum _ _ _).symm
          _ ≤ ((n : ℝ) + 1) * (ε / (((n : ℝ) + 1) * (2 : ℝ) ^ (n + 2))) :=
              mul_le_mul_of_nonneg_left hw_le (by positivity)
          _ = ε / (2 : ℝ) ^ (n + 2) := by
              have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
              have h2p : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
              field_simp [hn1, h2p]
      calc |∑ i ∈ IE, f (tag.ξ i) * P.width i|
          ≤ ∑ i ∈ IE, |f (tag.ξ i) * P.width i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n ∈ Finset.range (N + 1),
              ∑ i ∈ IE.filter (fun i => Nat.floor |f (tag.ξ i)| = n),
                |f (tag.ξ i) * P.width i| := by
            rw [Finset.sum_fiberwise_of_maps_to hmaps]
        _ ≤ ∑ n ∈ Finset.range (N + 1), ε / (2 : ℝ) ^ (n + 2) :=
            Finset.sum_le_sum hfiber_le
        _ = ε * ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (2 : ℝ) ^ (n + 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by ring
        _ < ε * (1 / 2) := mul_lt_mul_of_pos_left (geom_half_sum_lt N) hε
        _ < ε := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
      exact hε
  exact ⟨⟨0, hhas⟩, TINT_DEF_00054_hkIntegral_eq hhas⟩

/-- `TINT-PRO-00064` Parte (2) (`choice-use: AC_omega`): invariancia de `ℋ𝒦([a, b])` y del
valor de la integral bajo modificaciones en un conjunto de medida de Lebesgue nula. -/
theorem TINT_PRO_00064_ae_invariance {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f)
    (hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → g x = f x)) :
    TINT_DEF_00054_HKIntegrable a b g ∧
    TINT_DEF_00054_hkIntegral a b g = TINT_DEF_00054_hkIntegral a b f := by
  obtain ⟨N, _, hN0, hagree⟩ := hae
  have hdiff := TINT_PRO_00064_zero_outside_null hab (E := N ∩ Set.Icc a b)
      (f := fun x => g x - f x)
      (le_antisymm
        (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left) (le_of_eq hN0))
        (TINT_DEF_00015_NNExtReal.zero_le _))
      (fun x hxI hxnot => by
        have hxN : x ∉ N := fun h => hxnot ⟨h, hxI⟩
        rw [hagree x hxN hxI, sub_self])
  have hlin := TINT_PRO_00062_linearity (α := 1) (β := 1)
    (TINT_DEF_00054_hkIntegral_spec hf) (TINT_DEF_00054_hkIntegral_spec hdiff.1)
  rw [hdiff.2] at hlin
  have hg_has : TINT_DEF_00054_HasHKIntegral a b g (TINT_DEF_00054_hkIntegral a b f) := by
    have heq_fun : (fun x => 1 * f x + 1 * (g x - f x)) = g := by ext x; ring
    have heq_val : 1 * TINT_DEF_00054_hkIntegral a b f + 1 * 0 =
        TINT_DEF_00054_hkIntegral a b f := by ring
    rwa [heq_fun, heq_val] at hlin
  exact ⟨⟨_, hg_has⟩, TINT_DEF_00054_hkIntegral_eq hg_has⟩

end TratadoIntegracion.Chapter13.NullSetsAndExamples
