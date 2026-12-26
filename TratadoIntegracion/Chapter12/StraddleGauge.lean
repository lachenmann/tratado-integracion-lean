/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TratadoIntegracion.Chapter2.Partitions

/-!
# Capítulo 12 (§12.6) — Lema del tridente y sumas de Riemann calibradas

Formalización fiel (`TINT-LEAN-0013`, Fase 2/2) de:
- `TINT-LEM-00017` (§12.6.1): lema del tridente para toda derivada finita relativa a `[a, b]`.
- `TINT-PRO-00060` (§12.6.2): calibre determinista `δ(t) = (1/2) sup A(t)` y estimación
  `|R(F', P, ξ) - (F b - F a)| ≤ ε (b - a)` para toda partición etiquetada `δ`-fina.

Aislamiento fundacional (`DQA-18`): ambos nodos son `choice-use: none` (cero `AC`, cero `AC_omega`,
cero `DC`).
-/

noncomputable section

namespace TratadoIntegracion.Chapter12.StraddleGauge

open TratadoIntegracion.Chapter2.Partitions

/-! ### `TINT-LEM-00017` (§12.6.1) — Lema del tridente -/

/-- `TINT-LEM-00017`: Si `F` admite derivada finita `d` relativa a `[a, b]` en `t ∈ [a, b]`,
para todo `ε > 0` existe `δ > 0` tal que toda cuerda `[u, v] ⊆ [a, b]` que contenga a `t`
dentro de `(t - δ, t + δ)` satisface `|F v - F u - d * (v - u)| ≤ ε * (v - u)`. -/
theorem TINT_LEM_00017_straddle_lemma {a b t d ε : ℝ} {F : ℝ → ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b)
    (hF : HasDerivWithinAt F d (Set.Icc a b) t) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
        t - δ < u → u ≤ t → t ≤ v → v < t + δ →
        |F v - F u - d * (v - u)| ≤ ε * (v - u) := by
  have _ := hab
  have _ := ht
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp hF
  obtain ⟨δ, hδ, hprop⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
  refine ⟨δ, hδ, fun u v hu hv htu hut htv hvt => ?_⟩
  have hpoint : ∀ s ∈ Set.Icc a b, |s - t| < δ → |F s - F t - d * (s - t)| ≤ ε * |s - t| := by
    intro s hs hst
    by_cases heq : s = t
    · subst heq; simp
    · have hmem : s ∈ Set.Icc a b \ {t} := ⟨hs, heq⟩
      have hdist : dist s t < δ := by rwa [Real.dist_eq]
      have hslope := hprop hmem hdist
      rw [Real.dist_eq, slope_def_field] at hslope
      have hsne : s - t ≠ 0 := sub_ne_zero.mpr heq
      have hrew : (F s - F t) / (s - t) - d = (F s - F t - d * (s - t)) / (s - t) := by
        field_simp [hsne]
      rw [hrew, abs_div] at hslope
      have hlt : |F s - F t - d * (s - t)| < ε * |s - t| :=
        (div_lt_iff₀ (abs_pos.mpr hsne)).mp hslope
      exact le_of_lt hlt
  have hv_est : |F v - F t - d * (v - t)| ≤ ε * (v - t) := by
    have h := hpoint v hv (by rw [abs_of_nonneg (sub_nonneg.mpr htv)]; linarith)
    rwa [abs_of_nonneg (sub_nonneg.mpr htv)] at h
  have hu_est : |F t - F u - d * (t - u)| ≤ ε * (t - u) := by
    have h := hpoint u hu (by rw [abs_of_nonpos (sub_nonpos.mpr hut)]; linarith)
    have hneg : |F t - F u - d * (t - u)| = |F u - F t - d * (u - t)| := by
      rw [show F t - F u - d * (t - u) = -(F u - F t - d * (u - t)) by ring, abs_neg]
    have habs : |u - t| = t - u := by rw [abs_of_nonpos (sub_nonpos.mpr hut)]; ring
    rw [hneg]; rwa [habs] at h
  have hsplit : F v - F u - d * (v - u) =
      (F v - F t - d * (v - t)) + (F t - F u - d * (t - u)) := by ring
  rw [hsplit]
  calc |(F v - F t - d * (v - t)) + (F t - F u - d * (t - u))|
      ≤ |F v - F t - d * (v - t)| + |F t - F u - d * (t - u)| := abs_add_le _ _
    _ ≤ ε * (v - t) + ε * (t - u) := add_le_add hv_est hu_est
    _ = ε * (v - u) := by ring

/-! ### `TINT-PRO-00060` (§12.6.2) — Calibre determinista y sumas de Riemann calibradas -/

/-- Conjunto de radios admisibles `A(t) ⊆ (0, 1]` para la construcción determinista del calibre. -/
def straddleRadiusSet (F F' : ℝ → ℝ) (a b ε t : ℝ) : Set ℝ :=
  { r : ℝ | 0 < r ∧ r ≤ 1 ∧
      ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
        t - r < u → u ≤ t → t ≤ v → v < t + r →
        |F v - F u - F' t * (v - u)| ≤ ε * (v - u) }

/-- Calibre determinista `δ(t) := (1/2) sup A(t) ∈ (0, 1/2]` sin ninguna forma de elección. -/
def TINT_PRO_00060_straddleGauge (F F' : ℝ → ℝ) (a b ε t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * sSup (straddleRadiusSet F F' a b ε t)

/-- `TINT-PRO-00060`: Para toda `F` derivable (relativa a `[a, b]`) en todo punto de `[a, b]`
y todo `ε > 0`, el calibre determinista `δ := TINT_PRO_00060_straddleGauge F F' a b ε` es
estrictamente positivo en `[a, b]` y controla el error de toda suma de Riemann etiquetada
`δ`-fina por `ε * (b - a)`. -/
theorem TINT_PRO_00060_calibrated_riemann_sums {a b ε : ℝ} (hab : a < b)
    {F F' : ℝ → ℝ}
    (hF : ∀ t ∈ Set.Icc a b, HasDerivWithinAt F (F' t) (Set.Icc a b) t)
    (hε : 0 < ε) :
    let δ := TINT_PRO_00060_straddleGauge F F' a b ε
    (∀ t ∈ Set.Icc a b, 0 < δ t ∧ δ t ≤ 1 / 2) ∧
    (∀ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
      (∀ i : Fin P.n, tag.ξ i - δ (tag.ξ i) < P.leftPt i ∧ P.rightPt i < tag.ξ i + δ (tag.ξ i)) →
      |TINT_DEF_00003_riemannSum F' P tag - (F b - F a)| ≤ ε * (b - a)) := by
  intro δ
  have hA_props : ∀ t ∈ Set.Icc a b,
      (straddleRadiusSet F F' a b ε t).Nonempty ∧
      BddAbove (straddleRadiusSet F F' a b ε t) ∧
      0 < δ t ∧ δ t ≤ 1 / 2 := fun t ht => by
    obtain ⟨r₀, hr₀, hstr⟩ := TINT_LEM_00017_straddle_lemma hab ht (hF t ht) hε
    let r₁ := min r₀ 1
    have hr₁_mem : r₁ ∈ straddleRadiusSet F F' a b ε t :=
      ⟨lt_min hr₀ zero_lt_one, min_le_right _ _, fun u v hu hv htu hut htv hvt =>
        hstr u v hu hv (by linarith [min_le_left r₀ 1]) hut htv (by linarith [min_le_left r₀ 1])⟩
    have hbdd : BddAbove (straddleRadiusSet F F' a b ε t) := ⟨1, fun _ hr => hr.2.1⟩
    have hsup_ge : r₁ ≤ sSup (straddleRadiusSet F F' a b ε t) := le_csSup hbdd hr₁_mem
    have hsup_le : sSup (straddleRadiusSet F F' a b ε t) ≤ 1 := csSup_le ⟨r₁, hr₁_mem⟩ fun _ hr => hr.2.1
    refine ⟨⟨r₁, hr₁_mem⟩, hbdd, ?_, ?_⟩
    · dsimp only [δ, TINT_PRO_00060_straddleGauge]
      linarith [lt_min hr₀ zero_lt_one]
    · dsimp only [δ, TINT_PRO_00060_straddleGauge]
      linarith
  refine ⟨fun t ht => ⟨(hA_props t ht).2.2.1, (hA_props t ht).2.2.2⟩, fun P tag hfine => ?_⟩
  have htele : F b - F a = ∑ i : Fin P.n, (F (P.rightPt i) - F (P.leftPt i)) := by
    let g : ℕ → ℝ := fun k =>
      if hk : k < P.n + 1 then F (P.pts ⟨k, hk⟩) else F b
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
  have hterm : ∀ i : Fin P.n,
      |F' (tag.ξ i) * P.width i - (F (P.rightPt i) - F (P.leftPt i))| ≤ ε * P.width i := fun i => by
    have ht_mem : tag.ξ i ∈ Set.Icc a b :=
      ⟨le_trans (P.subinterval_subset_Icc i (by exact ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt i)⟩)).1 (tag.mem_sub i).1,
       le_trans (tag.mem_sub i).2 (P.subinterval_subset_Icc i (by exact ⟨le_of_lt (P.leftPt_lt_rightPt i), le_rfl⟩)).2⟩
    have hprops := hA_props (tag.ξ i) ht_mem
    have hlt_sup : δ (tag.ξ i) < sSup (straddleRadiusSet F F' a b ε (tag.ξ i)) := by
      have hpos : 0 < δ (tag.ξ i) := hprops.2.2.1
      dsimp only [δ, TINT_PRO_00060_straddleGauge] at hpos ⊢
      linarith
    obtain ⟨rᵢ, hrᵢ_mem, hrᵢ_gt⟩ := exists_lt_of_lt_csSup hprops.1 hlt_sup
    have hf := hfine i
    have hleft_mem : P.leftPt i ∈ Set.Icc a b :=
      P.subinterval_subset_Icc i ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt i)⟩
    have hright_mem : P.rightPt i ∈ Set.Icc a b :=
      P.subinterval_subset_Icc i ⟨le_of_lt (P.leftPt_lt_rightPt i), le_rfl⟩
    have hest := hrᵢ_mem.2.2 (P.leftPt i) (P.rightPt i) hleft_mem hright_mem
      (by linarith [hf.1, hrᵢ_gt]) (tag.mem_sub i).1
      (tag.mem_sub i).2 (by linarith [hf.2, hrᵢ_gt])
    rw [abs_sub_comm]
    exact hest
  unfold TINT_DEF_00003_riemannSum
  rw [htele, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin P.n, (F' (tag.ξ i) * P.width i - (F (P.rightPt i) - F (P.leftPt i)))|
      ≤ ∑ i : Fin P.n, |F' (tag.ξ i) * P.width i - (F (P.rightPt i) - F (P.leftPt i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin P.n, ε * P.width i := Finset.sum_le_sum fun i _ => hterm i
    _ = ε * ∑ i : Fin P.n, P.width i := (Finset.mul_sum _ _ _).symm
    _ = ε * (b - a) := by rw [TINT_LEM_00003_sum_widths P]

end TratadoIntegracion.Chapter12.StraddleGauge
