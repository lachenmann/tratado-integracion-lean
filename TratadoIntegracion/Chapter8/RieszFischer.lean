import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter4.QuadraticIncompleteness

/-!
# Capítulo 8, Sección 8.3 — Teorema de Riesz–Fischer y resolución de la Crisis II

Certificación en nivel `lean-structural` sobre `ℝ` de los dos resultados de §8.3 de
`TINT-C08 v1.0.0` (100 % libre de `AC` pleno; cero referencias a Vitali ni a `TINT-CEX-00019`,
y sin importar `Mathlib.MeasureTheory`, `intervalIntegral`, `Real.exp`, `Real.log`, `Real.rpow`
ni espacios normados/de Hilbert preconstruidos de Mathlib):

- `TINT-THM-00043` (`choice-use: AC_omega`): Teorema de Riesz–Fischer (1907, 1910):
  1. Completitud en `ℒ^p(μ)` (sin elección) para todo `1 ≤ p ≤ ∞`, con subsucesión convergente
     `μ`-c.t.p. y (para `1 ≤ p < ∞`) dominante no negativa `H ∈ ℒ^p(μ)`.
  2. Completitud de los espacios cociente `L^p(μ)` (`TINT_DEF_00035_IsBanachSpace`) y carácter de
     espacio de Hilbert real de `L²(μ)` (`TINT_DEF_00035_IsHilbertSpace`).
- `TINT-COR-00014` (`choice-use: AC_omega`): Resolución definitiva de la Crisis II del Capítulo 4:
  inmersión lineal isométrica de `(ℛ([0, 1]) / ~_{λ₁}, d₂)` en `L²([0, 1], λ₁)`, convergencia
  exacta de las etapas `1_{K_m}` de Smith–Volterra–Cantor hacia `[1_K]` con
  `‖[1_{K_m}] - [1_K]‖₂² = 2^{-(m+1)}`, y convergencia de las truncaciones de `x^{-1/4}` hacia
  `[x^{-1/4}]` mediante convergencia dominada.
-/

namespace TratadoIntegracion.Chapter8.RieszFischer

open Filter
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter4.SmithVolterraCantor
open TratadoIntegracion.Chapter4.QuadraticIncompleteness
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

/-! ### `TINT-THM-00043` (§8.3.1): Teorema de Riesz–Fischer (1907, 1910) -/

/-- Helper: monotonía de `ofReal`. -/
private lemma ofReal_mono {a b : ℝ} (h : a ≤ b) : ofReal a ≤ ofReal b :=
  max_le_max h le_rfl

private lemma rpow_pos_of_pos {x : ℝ} (hx : 0 < x) (p : ℝ) : 0 < TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow; rw [if_pos hx]; exact TINT_LEM_00011_exp_pos _

private lemma rpow_nonneg (x p : ℝ) : 0 ≤ TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow
  split_ifs
  · exact le_of_lt (TINT_LEM_00011_exp_pos _)
  · exact le_rfl

private lemma rpow_one_right {x : ℝ} (hx : 0 ≤ x) : TINT_LEM_00011_rpow x 1 = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]
  · unfold TINT_LEM_00011_rpow
    rw [if_pos hpos, one_mul, TINT_LEM_00011_ln_properties.1 x hpos]

private lemma exp_neg (t : ℝ) : TINT_LEM_00011_exp (-t) = (TINT_LEM_00011_exp t)⁻¹ := by
  have hmul : TINT_LEM_00011_exp t * TINT_LEM_00011_exp (-t) = 1 := by
    rw [← TINT_LEM_00011_exp_add, add_neg_cancel]
    have h0 := TINT_LEM_00011_exp_add 0 0
    rw [add_zero] at h0
    have hpos := TINT_LEM_00011_exp_pos 0
    nlinarith
  exact eq_inv_of_mul_eq_one_right hmul

/-- Helper: diferencia de dos funciones reales en `ℒ^p(μ)`. -/
private noncomputable def lpDiffR {X : Type*} (f g : X → ℝ) (x : X) : ℝ := f x - g x

/-- Helper: `‖f - g‖_p` es finito para `f, g ∈ ℒ^p_ℝ(μ)`. -/
private lemma lpDiffR_inLp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    {f g : X → ℝ}
    (hf : TINT_DEF_00034_InLp μ e (ofRealFun f))
    (hg : TINT_DEF_00034_InLp μ e (ofRealFun g)) :
    TINT_DEF_00034_InLp μ e (ofRealFun (fun x => f x - g x)) := by
  have hneg := ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.2 (-1) g hg).1
  have hsum := ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.1 f (fun x => (-1) * g x) hf hneg).1
  have heq : (fun x => f x + (-1) * g x) = fun x => f x - g x := by funext x; ring
  rwa [heq] at hsum

/-- Helper: cota de Minkowski para sumas finitas de funciones reales no negativas en `ℒ^p`. -/
private lemma lpNorm_finset_sum_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    (a : ℕ → X → ℝ) (ha : ∀ j, TINT_DEF_00034_InLp μ e (ofRealFun (a j))) (K : ℕ) :
    TINT_DEF_00034_InLp μ e (ofRealFun (fun x => ∑ j ∈ Finset.range K, a j x)) ∧
    (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => ∑ j ∈ Finset.range K, a j x))).toReal ≤
      ∑ j ∈ Finset.range K, (TINT_DEF_00034_lpNorm μ e (ofRealFun (a j))).toReal := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have h0 := (TINT_THM_00042_lpReal_vector_seminorm μ e).1
    have hn0 : TINT_DEF_00034_lpNorm μ e (ofRealFun (fun _ : X => (0 : ℝ))) = 0 :=
      (TINT_PRO_00037_homog_ae_zero μ e).2.2 _ h0.1 |>.mpr ⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩
    exact ⟨h0, by rw [hn0]; rfl⟩
  | succ K ih =>
    have hsum := (TINT_THM_00042_lpReal_vector_seminorm μ e).2.1
      (fun x => ∑ j ∈ Finset.range K, a j x) (a K) ih.1 (ha K)
    have heq : (fun x => (∑ j ∈ Finset.range K, a j x) + a K x) =
        fun x => ∑ j ∈ Finset.range (K + 1), a j x := by
      funext x; rw [Finset.sum_range_succ]
    rw [heq] at hsum
    refine ⟨hsum.1, ?_⟩
    rw [Finset.sum_range_succ]
    exact le_trans hsum.2 (add_le_add ih.2 le_rfl)

/-- Helper: `∑_{j < K} (1/2)^{j+1} < 1`. -/
private lemma geom_half_sum_lt_one (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Helper: medibilidad real de un límite puntual de funciones reales medibles. -/
private lemma realMeasurable_of_tendsto {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (u : ℕ → X → ℝ) (f : X → ℝ)
    (hu : ∀ k, TINT_DEF_00023_RealMeasurable M (u k))
    (hlim : ∀ x, Tendsto (fun k => u k x) atTop (nhds (f x))) :
    TINT_DEF_00023_RealMeasurable M f := by
  have h1 := (TINT_PRO_00030_countable_limits M (fun k => ofRealFun (u k)) hu).2.2.2.1
  have heq : extLimInf (fun k => ofRealFun (u k)) = ofRealFun f := by
    funext x
    exact ((extLim_iff_tendsto (fseq := u) (x := x) (L := f x)).mpr (hlim x)).1
  rw [heq] at h1
  exact h1

/-- `TINT-THM-00043` (Parte 1 — Completitud en `ℒ^p(μ)` sin elección):
Toda sucesión de Cauchy `(f_k)` en `ℒ^p(μ)` (`1 ≤ p ≤ ∞`) converge en `‖·‖_p` a una función real
`ℳ`-medible `f ∈ ℒ^p(μ)`, y admite una subsucesión `(f_{n_j})` convergente `μ`-c.t.p. a `f`
(dominada por una función no negativa `H ∈ ℒ^p(μ)` cuando `1 ≤ p < ∞`). -/
theorem TINT_THM_00043_riesz_fischer_pre {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    (fseq : ℕ → X → TINT_DEF_00015_ExtReal)
    (hmem : ∀ k, TINT_DEF_00034_InLp μ e (fseq k))
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ m ≥ N,
      (TINT_DEF_00034_lpNorm μ e
        (ofRealFun (fun x => TINT_PRO_00037_realRep (fseq k) x -
          TINT_PRO_00037_realRep (fseq m) x))).toReal < ε) :
    ∃ f : X → ℝ,
      TINT_DEF_00034_InLp μ e (ofRealFun f) ∧
      Tendsto (fun k => (TINT_DEF_00034_lpNorm μ e
        (ofRealFun (fun x => TINT_PRO_00037_realRep (fseq k) x - f x))).toReal) atTop (nhds 0) ∧
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        TINT_DEF_00027_AlmostEverywhere μ
          (fun x => Tendsto (fun j => TINT_PRO_00037_realRep (fseq (sub j)) x) atTop (nhds (f x))) ∧
        (match e with
        | .fin _ _ =>
            ∃ H : X → TINT_DEF_00015_NNExtReal,
              TINT_DEF_00023_NNMeasurable M H ∧
              TINT_DEF_00034_InLp μ e (fun x => (H x).toExtReal) ∧
              TINT_DEF_00027_AlmostEverywhere μ (fun x => ∀ j, extAbs (fseq (sub j) x) ≤ H x)
        | .infty => True) := by
  classical
  let fr : ℕ → X → ℝ := fun k => TINT_PRO_00037_realRep (fseq k)
  have hfr_m : ∀ k, TINT_DEF_00023_RealMeasurable M (fr k) :=
    fun k => (TINT_PRO_00037_finite_ae_and_realRep μ (hmem k)).2.1
  have hfr_inLp : ∀ k, TINT_DEF_00034_InLp μ e (ofRealFun (fr k)) := fun k => by
    refine ⟨hfr_m k, ?_⟩
    rw [(TINT_PRO_00037_finite_ae_and_realRep μ (hmem k)).2.2.2]
    exact (hmem k).2
  cases e with
  | infty =>
    -- Caso `p = ∞`: unión numerable `N = ⋃ k m, N_{k, m}`
    let Nkm : ℕ → ℕ → Set X := fun k m =>
      { x : X | TINT_DEF_00034_essSup μ (ofRealFun (fun y => fr k y - fr m y)) <
        extAbs (ofRealFun (fun y => fr k y - fr m y) x) }
    have hNkm_meas : ∀ k m, Nkm k m ∈ M.sets := fun k m => by
      have hd := lpDiffR_inLp μ .infty (hfr_inLp k) (hfr_inLp m)
      obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hd.2
      have hset : Nkm k m = { x : X | .finite r hr0 < extAbs (ofRealFun (fun y => fr k y - fr m y) x) } := by
        dsimp only [Nkm]
        change { x : X | TINT_DEF_00034_lpNorm μ .infty (ofRealFun (fun y => fr k y - fr m y)) < _ } = _
        rw [hreq]
      rw [hset]; exact nnMeasurable_gt_set (nnMeasurable_extAbs hd.1) hr0
    have hNkm_zero : ∀ k m, μ (Nkm k m) = 0 := fun k m => by
      have hd := lpDiffR_inLp μ .infty (hfr_inLp k) (hfr_inLp m)
      have hae := TINT_PRO_00037_essSup_ae_bound μ hd.1 hd.2
      obtain ⟨E, hEm, hE0, hEle⟩ := hae
      have hsub : Nkm k m ⊆ E := fun x hx => by
        by_contra hxE; exact not_lt.mpr (hEle x hxE) hx
      exact le_antisymm (le_trans (TINT_PRO_00026_mono_and_sdiff μ (hNkm_meas k m) hEm hsub).2.1
        (le_of_eq hE0)) (zero_le _)
    let N : Set X := ⋃ k : ℕ, ⋃ m : ℕ, Nkm k m
    have hN_meas : N ∈ M.sets := M.iUnion_mem _ fun k => M.iUnion_mem _ fun m => hNkm_meas k m
    have hN_zero : μ N = 0 := by
      have hrow : ∀ k, μ (⋃ m : ℕ, Nkm k m) = 0 := fun k => by
        have hsub := TINT_PRO_00026_countable_subadditivity μ (fun m => Nkm k m) (fun m => hNkm_meas k m)
        have hser : TINT_DEF_00016_extSeries (fun m => μ (Nkm k m)) = 0 := by
          simp_rw [hNkm_zero k]; exact TINT_DEF_00016_extSeries_zero
        exact le_antisymm (hser ▸ hsub) (zero_le _)
      have hsub := TINT_PRO_00026_countable_subadditivity μ (fun k => ⋃ m : ℕ, Nkm k m)
        (fun k => M.iUnion_mem _ fun m => hNkm_meas k m)
      have hser : TINT_DEF_00016_extSeries (fun k => μ (⋃ m : ℕ, Nkm k m)) = 0 := by
        simp_rw [hrow]; exact TINT_DEF_00016_extSeries_zero
      exact le_antisymm (hser ▸ hsub) (zero_le _)
    have hpt_bound : ∀ x ∉ N, ∀ k m,
        |fr k x - fr m x| ≤ (TINT_DEF_00034_lpNorm μ .infty (ofRealFun (fun y => fr k y - fr m y))).toReal := by
      intro x hx k m
      have hnot : x ∉ Nkm k m := fun h => hx (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨m, h⟩⟩)
      have hle : extAbs (ofRealFun (fun y => fr k y - fr m y) x) ≤
          TINT_DEF_00034_essSup μ (ofRealFun (fun y => fr k y - fr m y)) := not_lt.mp hnot
      have hd := lpDiffR_inLp μ .infty (hfr_inLp k) (hfr_inLp m)
      obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hd.2
      change TINT_DEF_00034_essSup μ (ofRealFun (fun y => fr k y - fr m y)) = .finite r hr0 at hreq
      change |fr k x - fr m x| ≤ (TINT_DEF_00034_essSup μ (ofRealFun (fun y => fr k y - fr m y))).toReal
      rw [hreq] at hle ⊢
      dsimp only [ofRealFun] at hle
      rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at hle
      exact hle
    have hpt_cauchy : ∀ x ∉ N, CauchySeq (fun k => fr k x) := fun x hx => by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N0, hN0⟩ := hcauchy ε hε
      refine ⟨N0, fun k hk m hm => ?_⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hpt_bound x hx k m) (hN0 k hk m hm)
    let f : X → ℝ := fun x =>
      if hx : x ∈ Nᶜ then (cauchySeq_tendsto_of_complete (hpt_cauchy x hx)).choose else 0
    have hf_lim_out : ∀ x ∉ N, Tendsto (fun k => fr k x) atTop (nhds (f x)) := fun x hx => by
      dsimp only [f]; rw [dif_pos (show x ∈ Nᶜ from hx)]
      exact (cauchySeq_tendsto_of_complete (hpt_cauchy x hx)).choose_spec
    have hf_lim_all : ∀ x : X, Tendsto (fun k => fr k x * TINT_DEF_00024_indicator Nᶜ x) atTop (nhds (f x)) := by
      intro x
      by_cases hx : x ∈ N
      · have heq : (fun k => fr k x * TINT_DEF_00024_indicator Nᶜ x) = fun _ => 0 := by
          funext _; simp [TINT_DEF_00024_indicator, hx]
        have hfx : f x = 0 := by dsimp only [f]; rw [dif_neg (by simpa using hx)]
        rw [heq, hfx]; exact tendsto_const_nhds
      · have heq : (fun k => fr k x * TINT_DEF_00024_indicator Nᶜ x) = fun k => fr k x := by
          funext _; simp [TINT_DEF_00024_indicator, hx]
        rw [heq]; exact hf_lim_out x hx
    have hf_meas : TINT_DEF_00023_RealMeasurable M f :=
      realMeasurable_of_tendsto (fun k x => fr k x * TINT_DEF_00024_indicator Nᶜ x) f
        (fun k => realMeasurable_mul (hfr_m k) (realMeasurable_indicator (M.compl_mem hN_meas)))
        hf_lim_all
    have hnorm_bound : ∀ ε > 0, ∃ N0 : ℕ, ∀ k ≥ N0,
        TINT_DEF_00034_lpNorm μ .infty (ofRealFun (fun x => fr k x - f x)) ≤ ofReal ε := by
      intro ε hε
      obtain ⟨N0, hN0⟩ := hcauchy ε hε
      refine ⟨N0, fun k hk => ?_⟩
      have hd_m : TINT_DEF_00023_ExtMeasurable M (ofRealFun (fun x => fr k x - f x)) :=
        realMeasurable_sub (hfr_m k) hf_meas
      rw [ofReal_of_nonneg (le_of_lt hε)]
      refine TINT_PRO_00037_essSup_le_of_ae_bound μ hd_m (le_of_lt hε) ⟨N, hN_meas, hN_zero, fun x hx => ?_⟩
      dsimp only [ofRealFun]
      rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
      show |fr k x - f x| ≤ ε
      have htend : Tendsto (fun m => |fr k x - fr m x|) atTop (nhds |fr k x - f x|) :=
        (tendsto_const_nhds.sub (hf_lim_out x hx)).abs
      refine le_of_tendsto htend ?_
      filter_upwards [Filter.eventually_ge_atTop N0] with m hm
      exact le_of_lt (lt_of_le_of_lt (hpt_bound x hx k m) (hN0 k hk m hm))
    have hf_inLp : TINT_DEF_00034_InLp μ .infty (ofRealFun f) := by
      obtain ⟨N0, hN0⟩ := hnorm_bound 1 zero_lt_one
      have hdiff_inLp : TINT_DEF_00034_InLp μ .infty (ofRealFun (fun x => f x - fr N0 x)) := by
        have h1 := ((TINT_THM_00042_lpReal_vector_seminorm μ .infty).2.2 (-1) (fun x => fr N0 x - f x)
          ⟨realMeasurable_sub (hfr_m N0) hf_meas, lt_of_le_of_lt (hN0 N0 le_rfl)
            (by rw [ofReal_of_nonneg zero_le_one]; trivial)⟩).1
        have heq : (fun x => (-1) * (fr N0 x - f x)) = fun x => f x - fr N0 x := by funext x; ring
        rwa [heq] at h1
      have hsum := ((TINT_THM_00042_lpReal_vector_seminorm μ .infty).2.1 (fr N0)
        (fun x => f x - fr N0 x) (hfr_inLp N0) hdiff_inLp).1
      have heq : (fun x => fr N0 x + (f x - fr N0 x)) = f := by funext x; ring
      rwa [heq] at hsum
    have hconv_norm : Tendsto (fun k => (TINT_DEF_00034_lpNorm μ .infty
        (ofRealFun (fun x => fr k x - f x))).toReal) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N0, hN0⟩ := hnorm_bound (ε / 2) (by linarith)
      refine ⟨N0, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _)]
      have hfin_eps : ofReal (ε / 2) < posInf := by rw [ofReal_of_nonneg (by linarith)]; trivial
      have hle := toReal_le_toReal hfin_eps (hN0 k hk)
      rw [toReal_ofReal_of_nonneg (by linarith)] at hle
      linarith
    exact ⟨f, hf_inLp, hconv_norm, id, strictMono_id, ⟨N, hN_meas, hN_zero, hf_lim_out⟩, trivial⟩
  | fin p hp =>
    -- Caso `1 ≤ p < ∞`: subsucesión rápida vía `Nat.find` + Minkowski + Beppo Levi + Fatou
    have hp0 : 0 < p := by linarith
    let P : ℕ → ℕ → Prop := fun j N =>
      ∀ k ≥ N, ∀ m ≥ N,
        (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun x => fr k x - fr m x))).toReal <
          (1 / 2 : ℝ) ^ (j + 1)
    have hP_ex : ∀ j, ∃ N, P j N := fun j => hcauchy ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)
    have hstep_ex : ∀ j prev, ∃ N, prev < N ∧ P (j + 1) N := fun j prev =>
      let ⟨N, hN⟩ := hP_ex (j + 1)
      ⟨max N (prev + 1), by omega, fun k hk m hm =>
        hN k (le_trans (Nat.le_max_left _ _) hk) m (le_trans (Nat.le_max_left _ _) hm)⟩
    let sub : ℕ → ℕ := Nat.rec
      (@Nat.find _ (Classical.decPred _) (hP_ex 0))
      fun j prev => @Nat.find _ (Classical.decPred _) (hstep_ex j prev)
    have hsub_lt : ∀ j, sub j < sub (j + 1) := fun j =>
      (@Nat.find_spec _ (Classical.decPred _) (hstep_ex j (sub j))).1
    have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ hsub_lt
    have hsub_P : ∀ j, P j (sub j) := fun j => by
      cases j with
      | zero => exact @Nat.find_spec _ (Classical.decPred _) (hP_ex 0)
      | succ j => exact (@Nat.find_spec _ (Classical.decPred _) (hstep_ex j (sub j))).2
    have hstep_norm : ∀ j,
        (TINT_DEF_00034_lpNorm μ (.fin p hp)
          (ofRealFun (fun x => fr (sub (j + 1)) x - fr (sub j) x))).toReal < (1 / 2 : ℝ) ^ (j + 1) :=
      fun j => hsub_P j (sub (j + 1)) (le_of_lt (hsub_lt j)) (sub j) le_rfl
    let a : ℕ → X → ℝ := fun j x => |fr (sub (j + 1)) x - fr (sub j) x|
    have ha_inLp : ∀ j, TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun (a j)) := fun j => by
      have hd := lpDiffR_inLp μ (.fin p hp) (hfr_inLp (sub (j + 1))) (hfr_inLp (sub j))
      have hm : TINT_DEF_00023_RealMeasurable M (a j) := nnMeasurable_extAbs hd.1
      have heq_n : TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (a j)) =
          TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun x => fr (sub (j + 1)) x - fr (sub j) x)) := by
        dsimp only [TINT_DEF_00034_lpNorm]; congr 2; funext x
        change TINT_DEF_00034_nnPow (extAbs (.finite (a j x))) p hp0 =
          TINT_DEF_00034_nnPow (extAbs (.finite (fr (sub (j + 1)) x - fr (sub j) x))) p hp0
        simp only [extAbs_fin, a, abs_abs]
      exact ⟨hm, by rw [heq_n]; exact hd.2⟩
    have ha_norm : ∀ j, (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (a j))).toReal <
        (1 / 2 : ℝ) ^ (j + 1) := fun j => by
      have heq_n : TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (a j)) =
          TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun x => fr (sub (j + 1)) x - fr (sub j) x)) := by
        dsimp only [TINT_DEF_00034_lpNorm]; congr 2; funext x
        change TINT_DEF_00034_nnPow (extAbs (.finite (a j x))) p hp0 =
          TINT_DEF_00034_nnPow (extAbs (.finite (fr (sub (j + 1)) x - fr (sub j) x))) p hp0
        simp only [extAbs_fin, a, abs_abs]
      rw [heq_n]; exact hstep_norm j
    let gK : ℕ → X → ℝ := fun K x => ∑ j ∈ Finset.range K, a j x
    let g : X → TINT_DEF_00015_NNExtReal := nnSeqSup (fun K x => ofReal (gK K x))
    have hgK_m : ∀ K, TINT_DEF_00023_NNMeasurable M (fun x => ofReal (gK K x)) := fun K =>
      nnMeasurable_congr (nnMeasurable_extAbs (lpNorm_finset_sum_le μ (.fin p hp) a ha_inLp K).1.1)
        fun x => by
          change extAbs (.finite (gK K x)) = ofReal (gK K x)
          rw [extAbs_fin, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have hgK_mono : ∀ K x, ofReal (gK K x) ≤ ofReal (gK (K + 1) x) := fun K x =>
      ofReal_mono (by dsimp only [gK]; rw [Finset.sum_range_succ]; linarith [abs_nonneg (fr (sub (K + 1)) x - fr (sub K) x)])
    have hgK_pow_m : ∀ K, TINT_DEF_00023_NNMeasurable M
        (fun x => TINT_DEF_00034_nnPow (ofReal (gK K x)) p hp0) :=
      fun K => nnMeasurable_nnPow (hgK_m K) hp0
    have hgK_pow_mono : ∀ K x,
        TINT_DEF_00034_nnPow (ofReal (gK K x)) p hp0 ≤
          TINT_DEF_00034_nnPow (ofReal (gK (K + 1) x)) p hp0 :=
      fun K x => nnPow_mono hp0 (hgK_mono K x)
    have hgK_int_le1 : ∀ K,
        TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (ofReal (gK K x)) p hp0) ≤ 1 := by
      intro K
      have hmink := lpNorm_finset_sum_le μ (.fin p hp) a ha_inLp K
      have hnorm_lt1 : (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (gK K))).toReal ≤ 1 := by
        calc (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (gK K))).toReal
            ≤ ∑ j ∈ Finset.range K, (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (a j))).toReal := hmink.2
          _ ≤ ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) :=
              Finset.sum_le_sum fun j _ => le_of_lt (ha_norm j)
          _ = 1 - (1 / 2 : ℝ) ^ K := geom_half_sum_lt_one K
          _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K by positivity]
      obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hmink.1.2
      rw [hreq] at hnorm_lt1
      have hr1 : r ≤ 1 := hnorm_lt1
      have heq_I : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (ofReal (gK K x)) p hp0) =
          TINT_DEF_00034_nnPow (.finite r hr0) p hp0 := by
        have h1 := congrArg (fun u => TINT_DEF_00034_nnPow u p hp0) hreq
        dsimp only [TINT_DEF_00034_lpNorm] at h1
        rw [nnPow_inv_cancel _ hp0] at h1
        rw [← h1]; congr 1; funext x
        rw [ofRealFun, extAbs_fin, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      rw [heq_I, ← nnPow_one hp0]
      exact nnPow_mono hp0 hr1
    have hsup_pow : nnSeqSup (fun K x => TINT_DEF_00034_nnPow (ofReal (gK K x)) p hp0) =
        fun x => TINT_DEF_00034_nnPow (g x) p hp0 := by
      funext x
      apply le_antisymm
      · refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
        exact nnPow_mono hp0 (le_nnSup ⟨K, rfl⟩)
      · by_cases hfin : g x < posInf
        · obtain ⟨s, hs0, hseq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
          rw [hseq]
          have hcont := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.1 p hp0) s (Set.mem_Ici.mpr hs0)
          rw [Metric.continuousWithinAt_iff] at hcont
          by_contra hnot
          have hlt := lt_of_not_ge hnot
          obtain ⟨t, ht0, hteq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt trivial)
          rw [hteq] at hlt
          have hε : 0 < TINT_LEM_00011_rpow s p - t := sub_pos.mpr hlt
          obtain ⟨δ, hδ, hδspec⟩ := hcont _ hε
          have hsub_lt_s : ∃ K, s - δ < gK K x := by
            by_cases h1 : s = 0
            · exact ⟨0, by dsimp only [gK]; simp [h1]; linarith⟩
            · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h1)
              have hlt' : ofReal (max (s - δ) 0) < g x := by
                rw [hseq, ofReal_of_nonneg (le_max_right _ _)]
                show max (s - δ) 0 < s
                exact max_lt (by linarith) hs_pos
              obtain ⟨_, ⟨K, rfl⟩, hKgt⟩ := exists_lt_of_lt_nnSup hlt'
              dsimp only at hKgt
              rw [ofReal_of_nonneg (le_max_right _ _),
                ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hKgt
              exact ⟨K, lt_of_le_of_lt (le_max_left _ _) hKgt⟩
          obtain ⟨K, hK⟩ := hsub_lt_s
          have hgK_le_s : gK K x ≤ s := by
            have h1 : ofReal (gK K x) ≤ .finite s hs0 := by rw [← hseq]; exact le_nnSup ⟨K, rfl⟩
            rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
            exact h1
          have hdist : dist (gK K x) s < δ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
          have hd := hδspec (Set.mem_Ici.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hdist
          rw [Real.dist_eq, abs_lt] at hd
          have hle_t : TINT_DEF_00034_nnPow (ofReal (gK K x)) p hp0 ≤ .finite t ht0 := by
            rw [← hteq]; exact le_nnSup ⟨K, rfl⟩
          rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hle_t
          have : TINT_LEM_00011_rpow (gK K x) p ≤ t := hle_t
          linarith
        · have hginf : g x = posInf := by
            cases h : g x with | posInf => rfl | finite _ _ => exfalso; exact hfin (by rw [h]; trivial)
          rw [hginf]
          have hnot_fin : ∀ (t : ℝ) (ht0 : 0 ≤ t),
              nnSeqSup (fun K x => TINT_DEF_00034_nnPow (ofReal (gK K x)) p hp0) x ≠ .finite t ht0 := by
            intro t ht0 heq
            let B := TINT_LEM_00011_rpow t (1 / p)
            have hB0 : 0 ≤ B := rpow_nonneg t (1 / p)
            have hlt_inf : ofReal B < g x := by rw [hginf, ofReal_of_nonneg hB0]; trivial
            obtain ⟨_, ⟨K, rfl⟩, hKgt⟩ := exists_lt_of_lt_nnSup hlt_inf
            dsimp only at hKgt
            rw [ofReal_of_nonneg hB0, ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hKgt
            have hpow_gt : t < TINT_LEM_00011_rpow (gK K x) p := by
              have h1 := TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 p hp0
                (Set.mem_Ici.mpr hB0) (Set.mem_Ici.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hKgt
              dsimp only at h1
              rwa [TINT_LEM_00011_rpow_properties.2.2.2.2.1 t (1 / p) p ht0 (by positivity) hp0,
                one_div_mul_cancel (ne_of_gt hp0), rpow_one_right ht0] at h1
            have hle_t : TINT_DEF_00034_nnPow (ofReal (gK K x)) p hp0 ≤ .finite t ht0 := by
              rw [← heq]; exact le_nnSup ⟨K, rfl⟩
            rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hle_t
            exact not_lt.mpr (show TINT_LEM_00011_rpow (gK K x) p ≤ t from hle_t) hpow_gt
          cases h : nnSeqSup (fun K x => TINT_DEF_00034_nnPow (ofReal (gK K x)) p hp0) x with
          | posInf => rfl
          | finite t ht0 => exfalso; exact hnot_fin t ht0 h
    have hmct := TINT_THM_00029_monotone_convergence μ
      (fun K x => TINT_DEF_00034_nnPow (ofReal (gK K x)) p hp0) hgK_pow_m hgK_pow_mono
    have hg_meas : TINT_DEF_00023_NNMeasurable M g :=
      (TINT_THM_00029_monotone_convergence μ (fun K x => ofReal (gK K x)) hgK_m hgK_mono).1
    have hgp_int_le1 : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (g x) p hp0) ≤ 1 := by
      rw [← hsup_pow, hmct.2]
      exact nnSup_le fun _ ⟨K, hK⟩ => hK ▸ hgK_int_le1 K
    have hg_inLp : TINT_DEF_00034_InLp μ (.fin p hp) (fun x => (g x).toExtReal) := by
      refine ⟨hg_meas, ?_⟩
      dsimp only [TINT_DEF_00034_lpNorm]
      rw [nnPow_lt_posInf_iff]
      have heq_abs : (fun x => TINT_DEF_00034_nnPow (extAbs (g x).toExtReal) p hp0) =
          fun x => TINT_DEF_00034_nnPow (g x) p hp0 := by
        funext x; congr 1
        cases g x with
        | posInf => rfl
        | finite r hr =>
          show extAbs (.finite r) = .finite r hr
          rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg r)]
          apply ext_finite; exact abs_of_nonneg hr
      rw [heq_abs]; exact lt_of_le_of_lt hgp_int_le1 trivial
    let E : Set X := { x : X | g x < posInf }
    have hEc_meas : Eᶜ ∈ M.sets := by
      have heq : Eᶜ = { x : X | extAbs (g x).toExtReal = posInf } := by
        ext x; simp only [Set.mem_compl_iff, E, Set.mem_setOf_eq]
        cases hgx : g x with
        | posInf =>
          show (¬ (posInf < posInf)) ↔ (extAbs .posInf = posInf)
          exact ⟨fun _ => rfl, fun _ h => lt_irrefl _ h⟩
        | finite r hr =>
          show (¬ (TINT_DEF_00015_NNExtReal.finite r hr < posInf)) ↔ (extAbs (.finite r) = posInf)
          rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg r)]
          exact ⟨fun h => False.elim (h trivial), fun h => by cases h⟩
      rw [heq]
      have h1 : { x : X | extAbs (g x).toExtReal = posInf } =
          ⋂ k : ℕ, { x : X | TINT_DEF_00015_ExtReal.finite (k : ℝ) < (extAbs (g x).toExtReal).toExtReal } := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter]
        cases he : extAbs (g x).toExtReal with
        | posInf => exact ⟨fun _ _ => trivial, fun _ => rfl⟩
        | finite r _ =>
          simp only [reduceCtorEq, false_iff, not_forall]
          obtain ⟨k, hk⟩ := exists_nat_gt r
          exact ⟨k, not_lt.mpr (le_of_lt hk)⟩
      rw [h1]; exact M.iInter_mem _ fun k => nnMeasurable_extAbs hg_meas (k : ℝ)
    have hE_meas : E ∈ M.sets := by simpa using M.compl_mem hEc_meas
    have hEc_zero : μ Eᶜ = 0 := by
      have h1 := (TINT_PRO_00037_finite_ae_and_realRep μ hg_inLp).1
      have heq : Eᶜ = { x : X | extAbs (g x).toExtReal = posInf } := by
        ext x; simp only [Set.mem_compl_iff, E, Set.mem_setOf_eq]
        cases hgx : g x with
        | posInf =>
          show (¬ (posInf < posInf)) ↔ (extAbs .posInf = posInf)
          exact ⟨fun _ => rfl, fun _ h => lt_irrefl _ h⟩
        | finite r hr =>
          show (¬ (TINT_DEF_00015_NNExtReal.finite r hr < posInf)) ↔ (extAbs (.finite r) = posInf)
          rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg r)]
          exact ⟨fun h => False.elim (h trivial), fun h => by cases h⟩
      rwa [heq]
    -- En `E`, la serie `∑ (fr(sub(j+1)) - fr(sub j))` converge absolutamente
    have hsumm : ∀ x ∈ E, Summable (fun j => a j x) := fun x hx => by
      obtain ⟨s, hs0, hseq⟩ := (lt_posInf_iff_exists_finite _).mp hx
      refine summable_of_sum_range_le (fun _ => abs_nonneg _) (c := s) fun K => ?_
      have hle : ofReal (gK K x) ≤ .finite s hs0 := by rw [← hseq]; exact le_nnSup ⟨K, rfl⟩
      rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hle
      exact hle
    have hpt_conv_E : ∀ x ∈ E, ∃ L : ℝ, Tendsto (fun j => fr (sub j) x) atTop (nhds L) := fun x hx => by
      have hsum_d : Summable (fun j => fr (sub (j + 1)) x - fr (sub j) x) :=
        Summable.of_norm (hsumm x hx)
      refine ⟨fr (sub 0) x + ∑' j, (fr (sub (j + 1)) x - fr (sub j) x), ?_⟩
      have htel : ∀ K, fr (sub 0) x + ∑ j ∈ Finset.range K, (fr (sub (j + 1)) x - fr (sub j) x) =
          fr (sub K) x := fun K => by
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ]; linarith
      have ht := (tendsto_const_nhds (x := fr (sub 0) x)).add hsum_d.hasSum.tendsto_sum_nat
      simpa only [htel] using ht
    let f : X → ℝ := fun x => if hx : x ∈ E then (hpt_conv_E x hx).choose else 0
    have hf_lim_E : ∀ x ∈ E, Tendsto (fun j => fr (sub j) x) atTop (nhds (f x)) := fun x hx => by
      dsimp only [f]; rw [dif_pos hx]; exact (hpt_conv_E x hx).choose_spec
    have hf_lim_all : ∀ x : X, Tendsto (fun j => fr (sub j) x * TINT_DEF_00024_indicator E x) atTop (nhds (f x)) := by
      intro x
      by_cases hx : x ∈ E
      · have heq : (fun j => fr (sub j) x * TINT_DEF_00024_indicator E x) = fun j => fr (sub j) x := by
          funext _; simp [TINT_DEF_00024_indicator, hx]
        rw [heq]; exact hf_lim_E x hx
      · have heq : (fun j => fr (sub j) x * TINT_DEF_00024_indicator E x) = fun _ => 0 := by
          funext _; simp [TINT_DEF_00024_indicator, hx]
        have hfx : f x = 0 := by dsimp only [f]; rw [dif_neg hx]
        rw [heq, hfx]; exact tendsto_const_nhds
    have hf_meas : TINT_DEF_00023_RealMeasurable M f :=
      realMeasurable_of_tendsto (fun j x => fr (sub j) x * TINT_DEF_00024_indicator E x) f
        (fun j => realMeasurable_mul (hfr_m (sub j)) (realMeasurable_indicator hE_meas))
        hf_lim_all
    -- Lema de Fatou: para todo `ε > 0`, `∃ N0, ∀ k ≥ N0, ‖fr k - f‖_p ≤ ε`
    have hnorm_bound : ∀ ε > 0, ∃ N0 : ℕ, ∀ k ≥ N0,
        TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun x => fr k x - f x)) ≤ ofReal ε := by
      intro ε hε
      obtain ⟨N0, hN0⟩ := hcauchy ε hε
      refine ⟨N0, fun k hk => ?_⟩
      let hseq : ℕ → X → TINT_DEF_00015_NNExtReal := fun j x =>
        TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fr k y - fr (sub j) y) x)) p hp0 *
          TINT_DEF_00024_nnIndicator E x
      have hhseq_m : ∀ j, TINT_DEF_00023_NNMeasurable M (hseq j) := fun j =>
        nnMeasurable_mul (nnMeasurable_extAbs_pow (realMeasurable_sub (hfr_m k) (hfr_m (sub j))) hp0)
          (nnMeasurable_nnIndicator hE_meas)
      have hfatou := TINT_THM_00030_fatou μ hseq hhseq_m
      have hlim_eq : ∀ x ∈ E,
          nnLimInf (fun j => hseq j x) =
            TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fr k y - f y) x)) p hp0 := fun x hx => by
        have ht : Tendsto (fun j => TINT_LEM_00011_rpow |fr k x - fr (sub j) x| p) atTop
            (nhds (TINT_LEM_00011_rpow |fr k x - f x| p)) := by
          have hc := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.1 p hp0).continuousWithinAt
            (Set.mem_Ici.mpr (abs_nonneg (fr k x - f x)))
          exact hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((tendsto_const_nhds.sub (hf_lim_E x hx)).abs)
            (Eventually.of_forall fun _ => Set.mem_Ici.mpr (abs_nonneg _)))
        have hval : ∀ j, hseq j x = ofReal (TINT_LEM_00011_rpow |fr k x - fr (sub j) x| p) := fun j => by
          dsimp only [hseq, ofRealFun, TINT_DEF_00024_nnIndicator]
          rw [if_pos hx, mul_one, extAbs_fin, ofReal_of_nonneg (abs_nonneg _),
            ofReal_of_nonneg (rpow_nonneg _ _)]; rfl
        have hgoal_eq : TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fr k y - f y) x)) p hp0 =
            ofReal (TINT_LEM_00011_rpow |fr k x - f x| p) := by
          dsimp only [ofRealFun]
          rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg _ _)]; rfl
        rw [hgoal_eq]
        simp_rw [hval]
        apply le_antisymm
        · by_contra hnot
          have hgt := lt_of_not_ge hnot
          have ht_pos := lt_of_le_of_lt (zero_le _) hgt
          obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite
            (nnLimInf fun j => ofReal (TINT_LEM_00011_rpow |fr k x - fr (sub j) x| p))).mp (by
            cases h : nnLimInf (fun j => ofReal (TINT_LEM_00011_rpow |fr k x - fr (sub j) x| p)) with
            | posInf =>
              have hM := (Metric.tendsto_atTop.mp ht) 1 zero_lt_one
              obtain ⟨J, hJ⟩ := hM
              have hle_b : nnLimInf (fun j => ofReal (TINT_LEM_00011_rpow |fr k x - fr (sub j) x| p)) ≤
                  ofReal (TINT_LEM_00011_rpow |fr k x - f x| p + 1) := by
                refine nnSup_le ?_; rintro _ ⟨m, rfl⟩
                let j := max m J
                have hmj : m + (j - m) = j := by omega
                refine le_trans (nnInf_le ⟨j - m, rfl⟩) ?_
                have hd := hJ j (le_max_right _ _)
                rw [Real.dist_eq, abs_lt] at hd
                dsimp only; rw [hmj]; exact ofReal_mono (by linarith)
              rw [h] at hle_b
              rw [ofReal_of_nonneg (by linarith [rpow_nonneg |fr k x - f x| p])] at hle_b
              exact False.elim hle_b
            | finite _ _ => trivial)
          rw [hreq, ofReal_of_nonneg (rpow_nonneg _ _)] at hgt
          have hε' : 0 < r - TINT_LEM_00011_rpow |fr k x - f x| p := sub_pos.mpr hgt
          obtain ⟨J2, hJ2⟩ := (Metric.tendsto_atTop.mp ht) ((r - TINT_LEM_00011_rpow |fr k x - f x| p) / 2) (by linarith)
          have hle_lim : nnLimInf (fun j => ofReal (TINT_LEM_00011_rpow |fr k x - fr (sub j) x| p)) ≤
              ofReal (TINT_LEM_00011_rpow |fr k x - f x| p + (r - TINT_LEM_00011_rpow |fr k x - f x| p) / 2) := by
            refine nnSup_le ?_; rintro _ ⟨m, rfl⟩
            let j := max m J2
            have hmj : m + (j - m) = j := by omega
            refine le_trans (nnInf_le ⟨j - m, rfl⟩) ?_
            have hd := hJ2 j (le_max_right _ _)
            rw [Real.dist_eq, abs_lt] at hd
            dsimp only; rw [hmj]; exact ofReal_mono (by linarith)
          rw [hreq, ofReal_of_nonneg (by linarith [rpow_nonneg |fr k x - f x| p])] at hle_lim
          have : r ≤ TINT_LEM_00011_rpow |fr k x - f x| p + (r - TINT_LEM_00011_rpow |fr k x - f x| p) / 2 := hle_lim
          linarith
        · by_contra hnot
          have hlt := lt_of_not_ge hnot
          rw [ofReal_of_nonneg (rpow_nonneg _ _)] at hlt
          obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt trivial)
          rw [hreq] at hlt
          let ε' : ℝ := TINT_LEM_00011_rpow |fr k x - f x| p - r
          have hε' : 0 < ε' := sub_pos.mpr hlt
          obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp ht) (ε' / 2) (by linarith)
          have hle_inf : ofReal (r + ε' / 2) ≤
              TINT_PRO_00023_nnInf (Set.range fun i => ofReal (TINT_LEM_00011_rpow |fr k x - fr (sub (J + i)) x| p)) := by
            refine le_nnInf ?_; rintro _ ⟨i, rfl⟩
            have hd := hJ (J + i) (by omega)
            rw [Real.dist_eq, abs_lt] at hd
            exact ofReal_mono (by dsimp only [ε'] at hd ⊢; linarith)
          have hle_lim : ofReal (r + ε' / 2) ≤
              nnLimInf (fun j => ofReal (TINT_LEM_00011_rpow |fr k x - fr (sub j) x| p)) :=
            le_trans hle_inf (le_nnSup ⟨J, rfl⟩)
          rw [hreq, ofReal_of_nonneg (by linarith)] at hle_lim
          have : r + ε' / 2 ≤ r := hle_lim
          linarith
      have hterm_le : ∀ j, sub j ≥ N0 →
          TINT_DEF_00026_nnIntegral μ (hseq j) ≤ ofReal (TINT_LEM_00011_rpow ε p) := fun j hj => by
        have hle1 : TINT_DEF_00026_nnIntegral μ (hseq j) ≤
            TINT_DEF_00026_nnIntegral μ
              (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fr k y - fr (sub j) y) x)) p hp0) :=
          (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => by
            dsimp only [hseq, TINT_DEF_00024_nnIndicator]; split_ifs <;> simp
        have hlt_eps := hN0 k hk (sub j) hj
        have hd := lpDiffR_inLp μ (.fin p hp) (hfr_inLp k) (hfr_inLp (sub j))
        obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hd.2
        rw [hreq] at hlt_eps
        have hr_le : r ≤ ε := le_of_lt hlt_eps
        have heq_I : TINT_DEF_00026_nnIntegral μ
            (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fr k y - fr (sub j) y) x)) p hp0) =
            TINT_DEF_00034_nnPow (.finite r hr0) p hp0 := by
          have h1 := congrArg (fun u => TINT_DEF_00034_nnPow u p hp0) hreq
          dsimp only [TINT_DEF_00034_lpNorm] at h1
          rw [nnPow_nnPow, nnPow_congr_exp _ _ zero_lt_one (one_div_mul_cancel (ne_of_gt hp0)),
            nnPow_one_right] at h1
          exact h1
        rw [heq_I] at hle1
        rw [ofReal_of_nonneg (rpow_nonneg ε p)]
        exact le_trans hle1 (nnPow_mono hp0 (show TINT_DEF_00015_NNExtReal.finite r hr0 ≤ .finite ε (le_of_lt hε) from hr_le))
      have hliminf_le : nnLimInf (fun j => TINT_DEF_00026_nnIntegral μ (hseq j)) ≤
          ofReal (TINT_LEM_00011_rpow ε p) := by
        refine nnSup_le ?_; rintro _ ⟨m, rfl⟩
        let j := max m N0
        have hmj : m + (j - m) = j := by omega
        have hsub_ge : N0 ≤ sub j := le_trans (le_max_right _ _) (hsub_mono.id_le j)
        refine le_trans (nnInf_le ⟨j - m, rfl⟩) ?_
        dsimp only; rw [hmj]; exact hterm_le j hsub_ge
      have hint_eq : TINT_DEF_00026_nnIntegral μ
          (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fr k y - f y) x)) p hp0) =
          TINT_DEF_00026_nnIntegral μ (fun x => nnLimInf (fun j => hseq j x)) :=
        (TINT_PRO_00032_ae_invariance μ).2 ⟨Eᶜ, hEc_meas, hEc_zero, fun x hx => (hlim_eq x (by simpa using hx)).symm⟩
      dsimp only [TINT_DEF_00034_lpNorm]
      calc TINT_DEF_00034_nnPow
              (TINT_DEF_00026_nnIntegral μ
                (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fr k y - f y) x)) p hp0))
              (1 / p) (by positivity)
          ≤ TINT_DEF_00034_nnPow (ofReal (TINT_LEM_00011_rpow ε p)) (1 / p) (by positivity) := by
            refine nnPow_mono (by positivity) ?_
            rw [hint_eq]; exact le_trans hfatou.2 hliminf_le
        _ = ofReal ε := by
            rw [ofReal_of_nonneg (rpow_nonneg ε p), ofReal_of_nonneg (le_of_lt hε)]
            apply ext_finite
            show TINT_LEM_00011_rpow (TINT_LEM_00011_rpow ε p) (1 / p) = ε
            rw [TINT_LEM_00011_rpow_properties.2.2.2.2.1 ε p (1 / p) (le_of_lt hε) hp0 (by positivity),
              mul_one_div_cancel (ne_of_gt hp0), rpow_one_right (le_of_lt hε)]
    have hf_inLp : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun f) := by
      obtain ⟨N0, hN0⟩ := hnorm_bound 1 zero_lt_one
      have hdiff_inLp : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun (fun x => f x - fr N0 x)) := by
        have h1 := ((TINT_THM_00042_lpReal_vector_seminorm μ (.fin p hp)).2.2 (-1) (fun x => fr N0 x - f x)
          ⟨realMeasurable_sub (hfr_m N0) hf_meas, lt_of_le_of_lt (hN0 N0 le_rfl)
            (by rw [ofReal_of_nonneg zero_le_one]; trivial)⟩).1
        have heq : (fun x => (-1) * (fr N0 x - f x)) = fun x => f x - fr N0 x := by funext x; ring
        rwa [heq] at h1
      have hsum := ((TINT_THM_00042_lpReal_vector_seminorm μ (.fin p hp)).2.1 (fr N0)
        (fun x => f x - fr N0 x) (hfr_inLp N0) hdiff_inLp).1
      have heq : (fun x => fr N0 x + (f x - fr N0 x)) = f := by funext x; ring
      rwa [heq] at hsum
    have hconv_norm : Tendsto (fun k => (TINT_DEF_00034_lpNorm μ (.fin p hp)
        (ofRealFun (fun x => fr k x - f x))).toReal) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N0, hN0⟩ := hnorm_bound (ε / 2) (by linarith)
      refine ⟨N0, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _)]
      have hfin_eps : ofReal (ε / 2) < posInf := by rw [ofReal_of_nonneg (by linarith)]; trivial
      have hle := toReal_le_toReal hfin_eps (hN0 k hk)
      rw [toReal_ofReal_of_nonneg (by linarith)] at hle
      linarith
    -- Dominante no negativa `H := |fr(sub 0)| + g ∈ ℒ^p(μ)`
    let H : X → TINT_DEF_00015_NNExtReal := fun x => ofReal |fr (sub 0) x| + g x
    have hH_m : TINT_DEF_00023_NNMeasurable M H :=
      nnMeasurable_add (nnMeasurable_congr (nnMeasurable_extAbs (hfr_m (sub 0))) fun x => extAbs_fin _) hg_meas
    have hH_inLp : TINT_DEF_00034_InLp μ (.fin p hp) (fun x => (H x).toExtReal) := by
      have hf0_abs : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun (fun x => |fr (sub 0) x|)) := by
        refine ⟨nnMeasurable_extAbs (hfr_m (sub 0)), ?_⟩
        have heq_n : TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun x => |fr (sub 0) x|)) =
            TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fr (sub 0))) := by
          dsimp only [TINT_DEF_00034_lpNorm]; congr 2; funext x; simp only [ofRealFun, extAbs_fin, abs_abs]
        rw [heq_n]; exact (hfr_inLp (sub 0)).2
      have hmink := (TINT_THM_00042_minkowski μ (.fin p hp) hf0_abs hg_inLp).1
      have hae_eq : TINT_DEF_00027_AlmostEverywhere μ
          (fun x => (H x).toExtReal = TINT_THM_00042_lpAdd (ofRealFun (fun y => |fr (sub 0) y|))
            (fun y => (g y).toExtReal) x) :=
        ⟨Eᶜ, hEc_meas, hEc_zero, fun x hx => by
          have hxE : x ∈ E := by simpa using hx
          obtain ⟨s, hs0, hseq⟩ := (lt_posInf_iff_exists_finite _).mp hxE
          dsimp only [H, TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep, extToReal]
          rw [hseq, ofReal_of_nonneg (abs_nonneg _), finite_add_finite]; rfl⟩
      refine ⟨hH_m, ?_⟩
      rw [(TINT_PRO_00037_homog_ae_zero μ (.fin p hp)).1 _ _ hH_m hmink.1 hae_eq]
      exact hmink.2
    have hH_dom : TINT_DEF_00027_AlmostEverywhere μ (fun x => ∀ j, extAbs (fseq (sub j) x) ≤ H x) := by
      have hN_all_m : (⋃ j : ℕ, { x : X | extAbs (fseq (sub j) x) = posInf }) ∈ M.sets := by
        refine M.iUnion_mem _ fun j => ?_
        have h1 : { x : X | extAbs (fseq (sub j) x) = posInf } =
            ⋂ k : ℕ, { x : X | TINT_DEF_00015_ExtReal.finite (k : ℝ) < (extAbs (fseq (sub j) x)).toExtReal } := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter]
          cases extAbs (fseq (sub j) x) with
          | posInf => exact ⟨fun _ _ => trivial, fun _ => rfl⟩
          | finite r _ =>
            simp only [reduceCtorEq, false_iff, not_forall]
            obtain ⟨k, hk⟩ := exists_nat_gt r; exact ⟨k, not_lt.mpr (le_of_lt hk)⟩
        rw [h1]; exact M.iInter_mem _ fun k => nnMeasurable_extAbs (hmem (sub j)).1 (k : ℝ)
      have hN_all_0 : μ (⋃ j : ℕ, { x : X | extAbs (fseq (sub j) x) = posInf }) = 0 := by
        have hsub' := TINT_PRO_00026_countable_subadditivity μ
          (fun j => { x : X | extAbs (fseq (sub j) x) = posInf })
          (fun j => by
            have h1 : { x : X | extAbs (fseq (sub j) x) = posInf } =
                ⋂ k : ℕ, { x : X | TINT_DEF_00015_ExtReal.finite (k : ℝ) < (extAbs (fseq (sub j) x)).toExtReal } := by
              ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter]
              cases extAbs (fseq (sub j) x) with
              | posInf => exact ⟨fun _ _ => trivial, fun _ => rfl⟩
              | finite r _ =>
                simp only [reduceCtorEq, false_iff, not_forall]
                obtain ⟨k, hk⟩ := exists_nat_gt r; exact ⟨k, not_lt.mpr (le_of_lt hk)⟩
            rw [h1]; exact M.iInter_mem _ fun k => nnMeasurable_extAbs (hmem (sub j)).1 (k : ℝ))
        have hser : TINT_DEF_00016_extSeries (fun j => μ { x : X | extAbs (fseq (sub j) x) = posInf }) = 0 := by
          simp_rw [fun j => (TINT_PRO_00037_finite_ae_and_realRep μ (hmem (sub j))).1]
          exact TINT_DEF_00016_extSeries_zero
        exact le_antisymm (hser ▸ hsub') (zero_le _)
      refine ⟨⋃ j : ℕ, { x : X | extAbs (fseq (sub j) x) = posInf }, hN_all_m, hN_all_0, fun x hx j => ?_⟩
      have hnot_inf : extAbs (fseq (sub j) x) ≠ posInf := fun h => hx (Set.mem_iUnion.mpr ⟨j, h⟩)
      have heq_f : fseq (sub j) x = .finite (fr (sub j) x) := by
        cases hfx : fseq (sub j) x with
        | negInf => exfalso; exact hnot_inf (by simp [hfx, extAbs])
        | posInf => exfalso; exact hnot_inf (by simp [hfx, extAbs])
        | finite r => dsimp only [fr, TINT_PRO_00037_realRep, extToReal]; rw [hfx]
      rw [heq_f, extAbs_fin]
      have htel : |fr (sub j) x| ≤ |fr (sub 0) x| + gK j x := by
        have hsum_eq : ∀ n : ℕ, fr (sub n) x = fr (sub 0) x + ∑ r ∈ Finset.range n, (fr (sub (r + 1)) x - fr (sub r) x) := fun n => by
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ]; linarith
        calc |fr (sub j) x|
            = |fr (sub 0) x + ∑ r ∈ Finset.range j, (fr (sub (r + 1)) x - fr (sub r) x)| := by rw [← hsum_eq j]
          _ ≤ |fr (sub 0) x| + |∑ r ∈ Finset.range j, (fr (sub (r + 1)) x - fr (sub r) x)| := abs_add_le _ _
          _ ≤ |fr (sub 0) x| + ∑ r ∈ Finset.range j, |fr (sub (r + 1)) x - fr (sub r) x| :=
              add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
      calc ofReal |fr (sub j) x|
          ≤ ofReal (|fr (sub 0) x| + gK j x) := ofReal_mono htel
        _ = ofReal |fr (sub 0) x| + ofReal (gK j x) := by
            rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
              ofReal_of_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
              finite_add_finite]
        _ ≤ ofReal |fr (sub 0) x| + g x := nn_add_le_add le_rfl (le_nnSup ⟨j, rfl⟩)
    exact ⟨f, hf_inLp, hconv_norm, sub, hsub_mono, ⟨Eᶜ, hEc_meas, hEc_zero, fun x hx => hf_lim_E x (by simpa using hx)⟩,
      H, hH_m, hH_inLp, hH_dom⟩

/-- `TINT-THM-00043` (Parte 2a — Teorema de Riesz–Fischer):
`L^p(X, ℳ, μ)` es un espacio de Banach real para todo `p ∈ [1, ∞]`. -/
theorem TINT_THM_00043_riesz_fischer_banach {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    TINT_DEF_00035_IsBanachSpace (TINT_PRO_00038_lpQuot_normedSpace μ e) := by
  intro F hcauchy
  let fseq : ℕ → X → TINT_DEF_00015_ExtReal := fun k => (Quotient.out (F k)).1
  have hmem : ∀ k, TINT_DEF_00034_InLp μ e (fseq k) := fun k => (Quotient.out (F k)).2
  have hcauchy_f : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ m ≥ N,
      (TINT_DEF_00034_lpNorm μ e
        (ofRealFun (fun x => TINT_PRO_00037_realRep (fseq k) x -
          TINT_PRO_00037_realRep (fseq m) x))).toReal < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun k hk m hm => ?_⟩
    have h1 := hN k hk m hm
    have heq_sub : (TINT_PRO_00038_lpQuot_normedSpace μ e).norm
        ((TINT_PRO_00038_lpQuot_normedSpace μ e).add (F k)
          ((TINT_PRO_00038_lpQuot_normedSpace μ e).neg (F m))) =
        (TINT_DEF_00034_lpNorm μ e
          (ofRealFun (fun x => TINT_PRO_00037_realRep (fseq k) x -
            TINT_PRO_00037_realRep (fseq m) x))).toReal := by
      have hFk : F k = Quotient.mk (lpSetoid μ e) (Quotient.out (F k)) := (Quotient.out_eq (F k)).symm
      have hFm : F m = Quotient.mk (lpSetoid μ e) (Quotient.out (F m)) := (Quotient.out_eq (F m)).symm
      rw [hFk, hFm]
      dsimp only [TINT_PRO_00038_lpQuot_normedSpace, TINT_PRO_00038_lpQuot_norm,
        TINT_PRO_00038_lpQuot_add, TINT_PRO_00038_lpQuot_neg, TINT_PRO_00038_lpQuot_smul]
      rw [Quotient.lift_mk, Quotient.lift₂_mk, Quotient.lift_mk]
      congr 2; funext x; dsimp only [TINT_THM_00042_lpAdd, ofRealFun, TINT_PRO_00037_realRep, extToReal]
      congr 1; ring
    rw [← heq_sub]; exact h1
  obtain ⟨f, hf_inLp, hconv, _⟩ := TINT_THM_00043_riesz_fischer_pre μ e fseq hmem hcauchy_f
  refine ⟨Quotient.mk (lpSetoid μ e) ⟨ofRealFun f, hf_inLp⟩, ?_⟩
  unfold TINT_DEF_00035_TendstoNorm
  have heq_seq : (fun k => (TINT_PRO_00038_lpQuot_normedSpace μ e).norm
      ((TINT_PRO_00038_lpQuot_normedSpace μ e).add (F k)
        ((TINT_PRO_00038_lpQuot_normedSpace μ e).neg (Quotient.mk (lpSetoid μ e) ⟨ofRealFun f, hf_inLp⟩)))) =
      fun k => (TINT_DEF_00034_lpNorm μ e
        (ofRealFun (fun x => TINT_PRO_00037_realRep (fseq k) x - f x))).toReal := by
    funext k
    have hFk : F k = Quotient.mk (lpSetoid μ e) (Quotient.out (F k)) := (Quotient.out_eq (F k)).symm
    rw [hFk]
    dsimp only [TINT_PRO_00038_lpQuot_normedSpace, TINT_PRO_00038_lpQuot_norm,
      TINT_PRO_00038_lpQuot_add, TINT_PRO_00038_lpQuot_neg, TINT_PRO_00038_lpQuot_smul]
    rw [Quotient.lift_mk, Quotient.lift₂_mk, Quotient.lift_mk]
    congr 2; funext x; dsimp only [TINT_THM_00042_lpAdd, ofRealFun, TINT_PRO_00037_realRep, extToReal]
    congr 1; ring
  rwa [heq_seq]

/-- `TINT-THM-00043` (Parte 2b): `L²(X, ℳ, μ)` es un espacio de Hilbert real. -/
theorem TINT_THM_00043_l2_hilbert {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    TINT_DEF_00035_IsHilbertSpace (TINT_PRO_00038_l2Quot_innerProductSpace μ) := by
  have hbanach := TINT_THM_00043_riesz_fischer_banach μ (.fin 2 (by norm_num))
  have hnorm_eq : ∀ U, innerInducedNorm (TINT_PRO_00038_l2Quot_innerProductSpace μ) U =
      TINT_PRO_00038_lpQuot_norm μ (.fin 2 (by norm_num)) U :=
    fun U => (TINT_PRO_00038_l2Quot_norm_and_cs μ U U).1
  intro u hu
  have hu' : TINT_DEF_00035_IsCauchy (TINT_PRO_00038_lpQuot_normedSpace μ (.fin 2 (by norm_num))) u := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun k hk m hm => by
      have h := hN k hk m hm
      change innerInducedNorm (TINT_PRO_00038_l2Quot_innerProductSpace μ) _ < ε at h
      rwa [hnorm_eq] at h⟩
  obtain ⟨v, hv⟩ := hbanach u hu'
  refine ⟨v, ?_⟩
  unfold TINT_DEF_00035_TendstoNorm at hv ⊢
  have heq : (fun k => (innerToNormedSpace (TINT_PRO_00038_l2Quot_innerProductSpace μ)).norm
      ((innerToNormedSpace (TINT_PRO_00038_l2Quot_innerProductSpace μ)).add (u k)
        ((innerToNormedSpace (TINT_PRO_00038_l2Quot_innerProductSpace μ)).neg v))) =
      fun k => (TINT_PRO_00038_lpQuot_normedSpace μ (.fin 2 (by norm_num))).norm
        ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 2 (by norm_num))).add (u k)
          ((TINT_PRO_00038_lpQuot_normedSpace μ (.fin 2 (by norm_num))).neg v)) := by
    funext k
    exact hnorm_eq _
  rwa [heq]

/-! ### `TINT-COR-00014` (§8.3.2): Resolución definitiva de la Crisis II del Capítulo 4 -/

private lemma Icc01_mem_lebesgue1D :
    Set.Icc (0 : ℝ) 1 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
  borelR_subset_lebesgue1D (by
    have hco : (Set.Icc (0 : ℝ) 1)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)

/-- Medida de Lebesgue `λ₁` restringida al intervalo cerrado `[0, 1]`. -/
noncomputable def lebesgueIcc01 : TINT_DEF_00020_Measure TINT_DEF_00022_lebesgueSigma1D :=
  restrictedLebesgue1D (Set.Icc 0 1) Icc01_mem_lebesgue1D

private lemma simpleIntegral_lebesgueIcc01_eq
    (s : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D) :
    TINT_DEF_00025_simpleIntegral lebesgueIcc01 s =
      TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D
        (s.restrict Icc01_mem_lebesgue1D) := by
  have h := TINT_PRO_00031_simpleIntegralOn_eq TINT_DEF_00022_lebesgueMeasure1D
    Icc01_mem_lebesgue1D s
  unfold TINT_DEF_00025_simpleIntegralOn at h
  rw [h]
  rfl

private lemma nnIntegral_lebesgueIcc01_eq (g : ℝ → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00026_nnIntegral lebesgueIcc01 g =
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) g := by
  apply le_antisymm
  · refine nnSup_le ?_; rintro _ ⟨s, hsle, rfl⟩
    rw [simpleIntegral_lebesgueIcc01_eq s]
    refine le_nnSup ⟨s.restrict Icc01_mem_lebesgue1D, fun x => ?_, rfl⟩
    have hval_r : (s.restrict Icc01_mem_lebesgue1D).toNNFun x =
        ofReal (s.toFun x * TINT_DEF_00024_indicator (Set.Icc 0 1) x) := by
      unfold TINT_DEF_00024_SimpleNNFun.toNNFun
      have hnn := (s.restrict Icc01_mem_lebesgue1D).nonneg x
      exact (ofReal_of_nonneg hnn).symm
    rw [hval_r]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
      have hle := hsle x
      unfold TINT_DEF_00024_SimpleNNFun.toNNFun at hle
      rwa [ofReal_of_nonneg (s.nonneg x)]
    · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
      rw [ofReal_of_nonneg le_rfl]; rfl
  · refine nnSup_le ?_; rintro _ ⟨s, hsle, rfl⟩
    have hrest_eq : (s.restrict Icc01_mem_lebesgue1D).toNNFun = s.toNNFun := by
      funext x
      have h1 : (s.restrict Icc01_mem_lebesgue1D).toNNFun x =
          ofReal (s.toFun x * TINT_DEF_00024_indicator (Set.Icc 0 1) x) := by
        unfold TINT_DEF_00024_SimpleNNFun.toNNFun
        have hnn := (s.restrict Icc01_mem_lebesgue1D).nonneg x
        exact (ofReal_of_nonneg hnn).symm
      have h2 : s.toNNFun x = ofReal (s.toFun x) := by
        unfold TINT_DEF_00024_SimpleNNFun.toNNFun
        rw [ofReal_of_nonneg (s.nonneg x)]
      rw [h1, h2]
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [TINT_DEF_00024_indicator, hx]
      · have hs0 : ofReal (s.toFun x) ≤ 0 := by
          have := hsle x
          simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero] at this
          rwa [h2] at this
        have hsx0 : s.toFun x = 0 := by
          rw [ofReal_of_nonneg (s.nonneg x)] at hs0
          exact le_antisymm hs0 (s.nonneg x)
        simp [TINT_DEF_00024_indicator, hx, hsx0]
    have hsi_eq : TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D s =
        TINT_DEF_00025_simpleIntegral lebesgueIcc01 (s.restrict Icc01_mem_lebesgue1D) := by
      rw [simpleIntegral_lebesgueIcc01_eq]
      have hsr_val : ∀ x, ((s.restrict Icc01_mem_lebesgue1D).restrict Icc01_mem_lebesgue1D).toFun x = s.toFun x := by
        intro x
        have hx_eq : (s.restrict Icc01_mem_lebesgue1D).toNNFun x = s.toNNFun x :=
          congrFun hrest_eq x
        unfold TINT_DEF_00024_SimpleNNFun.toNNFun at hx_eq
        have hval : (s.restrict Icc01_mem_lebesgue1D).toFun x = s.toFun x := by injection hx_eq
        change ((s.restrict Icc01_mem_lebesgue1D).toFun x * TINT_DEF_00024_indicator (Set.Icc 0 1) x) = s.toFun x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · simp [TINT_DEF_00024_indicator, hx, hval]
        · have : s.toFun x = 0 := by
            have h1 : (s.restrict Icc01_mem_lebesgue1D).toFun x = 0 := by
              change s.toFun x * TINT_DEF_00024_indicator (Set.Icc 0 1) x = 0
              simp [TINT_DEF_00024_indicator, hx]
            rw [← hval, h1]
          simp [TINT_DEF_00024_indicator, hx, this]
      symm
      refine TINT_PRO_00031_repr_independent TINT_DEF_00022_lebesgueMeasure1D
        ((s.restrict Icc01_mem_lebesgue1D).restrict Icc01_mem_lebesgue1D)
        s.canonicalValues id s.fiber
        (fun c hc => s.mem_canonicalValues_nonneg hc) (fun c _ => s.fiber_measurable c) fun x => ?_
      rw [hsr_val x]; exact s.canonical_repr x
    rw [hsi_eq]
    refine le_nnSup ⟨s.restrict Icc01_mem_lebesgue1D, fun x => ?_, rfl⟩
    rw [hrest_eq]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have := hsle x; simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one] at this; exact this
    · have h0 : s.toNNFun x = 0 := by
        have := hsle x; simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero] at this
        exact le_antisymm this (zero_le _)
      rw [h0]; exact zero_le _

/-- Helper: `(a)^2 = rpow |a| 2` en `NNExtReal`. -/
private lemma ofReal_sq_eq_nnPow2 (r : ℝ) :
    ofReal (r * r) = TINT_DEF_00034_nnPow (extAbs (.finite r)) 2 (by norm_num) := by
  rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (mul_self_nonneg _)]
  apply ext_finite
  show r * r = TINT_LEM_00011_rpow |r| 2
  have hnat2 := TINT_LEM_00011_rpow_properties.1 |r| 2 (abs_nonneg r) (by omega)
  norm_cast at hnat2
  rw [hnat2, sq_abs]; ring

/-- Helper: `(√I) = rpow I (1/2)` para `I ≥ 0`. -/
private lemma sqrt_eq_rpow_half {I : ℝ} (hI0 : 0 ≤ I) :
    Real.sqrt I = TINT_LEM_00011_rpow I (1 / 2) := by
  have hsq : (TINT_LEM_00011_rpow I (1 / 2)) ^ 2 = I := by
    have hnat2 := TINT_LEM_00011_rpow_properties.1 (TINT_LEM_00011_rpow I (1 / 2)) 2
      (rpow_nonneg I (1 / 2)) (by omega)
    norm_cast at hnat2
    rw [← hnat2, TINT_LEM_00011_rpow_properties.2.2.2.2.1 I (1 / 2) 2 hI0 (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, rpow_one_right hI0]
  conv_lhs => rw [← hsq]
  exact Real.sqrt_sq (rpow_nonneg I (1 / 2))

/-- Helper: para `f ∈ ℛ([0, 1])`, `f ∈ ℒ²([0, 1], λ₁)` y `‖f‖₂(L²) = ‖f‖₂(ℛ)`. -/
private lemma riemann_mem_l2_and_norm {f : ℝ → ℝ} (hf : f ∈ TINT_NOT_00002_RiemannSet zero_lt_one) :
    let fext : ℝ → TINT_DEF_00015_ExtReal := fun x =>
      ofRealFun (fun y => f y * TINT_DEF_00024_indicator (Set.Icc 0 1) y) x
    TINT_DEF_00034_InLp lebesgueIcc01 (.fin 2 (by norm_num)) fext ∧
    (TINT_DEF_00034_lpNorm lebesgueIcc01 (.fin 2 (by norm_num)) fext).toReal =
      TINT_DEF_00012_norm2 zero_lt_one f := by
  intro fext
  have hsq_r : (fun x => f x * f x) ∈ TINT_NOT_00002_RiemannSet zero_lt_one :=
    TINT_PRO_00010_mul hf hf
  have hrl_f := TINT_THM_00032_riemann_subset_lebesgue zero_lt_one hf
  have hrl_sq := TINT_THM_00032_riemann_subset_lebesgue zero_lt_one hsq_r
  have hnn : ∀ x : ℝ, 0 ≤ (f x * f x) * TINT_DEF_00024_indicator (Set.Icc 0 1) x := fun x =>
    mul_nonneg (mul_self_nonneg _) (indicator_nonneg _ x)
  have hpow_eq : (fun x => TINT_DEF_00034_nnPow (extAbs (fext x)) 2 (by norm_num)) =
      fun x => ofReal ((f x * f x) * TINT_DEF_00024_indicator (Set.Icc 0 1) x) := by
    funext x
    change TINT_DEF_00034_nnPow (extAbs (.finite (f x * TINT_DEF_00024_indicator (Set.Icc 0 1) x))) 2 (by norm_num) = _
    rw [← ofReal_sq_eq_nnPow2 (f x * TINT_DEF_00024_indicator (Set.Icc 0 1) x)]
    congr 1
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [TINT_DEF_00024_indicator, hx]
  have hint_eq : TINT_DEF_00026_nnIntegral lebesgueIcc01
      (fun x => TINT_DEF_00034_nnPow (extAbs (fext x)) 2 (by norm_num)) =
      TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun x => ofReal ((f x * f x) * TINT_DEF_00024_indicator (Set.Icc 0 1) x)) := by
    rw [nnIntegral_lebesgueIcc01_eq, hpow_eq]
    unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
    · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
      rw [ofReal_of_nonneg le_rfl]; rfl
  have hfin_sq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => ofReal ((f x * f x) * TINT_DEF_00024_indicator (Set.Icc 0 1) x)) < posInf := by
    have h1 := ((TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D _).mp hrl_sq.2.1).2
    have heq_a : (fun x => extAbs (ofRealFun (fun y => (f y * f y) * TINT_DEF_00024_indicator (Set.Icc 0 1) y) x)) =
        fun x => ofReal ((f x * f x) * TINT_DEF_00024_indicator (Set.Icc 0 1) x) := by
      funext x; rw [ofRealFun, extAbs_fin, abs_of_nonneg (hnn x)]
    rwa [heq_a] at h1
  have hval_sq : (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => ofReal ((f x * f x) * TINT_DEF_00024_indicator (Set.Icc 0 1) x))).toReal =
      TINT_DEF_00012_innerProd zero_lt_one f f := by
    have hval := hrl_sq.2.2
    have hl1_eq : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) (fun x => f x * f x) =
        (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => ofReal ((f x * f x) * TINT_DEF_00024_indicator (Set.Icc 0 1) x))).toReal := by
      unfold l1IntegralOnR TINT_DEF_00028_l1IntegralOn
      have hsub : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun (fun y => f y * f y) x)
          (extIndicator (Set.Icc 0 1) x)) =
          ofRealFun (fun x => (f x * f x) * TINT_DEF_00024_indicator (Set.Icc 0 1) x) := by
        funext x; unfold ofRealFun extIndicator TINT_DEF_00024_indicator
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;>
          simp [hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      rw [hsub, show TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D _ =
          l1IntegralR TINT_DEF_00022_lebesgueMeasure1D _ from rfl,
          l1IntegralR_of_nonneg TINT_DEF_00022_lebesgueMeasure1D hnn]
    rw [← hl1_eq]; exact hval
  have hmem : TINT_DEF_00034_InLp lebesgueIcc01 (.fin 2 (by norm_num)) fext := by
    refine ⟨hrl_f.1, ?_⟩
    dsimp only [TINT_DEF_00034_lpNorm]
    rw [nnPow_lt_posInf_iff, hint_eq]
    exact hfin_sq
  have hnorm : (TINT_DEF_00034_lpNorm lebesgueIcc01 (.fin 2 (by norm_num)) fext).toReal =
      TINT_DEF_00012_norm2 zero_lt_one f := by
    dsimp only [TINT_DEF_00034_lpNorm, TINT_DEF_00012_norm2]
    rw [hint_eq, ← hval_sq]
    obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_sq
    rw [hIeq]
    exact (sqrt_eq_rpow_half hI0).symm
  exact ⟨hmem, hnorm⟩

/-- `TINT-COR-00014` (Parte 1): Toda `f ∈ ℛ([0, 1])` (extendida por `0` fuera de `[0, 1]`)
pertenece a `ℒ²([0, 1], λ₁)`, y la incrustación `[f] ↦ [f · 1_{[0,1]}]` es una isometría
`d₂(f, g) = ‖[f] - [g]‖₂` para cualesquiera `f, g ∈ ℛ([0, 1])`. -/
theorem TINT_COR_00014_riemann_l2_isometry :
    let e2 : TINT_DEF_00034_Exponent := .fin 2 (by norm_num)
    (∀ (f : ℝ → ℝ), f ∈ TINT_NOT_00002_RiemannSet zero_lt_one →
      TINT_DEF_00034_InLp lebesgueIcc01 e2
        (ofRealFun (fun x => f x * TINT_DEF_00024_indicator (Set.Icc 0 1) x))) ∧
    (∀ (f g : ℝ → ℝ) (hf : f ∈ TINT_NOT_00002_RiemannSet zero_lt_one)
        (hg : g ∈ TINT_NOT_00002_RiemannSet zero_lt_one),
      TINT_DEF_00012_dist2 zero_lt_one f g =
        TINT_PRO_00038_lpQuot_norm lebesgueIcc01 e2
          (TINT_PRO_00038_lpQuot_add lebesgueIcc01 e2
            (Quotient.mk (lpSetoid lebesgueIcc01 e2) ⟨_, (riemann_mem_l2_and_norm hf).1⟩)
            (TINT_PRO_00038_lpQuot_neg lebesgueIcc01 e2
              (Quotient.mk (lpSetoid lebesgueIcc01 e2) ⟨_, (riemann_mem_l2_and_norm hg).1⟩)))) := by
  intro e2
  refine ⟨fun f hf => (riemann_mem_l2_and_norm hf).1, fun f g hf hg => ?_⟩
  have hsub_r : (fun x => f x - g x) ∈ TINT_NOT_00002_RiemannSet zero_lt_one := by
    have h := (TINT_PRO_00010_add hf (TINT_PRO_00010_smul hg (-1)).1).1
    have heq : (fun x => f x + (-1) * g x) = fun x => f x - g x := by funext x; ring
    rwa [heq] at h
  dsimp only [TINT_DEF_00012_dist2, TINT_PRO_00038_lpQuot_norm,
    TINT_PRO_00038_lpQuot_add, TINT_PRO_00038_lpQuot_neg, TINT_PRO_00038_lpQuot_smul]
  rw [Quotient.lift_mk, Quotient.lift₂_mk, Quotient.lift_mk]
  have heq_f : TINT_THM_00042_lpAdd
      (ofRealFun (fun x => f x * TINT_DEF_00024_indicator (Set.Icc 0 1) x))
      (ofRealFun (fun x => (-1) * TINT_PRO_00037_realRep
        (ofRealFun (fun y => g y * TINT_DEF_00024_indicator (Set.Icc 0 1) y)) x)) =
      ofRealFun (fun x => (f x - g x) * TINT_DEF_00024_indicator (Set.Icc 0 1) x) := by
    funext x; dsimp only [TINT_THM_00042_lpAdd, ofRealFun, TINT_PRO_00037_realRep, extToReal]
    congr 1; ring
  have hnorm_eq : (TINT_DEF_00034_lpNorm lebesgueIcc01 e2
      (TINT_THM_00042_lpAdd
        (ofRealFun (fun x => f x * TINT_DEF_00024_indicator (Set.Icc 0 1) x))
        (ofRealFun (fun x => (-1) * TINT_PRO_00037_realRep
          (ofRealFun (fun y => g y * TINT_DEF_00024_indicator (Set.Icc 0 1) y)) x)))).toReal =
      (TINT_DEF_00034_lpNorm lebesgueIcc01 e2
        (ofRealFun (fun x => (f x - g x) * TINT_DEF_00024_indicator (Set.Icc 0 1) x))).toReal := by
    rw [heq_f]
  change TINT_DEF_00012_norm2 zero_lt_one (fun x => f x - g x) = _
  rw [hnorm_eq]
  exact (riemann_mem_l2_and_norm hsub_r).2.symm

/-- `TINT-COR-00014` (Parte 2 — Crisis II, caso acotado):
La sucesión de indicatrices `h_m = 1_{K_m}` de Smith–Volterra–Cantor converge en `L²([0, 1], λ₁)`
hacia `[1_K]` con distancia exacta `‖[h_m] - [1_K]‖₂² = 2^{-(m+1)}`. -/
theorem TINT_COR_00014_crisis2_svc_converges :
    let e2 : TINT_DEF_00034_Exponent := .fin 2 (by norm_num)
    let K := TINT_EXA_00004_svcSet
    let indK : ℝ → TINT_DEF_00015_ExtReal := ofRealFun (TINT_DEF_00024_indicator K)
    TINT_DEF_00034_InLp lebesgueIcc01 e2 indK ∧
    (∀ m : ℕ,
      let hm : ℝ → TINT_DEF_00015_ExtReal := ofRealFun (TINT_THM_00020_svcStageIndicator m)
      TINT_DEF_00034_InLp lebesgueIcc01 e2 hm ∧
      (TINT_DEF_00034_lpNorm lebesgueIcc01 e2
        (ofRealFun (fun x => TINT_THM_00020_svcStageIndicator m x - TINT_DEF_00024_indicator K x))).toReal ^ 2 =
        (1 / 2 : ℝ) ^ (m + 1)) ∧
    Tendsto (fun m =>
      (TINT_DEF_00034_lpNorm lebesgueIcc01 e2
        (ofRealFun (fun x => TINT_THM_00020_svcStageIndicator m x - TINT_DEF_00024_indicator K x))).toReal)
      atTop (nhds 0) := by
  intro e2 K indK
  have hK_m : K ∈ TINT_DEF_00022_lebesgueSigma1D.sets := TINT_COR_00006_smith_volterra_cantor.2.1
  have hK_meas : TINT_DEF_00022_lebesgueMeasure1D K = ofReal (1 / 2) :=
    TINT_COR_00006_smith_volterra_cantor.2.2.2.2
  have hK_sub_Icc : K ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have h0 := Set.mem_iInter.mp hx 0
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h0
    have hj0 : j = ⟨0, by norm_num⟩ := by ext; omega
    subst hj0
    dsimp only [TINT_EXA_00004_svcInterval, TINT_EXA_00004_svcLeft] at hj
    rwa [svcLen_zero, zero_add] at hj
  have hK_sub_stage : ∀ m, K ⊆ TINT_EXA_00004_svcStage m := fun m x hx => Set.mem_iInter.mp hx m
  have hstage_sub_Icc : ∀ m, TINT_EXA_00004_svcStage m ⊆ Set.Icc (0 : ℝ) 1 := by
    intro m x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact svcInterval_subset_Icc01 m j hj
  have hstage_m : ∀ m, TINT_EXA_00004_svcStage m ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun m => by
    have hcl : IsClosed (TINT_EXA_00004_svcStage m) :=
      isClosed_iUnion_of_finite fun _ => isClosed_Icc
    exact borelR_subset_lebesgue1D (by
      have hco : (TINT_EXA_00004_svcStage m)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
        fun _ hM => hM (Set.mem_setOf_eq.mpr hcl.isOpen_compl)
      simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
  have hstage_val : ∀ m, TINT_DEF_00022_lebesgueMeasure1D (TINT_EXA_00004_svcStage m) =
      ofReal (1 / 2 + (1 / 2 : ℝ) ^ (m + 1)) := by
    intro m
    have htm := TINT_THM_00020_bounded_incompleteness.1 m
    have hrl := TINT_THM_00032_riemann_subset_lebesgue zero_lt_one htm.1
    have hval := hrl.2.2
    rw [htm.2.2.2] at hval
    have hnn : ∀ x, 0 ≤ TINT_THM_00020_svcStageIndicator m x * TINT_DEF_00024_indicator (Set.Icc 0 1) x :=
      fun x => mul_nonneg (by unfold TINT_THM_00020_svcStageIndicator; split_ifs <;> norm_num)
        (indicator_nonneg _ x)
    have hsub : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun (TINT_THM_00020_svcStageIndicator m) x)
        (extIndicator (Set.Icc 0 1) x)) =
        ofRealFun (fun x => TINT_THM_00020_svcStageIndicator m x * TINT_DEF_00024_indicator (Set.Icc 0 1) x) := by
      funext x; unfold ofRealFun extIndicator TINT_DEF_00024_indicator
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;>
        simp [hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    have hfn_eq : (fun x => ofReal (TINT_THM_00020_svcStageIndicator m x * TINT_DEF_00024_indicator (Set.Icc 0 1) x)) =
        TINT_DEF_00024_nnIndicator (TINT_EXA_00004_svcStage m) := by
      funext x
      by_cases hx : x ∈ TINT_EXA_00004_svcStage m
      · have hxI := hstage_sub_Icc m hx
        simp only [TINT_THM_00020_svcStageIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
          if_pos hx, if_pos hxI, mul_one, ofReal_of_nonneg zero_le_one]; rfl
      · simp only [TINT_THM_00020_svcStageIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
          if_neg hx, zero_mul, ofReal_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]; rfl
    have hl1_eq : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) (TINT_THM_00020_svcStageIndicator m) =
        (TINT_DEF_00022_lebesgueMeasure1D (TINT_EXA_00004_svcStage m)).toReal := by
      unfold l1IntegralOnR TINT_DEF_00028_l1IntegralOn
      rw [hsub, show TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D _ =
          l1IntegralR TINT_DEF_00022_lebesgueMeasure1D _ from rfl,
          l1IntegralR_of_nonneg TINT_DEF_00022_lebesgueMeasure1D hnn, hfn_eq,
          nnIntegral_indicator TINT_DEF_00022_lebesgueMeasure1D (hstage_m m)]
    rw [hl1_eq] at hval
    have hfin : TINT_DEF_00022_lebesgueMeasure1D (TINT_EXA_00004_svcStage m) < posInf := by
      have h1 := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D (hstage_m m)
        Icc01_mem_lebesgue1D (hstage_sub_Icc m)).2.1
      have hIcc1 : TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (0 : ℝ) 1) = ofReal 1 := by
        have hbox := TINT_THM_00025_box_vol.1 (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ => zero_le_one)
        have h1' : TINT_DEF_00022_embed1D '' Set.Icc (0 : ℝ) 1 =
            TINT_DEF_00018_closedBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1) := by
          ext v; simp only [Set.mem_image, Set.mem_Icc, TINT_DEF_00018_closedBox]
          constructor
          · rintro ⟨y, hy, rfl⟩ _; exact hy
          · intro hv; exact ⟨v 0, hv 0, by funext i; fin_cases i; rfl⟩
        rw [show TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) =
            TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Icc 0 1) from rfl, h1', hbox]
        rw [Fin.prod_univ_one, sub_zero]
      rw [hIcc1] at h1
      exact lt_of_le_of_lt h1 (by rw [ofReal_of_nonneg zero_le_one]; trivial)
    obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
    rw [hreq] at hval ⊢
    rw [ofReal_of_nonneg (by positivity)]
    apply ext_finite; exact hval
  have hK_inLp : TINT_DEF_00034_InLp lebesgueIcc01 e2 indK := by
    refine ⟨realMeasurable_indicator hK_m, ?_⟩
    dsimp only [TINT_DEF_00034_lpNorm]
    rw [nnPow_lt_posInf_iff, nnIntegral_lebesgueIcc01_eq]
    have hpow : (fun x => TINT_DEF_00034_nnPow (extAbs (indK x)) 2 (by norm_num) *
        TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x) = TINT_DEF_00024_nnIndicator K := by
      funext x
      change TINT_DEF_00034_nnPow (extAbs (.finite (TINT_DEF_00024_indicator K x))) 2 (by norm_num) * _ = _
      rw [← ofReal_sq_eq_nnPow2 (TINT_DEF_00024_indicator K x)]
      by_cases hx : x ∈ K
      · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
          if_pos hx, if_pos (hK_sub_Icc hx), mul_one, ofReal_of_nonneg zero_le_one]; rfl
      · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
          if_neg hx, mul_zero]; split_ifs <;> (simp; try rfl)
    unfold TINT_DEF_00026_nnIntegralOn
    rw [hpow, nnIntegral_indicator TINT_DEF_00022_lebesgueMeasure1D hK_m, hK_meas,
      ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    trivial
  have hdiff_each : ∀ m : ℕ,
      TINT_DEF_00034_InLp lebesgueIcc01 e2 (ofRealFun (TINT_THM_00020_svcStageIndicator m)) ∧
      (TINT_DEF_00034_lpNorm lebesgueIcc01 e2
        (ofRealFun (fun x => TINT_THM_00020_svcStageIndicator m x - TINT_DEF_00024_indicator K x))).toReal ^ 2 =
        (1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    have hm_inLp : TINT_DEF_00034_InLp lebesgueIcc01 e2 (ofRealFun (TINT_THM_00020_svcStageIndicator m)) := by
      have hrm := (riemann_mem_l2_and_norm (TINT_THM_00020_bounded_incompleteness.1 m).1).1
      have heq : ofRealFun (fun x => TINT_THM_00020_svcStageIndicator m x * TINT_DEF_00024_indicator (Set.Icc 0 1) x) =
          ofRealFun (TINT_THM_00020_svcStageIndicator m) := by
        funext x; apply congrArg TINT_DEF_00015_ExtReal.finite
        by_cases hx : x ∈ TINT_EXA_00004_svcStage m
        · simp only [TINT_DEF_00024_indicator, if_pos (hstage_sub_Icc m hx), mul_one]
        · simp only [TINT_THM_00020_svcStageIndicator, if_neg hx, zero_mul]
      rwa [heq] at hrm
    have hint_diff : TINT_DEF_00026_nnIntegral lebesgueIcc01
        (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun
          (fun y => TINT_THM_00020_svcStageIndicator m y - TINT_DEF_00024_indicator K y) x)) 2 (by norm_num)) =
        ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
      rw [nnIntegral_lebesgueIcc01_eq]; unfold TINT_DEF_00026_nnIntegralOn
      have hpow : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun
          (fun y => TINT_THM_00020_svcStageIndicator m y - TINT_DEF_00024_indicator K y) x)) 2 (by norm_num) *
          TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x) =
          TINT_DEF_00024_nnIndicator (TINT_EXA_00004_svcStage m \ K) := by
        funext x
        change TINT_DEF_00034_nnPow (extAbs (.finite (TINT_THM_00020_svcStageIndicator m x - TINT_DEF_00024_indicator K x))) 2 (by norm_num) * _ = _
        rw [← ofReal_sq_eq_nnPow2 (TINT_THM_00020_svcStageIndicator m x - TINT_DEF_00024_indicator K x)]
        by_cases h1 : x ∈ TINT_EXA_00004_svcStage m
        · by_cases h2 : x ∈ K
          · have hnot : x ∉ TINT_EXA_00004_svcStage m \ K := fun h => h.2 h2
            simp only [TINT_THM_00020_svcStageIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
              if_pos h1, if_pos h2, if_neg hnot, sub_self, mul_zero]
            split_ifs <;> (simp; try rfl)
          · have hmem : x ∈ TINT_EXA_00004_svcStage m \ K := ⟨h1, h2⟩
            simp only [TINT_THM_00020_svcStageIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
              if_pos h1, if_neg h2, if_pos (hstage_sub_Icc m h1), if_pos hmem, sub_zero, mul_one,
              ofReal_of_nonneg zero_le_one]; rfl
        · have h2 : x ∉ K := fun hk => h1 (hK_sub_stage m hk)
          have hnot : x ∉ TINT_EXA_00004_svcStage m \ K := fun h => h1 h.1
          simp only [TINT_THM_00020_svcStageIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
            if_neg h1, if_neg h2, if_neg hnot, sub_self, mul_zero]
          split_ifs <;> (simp; try rfl)
      rw [hpow, nnIntegral_indicator TINT_DEF_00022_lebesgueMeasure1D
        (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem (hstage_m m) hK_m)]
      have hms := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hK_m (hstage_m m)
        (hK_sub_stage m)).2.2 (by rw [hK_meas, ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; trivial)
      have hfin_st : TINT_DEF_00022_lebesgueMeasure1D (TINT_EXA_00004_svcStage m) =
          ofReal (1 / 2 + (1 / 2 : ℝ) ^ (m + 1)) := hstage_val m
      rw [hfin_st, hK_meas, ofReal_of_nonneg (by positivity),
        ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hms
      rw [ofReal_of_nonneg (by positivity)]
      exact hms.trans (by apply ext_finite; show max (1 / 2 + (1 / 2 : ℝ) ^ (m + 1) - 1 / 2) 0 = (1 / 2 : ℝ) ^ (m + 1); rw [max_eq_left (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity])]; ring)
    refine ⟨hm_inLp, ?_⟩
    change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral lebesgueIcc01
      (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun
        (fun y => TINT_THM_00020_svcStageIndicator m y - TINT_DEF_00024_indicator K y) x)) 2 (by norm_num)))
      (1 / 2) (by positivity)).toReal ^ 2 = (1 / 2 : ℝ) ^ (m + 1)
    rw [hint_diff, ofReal_of_nonneg (by positivity)]
    show (TINT_LEM_00011_rpow ((1 / 2 : ℝ) ^ (m + 1)) (1 / 2)) ^ 2 = (1 / 2 : ℝ) ^ (m + 1)
    have hnat2 := TINT_LEM_00011_rpow_properties.1
      (TINT_LEM_00011_rpow ((1 / 2 : ℝ) ^ (m + 1)) (1 / 2)) 2 (rpow_nonneg _ _) (by omega)
    norm_cast at hnat2
    rw [← hnat2, TINT_LEM_00011_rpow_properties.2.2.2.2.1 _ (1 / 2) 2 (by positivity) (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, rpow_one_right (by positivity)]
  have hconv : Tendsto (fun m =>
      (TINT_DEF_00034_lpNorm lebesgueIcc01 e2
        (ofRealFun (fun x => TINT_THM_00020_svcStageIndicator m x - TINT_DEF_00024_indicator K x))).toReal)
      atTop (nhds 0) := by
    have hsq_eq : ∀ m,
        (TINT_DEF_00034_lpNorm lebesgueIcc01 e2
          (ofRealFun (fun x => TINT_THM_00020_svcStageIndicator m x - TINT_DEF_00024_indicator K x))).toReal =
        Real.sqrt ((1 / 2 : ℝ) ^ (m + 1)) := fun m => by
      have h := (hdiff_each m).2
      rw [← h, Real.sqrt_sq (TINT_DEF_00015_NNExtReal.toReal_nonneg _)]
    simp_rw [hsq_eq]
    have hgeom : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) atTop (nhds 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa [pow_succ] using h.mul_const (1 / 2 : ℝ)
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hgeom
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  exact ⟨hK_inLp, hdiff_each, hconv⟩

private lemma rpow_neg_fourth_eq {x : ℝ} (hx : 0 < x) :
    TINT_LEM_00011_rpow x (-(1 / 4)) = 1 / Real.sqrt (Real.sqrt x) := by
  have hpos_l : 0 < TINT_LEM_00011_rpow x (-(1 / 4)) := rpow_pos_of_pos hx _
  have hpos_r : 0 < 1 / Real.sqrt (Real.sqrt x) := by positivity
  have h4_l : (TINT_LEM_00011_rpow x (-(1 / 4))) ^ 4 = x⁻¹ := by
    have hnat := TINT_LEM_00011_rpow_properties.1 (TINT_LEM_00011_rpow x (-(1 / 4))) 4
      (le_of_lt hpos_l) (by omega)
    norm_cast at hnat
    rw [← hnat]
    unfold TINT_LEM_00011_rpow
    simp only [if_pos hx, if_pos (TINT_LEM_00011_exp_pos _), TINT_LEM_00011_ln_properties.2.1]
    have hneg : (4 : ℝ) * (-(1 / 4 : ℝ) * TINT_LEM_00011_ln x) = -TINT_LEM_00011_ln x := by ring
    rw [hneg, exp_neg, TINT_LEM_00011_ln_properties.1 x hx]
  have h4_r : (1 / Real.sqrt (Real.sqrt x)) ^ 4 = x⁻¹ := by
    have hs1 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
    rw [one_div, inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs1, hs2]
  have hsq : (TINT_LEM_00011_rpow x (-(1 / 4))) ^ 2 = (1 / Real.sqrt (Real.sqrt x)) ^ 2 := by
    have : ((TINT_LEM_00011_rpow x (-(1 / 4))) ^ 2) ^ 2 = ((1 / Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_mul, h4_l, h4_r]
    nlinarith [sq_nonneg (TINT_LEM_00011_rpow x (-(1 / 4))), sq_nonneg (1 / Real.sqrt (Real.sqrt x))]
  nlinarith

/-- `TINT-COR-00014` (Parte 3 — Crisis II, caso no acotado):
La sucesión de truncaciones `u_{n+1}` de `x^{-1/4}` (`TINT-CEX-00012`) converge en `L²([0, 1], λ₁)`
hacia `[w]` donde `w(x) = x^{-1/4} · 1_{(0, 1]}(x)`, cerrando definitivamente la Crisis II. -/
theorem TINT_COR_00014_crisis2_invFourth_converges :
    let e2 : TINT_DEF_00034_Exponent := .fin 2 (by norm_num)
    let w : ℝ → ℝ := fun x => if 0 < x ∧ x ≤ 1 then TINT_LEM_00011_rpow x (-(1 / 4)) else 0
    TINT_DEF_00034_InLp lebesgueIcc01 e2 (ofRealFun w) ∧
    (∀ n : ℕ, TINT_DEF_00034_InLp lebesgueIcc01 e2
      (ofRealFun (TINT_CEX_00012_truncInvFourth (n + 1)))) ∧
    Tendsto (fun n =>
      (TINT_DEF_00034_lpNorm lebesgueIcc01 e2
        (ofRealFun (fun x => TINT_CEX_00012_truncInvFourth (n + 1) x - w x))).toReal)
      atTop (nhds 0) := by
  intro e2 w
  have hIoc_m : Set.Ioc (0 : ℝ) 1 ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    have h1 : Set.Ioc (0 : ℝ) 1 = Set.Ioo 0 1 ∪ {1} := by
      ext x; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
        · right; rfl
        · left; exact ⟨h1, hlt⟩
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1, le_of_lt h2⟩
        · exact ⟨zero_lt_one, le_rfl⟩
    rw [h1]
    exact TINT_DEF_00022_lebesgueSigma1D.union_mem
      (borelR_subset_lebesgue1D (fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioo)))
      (borelR_subset_lebesgue1D (by
        have hco : ({1} : Set ℝ)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
          fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_singleton.isOpen_compl)
        simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco))
  have hw_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D w := by
    have hcont : ContinuousOn (fun x => TINT_LEM_00011_rpow x (-(1 / 4))) (Set.Ioi 0) := fun x hx =>
      (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 x (-(1 / 4)) hx).continuousAt.continuousWithinAt
    have hbase := realMeasurable_of_continuousOn_Ioi hcont
    have heq : w = fun x => (if 0 < x then TINT_LEM_00011_rpow x (-(1 / 4)) else 0) *
        TINT_DEF_00024_indicator (Set.Ioc 0 1) x := by
      funext x; dsimp only [w, TINT_DEF_00024_indicator]
      by_cases hx : 0 < x ∧ x ≤ 1 <;> simp [hx]
    rw [heq]; exact realMeasurable_mul hbase (realMeasurable_indicator hIoc_m)
  have hw_sq_eq : ∀ x : ℝ,
      ofReal (w x * w x) =
        ofReal (TINT_LEM_00011_rpow x (-(1 / 2))) * TINT_DEF_00024_nnIndicator (Set.Ioc 0 1) x := by
    intro x; dsimp only [w, TINT_DEF_00024_nnIndicator]
    by_cases hx : 0 < x ∧ x ≤ 1
    · rw [if_pos hx, if_pos (Set.mem_Ioc.mpr hx), mul_one,
        ofReal_of_nonneg (mul_self_nonneg _), ofReal_of_nonneg (rpow_nonneg _ _)]
      apply ext_finite
      show TINT_LEM_00011_rpow x (-(1 / 4)) * TINT_LEM_00011_rpow x (-(1 / 4)) =
        TINT_LEM_00011_rpow x (-(1 / 2))
      unfold TINT_LEM_00011_rpow
      rw [if_pos hx.1, if_pos hx.1, ← TINT_LEM_00011_exp_add]
      congr 1; ring
    · rw [if_neg hx, if_neg (show x ∉ Set.Ioc (0 : ℝ) 1 from hx), mul_zero, mul_zero,
        ofReal_of_nonneg le_rfl]; rfl
  have h1_null : TINT_DEF_00022_lebesgueMeasure1D {1} = 0 := by
    have hbox := TINT_THM_00025_box_vol.1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) (fun _ => le_rfl)
    have h1 : TINT_DEF_00022_embed1D '' ({1} : Set ℝ) = TINT_DEF_00018_closedBox (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) := by
      ext v; simp only [Set.mem_image, Set.mem_singleton_iff, TINT_DEF_00018_closedBox]
      constructor
      · rintro ⟨y, rfl, rfl⟩ _; exact ⟨le_rfl, le_rfl⟩
      · intro hv; exact ⟨v 0, le_antisymm (hv 0).2 (hv 0).1, by funext i; fin_cases i; rfl⟩
    rw [show TINT_DEF_00022_lebesgueMeasure1D {1} =
        TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' {1}) from rfl, h1, hbox]
    rw [Fin.prod_univ_one, sub_self, ofReal_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]; rfl
  have h1_meas : ({1} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    borelR_subset_lebesgue1D (by
      have hco : ({1} : Set ℝ)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
        fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_singleton.isOpen_compl)
      simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
  have hw_sq_int : TINT_DEF_00026_nnIntegral lebesgueIcc01 (fun x => ofReal (w x * w x)) = ofReal 2 := by
    rw [nnIntegral_lebesgueIcc01_eq]; unfold TINT_DEF_00026_nnIntegralOn
    have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => ofReal (w x * w x) * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x =
          ofReal (TINT_LEM_00011_rpow x (-(1 / 2))) * TINT_DEF_00024_nnIndicator (Set.Ioo 0 1) x) :=
      ⟨{1}, h1_meas, h1_null, fun x hx => by
        dsimp only
        rw [hw_sq_eq x]
        by_cases h01 : x ∈ Set.Ioo (0 : ℝ) 1
        · simp [TINT_DEF_00024_nnIndicator, h01, Set.Ioo_subset_Ioc_self h01, Set.Ioo_subset_Icc_self h01]
        · have hnot : x ∉ Set.Ioc (0 : ℝ) 1 := fun h => h01 ⟨h.1, lt_of_le_of_ne h.2 hx⟩
          simp [TINT_DEF_00024_nnIndicator, h01, hnot]⟩
    rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae]
    change TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo 0 1)
      (fun x => ofReal (TINT_LEM_00011_rpow x (-(1 / 2)))) = ofReal 2
    rw [integral_rpow_neg_Ioo01 (by norm_num : (0 : ℝ) < 1 / 2), if_pos (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  have hw_inLp : TINT_DEF_00034_InLp lebesgueIcc01 e2 (ofRealFun w) := by
    refine ⟨hw_m, ?_⟩
    dsimp only [TINT_DEF_00034_lpNorm]
    rw [nnPow_lt_posInf_iff]
    have heq : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun w x)) 2 (by norm_num)) =
        fun x => ofReal (w x * w x) := by
      funext x; exact (ofReal_sq_eq_nnPow2 (w x)).symm
    rw [heq, hw_sq_int, ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; trivial
  have hu_inLp : ∀ n : ℕ, TINT_DEF_00034_InLp lebesgueIcc01 e2
      (ofRealFun (TINT_CEX_00012_truncInvFourth (n + 1))) := fun n => by
    have hrm := (riemann_mem_l2_and_norm (TINT_CEX_00012_unbounded_incompleteness.1 (n + 1) (by omega)).2).1
    have hae : TINT_DEF_00027_AlmostEverywhere lebesgueIcc01
        (fun x => ofRealFun (fun y => TINT_CEX_00012_truncInvFourth (n + 1) y *
          TINT_DEF_00024_indicator (Set.Icc 0 1) y) x =
          ofRealFun (TINT_CEX_00012_truncInvFourth (n + 1)) x) :=
      ⟨(Set.Icc 0 1)ᶜ, TINT_DEF_00022_lebesgueSigma1D.compl_mem Icc01_mem_lebesgue1D,
        by show TINT_DEF_00022_lebesgueMeasure1D ((Set.Icc 0 1)ᶜ ∩ Set.Icc 0 1) = 0
           simp [TINT_DEF_00022_lebesgueMeasure1D.empty],
        fun x hx => by
          have hxI : x ∈ Set.Icc (0 : ℝ) 1 := by simpa using hx
          simp [ofRealFun, TINT_DEF_00024_indicator, hxI]⟩
    have hu_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
        (TINT_CEX_00012_truncInvFourth (n + 1)) := by
      have h1 : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
          (fun x => if 0 < x then 1 / Real.sqrt (Real.sqrt x) else 0) :=
        realMeasurable_of_continuousOn_Ioi fun x hx =>
          ((continuousOn_const (c := (1 : ℝ))).div
            ((Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn)
            (fun y hy => by
              have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
              exact ne_of_gt (Real.sqrt_pos.mpr hsy))).continuousWithinAt hx
      have hle_m : { x : ℝ | x ≤ 1 / ((n + 1 : ℕ) : ℝ) } ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
        have hco : ({ x : ℝ | x ≤ 1 / ((n + 1 : ℕ) : ℝ) })ᶜ = Set.Ioi (1 / ((n + 1 : ℕ) : ℝ)) := by
          ext x; simp
        have h := borelR_subset_lebesgue1D
          (fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioi) : Set.Ioi (1 / ((n + 1 : ℕ) : ℝ)) ∈ TINT_DEF_00019_borelSigmaR.sets)
        have hcm := TINT_DEF_00022_lebesgueSigma1D.compl_mem h
        have heq_s : (Set.Ioi (1 / ((n + 1 : ℕ) : ℝ)))ᶜ = { x : ℝ | x ≤ 1 / ((n + 1 : ℕ) : ℝ) } := by
          rw [← hco, compl_compl]
        rwa [heq_s] at hcm
      have heq : TINT_CEX_00012_truncInvFourth (n + 1) = fun x =>
          Real.sqrt (Real.sqrt ((n + 1 : ℕ) : ℝ)) * TINT_DEF_00024_indicator { y : ℝ | y ≤ 1 / ((n + 1 : ℕ) : ℝ) } x +
          (if 0 < x then 1 / Real.sqrt (Real.sqrt x) else 0) *
            TINT_DEF_00024_indicator { y : ℝ | y ≤ 1 / ((n + 1 : ℕ) : ℝ) }ᶜ x := by
        funext x; unfold TINT_CEX_00012_truncInvFourth TINT_DEF_00024_indicator
        by_cases hx : x ≤ 1 / ((n + 1 : ℕ) : ℝ)
        · have hx1 : x ∈ { y : ℝ | y ≤ 1 / ((n + 1 : ℕ) : ℝ) } := hx
          have hx2 : x ∉ ({ y : ℝ | y ≤ 1 / ((n + 1 : ℕ) : ℝ) })ᶜ := fun h => h hx1
          rw [if_pos hx, if_pos hx1, if_neg hx2, mul_one, mul_zero, add_zero]
        · have hx_pos : 0 < x := lt_trans (by positivity) (not_le.mp hx)
          have hx1 : x ∉ { y : ℝ | y ≤ 1 / ((n + 1 : ℕ) : ℝ) } := hx
          have hx2 : x ∈ ({ y : ℝ | y ≤ 1 / ((n + 1 : ℕ) : ℝ) })ᶜ := hx1
          rw [if_neg hx, if_neg hx1, if_pos hx2, if_pos hx_pos, mul_zero, mul_one, zero_add]
      rw [heq]
      exact realMeasurable_add
        (realMeasurable_mul (extMeasurable_const _ _) (realMeasurable_indicator hle_m))
        (realMeasurable_mul h1 (realMeasurable_indicator (TINT_DEF_00022_lebesgueSigma1D.compl_mem hle_m)))
    refine ⟨hu_m, ?_⟩
    have heq_n := (TINT_PRO_00037_homog_ae_zero lebesgueIcc01 e2).1
      (ofRealFun (fun y => TINT_CEX_00012_truncInvFourth (n + 1) y *
        TINT_DEF_00024_indicator (Set.Icc 0 1) y))
      (ofRealFun (TINT_CEX_00012_truncInvFourth (n + 1))) hrm.1 hu_m hae
    rw [← heq_n]
    exact hrm.2
  -- Convergencia en `L²` vía `TINT-THM-00031` (CD) sobre `fseq n x := (u_{n+1}(x) - w(x))²`
  let fseq : ℕ → ℝ → ℝ := fun n x => (TINT_CEX_00012_truncInvFourth (n + 1) x - w x) ^ 2
  have hfseq_m : ∀ n, TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D (fseq n) := fun n => by
    have hd := realMeasurable_sub (hu_inLp n).1 hw_m
    have hmul := realMeasurable_mul hd hd
    have heq : fseq n = fun x => (TINT_CEX_00012_truncInvFourth (n + 1) x - w x) *
        (TINT_CEX_00012_truncInvFourth (n + 1) x - w x) := by funext x; ring
    rwa [heq]
  have h0_null : lebesgueIcc01 ({0} : Set ℝ) = 0 := by
    have hbox := TINT_THM_00025_box_vol.1 (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => le_rfl)
    have h1 : TINT_DEF_00022_embed1D '' ({0} : Set ℝ) = TINT_DEF_00018_closedBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) := by
      ext v; simp only [Set.mem_image, Set.mem_singleton_iff, TINT_DEF_00018_closedBox]
      constructor
      · rintro ⟨y, rfl, rfl⟩ _; exact ⟨le_rfl, le_rfl⟩
      · intro hv; exact ⟨v 0, le_antisymm (hv 0).2 (hv 0).1, by funext i; fin_cases i; rfl⟩
    have h0m : TINT_DEF_00022_lebesgueMeasure1D {0} = 0 := by
      rw [show TINT_DEF_00022_lebesgueMeasure1D {0} =
          TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' {0}) from rfl, h1, hbox]
      rw [Fin.prod_univ_one, sub_self, ofReal_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]; rfl
    have hsub : ({0} : Set ℝ) ∩ Set.Icc 0 1 ⊆ {0} := Set.inter_subset_left
    have h0_meas : ({0} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
      borelR_subset_lebesgue1D (by
        have hco : ({0} : Set ℝ)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
          fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_singleton.isOpen_compl)
        simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
    exact le_antisymm (le_trans (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
      (TINT_DEF_00022_lebesgueSigma1D.inter_mem h0_meas Icc01_mem_lebesgue1D) h0_meas hsub).2.1
      (le_of_eq h0m)) (zero_le _)
  have hN_m : ((Set.Ioc (0 : ℝ) 1)ᶜ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    TINT_DEF_00022_lebesgueSigma1D.compl_mem hIoc_m
  have hN_null : lebesgueIcc01 (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
    have heq : (Set.Ioc (0 : ℝ) 1)ᶜ ∩ Set.Icc 0 1 = {0} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · intro ⟨hn, h0, h1⟩; exact le_antisymm (not_lt.mp (fun hp => hn ⟨hp, h1⟩)) h0
      · rintro rfl; exact ⟨fun h => lt_irrefl _ h.1, le_rfl, zero_le_one⟩
    show TINT_DEF_00022_lebesgueMeasure1D ((Set.Ioc 0 1)ᶜ ∩ Set.Icc 0 1) = 0
    rw [heq]
    have hbox := TINT_THM_00025_box_vol.1 (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => le_rfl)
    have h1 : TINT_DEF_00022_embed1D '' ({0} : Set ℝ) = TINT_DEF_00018_closedBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) := by
      ext v; simp only [Set.mem_image, Set.mem_singleton_iff, TINT_DEF_00018_closedBox]
      constructor
      · rintro ⟨y, rfl, rfl⟩ _; exact ⟨le_rfl, le_rfl⟩
      · intro hv; exact ⟨v 0, le_antisymm (hv 0).2 (hv 0).1, by funext i; fin_cases i; rfl⟩
    rw [show TINT_DEF_00022_lebesgueMeasure1D {0} =
        TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' {0}) from rfl, h1, hbox]
    rw [Fin.prod_univ_one, sub_self, ofReal_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]; rfl
  have hdom : ∀ n, TINT_DEF_00027_AlmostEverywhere lebesgueIcc01 (fun x => ofReal |fseq n x| ≤ ofReal (w x * w x)) := fun n =>
    ⟨(Set.Ioc (0 : ℝ) 1)ᶜ, hN_m, hN_null, fun x hx => by
      have hxI : 0 < x ∧ x ≤ 1 := by simpa using hx
      refine ofReal_mono ?_
      dsimp only [fseq, w]; rw [if_pos hxI, abs_of_nonneg (sq_nonneg _), rpow_neg_fourth_eq hxI.1]
      unfold TINT_CEX_00012_truncInvFourth
      by_cases hle : x ≤ 1 / ((n + 1 : ℕ) : ℝ)
      · rw [if_pos hle]
        have hpos_n : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hbound : Real.sqrt (Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ 1 / Real.sqrt (Real.sqrt x) := by
          have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxI.1
          rw [le_div_iff₀ (Real.sqrt_pos.mpr hsx)]
          have hmul : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt x ≤ 1 := by
            have := (le_div_iff₀ hpos_n).mp hle
            have h1 : x * ((n + 1 : ℕ) : ℝ) ≤ 1 := this
            have := Real.sqrt_le_sqrt h1
            rwa [Real.sqrt_mul (le_of_lt hxI.1), Real.sqrt_one, mul_comm] at this
          have := Real.sqrt_le_sqrt hmul
          rwa [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_one] at this
        have h0u : 0 ≤ Real.sqrt (Real.sqrt ((n + 1 : ℕ) : ℝ)) := by positivity
        nlinarith
      · rw [if_neg hle, sub_self, zero_pow (by norm_num : 2 ≠ 0)]; exact mul_self_nonneg _⟩
  have hlim_ae : TINT_DEF_00027_AlmostEverywhere lebesgueIcc01 (fun x => Tendsto (fun n => fseq n x) atTop (nhds 0)) :=
    ⟨(Set.Ioc (0 : ℝ) 1)ᶜ, hN_m, hN_null, fun x hx => by
      have hxI : 0 < x ∧ x ≤ 1 := by simpa using hx
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hxI.1
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hlt : 1 / ((n + 1 : ℕ) : ℝ) < x :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n + 1))) hN
      dsimp only [fseq, w]; rw [if_pos hxI, rpow_neg_fourth_eq hxI.1]
      unfold TINT_CEX_00012_truncInvFourth
      rw [if_neg (not_le.mpr hlt), sub_self, zero_pow (by norm_num : 2 ≠ 0)]⟩
  have hg_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fun x => ofReal (w x * w x)) :=
    nnMeasurable_congr (nnMeasurable_extAbs (realMeasurable_mul hw_m hw_m)) fun x => by
      change extAbs (.finite (w x * w x)) = ofReal (w x * w x)
      rw [extAbs_fin, abs_of_nonneg (mul_self_nonneg _)]
  have hg_fin : TINT_DEF_00026_nnIntegral lebesgueIcc01 (fun x => ofReal (w x * w x)) < posInf := by
    rw [hw_sq_int, ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; trivial
  have hdct := TINT_THM_00031_dominated_convergence_real lebesgueIcc01 fseq (fun _ => 0)
    (fun x => ofReal (w x * w x)) hfseq_m (extMeasurable_const _ (.finite 0)) hg_m hg_fin hlim_ae hdom
  have hconv_sq : Tendsto (fun n =>
      (TINT_DEF_00026_nnIntegral lebesgueIcc01 (fun x => ofReal (fseq n x))).toReal) atTop (nhds 0) := by
    have heq_f : (fun n => (TINT_DEF_00026_nnIntegral lebesgueIcc01
        (fun x => ofReal |fseq n x - 0|)).toReal) =
        fun n => (TINT_DEF_00026_nnIntegral lebesgueIcc01 (fun x => ofReal (fseq n x))).toReal := by
      funext n; congr 2; funext x; rw [sub_zero, abs_of_nonneg (sq_nonneg _)]
    rw [← heq_f]; exact hdct.2.2.1
  have hconv : Tendsto (fun n =>
      (TINT_DEF_00034_lpNorm lebesgueIcc01 e2
        (ofRealFun (fun x => TINT_CEX_00012_truncInvFourth (n + 1) x - w x))).toReal)
      atTop (nhds 0) := by
    have hnorm_eq : ∀ n,
        (TINT_DEF_00034_lpNorm lebesgueIcc01 e2
          (ofRealFun (fun x => TINT_CEX_00012_truncInvFourth (n + 1) x - w x))).toReal =
        Real.sqrt (TINT_DEF_00026_nnIntegral lebesgueIcc01 (fun x => ofReal (fseq n x))).toReal := by
      intro n
      have hpow : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun
          (fun y => TINT_CEX_00012_truncInvFourth (n + 1) y - w y) x)) 2 (by norm_num)) =
          fun x => ofReal (fseq n x) := by
        funext x
        rw [show ofRealFun (fun y => TINT_CEX_00012_truncInvFourth (n + 1) y - w y) x =
            .finite (TINT_CEX_00012_truncInvFourth (n + 1) x - w x) from rfl,
            ← ofReal_sq_eq_nnPow2 (TINT_CEX_00012_truncInvFourth (n + 1) x - w x)]
        congr 1; dsimp only [fseq]; ring
      change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral lebesgueIcc01
        (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun
          (fun y => TINT_CEX_00012_truncInvFourth (n + 1) y - w y) x)) 2 (by norm_num)))
        (1 / 2) (by positivity)).toReal = _
      rw [hpow]
      have hfin_n : TINT_DEF_00026_nnIntegral lebesgueIcc01 (fun x => ofReal (fseq n x)) < posInf := by
        have h1 := ((TINT_DEF_00028_l1Integrable_iff_abs lebesgueIcc01 _).mp (hdct.1 n)).2
        have heq_a : (fun x => extAbs (ofRealFun (fseq n) x)) = fun x => ofReal (fseq n x) := by
          funext x; rw [ofRealFun, extAbs_fin, abs_of_nonneg (sq_nonneg _)]
        rwa [heq_a] at h1
      obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_n
      rw [hIeq]; exact (sqrt_eq_rpow_half hI0).symm
    simp_rw [hnorm_eq]
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hconv_sq
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  exact ⟨hw_inLp, hu_inLp, hconv⟩

end TratadoIntegracion.Chapter8.RieszFischer
