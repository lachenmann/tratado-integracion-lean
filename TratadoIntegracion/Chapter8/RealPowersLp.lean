import TratadoIntegracion.Chapter1.Fermat
import TratadoIntegracion.Chapter2.FTC
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter6.RiemannComparisonVolterra
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Capítulo 8, Sección 8.2 — Potencias reales, Young, Hölder, Minkowski y espacios `L^p(μ)`

Certificación en nivel `lean-structural` sobre `ℝ` de los nueve resultados de §8.2 de
`TINT-C08 v1.0.0` (100 % libre de `AC` pleno y sin importar `Chapter7/ChangeOfVariables.lean` ni
atajos de teoría de la medida, integración, exponencial/logaritmo/potencia real o espacios
normados/de Hilbert de Mathlib):

- `TINT-LEM-00011` (`choice-use: none`): Exponencial propia `∑' m, t^m / m!`, logaritmo natural
  `ln`, potencias reales `x^p`, desigualdad de Young (con igualdad exacta `a^p = b^q`) y cota de
  convexidad `(a + b)^p ≤ 2^(p - 1) (a^p + b^p)`.
- `TINT-DEF-00034` (`choice-use: none`): Exponentes `p ∈ [1, ∞]`, exponente conjugado `q = p'`,
  seminormas `‖f‖_p`, supremo esencial `ess sup |f|` y espacios `ℒ^p(μ)`.
- `TINT-PRO-00037` (`choice-use: none`): Finitud `μ`-c.t.p., representante real `f̃`, cota esencial
  alcanzada, homogeneidad, invarianza `μ`-c.t.p. y caracterización de `‖f‖_p = 0`.
- `TINT-THM-00041` (`choice-use: none`): Desigualdad de Hölder (Rogers 1888, Hölder 1889) en toda
  la escala `1 ≤ p ≤ ∞` y desigualdad de Cauchy–Schwarz (`p = q = 2`).
- `TINT-THM-00042` (`choice-use: none`): Suma sin `∞ - ∞` vía representantes reales, desigualdad de
  Minkowski (1896) y estructura de espacio vectorial seminormado de `ℒ^p_ℝ(μ)`.
- `TINT-DEF-00035` (`choice-use: none`): Espacios normados, de Banach, con producto interno y de
  Hilbert autocontenidos, y espacio cociente `L^p(μ) := ℒ^p(μ) / ~_μ`.
- `TINT-PRO-00038` (`choice-use: none`): Buena definición en el cociente `L^p(μ)`, norma `‖·‖_p`,
  caso degenerado `μ(X) = 0` y producto interno en `L^2(μ)`.
- `TINT-PRO-00039` (`choice-use: none`): Inclusión `L^r(μ) ⊆ L^p(μ)` en medida finita y monotonía
  `‖f‖_p ≤ μ(X)^(1/p - 1/r) ‖f‖_r`.
- `TINT-CEX-00020` (`choice-use: AC_omega`): Inclusiones estrictas en `(0, 1)` e incomparabilidad
  mutua de los espacios `L^p(ℝ, λ₁)`.
-/

namespace TratadoIntegracion.Chapter8.RealPowersLp

open Function
open Filter
open TratadoIntegracion.Chapter1.Fermat
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.FTC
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

/-! ### `TINT-LEM-00011` (§8.2.1): Exponencial, logaritmo natural, potencias reales y Young -/

/-- `TINT-LEM-00011`: Exponencial real propia definida por `∑' m : ℕ, t^m / m!`. -/
noncomputable def TINT_LEM_00011_exp (t : ℝ) : ℝ :=
  ∑' m : ℕ, t ^ m / (m.factorial : ℝ)

private lemma exp_dom_bound {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, (2 * R) ^ n / (n.factorial : ℝ) ≤ M := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R)
  have htail : ∀ k : ℕ,
      (2 * R) ^ (N + k) / ((N + k).factorial : ℝ) ≤ (2 * R) ^ N / (N.factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (2 * R) ^ (N + k + 1) / ((N + k + 1).factorial : ℝ) =
          ((2 * R) ^ (N + k) / ((N + k).factorial : ℝ)) * (2 * R / ((N + k + 1 : ℕ) : ℝ)) := by
        rw [pow_succ, Nat.factorial_succ]
        have h1 : ((N + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((N + k).factorial : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [h1, h2]
      rw [show N + (k + 1) = N + k + 1 by omega, hstep]
      have hrat : 2 * R / ((N + k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ))]
        have : (N : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + k + 1)
        linarith
      have hnn : 0 ≤ (2 * R) ^ (N + k) / ((N + k).factorial : ℝ) := by positivity
      exact le_trans (mul_le_of_le_one_right hnn hrat) ih
  let M : ℝ := ∑ k ∈ Finset.range (N + 1), (2 * R) ^ k / (k.factorial : ℝ)
  refine ⟨M, Finset.sum_nonneg fun _ _ => by positivity, fun n => ?_⟩
  have hle_sum : ∀ k ≤ N, (2 * R) ^ k / (k.factorial : ℝ) ≤ M := fun k hk =>
    Finset.single_le_sum (f := fun j => (2 * R) ^ j / (j.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
  rcases le_or_gt n N with hle | hgt
  · exact hle_sum n hle
  · rw [show n = N + (n - N) by omega]; exact le_trans (htail (n - N)) (hle_sum N le_rfl)

private lemma summable_exp_abs (t : ℝ) :
    Summable (fun m : ℕ => |t ^ m / (m.factorial : ℝ)|) := by
  obtain ⟨M, _, hM⟩ := exp_dom_bound (abs_nonneg t)
  have hgeom : Summable (fun n : ℕ => M * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hgeom
  rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ))]
  have heq : |t| ^ n / (n.factorial : ℝ) = ((2 * |t|) ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ n := by
    have h21 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [mul_pow]
    calc |t| ^ n / (n.factorial : ℝ)
        = |t| ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by rw [h21, mul_one]
      _ = (2 : ℝ) ^ n * |t| ^ n / (n.factorial : ℝ) * (1 / 2 : ℝ) ^ n := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hM n) (by positivity)

private lemma summable_exp_term (t : ℝ) : Summable (fun m : ℕ => t ^ m / (m.factorial : ℝ)) :=
  (summable_exp_abs t).of_abs

private lemma pow_quad_rem (m : ℕ) {R x h : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) (hxh : |x + h| ≤ R) :
    |(x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h| ≤
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * R ^ (m - 2) * h ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hid : (x + h) ^ (m + 2) - x ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * h =
          x * ((x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h) +
          h * ((x + h) ^ (m + 1) - x ^ (m + 1)) := by
        push_cast; rw [pow_succ, pow_succ]; ring
      have hlip : ∀ k : ℕ, |(x + h) ^ k - x ^ k| ≤ (k : ℝ) * R ^ (k - 1) * |h| := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          cases k with
          | zero => simp
          | succ k =>
            have h1 : (x + h) ^ (k + 2) - x ^ (k + 2) =
                (x + h) * ((x + h) ^ (k + 1) - x ^ (k + 1)) + x ^ (k + 1) * h := by ring
            rw [h1]
            have h2 := abs_add_le ((x + h) * ((x + h) ^ (k + 1) - x ^ (k + 1))) (x ^ (k + 1) * h)
            rw [abs_mul, abs_mul, abs_pow] at h2
            have h3 := mul_le_mul hxh ihk (abs_nonneg _) hR
            have h4 : |x| ^ (k + 1) * |h| ≤ R ^ (k + 1) * |h| :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (k + 1)) (abs_nonneg h)
            have hc : R * (((k + 1 : ℕ) : ℝ) * R ^ k * |h|) + R ^ (k + 1) * |h| =
                ((k + 2 : ℕ) : ℝ) * R ^ (k + 1) * |h| := by
              push_cast; rw [pow_succ]; ring
            rw [show k + 1 + 1 - 1 = k + 1 by omega]
            rw [show k + 1 - 1 = k by omega] at h3
            exact le_trans h2 (by linarith)
      rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega, hid]
      have htri := abs_add_le
        (x * ((x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h))
        (h * ((x + h) ^ (m + 1) - x ^ (m + 1)))
      rw [abs_mul, abs_mul] at htri
      have h1 : |x| * |(x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h| ≤
          R * (((m + 1 : ℕ) : ℝ) * (m : ℝ) * R ^ (m - 1) * h ^ 2) := by
        simpa [Nat.add_sub_cancel] using mul_le_mul hx ih (abs_nonneg _) hR
      have h2 : |h| * |(x + h) ^ (m + 1) - x ^ (m + 1)| ≤ ((m + 1 : ℕ) : ℝ) * R ^ m * h ^ 2 := by
        have hstep := mul_le_mul_of_nonneg_left (hlip (m + 1)) (abs_nonneg h)
        rw [show m + 1 - 1 = m by omega] at hstep
        have hsq : |h| * |h| = h ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
        have hrew : |h| * (((m + 1 : ℕ) : ℝ) * R ^ m * |h|) = ((m + 1 : ℕ) : ℝ) * R ^ m * h ^ 2 := by
          calc |h| * (((m + 1 : ℕ) : ℝ) * R ^ m * |h|)
              = ((m + 1 : ℕ) : ℝ) * R ^ m * (|h| * |h|) := by ring
            _ = ((m + 1 : ℕ) : ℝ) * R ^ m * h ^ 2 := by rw [hsq]
        rwa [hrew] at hstep
      cases m with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_zero, mul_zero, zero_mul, pow_zero, mul_one,
          Nat.cast_one] at h1 h2 htri ⊢
        push_cast
        have hsq0 : 0 ≤ h ^ 2 := sq_nonneg h
        linarith
      | succ m =>
        have h1' : R * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ m * h ^ 2) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 := by
          rw [pow_succ]; ring
        rw [show m + 1 - 1 = m by omega, h1'] at h1
        have hcalc : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 +
            ((m + 2 : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 ≤
            ((m + 1 + 2 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 := by
          have hnn : 0 ≤ R ^ (m + 1) * h ^ 2 := mul_nonneg (pow_nonneg hR (m + 1)) (sq_nonneg h)
          have hcoef : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) ≤
              ((m + 1 + 2 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) := by push_cast; nlinarith
          nlinarith
        linarith

private lemma exp_zero : TINT_LEM_00011_exp 0 = 1 := by
  unfold TINT_LEM_00011_exp
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

/-- `TINT-LEM-00011` (Parte 1a): `(e^t)' = e^t` en todo `ℝ`. -/
theorem TINT_LEM_00011_exp_deriv (x : ℝ) :
    HasDerivAt TINT_LEM_00011_exp (TINT_LEM_00011_exp x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let R := |x| + 1
  have hR : 0 ≤ R := by positivity
  have hsumR : Summable (fun m : ℕ => R ^ m / (m.factorial : ℝ)) :=
    (summable_exp_abs R).congr fun m => by rw [abs_of_nonneg (by positivity)]
  let C := ∑' m : ℕ, R ^ m / (m.factorial : ℝ)
  have hC0 : 0 ≤ C := tsum_nonneg fun _ => by positivity
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min 1 (ε / (2 * (C + 1))), lt_min zero_lt_one (by positivity), fun h hh hhnz => ?_⟩
  simp only [Real.dist_eq, sub_zero] at hh ⊢
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hhnz
  have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hxh : |x + h| ≤ R := le_trans (abs_add_le x h) (by dsimp [R]; linarith)
  have hxR : |x| ≤ R := by dsimp [R]; linarith
  have hshift : TINT_LEM_00011_exp x =
      ∑' m : ℕ, ((m : ℝ) * x ^ (m - 1)) / (m.factorial : ℝ) := by
    have hsum_sh : Summable (fun m : ℕ => ((m : ℝ) * x ^ (m - 1)) / (m.factorial : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine (summable_exp_term x).congr fun m => ?_
      rw [Nat.factorial_succ]; push_cast; field_simp [Nat.cast_add_one_ne_zero m]
    rw [hsum_sh.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
    unfold TINT_LEM_00011_exp
    congr 1; funext m
    rw [Nat.factorial_succ]; push_cast; field_simp [Nat.cast_add_one_ne_zero m]
  have hdiff_eq : TINT_LEM_00011_exp (x + h) - TINT_LEM_00011_exp x - TINT_LEM_00011_exp x * h =
      ∑' m : ℕ, ((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ) := by
    have hs1 := summable_exp_term (x + h)
    have hs2 := summable_exp_term x
    have hs3 : Summable (fun m : ℕ => ((m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine (hs2.mul_right h).congr fun m => ?_
      rw [Nat.factorial_succ]; push_cast; field_simp [Nat.cast_add_one_ne_zero m]
    have h3eq : TINT_LEM_00011_exp x * h =
        ∑' m : ℕ, ((m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ) := by
      rw [hshift, ← tsum_mul_right]; congr 1; funext m; ring
    rw [h3eq]
    unfold TINT_LEM_00011_exp
    rw [← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_sub hs3]
    congr 1; funext m; ring
  have hmaj : Summable (fun m : ℕ => (((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * R ^ (m - 2) * h ^ 2) / (m.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 2]
    refine (hsumR.mul_right (h ^ 2)).congr fun m => ?_
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, hfac]
    have h1 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  have hmaj_sum : (∑' m : ℕ, (((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * R ^ (m - 2) * h ^ 2) / (m.factorial : ℝ)) =
      C * h ^ 2 := by
    rw [hmaj.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
    have hmaj1 : Summable (fun m : ℕ =>
        ((((m + 1 : ℕ) : ℝ) * ((m + 1 - 1 : ℕ) : ℝ)) * R ^ (m + 1 - 2) * h ^ 2) / ((m + 1).factorial : ℝ)) :=
      hmaj.comp_injective Nat.succ_injective
    rw [hmaj1.tsum_eq_zero_add]
    simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add]
    rw [← tsum_mul_right]
    congr 1; funext m
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have heq : m + 1 + 1 = m + 2 := by omega
    rw [heq, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, hfac]
    have h1 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  have hterm_le : ∀ m : ℕ,
      |((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)| ≤
        (((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * R ^ (m - 2) * h ^ 2) / (m.factorial : ℝ) := fun m => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ))]
    exact div_le_div_of_nonneg_right (pow_quad_rem m hR hxR hxh) (by positivity)
  have hsum_abs : Summable (fun m : ℕ =>
      |((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hmaj
  have hrem_le : |TINT_LEM_00011_exp (x + h) - TINT_LEM_00011_exp x - TINT_LEM_00011_exp x * h| ≤
      C * h ^ 2 := by
    rw [hdiff_eq, ← hmaj_sum]
    have hnorm : Summable (fun m : ℕ =>
        ‖((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    have habs : |∑' m : ℕ, ((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)| ≤
        ∑' m : ℕ, |((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    exact le_trans habs (hsum_abs.tsum_le_tsum hterm_le hmaj)
  have hquot : h⁻¹ * (TINT_LEM_00011_exp (x + h) - TINT_LEM_00011_exp x) - TINT_LEM_00011_exp x =
      h⁻¹ * (TINT_LEM_00011_exp (x + h) - TINT_LEM_00011_exp x - TINT_LEM_00011_exp x * h) := by
    field_simp [hhnz]
  change |h⁻¹ * (TINT_LEM_00011_exp (x + h) - TINT_LEM_00011_exp x) - TINT_LEM_00011_exp x| < ε
  rw [hquot, abs_mul, abs_inv]
  have hh2 : |h| < ε / (2 * (C + 1)) := lt_of_lt_of_le hh (min_le_right _ _)
  have hposh : 0 < |h| := abs_pos.mpr hhnz
  have hbound : |h|⁻¹ * |TINT_LEM_00011_exp (x + h) - TINT_LEM_00011_exp x - TINT_LEM_00011_exp x * h| ≤
      C * |h| := by
    calc |h|⁻¹ * |TINT_LEM_00011_exp (x + h) - TINT_LEM_00011_exp x - TINT_LEM_00011_exp x * h|
        ≤ |h|⁻¹ * (C * h ^ 2) := mul_le_mul_of_nonneg_left hrem_le (inv_nonneg.mpr (le_of_lt hposh))
      _ = C * |h| := by rw [← sq_abs]; field_simp [ne_of_gt hposh]
  have hC_lt : C * |h| < ε := by
    have h1 : C * |h| ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (le_of_lt hh2) hC0
    have h2 : C * (ε / (2 * (C + 1))) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (C + 1))]; nlinarith
    exact lt_of_le_of_lt h1 h2
  exact lt_of_le_of_lt hbound hC_lt

/-- `TINT-LEM-00011` (Parte 1b): `e^(t + s) = e^t · e^s`. -/
theorem TINT_LEM_00011_exp_add (t s : ℝ) :
    TINT_LEM_00011_exp (t + s) = TINT_LEM_00011_exp t * TINT_LEM_00011_exp s := by
  let a := t + s
  let h : ℝ → ℝ := fun u => TINT_LEM_00011_exp u * TINT_LEM_00011_exp (a - u)
  have hderiv : ∀ u : ℝ, HasDerivAt h 0 u := fun u => by
    have h1 := TINT_LEM_00011_exp_deriv u
    have h2 := (TINT_LEM_00011_exp_deriv (a - u)).comp u ((hasDerivAt_id u).const_sub a)
    have h3 : HasDerivAt h
        (TINT_LEM_00011_exp u * TINT_LEM_00011_exp (a - u) +
         TINT_LEM_00011_exp u * (TINT_LEM_00011_exp (a - u) * -1)) u := h1.mul h2
    have hz : TINT_LEM_00011_exp u * TINT_LEM_00011_exp (a - u) +
        TINT_LEM_00011_exp u * (TINT_LEM_00011_exp (a - u) * -1) = 0 := by ring
    rwa [hz] at h3
  have hconst : h t = h 0 := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
    (fun u => (hderiv u).deriv) t 0
  dsimp only [h, a] at hconst
  rw [show t + s - t = s by ring, sub_zero, exp_zero, one_mul] at hconst
  exact hconst.symm

private lemma exp_ge_one_add {t : ℝ} (ht : 0 ≤ t) : 1 + t ≤ TINT_LEM_00011_exp t := by
  have hs := summable_exp_term t
  have hnn : ∀ m : ℕ, 0 ≤ t ^ m / (m.factorial : ℝ) := fun m => by positivity
  have h2 : ∑ m ∈ Finset.range 2, t ^ m / (m.factorial : ℝ) ≤ TINT_LEM_00011_exp t :=
    hs.sum_le_tsum (Finset.range 2) (fun m _ => hnn m)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h2
  exact h2

/-- `TINT-LEM-00011` (Parte 1c): `e^t > 0` para todo `t ∈ ℝ`. -/
theorem TINT_LEM_00011_exp_pos (t : ℝ) : 0 < TINT_LEM_00011_exp t := by
  rcases le_or_gt 0 t with ht | ht
  · have := exp_ge_one_add ht; linarith
  · have hpos : 0 < TINT_LEM_00011_exp (-t) := by have := exp_ge_one_add (le_of_lt (neg_pos.mpr ht)); linarith
    have hmul : TINT_LEM_00011_exp t * TINT_LEM_00011_exp (-t) = 1 := by
      rw [← TINT_LEM_00011_exp_add, add_neg_cancel, exp_zero]
    nlinarith

private lemma exp_neg (t : ℝ) : TINT_LEM_00011_exp (-t) = (TINT_LEM_00011_exp t)⁻¹ := by
  have hmul : TINT_LEM_00011_exp t * TINT_LEM_00011_exp (-t) = 1 := by
    rw [← TINT_LEM_00011_exp_add, add_neg_cancel, exp_zero]
  exact eq_inv_of_mul_eq_one_right hmul

/-- `TINT-LEM-00011` (Parte 1d): `exp` es estrictamente creciente y biyectiva sobre `(0, +∞)`. -/
theorem TINT_LEM_00011_exp_strictMono_bijective :
    StrictMono TINT_LEM_00011_exp ∧
    ∀ y : ℝ, 0 < y → ∃! t : ℝ, TINT_LEM_00011_exp t = y := by
  have hstrict : StrictMono TINT_LEM_00011_exp :=
    strictMono_of_deriv_pos fun t => by
      rw [(TINT_LEM_00011_exp_deriv t).deriv]; exact TINT_LEM_00011_exp_pos t
  refine ⟨hstrict, fun y hy => ?_⟩
  let R : ℝ := max y y⁻¹ + 1
  have hR_pos : 0 < R := by positivity
  have hhi : y < TINT_LEM_00011_exp R := by
    have h1 := exp_ge_one_add (le_of_lt hR_pos)
    have h2 : y ≤ max y y⁻¹ := le_max_left y y⁻¹
    linarith
  have hlo : TINT_LEM_00011_exp (-R) < y := by
    rw [exp_neg]
    have h1 := exp_ge_one_add (le_of_lt hR_pos)
    have h2 : y⁻¹ ≤ max y y⁻¹ := le_max_right y y⁻¹
    have h3 : y⁻¹ < TINT_LEM_00011_exp R := by linarith
    have h4 := inv_strictAnti₀ (inv_pos.mpr hy) h3
    rwa [inv_inv] at h4
  have hcont : ContinuousOn TINT_LEM_00011_exp (Set.Icc (-R) R) :=
    fun t _ => (TINT_LEM_00011_exp_deriv t).continuousAt.continuousWithinAt
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont ⟨le_of_lt hlo, le_of_lt hhi⟩
  exact ⟨t, ht, fun s hs => hstrict.injective (hs.trans ht.symm)⟩

/-- `TINT-LEM-00011` (Parte 1e): Logaritmo natural `ln : (0, +∞) → ℝ` como inversa de `exp`. -/
noncomputable def TINT_LEM_00011_ln (x : ℝ) : ℝ :=
  if hx : 0 < x then (TINT_LEM_00011_exp_strictMono_bijective.2 x hx).exists.choose else 0

private lemma hasDerivAt_of_local_right_inv {f g : ℝ → ℝ} {d u : ℝ}
    (hcont : ContinuousAt g u) (hf : HasDerivAt f d (g u)) (hd : d ≠ 0)
    (hinv : ∀ᶠ v in nhds u, f (g v) = v) : HasDerivAt g d⁻¹ u := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_f := (hasDerivAt_iff_tendsto_slope.mp hf).inv₀ hd
  have hgu_eq : f (g u) = u := hinv.self_of_nhds
  have hne_ev : ∀ᶠ v in nhdsWithin u {u}ᶜ, g v ≠ g u ∧ f (g v) = v := by
    have h1 : ∀ᶠ v in nhdsWithin u {u}ᶜ, f (g v) = v := nhdsWithin_le_nhds hinv
    have h2 : ∀ᶠ v in nhdsWithin u {u}ᶜ, v ≠ u := self_mem_nhdsWithin
    filter_upwards [h1, h2] with v hv hvu
    exact ⟨fun h => hvu (by rw [← hv, h, hgu_eq]), hv⟩
  have hmap : Filter.Tendsto g (nhdsWithin u {u}ᶜ) (nhdsWithin (g u) {g u}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, hne_ev.mono fun _ hv => hv.1⟩
  refine (hslope_f.comp hmap).congr' ?_
  filter_upwards [hne_ev] with v ⟨_, hfgv⟩
  simp only [Function.comp_def, slope_def_field, hfgv, hgu_eq, inv_div]

/-- `TINT-LEM-00011` (Parte 1f): Propiedades completas de `ln` (`exp (ln x) = x`, `ln (exp t) = t`,
`ln 1 = 0`, `ln (x y) = ln x + ln y`, monotonía estricta y derivada `(ln x)' = 1/x`). -/
theorem TINT_LEM_00011_ln_properties :
    (∀ x : ℝ, 0 < x → TINT_LEM_00011_exp (TINT_LEM_00011_ln x) = x) ∧
    (∀ t : ℝ, TINT_LEM_00011_ln (TINT_LEM_00011_exp t) = t) ∧
    TINT_LEM_00011_ln 1 = 0 ∧
    (∀ x y : ℝ, 0 < x → 0 < y → TINT_LEM_00011_ln (x * y) = TINT_LEM_00011_ln x + TINT_LEM_00011_ln y) ∧
    StrictMonoOn TINT_LEM_00011_ln (Set.Ioi 0) ∧
    (∀ x : ℝ, 0 < x → HasDerivAt TINT_LEM_00011_ln x⁻¹ x) := by
  have hexp_ln : ∀ x : ℝ, 0 < x → TINT_LEM_00011_exp (TINT_LEM_00011_ln x) = x := fun x hx => by
    unfold TINT_LEM_00011_ln
    rw [dif_pos hx]
    exact (TINT_LEM_00011_exp_strictMono_bijective.2 x hx).exists.choose_spec
  have hln_exp : ∀ t : ℝ, TINT_LEM_00011_ln (TINT_LEM_00011_exp t) = t := fun t => by
    apply TINT_LEM_00011_exp_strictMono_bijective.1.injective
    exact hexp_ln _ (TINT_LEM_00011_exp_pos t)
  have hln1 : TINT_LEM_00011_ln 1 = 0 := by
    rw [← exp_zero, hln_exp]
  have hln_mul : ∀ x y : ℝ, 0 < x → 0 < y →
      TINT_LEM_00011_ln (x * y) = TINT_LEM_00011_ln x + TINT_LEM_00011_ln y := fun x y hx hy => by
    apply TINT_LEM_00011_exp_strictMono_bijective.1.injective
    rw [hexp_ln _ (mul_pos hx hy), TINT_LEM_00011_exp_add, hexp_ln x hx, hexp_ln y hy]
  have hln_strict : StrictMonoOn TINT_LEM_00011_ln (Set.Ioi 0) := fun x hx y hy hxy => by
    by_contra hle
    push Not at hle
    have := TINT_LEM_00011_exp_strictMono_bijective.1.monotone hle
    rw [hexp_ln x hx, hexp_ln y hy] at this
    linarith
  have hln_cont : ∀ x : ℝ, 0 < x → ContinuousAt TINT_LEM_00011_ln x := fun x hx => by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let a := TINT_LEM_00011_exp (TINT_LEM_00011_ln x - ε)
    let b := TINT_LEM_00011_exp (TINT_LEM_00011_ln x + ε)
    have ha : a < x := by
      have := TINT_LEM_00011_exp_strictMono_bijective.1 (by linarith : TINT_LEM_00011_ln x - ε < TINT_LEM_00011_ln x)
      rwa [hexp_ln x hx] at this
    have hb : x < b := by
      have := TINT_LEM_00011_exp_strictMono_bijective.1 (by linarith : TINT_LEM_00011_ln x < TINT_LEM_00011_ln x + ε)
      rwa [hexp_ln x hx] at this
    refine ⟨min (x - a) (b - x), lt_min (by linarith) (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hya : a < y := by have := abs_lt.mp hy; have := min_le_left (x - a) (b - x); linarith
    have hyb : y < b := by have := abs_lt.mp hy; have := min_le_right (x - a) (b - x); linarith
    have hypos : 0 < y := lt_trans (TINT_LEM_00011_exp_pos _) hya
    have h1 : TINT_LEM_00011_ln x - ε < TINT_LEM_00011_ln y := by
      rw [← hln_exp (TINT_LEM_00011_ln x - ε)]
      exact hln_strict (TINT_LEM_00011_exp_pos _) hypos hya
    have h2 : TINT_LEM_00011_ln y < TINT_LEM_00011_ln x + ε := by
      rw [← hln_exp (TINT_LEM_00011_ln x + ε)]
      exact hln_strict hypos (TINT_LEM_00011_exp_pos _) hyb
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hln_deriv : ∀ x : ℝ, 0 < x → HasDerivAt TINT_LEM_00011_ln x⁻¹ x := fun x hx => by
    have hinv : ∀ᶠ v in nhds x, TINT_LEM_00011_exp (TINT_LEM_00011_ln v) = v := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with v hv
      exact hexp_ln v hv
    have hd : HasDerivAt TINT_LEM_00011_exp x (TINT_LEM_00011_ln x) := by
      have := TINT_LEM_00011_exp_deriv (TINT_LEM_00011_ln x)
      rwa [hexp_ln x hx] at this
    exact hasDerivAt_of_local_right_inv (hln_cont x hx) hd (ne_of_gt hx) hinv
  exact ⟨hexp_ln, hln_exp, hln1, hln_mul, hln_strict, hln_deriv⟩

/-- `TINT-LEM-00011` (Parte 2a): Potencia real `x^p := e^(p · ln x)` para `x > 0`, y `0^p := 0`. -/
noncomputable def TINT_LEM_00011_rpow (x p : ℝ) : ℝ :=
  if 0 < x then TINT_LEM_00011_exp (p * TINT_LEM_00011_ln x) else 0

private lemma rpow_pos_of_pos {x : ℝ} (hx : 0 < x) (p : ℝ) : 0 < TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow; rw [if_pos hx]; exact TINT_LEM_00011_exp_pos _

private lemma rpow_nonneg (x p : ℝ) : 0 ≤ TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow
  split_ifs
  · exact le_of_lt (TINT_LEM_00011_exp_pos _)
  · exact le_refl 0

private lemma rpow_zero_left (p : ℝ) : TINT_LEM_00011_rpow 0 p = 0 := by
  unfold TINT_LEM_00011_rpow; simp

private lemma rpow_one_left (p : ℝ) : TINT_LEM_00011_rpow 1 p = 1 := by
  unfold TINT_LEM_00011_rpow
  rw [if_pos zero_lt_one, TINT_LEM_00011_ln_properties.2.2.1, mul_zero, exp_zero]

private lemma rpow_one_right {x : ℝ} (hx : 0 ≤ x) : TINT_LEM_00011_rpow x 1 = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact rpow_zero_left 1
  · unfold TINT_LEM_00011_rpow
    rw [if_pos hpos, one_mul, TINT_LEM_00011_ln_properties.1 x hpos]

/-- `TINT-LEM-00011` (Parte 2b): Reglas algebraicas, coincidencia con potencias enteras y raíces,
derivada `(x^p)' = p x^(p-1)`, continuidad y monotonía estricta en `[0, +∞)`. -/
theorem TINT_LEM_00011_rpow_properties :
    (∀ (x : ℝ) (n : ℕ), 0 ≤ x → 0 < n → TINT_LEM_00011_rpow x (n : ℝ) = x ^ n) ∧
    (∀ (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 1 ≤ n),
      TINT_LEM_00011_rpow x ((n : ℝ)⁻¹) = TINT_DEF_00002_nthRoot n hn x hx) ∧
    (∀ x y p : ℝ, 0 ≤ x → 0 ≤ y → 0 < p →
      TINT_LEM_00011_rpow (x * y) p = TINT_LEM_00011_rpow x p * TINT_LEM_00011_rpow y p) ∧
    (∀ x p q : ℝ, 0 < x →
      TINT_LEM_00011_rpow x (p + q) = TINT_LEM_00011_rpow x p * TINT_LEM_00011_rpow x q) ∧
    (∀ x p q : ℝ, 0 ≤ x → 0 < p → 0 < q →
      TINT_LEM_00011_rpow (TINT_LEM_00011_rpow x p) q = TINT_LEM_00011_rpow x (p * q)) ∧
    (∀ x p : ℝ, 0 < x →
      HasDerivAt (fun t => TINT_LEM_00011_rpow t p) (p * TINT_LEM_00011_rpow x (p - 1)) x) ∧
    (∀ p : ℝ, 0 < p → ContinuousOn (fun t => TINT_LEM_00011_rpow t p) (Set.Ici 0)) ∧
    (∀ p : ℝ, 0 < p → StrictMonoOn (fun t => TINT_LEM_00011_rpow t p) (Set.Ici 0)) := by
  have hln := TINT_LEM_00011_ln_properties
  have hadd_exp : ∀ x p q : ℝ, 0 < x →
      TINT_LEM_00011_rpow x (p + q) = TINT_LEM_00011_rpow x p * TINT_LEM_00011_rpow x q := by
    intro x p q hx
    unfold TINT_LEM_00011_rpow
    simp only [if_pos hx, add_mul, TINT_LEM_00011_exp_add]
  have hnat : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → 0 < n → TINT_LEM_00011_rpow x (n : ℝ) = x ^ n := by
    intro x n hx hn
    rcases eq_or_lt_of_le hx with rfl | hpos
    · rw [rpow_zero_left, zero_pow (Nat.ne_of_gt hn)]
    · induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp only [Nat.zero_add, Nat.cast_one, pow_one]; exact rpow_one_right hx
        | succ m =>
          rw [Nat.cast_succ, hadd_exp x ((m + 1 : ℕ) : ℝ) 1 hpos, ih (Nat.succ_pos m),
            rpow_one_right hx]
          exact (pow_succ x (m + 1)).symm
  have hmul_exp_pos : ∀ x p q : ℝ, 0 < x →
      TINT_LEM_00011_rpow (TINT_LEM_00011_rpow x p) q = TINT_LEM_00011_rpow x (p * q) := by
    intro x p q hx
    unfold TINT_LEM_00011_rpow
    simp only [if_pos hx, if_pos (TINT_LEM_00011_exp_pos _), hln.2.1]
    congr 1; ring
  have hmul_exp : ∀ x p q : ℝ, 0 ≤ x → 0 < p → 0 < q →
      TINT_LEM_00011_rpow (TINT_LEM_00011_rpow x p) q = TINT_LEM_00011_rpow x (p * q) := by
    intro x p q hx _ _
    rcases eq_or_lt_of_le hx with rfl | hpos
    · rw [rpow_zero_left, rpow_zero_left, rpow_zero_left]
    · exact hmul_exp_pos x p q hpos
  have hroot : ∀ (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 1 ≤ n),
      TINT_LEM_00011_rpow x ((n : ℝ)⁻¹) = TINT_DEF_00002_nthRoot n hn x hx := by
    intro x hx n hn
    have hn_pos : 0 < n := by omega
    apply TINT_DEF_00002_nthRoot_unique hn hx (rpow_nonneg _ _)
    rw [← hnat _ n (rpow_nonneg _ _) hn_pos, hmul_exp x (n : ℝ)⁻¹ n hx (by positivity) (by positivity)]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
    rw [inv_mul_cancel₀ hne, rpow_one_right hx]
  have hmul_base : ∀ x y p : ℝ, 0 ≤ x → 0 ≤ y → 0 < p →
      TINT_LEM_00011_rpow (x * y) p = TINT_LEM_00011_rpow x p * TINT_LEM_00011_rpow y p := by
    intro x y p hx hy _
    rcases eq_or_lt_of_le hx with rfl | hxp
    · rw [zero_mul, rpow_zero_left, zero_mul]
    · rcases eq_or_lt_of_le hy with rfl | hyp
      · rw [mul_zero, rpow_zero_left, mul_zero]
      · unfold TINT_LEM_00011_rpow
        rw [if_pos (mul_pos hxp hyp), if_pos hxp, if_pos hyp, hln.2.2.2.1 x y hxp hyp,
          mul_add, TINT_LEM_00011_exp_add]
  have hderiv : ∀ x p : ℝ, 0 < x →
      HasDerivAt (fun t => TINT_LEM_00011_rpow t p) (p * TINT_LEM_00011_rpow x (p - 1)) x := by
    intro x p hx
    have hcomp : HasDerivAt (fun t => TINT_LEM_00011_exp (p * TINT_LEM_00011_ln t))
        (TINT_LEM_00011_exp (p * TINT_LEM_00011_ln x) * (p * x⁻¹)) x := by
      change HasDerivAt (TINT_LEM_00011_exp ∘ fun t => p * TINT_LEM_00011_ln t) _ x
      exact HasDerivAt.comp x (TINT_LEM_00011_exp_deriv (p * TINT_LEM_00011_ln x))
        ((hln.2.2.2.2.2 x hx).const_mul p)
    have hval : TINT_LEM_00011_exp (p * TINT_LEM_00011_ln x) * (p * x⁻¹) =
        p * TINT_LEM_00011_rpow x (p - 1) := by
      have h1 : TINT_LEM_00011_rpow x p * x⁻¹ = TINT_LEM_00011_rpow x (p - 1) := by
        rw [sub_eq_add_neg, hadd_exp x p (-1) hx]
        congr 1
        unfold TINT_LEM_00011_rpow
        rw [if_pos hx, neg_one_mul, exp_neg, hln.1 x hx]
      calc TINT_LEM_00011_exp (p * TINT_LEM_00011_ln x) * (p * x⁻¹)
          = p * (TINT_LEM_00011_rpow x p * x⁻¹) := by unfold TINT_LEM_00011_rpow; rw [if_pos hx]; ring
        _ = p * TINT_LEM_00011_rpow x (p - 1) := by rw [h1]
    rw [hval] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    unfold TINT_LEM_00011_rpow; rw [if_pos (Set.mem_Ioi.mp ht)]
  have hstrict : ∀ p : ℝ, 0 < p → StrictMonoOn (fun t => TINT_LEM_00011_rpow t p) (Set.Ici 0) := by
    intro p hp x hx y _ hxy
    dsimp only
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxp
    · rw [rpow_zero_left]; exact rpow_pos_of_pos hxy p
    · have hyp : 0 < y := lt_trans hxp hxy
      unfold TINT_LEM_00011_rpow
      rw [if_pos hxp, if_pos hyp]
      exact TINT_LEM_00011_exp_strictMono_bijective.1
        (mul_lt_mul_of_pos_left (hln.2.2.2.2.1 hxp hyp hxy) hp)
  have hcont : ∀ p : ℝ, 0 < p → ContinuousOn (fun t => TINT_LEM_00011_rpow t p) (Set.Ici 0) := by
    intro p hp x hx
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxp
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let δ := TINT_LEM_00011_rpow ε p⁻¹
      have hδ : 0 < δ := rpow_pos_of_pos hε p⁻¹
      refine ⟨δ, hδ, fun y hy hdist => ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist
      rw [Real.dist_eq, rpow_zero_left, sub_zero, abs_of_nonneg (rpow_nonneg y p)]
      have hy_lt : y < δ := by rwa [abs_of_nonneg (Set.mem_Ici.mp hy)] at hdist
      have hstep := hstrict p hp hy (Set.mem_Ici.mpr (le_of_lt hδ)) hy_lt
      have hδp : TINT_LEM_00011_rpow δ p = ε := by
        dsimp only [δ]
        rw [hmul_exp ε p⁻¹ p (le_of_lt hε) (inv_pos.mpr hp) hp, inv_mul_cancel₀ (ne_of_gt hp),
          rpow_one_right (le_of_lt hε)]
      dsimp only at hstep
      rwa [hδp] at hstep
    · exact (hderiv x p hxp).continuousAt.continuousWithinAt
  exact ⟨hnat, hroot, hmul_base, hadd_exp, hmul_exp, hderiv, hcont, hstrict⟩

/-- `TINT-LEM-00011` (Parte 3 — Desigualdad de Young):
Para `p, q > 1` con `1/p + 1/q = 1` y `a, b ≥ 0`, se cumple `a b ≤ a^p / p + b^q / q`, con igualdad
si y sólo si `a^p = b^q`. -/
theorem TINT_LEM_00011_young_inequality {p q a b : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : p⁻¹ + q⁻¹ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ TINT_LEM_00011_rpow a p / p + TINT_LEM_00011_rpow b q / q ∧
    (a * b = TINT_LEM_00011_rpow a p / p + TINT_LEM_00011_rpow b q / q ↔
      TINT_LEM_00011_rpow a p = TINT_LEM_00011_rpow b q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hrp := TINT_LEM_00011_rpow_properties
  rcases eq_or_lt_of_le ha with rfl | hap
  · rw [zero_mul, rpow_zero_left, zero_div, zero_add]
    refine ⟨div_nonneg (rpow_nonneg b q) (le_of_lt hq0), ?_⟩
    constructor
    · intro h
      have h0 := (div_eq_zero_iff.mp h.symm).resolve_right (ne_of_gt hq0)
      exact h0.symm
    · intro h; rw [← h, zero_div]
  · rcases eq_or_lt_of_le hb with rfl | hbp
    · rw [mul_zero, rpow_zero_left, zero_div, add_zero]
      refine ⟨div_nonneg (rpow_nonneg a p) (le_of_lt hp0), ?_⟩
      constructor
      · intro h
        have hpos : 0 < TINT_LEM_00011_rpow a p / p := div_pos (rpow_pos_of_pos hap p) hp0
        linarith
      · intro h
        have hpos : 0 < TINT_LEM_00011_rpow a p := rpow_pos_of_pos hap p
        linarith
    · -- Caso `a > 0` y `b > 0`: análisis de `φ(t) = t^p / p + b^q / q - t b` en `(0, +∞)`
      have hp1_pos : 0 < p - 1 := by linarith
      have hpq_rel : (p - 1) * q = p := by
        have h1 : p ≠ 0 := ne_of_gt hp0
        have h2 : q ≠ 0 := ne_of_gt hq0
        field_simp [h1, h2] at hpq
        linarith
      let t₀ : ℝ := TINT_LEM_00011_rpow b (q / p)
      have ht₀_pos : 0 < t₀ := rpow_pos_of_pos hbp (q / p)
      have ht₀_p : TINT_LEM_00011_rpow t₀ p = TINT_LEM_00011_rpow b q := by
        dsimp only [t₀]
        rw [hrp.2.2.2.2.1 b (q / p) p hb (div_pos hq0 hp0) hp0, div_mul_cancel₀ q (ne_of_gt hp0)]
      have ht₀_pm1 : TINT_LEM_00011_rpow t₀ (p - 1) = b := by
        dsimp only [t₀]
        rw [hrp.2.2.2.2.1 b (q / p) (p - 1) hb (div_pos hq0 hp0) hp1_pos]
        have h1 : q / p * (p - 1) = 1 := by
          rw [div_mul_eq_mul_div, mul_comm, hpq_rel, div_self (ne_of_gt hp0)]
        rw [h1, rpow_one_right hb]
      let φ : ℝ → ℝ := fun t => TINT_LEM_00011_rpow t p / p + TINT_LEM_00011_rpow b q / q - t * b
      have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ (TINT_LEM_00011_rpow t (p - 1) - b) t := by
        intro t ht
        have hd1 := (hrp.2.2.2.2.2.1 t p ht).div_const p
        have hd2 := (hd1.add (hasDerivAt_const t (TINT_LEM_00011_rpow b q / q))).sub
          ((hasDerivAt_id t).mul_const b)
        have hv : p * TINT_LEM_00011_rpow t (p - 1) / p + 0 - 1 * b =
            TINT_LEM_00011_rpow t (p - 1) - b := by
          rw [mul_div_cancel_left₀ _ (ne_of_gt hp0)]; ring
        rwa [hv] at hd2
      have hφ_t0 : φ t₀ = 0 := by
        dsimp only [φ]
        rw [ht₀_p]
        have hmul_t0b : t₀ * b = TINT_LEM_00011_rpow b q := by
          have heq : q / p + 1 = q := by
            have h1 : p ≠ 0 := ne_of_gt hp0
            have h2 : q ≠ 0 := ne_of_gt hq0
            field_simp [h1, h2] at hpq ⊢; linarith
          calc t₀ * b = TINT_LEM_00011_rpow b (q / p) * TINT_LEM_00011_rpow b 1 := by
                dsimp only [t₀]; rw [rpow_one_right hb]
            _ = TINT_LEM_00011_rpow b (q / p + 1) := (hrp.2.2.2.1 b (q / p) 1 hbp).symm
            _ = TINT_LEM_00011_rpow b q := by rw [heq]
        rw [hmul_t0b]
        have hsum : TINT_LEM_00011_rpow b q / p + TINT_LEM_00011_rpow b q / q =
            TINT_LEM_00011_rpow b q * (p⁻¹ + q⁻¹) := by ring
        rw [hsum, hpq, mul_one, sub_self]
      have hφ_pos_ne : ∀ t : ℝ, 0 < t → t ≠ t₀ → 0 < φ t := by
        intro t ht hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hcont : ContinuousOn φ (Set.Icc t t₀) := fun u hu =>
            (hφ_deriv u (lt_of_lt_of_le ht hu.1)).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ φ (Set.Ioo t t₀) := fun u hu =>
            (hφ_deriv u (lt_trans ht hu.1)).differentiableAt.differentiableWithinAt
          obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ hlt hcont hdiff
          have hc_pos : 0 < c := lt_trans ht hc.1
          rw [(hφ_deriv c hc_pos).deriv, hφ_t0, zero_sub] at hmv
          have hlt_c : TINT_LEM_00011_rpow c (p - 1) < b := by
            rw [← ht₀_pm1]
            exact hrp.2.2.2.2.2.2.2 (p - 1) hp1_pos (le_of_lt hc_pos) (le_of_lt ht₀_pos) hc.2
          have hneg : -φ t / (t₀ - t) < 0 := by linarith
          have hden : 0 < t₀ - t := sub_pos.mpr hlt
          have := (div_neg_iff.mp hneg).resolve_left (fun h => by linarith [h.2])
          linarith [this.1]
        · have hcont : ContinuousOn φ (Set.Icc t₀ t) := fun u hu =>
            (hφ_deriv u (lt_of_lt_of_le ht₀_pos hu.1)).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ φ (Set.Ioo t₀ t) := fun u hu =>
            (hφ_deriv u (lt_trans ht₀_pos hu.1)).differentiableAt.differentiableWithinAt
          obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ hgt hcont hdiff
          have hc_pos : 0 < c := lt_trans ht₀_pos hc.1
          rw [(hφ_deriv c hc_pos).deriv, hφ_t0, sub_zero] at hmv
          have hgt_c : b < TINT_LEM_00011_rpow c (p - 1) := by
            rw [← ht₀_pm1]
            exact hrp.2.2.2.2.2.2.2 (p - 1) hp1_pos (le_of_lt ht₀_pos) (le_of_lt hc_pos) hc.1
          have hpos_d : 0 < φ t / (t - t₀) := by linarith
          have hden : 0 < t - t₀ := sub_pos.mpr hgt
          exact (div_pos_iff_of_pos_right hden).mp hpos_d
      have hφ_nonneg : 0 ≤ φ a := by
        by_cases h : a = t₀
        · rw [h, hφ_t0]
        · exact le_of_lt (hφ_pos_ne a hap h)
      refine ⟨by dsimp only [φ] at hφ_nonneg; linarith, ?_⟩
      constructor
      · intro heq
        have hφ0 : φ a = 0 := by dsimp only [φ]; linarith
        have hat0 : a = t₀ := by
          by_contra hne
          linarith [hφ_pos_ne a hap hne]
        rw [hat0, ht₀_p]
      · intro hp_eq
        have hat0 : a = t₀ := by
          rw [← ht₀_p] at hp_eq
          exact (hrp.2.2.2.2.2.2.2 p hp0).injOn (le_of_lt hap) (le_of_lt ht₀_pos) hp_eq
        rw [hat0]
        have := hφ_t0
        dsimp only [φ] at this
        linarith

/-- `TINT-LEM-00011` (Parte 4 — Cota de convexidad elemental):
Para todo `p ≥ 1` y `a, b ≥ 0`, `(a + b)^p ≤ 2^(p - 1) · (a^p + b^p)`. -/
theorem TINT_LEM_00011_add_rpow_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    TINT_LEM_00011_rpow (a + b) p ≤
      TINT_LEM_00011_rpow 2 (p - 1) * (TINT_LEM_00011_rpow a p + TINT_LEM_00011_rpow b p) := by
  have hrp := TINT_LEM_00011_rpow_properties
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [sub_self, rpow_one_right (add_nonneg ha hb), rpow_one_right ha, rpow_one_right hb]
    have h20 : TINT_LEM_00011_rpow 2 0 = 1 := by
      unfold TINT_LEM_00011_rpow; rw [if_pos two_pos, zero_mul, exp_zero]
    rw [h20, one_mul]
  · -- Basta probar para `a = 1`, `b = t ∈ [0, 1]`
    have hunit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        TINT_LEM_00011_rpow (1 + t) p ≤
          TINT_LEM_00011_rpow 2 (p - 1) * (1 + TINT_LEM_00011_rpow t p) := by
      intro t ht0 ht1
      let ψ : ℝ → ℝ := fun u =>
        TINT_LEM_00011_rpow 2 (p - 1) * (1 + TINT_LEM_00011_rpow u p) - TINT_LEM_00011_rpow (1 + u) p
      have hψ1 : ψ 1 = 0 := by
        dsimp only [ψ]
        rw [rpow_one_left, show (1 : ℝ) + 1 = 2 by ring]
        have h2 : TINT_LEM_00011_rpow 2 (p - 1) * 2 = TINT_LEM_00011_rpow 2 p := by
          calc TINT_LEM_00011_rpow 2 (p - 1) * 2
              = TINT_LEM_00011_rpow 2 (p - 1) * TINT_LEM_00011_rpow 2 1 := by
                rw [rpow_one_right (by norm_num : (0 : ℝ) ≤ 2)]
            _ = TINT_LEM_00011_rpow 2 ((p - 1) + 1) := (hrp.2.2.2.1 2 (p - 1) 1 two_pos).symm
            _ = TINT_LEM_00011_rpow 2 p := by rw [sub_add_cancel]
        linarith
      have hψ_deriv : ∀ u : ℝ, 0 < u →
          HasDerivAt ψ (p * (TINT_LEM_00011_rpow (2 * u) (p - 1) - TINT_LEM_00011_rpow (1 + u) (p - 1))) u := by
        intro u hu
        have hd1 := ((hrp.2.2.2.2.2.1 u p hu).const_add 1).const_mul (TINT_LEM_00011_rpow 2 (p - 1))
        have hd2 := (hrp.2.2.2.2.2.1 (1 + u) p (by linarith)).comp u ((hasDerivAt_id u).const_add 1)
        have hd := hd1.sub hd2
        have hval : TINT_LEM_00011_rpow 2 (p - 1) * (p * TINT_LEM_00011_rpow u (p - 1)) -
            p * TINT_LEM_00011_rpow (1 + u) (p - 1) * 1 =
            p * (TINT_LEM_00011_rpow (2 * u) (p - 1) - TINT_LEM_00011_rpow (1 + u) (p - 1)) := by
          rw [hrp.2.2.1 2 u (p - 1) (by norm_num) (le_of_lt hu) (by linarith)]; ring
        rwa [hval] at hd
      have hψ_nonneg : 0 ≤ ψ t := by
        rcases eq_or_lt_of_le ht1 with rfl | ht_lt
        · rw [hψ1]
        · have hcont : ContinuousOn ψ (Set.Icc t 1) := by
            refine (ContinuousOn.mul continuousOn_const
              (continuousOn_const.add ((hrp.2.2.2.2.2.2.1 p hp0).mono (fun _ hu => le_trans ht0 hu.1)))).sub ?_
            exact (hrp.2.2.2.2.2.2.1 p hp0).comp (continuousOn_const.add continuousOn_id)
              (fun u hu => Set.mem_Ici.mpr (by linarith [hu.1, ht0]))
          have hdiff : DifferentiableOn ℝ ψ (Set.Ioo t 1) := fun u hu =>
            (hψ_deriv u (lt_of_le_of_lt ht0 hu.1)).differentiableAt.differentiableWithinAt
          obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope ψ ht_lt hcont hdiff
          have hc_pos : 0 < c := lt_of_le_of_lt ht0 hc.1
          rw [(hψ_deriv c hc_pos).deriv, hψ1, zero_sub] at hmv
          have hle_c : TINT_LEM_00011_rpow (2 * c) (p - 1) ≤ TINT_LEM_00011_rpow (1 + c) (p - 1) :=
            (hrp.2.2.2.2.2.2.2 (p - 1) (by linarith)).monotoneOn
              (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith [hc.2])
          have hnonpos : -ψ t / (1 - t) ≤ 0 := by
            rw [← hmv]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp0) (sub_nonpos.mpr hle_c)
          have hden : 0 < 1 - t := sub_pos.mpr ht_lt
          have hneg : -ψ t ≤ 0 := (div_nonpos_iff.mp hnonpos).resolve_left (fun h => by linarith [h.2]) |>.1
          linarith
      dsimp only [ψ] at hψ_nonneg; linarith
    have hcase : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ x →
        TINT_LEM_00011_rpow (x + y) p ≤
          TINT_LEM_00011_rpow 2 (p - 1) * (TINT_LEM_00011_rpow x p + TINT_LEM_00011_rpow y p) := by
      intro x y hx hy hyx
      rcases eq_or_lt_of_le hx with rfl | hxp
      · have hy0 : y = 0 := le_antisymm hyx hy
        rw [hy0, add_zero, rpow_zero_left, add_zero, mul_zero]
      · have h1 := hunit (y / x) (div_nonneg hy (le_of_lt hxp)) ((div_le_one hxp).mpr hyx)
        have hmul := mul_le_mul_of_nonneg_left h1 (rpow_nonneg x p)
        have hlhs : TINT_LEM_00011_rpow x p * TINT_LEM_00011_rpow (1 + y / x) p =
            TINT_LEM_00011_rpow (x + y) p := by
          rw [← hrp.2.2.1 x (1 + y / x) p hx (by positivity) hp0]
          congr 1; field_simp [ne_of_gt hxp]
        have hrhs : TINT_LEM_00011_rpow x p * (TINT_LEM_00011_rpow 2 (p - 1) *
            (1 + TINT_LEM_00011_rpow (y / x) p)) =
            TINT_LEM_00011_rpow 2 (p - 1) * (TINT_LEM_00011_rpow x p + TINT_LEM_00011_rpow y p) := by
          have hy_eq : TINT_LEM_00011_rpow x p * TINT_LEM_00011_rpow (y / x) p = TINT_LEM_00011_rpow y p := by
            rw [← hrp.2.2.1 x (y / x) p hx (div_nonneg hy (le_of_lt hxp)) hp0,
              mul_div_cancel₀ y (ne_of_gt hxp)]
          calc TINT_LEM_00011_rpow x p * (TINT_LEM_00011_rpow 2 (p - 1) * (1 + TINT_LEM_00011_rpow (y / x) p))
              = TINT_LEM_00011_rpow 2 (p - 1) * (TINT_LEM_00011_rpow x p +
                  TINT_LEM_00011_rpow x p * TINT_LEM_00011_rpow (y / x) p) := by ring
            _ = TINT_LEM_00011_rpow 2 (p - 1) * (TINT_LEM_00011_rpow x p + TINT_LEM_00011_rpow y p) := by rw [hy_eq]
        rwa [hlhs, hrhs] at hmul
    rcases le_total b a with hba | hab
    · exact hcase a b ha hb hba
    · rw [add_comm a b, add_comm (TINT_LEM_00011_rpow a p)]; exact hcase b a hb ha hab

/-! ### `TINT-DEF-00034` (§8.2.2): Exponentes conjugados, `‖f‖_p`, `ess sup` y `ℒ^p(μ)` -/

/-- `TINT-DEF-00034`: Exponente `p ∈ [1, ∞]` de la escala `L^p`. -/
inductive TINT_DEF_00034_Exponent : Type
  | fin (p : ℝ) (hp : 1 ≤ p) : TINT_DEF_00034_Exponent
  | infty : TINT_DEF_00034_Exponent

/-- `TINT-DEF-00034`: Exponente conjugado de Hölder `q = p'`. -/
noncomputable def TINT_DEF_00034_conjExponent : TINT_DEF_00034_Exponent → TINT_DEF_00034_Exponent
  | .fin p hp =>
      if h : 1 < p then .fin (p / (p - 1)) (by
        rw [le_div_iff₀ (sub_pos.mpr h)]; linarith)
      else .infty
  | .infty => .fin 1 le_rfl

/-- `TINT-DEF-00034`: Propiedades del exponente conjugado (`1' = ∞`, `∞' = 1`, `1/p + 1/q = 1`
para `1 < p < ∞`, e involutividad `(p')' = p`). -/
theorem TINT_DEF_00034_conj_identity :
    TINT_DEF_00034_conjExponent (.fin 1 le_rfl) = .infty ∧
    TINT_DEF_00034_conjExponent .infty = .fin 1 le_rfl ∧
    (∀ (p : ℝ) (hp : 1 < p),
      let q := p / (p - 1)
      1 < q ∧ p⁻¹ + q⁻¹ = 1 ∧
      TINT_DEF_00034_conjExponent (.fin p (le_of_lt hp)) = .fin q (by rw [le_div_iff₀ (sub_pos.mpr hp)]; linarith)) ∧
    (∀ e : TINT_DEF_00034_Exponent,
      TINT_DEF_00034_conjExponent (TINT_DEF_00034_conjExponent e) = e) := by
  refine ⟨by simp [TINT_DEF_00034_conjExponent], rfl, ?_, ?_⟩
  · intro p hp
    have hpm1 : 0 < p - 1 := sub_pos.mpr hp
    have hp0 : 0 < p := by linarith
    refine ⟨by rw [lt_div_iff₀ hpm1]; linarith, ?_, by simp [TINT_DEF_00034_conjExponent, hp]⟩
    field_simp [ne_of_gt hp0, ne_of_gt hpm1]; ring
  · intro e
    cases e with
    | infty => simp [TINT_DEF_00034_conjExponent]
    | fin p hp =>
      by_cases h1 : 1 < p
      · have hq1 : 1 < p / (p - 1) := by rw [lt_div_iff₀ (sub_pos.mpr h1)]; linarith
        have hback : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
          have hpm1 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr h1)
          field_simp [hpm1]; ring
        simp only [TINT_DEF_00034_conjExponent, dif_pos h1, dif_pos hq1]
        congr 1
      · have hp_eq : p = 1 := le_antisymm (not_lt.mp h1) hp
        subst hp_eq
        simp [TINT_DEF_00034_conjExponent]

/-- `TINT-DEF-00034`: Potencia positiva `u^p` en `[0, +∞]` con `(+∞)^p := +∞`. -/
noncomputable def TINT_DEF_00034_nnPow (u : TINT_DEF_00015_NNExtReal) (p : ℝ) (_hp : 0 < p) :
    TINT_DEF_00015_NNExtReal :=
  match u with
  | .finite r _ => .finite (TINT_LEM_00011_rpow r p) (rpow_nonneg r p)
  | .posInf => .posInf

/-- `TINT-DEF-00034`: Supremo esencial `ess sup_X |f| ∈ [0, +∞]`. -/
noncomputable def TINT_DEF_00034_essSup {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_ExtReal) : TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnInf
    { c : TINT_DEF_00015_NNExtReal | ∃ (m : ℝ) (hm : 0 ≤ m),
        c = .finite m hm ∧ μ { x : X | .finite m hm < extAbs (f x) } = 0 }

/-- `TINT-DEF-00034`: Seminorma `‖f‖_p ∈ [0, +∞]` para todo exponente `p ∈ [1, ∞]`. -/
noncomputable def TINT_DEF_00034_lpNorm {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    (f : X → TINT_DEF_00015_ExtReal) : TINT_DEF_00015_NNExtReal :=
  match e with
  | .fin p hp =>
      TINT_DEF_00034_nnPow
        (TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p (by linarith)))
        (1 / p) (by positivity)
  | .infty => TINT_DEF_00034_essSup μ f

/-- `TINT-DEF-00034`: Pertenencia `f ∈ ℒ^p(X, ℳ, μ)` (`ℳ`-medible y `‖f‖_p < +∞`). -/
def TINT_DEF_00034_InLp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    (f : X → TINT_DEF_00015_ExtReal) : Prop :=
  TINT_DEF_00023_ExtMeasurable M f ∧ TINT_DEF_00034_lpNorm μ e f < posInf

/-- `TINT-DEF-00034`: Pertenencia `f ∈ ℒ^∞(X, ℳ, μ)`. -/
def TINT_DEF_00034_InLInf {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_ExtReal) : Prop :=
  TINT_DEF_00034_InLp μ .infty f

/-! ### Auxiliares para `nnPow` y medibilidad de `|f|^p` -/

lemma nnPow_mono {u v : TINT_DEF_00015_NNExtReal} {p : ℝ} (hp : 0 < p) (huv : u ≤ v) :
    TINT_DEF_00034_nnPow u p hp ≤ TINT_DEF_00034_nnPow v p hp := by
  cases u with
  | posInf =>
    cases v with
    | posInf => exact le_rfl
    | finite _ _ => exact False.elim huv
  | finite ru hru =>
    cases v with
    | posInf => exact le_posInf _
    | finite rv hrv =>
      exact (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 p hp).monotoneOn hru hrv huv

lemma nnPow_zero {p : ℝ} (hp : 0 < p) : TINT_DEF_00034_nnPow 0 p hp = 0 := by
  show TINT_DEF_00034_nnPow (.finite 0 le_rfl) p hp = .finite 0 le_rfl
  simp [TINT_DEF_00034_nnPow, rpow_zero_left]

lemma nnPow_one {p : ℝ} (hp : 0 < p) : TINT_DEF_00034_nnPow 1 p hp = 1 := by
  show TINT_DEF_00034_nnPow (.finite 1 zero_le_one) p hp = .finite 1 zero_le_one
  simp [TINT_DEF_00034_nnPow, rpow_one_left]

lemma nnPow_eq_zero_iff (u : TINT_DEF_00015_NNExtReal) {p : ℝ} (hp : 0 < p) :
    TINT_DEF_00034_nnPow u p hp = 0 ↔ u = 0 := by
  cases u with
  | posInf => simp [TINT_DEF_00034_nnPow]
  | finite r hr =>
    constructor
    · intro h
      have h0 : TINT_LEM_00011_rpow r p = 0 := by
        have h' := congrArg TINT_DEF_00015_NNExtReal.toReal h
        exact h'
      rcases eq_or_lt_of_le hr with rfl | hpos
      · rfl
      · linarith [rpow_pos_of_pos hpos p]
    · intro h; rw [h, nnPow_zero]

lemma nnPow_lt_posInf_iff (u : TINT_DEF_00015_NNExtReal) {p : ℝ} (hp : 0 < p) :
    TINT_DEF_00034_nnPow u p hp < posInf ↔ u < posInf := by
  cases u with
  | posInf => simp [TINT_DEF_00034_nnPow]
  | finite r hr => exact ⟨fun _ => trivial, fun _ => trivial⟩

lemma nnPow_mul (u v : TINT_DEF_00015_NNExtReal) {p : ℝ} (hp : 0 < p) :
    TINT_DEF_00034_nnPow (u * v) p hp = TINT_DEF_00034_nnPow u p hp * TINT_DEF_00034_nnPow v p hp := by
  cases u with
  | finite ru hru =>
    cases v with
    | finite rv hrv =>
      apply ext_finite
      show TINT_LEM_00011_rpow (ru * rv) p = TINT_LEM_00011_rpow ru p * TINT_LEM_00011_rpow rv p
      exact TINT_LEM_00011_rpow_properties.2.2.1 ru rv p hru hrv hp
    | posInf =>
      rcases eq_or_lt_of_le hru with rfl | hpos
      · have h0 : (.finite 0 le_rfl : TINT_DEF_00015_NNExtReal) = 0 := rfl
        rw [h0, zero_mul, nnPow_zero, zero_mul]
      · rw [finite_mul_posInf_of_pos hpos]
        simp only [TINT_DEF_00034_nnPow]
        exact (finite_mul_posInf_of_pos (rpow_pos_of_pos hpos p)).symm
  | posInf =>
    cases v with
    | finite rv hrv =>
      rcases eq_or_lt_of_le hrv with rfl | hpos
      · have h0 : (.finite 0 le_rfl : TINT_DEF_00015_NNExtReal) = 0 := rfl
        rw [h0, mul_zero, nnPow_zero, mul_zero]
      · rw [mul_comm, finite_mul_posInf_of_pos hpos]
        simp only [TINT_DEF_00034_nnPow]
        rw [mul_comm, finite_mul_posInf_of_pos (rpow_pos_of_pos hpos p)]
    | posInf => simp [TINT_DEF_00034_nnPow]

lemma nnPow_nnPow (u : TINT_DEF_00015_NNExtReal) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    TINT_DEF_00034_nnPow (TINT_DEF_00034_nnPow u p hp) q hq =
      TINT_DEF_00034_nnPow u (p * q) (mul_pos hp hq) := by
  cases u with
  | posInf => simp [TINT_DEF_00034_nnPow]
  | finite r hr =>
    apply ext_finite
    show TINT_LEM_00011_rpow (TINT_LEM_00011_rpow r p) q = TINT_LEM_00011_rpow r (p * q)
    exact TINT_LEM_00011_rpow_properties.2.2.2.2.1 r p q hr hp hq

lemma nnPow_one_right (u : TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00034_nnPow u 1 zero_lt_one = u := by
  cases u with
  | posInf => rfl
  | finite r hr =>
    apply ext_finite
    exact rpow_one_right hr

lemma extAbs_fin (r : ℝ) : extAbs (.finite r) = ofReal |r| :=
  Chapter6.DominatedConvergence.extAbs_finite r

lemma nnPow_inv_cancel (u : TINT_DEF_00015_NNExtReal) {p : ℝ} (hp : 0 < p) :
    TINT_DEF_00034_nnPow (TINT_DEF_00034_nnPow u (1 / p) (by positivity)) p hp = u := by
  cases u with
  | posInf => rfl
  | finite r hr =>
    apply ext_finite
    show TINT_LEM_00011_rpow (TINT_LEM_00011_rpow r (1 / p)) p = r
    rw [TINT_LEM_00011_rpow_properties.2.2.2.2.1 r (1 / p) p hr (by positivity) hp,
      one_div_mul_cancel (ne_of_gt hp), rpow_one_right hr]

lemma nnPow_congr_exp (u : TINT_DEF_00015_NNExtReal) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p = q) :
    TINT_DEF_00034_nnPow u p hp = TINT_DEF_00034_nnPow u q hq := by
  subst h; rfl

lemma nn_add_le_add {a b c d : TINT_DEF_00015_NNExtReal} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := by
  cases a with
  | posInf =>
    cases b with
    | posInf =>
      cases c <;> cases d <;> exact le_posInf _
    | finite _ _ => exact False.elim h1
  | finite ra _ =>
    cases b with
    | posInf =>
      cases c <;> cases d <;> exact le_posInf _
    | finite rb _ =>
      cases c with
      | posInf =>
        cases d with
        | posInf => exact le_posInf _
        | finite _ _ => exact False.elim h2
      | finite rc _ =>
        cases d with
        | posInf => exact le_posInf _
        | finite rd _ =>
          show ra + rc ≤ rb + rd
          exact add_le_add h1 h2

lemma nn_mul_le_mul_left (c : TINT_DEF_00015_NNExtReal) {a b : TINT_DEF_00015_NNExtReal} (h : a ≤ b) :
    c * a ≤ c * b := by
  cases c with
  | posInf =>
    cases a with
    | posInf =>
      cases b with
      | posInf => exact le_rfl
      | finite _ _ => exact False.elim h
    | finite ra hra =>
      rcases eq_or_lt_of_le hra with rfl | hpos
      · have h0 : (.finite 0 le_rfl : TINT_DEF_00015_NNExtReal) = 0 := rfl
        rw [h0, mul_zero]; exact zero_le _
      · cases b with
        | posInf => exact le_posInf _
        | finite rb hrb =>
          have hposb : 0 < rb := lt_of_lt_of_le hpos h
          rw [mul_comm, finite_mul_posInf_of_pos hpos, mul_comm, finite_mul_posInf_of_pos hposb]
  | finite rc hrc =>
    rcases eq_or_lt_of_le hrc with rfl | hposc
    · have h0 : (.finite 0 le_rfl : TINT_DEF_00015_NNExtReal) = 0 := rfl
      rw [h0, zero_mul, zero_mul]
    · cases a with
      | posInf =>
        cases b with
        | posInf => exact le_rfl
        | finite _ _ => exact False.elim h
      | finite ra hra =>
        cases b with
        | posInf => rw [finite_mul_posInf_of_pos hposc]; exact le_posInf _
        | finite rb hrb =>
          rw [finite_mul_finite, finite_mul_finite]
          show rc * ra ≤ rc * rb
          exact mul_le_mul_of_nonneg_left h hrc

lemma nnMeasurable_nnPow {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {g : X → TINT_DEF_00015_NNExtReal} (hg : TINT_DEF_00023_NNMeasurable M g)
    {p : ℝ} (hp : 0 < p) :
    TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (g x) p hp) := by
  intro c
  by_cases hc : c < 0
  · have heq : { x : X | TINT_DEF_00015_ExtReal.finite c < (TINT_DEF_00034_nnPow (g x) p hp).toExtReal } =
        Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      cases hgx : g x with
      | posInf => trivial
      | finite r hr =>
        show c < TINT_LEM_00011_rpow r p
        exact lt_of_lt_of_le hc (rpow_nonneg r p)
    rw [heq]; exact M.univ_mem
  · push Not at hc
    have heq : { x : X | TINT_DEF_00015_ExtReal.finite c < (TINT_DEF_00034_nnPow (g x) p hp).toExtReal } =
        { x : X | TINT_DEF_00015_ExtReal.finite (TINT_LEM_00011_rpow c (1 / p)) < (g x).toExtReal } := by
      ext x
      simp only [Set.mem_setOf_eq]
      cases hgx : g x with
      | posInf => exact ⟨fun _ => trivial, fun _ => trivial⟩
      | finite r hr =>
        change c < TINT_LEM_00011_rpow r p ↔ TINT_LEM_00011_rpow c (1 / p) < r
        have hcp : TINT_LEM_00011_rpow (TINT_LEM_00011_rpow c (1 / p)) p = c := by
          rw [TINT_LEM_00011_rpow_properties.2.2.2.2.1 c (1 / p) p hc (by positivity) hp,
            one_div_mul_cancel (ne_of_gt hp), rpow_one_right hc]
        have hstrict := TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 p hp
        constructor
        · intro hlt
          by_contra hle; push Not at hle
          have h1 := hstrict.monotoneOn (Set.mem_Ici.mpr hr) (Set.mem_Ici.mpr (rpow_nonneg c (1 / p))) hle
          rw [hcp] at h1; linarith
        · intro hlt
          have h1 := hstrict (Set.mem_Ici.mpr (rpow_nonneg c (1 / p))) (Set.mem_Ici.mpr hr) hlt
          dsimp only at h1
          rwa [hcp] at h1
    rw [heq]; exact hg _

lemma nnMeasurable_extAbs {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00023_ExtMeasurable M f) :
    TINT_DEF_00023_NNMeasurable M (fun x => extAbs (f x)) :=
  (TINT_PRO_00030_algebra M hf hf).2.2.2.1

lemma nnMeasurable_extAbs_pow {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00023_ExtMeasurable M f)
    {p : ℝ} (hp : 0 < p) :
    TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp) :=
  nnMeasurable_nnPow (nnMeasurable_extAbs hf) hp

lemma nnMeasurable_congr {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → TINT_DEF_00015_NNExtReal} (hf : TINT_DEF_00023_NNMeasurable M f)
    (hfg : ∀ x, f x = g x) : TINT_DEF_00023_NNMeasurable M g := by
  have heq : f = g := funext hfg
  rwa [← heq]

lemma extMeasurable_congr {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00023_ExtMeasurable M f)
    (hfg : ∀ x, f x = g x) : TINT_DEF_00023_ExtMeasurable M g := by
  have heq : f = g := funext hfg
  rwa [← heq]

lemma nnMeasurable_const {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (c : TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00023_NNMeasurable M (fun _ : X => c) :=
  extMeasurable_const M c.toExtReal

lemma measure_union_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A B : Set X} (hA : A ∈ M.sets) (hB : B ∈ M.sets) :
    μ (A ∪ B) ≤ μ A + μ B := by
  have h1 := TINT_PRO_00026_union_disjoint μ hA (M.sdiff_mem hB hA) disjoint_sdiff_self_right
  rw [Set.union_sdiff_self] at h1
  rw [h1]
  exact nn_add_le_add le_rfl (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hB hA) hB Set.sdiff_subset).2.1

lemma nnMeasurable_gt_set {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {g : X → TINT_DEF_00015_NNExtReal} (hg : TINT_DEF_00023_NNMeasurable M g)
    {m : ℝ} (hm : 0 ≤ m) :
    { x : X | .finite m hm < g x } ∈ M.sets := by
  have heq : { x : X | .finite m hm < g x } =
      { x : X | TINT_DEF_00015_ExtReal.finite m < (g x).toExtReal } := by
    ext x; simp only [Set.mem_setOf_eq]
    cases g x with
    | posInf => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | finite _ _ => rfl
  rw [heq]; exact hg m

/-! ### `TINT-PRO-00037` (§8.2.3): Finitud `μ`-c.t.p., representante real y `ess sup` -/

/-- `TINT-PRO-00037`: Representante real `f̃(x) := f(x)` si `|f(x)| < +∞` y `0` si `|f(x)| = +∞`. -/
def TINT_PRO_00037_realRep {X : Type*} (f : X → TINT_DEF_00015_ExtReal) (x : X) : ℝ :=
  extToReal (f x)

/-- `TINT-PRO-00037` (Parte 2a): Si `ess sup |f| < +∞`, entonces `|f(x)| ≤ ess sup |f|` `μ`-c.t.p. -/
theorem TINT_PRO_00037_essSup_ae_bound {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable M f) (hfin : TINT_DEF_00034_essSup μ f < posInf) :
    TINT_DEF_00027_AlmostEverywhere μ (fun x => extAbs (f x) ≤ TINT_DEF_00034_essSup μ f) := by
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  let E : ℕ → Set X := fun k =>
    { x : X | .finite (m₀ + 1 / ((k + 1 : ℕ) : ℝ)) (by positivity) < extAbs (f x) }
  have hE_meas : ∀ k, E k ∈ M.sets := fun k =>
    nnMeasurable_gt_set (nnMeasurable_extAbs hf) (by positivity)
  have hE_zero : ∀ k, μ (E k) = 0 := fun k => by
    have hlt : TINT_DEF_00034_essSup μ f < .finite (m₀ + 1 / ((k + 1 : ℕ) : ℝ)) (by positivity) := by
      rw [hm₀_eq]
      show m₀ < m₀ + 1 / ((k + 1 : ℕ) : ℝ)
      linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity]
    obtain ⟨c, ⟨m, hm, rfl, hμm⟩, hcm⟩ := exists_lt_of_nnInf_lt hlt
    have hsub : E k ⊆ { x : X | .finite m hm < extAbs (f x) } := fun x hx => lt_trans hcm hx
    have hmeas_m : { x : X | .finite m hm < extAbs (f x) } ∈ M.sets :=
      nnMeasurable_gt_set (nnMeasurable_extAbs hf) hm
    exact le_antisymm (le_trans (TINT_PRO_00026_mono_and_sdiff μ (hE_meas k) hmeas_m hsub).2.1
      (le_of_eq hμm)) (zero_le _)
  let N : Set X := ⋃ k : ℕ, E k
  have hN_meas : N ∈ M.sets := M.iUnion_mem E hE_meas
  have hN_zero : μ N = 0 := by
    have hsub := TINT_PRO_00026_countable_subadditivity μ E hE_meas
    have hser : TINT_DEF_00016_extSeries (fun k => μ (E k)) = 0 := by
      simp_rw [hE_zero]; exact TINT_DEF_00016_extSeries_zero
    exact le_antisymm (hser ▸ hsub) (zero_le _)
  refine ⟨N, hN_meas, hN_zero, fun x hx => ?_⟩
  rw [hm₀_eq]
  cases hfx : extAbs (f x) with
  | posInf =>
    exfalso; apply hx; refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    show .finite (m₀ + 1 / ((0 + 1 : ℕ) : ℝ)) _ < extAbs (f x)
    rw [hfx]; trivial
  | finite r hr =>
    rw [hfx]
    show r ≤ m₀
    by_contra hgt; push Not at hgt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    apply hx; refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    show .finite (m₀ + 1 / ((k + 1 : ℕ) : ℝ)) _ < extAbs (f x)
    rw [hfx]
    show m₀ + 1 / ((k + 1 : ℕ) : ℝ) < r
    push_cast; linarith

/-- `TINT-PRO-00037` (Parte 2b): Si `|f| ≤ M` `μ`-c.t.p. (`M ≥ 0`), entonces `ess sup |f| ≤ M`. -/
theorem TINT_PRO_00037_essSup_le_of_ae_bound {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable M f) {m : ℝ} (hm : 0 ≤ m)
    (hae : TINT_DEF_00027_AlmostEverywhere μ (fun x => extAbs (f x) ≤ .finite m hm)) :
    TINT_DEF_00034_essSup μ f ≤ .finite m hm := by
  obtain ⟨N, hNm, hN0, hle⟩ := hae
  have hsub : { x : X | .finite m hm < extAbs (f x) } ⊆ N := fun x hx => by
    by_contra hxN
    exact not_lt.mpr (hle x hxN) hx
  have hmeas : { x : X | .finite m hm < extAbs (f x) } ∈ M.sets :=
    nnMeasurable_gt_set (nnMeasurable_extAbs hf) hm
  have hμ0 : μ { x : X | .finite m hm < extAbs (f x) } = 0 :=
    le_antisymm (le_trans (TINT_PRO_00026_mono_and_sdiff μ hmeas hNm hsub).2.1 (le_of_eq hN0)) (zero_le _)
  exact nnInf_le ⟨m, hm, rfl, hμ0⟩

/-- `TINT-PRO-00037` (Parte 3): Homogeneidad, invarianza `μ`-c.t.p. y caracterización del cero. -/
theorem TINT_PRO_00037_homog_ae_zero {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    (∀ (f g : X → TINT_DEF_00015_ExtReal),
      TINT_DEF_00023_ExtMeasurable M f → TINT_DEF_00023_ExtMeasurable M g →
      TINT_DEF_00027_AlmostEverywhere μ (fun x => f x = g x) →
      TINT_DEF_00034_lpNorm μ e f = TINT_DEF_00034_lpNorm μ e g) ∧
    (∀ (c : ℝ) (f : X → TINT_DEF_00015_ExtReal),
      TINT_DEF_00023_ExtMeasurable M f →
      TINT_DEF_00034_lpNorm μ e (fun x => TINT_CNV_00002_mulMeasure (.finite c) (f x)) =
        ofReal |c| * TINT_DEF_00034_lpNorm μ e f) ∧
    (∀ (f : X → TINT_DEF_00015_ExtReal),
      TINT_DEF_00023_ExtMeasurable M f →
      (TINT_DEF_00034_lpNorm μ e f = 0 ↔
        TINT_DEF_00027_AlmostEverywhere μ (fun x => f x = .finite 0))) := by
  have hae_inv : ∀ (f g : X → TINT_DEF_00015_ExtReal),
      TINT_DEF_00023_ExtMeasurable M f → TINT_DEF_00023_ExtMeasurable M g →
      TINT_DEF_00027_AlmostEverywhere μ (fun x => f x = g x) →
      TINT_DEF_00034_lpNorm μ e f = TINT_DEF_00034_lpNorm μ e g := by
    intro f g hf hg hfg
    cases e with
    | fin p hp =>
      dsimp only [TINT_DEF_00034_lpNorm]
      congr 1
      exact (TINT_PRO_00032_ae_invariance μ).2 (ae_mono hfg fun x hx => by rw [hx])
    | infty =>
      unfold TINT_DEF_00034_lpNorm TINT_DEF_00034_essSup
      apply congrArg TINT_PRO_00023_nnInf
      ext c
      simp only [Set.mem_setOf_eq]
      obtain ⟨N, hNm, hN0, hfgN⟩ := hfg
      have hset_eq : ∀ (m : ℝ) (hm : 0 ≤ m),
          μ { x : X | .finite m hm < extAbs (f x) } = 0 ↔
          μ { x : X | .finite m hm < extAbs (g x) } = 0 := fun m hm => by
        have hmf : { x : X | .finite m hm < extAbs (f x) } ∈ M.sets :=
          nnMeasurable_gt_set (nnMeasurable_extAbs hf) hm
        have hmg : { x : X | .finite m hm < extAbs (g x) } ∈ M.sets :=
          nnMeasurable_gt_set (nnMeasurable_extAbs hg) hm
        constructor
        · intro h0
          have hsub : { x : X | .finite m hm < extAbs (g x) } ⊆
              { x : X | .finite m hm < extAbs (f x) } ∪ N := fun x hx => by
            by_cases hxN : x ∈ N
            · exact Or.inr hxN
            · exact Or.inl (by dsimp only [Set.mem_setOf_eq] at hx ⊢; rwa [hfgN x hxN])
          have hle := (TINT_PRO_00026_mono_and_sdiff μ hmg (M.union_mem hmf hNm) hsub).2.1
          have hunion := measure_union_le μ hmf hNm
          rw [h0, hN0, add_zero] at hunion
          exact le_antisymm (le_trans hle hunion) (zero_le _)
        · intro h0
          have hsub : { x : X | .finite m hm < extAbs (f x) } ⊆
              { x : X | .finite m hm < extAbs (g x) } ∪ N := fun x hx => by
            by_cases hxN : x ∈ N
            · exact Or.inr hxN
            · exact Or.inl (by dsimp only [Set.mem_setOf_eq] at hx ⊢; rwa [← hfgN x hxN])
          have hle := (TINT_PRO_00026_mono_and_sdiff μ hmf (M.union_mem hmg hNm) hsub).2.1
          have hunion := measure_union_le μ hmg hNm
          rw [h0, hN0, add_zero] at hunion
          exact le_antisymm (le_trans hle hunion) (zero_le _)
      exact exists_congr fun m => exists_congr fun hm => and_congr_right fun _ => hset_eq m hm
  have habs_mul : ∀ (c : ℝ) (u : TINT_DEF_00015_ExtReal),
      extAbs (TINT_CNV_00002_mulMeasure (.finite c) u) = ofReal |c| * extAbs u := by
    intro c u
    by_cases hc : c = 0
    · subst hc
      have h0 : TINT_CNV_00002_mulMeasure (.finite 0) u = .finite 0 := by
        cases u <;> simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      rw [h0, abs_zero, extAbs_fin, abs_zero]
      have hz : ofReal (0 : ℝ) = 0 := ext_finite (by simp)
      rw [hz, zero_mul]
    · cases u with
      | finite r =>
        show extAbs (.finite (c * r)) = ofReal |c| * extAbs (.finite r)
        rw [extAbs_fin, extAbs_fin,
          ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _),
          ofReal_of_nonneg (abs_nonneg _)]
        apply ext_finite; exact abs_mul c r
      | posInf =>
        have hpos : 0 < |c| := abs_pos.mpr hc
        rw [ofReal_of_nonneg (abs_nonneg c)]
        show extAbs (TINT_CNV_00002_mulMeasure (.finite c) .posInf) =
          .finite |c| (abs_nonneg c) * posInf
        rw [finite_mul_posInf_of_pos hpos]
        rcases lt_or_gt_of_ne hc with hlt | hgt
        · have h1 : TINT_CNV_00002_mulMeasure (.finite c) .posInf = .negInf := by
            simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, hlt, not_lt.mpr (le_of_lt hlt)]
          rw [h1]; rfl
        · have h1 : TINT_CNV_00002_mulMeasure (.finite c) .posInf = .posInf := by
            simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, hgt]
          rw [h1]; rfl
      | negInf =>
        have hpos : 0 < |c| := abs_pos.mpr hc
        rw [ofReal_of_nonneg (abs_nonneg c)]
        show extAbs (TINT_CNV_00002_mulMeasure (.finite c) .negInf) =
          .finite |c| (abs_nonneg c) * posInf
        rw [finite_mul_posInf_of_pos hpos]
        rcases lt_or_gt_of_ne hc with hlt | hgt
        · have h1 : TINT_CNV_00002_mulMeasure (.finite c) .negInf = .posInf := by
            simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, hlt, not_lt.mpr (le_of_lt hlt)]
          rw [h1]; rfl
        · have h1 : TINT_CNV_00002_mulMeasure (.finite c) .negInf = .negInf := by
            simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, hgt]
          rw [h1]; rfl
  have hhom : ∀ (c : ℝ) (f : X → TINT_DEF_00015_ExtReal),
      TINT_DEF_00023_ExtMeasurable M f →
      TINT_DEF_00034_lpNorm μ e (fun x => TINT_CNV_00002_mulMeasure (.finite c) (f x)) =
        ofReal |c| * TINT_DEF_00034_lpNorm μ e f := by
    intro c f hf
    by_cases hc : c = 0
    · subst hc
      have h0f : (fun x => TINT_CNV_00002_mulMeasure (.finite 0) (f x)) = fun _ => .finite 0 := by
        funext x; cases f x <;> simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      rw [h0f, abs_zero]
      have hz : ofReal (0 : ℝ) = 0 := ext_finite (by simp)
      rw [hz, zero_mul]
      cases e with
      | fin p hp =>
        have hp0 : 0 < p := by linarith
        dsimp only [TINT_DEF_00034_lpNorm]
        have hfun : (fun _ : X => TINT_DEF_00034_nnPow (extAbs (.finite (0 : ℝ))) p hp0) = fun _ => 0 := by
          funext _; rw [extAbs_fin, abs_zero, hz, nnPow_zero]
        rw [hfun]
        have hint0 : TINT_DEF_00026_nnIntegral μ (fun _ => (0 : TINT_DEF_00015_NNExtReal)) = 0 := by
          have := (TINT_PRO_00032_mono_homog_null μ (fun _ => (0 : TINT_DEF_00015_NNExtReal))
            (fun _ => (0 : TINT_DEF_00015_NNExtReal))).2.2.1 0 le_rfl
          have hz_mul : (fun _ : X => ofReal (0 : ℝ) * (0 : TINT_DEF_00015_NNExtReal)) = fun _ => 0 := by
            funext _; rw [mul_zero]
          rw [hz_mul, hz, zero_mul] at this
          exact this
        rw [hint0, nnPow_zero]
      | infty =>
        dsimp only [TINT_DEF_00034_lpNorm, TINT_DEF_00034_essSup]
        apply le_antisymm _ (zero_le _)
        refine nnInf_le ⟨0, le_rfl, rfl, ?_⟩
        have hempty : { _x : X | (.finite 0 le_rfl : TINT_DEF_00015_NNExtReal) < extAbs (.finite (0 : ℝ)) } = ∅ := by
          ext _
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rw [extAbs_fin, abs_zero, hz]
          exact lt_irrefl _
        rw [hempty, μ.empty]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      cases e with
      | fin p hp =>
        have hp0 : 0 < p := by linarith
        dsimp only [TINT_DEF_00034_lpNorm]
        have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (TINT_CNV_00002_mulMeasure (.finite c) (f x))) p hp0) =
            fun x => ofReal (TINT_LEM_00011_rpow |c| p) * TINT_DEF_00034_nnPow (extAbs (f x)) p hp0 := by
          funext x
          rw [habs_mul, nnPow_mul]
          congr 1
          rw [ofReal_of_nonneg (abs_nonneg c), ofReal_of_nonneg (rpow_nonneg |c| p)]; rfl
        rw [hrew, (TINT_PRO_00032_mono_homog_null μ
          (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0)
          (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0)).2.2.1
          (TINT_LEM_00011_rpow |c| p) (rpow_nonneg |c| p), nnPow_mul]
        congr 1
        rw [ofReal_of_nonneg (rpow_nonneg |c| p), ofReal_of_nonneg (abs_nonneg c)]
        apply ext_finite
        show TINT_LEM_00011_rpow (TINT_LEM_00011_rpow |c| p) (1 / p) = |c|
        rw [TINT_LEM_00011_rpow_properties.2.2.2.2.1 |c| p (1 / p) (abs_nonneg c) hp0 (by positivity),
          mul_one_div_cancel (ne_of_gt hp0), rpow_one_right (abs_nonneg c)]
      | infty =>
        have hcf_meas : TINT_DEF_00023_ExtMeasurable M (fun x => TINT_CNV_00002_mulMeasure (.finite c) (f x)) :=
          extMeasurable_smul hf c
        unfold TINT_DEF_00034_lpNorm
        apply le_antisymm
        · by_cases hfin : TINT_DEF_00034_essSup μ f < posInf
          · obtain ⟨m, hm, hmeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
            have hae := TINT_PRO_00037_essSup_ae_bound μ hf hfin
            rw [hmeq] at hae ⊢
            rw [ofReal_of_nonneg (abs_nonneg c)]
            have hmul_eq : (TINT_DEF_00015_NNExtReal.finite |c| (abs_nonneg c)) * (.finite m hm) =
                .finite (|c| * m) (mul_nonneg (abs_nonneg c) hm) := finite_mul_finite _ _ _ _
            rw [hmul_eq]
            refine TINT_PRO_00037_essSup_le_of_ae_bound μ hcf_meas (mul_nonneg (abs_nonneg c) hm) ?_
            refine ae_mono hae fun x hx => ?_
            rw [habs_mul, ofReal_of_nonneg (abs_nonneg c), ← hmul_eq]
            exact nn_mul_le_mul_left _ hx
          · have hinf : TINT_DEF_00034_essSup μ f = posInf := by
              cases h : TINT_DEF_00034_essSup μ f with
              | posInf => rfl
              | finite _ _ => exfalso; exact hfin (by rw [h]; trivial)
            rw [hinf, ofReal_of_nonneg (abs_nonneg c), finite_mul_posInf_of_pos hcpos]
            exact le_posInf _
        · by_cases hfin : TINT_DEF_00034_essSup μ (fun x => TINT_CNV_00002_mulMeasure (.finite c) (f x)) < posInf
          · obtain ⟨m, hm, hmeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
            have hae := TINT_PRO_00037_essSup_ae_bound μ hcf_meas hfin
            rw [hmeq] at hae ⊢
            have hdiv : TINT_DEF_00034_essSup μ f ≤ .finite (m / |c|) (div_nonneg hm (le_of_lt hcpos)) := by
              refine TINT_PRO_00037_essSup_le_of_ae_bound μ hf (div_nonneg hm (le_of_lt hcpos)) ?_
              refine ae_mono hae fun x hx => ?_
              rw [habs_mul, ofReal_of_nonneg (abs_nonneg c)] at hx
              cases hfx : extAbs (f x) with
              | posInf =>
                rw [hfx, finite_mul_posInf_of_pos hcpos] at hx
                exact False.elim hx
              | finite r hr =>
                rw [hfx] at hx
                change |c| * r ≤ m at hx
                change r ≤ m / |c|
                exact (le_div_iff₀ hcpos).mpr (by linarith)
            calc ofReal |c| * TINT_DEF_00034_essSup μ f
                ≤ ofReal |c| * .finite (m / |c|) (div_nonneg hm (le_of_lt hcpos)) :=
                  nn_mul_le_mul_left _ hdiv
              _ = .finite m hm := by
                  rw [ofReal_of_nonneg (abs_nonneg c), finite_mul_finite]
                  apply ext_finite; exact mul_div_cancel₀ m (ne_of_gt hcpos)
          · have hinf : TINT_DEF_00034_essSup μ (fun x => TINT_CNV_00002_mulMeasure (.finite c) (f x)) = posInf := by
              cases h : TINT_DEF_00034_essSup μ (fun x => TINT_CNV_00002_mulMeasure (.finite c) (f x)) with
              | posInf => rfl
              | finite _ _ => exfalso; exact hfin (by rw [h]; trivial)
            rw [hinf]; exact le_posInf _
  have hzero : ∀ (f : X → TINT_DEF_00015_ExtReal),
      TINT_DEF_00023_ExtMeasurable M f →
      (TINT_DEF_00034_lpNorm μ e f = 0 ↔
        TINT_DEF_00027_AlmostEverywhere μ (fun x => f x = .finite 0)) := by
    intro f hf
    constructor
    · intro h0
      cases e with
      | fin p hp =>
        have hp0 : 0 < p := by linarith
        unfold TINT_DEF_00034_lpNorm at h0
        rw [nnPow_eq_zero_iff] at h0
        have hae := (TINT_PRO_00032_zero_and_finite_ae μ (nnMeasurable_extAbs_pow hf hp0)).1.mp h0
        refine ae_mono hae fun x hx => ?_
        rw [nnPow_eq_zero_iff] at hx
        cases hfx : f x with
        | negInf => simp [hfx, extAbs] at hx
        | posInf => simp [hfx, extAbs] at hx
        | finite r =>
          rw [hfx, extAbs_fin, ofReal_of_nonneg (abs_nonneg r)] at hx
          have hr : |r| = 0 := congrArg TINT_DEF_00015_NNExtReal.toReal hx
          rw [abs_eq_zero.mp hr]
      | infty =>
        have hfin : TINT_DEF_00034_essSup μ f < posInf := by rw [show TINT_DEF_00034_essSup μ f = 0 from h0]; trivial
        have hae := TINT_PRO_00037_essSup_ae_bound μ hf hfin
        rw [show TINT_DEF_00034_essSup μ f = 0 from h0] at hae
        refine ae_mono hae fun x hx => ?_
        have hx0 : extAbs (f x) = 0 := le_antisymm hx (zero_le _)
        cases hfx : f x with
        | negInf => simp [hfx, extAbs] at hx0
        | posInf => simp [hfx, extAbs] at hx0
        | finite r =>
          rw [hfx, extAbs_fin, ofReal_of_nonneg (abs_nonneg r)] at hx0
          have hr : |r| = 0 := congrArg TINT_DEF_00015_NNExtReal.toReal hx0
          rw [abs_eq_zero.mp hr]
    · intro hae
      have hz_meas : TINT_DEF_00023_ExtMeasurable M (fun _ : X => TINT_DEF_00015_ExtReal.finite 0) :=
        extMeasurable_const M (.finite 0)
      rw [hae_inv f (fun _ => .finite 0) hf hz_meas hae]
      have hmul0 := hhom 0 (fun _ => .finite 0) hz_meas
      have h0f : (fun _ : X => TINT_CNV_00002_mulMeasure (.finite 0) (.finite 0)) = fun _ => .finite 0 := by
        funext _; simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      rw [h0f, abs_zero] at hmul0
      have hz : ofReal (0 : ℝ) = 0 := ext_finite (by simp)
      rw [hz, zero_mul] at hmul0
      exact hmul0
  exact ⟨hae_inv, hhom, hzero⟩

/-- `TINT-PRO-00037` (Parte 1): Finitud `μ`-c.t.p. y representante real `f̃` para toda `f ∈ ℒ^p(μ)`. -/
theorem TINT_PRO_00037_finite_ae_and_realRep {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {e : TINT_DEF_00034_Exponent} {f : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00034_InLp μ e f) :
    μ { x : X | extAbs (f x) = posInf } = 0 ∧
    TINT_DEF_00023_RealMeasurable M (TINT_PRO_00037_realRep f) ∧
    TINT_DEF_00027_AlmostEverywhere μ (fun x => ofRealFun (TINT_PRO_00037_realRep f) x = f x) ∧
    TINT_DEF_00034_lpNorm μ e (ofRealFun (TINT_PRO_00037_realRep f)) = TINT_DEF_00034_lpNorm μ e f := by
  have hmeas : TINT_DEF_00023_ExtMeasurable M f := hf.1
  have hfin : TINT_DEF_00034_lpNorm μ e f < posInf := hf.2
  have hE_meas : { x : X | extAbs (f x) = posInf } ∈ M.sets := by
    have h1 : { x : X | extAbs (f x) = posInf } =
        ⋂ k : ℕ, { x : X | TINT_DEF_00015_ExtReal.finite (k : ℝ) < (extAbs (f x)).toExtReal } := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter]
      cases extAbs (f x) with
      | posInf => exact ⟨fun _ _ => trivial, fun _ => rfl⟩
      | finite r _ =>
        simp only [reduceCtorEq, false_iff, not_forall]
        obtain ⟨k, hk⟩ := exists_nat_gt r
        exact ⟨k, not_lt.mpr (le_of_lt hk)⟩
    rw [h1]
    exact M.iInter_mem _ fun k => nnMeasurable_extAbs hmeas (k : ℝ)
  have hinf_zero : μ { x : X | extAbs (f x) = posInf } = 0 := by
    cases e with
    | fin p hp =>
      have hp0 : 0 < p := by linarith
      unfold TINT_DEF_00034_lpNorm at hfin
      rw [nnPow_lt_posInf_iff] at hfin
      have hae := (TINT_PRO_00032_zero_and_finite_ae μ (nnMeasurable_extAbs_pow hmeas hp0)).2 hfin
      obtain ⟨N, hNm, hN0, hN⟩ := hae
      have hsub : { x : X | extAbs (f x) = posInf } ⊆ N := fun x hx => by
        by_contra hxN
        have hlt := hN x hxN
        dsimp only at hlt
        rw [Set.mem_setOf_eq.mp hx] at hlt
        exact lt_irrefl _ hlt
      exact le_antisymm (le_trans (TINT_PRO_00026_mono_and_sdiff μ hE_meas hNm hsub).2.1 (le_of_eq hN0)) (zero_le _)
    | infty =>
      have hae := TINT_PRO_00037_essSup_ae_bound μ hmeas hfin
      obtain ⟨N, hNm, hN0, hN⟩ := hae
      have hsub : { x : X | extAbs (f x) = posInf } ⊆ N := fun x hx => by
        by_contra hxN
        have hle := hN x hxN
        dsimp only at hle
        rw [Set.mem_setOf_eq.mp hx] at hle
        exact not_lt.mpr hle hfin
      exact le_antisymm (le_trans (TINT_PRO_00026_mono_and_sdiff μ hE_meas hNm hsub).2.1 (le_of_eq hN0)) (zero_le _)
  have hrep_meas : TINT_DEF_00023_RealMeasurable M (TINT_PRO_00037_realRep f) := by
    intro c
    change { x : X | c < TINT_PRO_00037_realRep f x } ∈ M.sets
    by_cases hc : c < 0
    · have heq : { x : X | c < TINT_PRO_00037_realRep f x } =
          ({ x : X | TINT_DEF_00015_ExtReal.finite c < f x } ∩ ({ x : X | extAbs (f x) = posInf })ᶜ) ∪
          { x : X | extAbs (f x) = posInf } := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        cases hfx : f x with
        | negInf => simp [TINT_PRO_00037_realRep, extToReal, extAbs, hfx, hc]
        | posInf => simp [TINT_PRO_00037_realRep, extToReal, extAbs, hfx, hc]
        | finite r => simp [TINT_PRO_00037_realRep, extToReal, extAbs, hfx]
      rw [heq]; exact M.union_mem (M.inter_mem (hmeas c) (M.compl_mem hE_meas)) hE_meas
    · push Not at hc
      have heq : { x : X | c < TINT_PRO_00037_realRep f x } =
          { x : X | TINT_DEF_00015_ExtReal.finite c < f x } ∩ ({ x : X | extAbs (f x) = posInf })ᶜ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff]
        cases hfx : f x with
        | negInf => simp [TINT_PRO_00037_realRep, extToReal, extAbs, hfx, not_lt.mpr hc]
        | posInf => simp [TINT_PRO_00037_realRep, extToReal, extAbs, hfx, not_lt.mpr hc]
        | finite r => simp [TINT_PRO_00037_realRep, extToReal, extAbs, hfx]
      rw [heq]; exact M.inter_mem (hmeas c) (M.compl_mem hE_meas)
  have hae : TINT_DEF_00027_AlmostEverywhere μ (fun x => ofRealFun (TINT_PRO_00037_realRep f) x = f x) := by
    refine ⟨{ x : X | extAbs (f x) = posInf }, hE_meas, hinf_zero, fun x hx => ?_⟩
    dsimp only
    cases hfx : f x with
    | negInf => exfalso; exact hx (by simp [hfx, extAbs])
    | posInf => exfalso; exact hx (by simp [hfx, extAbs])
    | finite r => simp [ofRealFun, TINT_PRO_00037_realRep, extToReal, hfx]
  have hrep_ext_meas : TINT_DEF_00023_ExtMeasurable M (ofRealFun (TINT_PRO_00037_realRep f)) := hrep_meas
  have hnorm_eq := (TINT_PRO_00037_homog_ae_zero μ e).1 _ _ hrep_ext_meas hmeas hae
  exact ⟨hinf_zero, hrep_meas, hae, hnorm_eq⟩

/-! ### `TINT-THM-00041` (§8.2.4): Desigualdad de Hölder y caso de Cauchy–Schwarz -/

/-- `TINT-THM-00041` (Desigualdad de Hölder en toda la escala `1 ≤ p ≤ ∞`):
`∫_X |f g| dμ ≤ ‖f‖_p · ‖g‖_q`. -/
theorem TINT_THM_00041_holder {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable M f) (hg : TINT_DEF_00023_ExtMeasurable M g) :
    TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f x) * extAbs (g x)) ≤
      TINT_DEF_00034_lpNorm μ e f * TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent e) g := by
  have habs_f : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (f x)) := nnMeasurable_extAbs hf
  have habs_g : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (g x)) := nnMeasurable_extAbs hg
  have hfg_m : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (f x) * extAbs (g x)) :=
    nnMeasurable_mul habs_f habs_g
  -- Casos extremos: norma 0 o +∞
  have hint0 : TINT_DEF_00026_nnIntegral μ (fun _ : X => (0 : TINT_DEF_00015_NNExtReal)) = 0 := by
    have hz : ofReal (0 : ℝ) = 0 := ext_finite (by simp)
    have := (TINT_PRO_00032_mono_homog_null μ (fun _ : X => (0 : TINT_DEF_00015_NNExtReal))
      (fun _ : X => (0 : TINT_DEF_00015_NNExtReal))).2.2.1 0 le_rfl
    have hmul : (fun _ : X => ofReal (0 : ℝ) * (0 : TINT_DEF_00015_NNExtReal)) = fun _ => 0 := by
      funext _; rw [mul_zero]
    rw [hmul, hz, zero_mul] at this
    exact this
  by_cases hf0 : TINT_DEF_00034_lpNorm μ e f = 0
  · rw [hf0, zero_mul]
    have hae := (TINT_PRO_00037_homog_ae_zero μ e).2.2 f hf |>.mp hf0
    have hae0 : TINT_DEF_00027_AlmostEverywhere μ (fun x => extAbs (f x) * extAbs (g x) = 0) :=
      ae_mono hae fun x hx => by
        rw [hx, extAbs_fin, abs_zero]
        have hz : ofReal (0 : ℝ) = 0 := ext_finite (by simp)
        rw [hz, zero_mul]
    rw [(TINT_PRO_00032_ae_invariance μ).2 hae0, hint0]
  · by_cases hg0 : TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent e) g = 0
    · rw [hg0, mul_zero]
      have hae := (TINT_PRO_00037_homog_ae_zero μ (TINT_DEF_00034_conjExponent e)).2.2 g hg |>.mp hg0
      have hae0 : TINT_DEF_00027_AlmostEverywhere μ (fun x => extAbs (f x) * extAbs (g x) = 0) :=
        ae_mono hae fun x hx => by
          rw [hx, extAbs_fin, abs_zero]
          have hz : ofReal (0 : ℝ) = 0 := ext_finite (by simp)
          rw [hz, mul_zero]
      rw [(TINT_PRO_00032_ae_invariance μ).2 hae0, hint0]
    · by_cases hfin_f : TINT_DEF_00034_lpNorm μ e f < posInf
      · by_cases hfin_g : TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent e) g < posInf
        · -- Ambos son finitos y estrictamente positivos
          obtain ⟨A, hA0, hAeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_f
          obtain ⟨B, hB0, hBeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_g
          have hApos : 0 < A := lt_of_le_of_ne hA0 fun h => hf0 (by rw [hAeq]; apply ext_finite; exact h.symm)
          have hBpos : 0 < B := lt_of_le_of_ne hB0 fun h => hg0 (by rw [hBeq]; apply ext_finite; exact h.symm)
          have hrep_f := TINT_PRO_00037_finite_ae_and_realRep μ (e := e) ⟨hf, hfin_f⟩
          have hrep_g := TINT_PRO_00037_finite_ae_and_realRep μ (e := TINT_DEF_00034_conjExponent e) ⟨hg, hfin_g⟩
          let fr := TINT_PRO_00037_realRep f
          let gr := TINT_PRO_00037_realRep g
          have hfr_ext : TINT_DEF_00023_ExtMeasurable M (ofRealFun fr) := hrep_f.2.1
          have hgr_ext : TINT_DEF_00023_ExtMeasurable M (ofRealFun gr) := hrep_g.2.1
          have hfg_r_m : TINT_DEF_00023_NNMeasurable M (fun x => ofReal |fr x * gr x|) :=
            nnMeasurable_congr (nnMeasurable_extAbs (realMeasurable_mul hrep_f.2.1 hrep_g.2.1))
              fun x => extAbs_fin (fr x * gr x)
          have hae_prod : TINT_DEF_00027_AlmostEverywhere μ
              (fun x => extAbs (f x) * extAbs (g x) = ofReal |fr x * gr x|) := by
            obtain ⟨N1, hN1m, hN10, h1⟩ := hrep_f.2.2.1
            obtain ⟨N2, hN2m, hN20, h2⟩ := hrep_g.2.2.1
            refine ⟨N1 ∪ N2, M.union_mem hN1m hN2m, ?_, fun x hx => ?_⟩
            · have hunion := measure_union_le μ hN1m hN2m
              rw [hN10, hN20, add_zero] at hunion; exact le_antisymm hunion (zero_le _)
            · dsimp only
              rw [← h1 x (fun h => hx (Or.inl h)), ← h2 x (fun h => hx (Or.inr h)),
                ofRealFun, ofRealFun, extAbs_fin, extAbs_fin,
                ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _),
                ofReal_of_nonneg (abs_nonneg _)]
              apply ext_finite; exact (abs_mul _ _).symm
          rw [(TINT_PRO_00032_ae_invariance μ).2 hae_prod]
          cases e with
          | infty =>
            -- `p = ∞, q = 1`
            have hae_f := TINT_PRO_00037_essSup_ae_bound μ hfr_ext (by
              change TINT_DEF_00034_lpNorm μ .infty (ofRealFun fr) < posInf
              rw [hrep_f.2.2.2]; exact hfin_f)
            change TINT_DEF_00027_AlmostEverywhere μ
              (fun x => extAbs (ofRealFun fr x) ≤ TINT_DEF_00034_lpNorm μ .infty (ofRealFun fr)) at hae_f
            rw [hrep_f.2.2.2, hAeq] at hae_f
            have hle_ae : TINT_DEF_00027_AlmostEverywhere μ
                (fun x => ofReal |fr x * gr x| ≤ ofReal A * ofReal |gr x|) :=
              ae_mono hae_f fun x hx => by
                rw [ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at hx
                rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hA0, ofReal_of_nonneg (abs_nonneg _),
                  finite_mul_finite]
                show |fr x * gr x| ≤ A * |gr x|
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
            calc TINT_DEF_00026_nnIntegral μ (fun x => ofReal |fr x * gr x|)
                ≤ TINT_DEF_00026_nnIntegral μ (fun x => ofReal A * ofReal |gr x|) :=
                  (TINT_PRO_00032_ae_invariance μ).1 hle_ae
              _ = ofReal A * TINT_DEF_00026_nnIntegral μ (fun x => ofReal |gr x|) :=
                  (TINT_PRO_00032_mono_homog_null μ (fun x => ofReal |gr x|) (fun x => ofReal |gr x|)).2.2.1 A hA0
              _ = TINT_DEF_00034_lpNorm μ .infty f * TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) g := by
                  rw [hAeq, ofReal_of_nonneg hA0]
                  congr 1
                  change TINT_DEF_00026_nnIntegral μ (fun x => ofReal |gr x|) =
                    TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent .infty) g
                  rw [← hrep_g.2.2.2]
                  dsimp only [TINT_DEF_00034_conjExponent, TINT_DEF_00034_lpNorm]
                  simp only [div_one, nnPow_one_right]
                  congr 1; funext x; rw [ofRealFun, extAbs_fin]
          | fin p hp =>
            by_cases hp1 : 1 < p
            · -- Caso `1 < p < ∞`: vía Young
              have hp0 : 0 < p := by linarith
              let q := p / (p - 1)
              have hq_spec := TINT_DEF_00034_conj_identity.2.2.1 p hp1
              have hq1 : 1 < q := hq_spec.1
              have hq0 : 0 < q := by linarith
              have hpq : p⁻¹ + q⁻¹ = 1 := hq_spec.2.1
              have hAp0 : 0 < TINT_LEM_00011_rpow A p := rpow_pos_of_pos hApos p
              have hBq0 : 0 < TINT_LEM_00011_rpow B q := rpow_pos_of_pos hBpos q
              have hconj : TINT_DEF_00034_conjExponent (.fin p hp) = .fin q (le_of_lt hq1) := hq_spec.2.2
              have hB_q : TINT_DEF_00034_lpNorm μ (.fin q (le_of_lt hq1)) (ofRealFun gr) = .finite B hB0 := by
                rw [← hconj, hrep_g.2.2.2, hBeq]
              have hA_p : TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun fr) = .finite A hA0 := by
                rw [hrep_f.2.2.2, hAeq]
              have hint_f : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (TINT_LEM_00011_rpow |fr x| p)) =
                  .finite (TINT_LEM_00011_rpow A p) (rpow_nonneg A p) := by
                have h1 := congrArg (fun u => TINT_DEF_00034_nnPow u p hp0) hA_p
                dsimp only [TINT_DEF_00034_lpNorm] at h1
                rw [nnPow_inv_cancel _ hp0] at h1
                have heq : (fun x => ofReal (TINT_LEM_00011_rpow |fr x| p)) =
                    fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0 := by
                  funext x
                  rw [ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _),
                    ofReal_of_nonneg (rpow_nonneg _ _)]; rfl
                rw [heq, h1]; rfl
              have hint_g : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (TINT_LEM_00011_rpow |gr x| q)) =
                  .finite (TINT_LEM_00011_rpow B q) (rpow_nonneg B q) := by
                have h1 := congrArg (fun u => TINT_DEF_00034_nnPow u q hq0) hB_q
                dsimp only [TINT_DEF_00034_lpNorm] at h1
                rw [nnPow_inv_cancel _ hq0] at h1
                have heq : (fun x => ofReal (TINT_LEM_00011_rpow |gr x| q)) =
                    fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gr x)) q hq0 := by
                  funext x
                  rw [ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _),
                    ofReal_of_nonneg (rpow_nonneg _ _)]; rfl
                rw [heq, h1]; rfl
              have hyoung_pt : ∀ x : X,
                  ofReal (|fr x * gr x| / (A * B)) ≤
                    ofReal (1 / (p * TINT_LEM_00011_rpow A p)) * ofReal (TINT_LEM_00011_rpow |fr x| p) +
                    ofReal (1 / (q * TINT_LEM_00011_rpow B q)) * ofReal (TINT_LEM_00011_rpow |gr x| q) := fun x => by
                have hy := (TINT_LEM_00011_young_inequality hp1 hq1 hpq
                  (div_nonneg (abs_nonneg (fr x)) (le_of_lt hApos))
                  (div_nonneg (abs_nonneg (gr x)) (le_of_lt hBpos))).1
                have hrp := TINT_LEM_00011_rpow_properties
                have hdiv_f : TINT_LEM_00011_rpow (|fr x| / A) p =
                    TINT_LEM_00011_rpow |fr x| p / TINT_LEM_00011_rpow A p := by
                  rw [eq_div_iff (ne_of_gt hAp0),
                    ← hrp.2.2.1 (|fr x| / A) A p (div_nonneg (abs_nonneg _) (le_of_lt hApos)) hA0 hp0,
                    div_mul_cancel₀ _ (ne_of_gt hApos)]
                have hdiv_g : TINT_LEM_00011_rpow (|gr x| / B) q =
                    TINT_LEM_00011_rpow |gr x| q / TINT_LEM_00011_rpow B q := by
                  rw [eq_div_iff (ne_of_gt hBq0),
                    ← hrp.2.2.1 (|gr x| / B) B q (div_nonneg (abs_nonneg _) (le_of_lt hBpos)) hB0 hq0,
                    div_mul_cancel₀ _ (ne_of_gt hBpos)]
                rw [hdiv_f, hdiv_g] at hy
                rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity),
                  ofReal_of_nonneg (rpow_nonneg _ _), ofReal_of_nonneg (by positivity),
                  ofReal_of_nonneg (rpow_nonneg _ _), finite_mul_finite, finite_mul_finite, finite_add_finite]
                show |fr x * gr x| / (A * B) ≤
                  1 / (p * TINT_LEM_00011_rpow A p) * TINT_LEM_00011_rpow |fr x| p +
                  1 / (q * TINT_LEM_00011_rpow B q) * TINT_LEM_00011_rpow |gr x| q
                have h1 : |fr x * gr x| / (A * B) = (|fr x| / A) * (|gr x| / B) := by
                  rw [abs_mul]; ring
                have h2 : TINT_LEM_00011_rpow |fr x| p / TINT_LEM_00011_rpow A p / p =
                    1 / (p * TINT_LEM_00011_rpow A p) * TINT_LEM_00011_rpow |fr x| p := by ring
                have h3 : TINT_LEM_00011_rpow |gr x| q / TINT_LEM_00011_rpow B q / q =
                    1 / (q * TINT_LEM_00011_rpow B q) * TINT_LEM_00011_rpow |gr x| q := by ring
                linarith
              have hm_fp : TINT_DEF_00023_NNMeasurable M (fun x => ofReal (TINT_LEM_00011_rpow |fr x| p)) :=
                nnMeasurable_congr (nnMeasurable_extAbs_pow hfr_ext hp0) fun x => by
                  rw [ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _),
                    ofReal_of_nonneg (rpow_nonneg _ _)]; rfl
              have hm_gq : TINT_DEF_00023_NNMeasurable M (fun x => ofReal (TINT_LEM_00011_rpow |gr x| q)) :=
                nnMeasurable_congr (nnMeasurable_extAbs_pow hgr_ext hq0) fun x => by
                  rw [ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _),
                    ofReal_of_nonneg (rpow_nonneg _ _)]; rfl
              have hm_s1 : TINT_DEF_00023_NNMeasurable M
                  (fun x => ofReal (1 / (p * TINT_LEM_00011_rpow A p)) * ofReal (TINT_LEM_00011_rpow |fr x| p)) :=
                nnMeasurable_mul (nnMeasurable_const M _) hm_fp
              have hm_s2 : TINT_DEF_00023_NNMeasurable M
                  (fun x => ofReal (1 / (q * TINT_LEM_00011_rpow B q)) * ofReal (TINT_LEM_00011_rpow |gr x| q)) :=
                nnMeasurable_mul (nnMeasurable_const M _) hm_gq
              have hle_int : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (|fr x * gr x| / (A * B))) ≤ 1 := by
                calc TINT_DEF_00026_nnIntegral μ (fun x => ofReal (|fr x * gr x| / (A * B)))
                    ≤ TINT_DEF_00026_nnIntegral μ (fun x =>
                        ofReal (1 / (p * TINT_LEM_00011_rpow A p)) * ofReal (TINT_LEM_00011_rpow |fr x| p) +
                        ofReal (1 / (q * TINT_LEM_00011_rpow B q)) * ofReal (TINT_LEM_00011_rpow |gr x| q)) :=
                      (TINT_PRO_00032_mono_homog_null μ _ _).1 hyoung_pt
                  _ = TINT_DEF_00026_nnIntegral μ
                        (fun x => ofReal (1 / (p * TINT_LEM_00011_rpow A p)) * ofReal (TINT_LEM_00011_rpow |fr x| p)) +
                      TINT_DEF_00026_nnIntegral μ
                        (fun x => ofReal (1 / (q * TINT_LEM_00011_rpow B q)) * ofReal (TINT_LEM_00011_rpow |gr x| q)) :=
                      (TINT_COR_00007_add_and_linear μ hm_s1 hm_s2).1
                  _ = ofReal (1 / (p * TINT_LEM_00011_rpow A p)) *
                        TINT_DEF_00026_nnIntegral μ (fun x => ofReal (TINT_LEM_00011_rpow |fr x| p)) +
                      ofReal (1 / (q * TINT_LEM_00011_rpow B q)) *
                        TINT_DEF_00026_nnIntegral μ (fun x => ofReal (TINT_LEM_00011_rpow |gr x| q)) := by
                      rw [(TINT_PRO_00032_mono_homog_null μ
                          (fun x => ofReal (TINT_LEM_00011_rpow |fr x| p))
                          (fun x => ofReal (TINT_LEM_00011_rpow |fr x| p))).2.2.1 _ (by positivity),
                        (TINT_PRO_00032_mono_homog_null μ
                          (fun x => ofReal (TINT_LEM_00011_rpow |gr x| q))
                          (fun x => ofReal (TINT_LEM_00011_rpow |gr x| q))).2.2.1 _ (by positivity)]
                  _ = 1 := by
                      rw [hint_f, hint_g, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity),
                        finite_mul_finite, finite_mul_finite, finite_add_finite]
                      apply ext_finite
                      have hAp : TINT_LEM_00011_rpow A p ≠ 0 := ne_of_gt hAp0
                      have hBq : TINT_LEM_00011_rpow B q ≠ 0 := ne_of_gt hBq0
                      have hcalc : 1 / (p * TINT_LEM_00011_rpow A p) * TINT_LEM_00011_rpow A p +
                          1 / (q * TINT_LEM_00011_rpow B q) * TINT_LEM_00011_rpow B q = p⁻¹ + q⁻¹ := by
                        field_simp [hAp, hBq]
                      rw [hcalc, hpq]
              have hscale : (fun x => ofReal |fr x * gr x|) =
                  fun x => ofReal (A * B) * ofReal (|fr x * gr x| / (A * B)) := by
                funext x
                rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (by positivity),
                  ofReal_of_nonneg (by positivity), finite_mul_finite]
                apply ext_finite; exact (mul_div_cancel₀ _ (ne_of_gt (mul_pos hApos hBpos))).symm
              rw [hscale, (TINT_PRO_00032_mono_homog_null μ
                (fun x => ofReal (|fr x * gr x| / (A * B)))
                (fun x => ofReal (|fr x * gr x| / (A * B)))).2.2.1 (A * B) (by positivity), hAeq, hBeq]
              calc ofReal (A * B) * TINT_DEF_00026_nnIntegral μ (fun x => ofReal (|fr x * gr x| / (A * B)))
                  ≤ ofReal (A * B) * 1 := nn_mul_le_mul_left _ hle_int
                _ = .finite A hA0 * .finite B hB0 := by
                    rw [mul_one, ofReal_of_nonneg (by positivity), finite_mul_finite]
            · -- Caso `p = 1, q = ∞`
              have hp_eq : p = 1 := le_antisymm (not_lt.mp hp1) hp
              subst hp_eq
              have hconj1 : TINT_DEF_00034_conjExponent (.fin 1 le_rfl) = .infty := TINT_DEF_00034_conj_identity.1
              have hae_g := TINT_PRO_00037_essSup_ae_bound μ hgr_ext (by
                change TINT_DEF_00034_lpNorm μ .infty (ofRealFun gr) < posInf
                rw [← hconj1, hrep_g.2.2.2]; exact hfin_g)
              change TINT_DEF_00027_AlmostEverywhere μ
                (fun x => extAbs (ofRealFun gr x) ≤ TINT_DEF_00034_lpNorm μ .infty (ofRealFun gr)) at hae_g
              rw [← hconj1, hrep_g.2.2.2, hBeq] at hae_g
              have hle_ae : TINT_DEF_00027_AlmostEverywhere μ
                  (fun x => ofReal |fr x * gr x| ≤ ofReal B * ofReal |fr x|) :=
                ae_mono hae_g fun x hx => by
                  rw [ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at hx
                  rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hB0, ofReal_of_nonneg (abs_nonneg _),
                    finite_mul_finite]
                  show |fr x * gr x| ≤ B * |fr x|
                  rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
              calc TINT_DEF_00026_nnIntegral μ (fun x => ofReal |fr x * gr x|)
                  ≤ TINT_DEF_00026_nnIntegral μ (fun x => ofReal B * ofReal |fr x|) :=
                    (TINT_PRO_00032_ae_invariance μ).1 hle_ae
                _ = ofReal B * TINT_DEF_00026_nnIntegral μ (fun x => ofReal |fr x|) :=
                    (TINT_PRO_00032_mono_homog_null μ (fun x => ofReal |fr x|) (fun x => ofReal |fr x|)).2.2.1 B hB0
                _ = TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) f *
                    TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent (.fin 1 le_rfl)) g := by
                    rw [hBeq, ofReal_of_nonneg hB0, mul_comm]
                    congr 1
                    rw [← hrep_f.2.2.2]
                    dsimp only [TINT_DEF_00034_lpNorm]
                    simp only [div_one, nnPow_one_right]
                    congr 1; funext x; rw [ofRealFun, extAbs_fin]
        · -- `‖g‖_q = +∞`, `‖f‖_p > 0`
          have hinf : TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent e) g = posInf := by
            cases h : TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent e) g with
            | posInf => rfl
            | finite _ _ => exfalso; exact hfin_g (by rw [h]; trivial)
          obtain ⟨A, hA0, hAeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_f
          have hApos : 0 < A := lt_of_le_of_ne hA0 fun h => hf0 (by rw [hAeq]; apply ext_finite; exact h.symm)
          rw [hAeq, hinf, finite_mul_posInf_of_pos hApos]; exact le_posInf _
      · -- `‖f‖_p = +∞`, `‖g‖_q > 0`
        have hinf : TINT_DEF_00034_lpNorm μ e f = posInf := by
          cases h : TINT_DEF_00034_lpNorm μ e f with
          | posInf => rfl
          | finite _ _ => exfalso; exact hfin_f (by rw [h]; trivial)
        rw [hinf]
        cases h : TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent e) g with
        | posInf => exact le_posInf _
        | finite B hB0 =>
          have hBpos : 0 < B := lt_of_le_of_ne hB0 fun hb => hg0 (by rw [h]; apply ext_finite; exact hb.symm)
          rw [mul_comm, finite_mul_posInf_of_pos hBpos]; exact le_posInf _

/-- `TINT-THM-00041` (Consecuencia `L^1`): Si `f ∈ ℒ^p(μ)` y `g ∈ ℒ^q(μ)`, entonces `f̃ · g̃ ∈ ℒ^1(μ)`
y `|∫ f̃ g̃ dμ| ≤ ‖f‖_p · ‖g‖_q`. -/
theorem TINT_THM_00041_holder_l1 {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00034_InLp μ e f)
    (hg : TINT_DEF_00034_InLp μ (TINT_DEF_00034_conjExponent e) g) :
    L1IntegrableR μ (fun x => TINT_PRO_00037_realRep f x * TINT_PRO_00037_realRep g x) ∧
    |l1IntegralR μ (fun x => TINT_PRO_00037_realRep f x * TINT_PRO_00037_realRep g x)| ≤
      (TINT_DEF_00034_lpNorm μ e f).toReal *
        (TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent e) g).toReal := by
  have hrf := TINT_PRO_00037_finite_ae_and_realRep μ hf
  have hrg := TINT_PRO_00037_finite_ae_and_realRep μ hg
  have hprod_m : TINT_DEF_00023_RealMeasurable M
      (fun x => TINT_PRO_00037_realRep f x * TINT_PRO_00037_realRep g x) :=
    realMeasurable_mul hrf.2.1 hrg.2.1
  have hhold := TINT_THM_00041_holder μ e (f := ofRealFun (TINT_PRO_00037_realRep f))
    (g := ofRealFun (TINT_PRO_00037_realRep g)) hrf.2.1 hrg.2.1
  rw [hrf.2.2.2, hrg.2.2.2] at hhold
  have hprod_abs : (fun x => extAbs (ofRealFun (TINT_PRO_00037_realRep f) x) *
      extAbs (ofRealFun (TINT_PRO_00037_realRep g) x)) =
      fun x => extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f y * TINT_PRO_00037_realRep g y) x) := by
    funext x
    simp only [ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _), finite_mul_finite]
    apply ext_finite; exact (abs_mul _ _).symm
  rw [hprod_abs] at hhold
  have hfin_rhs : TINT_DEF_00034_lpNorm μ e f *
      TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent e) g < posInf := by
    obtain ⟨A, hA, hAeq⟩ := (lt_posInf_iff_exists_finite _).mp hf.2
    obtain ⟨B, hB, hBeq⟩ := (lt_posInf_iff_exists_finite _).mp hg.2
    rw [hAeq, hBeq, finite_mul_finite]; trivial
  have hl1 : L1IntegrableR μ (fun x => TINT_PRO_00037_realRep f x * TINT_PRO_00037_realRep g x) := by
    rw [L1IntegrableR, TINT_DEF_00028_l1Integrable_iff_abs]
    exact ⟨hprod_m, lt_of_le_of_lt hhold hfin_rhs⟩
  refine ⟨hl1, ?_⟩
  have htri := (TINT_PRO_00033_mono_and_triangle μ hl1 hl1).2
  have htoR := toReal_le_toReal hfin_rhs hhold
  rw [toReal_mul hf.2 hg.2] at htoR
  exact le_trans htri htoR

/-- `TINT-THM-00041` (Caso de Cauchy–Schwarz, `p = q = 2`): `∫ |f g| dμ ≤ ‖f‖₂ · ‖g‖₂`. -/
theorem TINT_THM_00041_cauchy_schwarz {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable M f) (hg : TINT_DEF_00023_ExtMeasurable M g) :
    TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f x) * extAbs (g x)) ≤
      TINT_DEF_00034_lpNorm μ (.fin 2 (by norm_num)) f *
        TINT_DEF_00034_lpNorm μ (.fin 2 (by norm_num)) g := by
  have h2 : TINT_DEF_00034_conjExponent (.fin 2 (by norm_num)) = .fin 2 (by norm_num) := by
    have := TINT_DEF_00034_conj_identity.2.2.1 2 (by norm_num)
    have hq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    simpa [hq] using this.2.2
  simpa [h2] using TINT_THM_00041_holder μ (.fin 2 (by norm_num)) hf hg

/-! ### `TINT-THM-00042` (§8.2.5): Desigualdad de Minkowski y estructura vectorial de `ℒ^p(μ)` -/

/-- `TINT-THM-00042`: Suma en `ℒ^p(μ)` sin indeterminación `∞ - ∞` vía representantes reales. -/
def TINT_THM_00042_lpAdd {X : Type*} (f g : X → TINT_DEF_00015_ExtReal) (x : X) :
    TINT_DEF_00015_ExtReal :=
  .finite (TINT_PRO_00037_realRep f x + TINT_PRO_00037_realRep g x)

/-- `TINT-THM-00042` (Desigualdad de Minkowski, 1896): Para `f, g ∈ ℒ^p(μ)` (`1 ≤ p ≤ ∞`),
`f + g ∈ ℒ^p(μ)` y `‖f + g‖_p ≤ ‖f‖_p + ‖g‖_p`. -/
theorem TINT_THM_00042_minkowski {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00034_InLp μ e f) (hg : TINT_DEF_00034_InLp μ e g) :
    TINT_DEF_00034_InLp μ e (TINT_THM_00042_lpAdd f g) ∧
    TINT_DEF_00034_lpNorm μ e (TINT_THM_00042_lpAdd f g) ≤
      TINT_DEF_00034_lpNorm μ e f + TINT_DEF_00034_lpNorm μ e g := by
  have hrf := TINT_PRO_00037_finite_ae_and_realRep μ hf
  have hrg := TINT_PRO_00037_finite_ae_and_realRep μ hg
  let fr := TINT_PRO_00037_realRep f
  let gr := TINT_PRO_00037_realRep g
  have hfr_ext : TINT_DEF_00023_ExtMeasurable M (ofRealFun fr) := hrf.2.1
  have hgr_ext : TINT_DEF_00023_ExtMeasurable M (ofRealFun gr) := hrg.2.1
  have hadd_m : TINT_DEF_00023_RealMeasurable M (fun x => fr x + gr x) :=
    realMeasurable_add hrf.2.1 hrg.2.1
  have hadd_ext_m : TINT_DEF_00023_ExtMeasurable M (TINT_THM_00042_lpAdd f g) := hadd_m
  have hle : TINT_DEF_00034_lpNorm μ e (TINT_THM_00042_lpAdd f g) ≤
      TINT_DEF_00034_lpNorm μ e f + TINT_DEF_00034_lpNorm μ e g := by
    rw [← hrf.2.2.2, ← hrg.2.2.2]
    cases e with
    | infty =>
      obtain ⟨Af, hAf, hAfeq⟩ := (lt_posInf_iff_exists_finite _).mp (hrf.2.2.2.symm ▸ hf.2)
      obtain ⟨Ag, hAg, hAgeq⟩ := (lt_posInf_iff_exists_finite _).mp (hrg.2.2.2.symm ▸ hg.2)
      have haef := TINT_PRO_00037_essSup_ae_bound μ hfr_ext (by
        change TINT_DEF_00034_lpNorm μ .infty (ofRealFun fr) < posInf
        rw [hrf.2.2.2]; exact hf.2)
      have haeg := TINT_PRO_00037_essSup_ae_bound μ hgr_ext (by
        change TINT_DEF_00034_lpNorm μ .infty (ofRealFun gr) < posInf
        rw [hrg.2.2.2]; exact hg.2)
      change TINT_DEF_00027_AlmostEverywhere μ
        (fun x => extAbs (ofRealFun fr x) ≤ TINT_DEF_00034_lpNorm μ .infty (ofRealFun fr)) at haef
      change TINT_DEF_00027_AlmostEverywhere μ
        (fun x => extAbs (ofRealFun gr x) ≤ TINT_DEF_00034_lpNorm μ .infty (ofRealFun gr)) at haeg
      rw [hAfeq] at haef ⊢; rw [hAgeq] at haeg ⊢
      obtain ⟨N1, hN1m, hN10, h1⟩ := haef
      obtain ⟨N2, hN2m, hN20, h2⟩ := haeg
      have hunion0 : μ (N1 ∪ N2) = 0 := by
        have hle' := measure_union_le μ hN1m hN2m
        rw [hN10, hN20, add_zero] at hle'; exact le_antisymm hle' (zero_le _)
      rw [finite_add_finite]
      refine TINT_PRO_00037_essSup_le_of_ae_bound μ hadd_ext_m (add_nonneg hAf hAg)
        ⟨N1 ∪ N2, M.union_mem hN1m hN2m, hunion0, fun x hx => ?_⟩
      have h1x := h1 x (fun h => hx (Or.inl h))
      have h2x := h2 x (fun h => hx (Or.inr h))
      dsimp only [ofRealFun] at h1x h2x
      rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at h1x h2x
      change |fr x + gr x| ≤ Af + Ag
      exact le_trans (abs_add_le (fr x) (gr x)) (add_le_add h1x h2x)
    | fin p hp =>
      by_cases hp1 : 1 < p
      · -- Caso `1 < p < ∞`
        have hp0 : 0 < p := by linarith
        let q := p / (p - 1)
        have hq_spec := TINT_DEF_00034_conj_identity.2.2.1 p hp1
        have hq1 : 1 < q := hq_spec.1
        have hq0 : 0 < q := by linarith
        have hconj : TINT_DEF_00034_conjExponent (.fin p hp) = .fin q (le_of_lt hq1) := hq_spec.2.2
        -- Primero: finitud de `‖f + g‖_p` vía `|f + g|^p ≤ 2^(p-1) (|f|^p + |g|^p)`
        have hfp_m := nnMeasurable_extAbs_pow hfr_ext hp0
        have hgp_m := nnMeasurable_extAbs_pow hgr_ext hp0
        have hpt_conv : ∀ x : X,
            TINT_DEF_00034_nnPow (extAbs (TINT_THM_00042_lpAdd f g x)) p hp0 ≤
              ofReal (TINT_LEM_00011_rpow 2 (p - 1)) *
                (TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0 +
                 TINT_DEF_00034_nnPow (extAbs (ofRealFun gr x)) p hp0) := fun x => by
          simp only [TINT_THM_00042_lpAdd, ofRealFun, extAbs_fin,
            ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg 2 (p - 1)),
            TINT_DEF_00034_nnPow, finite_add_finite, finite_mul_finite]
          show TINT_LEM_00011_rpow |fr x + gr x| p ≤
            TINT_LEM_00011_rpow 2 (p - 1) * (TINT_LEM_00011_rpow |fr x| p + TINT_LEM_00011_rpow |gr x| p)
          exact le_trans
            ((TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 p hp0).monotoneOn
              (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (add_nonneg (abs_nonneg _) (abs_nonneg _)))
              (abs_add_le _ _))
            (TINT_LEM_00011_add_rpow_le hp (abs_nonneg _) (abs_nonneg _))
        have hint_sum_fin : TINT_DEF_00026_nnIntegral μ
            (fun x => TINT_DEF_00034_nnPow (extAbs (TINT_THM_00042_lpAdd f g x)) p hp0) < posInf := by
          have hf_int : TINT_DEF_00026_nnIntegral μ
              (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0) < posInf := by
            have h := hrf.2.2.2.symm ▸ hf.2
            unfold TINT_DEF_00034_lpNorm at h
            exact (nnPow_lt_posInf_iff _ (by positivity)).mp h
          have hg_int : TINT_DEF_00026_nnIntegral μ
              (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gr x)) p hp0) < posInf := by
            have h := hrg.2.2.2.symm ▸ hg.2
            unfold TINT_DEF_00034_lpNorm at h
            exact (nnPow_lt_posInf_iff _ (by positivity)).mp h
          have hle1 := (TINT_PRO_00032_mono_homog_null μ _ _).1 hpt_conv
          rw [(TINT_PRO_00032_mono_homog_null μ
              (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0 +
                        TINT_DEF_00034_nnPow (extAbs (ofRealFun gr x)) p hp0)
              (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0 +
                        TINT_DEF_00034_nnPow (extAbs (ofRealFun gr x)) p hp0)).2.2.1 _ (rpow_nonneg 2 (p - 1)),
            (TINT_COR_00007_add_and_linear μ hfp_m hgp_m).1] at hle1
          refine lt_of_le_of_lt hle1 ?_
          obtain ⟨s, hs, hseq⟩ := (lt_posInf_iff_exists_finite _).mp (add_lt_posInf hf_int hg_int)
          rw [hseq, ofReal_of_nonneg (rpow_nonneg 2 (p - 1)), finite_mul_finite]; trivial
        -- Si `‖f + g‖_p = 0`, trivial; si `> 0`, aplicar Hölder a `|f + g| · |f + g|^(p-1)`
        by_cases h0 : TINT_DEF_00034_lpNorm μ (.fin p hp) (TINT_THM_00042_lpAdd f g) = 0
        · rw [h0]; exact zero_le _
        · have hS_fin : TINT_DEF_00034_lpNorm μ (.fin p hp) (TINT_THM_00042_lpAdd f g) < posInf := by
            unfold TINT_DEF_00034_lpNorm
            exact (nnPow_lt_posInf_iff _ (by positivity)).mpr hint_sum_fin
          obtain ⟨S, hS0, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hS_fin
          have hSpos : 0 < S := lt_of_le_of_ne hS0 fun h => h0 (by rw [hSeq]; apply ext_finite; exact h.symm)
          let hfun : X → TINT_DEF_00015_ExtReal :=
            fun x => .finite (TINT_LEM_00011_rpow |fr x + gr x| (p - 1))
          have hh_m : TINT_DEF_00023_ExtMeasurable M hfun :=
            extMeasurable_congr (nnMeasurable_extAbs_pow hadd_ext_m (sub_pos.mpr hp1)) fun x => by
              simp only [hfun, TINT_THM_00042_lpAdd, extAbs_fin,
                ofReal_of_nonneg (abs_nonneg _), TINT_DEF_00034_nnPow, TINT_DEF_00015_NNExtReal.toExtReal]
              rfl
          have hSp : TINT_DEF_00026_nnIntegral μ
              (fun x => TINT_DEF_00034_nnPow (extAbs (TINT_THM_00042_lpAdd f g x)) p hp0) =
              TINT_DEF_00034_nnPow (.finite S hS0) p hp0 := by
            have h1 := congrArg (fun u => TINT_DEF_00034_nnPow u p hp0) hSeq
            dsimp only [TINT_DEF_00034_lpNorm] at h1
            rwa [nnPow_inv_cancel _ hp0] at h1
          have hhq_norm : TINT_DEF_00034_lpNorm μ (.fin q (le_of_lt hq1)) hfun =
              TINT_DEF_00034_nnPow (.finite S hS0) (p / q) (div_pos hp0 hq0) := by
            dsimp only [TINT_DEF_00034_lpNorm]
            have hqpm1 : (p - 1) * q = p := by
              dsimp only [q]; rw [mul_div_cancel₀ _ (ne_of_gt (sub_pos.mpr hp1))]
            have heq_int : (fun x => TINT_DEF_00034_nnPow (extAbs (hfun x)) q hq0) =
                fun x => TINT_DEF_00034_nnPow (extAbs (TINT_THM_00042_lpAdd f g x)) p hp0 := by
              funext x
              simp only [hfun, TINT_THM_00042_lpAdd, extAbs_fin,
                abs_of_nonneg (rpow_nonneg _ _), ofReal_of_nonneg (rpow_nonneg _ _),
                ofReal_of_nonneg (abs_nonneg _), TINT_DEF_00034_nnPow]
              apply ext_finite
              rw [TINT_LEM_00011_rpow_properties.2.2.2.2.1 _ (p - 1) q (abs_nonneg _) (sub_pos.mpr hp1) hq0, hqpm1]
            rw [heq_int, hSp, nnPow_nnPow]
            exact nnPow_congr_exp _ _ _ (by ring)
          have hpt_split : ∀ x : X,
              TINT_DEF_00034_nnPow (extAbs (TINT_THM_00042_lpAdd f g x)) p hp0 ≤
                extAbs (ofRealFun fr x) * extAbs (hfun x) + extAbs (ofRealFun gr x) * extAbs (hfun x) := fun x => by
            simp only [TINT_THM_00042_lpAdd, ofRealFun, hfun, extAbs_fin,
              abs_of_nonneg (rpow_nonneg _ _), ofReal_of_nonneg (abs_nonneg _),
              ofReal_of_nonneg (rpow_nonneg _ _), TINT_DEF_00034_nnPow, finite_mul_finite, finite_add_finite]
            show TINT_LEM_00011_rpow |fr x + gr x| p ≤
              |fr x| * TINT_LEM_00011_rpow |fr x + gr x| (p - 1) +
              |gr x| * TINT_LEM_00011_rpow |fr x + gr x| (p - 1)
            have hfac : TINT_LEM_00011_rpow |fr x + gr x| p =
                |fr x + gr x| * TINT_LEM_00011_rpow |fr x + gr x| (p - 1) := by
              rcases eq_or_lt_of_le (abs_nonneg (fr x + gr x)) with h0' | hpos'
              · rw [← h0', rpow_zero_left, zero_mul]
              · conv_lhs => rw [show p = 1 + (p - 1) by ring]
                rw [TINT_LEM_00011_rpow_properties.2.2.2.1 _ 1 (p - 1) hpos', rpow_one_right (le_of_lt hpos')]
            rw [hfac, ← add_mul]
            exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (rpow_nonneg _ _)
          have hfh_m : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (ofRealFun fr x) * extAbs (hfun x)) :=
            nnMeasurable_mul (nnMeasurable_extAbs hfr_ext) (nnMeasurable_extAbs hh_m)
          have hgh_m : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (ofRealFun gr x) * extAbs (hfun x)) :=
            nnMeasurable_mul (nnMeasurable_extAbs hgr_ext) (nnMeasurable_extAbs hh_m)
          have h1 := TINT_THM_00041_holder μ (.fin p hp) hfr_ext hh_m
          have h2 := TINT_THM_00041_holder μ (.fin p hp) hgr_ext hh_m
          rw [hconj, hhq_norm] at h1 h2
          have hchain : TINT_DEF_00034_nnPow (.finite S hS0) p hp0 ≤
              (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun fr) +
               TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun gr)) *
                TINT_DEF_00034_nnPow (.finite S hS0) (p / q) (div_pos hp0 hq0) := by
            calc TINT_DEF_00034_nnPow (.finite S hS0) p hp0
                = TINT_DEF_00026_nnIntegral μ
                    (fun x => TINT_DEF_00034_nnPow (extAbs (TINT_THM_00042_lpAdd f g x)) p hp0) := hSp.symm
              _ ≤ TINT_DEF_00026_nnIntegral μ
                    (fun x => extAbs (ofRealFun fr x) * extAbs (hfun x) +
                              extAbs (ofRealFun gr x) * extAbs (hfun x)) :=
                  (TINT_PRO_00032_mono_homog_null μ _ _).1 hpt_split
              _ = TINT_DEF_00026_nnIntegral μ (fun x => extAbs (ofRealFun fr x) * extAbs (hfun x)) +
                  TINT_DEF_00026_nnIntegral μ (fun x => extAbs (ofRealFun gr x) * extAbs (hfun x)) :=
                  (TINT_COR_00007_add_and_linear μ hfh_m hgh_m).1
              _ ≤ TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun fr) *
                    TINT_DEF_00034_nnPow (.finite S hS0) (p / q) (div_pos hp0 hq0) +
                  TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun gr) *
                    TINT_DEF_00034_nnPow (.finite S hS0) (p / q) (div_pos hp0 hq0) := nn_add_le_add h1 h2
              _ = (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun fr) +
                   TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun gr)) *
                    TINT_DEF_00034_nnPow (.finite S hS0) (p / q) (div_pos hp0 hq0) := (add_mul _ _ _).symm
          obtain ⟨Af, hAf, hAfeq⟩ := (lt_posInf_iff_exists_finite _).mp (hrf.2.2.2.symm ▸ hf.2)
          obtain ⟨Ag, hAg, hAgeq⟩ := (lt_posInf_iff_exists_finite _).mp (hrg.2.2.2.symm ▸ hg.2)
          rw [hSeq, hAfeq, hAgeq, finite_add_finite]
          rw [hAfeq, hAgeq, finite_add_finite] at hchain
          change TINT_LEM_00011_rpow S p ≤ (Af + Ag) * TINT_LEM_00011_rpow S (p / q) at hchain
          change S ≤ Af + Ag
          have hSp_split : TINT_LEM_00011_rpow S p = S * TINT_LEM_00011_rpow S (p / q) := by
            have heq : p = 1 + p / q := by
              have hpm1 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
              have hpne : p ≠ 0 := ne_of_gt hp0
              dsimp only [q]; field_simp [hpm1, hpne]; ring
            conv_lhs => rw [heq]
            rw [TINT_LEM_00011_rpow_properties.2.2.2.1 S 1 (p / q) hSpos, rpow_one_right hS0]
          rw [hSp_split] at hchain
          exact le_of_mul_le_mul_right hchain (rpow_pos_of_pos hSpos (p / q))
      · -- Caso `p = 1`
        have hp_eq : p = 1 := le_antisymm (not_lt.mp hp1) hp
        subst hp_eq
        unfold TINT_DEF_00034_lpNorm
        simp only [div_one, nnPow_one_right]
        have hfp_m : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (ofRealFun fr x)) :=
          nnMeasurable_extAbs hfr_ext
        have hgp_m : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (ofRealFun gr x)) :=
          nnMeasurable_extAbs hgr_ext
        have hpt : ∀ x : X,
            extAbs (TINT_THM_00042_lpAdd f g x) ≤
              extAbs (ofRealFun fr x) + extAbs (ofRealFun gr x) := fun x => by
          simp only [TINT_THM_00042_lpAdd, ofRealFun, extAbs_fin,
            ofReal_of_nonneg (abs_nonneg _), finite_add_finite]
          exact abs_add_le (fr x) (gr x)
        calc TINT_DEF_00026_nnIntegral μ (fun x => extAbs (TINT_THM_00042_lpAdd f g x))
            ≤ TINT_DEF_00026_nnIntegral μ (fun x => extAbs (ofRealFun fr x) + extAbs (ofRealFun gr x)) :=
              (TINT_PRO_00032_mono_homog_null μ _ _).1 hpt
          _ = TINT_DEF_00026_nnIntegral μ (fun x => extAbs (ofRealFun fr x)) +
              TINT_DEF_00026_nnIntegral μ (fun x => extAbs (ofRealFun gr x)) :=
              (TINT_COR_00007_add_and_linear μ hfp_m hgp_m).1
  exact ⟨⟨hadd_ext_m, lt_of_le_of_lt hle (add_lt_posInf hf.2 hg.2)⟩, hle⟩

/-- `TINT-THM-00042` (Estructura vectorial y seminorma sobre `ℒ^p_ℝ(μ)`). -/
theorem TINT_THM_00042_lpReal_vector_seminorm {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    TINT_DEF_00034_InLp μ e (ofRealFun (fun _ : X => (0 : ℝ))) ∧
    (∀ (f g : X → ℝ),
      TINT_DEF_00034_InLp μ e (ofRealFun f) → TINT_DEF_00034_InLp μ e (ofRealFun g) →
      TINT_DEF_00034_InLp μ e (ofRealFun (fun x => f x + g x)) ∧
      (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => f x + g x))).toReal ≤
        (TINT_DEF_00034_lpNorm μ e (ofRealFun f)).toReal +
        (TINT_DEF_00034_lpNorm μ e (ofRealFun g)).toReal) ∧
    (∀ (c : ℝ) (f : X → ℝ),
      TINT_DEF_00034_InLp μ e (ofRealFun f) →
      TINT_DEF_00034_InLp μ e (ofRealFun (fun x => c * f x)) ∧
      (TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => c * f x))).toReal =
        |c| * (TINT_DEF_00034_lpNorm μ e (ofRealFun f)).toReal) := by
  have hz_m : TINT_DEF_00023_ExtMeasurable M (ofRealFun (fun _ : X => (0 : ℝ))) :=
    extMeasurable_const M (.finite 0)
  have hz0 : TINT_DEF_00034_lpNorm μ e (ofRealFun (fun _ : X => (0 : ℝ))) = 0 :=
    (TINT_PRO_00037_homog_ae_zero μ e).2.2 _ hz_m |>.mpr ⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩
  refine ⟨⟨hz_m, by rw [hz0]; trivial⟩, ?_, ?_⟩
  · intro f g hf hg
    have hmink := TINT_THM_00042_minkowski μ e hf hg
    have heq : TINT_THM_00042_lpAdd (ofRealFun f) (ofRealFun g) = ofRealFun (fun x => f x + g x) := by
      funext x; rfl
    rw [heq] at hmink
    refine ⟨hmink.1, ?_⟩
    have hto := toReal_le_toReal (add_lt_posInf hf.2 hg.2) hmink.2
    rwa [toReal_add hf.2 hg.2] at hto
  · intro c f hf
    have hsmul_eq : (fun x => TINT_CNV_00002_mulMeasure (.finite c) (ofRealFun f x)) =
        ofRealFun (fun x => c * f x) := by
      funext x; simp [ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    have hhom := (TINT_PRO_00037_homog_ae_zero μ e).2.1 c (ofRealFun f) hf.1
    rw [hsmul_eq] at hhom
    have hcf_m : TINT_DEF_00023_ExtMeasurable M (ofRealFun (fun x => c * f x)) :=
      realMeasurable_smul hf.1 c
    have hcf_fin : TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => c * f x)) < posInf := by
      rw [hhom]
      obtain ⟨A, hA, hAeq⟩ := (lt_posInf_iff_exists_finite _).mp hf.2
      rw [hAeq, ofReal_of_nonneg (abs_nonneg c), finite_mul_finite]; trivial
    refine ⟨⟨hcf_m, hcf_fin⟩, ?_⟩
    rw [hhom, toReal_mul (by rw [ofReal_of_nonneg (abs_nonneg c)]; trivial) hf.2,
      toReal_ofReal_of_nonneg (abs_nonneg c)]


/-! ### `TINT-DEF-00035` (§8.2.6): Espacios normados, de Banach, de Hilbert y cociente `L^p(μ)` -/

/-- `TINT-DEF-00035` (Parte 1a): Espacio normado real autocontenido. -/
structure TINT_DEF_00035_RealNormedSpace (V : Type*) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : ℝ → V → V
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ u, add zero u = u
  neg_add_cancel : ∀ u, add (neg u) u = zero
  one_smul : ∀ u, smul 1 u = u
  mul_smul : ∀ a b u, smul (a * b) u = smul a (smul b u)
  smul_add : ∀ a u v, smul a (add u v) = add (smul a u) (smul a v)
  add_smul : ∀ a b u, smul (a + b) u = add (smul a u) (smul b u)
  norm : V → ℝ
  norm_nonneg : ∀ u, 0 ≤ norm u
  norm_eq_zero_iff : ∀ u, norm u = 0 ↔ u = zero
  norm_smul : ∀ a u, norm (smul a u) = |a| * norm u
  norm_add_le : ∀ u v, norm (add u v) ≤ norm u + norm v

/-- `TINT-DEF-00035` (Parte 1b): Sucesión de Cauchy en un espacio normado real. -/
def TINT_DEF_00035_IsCauchy {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u : ℕ → V) : Prop :=
  ∀ ε > 0, ∃ N₀ : ℕ, ∀ k ≥ N₀, ∀ m ≥ N₀, N.norm (N.add (u k) (N.neg (u m))) < ε

/-- `TINT-DEF-00035` (Parte 1c): Convergencia en norma hacia `v`. -/
def TINT_DEF_00035_TendstoNorm {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V)
    (u : ℕ → V) (v : V) : Prop :=
  Tendsto (fun k => N.norm (N.add (u k) (N.neg v))) atTop (nhds 0)

/-- `TINT-DEF-00035` (Parte 1d): Subconjunto cerrado secuencialmente en un espacio normado real. -/
def TINT_DEF_00035_IsClosedSet {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (S : Set V) : Prop :=
  ∀ u : ℕ → V, (∀ k, u k ∈ S) → ∀ v : V, TINT_DEF_00035_TendstoNorm N u v → v ∈ S

/-- `TINT-DEF-00035` (Parte 1e): Subconjunto denso en un espacio normado real. -/
def TINT_DEF_00035_IsDenseSet {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (S : Set V) : Prop :=
  ∀ v : V, ∀ ε > 0, ∃ u ∈ S, N.norm (N.add v (N.neg u)) < ε

/-- `TINT-DEF-00035` (Parte 1f): Espacio de Banach real (completo en su norma). -/
def TINT_DEF_00035_IsBanachSpace {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) : Prop :=
  ∀ u : ℕ → V, TINT_DEF_00035_IsCauchy N u → ∃ v : V, TINT_DEF_00035_TendstoNorm N u v

/-- `TINT-DEF-00035` (Parte 2a): Espacio real con producto interno autocontenido. -/
structure TINT_DEF_00035_RealInnerProductSpace (V : Type*) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : ℝ → V → V
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ u, add zero u = u
  neg_add_cancel : ∀ u, add (neg u) u = zero
  one_smul : ∀ u, smul 1 u = u
  mul_smul : ∀ a b u, smul (a * b) u = smul a (smul b u)
  smul_add : ∀ a u v, smul a (add u v) = add (smul a u) (smul a v)
  add_smul : ∀ a b u, smul (a + b) u = add (smul a u) (smul b u)
  inner : V → V → ℝ
  inner_add_left : ∀ u v w, inner (add u v) w = inner u w + inner v w
  inner_smul_left : ∀ a u v, inner (smul a u) v = a * inner u v
  inner_symm : ∀ u v, inner u v = inner v u
  inner_self_nonneg : ∀ u, 0 ≤ inner u u
  inner_self_eq_zero_iff : ∀ u, inner u u = 0 ↔ u = zero

/-- Norma inducida por un producto interno real: `‖u‖ := √⟨u, u⟩`. -/
noncomputable def innerInducedNorm {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V)
    (u : V) : ℝ :=
  Real.sqrt (H.inner u u)

lemma inner_cauchy_schwarz {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V) (u v : V) :
    |H.inner u v| ≤ innerInducedNorm H u * innerInducedNorm H v := by
  have hadd_r : ∀ x y z, H.inner x (H.add y z) = H.inner x y + H.inner x z := fun x y z => by
    rw [H.inner_symm, H.inner_add_left, H.inner_symm y x, H.inner_symm z x]
  have hsmul_r : ∀ a x y, H.inner x (H.smul a y) = a * H.inner x y := fun a x y => by
    rw [H.inner_symm, H.inner_smul_left, H.inner_symm y x]
  have hquad : ∀ t : ℝ, 0 ≤ H.inner u u + 2 * t * H.inner u v + t ^ 2 * H.inner v v := fun t => by
    have hnn := H.inner_self_nonneg (H.add u (H.smul t v))
    rw [H.inner_add_left, hadd_r, hadd_r, H.inner_smul_left, hsmul_r, hsmul_r,
      H.inner_smul_left, H.inner_symm v u] at hnn
    linarith
  set A := H.inner u u
  set B := H.inner u v
  set C := H.inner v v
  have hA : 0 ≤ A := H.inner_self_nonneg u
  have hC : 0 ≤ C := H.inner_self_nonneg v
  have hsq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC with hC0 | hCpos
    · have hB0 : B = 0 := by
        by_contra hBne
        have h := hquad (-(A + 1) / (2 * B))
        rw [← hC0, mul_zero, add_zero] at h
        have h2B : (2 : ℝ) * B ≠ 0 := mul_ne_zero two_ne_zero hBne
        have hcalc : A + 2 * (-(A + 1) / (2 * B)) * B = -1 := by field_simp [h2B]; ring
        linarith
      rw [hB0, ← hC0]; norm_num
    · have h := hquad (-B / C)
      have hCne : C ≠ 0 := ne_of_gt hCpos
      have hcalc : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
        field_simp [hCne]; ring
      rw [hcalc, le_div_iff₀ hCpos, zero_mul] at h
      linarith
  have hprod_nn : 0 ≤ innerInducedNorm H u * innerInducedNorm H v :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq_eq : (innerInducedNorm H u * innerInducedNorm H v) ^ 2 = A * C := by
    rw [mul_pow, innerInducedNorm, innerInducedNorm, Real.sq_sqrt hA, Real.sq_sqrt hC]
  nlinarith [sq_nonneg (|B| - innerInducedNorm H u * innerInducedNorm H v), sq_abs B, abs_nonneg B]

/-- Espacio normado inducido por un producto interno real. -/
noncomputable def innerToNormedSpace {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V) :
    TINT_DEF_00035_RealNormedSpace V where
  zero := H.zero
  add := H.add
  neg := H.neg
  smul := H.smul
  add_assoc := H.add_assoc
  add_comm := H.add_comm
  zero_add := H.zero_add
  neg_add_cancel := H.neg_add_cancel
  one_smul := H.one_smul
  mul_smul := H.mul_smul
  smul_add := H.smul_add
  add_smul := H.add_smul
  norm := innerInducedNorm H
  norm_nonneg := fun _ => Real.sqrt_nonneg _
  norm_eq_zero_iff := fun u => by
    unfold innerInducedNorm
    rw [Real.sqrt_eq_zero (H.inner_self_nonneg u), H.inner_self_eq_zero_iff]
  norm_smul := fun a u => by
    unfold innerInducedNorm
    have h1 : H.inner (H.smul a u) (H.smul a u) = a ^ 2 * H.inner u u := by
      rw [H.inner_smul_left, H.inner_symm, H.inner_smul_left, H.inner_symm]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  norm_add_le := fun u v => by
    have hadd_r : ∀ x y z, H.inner x (H.add y z) = H.inner x y + H.inner x z := fun x y z => by
      rw [H.inner_symm, H.inner_add_left, H.inner_symm y x, H.inner_symm z x]
    have hsq : H.inner (H.add u v) (H.add u v) =
        H.inner u u + 2 * H.inner u v + H.inner v v := by
      rw [H.inner_add_left, hadd_r, hadd_r, H.inner_symm v u]; ring
    have hcs : H.inner u v ≤ innerInducedNorm H u * innerInducedNorm H v :=
      le_trans (le_abs_self _) (inner_cauchy_schwarz H u v)
    have hsq_u : (innerInducedNorm H u) ^ 2 = H.inner u u := Real.sq_sqrt (H.inner_self_nonneg u)
    have hsq_v : (innerInducedNorm H v) ^ 2 = H.inner v v := Real.sq_sqrt (H.inner_self_nonneg v)
    have hsq_uv : (innerInducedNorm H (H.add u v)) ^ 2 = H.inner (H.add u v) (H.add u v) :=
      Real.sq_sqrt (H.inner_self_nonneg _)
    have h1 : 0 ≤ innerInducedNorm H (H.add u v) := Real.sqrt_nonneg _
    have h2 : 0 ≤ innerInducedNorm H u + innerInducedNorm H v :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith

/-- `TINT-DEF-00035` (Parte 2b): Espacio de Hilbert real (espacio con producto interno completo). -/
def TINT_DEF_00035_IsHilbertSpace {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V) : Prop :=
  TINT_DEF_00035_IsBanachSpace (innerToNormedSpace H)

/-- `TINT-DEF-00035` (Parte 3a): Relación de equivalencia `f ~_μ g` (`f = g` `μ`-c.t.p.) en `ℒ^p(μ)`. -/
def TINT_DEF_00035_aeRel {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    (f g : { h : X → TINT_DEF_00015_ExtReal // TINT_DEF_00034_InLp μ e h }) : Prop :=
  TINT_DEF_00027_AlmostEverywhere μ (fun x => f.1 x = g.1 x)

/-! ### `TINT-PRO-00038` (§8.2.7): Buena definición de operaciones, norma y producto interno en `L^p(μ)` -/

/-- `TINT-PRO-00038` (Parte 1): `~_μ` es una relación de equivalencia sobre `ℒ^p(μ)`. -/
theorem TINT_PRO_00038_aeRel_equiv {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    Equivalence (TINT_DEF_00035_aeRel μ e) where
  refl := fun _ => ⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩
  symm := fun ⟨N, hNm, hN0, h⟩ => ⟨N, hNm, hN0, fun x hx => (h x hx).symm⟩
  trans := fun ⟨N1, hN1m, hN10, h1⟩ ⟨N2, hN2m, hN20, h2⟩ =>
    ⟨N1 ∪ N2, M.union_mem hN1m hN2m,
      le_antisymm (by have := measure_union_le μ hN1m hN2m; rwa [hN10, hN20, add_zero] at this) (zero_le _),
      fun x hx => Eq.trans (h1 x fun h => hx (Or.inl h)) (h2 x fun h => hx (Or.inr h))⟩

/-- Setoide asociado a `~_μ` sobre `ℒ^p(μ)`. -/
def lpSetoid {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    Setoid { h : X → TINT_DEF_00015_ExtReal // TINT_DEF_00034_InLp μ e h } where
  r := TINT_DEF_00035_aeRel μ e
  iseqv := TINT_PRO_00038_aeRel_equiv μ e

/-- `TINT-DEF-00035` (Parte 3b): Espacio cociente `L^p(X, ℳ, μ) := ℒ^p(μ) / ~_μ`. -/
def TINT_DEF_00035_LpQuotient {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) : Type _ :=
  Quotient (lpSetoid μ e)

/-- Helper: pertenencia al cociente de `0`. -/
lemma zero_inLp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    TINT_DEF_00034_InLp μ e (ofRealFun (fun _ : X => (0 : ℝ))) :=
  (TINT_THM_00042_lpReal_vector_seminorm μ e).1

/-- Helper: pertenencia al cociente de `c · f̃`. -/
lemma smul_realRep_inLp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) (c : ℝ)
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00034_InLp μ e f) :
    TINT_DEF_00034_InLp μ e (ofRealFun (fun x => c * TINT_PRO_00037_realRep f x)) := by
  have hrf := TINT_PRO_00037_finite_ae_and_realRep μ hf
  have hfin : TINT_DEF_00034_lpNorm μ e (ofRealFun (TINT_PRO_00037_realRep f)) < posInf := by
    rw [hrf.2.2.2]; exact hf.2
  exact ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.2 c (TINT_PRO_00037_realRep f) ⟨hrf.2.1, hfin⟩).1

/-- Helper: `f ~_μ g → f̃ ~_μ g̃`. -/
lemma ae_realRep_congr {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {e : TINT_DEF_00034_Exponent}
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00034_InLp μ e f) (hg : TINT_DEF_00034_InLp μ e g)
    (hfg : TINT_DEF_00027_AlmostEverywhere μ (fun x => f x = g x)) :
    TINT_DEF_00027_AlmostEverywhere μ (fun x => TINT_PRO_00037_realRep f x = TINT_PRO_00037_realRep g x) := by
  obtain ⟨N1, hN1m, hN10, h1⟩ := (TINT_PRO_00037_finite_ae_and_realRep μ hf).2.2.1
  obtain ⟨N2, hN2m, hN20, h2⟩ := (TINT_PRO_00037_finite_ae_and_realRep μ hg).2.2.1
  obtain ⟨N3, hN3m, hN30, h3⟩ := hfg
  refine ⟨N1 ∪ N2 ∪ N3, M.union_mem (M.union_mem hN1m hN2m) hN3m, ?_, fun x hx => ?_⟩
  · have hu1 := measure_union_le μ (M.union_mem hN1m hN2m) hN3m
    have hu2 := measure_union_le μ hN1m hN2m
    rw [hN10, hN20, add_zero] at hu2
    have h12 : μ (N1 ∪ N2) = 0 := le_antisymm hu2 (zero_le _)
    rw [h12, hN30, add_zero] at hu1
    exact le_antisymm hu1 (zero_le _)
  · have hx1 : x ∉ N1 := fun h => hx (Or.inl (Or.inl h))
    have hx2 : x ∉ N2 := fun h => hx (Or.inl (Or.inr h))
    have hx3 : x ∉ N3 := fun h => hx (Or.inr h)
    have hfe : TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep f x) =
        TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep g x) := by
      have h1x : ofRealFun (TINT_PRO_00037_realRep f) x = f x := h1 x hx1
      have h2x : ofRealFun (TINT_PRO_00037_realRep g) x = g x := h2 x hx2
      have h3x : f x = g x := h3 x hx3
      exact h1x.trans (h3x.trans h2x.symm)
    exact TINT_DEF_00015_ExtReal.finite.inj hfe

/-- Helper: `ae` preserved under binary union. -/
lemma ae_and {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ : TINT_DEF_00020_Measure M} {P Q : X → Prop}
    (hP : TINT_DEF_00027_AlmostEverywhere μ P) (hQ : TINT_DEF_00027_AlmostEverywhere μ Q) :
    TINT_DEF_00027_AlmostEverywhere μ (fun x => P x ∧ Q x) := by
  obtain ⟨N1, hN1m, hN10, h1⟩ := hP
  obtain ⟨N2, hN2m, hN20, h2⟩ := hQ
  refine ⟨N1 ∪ N2, M.union_mem hN1m hN2m, ?_, fun x hx => ?_⟩
  · have hu := measure_union_le μ hN1m hN2m
    rw [hN10, hN20, add_zero] at hu; exact le_antisymm hu (zero_le _)
  · exact ⟨h1 x fun h => hx (Or.inl h), h2 x fun h => hx (Or.inr h)⟩

/-- `TINT-PRO-00038`: Elemento nulo `[0]` en `L^p(μ)`. -/
def TINT_PRO_00038_lpQuot_zero {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    TINT_DEF_00035_LpQuotient μ e :=
  Quotient.mk (lpSetoid μ e) ⟨ofRealFun (fun _ : X => (0 : ℝ)), zero_inLp μ e⟩

/-- `TINT-PRO-00038`: Suma `[f] + [g] := [f̃ + g̃]` bien definida en `L^p(μ)`. -/
noncomputable def TINT_PRO_00038_lpQuot_add {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    TINT_DEF_00035_LpQuotient μ e → TINT_DEF_00035_LpQuotient μ e → TINT_DEF_00035_LpQuotient μ e :=
  Quotient.lift₂
    (fun f g => Quotient.mk (lpSetoid μ e)
      ⟨TINT_THM_00042_lpAdd f.1 g.1, (TINT_THM_00042_minkowski μ e f.2 g.2).1⟩)
    (fun f1 g1 f2 g2 hf hg => by
      apply Quotient.sound
      have hrf := ae_realRep_congr μ f1.2 f2.2 hf
      have hrg := ae_realRep_congr μ g1.2 g2.2 hg
      refine ae_mono (ae_and hrf hrg) fun x ⟨hfx, hgx⟩ => ?_
      change TINT_THM_00042_lpAdd f1.1 g1.1 x = TINT_THM_00042_lpAdd f2.1 g2.1 x
      unfold TINT_THM_00042_lpAdd
      rw [hfx, hgx])

/-- `TINT-PRO-00038`: Producto escalar `c · [f] := [c · f̃]` bien definido en `L^p(μ)`. -/
noncomputable def TINT_PRO_00038_lpQuot_smul {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) (c : ℝ) :
    TINT_DEF_00035_LpQuotient μ e → TINT_DEF_00035_LpQuotient μ e :=
  Quotient.lift
    (fun f => Quotient.mk (lpSetoid μ e)
      ⟨ofRealFun (fun x => c * TINT_PRO_00037_realRep f.1 x), smul_realRep_inLp μ e c f.2⟩)
    (fun f1 f2 hf => by
      apply Quotient.sound
      refine ae_mono (ae_realRep_congr μ f1.2 f2.2 hf) fun x hfx => ?_
      change TINT_DEF_00015_ExtReal.finite (c * TINT_PRO_00037_realRep f1.1 x) =
        TINT_DEF_00015_ExtReal.finite (c * TINT_PRO_00037_realRep f2.1 x)
      rw [hfx])

/-- `TINT-PRO-00038`: Opuesto `-[f] := (-1) · [f]` en `L^p(μ)`. -/
noncomputable def TINT_PRO_00038_lpQuot_neg {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    TINT_DEF_00035_LpQuotient μ e → TINT_DEF_00035_LpQuotient μ e :=
  TINT_PRO_00038_lpQuot_smul μ e (-1)

/-- `TINT-PRO-00038`: Norma `‖[f]‖_p := (‖f‖_p).toReal` bien definida en `L^p(μ)`. -/
noncomputable def TINT_PRO_00038_lpQuot_norm {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    TINT_DEF_00035_LpQuotient μ e → ℝ :=
  Quotient.lift (fun f => (TINT_DEF_00034_lpNorm μ e f.1).toReal)
    (fun f1 f2 hf =>
      congrArg TINT_DEF_00015_NNExtReal.toReal
        ((TINT_PRO_00037_homog_ae_zero μ e).1 f1.1 f2.1 f1.2.1 f2.2.1 hf))

lemma realRep_ofReal {X : Type*} (f : X → ℝ) : TINT_PRO_00037_realRep (ofRealFun f) = f := by
  funext x; rfl

/-- `TINT-PRO-00038` (Parte 2): `(L^p(μ), ‖·‖_p)` es un espacio normado real. -/
noncomputable def TINT_PRO_00038_lpQuot_normedSpace {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) :
    TINT_DEF_00035_RealNormedSpace (TINT_DEF_00035_LpQuotient μ e) where
  zero := TINT_PRO_00038_lpQuot_zero μ e
  add := TINT_PRO_00038_lpQuot_add μ e
  neg := TINT_PRO_00038_lpQuot_neg μ e
  smul := TINT_PRO_00038_lpQuot_smul μ e
  add_assoc := fun F G H => by
    induction F using Quotient.inductionOn with | h f =>
    induction G using Quotient.inductionOn with | h g =>
    induction H using Quotient.inductionOn with | h h =>
    apply Quotient.sound
    exact ⟨∅, M.empty_mem, μ.empty, fun x _ => by
      change TINT_DEF_00015_ExtReal.finite
          ((TINT_PRO_00037_realRep f.1 x + TINT_PRO_00037_realRep g.1 x) + TINT_PRO_00037_realRep h.1 x) =
        TINT_DEF_00015_ExtReal.finite
          (TINT_PRO_00037_realRep f.1 x + (TINT_PRO_00037_realRep g.1 x + TINT_PRO_00037_realRep h.1 x))
      rw [add_assoc]⟩
  add_comm := fun F G => by
    induction F using Quotient.inductionOn with | h f =>
    induction G using Quotient.inductionOn with | h g =>
    apply Quotient.sound
    exact ⟨∅, M.empty_mem, μ.empty, fun x _ => by
      change TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep f.1 x + TINT_PRO_00037_realRep g.1 x) =
        TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep g.1 x + TINT_PRO_00037_realRep f.1 x)
      rw [add_comm]⟩
  zero_add := fun F => by
    induction F using Quotient.inductionOn with | h f =>
    apply Quotient.sound
    refine ae_mono (TINT_PRO_00037_finite_ae_and_realRep μ f.2).2.2.1 fun x hx => ?_
    change TINT_DEF_00015_ExtReal.finite (0 + TINT_PRO_00037_realRep f.1 x) = f.1 x
    rw [zero_add]; exact hx
  neg_add_cancel := fun F => by
    induction F using Quotient.inductionOn with | h f =>
    apply Quotient.sound
    exact ⟨∅, M.empty_mem, μ.empty, fun x _ => by
      change TINT_DEF_00015_ExtReal.finite
          ((-1) * TINT_PRO_00037_realRep f.1 x + TINT_PRO_00037_realRep f.1 x) =
        TINT_DEF_00015_ExtReal.finite 0
      congr 1; ring⟩
  one_smul := fun F => by
    induction F using Quotient.inductionOn with | h f =>
    apply Quotient.sound
    refine ae_mono (TINT_PRO_00037_finite_ae_and_realRep μ f.2).2.2.1 fun x hx => ?_
    change TINT_DEF_00015_ExtReal.finite (1 * TINT_PRO_00037_realRep f.1 x) = f.1 x
    rw [one_mul]; exact hx
  mul_smul := fun a b F => by
    induction F using Quotient.inductionOn with | h f =>
    apply Quotient.sound
    exact ⟨∅, M.empty_mem, μ.empty, fun x _ => by
      change TINT_DEF_00015_ExtReal.finite ((a * b) * TINT_PRO_00037_realRep f.1 x) =
        TINT_DEF_00015_ExtReal.finite (a * (b * TINT_PRO_00037_realRep f.1 x))
      rw [mul_assoc]⟩
  smul_add := fun a F G => by
    induction F using Quotient.inductionOn with | h f =>
    induction G using Quotient.inductionOn with | h g =>
    apply Quotient.sound
    exact ⟨∅, M.empty_mem, μ.empty, fun x _ => by
      change TINT_DEF_00015_ExtReal.finite
          (a * (TINT_PRO_00037_realRep f.1 x + TINT_PRO_00037_realRep g.1 x)) =
        TINT_DEF_00015_ExtReal.finite
          (a * TINT_PRO_00037_realRep f.1 x + a * TINT_PRO_00037_realRep g.1 x)
      rw [mul_add]⟩
  add_smul := fun a b F => by
    induction F using Quotient.inductionOn with | h f =>
    apply Quotient.sound
    exact ⟨∅, M.empty_mem, μ.empty, fun x _ => by
      change TINT_DEF_00015_ExtReal.finite ((a + b) * TINT_PRO_00037_realRep f.1 x) =
        TINT_DEF_00015_ExtReal.finite
          (a * TINT_PRO_00037_realRep f.1 x + b * TINT_PRO_00037_realRep f.1 x)
      rw [add_mul]⟩
  norm := TINT_PRO_00038_lpQuot_norm μ e
  norm_nonneg := fun F => by
    induction F using Quotient.inductionOn with | h f =>
    exact TINT_DEF_00015_NNExtReal.toReal_nonneg _
  norm_eq_zero_iff := fun F => by
    induction F using Quotient.inductionOn with | h f =>
    dsimp only [TINT_PRO_00038_lpQuot_norm, TINT_PRO_00038_lpQuot_zero]
    rw [Quotient.lift_mk]
    constructor
    · intro h0
      obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp f.2.2
      rw [hreq] at h0
      have hr : r = 0 := h0
      have hn0 : TINT_DEF_00034_lpNorm μ e f.1 = 0 := by rw [hreq]; apply ext_finite; exact hr
      have hae := (TINT_PRO_00037_homog_ae_zero μ e).2.2 f.1 f.2.1 |>.mp hn0
      exact Quotient.sound hae
    · intro heq
      have hae : TINT_DEF_00027_AlmostEverywhere μ (fun x => f.1 x = ofRealFun (fun _ => (0 : ℝ)) x) :=
        Quotient.exact heq
      have hn0 := (TINT_PRO_00037_homog_ae_zero μ e).2.2 f.1 f.2.1 |>.mpr hae
      rw [hn0]; rfl
  norm_smul := fun a F => by
    induction F using Quotient.inductionOn with | h f =>
    dsimp only [TINT_PRO_00038_lpQuot_norm, TINT_PRO_00038_lpQuot_smul]
    rw [Quotient.lift_mk, Quotient.lift_mk]
    have hrf := TINT_PRO_00037_finite_ae_and_realRep μ f.2
    have hfin : TINT_DEF_00034_lpNorm μ e (ofRealFun (TINT_PRO_00037_realRep f.1)) < posInf := by
      rw [hrf.2.2.2]; exact f.2.2
    have hsc := ((TINT_THM_00042_lpReal_vector_seminorm μ e).2.2 a (TINT_PRO_00037_realRep f.1)
      ⟨hrf.2.1, hfin⟩).2
    rwa [hrf.2.2.2] at hsc
  norm_add_le := fun F G => by
    induction F using Quotient.inductionOn with | h f =>
    induction G using Quotient.inductionOn with | h g =>
    dsimp only [TINT_PRO_00038_lpQuot_norm, TINT_PRO_00038_lpQuot_add]
    rw [Quotient.lift₂_mk, Quotient.lift_mk, Quotient.lift_mk]
    have hmink := (TINT_THM_00042_minkowski μ e f.2 g.2).2
    have hto := toReal_le_toReal (add_lt_posInf f.2.2 g.2.2) hmink
    rwa [toReal_add f.2.2 g.2.2] at hto

/-- `TINT-PRO-00038` (Parte 2, caso degenerado): Si `μ(X) = 0`, entonces `L^p(μ) = {[0]}`. -/
theorem TINT_PRO_00038_lpQuot_trivial_of_zero_measure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent) (hμ0 : μ Set.univ = 0)
    (F : TINT_DEF_00035_LpQuotient μ e) :
    F = TINT_PRO_00038_lpQuot_zero μ e := by
  induction F using Quotient.inductionOn with | h f =>
  exact Quotient.sound ⟨Set.univ, M.univ_mem, hμ0, fun x hx => False.elim (hx trivial)⟩

/-- `TINT-PRO-00038` (Parte 3a): Producto interno bien definido `⟨[f], [g]⟩_{L²} := ∫_X f̃ g̃ dμ`. -/
noncomputable def TINT_PRO_00038_l2Quot_inner {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    TINT_DEF_00035_LpQuotient μ (.fin 2 (by norm_num)) →
    TINT_DEF_00035_LpQuotient μ (.fin 2 (by norm_num)) → ℝ :=
  Quotient.lift₂
    (fun f g => l1IntegralR μ (fun x => TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep g.1 x))
    (fun f1 g1 f2 g2 hf hg => by
      have hconj2 : TINT_DEF_00034_conjExponent (.fin 2 (by norm_num)) = .fin 2 (by norm_num) := by
        have := TINT_DEF_00034_conj_identity.2.2.1 2 (by norm_num)
        have hq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
        simpa [hq] using this.2.2
      have hg1_c : TINT_DEF_00034_InLp μ (TINT_DEF_00034_conjExponent (.fin 2 (by norm_num))) g1.1 := by
        rw [hconj2]; exact g1.2
      have hg2_c : TINT_DEF_00034_InLp μ (TINT_DEF_00034_conjExponent (.fin 2 (by norm_num))) g2.1 := by
        rw [hconj2]; exact g2.2
      have hl1 := (TINT_THM_00041_holder_l1 μ (.fin 2 (by norm_num)) f1.2 hg1_c).1
      have hl2 := (TINT_THM_00041_holder_l1 μ (.fin 2 (by norm_num)) f2.2 hg2_c).1
      have hae : TINT_DEF_00027_AlmostEverywhere μ
          (fun x => ofRealFun (fun y => TINT_PRO_00037_realRep f1.1 y * TINT_PRO_00037_realRep g1.1 y) x =
            ofRealFun (fun y => TINT_PRO_00037_realRep f2.1 y * TINT_PRO_00037_realRep g2.1 y) x) :=
        ae_mono (ae_and (ae_realRep_congr μ f1.2 f2.2 hf) (ae_realRep_congr μ g1.2 g2.2 hg))
          fun x ⟨hfx, hgx⟩ => by
            change TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep f1.1 x * TINT_PRO_00037_realRep g1.1 x) =
              TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep f2.1 x * TINT_PRO_00037_realRep g2.1 x)
            rw [hfx, hgx]
      exact (TINT_PRO_00033_ae_invariance μ hl2 hl1.1 hae).2)

/-- `TINT-PRO-00038` (Parte 3b): Estructura de espacio con producto interno real sobre `L²(μ)`,
cuya norma inducida coincide exactamente con `‖·‖₂` y cumple Cauchy–Schwarz. -/
noncomputable def TINT_PRO_00038_l2Quot_innerProductSpace {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    TINT_DEF_00035_RealInnerProductSpace (TINT_DEF_00035_LpQuotient μ (.fin 2 (by norm_num))) :=
  let e2 : TINT_DEF_00034_Exponent := .fin 2 (by norm_num)
  let N2 := TINT_PRO_00038_lpQuot_normedSpace μ e2
  have hconj2 : TINT_DEF_00034_conjExponent e2 = e2 := by
    have := TINT_DEF_00034_conj_identity.2.2.1 2 (by norm_num)
    have hq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    simpa [e2, hq] using this.2.2
  { zero := N2.zero
    add := N2.add
    neg := N2.neg
    smul := N2.smul
    add_assoc := N2.add_assoc
    add_comm := N2.add_comm
    zero_add := N2.zero_add
    neg_add_cancel := N2.neg_add_cancel
    one_smul := N2.one_smul
    mul_smul := N2.mul_smul
    smul_add := N2.smul_add
    add_smul := N2.add_smul
    inner := TINT_PRO_00038_l2Quot_inner μ
    inner_add_left := fun F G H => by
      induction F using Quotient.inductionOn with | h f =>
      induction G using Quotient.inductionOn with | h g =>
      induction H using Quotient.inductionOn with | h h =>
      change l1IntegralR μ (fun x => TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd f.1 g.1) x *
          TINT_PRO_00037_realRep h.1 x) =
        l1IntegralR μ (fun x => TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep h.1 x) +
        l1IntegralR μ (fun x => TINT_PRO_00037_realRep g.1 x * TINT_PRO_00037_realRep h.1 x)
      have hh_c : TINT_DEF_00034_InLp μ (TINT_DEF_00034_conjExponent e2) h.1 := by rw [hconj2]; exact h.2
      have hf_l1 := (TINT_THM_00041_holder_l1 μ e2 f.2 hh_c).1
      have hg_l1 := (TINT_THM_00041_holder_l1 μ e2 g.2 hh_c).1
      have hlin := TINT_PRO_00033_linearity μ hf_l1 hg_l1 1 1
      have heq_f : TINT_DEF_00028_l1Add
          (fun x => extSmul 1 (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_PRO_00037_realRep h.1 y) x))
          (fun x => extSmul 1 (ofRealFun (fun y => TINT_PRO_00037_realRep g.1 y * TINT_PRO_00037_realRep h.1 y) x)) =
          ofRealFun (fun y => TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd f.1 g.1) y *
            TINT_PRO_00037_realRep h.1 y) := by
        funext x
        simp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, TINT_THM_00042_lpAdd,
          TINT_PRO_00037_realRep, extToReal, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
        congr 1; ring
      rw [heq_f] at hlin
      simpa [l1IntegralR] using hlin.2
    inner_smul_left := fun a F G => by
      induction F using Quotient.inductionOn with | h f =>
      induction G using Quotient.inductionOn with | h g =>
      change l1IntegralR μ (fun x =>
          TINT_PRO_00037_realRep (ofRealFun (fun z => a * TINT_PRO_00037_realRep f.1 z)) x *
          TINT_PRO_00037_realRep g.1 x) =
        a * l1IntegralR μ (fun x => TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep g.1 x)
      have hg_c : TINT_DEF_00034_InLp μ (TINT_DEF_00034_conjExponent e2) g.1 := by rw [hconj2]; exact g.2
      have hfg_l1 := (TINT_THM_00041_holder_l1 μ e2 f.2 hg_c).1
      have hlin := TINT_PRO_00033_linearity μ hfg_l1 hfg_l1 a 0
      have heq_f : TINT_DEF_00028_l1Add
          (fun x => extSmul a (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_PRO_00037_realRep g.1 y) x))
          (fun x => extSmul 0 (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_PRO_00037_realRep g.1 y) x)) =
          ofRealFun (fun y => TINT_PRO_00037_realRep (ofRealFun (fun z => a * TINT_PRO_00037_realRep f.1 z)) y *
            TINT_PRO_00037_realRep g.1 y) := by
        funext x
        simp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, TINT_PRO_00037_realRep, extToReal,
          TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
        congr 1; ring
      rw [heq_f] at hlin
      simpa [l1IntegralR] using hlin.2
    inner_symm := fun F G => by
      induction F using Quotient.inductionOn with | h f =>
      induction G using Quotient.inductionOn with | h g =>
      dsimp only [TINT_PRO_00038_l2Quot_inner]
      rw [Quotient.lift₂_mk, Quotient.lift₂_mk]
      congr 1; funext x; ring
    inner_self_nonneg := fun F => by
      induction F using Quotient.inductionOn with | h f =>
      dsimp only [TINT_PRO_00038_l2Quot_inner]
      rw [Quotient.lift₂_mk]
      rw [l1IntegralR_of_nonneg μ (fun x => mul_self_nonneg _)]
      exact TINT_DEF_00015_NNExtReal.toReal_nonneg _
    inner_self_eq_zero_iff := fun F => by
      induction F using Quotient.inductionOn with | h f =>
      have hself : TINT_PRO_00038_l2Quot_inner μ (Quotient.mk (lpSetoid μ e2) f)
          (Quotient.mk (lpSetoid μ e2) f) = (N2.norm (Quotient.mk (lpSetoid μ e2) f)) ^ 2 := by
        dsimp only [TINT_PRO_00038_l2Quot_inner, N2, TINT_PRO_00038_lpQuot_normedSpace,
          TINT_PRO_00038_lpQuot_norm]
        rw [Quotient.lift₂_mk, Quotient.lift_mk]
        rw [l1IntegralR_of_nonneg μ (fun x => mul_self_nonneg _)]
        have hrf := (TINT_PRO_00037_finite_ae_and_realRep μ f.2).2.2.2
        rw [← hrf]
        dsimp only [TINT_DEF_00034_lpNorm]
        have hsq_eq : (fun x => ofReal (TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep f.1 x)) =
            fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) 2 (by norm_num) := by
          funext x
          rw [ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (mul_self_nonneg _)]
          apply ext_finite
          show TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep f.1 x =
            TINT_LEM_00011_rpow |TINT_PRO_00037_realRep f.1 x| 2
          have hnat2 := TINT_LEM_00011_rpow_properties.1 |TINT_PRO_00037_realRep f.1 x| 2 (abs_nonneg _) (by omega)
          norm_cast at hnat2
          rw [hnat2, sq_abs]; ring
        rw [hsq_eq]
        have hint_fin : TINT_DEF_00026_nnIntegral μ
            (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) 2 (by norm_num)) < posInf := by
          have h := hrf.symm ▸ f.2.2
          dsimp only [TINT_DEF_00034_lpNorm] at h
          exact (nnPow_lt_posInf_iff _ (by positivity)).mp h
        obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hint_fin
        rw [hIeq]
        show I = (TINT_LEM_00011_rpow I (1 / 2)) ^ 2
        have hnat2 := TINT_LEM_00011_rpow_properties.1 (TINT_LEM_00011_rpow I (1 / 2)) 2 (rpow_nonneg I (1 / 2)) (by omega)
        norm_cast at hnat2
        rw [← hnat2, TINT_LEM_00011_rpow_properties.2.2.2.2.1 I (1 / 2) 2 hI0 (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, rpow_one_right hI0]
      rw [hself, sq_eq_zero_iff]
      exact N2.norm_eq_zero_iff _ }

/-- `TINT-PRO-00038` (Parte 3c): La norma inducida por `⟨·, ·⟩_{L²}` coincide exactamente con `‖·‖₂`
y se cumple Cauchy–Schwarz `|⟨F, G⟩_{L²}| ≤ ‖F‖₂ · ‖G‖₂`. -/
theorem TINT_PRO_00038_l2Quot_norm_and_cs {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M)
    (F G : TINT_DEF_00035_LpQuotient μ (.fin 2 (by norm_num))) :
    innerInducedNorm (TINT_PRO_00038_l2Quot_innerProductSpace μ) F =
      TINT_PRO_00038_lpQuot_norm μ (.fin 2 (by norm_num)) F ∧
    |TINT_PRO_00038_l2Quot_inner μ F G| ≤
      TINT_PRO_00038_lpQuot_norm μ (.fin 2 (by norm_num)) F *
        TINT_PRO_00038_lpQuot_norm μ (.fin 2 (by norm_num)) G := by
  have hnorm : ∀ U : TINT_DEF_00035_LpQuotient μ (.fin 2 (by norm_num)),
      innerInducedNorm (TINT_PRO_00038_l2Quot_innerProductSpace μ) U =
        TINT_PRO_00038_lpQuot_norm μ (.fin 2 (by norm_num)) U := fun U => by
    induction U using Quotient.inductionOn with | h f =>
    unfold innerInducedNorm
    change Real.sqrt (TINT_PRO_00038_l2Quot_inner μ (Quotient.mk (lpSetoid μ _) f)
      (Quotient.mk (lpSetoid μ _) f)) = TINT_PRO_00038_lpQuot_norm μ _ (Quotient.mk (lpSetoid μ _) f)
    dsimp only [TINT_PRO_00038_l2Quot_inner, TINT_PRO_00038_lpQuot_norm]
    rw [Quotient.lift₂_mk, Quotient.lift_mk, l1IntegralR_of_nonneg μ (fun x => mul_self_nonneg _)]
    have hrf := (TINT_PRO_00037_finite_ae_and_realRep μ f.2).2.2.2
    rw [← hrf]
    dsimp only [TINT_DEF_00034_lpNorm]
    have hsq_eq : (fun x => ofReal (TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep f.1 x)) =
        fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) 2 (by norm_num) := by
      funext x
      rw [ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (mul_self_nonneg _)]
      apply ext_finite
      show TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep f.1 x =
        TINT_LEM_00011_rpow |TINT_PRO_00037_realRep f.1 x| 2
      have hnat2 := TINT_LEM_00011_rpow_properties.1 |TINT_PRO_00037_realRep f.1 x| 2 (abs_nonneg _) (by omega)
      norm_cast at hnat2
      rw [hnat2, sq_abs]; ring
    rw [hsq_eq]
    have hint_fin : TINT_DEF_00026_nnIntegral μ
        (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) 2 (by norm_num)) < posInf := by
      have h := hrf.symm ▸ f.2.2
      dsimp only [TINT_DEF_00034_lpNorm] at h
      exact (nnPow_lt_posInf_iff _ (by positivity)).mp h
    obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hint_fin
    rw [hIeq]
    have hsq_r : (TINT_LEM_00011_rpow I (1 / 2)) ^ 2 = I := by
      have hnat2 := TINT_LEM_00011_rpow_properties.1 (TINT_LEM_00011_rpow I (1 / 2)) 2 (rpow_nonneg I (1 / 2)) (by omega)
      norm_cast at hnat2
      rw [← hnat2, TINT_LEM_00011_rpow_properties.2.2.2.2.1 I (1 / 2) 2 hI0 (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, rpow_one_right hI0]
    show Real.sqrt I = TINT_LEM_00011_rpow I (1 / 2)
    conv_lhs => rw [← hsq_r]
    exact Real.sqrt_sq (rpow_nonneg I (1 / 2))
  refine ⟨hnorm F, ?_⟩
  have hcs := inner_cauchy_schwarz (TINT_PRO_00038_l2Quot_innerProductSpace μ) F G
  rwa [hnorm F, hnorm G] at hcs

/-! ### `TINT-PRO-00039` (§8.2.8): Inclusión `L^r(μ) ⊆ L^p(μ)` en medida finita -/

/-- `TINT-PRO-00039` (Parte 1): Para `μ(X) < +∞` y `1 ≤ p < r ≤ ∞`,
`‖f‖_p ≤ μ(X)^(1/p - 1/r) · ‖f‖_r` (con `1/∞ := 0`). -/
theorem TINT_PRO_00039_finite_measure_norm_mono {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (hfin : TINT_DEF_00020_IsFinite μ)
    {p : ℝ} (hp : 1 ≤ p) (e₂ : TINT_DEF_00034_Exponent)
    (hlt : match e₂ with | .fin r _ => p < r | .infty => True)
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00023_ExtMeasurable M f) :
    let invDiff : ℝ := match e₂ with | .fin r _ => 1 / p - 1 / r | .infty => 1 / p
    have hdiff_pos : 0 < invDiff := by
      cases e₂ with
      | infty => dsimp only [invDiff]; positivity
      | fin r hr =>
        dsimp only [invDiff]
        have hp0 : 0 < p := by linarith
        exact sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hlt)
    TINT_DEF_00034_lpNorm μ (.fin p hp) f ≤
      TINT_DEF_00034_nnPow (μ Set.univ) invDiff hdiff_pos * TINT_DEF_00034_lpNorm μ e₂ f := by
  intro invDiff hdiff_pos
  have hp0 : 0 < p := by linarith
  obtain ⟨mX, hmX0, hmXeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  by_cases hμ0 : μ Set.univ = 0
  · have hf0 : TINT_DEF_00034_lpNorm μ (.fin p hp) f = 0 :=
      (TINT_PRO_00037_homog_ae_zero μ (.fin p hp)).2.2 f hf |>.mpr
        ⟨Set.univ, M.univ_mem, hμ0, fun x hx => False.elim (hx trivial)⟩
    rw [hf0]; exact zero_le _
  · have hmXpos : 0 < mX := lt_of_le_of_ne hmX0 fun h => hμ0 (by rw [hmXeq]; apply ext_finite; exact h.symm)
    cases e₂ with
    | infty =>
      by_cases hf_fin : TINT_DEF_00034_lpNorm μ .infty f < posInf
      · obtain ⟨B, hB0, hBeq⟩ := (lt_posInf_iff_exists_finite _).mp hf_fin
        have hae := TINT_PRO_00037_essSup_ae_bound μ hf hf_fin
        change TINT_DEF_00027_AlmostEverywhere μ
          (fun x => extAbs (f x) ≤ TINT_DEF_00034_lpNorm μ .infty f) at hae
        rw [hBeq] at hae
        have hle_ae : TINT_DEF_00027_AlmostEverywhere μ
            (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0 ≤
              ofReal (TINT_LEM_00011_rpow B p) * TINT_DEF_00024_nnIndicator Set.univ x) :=
          ae_mono hae fun x hx => by
            simp only [TINT_DEF_00024_nnIndicator, Set.mem_univ, if_true, mul_one]
            rw [ofReal_of_nonneg (rpow_nonneg B p)]
            exact nnPow_mono hp0 hx
        have hint_le : TINT_DEF_00026_nnIntegral μ
            (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0) ≤
            TINT_DEF_00034_nnPow (.finite B hB0) p hp0 * μ Set.univ := by
          calc TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0)
              ≤ TINT_DEF_00026_nnIntegral μ
                  (fun x => ofReal (TINT_LEM_00011_rpow B p) * TINT_DEF_00024_nnIndicator Set.univ x) :=
                (TINT_PRO_00032_ae_invariance μ).1 hle_ae
            _ = ofReal (TINT_LEM_00011_rpow B p) *
                  TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator Set.univ) :=
                (TINT_PRO_00032_mono_homog_null μ
                  (TINT_DEF_00024_nnIndicator Set.univ) (TINT_DEF_00024_nnIndicator Set.univ)).2.2.1
                  _ (rpow_nonneg B p)
            _ = TINT_DEF_00034_nnPow (.finite B hB0) p hp0 * μ Set.univ := by
                rw [nnIntegral_indicator μ M.univ_mem, ofReal_of_nonneg (rpow_nonneg B p)]; rfl
        dsimp only [TINT_DEF_00034_lpNorm, invDiff]
        change TINT_DEF_00034_nnPow
            (TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0))
            (1 / p) (by positivity) ≤
          TINT_DEF_00034_nnPow (μ Set.univ) (1 / p) (by positivity) *
            TINT_DEF_00034_lpNorm μ .infty f
        rw [hBeq]
        calc TINT_DEF_00034_nnPow
                (TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0))
                (1 / p) (by positivity)
            ≤ TINT_DEF_00034_nnPow (TINT_DEF_00034_nnPow (.finite B hB0) p hp0 * μ Set.univ)
                (1 / p) (by positivity) := nnPow_mono (by positivity) hint_le
          _ = TINT_DEF_00034_nnPow (μ Set.univ) (1 / p) (by positivity) * .finite B hB0 := by
              rw [nnPow_mul, mul_comm, nnPow_nnPow]
              congr 1
              rw [nnPow_congr_exp _ _ zero_lt_one (mul_one_div_cancel (ne_of_gt hp0)), nnPow_one_right]
      · have hinf : TINT_DEF_00034_essSup μ f = posInf := by
          cases h : TINT_DEF_00034_essSup μ f with
          | posInf => rfl
          | finite _ _ => exfalso; exact hf_fin (by change TINT_DEF_00034_essSup μ f < posInf; rw [h]; trivial)
        dsimp only [TINT_DEF_00034_lpNorm, invDiff]
        rw [hinf, hmXeq]
        have hpos_m : 0 < TINT_LEM_00011_rpow mX (1 / p) := rpow_pos_of_pos hmXpos (1 / p)
        show _ ≤ .finite (TINT_LEM_00011_rpow mX (1 / p)) (rpow_nonneg mX (1 / p)) * posInf
        rw [finite_mul_posInf_of_pos hpos_m]; exact le_posInf _
    | fin r hr =>
      have hr0 : 0 < r := by linarith
      have hpr : p < r := hlt
      let s := r / p
      have hs1 : 1 < s := (one_lt_div hp0).mpr hpr
      have hs0 : 0 < s := by linarith
      let s' := s / (s - 1)
      have hs_spec := TINT_DEF_00034_conj_identity.2.2.1 s hs1
      have hs'1 : 1 < s' := hs_spec.1
      have hs'0 : 0 < s' := by linarith
      have hconj : TINT_DEF_00034_conjExponent (.fin s (le_of_lt hs1)) = .fin s' (le_of_lt hs'1) :=
        hs_spec.2.2
      let fp : X → TINT_DEF_00015_ExtReal := fun x => (TINT_DEF_00034_nnPow (extAbs (f x)) p hp0).toExtReal
      let oneX : X → TINT_DEF_00015_ExtReal := fun x => (TINT_DEF_00024_nnIndicator Set.univ x).toExtReal
      have hfp_m : TINT_DEF_00023_ExtMeasurable M fp := nnMeasurable_extAbs_pow hf hp0
      have hone_m : TINT_DEF_00023_ExtMeasurable M oneX := nnMeasurable_nnIndicator M.univ_mem
      have hhold := TINT_THM_00041_holder μ (.fin s (le_of_lt hs1)) hfp_m hone_m
      rw [hconj] at hhold
      have hfp_abs : ∀ x : X, extAbs (fp x) = TINT_DEF_00034_nnPow (extAbs (f x)) p hp0 := fun x => by
        dsimp only [fp]
        cases TINT_DEF_00034_nnPow (extAbs (f x)) p hp0 with
        | posInf => rfl
        | finite a ha =>
          show extAbs (.finite a) = .finite a ha
          rw [extAbs_fin]
          rw [ofReal_of_nonneg (abs_nonneg a)]
          apply ext_finite
          exact abs_of_nonneg ha
      have hone_abs : ∀ x : X, extAbs (oneX x) = 1 := fun x => by
        dsimp only [oneX, TINT_DEF_00024_nnIndicator]
        rw [if_pos (Set.mem_univ x)]
        show extAbs (.finite 1) = .finite 1 zero_le_one
        rw [extAbs_fin, abs_one, ofReal_of_nonneg zero_le_one]
      have hlhs : (fun x => extAbs (fp x) * extAbs (oneX x)) =
          fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0 := by
        funext x; rw [hfp_abs x, hone_abs x, mul_one]
      have hf_s : TINT_DEF_00034_lpNorm μ (.fin s (le_of_lt hs1)) fp =
          TINT_DEF_00034_nnPow (TINT_DEF_00034_lpNorm μ (.fin r hr) f) p hp0 := by
        dsimp only [TINT_DEF_00034_lpNorm]
        have hps : p * s = r := by dsimp only [s]; rw [mul_div_cancel₀ _ (ne_of_gt hp0)]
        have heq_f : (fun x => TINT_DEF_00034_nnPow (extAbs (fp x)) s hs0) =
            fun x => TINT_DEF_00034_nnPow (extAbs (f x)) r hr0 := by
          funext x; rw [hfp_abs x, nnPow_nnPow]; exact nnPow_congr_exp _ _ _ hps
        rw [heq_f, nnPow_nnPow]
        exact nnPow_congr_exp _ _ _ (by dsimp only [s]; field_simp [ne_of_gt hp0, ne_of_gt hr0])
      have hone_s' : TINT_DEF_00034_lpNorm μ (.fin s' (le_of_lt hs'1)) oneX =
          TINT_DEF_00034_nnPow (μ Set.univ) (1 / s') (by positivity) := by
        dsimp only [TINT_DEF_00034_lpNorm]
        have heq1 : (fun x => TINT_DEF_00034_nnPow (extAbs (oneX x)) s' hs'0) =
            TINT_DEF_00024_nnIndicator Set.univ := by
          funext x; rw [hone_abs x, nnPow_one]; simp [TINT_DEF_00024_nnIndicator]
        rw [heq1, nnIntegral_indicator μ M.univ_mem]
      rw [hlhs, hf_s, hone_s'] at hhold
      dsimp only [TINT_DEF_00034_lpNorm, invDiff]
      calc TINT_DEF_00034_nnPow
              (TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0))
              (1 / p) (by positivity)
          ≤ TINT_DEF_00034_nnPow
              (TINT_DEF_00034_nnPow (TINT_DEF_00034_lpNorm μ (.fin r hr) f) p hp0 *
                TINT_DEF_00034_nnPow (μ Set.univ) (1 / s') (by positivity))
              (1 / p) (by positivity) := nnPow_mono (by positivity) hhold
        _ = TINT_DEF_00034_nnPow (μ Set.univ) (1 / p - 1 / r) hdiff_pos *
              TINT_DEF_00034_lpNorm μ (.fin r hr) f := by
            rw [nnPow_mul, nnPow_nnPow, mul_comm]
            have hcancel : TINT_DEF_00034_nnPow (TINT_DEF_00034_lpNorm μ (.fin r hr) f) (p * (1 / p))
                (mul_pos hp0 (by positivity)) = TINT_DEF_00034_lpNorm μ (.fin r hr) f := by
              rw [nnPow_congr_exp _ _ zero_lt_one (mul_one_div_cancel (ne_of_gt hp0)), nnPow_one_right]
            rw [hcancel, nnPow_nnPow]
            congr 1
            refine nnPow_congr_exp _ _ _ ?_
            have hs_inv : s⁻¹ + s'⁻¹ = 1 := hs_spec.2.1
            have h1s : s⁻¹ = p / r := by dsimp only [s]; field_simp [ne_of_gt hp0, ne_of_gt hr0]
            have h1s' : s'⁻¹ = 1 - p / r := by linarith
            rw [one_div, h1s']
            field_simp [ne_of_gt hp0, ne_of_gt hr0]

/-- `TINT-PRO-00039` (Parte 2): Inyección lineal continua `L^r(μ) ↪ L^p(μ)` en medida finita. -/
theorem TINT_PRO_00039_finite_measure_inclusion {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (hfin : TINT_DEF_00020_IsFinite μ)
    {p : ℝ} (hp : 1 ≤ p) (e₂ : TINT_DEF_00034_Exponent)
    (hlt : match e₂ with | .fin r _ => p < r | .infty => True) :
    let invDiff : ℝ := match e₂ with | .fin r _ => 1 / p - 1 / r | .infty => 1 / p
    let C : ℝ := TINT_LEM_00011_rpow (μ Set.univ).toReal invDiff
    ∃ ι : TINT_DEF_00035_LpQuotient μ e₂ → TINT_DEF_00035_LpQuotient μ (.fin p hp),
      Function.Injective ι ∧
      (∀ F G, ι (TINT_PRO_00038_lpQuot_add μ e₂ F G) =
        TINT_PRO_00038_lpQuot_add μ (.fin p hp) (ι F) (ι G)) ∧
      (∀ c F, ι (TINT_PRO_00038_lpQuot_smul μ e₂ c F) =
        TINT_PRO_00038_lpQuot_smul μ (.fin p hp) c (ι F)) ∧
      (∀ F, TINT_PRO_00038_lpQuot_norm μ (.fin p hp) (ι F) ≤
        C * TINT_PRO_00038_lpQuot_norm μ e₂ F) := by
  intro invDiff C
  have hdiff_pos : 0 < invDiff := by
    cases e₂ with
    | infty => dsimp only [invDiff]; positivity
    | fin r hr =>
      dsimp only [invDiff]
      exact sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hlt)
  obtain ⟨mX, hmX0, hmXeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  have hmem : ∀ f : X → TINT_DEF_00015_ExtReal,
      TINT_DEF_00034_InLp μ e₂ f → TINT_DEF_00034_InLp μ (.fin p hp) f := fun f hf => by
    refine ⟨hf.1, lt_of_le_of_lt (TINT_PRO_00039_finite_measure_norm_mono μ hfin hp e₂ hlt hf.1) ?_⟩
    obtain ⟨B, hB0, hBeq⟩ := (lt_posInf_iff_exists_finite _).mp hf.2
    rw [hmXeq, hBeq]
    show TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow mX invDiff) (rpow_nonneg mX invDiff) *
      .finite B hB0 < posInf
    rw [finite_mul_finite]; trivial
  let ι : TINT_DEF_00035_LpQuotient μ e₂ → TINT_DEF_00035_LpQuotient μ (.fin p hp) :=
    Quotient.lift (fun f => Quotient.mk (lpSetoid μ (.fin p hp)) ⟨f.1, hmem f.1 f.2⟩)
      (fun _ _ hfg => Quotient.sound hfg)
  refine ⟨ι, ?_, ?_, ?_, ?_⟩
  · intro F G hFG
    induction F using Quotient.inductionOn with | h f =>
    induction G using Quotient.inductionOn with | h g =>
    dsimp only [ι] at hFG
    rw [Quotient.lift_mk, Quotient.lift_mk] at hFG
    have hrel : (lpSetoid μ (.fin p hp)).r ⟨f.1, hmem f.1 f.2⟩ ⟨g.1, hmem g.1 g.2⟩ :=
      Quotient.exact hFG
    exact Quotient.sound hrel
  · intro F G
    induction F using Quotient.inductionOn with | h f =>
    induction G using Quotient.inductionOn with | h g =>
    exact Quotient.sound ⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩
  · intro c F
    induction F using Quotient.inductionOn with | h f =>
    exact Quotient.sound ⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩
  · intro F
    induction F using Quotient.inductionOn with | h f =>
    dsimp only [ι, TINT_PRO_00038_lpQuot_norm]
    rw [Quotient.lift_mk, Quotient.lift_mk]
    have hle := TINT_PRO_00039_finite_measure_norm_mono μ hfin hp e₂ hlt f.2.1
    have hfin_rhs : TINT_DEF_00034_nnPow (μ Set.univ) invDiff hdiff_pos *
        TINT_DEF_00034_lpNorm μ e₂ f.1 < posInf := by
      obtain ⟨B, hB0, hBeq⟩ := (lt_posInf_iff_exists_finite _).mp f.2.2
      rw [hmXeq, hBeq]
      show TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow mX invDiff) (rpow_nonneg mX invDiff) *
        .finite B hB0 < posInf
      rw [finite_mul_finite]; trivial
    have hto := toReal_le_toReal hfin_rhs hle
    have hfin_pow : TINT_DEF_00034_nnPow (μ Set.univ) invDiff hdiff_pos < posInf :=
      (nnPow_lt_posInf_iff _ hdiff_pos).mpr hfin
    rw [toReal_mul hfin_pow f.2.2] at hto
    have hC_eq : (TINT_DEF_00034_nnPow (μ Set.univ) invDiff hdiff_pos).toReal = C := by
      dsimp only [C]; rw [hmXeq]; rfl
    rwa [hC_eq] at hto

/-! ### `TINT-CEX-00020` (§8.2.9): Inclusiones estrictas en `(0, 1)` e incomparabilidad en `ℝ` -/

/-- Helper: `λ₁`-medibilidad de `f` continua en `(0, +∞)` extendida por `0` en `(-∞, 0]`. -/
lemma realMeasurable_of_continuousOn_Ioi {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Ioi 0)) :
    TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => if 0 < x then f x else 0) := by
  intro c
  have hopen : IsOpen { x : ℝ | 0 < x ∧ c < f x } := by
    have hpre := hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi (t := Set.Ioi c)
    simpa [Set.inter_def, Set.mem_preimage] using hpre
  have hmeas_open : { x : ℝ | 0 < x ∧ c < f x } ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    borelR_subset_lebesgue1D (fun _ hM => hM (Set.mem_setOf_eq.mpr hopen))
  have hmeas_le0 : { x : ℝ | x ≤ 0 } ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    have hco : ({ x : ℝ | x ≤ 0 })ᶜ = Set.Ioi 0 := by ext x; simp
    have h := borelR_subset_lebesgue1D
      (fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioi) : Set.Ioi (0 : ℝ) ∈ TINT_DEF_00019_borelSigmaR.sets)
    simpa [← hco] using TINT_DEF_00022_lebesgueSigma1D.compl_mem h
  by_cases hc : c < 0
  · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite c <
        TINT_DEF_00015_ExtReal.finite (if 0 < x then f x else 0) } =
        { x : ℝ | 0 < x ∧ c < f x } ∪ { x : ℝ | x ≤ 0 } := by
      ext x; simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite, Set.mem_union]
      by_cases hx : 0 < x
      · simp [hx, not_le.mpr hx]
      · simp [hx, not_lt.mp hx, hc]
    rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.union_mem hmeas_open hmeas_le0
  · push Not at hc
    have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite c <
        TINT_DEF_00015_ExtReal.finite (if 0 < x then f x else 0) } =
        { x : ℝ | 0 < x ∧ c < f x } := by
      ext x; simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite]
      by_cases hx : 0 < x
      · simp [hx]
      · simp [hx, not_lt.mpr hc]
    rw [heq]; exact hmeas_open

/-- Helper: evaluación de `∫_{[a, b]} x^(-γ) dλ₁` para `0 < a < b` y `γ > 0` vía TFC II + `TINT-THM-00032`. -/
lemma integral_rpow_neg_Icc {a b γ : ℝ} (ha : 0 < a) (hab : a < b) (_hγ : 0 < γ) :
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
      (fun x => ofReal (TINT_LEM_00011_rpow x (-γ))) =
    ofReal (if γ = 1 then TINT_LEM_00011_ln b - TINT_LEM_00011_ln a
            else (TINT_LEM_00011_rpow b (1 - γ) - TINT_LEM_00011_rpow a (1 - γ)) / (1 - γ)) := by
  let g : ℝ → ℝ := fun x => TINT_LEM_00011_rpow x (-γ)
  have hgc : ContinuousOn g (Set.Icc a b) := fun x hx =>
    (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 x (-γ) (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hgr : g ∈ TINT_NOT_00002_RiemannSet hab := (TINT_THM_00008_continuous_integrable hab hgc).1
  have hrl := TINT_THM_00032_riemann_subset_lebesgue hab hgr
  have hnn : ∀ x : ℝ, 0 ≤ g x * TINT_DEF_00024_indicator (Set.Icc a b) x := fun x =>
    mul_nonneg (rpow_nonneg x (-γ)) (indicator_nonneg _ x)
  have hlhs : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
      (fun x => ofReal (g x)) =
      ofReal (TINT_NOT_00002_integral hab g) := by
    have hval := hrl.2.2
    have heq_f : (fun x => ofReal (g x * TINT_DEF_00024_indicator (Set.Icc a b) x)) =
        fun x => ofReal (g x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x := by
      funext x; unfold TINT_DEF_00024_indicator TINT_DEF_00024_nnIndicator
      split_ifs
      · simp
      · simp only [mul_zero]; apply ext_finite; exact max_self 0
    have hl1_eq : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) g =
        (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
          (fun x => ofReal (g x))).toReal := by
      unfold l1IntegralOnR TINT_DEF_00028_l1IntegralOn
      have hsub_eq : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Icc a b) x)) =
          ofRealFun (fun x => g x * TINT_DEF_00024_indicator (Set.Icc a b) x) := by
        funext x; unfold ofRealFun extIndicator TINT_DEF_00024_indicator
        by_cases hx : x ∈ Set.Icc a b
        · simp [hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
        · simp [hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      rw [hsub_eq, show TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D
          (ofRealFun (fun x => g x * TINT_DEF_00024_indicator (Set.Icc a b) x)) =
          l1IntegralR TINT_DEF_00022_lebesgueMeasure1D
            (fun x => g x * TINT_DEF_00024_indicator (Set.Icc a b) x) from rfl,
          l1IntegralR_of_nonneg TINT_DEF_00022_lebesgueMeasure1D hnn, heq_f]
      rfl
    rw [hl1_eq] at hval
    have hfin_int : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
        (fun x => ofReal (g x)) < posInf := by
      have h1 := ((TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D _).mp hrl.2.1).2
      have heq_a : (fun x => extAbs (ofRealFun (fun y => g y * TINT_DEF_00024_indicator (Set.Icc a b) y) x)) =
          fun x => ofReal (g x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x := by
        funext x
        rw [ofRealFun, extAbs_fin, abs_of_nonneg (hnn x)]
        exact congrFun heq_f x
      rwa [heq_a] at h1
    obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_int
    rw [hIeq] at hval ⊢
    rw [ofReal_of_nonneg (by rw [← hval]; exact hI0)]
    apply ext_finite; exact hval
  rw [hlhs]
  congr 1
  by_cases h1 : γ = 1
  · rw [if_pos h1]
    have hFc : ContinuousOn TINT_LEM_00011_ln (Set.Icc a b) := fun x hx =>
      (TINT_LEM_00011_ln_properties.2.2.2.2.2 x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hFd : ∀ x ∈ Set.Ioo a b, HasDerivAt TINT_LEM_00011_ln (g x) x := fun x hx => by
      have hx_pos : 0 < x := lt_trans ha hx.1
      have hval : g x = x⁻¹ := by
        dsimp only [g]; rw [h1]; unfold TINT_LEM_00011_rpow
        rw [if_pos hx_pos, neg_one_mul, exp_neg, TINT_LEM_00011_ln_properties.1 x hx_pos]
      rw [hval]
      exact TINT_LEM_00011_ln_properties.2.2.2.2.2 x hx_pos
    exact TINT_THM_00010_ftc2 hgr hFc hFd
  · rw [if_neg h1]
    have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    let F : ℝ → ℝ := fun x => TINT_LEM_00011_rpow x (1 - γ) / (1 - γ)
    have hFc : ContinuousOn F (Set.Icc a b) := fun x hx =>
      ((TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 x (1 - γ) (lt_of_lt_of_le ha hx.1)).div_const (1 - γ)).continuousAt.continuousWithinAt
    have hFd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (g x) x := fun x hx => by
      have hx_pos : 0 < x := lt_trans ha hx.1
      have hd := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 x (1 - γ) hx_pos).div_const (1 - γ)
      have hv : (1 - γ) * TINT_LEM_00011_rpow x (1 - γ - 1) / (1 - γ) = g x := by
        rw [mul_div_cancel_left₀ _ hne]; dsimp only [g]; congr 1; ring
      rwa [hv] at hd
    have hftc := TINT_THM_00010_ftc2 hgr hFc hFd
    dsimp only [F, TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_NOT_00001_evalBar] at hftc
    rw [hftc, sub_div]

/-- Helper: `∫_{(0, 1)} x^(-γ) dλ₁ = 1/(1 - γ)` si `0 < γ < 1`, y `+∞` si `γ ≥ 1`. -/
lemma integral_rpow_neg_Ioo01 {γ : ℝ} (hγ : 0 < γ) :
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo 0 1)
      (fun x => ofReal (TINT_LEM_00011_rpow x (-γ))) =
    if γ < 1 then ofReal (1 / (1 - γ)) else posInf := by
  let f : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun k x =>
    ofReal (TINT_LEM_00011_rpow x (-γ)) * TINT_DEF_00024_nnIndicator (Set.Icc (1 / ((k + 2 : ℕ) : ℝ)) 1) x
  have hfm : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (f k) := fun k => by
    have hcont : ContinuousOn (fun x => TINT_LEM_00011_rpow x (-γ)) (Set.Ioi 0) := fun x hx =>
      (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 x (-γ) hx).continuousAt.continuousWithinAt
    have hm1 : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun x => ofReal (if 0 < x then TINT_LEM_00011_rpow x (-γ) else 0)) :=
      nnMeasurable_congr (nnMeasurable_extAbs (realMeasurable_of_continuousOn_Ioi hcont)) fun x => by
        rw [extAbs_fin]
        by_cases hx : 0 < x
        · simp [hx, abs_of_nonneg (rpow_nonneg x (-γ))]
        · simp [hx]
    have hIcc_m : Set.Icc (1 / ((k + 2 : ℕ) : ℝ)) 1 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
      borelR_subset_lebesgue1D (by
        have hco : (Set.Icc (1 / ((k + 2 : ℕ) : ℝ)) 1)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
          fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
        simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
    refine nnMeasurable_congr (nnMeasurable_mul hm1 (nnMeasurable_nnIndicator hIcc_m)) fun x => ?_
    dsimp only [f, TINT_DEF_00024_nnIndicator]
    by_cases h2 : x ∈ Set.Icc (1 / ((k + 2 : ℕ) : ℝ)) 1
    · have h1 : 0 < x := lt_of_lt_of_le (by positivity) h2.1
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h2, mul_zero, mul_zero]
  have hmono : ∀ k x, f k x ≤ f (k + 1) x := fun k x => by
    dsimp only [f, TINT_DEF_00024_nnIndicator]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      refine ⟨le_trans ?_ h1.1, h1.2⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ k + 1 + 2))
    · simp
    · exact le_rfl
  have hsup_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      nnSeqSup f x = ofReal (TINT_LEM_00011_rpow x (-γ)) := fun x hx => by
    apply le_antisymm
    · refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
      dsimp only [f, TINT_DEF_00024_nnIndicator]; split_ifs <;> simp
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx.1
      have hmem : x ∈ Set.Icc (1 / ((k + 2 : ℕ) : ℝ)) 1 :=
        ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ k + 2)))
          (le_of_lt hk), le_of_lt hx.2⟩
      exact le_nnSup ⟨k, by dsimp only [f, TINT_DEF_00024_nnIndicator]; rw [if_pos hmem, mul_one]⟩
  have hsup_out : ∀ x, x ∉ Set.Ioo (0 : ℝ) 1 → x ≠ 1 → nnSeqSup f x = 0 := fun x hx hne => by
    apply le_antisymm _ (zero_le _)
    refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
    dsimp only [f, TINT_DEF_00024_nnIndicator]
    have hnot : x ∉ Set.Icc (1 / ((k + 2 : ℕ) : ℝ)) 1 := fun h =>
      hx ⟨lt_of_lt_of_le (by positivity) h.1, lt_of_le_of_ne h.2 hne⟩
    rw [if_neg hnot, mul_zero]
  have h1_meas : ({1} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
      borelR_subset_lebesgue1D (by
        have hco : ({1} : Set ℝ)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
          fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_singleton.isOpen_compl)
        simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
  have hmct := (TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D f hfm hmono).2
  have hsup_eq_val : ∀ k : ℕ,
      TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (f k) =
        ofReal (if γ = 1 then TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ)
                else (1 - TINT_LEM_00011_rpow (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ)) / (1 - γ)) := by
    intro k
    have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlt_k : 1 / ((k + 2 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k + 2)
    have hval := integral_rpow_neg_Icc (by positivity) hlt_k hγ
    rw [show TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (f k) =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (1 / ((k + 2 : ℕ) : ℝ)) 1)
          (fun x => ofReal (TINT_LEM_00011_rpow x (-γ))) from rfl, hval]
    congr 1
    by_cases h1 : γ = 1
    · rw [if_pos h1, if_pos h1, TINT_LEM_00011_ln_properties.2.2.1, zero_sub]
      have hmul := TINT_LEM_00011_ln_properties.2.2.2.1 (1 / ((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ)
        (by positivity) hk_pos
      rw [one_div_mul_cancel (ne_of_gt hk_pos), TINT_LEM_00011_ln_properties.2.2.1] at hmul
      linarith
    · rw [if_neg h1, if_neg h1, rpow_one_left]
  have hln_inv : ∀ t : ℝ, 0 < t → TINT_LEM_00011_ln (1 / t) = -TINT_LEM_00011_ln t := by
    intro t ht
    have hmul := TINT_LEM_00011_ln_properties.2.2.2.1 (1 / t) t (by positivity) ht
    rw [one_div_mul_cancel (ne_of_gt ht), TINT_LEM_00011_ln_properties.2.2.1] at hmul
    linarith
  have hrpow_inv : ∀ (t s : ℝ), 0 < t →
      TINT_LEM_00011_rpow (1 / t) s = TINT_LEM_00011_rpow t (-s) := by
    intro t s ht
    unfold TINT_LEM_00011_rpow
    rw [if_pos (by positivity : 0 < 1 / t), if_pos ht, hln_inv t ht]
    congr 1; ring
  have hsup_eq_all : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo 0 1)
      (fun x => ofReal (TINT_LEM_00011_rpow x (-γ))) =
      TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (f k)) := by
    rw [← hmct]
    refine (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 ?_
    refine ⟨{1}, h1_meas, ?_, fun x hx => ?_⟩
    · have hbox := TINT_THM_00025_box_vol.1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) (fun _ => le_rfl)
      have h1 : TINT_DEF_00022_embed1D '' ({1} : Set ℝ) = TINT_DEF_00018_closedBox (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) := by
        ext v; simp only [Set.mem_image, Set.mem_singleton_iff, TINT_DEF_00018_closedBox]
        constructor
        · rintro ⟨y, rfl, rfl⟩ _; exact ⟨le_rfl, le_rfl⟩
        · intro hv; exact ⟨v 0, le_antisymm (hv 0).2 (hv 0).1, by funext i; fin_cases i; rfl⟩
      rw [show TINT_DEF_00022_lebesgueMeasure1D {1} =
          TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' {1}) from rfl, h1, hbox]
      rw [Fin.prod_univ_one, sub_self, ofReal_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]; rfl
    · dsimp only
      by_cases hI : x ∈ Set.Ioo (0 : ℝ) 1
      · rw [hsup_eq x hI]; dsimp only [TINT_DEF_00024_nnIndicator]; rw [if_pos hI, mul_one]
      · rw [hsup_out x hI hx]; dsimp only [TINT_DEF_00024_nnIndicator]; rw [if_neg hI, mul_zero]
  rw [hsup_eq_all]
  simp_rw [hsup_eq_val]
  by_cases hlt1 : γ < 1
  · rw [if_pos hlt1]
    have hne : γ ≠ 1 := ne_of_lt hlt1
    have h1mg : 0 < 1 - γ := sub_pos.mpr hlt1
    have hinv_pos : 0 < 1 / (1 - γ) := div_pos one_pos h1mg
    apply le_antisymm
    · refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
      dsimp only; rw [if_neg hne]
      have hsub_le : (1 - TINT_LEM_00011_rpow (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ)) / (1 - γ) ≤ 1 / (1 - γ) := by
        rw [div_le_div_iff_of_pos_right h1mg]; linarith [rpow_nonneg (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ)]
      exact max_le_max hsub_le le_rfl
    · -- Para todo `ε > 0` con `ε < 1/(1-γ)`, existe `k` con `1/(1-γ) - ε < (1 - (k+2)^(-(1-γ)))/(1-γ)`
      by_contra hnot
      have hlt_sup : TINT_PRO_00023_nnSup (Set.range fun k : ℕ =>
          ofReal (if γ = 1 then TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ)
                  else (1 - TINT_LEM_00011_rpow (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ)) / (1 - γ))) <
          ofReal (1 / (1 - γ)) := lt_of_not_ge hnot
      have hlt_pos : TINT_PRO_00023_nnSup _ < posInf := lt_trans hlt_sup (by rw [ofReal_of_nonneg (le_of_lt hinv_pos)]; trivial)
      obtain ⟨s, hs0, hseq⟩ := (lt_posInf_iff_exists_finite _).mp hlt_pos
      rw [hseq, ofReal_of_nonneg (le_of_lt hinv_pos)] at hlt_sup
      have hs_lt : s < 1 / (1 - γ) := hlt_sup
      let ε : ℝ := (1 - γ) * (1 / (1 - γ) - s)
      have hε : 0 < ε := mul_pos h1mg (sub_pos.mpr hs_lt)
      obtain ⟨k, hk⟩ := exists_nat_gt (TINT_LEM_00011_rpow (1 / ε) (1 / (1 - γ)))
      have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hk_gt : 1 / ε < TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) := by
        have h1' : TINT_LEM_00011_rpow (1 / ε) (1 / (1 - γ)) < ((k + 2 : ℕ) : ℝ) :=
          lt_trans hk (by exact_mod_cast (by omega : k < k + 2))
        have h2' := TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (1 - γ) h1mg
          (Set.mem_Ici.mpr (rpow_nonneg (1 / ε) _)) (Set.mem_Ici.mpr (le_of_lt hk_pos)) h1'
        dsimp only at h2'
        rwa [TINT_LEM_00011_rpow_properties.2.2.2.2.1 (1 / ε) (1 / (1 - γ)) (1 - γ)
          (by positivity) (by positivity) h1mg,
          one_div_mul_cancel (ne_of_gt h1mg), rpow_one_right (by positivity)] at h2'
      have hsmall : TINT_LEM_00011_rpow (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ) < ε := by
        have hinv1 : TINT_LEM_00011_rpow (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ) =
            1 / TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) := by
          rw [hrpow_inv _ _ hk_pos]
          unfold TINT_LEM_00011_rpow
          rw [if_pos hk_pos, if_pos hk_pos, neg_mul, exp_neg, one_div]
        rw [hinv1, div_lt_iff₀ (rpow_pos_of_pos hk_pos (1 - γ))]
        have := (div_lt_iff₀ hε).mp hk_gt
        linarith
      have hgt_s : s < (1 - TINT_LEM_00011_rpow (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ)) / (1 - γ) := by
        rw [lt_div_iff₀ h1mg]
        have hε_eq : ε = 1 - s * (1 - γ) := by dsimp only [ε]; field_simp [ne_of_gt h1mg]
        linarith
      have hle_s : ofReal ((1 - TINT_LEM_00011_rpow (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ)) / (1 - γ)) ≤ .finite s hs0 := by
        rw [← hseq]; exact le_nnSup ⟨k, by dsimp only; rw [if_neg hne]⟩
      rw [ofReal_of_nonneg (by linarith)] at hle_s
      have : (1 - TINT_LEM_00011_rpow (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ)) / (1 - γ) ≤ s := hle_s
      linarith
  · rw [if_neg hlt1]
    have hnot_fin : ∀ (s : ℝ) (hs0 : 0 ≤ s),
        TINT_PRO_00023_nnSup (Set.range fun k : ℕ =>
          ofReal (if γ = 1 then TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ)
                  else (1 - TINT_LEM_00011_rpow (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ)) / (1 - γ))) ≠ .finite s hs0 := by
      intro s hs0 heq
      by_cases h1 : γ = 1
      · obtain ⟨k, hk⟩ := exists_nat_gt (TINT_LEM_00011_exp s)
        have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hgt : TINT_LEM_00011_exp s < ((k + 2 : ℕ) : ℝ) :=
          lt_trans hk (by exact_mod_cast (by omega : k < k + 2))
        have hln_gt : s < TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ) := by
          have := TINT_LEM_00011_ln_properties.2.2.2.2.1 (TINT_LEM_00011_exp_pos s) hk_pos hgt
          rwa [TINT_LEM_00011_ln_properties.2.1 s] at this
        have hle : ofReal (TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ)) ≤ .finite s hs0 := by
          rw [← heq]; exact le_nnSup ⟨k, by dsimp only; rw [if_pos h1]⟩
        rw [ofReal_of_nonneg (le_trans hs0 (le_of_lt hln_gt))] at hle
        exact not_lt.mpr (show TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ) ≤ s from hle) hln_gt
      · have hgt1 : 1 < γ := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm h1)
        have hgm1 : 0 < γ - 1 := sub_pos.mpr hgt1
        let T : ℝ := 1 + (γ - 1) * s
        have hT0 : 0 ≤ T := by dsimp only [T]; positivity
        obtain ⟨k, hk⟩ := exists_nat_gt (TINT_LEM_00011_rpow T (1 / (γ - 1)))
        have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hpow_gt : T < TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (γ - 1) := by
          have h1' : TINT_LEM_00011_rpow T (1 / (γ - 1)) < ((k + 2 : ℕ) : ℝ) :=
            lt_trans hk (by exact_mod_cast (by omega : k < k + 2))
          have h2' := TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (γ - 1) hgm1
            (Set.mem_Ici.mpr (rpow_nonneg T _)) (Set.mem_Ici.mpr (le_of_lt hk_pos)) h1'
          dsimp only at h2'
          rwa [TINT_LEM_00011_rpow_properties.2.2.2.2.1 T (1 / (γ - 1)) (γ - 1) hT0 (by positivity) hgm1,
            one_div_mul_cancel (ne_of_gt hgm1), rpow_one_right hT0] at h2'
        have hval_eq : (1 - TINT_LEM_00011_rpow (1 / ((k + 2 : ℕ) : ℝ)) (1 - γ)) / (1 - γ) =
            (TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (γ - 1) - 1) / (γ - 1) := by
          rw [hrpow_inv _ _ hk_pos, show -(1 - γ) = γ - 1 by ring]
          field_simp [ne_of_gt hgm1]; ring
        have hval_gt : s < (TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (γ - 1) - 1) / (γ - 1) := by
          rw [lt_div_iff₀ hgm1]; dsimp only [T] at hpow_gt; linarith
        have hle : ofReal ((TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (γ - 1) - 1) / (γ - 1)) ≤ .finite s hs0 := by
          rw [← heq]; exact le_nnSup ⟨k, by dsimp only; rw [if_neg h1, hval_eq]⟩
        rw [ofReal_of_nonneg (le_trans hs0 (le_of_lt hval_gt))] at hle
        exact not_lt.mpr (show (TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (γ - 1) - 1) / (γ - 1) ≤ s from hle) hval_gt
    cases h : TINT_PRO_00023_nnSup _ with
    | posInf => rfl
    | finite s hs0 => exfalso; exact hnot_fin s hs0 h

/-- Helper: `∫_{[1, +∞)} x^(-γ) dλ₁ = 1/(γ - 1)` si `γ > 1`, y `+∞` si `0 < γ ≤ 1`. -/
lemma integral_rpow_neg_Ici1 {γ : ℝ} (hγ : 0 < γ) :
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 1)
      (fun x => ofReal (TINT_LEM_00011_rpow x (-γ))) =
    if 1 < γ then ofReal (1 / (γ - 1)) else posInf := by
  let f : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun k x =>
    ofReal (TINT_LEM_00011_rpow x (-γ)) * TINT_DEF_00024_nnIndicator (Set.Icc 1 ((k + 2 : ℕ) : ℝ)) x
  have hfm : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (f k) := fun k => by
    have hcont : ContinuousOn (fun x => TINT_LEM_00011_rpow x (-γ)) (Set.Ioi 0) := fun x hx =>
      (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 x (-γ) hx).continuousAt.continuousWithinAt
    have hm1 : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun x => ofReal (if 0 < x then TINT_LEM_00011_rpow x (-γ) else 0)) :=
      nnMeasurable_congr (nnMeasurable_extAbs (realMeasurable_of_continuousOn_Ioi hcont)) fun x => by
        rw [extAbs_fin]
        by_cases hx : 0 < x
        · simp [hx, abs_of_nonneg (rpow_nonneg x (-γ))]
        · simp [hx]
    have hIcc_m : Set.Icc (1 : ℝ) ((k + 2 : ℕ) : ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
      borelR_subset_lebesgue1D (by
        have hco : (Set.Icc (1 : ℝ) ((k + 2 : ℕ) : ℝ))ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
          fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
        simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
    refine nnMeasurable_congr (nnMeasurable_mul hm1 (nnMeasurable_nnIndicator hIcc_m)) fun x => ?_
    dsimp only [f, TINT_DEF_00024_nnIndicator]
    by_cases h2 : x ∈ Set.Icc (1 : ℝ) ((k + 2 : ℕ) : ℝ)
    · have h1 : 0 < x := lt_of_lt_of_le zero_lt_one h2.1
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h2, mul_zero, mul_zero]
  have hmono : ∀ k x, f k x ≤ f (k + 1) x := fun k x => by
    dsimp only [f, TINT_DEF_00024_nnIndicator]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      exact ⟨h1.1, le_trans h1.2 (by exact_mod_cast (by omega : k + 2 ≤ k + 1 + 2))⟩
    · simp
    · exact le_rfl
  have hsup_eq : ∀ x : ℝ,
      nnSeqSup f x = ofReal (TINT_LEM_00011_rpow x (-γ)) * TINT_DEF_00024_nnIndicator (Set.Ici 1) x := fun x => by
    by_cases hI : x ∈ Set.Ici (1 : ℝ)
    · simp only [TINT_DEF_00024_nnIndicator, hI, if_true, mul_one]
      apply le_antisymm
      · refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
        dsimp only [f, TINT_DEF_00024_nnIndicator]; split_ifs <;> simp
      · obtain ⟨k, hk⟩ := exists_nat_gt x
        have hmem : x ∈ Set.Icc (1 : ℝ) ((k + 2 : ℕ) : ℝ) :=
          ⟨hI, le_of_lt (lt_trans hk (by exact_mod_cast (by omega : k < k + 2)))⟩
        exact le_nnSup ⟨k, by dsimp only [f, TINT_DEF_00024_nnIndicator]; rw [if_pos hmem, mul_one]⟩
    · simp only [TINT_DEF_00024_nnIndicator, hI, if_false, mul_zero]
      apply le_antisymm _ (zero_le _)
      refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
      dsimp only [f, TINT_DEF_00024_nnIndicator]
      have hnot : x ∉ Set.Icc (1 : ℝ) ((k + 2 : ℕ) : ℝ) := fun h => hI h.1
      rw [if_neg hnot, mul_zero]
  have hmct := (TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D f hfm hmono).2
  have hlhs_eq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 1)
      (fun x => ofReal (TINT_LEM_00011_rpow x (-γ))) =
      TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (f k)) := by
    rw [← hmct]; unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext x; exact (hsup_eq x).symm
  rw [hlhs_eq]
  have hterm : ∀ k : ℕ,
      TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (f k) =
        ofReal (if γ = 1 then TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ)
                else (TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) - 1) / (1 - γ)) := fun k => by
    have hval := integral_rpow_neg_Icc zero_lt_one (by exact_mod_cast (by omega : 1 < k + 2) : (1 : ℝ) < ((k + 2 : ℕ) : ℝ)) hγ
    rw [show TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (f k) =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 1 ((k + 2 : ℕ) : ℝ))
          (fun x => ofReal (TINT_LEM_00011_rpow x (-γ))) from rfl, hval]
    congr 1
    by_cases h1 : γ = 1
    · rw [if_pos h1, if_pos h1, TINT_LEM_00011_ln_properties.2.2.1, sub_zero]
    · rw [if_neg h1, if_neg h1, rpow_one_left]
  simp_rw [hterm]
  by_cases hgt1 : 1 < γ
  · rw [if_pos hgt1]
    have hne : γ ≠ 1 := ne_of_gt hgt1
    have hgm1 : 0 < γ - 1 := sub_pos.mpr hgt1
    have hinv_pos : 0 < 1 / (γ - 1) := div_pos one_pos hgm1
    apply le_antisymm
    · refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
      dsimp only; rw [if_neg hne]
      have hrew : (TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) - 1) / (1 - γ) =
          (1 - TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ)) / (γ - 1) := by
        field_simp [ne_of_gt hgm1]; ring
      rw [hrew]
      have hle' : (1 - TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ)) / (γ - 1) ≤ 1 / (γ - 1) := by
        rw [div_le_div_iff_of_pos_right hgm1]; linarith [rpow_nonneg ((k + 2 : ℕ) : ℝ) (1 - γ)]
      exact max_le_max hle' le_rfl
    · by_contra hnot
      have hlt_sup : TINT_PRO_00023_nnSup _ < ofReal (1 / (γ - 1)) := lt_of_not_ge hnot
      have hlt_pos : TINT_PRO_00023_nnSup _ < posInf :=
        lt_trans hlt_sup (by rw [ofReal_of_nonneg (le_of_lt hinv_pos)]; trivial)
      obtain ⟨s, hs0, hseq⟩ := (lt_posInf_iff_exists_finite _).mp hlt_pos
      rw [hseq, ofReal_of_nonneg (le_of_lt hinv_pos)] at hlt_sup
      have hs_lt : s < 1 / (γ - 1) := hlt_sup
      let ε : ℝ := (γ - 1) * (1 / (γ - 1) - s)
      have hε : 0 < ε := mul_pos hgm1 (sub_pos.mpr hs_lt)
      obtain ⟨k, hk⟩ := exists_nat_gt (TINT_LEM_00011_rpow (1 / ε) (1 / (γ - 1)))
      have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hk_gt : 1 / ε < TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (γ - 1) := by
        have h1' : TINT_LEM_00011_rpow (1 / ε) (1 / (γ - 1)) < ((k + 2 : ℕ) : ℝ) :=
          lt_trans hk (by exact_mod_cast (by omega : k < k + 2))
        have h2' := TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (γ - 1) hgm1
          (Set.mem_Ici.mpr (rpow_nonneg (1 / ε) _)) (Set.mem_Ici.mpr (le_of_lt hk_pos)) h1'
        dsimp only at h2'
        rwa [TINT_LEM_00011_rpow_properties.2.2.2.2.1 (1 / ε) (1 / (γ - 1)) (γ - 1)
          (by positivity) (by positivity) hgm1,
          one_div_mul_cancel (ne_of_gt hgm1), rpow_one_right (by positivity)] at h2'
      have hsmall : TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) < ε := by
        have hinv1 : TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) =
            1 / TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (γ - 1) := by
          unfold TINT_LEM_00011_rpow
          rw [if_pos hk_pos, if_pos hk_pos, show 1 - γ = -(γ - 1) by ring, neg_mul, exp_neg]
          exact (one_div _).symm
        rw [hinv1, div_lt_iff₀ (rpow_pos_of_pos hk_pos (γ - 1))]
        have := (div_lt_iff₀ hε).mp hk_gt
        linarith
      have hrew : (TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) - 1) / (1 - γ) =
          (1 - TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ)) / (γ - 1) := by
        field_simp [ne_of_gt hgm1]; ring
      have hgt_s : s < (1 - TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ)) / (γ - 1) := by
        rw [lt_div_iff₀ hgm1]
        have hε_eq : ε = 1 - s * (γ - 1) := by dsimp only [ε]; field_simp [ne_of_gt hgm1]
        linarith
      have hle_s : ofReal ((1 - TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ)) / (γ - 1)) ≤ .finite s hs0 := by
        rw [← hseq]; exact le_nnSup ⟨k, by dsimp only; rw [if_neg hne, hrew]⟩
      rw [ofReal_of_nonneg (le_trans hs0 (le_of_lt hgt_s))] at hle_s
      exact not_lt.mpr (show (1 - TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ)) / (γ - 1) ≤ s from hle_s) hgt_s
  · rw [if_neg hgt1]
    have hnot_fin : ∀ (s : ℝ) (hs0 : 0 ≤ s),
        TINT_PRO_00023_nnSup (Set.range fun k : ℕ =>
          ofReal (if γ = 1 then TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ)
                  else (TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) - 1) / (1 - γ))) ≠ .finite s hs0 := by
      intro s hs0 heq
      by_cases h1 : γ = 1
      · obtain ⟨k, hk⟩ := exists_nat_gt (TINT_LEM_00011_exp s)
        have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hgt : TINT_LEM_00011_exp s < ((k + 2 : ℕ) : ℝ) :=
          lt_trans hk (by exact_mod_cast (by omega : k < k + 2))
        have hln_gt : s < TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ) := by
          have := TINT_LEM_00011_ln_properties.2.2.2.2.1 (TINT_LEM_00011_exp_pos s) hk_pos hgt
          rwa [TINT_LEM_00011_ln_properties.2.1 s] at this
        have hle : ofReal (TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ)) ≤ .finite s hs0 := by
          rw [← heq]; exact le_nnSup ⟨k, by dsimp only; rw [if_pos h1]⟩
        rw [ofReal_of_nonneg (le_trans hs0 (le_of_lt hln_gt))] at hle
        exact not_lt.mpr (show TINT_LEM_00011_ln ((k + 2 : ℕ) : ℝ) ≤ s from hle) hln_gt
      · have hlt1 : γ < 1 := lt_of_le_of_ne (not_lt.mp hgt1) h1
        have h1mg : 0 < 1 - γ := sub_pos.mpr hlt1
        let T : ℝ := 1 + (1 - γ) * s
        have hT0 : 0 ≤ T := by dsimp only [T]; positivity
        obtain ⟨k, hk⟩ := exists_nat_gt (TINT_LEM_00011_rpow T (1 / (1 - γ)))
        have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hpow_gt : T < TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) := by
          have h1' : TINT_LEM_00011_rpow T (1 / (1 - γ)) < ((k + 2 : ℕ) : ℝ) :=
            lt_trans hk (by exact_mod_cast (by omega : k < k + 2))
          have h2' := TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (1 - γ) h1mg
            (Set.mem_Ici.mpr (rpow_nonneg T _)) (Set.mem_Ici.mpr (le_of_lt hk_pos)) h1'
          dsimp only at h2'
          rwa [TINT_LEM_00011_rpow_properties.2.2.2.2.1 T (1 / (1 - γ)) (1 - γ) hT0 (by positivity) h1mg,
            one_div_mul_cancel (ne_of_gt h1mg), rpow_one_right hT0] at h2'
        have hval_gt : s < (TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) - 1) / (1 - γ) := by
          rw [lt_div_iff₀ h1mg]; dsimp only [T] at hpow_gt; linarith
        have hle : ofReal ((TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) - 1) / (1 - γ)) ≤ .finite s hs0 := by
          rw [← heq]; exact le_nnSup ⟨k, by dsimp only; rw [if_neg h1]⟩
        rw [ofReal_of_nonneg (le_trans hs0 (le_of_lt hval_gt))] at hle
        exact not_lt.mpr (show (TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) (1 - γ) - 1) / (1 - γ) ≤ s from hle) hval_gt
    cases h : TINT_PRO_00023_nnSup _ with
    | posInf => rfl
    | finite s hs0 => exfalso; exact hnot_fin s hs0 h

/-- Medida de Lebesgue `1D` restringida a un conjunto `λ₁`-medible `E ⊆ ℝ`. -/
noncomputable def restrictedLebesgue1D (E : Set ℝ) (hE : E ∈ TINT_DEF_00022_lebesgueSigma1D.sets) :
    TINT_DEF_00020_Measure TINT_DEF_00022_lebesgueSigma1D where
  toFun := fun A => TINT_DEF_00022_lebesgueMeasure1D (A ∩ E)
  empty := by simp [TINT_DEF_00022_lebesgueMeasure1D.empty]
  iUnion_disjoint := fun f hf hdisj => by
    rw [Set.iUnion_inter]
    exact TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint (fun n => f n ∩ E)
      (fun n => TINT_DEF_00022_lebesgueSigma1D.inter_mem (hf n) hE)
      (fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)

/-- `TINT-CEX-00020`: Función `f₁` singular en `0` (`x^(-1/r)` si `r < ∞`, `x^(-1/(2p))` si `r = ∞`). -/
noncomputable def TINT_CEX_00020_powSingularity (p : ℝ) (e₂ : TINT_DEF_00034_Exponent) (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    match e₂ with
    | .fin r _ => TINT_LEM_00011_rpow x (-(1 / r))
    | .infty => TINT_LEM_00011_rpow x (-(1 / (2 * p)))
  else 0

/-- `TINT-CEX-00020`: Función `f₂` de cola lenta (`x^(-1/p)` en `[1, +∞)`). -/
noncomputable def TINT_CEX_00020_powTail (p : ℝ) (x : ℝ) : ℝ :=
  if 1 ≤ x then TINT_LEM_00011_rpow x (-(1 / p)) else 0

/-- `TINT-CEX-00020`: Inclusión estricta `L^r((0, 1)) ⊊ L^p((0, 1))` e incomparabilidad mutua
`L^p(ℝ) ⊄ L^r(ℝ)` y `L^r(ℝ) ⊄ L^p(ℝ)` para todo `1 ≤ p < r ≤ ∞`. -/
theorem TINT_CEX_00020_strict_inclusion_unit_and_incomparable_R
    {p : ℝ} (hp : 1 ≤ p) (e₂ : TINT_DEF_00034_Exponent)
    (hlt : match e₂ with | .fin r _ => p < r | .infty => True) :
    let lam1 := TINT_DEF_00022_lebesgueMeasure1D
    let f₁ := TINT_CEX_00020_powSingularity p e₂
    let f₂ := TINT_CEX_00020_powTail p
    (TINT_DEF_00034_InLp lam1 (.fin p hp) (ofRealFun f₁) ∧
      ¬ TINT_DEF_00034_InLp lam1 e₂ (ofRealFun f₁)) ∧
    (TINT_DEF_00034_InLp lam1 e₂ (ofRealFun f₂) ∧
      ¬ TINT_DEF_00034_InLp lam1 (.fin p hp) (ofRealFun f₂)) := by
  intro lam1 f₁ f₂
  have hp0 : 0 < p := by linarith
  have hIoo01_m : Set.Ioo (0 : ℝ) 1 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    borelR_subset_lebesgue1D (fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioo))
  have hIci1_m : Set.Ici (1 : ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    borelR_subset_lebesgue1D (by
      have hco : (Set.Ici (1 : ℝ))ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets := by
        rw [Set.compl_Ici]; exact fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Iio)
      simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
  -- Medibilidad de `f₁` y `f₂`
  let α : ℝ := match e₂ with | .fin r _ => 1 / r | .infty => 1 / (2 * p)
  have hα_pos : 0 < α := by
    cases e₂ with
    | infty => dsimp only [α]; positivity
    | fin r hr => dsimp only [α]; positivity
  have hf₁_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D f₁ := by
    have hcont : ContinuousOn (fun x => TINT_LEM_00011_rpow x (-α)) (Set.Ioi 0) := fun x hx =>
      (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 x (-α) hx).continuousAt.continuousWithinAt
    have hm_base := realMeasurable_of_continuousOn_Ioi hcont
    have heq : f₁ = fun x => (if 0 < x then TINT_LEM_00011_rpow x (-α) else 0) *
        TINT_DEF_00024_indicator (Set.Ioo 0 1) x := by
      funext x; dsimp only [f₁, TINT_CEX_00020_powSingularity, TINT_DEF_00024_indicator, α]
      cases e₂ <;> by_cases hx : 0 < x ∧ x < 1 <;> simp [hx]
    rw [heq]; exact realMeasurable_mul hm_base (realMeasurable_indicator hIoo01_m)
  have hf₂_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D f₂ := by
    have hcont : ContinuousOn (fun x => TINT_LEM_00011_rpow x (-(1 / p))) (Set.Ioi 0) := fun x hx =>
      (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 x (-(1 / p)) hx).continuousAt.continuousWithinAt
    have hm_base := realMeasurable_of_continuousOn_Ioi hcont
    have heq : f₂ = fun x => (if 0 < x then TINT_LEM_00011_rpow x (-(1 / p)) else 0) *
        TINT_DEF_00024_indicator (Set.Ici 1) x := by
      funext x; dsimp only [f₂, TINT_CEX_00020_powTail, TINT_DEF_00024_indicator]
      by_cases hx : 1 ≤ x
      · simp [hx, lt_of_lt_of_le zero_lt_one hx]
      · simp [hx]
    rw [heq]; exact realMeasurable_mul hm_base (realMeasurable_indicator hIci1_m)
  -- `f₁ ∈ ℒ^p`
  have hpow_f1 : ∀ {q : ℝ} (hq : 0 < q),
      (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun f₁ x)) q hq) =
        fun x => ofReal (TINT_LEM_00011_rpow x (-(α * q))) * TINT_DEF_00024_nnIndicator (Set.Ioo 0 1) x := by
    intro q hq; funext x
    rw [ofRealFun, extAbs_fin]
    by_cases hx : 0 < x ∧ x < 1
    · have hf1_eq : |f₁ x| = TINT_LEM_00011_rpow x (-α) := by
        dsimp only [f₁, TINT_CEX_00020_powSingularity, α]; rw [if_pos hx]
        cases e₂ <;> exact abs_of_nonneg (rpow_nonneg _ _)
      have heq_nn : ofReal |f₁ x| = ofReal (TINT_LEM_00011_rpow x (-α)) := by rw [hf1_eq]
      rw [heq_nn, ofReal_of_nonneg (rpow_nonneg _ _)]
      dsimp only [TINT_DEF_00024_nnIndicator]
      rw [if_pos (Set.mem_Ioo.mpr hx), mul_one, ofReal_of_nonneg (rpow_nonneg _ _)]
      apply ext_finite
      show TINT_LEM_00011_rpow (TINT_LEM_00011_rpow x (-α)) q = TINT_LEM_00011_rpow x (-(α * q))
      unfold TINT_LEM_00011_rpow
      simp only [if_pos hx.1, if_pos (TINT_LEM_00011_exp_pos _), TINT_LEM_00011_ln_properties.2.1]
      congr 1; ring
    · have hf1_eq : |f₁ x| = 0 := by
        dsimp only [f₁, TINT_CEX_00020_powSingularity]; rw [if_neg hx, abs_zero]
      have heq_nn : ofReal |f₁ x| = 0 := by
        rw [hf1_eq, ofReal_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]; rfl
      rw [heq_nn]
      dsimp only [TINT_DEF_00024_nnIndicator]
      rw [if_neg (show x ∉ Set.Ioo (0 : ℝ) 1 from hx), mul_zero]
      exact nnPow_zero hq
  have hpow_f2 : ∀ {q : ℝ} (hq : 0 < q),
      (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun f₂ x)) q hq) =
        fun x => ofReal (TINT_LEM_00011_rpow x (-(q / p))) * TINT_DEF_00024_nnIndicator (Set.Ici 1) x := by
    intro q hq; funext x
    rw [ofRealFun, extAbs_fin]
    by_cases hx : 1 ≤ x
    · have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hf2_eq : |f₂ x| = TINT_LEM_00011_rpow x (-(1 / p)) := by
        dsimp only [f₂, TINT_CEX_00020_powTail]; rw [if_pos hx]
        exact abs_of_nonneg (rpow_nonneg _ _)
      have heq_nn : ofReal |f₂ x| = ofReal (TINT_LEM_00011_rpow x (-(1 / p))) := by rw [hf2_eq]
      rw [heq_nn, ofReal_of_nonneg (rpow_nonneg _ _)]
      dsimp only [TINT_DEF_00024_nnIndicator]
      rw [if_pos (Set.mem_Ici.mpr hx), mul_one, ofReal_of_nonneg (rpow_nonneg _ _)]
      apply ext_finite
      show TINT_LEM_00011_rpow (TINT_LEM_00011_rpow x (-(1 / p))) q = TINT_LEM_00011_rpow x (-(q / p))
      unfold TINT_LEM_00011_rpow
      simp only [if_pos hx_pos, if_pos (TINT_LEM_00011_exp_pos _), TINT_LEM_00011_ln_properties.2.1]
      congr 1; ring
    · have hf2_eq : |f₂ x| = 0 := by
        dsimp only [f₂, TINT_CEX_00020_powTail]; rw [if_neg hx, abs_zero]
      have heq_nn : ofReal |f₂ x| = 0 := by
        rw [hf2_eq, ofReal_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]; rfl
      rw [heq_nn]
      dsimp only [TINT_DEF_00024_nnIndicator]
      rw [if_neg (show x ∉ Set.Ici (1 : ℝ) from hx), mul_zero]
      exact nnPow_zero hq
  have hf₁_p : TINT_DEF_00034_InLp lam1 (.fin p hp) (ofRealFun f₁) := by
    refine ⟨hf₁_m, ?_⟩
    dsimp only [TINT_DEF_00034_lpNorm]
    rw [nnPow_lt_posInf_iff, hpow_f1 hp0]
    have hlt1 : α * p < 1 := by
      cases e₂ with
      | infty => dsimp only [α]; field_simp [ne_of_gt hp0]; norm_num
      | fin r hr =>
        dsimp only [α]; rw [one_div_mul_eq_div, div_lt_one (by linarith)]; exact hlt
    change TINT_DEF_00026_nnIntegralOn lam1 (Set.Ioo 0 1) _ < posInf
    rw [integral_rpow_neg_Ioo01 (mul_pos hα_pos hp0), if_pos hlt1,
      ofReal_of_nonneg (by linarith [div_pos one_pos (sub_pos.mpr hlt1)])]
    trivial
  have hf₁_not_e₂ : ¬ TINT_DEF_00034_InLp lam1 e₂ (ofRealFun f₁) := by
    intro hmem
    cases e₂ with
    | fin r hr =>
      have hr0 : 0 < r := by linarith
      have hinf := hmem.2
      dsimp only [TINT_DEF_00034_lpNorm] at hinf
      rw [nnPow_lt_posInf_iff, hpow_f1 hr0] at hinf
      have hαr : α * r = 1 := by dsimp only [α]; field_simp [ne_of_gt hr0]
      change TINT_DEF_00026_nnIntegralOn lam1 (Set.Ioo 0 1) _ < posInf at hinf
      rw [integral_rpow_neg_Ioo01 (by rw [hαr]; exact zero_lt_one), hαr, if_neg (lt_irrefl 1)] at hinf
      exact lt_irrefl _ hinf
    | infty =>
      have hfin := hmem.2
      obtain ⟨M, hM0, hMeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
      let δ : ℝ := min 1 (TINT_LEM_00011_rpow (1 / (M + 1)) (2 * p))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (rpow_pos_of_pos (by positivity) (2 * p))
      have hsub : Set.Ioo (0 : ℝ) δ ⊆ { x : ℝ | .finite M hM0 < extAbs (ofRealFun f₁ x) } := by
        intro x hx
        have hx01 : 0 < x ∧ x < 1 := ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
        show .finite M hM0 < extAbs (.finite (f₁ x))
        rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg (f₁ x))]
        have hf1x : f₁ x = TINT_LEM_00011_rpow x (-(1 / (2 * p))) := by
          dsimp only [f₁, TINT_CEX_00020_powSingularity]; rw [if_pos hx01]
        show M < |f₁ x|
        rw [hf1x, abs_of_nonneg (rpow_nonneg _ _)]
        have hx_lt : x < TINT_LEM_00011_rpow (1 / (M + 1)) (2 * p) :=
          lt_of_lt_of_le hx.2 (min_le_right _ _)
        have hstep := TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (1 / (2 * p)) (by positivity)
          (Set.mem_Ici.mpr (le_of_lt hx.1)) (Set.mem_Ici.mpr (rpow_nonneg _ _)) hx_lt
        dsimp only at hstep
        rw [TINT_LEM_00011_rpow_properties.2.2.2.2.1 (1 / (M + 1)) (2 * p) (1 / (2 * p))
          (by positivity) (by positivity) (by positivity),
          mul_one_div_cancel (by positivity), rpow_one_right (by positivity)] at hstep
        have hinv : TINT_LEM_00011_rpow x (-(1 / (2 * p))) =
            1 / TINT_LEM_00011_rpow x (1 / (2 * p)) := by
          unfold TINT_LEM_00011_rpow; rw [if_pos hx.1, if_pos hx.1, neg_mul, exp_neg]
          exact (one_div _).symm
        rw [hinv, lt_div_iff₀ (rpow_pos_of_pos hx.1 _)]
        have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).mp hstep
        have hrp := rpow_pos_of_pos hx.1 (1 / (2 * p))
        nlinarith
      have hpos_meas : 0 < lam1 (Set.Ioo (0 : ℝ) δ) := by
        have hIcc : lam1 (Set.Icc (δ / 3) (2 * δ / 3)) = ofReal (δ / 3) := by
          have hbox := TINT_THM_00025_box_vol.1 (fun _ : Fin 1 => δ / 3) (fun _ : Fin 1 => 2 * δ / 3)
            (fun _ => by linarith)
          have h1 : TINT_DEF_00022_embed1D '' Set.Icc (δ / 3) (2 * δ / 3) =
              TINT_DEF_00018_closedBox (fun _ : Fin 1 => δ / 3) (fun _ => 2 * δ / 3) := by
            ext v; simp only [Set.mem_image, Set.mem_Icc, TINT_DEF_00018_closedBox]
            constructor
            · rintro ⟨y, hy, rfl⟩ _; exact hy
            · intro hv; exact ⟨v 0, hv 0, by funext i; fin_cases i; rfl⟩
          rw [show lam1 (Set.Icc (δ / 3) (2 * δ / 3)) =
              TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Icc (δ / 3) (2 * δ / 3)) from rfl,
              h1, hbox]
          simp; congr 1; ring
        have hIcc_m : Set.Icc (δ / 3) (2 * δ / 3) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
          borelR_subset_lebesgue1D (by
            have hco : (Set.Icc (δ / 3) (2 * δ / 3))ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
              fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
            simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
        have hIoo_m : Set.Ioo (0 : ℝ) δ ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
          borelR_subset_lebesgue1D (fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioo))
        have hle := (TINT_PRO_00026_mono_and_sdiff lam1 hIcc_m hIoo_m
          (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)).2.1
        rw [hIcc] at hle
        exact lt_of_lt_of_le (by rw [ofReal_of_nonneg (by linarith)]; show (0 : ℝ) < δ / 3; linarith) hle
      have hnull_M : lam1 { x : ℝ | .finite M hM0 < extAbs (ofRealFun f₁ x) } = 0 := by
        have hlt_M1 : TINT_DEF_00034_essSup lam1 (ofRealFun f₁) < .finite (M + 1) (by linarith) := by
          change TINT_DEF_00034_lpNorm lam1 .infty (ofRealFun f₁) < .finite (M + 1) (by linarith)
          rw [hMeq]; show M < M + 1; linarith
        have hae := TINT_PRO_00037_essSup_ae_bound lam1 hf₁_m hfin
        change TINT_DEF_00027_AlmostEverywhere lam1
          (fun x => extAbs (ofRealFun f₁ x) ≤ TINT_DEF_00034_lpNorm lam1 .infty (ofRealFun f₁)) at hae
        rw [hMeq] at hae
        obtain ⟨N, hNm, hN0, hNle⟩ := hae
        have hsubN : { x : ℝ | .finite M hM0 < extAbs (ofRealFun f₁ x) } ⊆ N := fun x hx => by
          by_contra hxN; exact not_lt.mpr (hNle x hxN) hx
        exact le_antisymm (le_trans (TINT_PRO_00026_mono_and_sdiff lam1
          (nnMeasurable_gt_set (nnMeasurable_extAbs hf₁_m) hM0) hNm hsubN).2.1 (le_of_eq hN0)) (zero_le _)
      have hle_0 : lam1 (Set.Ioo (0 : ℝ) δ) ≤ 0 := by
        rw [← hnull_M]
        exact (TINT_PRO_00026_mono_and_sdiff lam1
          (borelR_subset_lebesgue1D (fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioo)))
          (nnMeasurable_gt_set (nnMeasurable_extAbs hf₁_m) hM0) hsub).2.1
      exact not_lt.mpr hle_0 hpos_meas
  have hf₂_e₂ : TINT_DEF_00034_InLp lam1 e₂ (ofRealFun f₂) := by
    refine ⟨hf₂_m, ?_⟩
    cases e₂ with
    | fin r hr =>
      have hr0 : 0 < r := by linarith
      dsimp only [TINT_DEF_00034_lpNorm]
      rw [nnPow_lt_posInf_iff, hpow_f2 hr0]
      have hgt1 : 1 < r / p := (one_lt_div hp0).mpr hlt
      change TINT_DEF_00026_nnIntegralOn lam1 (Set.Ici 1) _ < posInf
      rw [integral_rpow_neg_Ici1 (div_pos hr0 hp0), if_pos hgt1,
        ofReal_of_nonneg (by linarith [div_pos one_pos (sub_pos.mpr hgt1)])]
      trivial
    | infty =>
      have hle1 : TINT_DEF_00034_essSup lam1 (ofRealFun f₂) ≤ .finite 1 zero_le_one := by
        refine TINT_PRO_00037_essSup_le_of_ae_bound lam1 hf₂_m zero_le_one
          ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem, lam1.empty, fun x _ => ?_⟩
        dsimp only [ofRealFun, f₂, TINT_CEX_00020_powTail]
        rw [extAbs_fin]
        split_ifs with hx
        · rw [abs_of_nonneg (rpow_nonneg _ _), ofReal_of_nonneg (rpow_nonneg _ _)]
          show TINT_LEM_00011_rpow x (-(1 / p)) ≤ 1
          have h1 : TINT_LEM_00011_rpow x (-(1 / p)) = 1 / TINT_LEM_00011_rpow x (1 / p) := by
            unfold TINT_LEM_00011_rpow
            have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
            rw [if_pos hxp, if_pos hxp, neg_mul, exp_neg]
            exact (one_div _).symm
          rw [h1, div_le_one (rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx) _)]
          conv_lhs => rw [← rpow_one_left (1 / p)]
          exact (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (1 / p) (by positivity)).monotoneOn
            (Set.mem_Ici.mpr (show (0 : ℝ) ≤ 1 by norm_num)) (Set.mem_Ici.mpr (le_trans (show (0 : ℝ) ≤ 1 by norm_num) hx)) hx
        · rw [abs_zero, ofReal_of_nonneg le_rfl]; show (0 : ℝ) ≤ 1; norm_num
      exact lt_of_le_of_lt hle1 trivial
  have hf₂_not_p : ¬ TINT_DEF_00034_InLp lam1 (.fin p hp) (ofRealFun f₂) := by
    intro hmem
    have hfin := hmem.2
    dsimp only [TINT_DEF_00034_lpNorm] at hfin
    rw [nnPow_lt_posInf_iff, hpow_f2 hp0] at hfin
    have hpp : p / p = 1 := div_self (ne_of_gt hp0)
    change TINT_DEF_00026_nnIntegralOn lam1 (Set.Ici 1) _ < posInf at hfin
    rw [integral_rpow_neg_Ici1 (by rw [hpp]; exact zero_lt_one), hpp, if_neg (lt_irrefl 1)] at hfin
    exact lt_irrefl _ hfin
  exact ⟨⟨hf₁_p, hf₁_not_e₂⟩, ⟨hf₂_e₂, hf₂_not_p⟩⟩

end TratadoIntegracion.Chapter8.RealPowersLp
