import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter3.OscillationMeasureZero
import TratadoIntegracion.Chapter4.SmithVolterraCantor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Capítulo 4, Sección 4.5 — Crisis III: La función de Volterra (1881)

Certificación en nivel `lean-structural` de los siete resultados de §4.5 de `TINT-C04 v1.0.0`
(`choice-use: none` en todos los nodos):

- `TINT-DEF-00013`: Funciones `sin` y `cos` definidas desde sus series de potencias centradas en `0`.
- `TINT-PRO-00021`: Convergencia absoluta global, derivación `sin' = cos` y `cos' = -sin`,
  identidad pitagórica `sin² + cos² = 1`, existencia de `π ∈ (0, 4)` y valores `sin(kπ) = 0`,
  `cos(kπ) = (-1)^k`.
- `TINT-LEM-00007`: Núcleo oscilante `h(t) = t² sin(1/t)`, derivabilidad global, acotaciones
  `|h(t)| ≤ t²`, `|h'(t)| ≤ 3`, oscilación `h'(1/(kπ)) = (-1)^{k+1}` y mayor punto crítico `c(δ)`.
- `TINT-DEF-00014`: Bloque elemental simétrico `g_{u, v}` y función global de Volterra `V`.
- `TINT-PRO-00022`: Derivabilidad de `g_{u, v}` en todo `[u, v]`, envolvente cuadrática bilateral,
  acotación uniforme `|g'_{u, v}| ≤ 3` y oscilación entre `+1` y `-1`.
- `TINT-THM-00021`: Teorema de Volterra (1881): `V` derivable en todo `[0, 1]`, `|V'| ≤ 3`,
  `ω(V'; x₀) ≥ 2` en todo `x₀ ∈ K`, `S(V', P) - s(V', P) ≥ 1` y `V' ∉ ℛ([0, 1])`.
- `TINT-COR-00005`: Irreductibilidad de la hipótesis `G' ∈ ℛ([a, b])` en TFC II.

Sin importaciones de teoría de la medida ni integrales preconstruidas de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter4.Volterra

open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter3
open TratadoIntegracion.Chapter4.SmithVolterraCantor

/-! ### `TINT-DEF-00013` (§4.5.1): Seno y coseno por series de potencias -/

/-- Función seno definida por su serie de potencias alternante centrada en `0`. -/
noncomputable def TINT_DEF_00013_sin (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * x ^ (2 * k + 1)

/-- Función coseno definida por su serie de potencias alternante centrada en `0`. -/
noncomputable def TINT_DEF_00013_cos (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) * x ^ (2 * k)

/-! ### Lemas auxiliares para series de potencias, derivación término a término y `π` -/

private lemma factorial_dom_bound {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, (2 * R) ^ n / (n.factorial : ℝ) ≤ M := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * R)
  have htail : ∀ m : ℕ, (2 * R) ^ (N + m) / ((N + m).factorial : ℝ) ≤
      (2 * R) ^ N / (N.factorial : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hfac : ((N + m + 1).factorial : ℝ) = ((N + m + 1 : ℕ) : ℝ) * ((N + m).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hge : 2 * R ≤ ((N + m + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + m + 1)
        linarith
      have hpos_d : (0 : ℝ) < ((N + m + 1 : ℕ) : ℝ) := by positivity
      have hrat : (2 * R) / ((N + m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hpos_d).mpr hge
      have hrew : (2 * R) ^ (N + (m + 1)) / ((N + (m + 1)).factorial : ℝ) =
          ((2 * R) / ((N + m + 1 : ℕ) : ℝ)) * ((2 * R) ^ (N + m) / ((N + m).factorial : ℝ)) := by
        have heq : N + (m + 1) = N + m + 1 := by omega
        rw [heq, pow_succ, hfac]; ring
      rw [hrew]
      have hnn : 0 ≤ (2 * R) ^ (N + m) / ((N + m).factorial : ℝ) := by positivity
      calc ((2 * R) / ((N + m + 1 : ℕ) : ℝ)) * ((2 * R) ^ (N + m) / ((N + m).factorial : ℝ))
          ≤ 1 * ((2 * R) ^ (N + m) / ((N + m).factorial : ℝ)) := mul_le_mul_of_nonneg_right hrat hnn
        _ = (2 * R) ^ (N + m) / ((N + m).factorial : ℝ) := one_mul _
        _ ≤ (2 * R) ^ N / (N.factorial : ℝ) := ih
  let M : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), (2 * R) ^ k / (k.factorial : ℝ)
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range (N + 1), (2 * R) ^ k / (k.factorial : ℝ) :=
      Finset.sum_nonneg fun k _ => by positivity
    dsimp [M]; linarith
  refine ⟨M, hM_pos, fun n => ?_⟩
  have hle_sum : ∀ k ≤ N, (2 * R) ^ k / (k.factorial : ℝ) ≤ M := by
    intro k hk
    have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => (2 * R) ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) hmem
    dsimp [M]; linarith
  rcases le_or_gt n N with hle | hgt
  · exact hle_sum n hle
  · have hEq : n = N + (n - N) := by omega
    rw [hEq]
    exact le_trans (htail (n - N)) (hle_sum N le_rfl)

private lemma summable_pow_div_factorial {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun n : ℕ => R ^ n / (n.factorial : ℝ)) := by
  obtain ⟨M, _, hM⟩ := factorial_dom_bound hR
  have hgeom : Summable (fun n : ℕ => M * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have heq : R ^ n / (n.factorial : ℝ) = ((2 * R) ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ n := by
    have h21 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [mul_pow]
    calc R ^ n / (n.factorial : ℝ)
        = R ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by rw [h21, mul_one]
      _ = (2 : ℝ) ^ n * R ^ n / (n.factorial : ℝ) * (1 / 2 : ℝ) ^ n := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hM n) (by positivity)

private lemma summable_sin_abs (x : ℝ) :
    Summable (fun k : ℕ => |((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * x ^ (2 * k + 1)|) := by
  have hcomp : Summable (fun k : ℕ => |x| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) :=
    (summable_pow_div_factorial (abs_nonneg x)).comp_injective
      (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
  refine hcomp.congr fun k => ?_
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((2 * k + 1).factorial : ℝ))]
  ring

private lemma summable_cos_abs (x : ℝ) :
    Summable (fun k : ℕ => |((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) * x ^ (2 * k)|) := by
  have hcomp : Summable (fun k : ℕ => |x| ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
    (summable_pow_div_factorial (abs_nonneg x)).comp_injective
      (fun a b (h : 2 * a = 2 * b) => by omega)
  refine hcomp.congr fun k => ?_
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((2 * k).factorial : ℝ))]
  ring

private lemma summable_sin_term (x : ℝ) :
    Summable (fun k : ℕ => ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * x ^ (2 * k + 1)) :=
  (summable_sin_abs x).of_abs

private lemma summable_cos_term (x : ℝ) :
    Summable (fun k : ℕ => ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) * x ^ (2 * k)) :=
  (summable_cos_abs x).of_abs

/-- Cota lipschitziana elemental para `|(x + h)^m - x^m| ≤ m * R^{m - 1} * |h|`. -/
private lemma pow_lipschitz_bound (m : ℕ) {R x h : ℝ} (hR : 0 ≤ R)
    (hx : |x| ≤ R) (hxh : |x + h| ≤ R) :
    |(x + h) ^ m - x ^ m| ≤ (m : ℝ) * R ^ (m - 1) * |h| := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hid : (x + h) ^ (m + 2) - x ^ (m + 2) =
          (x + h) * ((x + h) ^ (m + 1) - x ^ (m + 1)) + x ^ (m + 1) * h := by ring
      rw [hid]
      have h1 := abs_add_le ((x + h) * ((x + h) ^ (m + 1) - x ^ (m + 1))) (x ^ (m + 1) * h)
      rw [abs_mul, abs_mul, abs_pow] at h1
      have h2 : |x + h| * |(x + h) ^ (m + 1) - x ^ (m + 1)| ≤
          R * (((m + 1 : ℕ) : ℝ) * R ^ m * |h|) :=
        mul_le_mul hxh ih (abs_nonneg _) hR
      have h3 : |x| ^ (m + 1) * |h| ≤ R ^ (m + 1) * |h| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (m + 1)) (abs_nonneg h)
      have hcalc : R * (((m + 1 : ℕ) : ℝ) * R ^ m * |h|) + R ^ (m + 1) * |h| =
          ((m + 2 : ℕ) : ℝ) * R ^ (m + 1) * |h| := by
        push_cast; rw [pow_succ]; ring
      simpa only [Nat.add_sub_cancel] using le_trans h1 (by linarith)

/-- Cota cuadrática elemental para `|(x + h)^m - x^m - m x^{m-1} h| ≤ m(m-1) R^{m-2} h²`. -/
private lemma pow_taylor_bound (m : ℕ) {R x h : ℝ} (hR : 0 ≤ R)
    (hx : |x| ≤ R) (hxh : |x + h| ≤ R) :
    |(x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h| ≤
      ((m * (m - 1) : ℕ) : ℝ) * R ^ (m - 2) * h ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hid : (x + h) ^ (m + 2) - x ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * h =
          x * ((x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h) +
          h * ((x + h) ^ (m + 1) - x ^ (m + 1)) := by push_cast; ring
      rw [Nat.add_sub_cancel, hid]
      have h1 := abs_add_le
        (x * ((x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h))
        (h * ((x + h) ^ (m + 1) - x ^ (m + 1)))
      rw [abs_mul, abs_mul] at h1
      have hlip := pow_lipschitz_bound (m + 1) hR hx hxh
      rw [Nat.add_sub_cancel] at hlip
      have h2 : |h| * |(x + h) ^ (m + 1) - x ^ (m + 1)| ≤ ((m + 1 : ℕ) : ℝ) * R ^ m * h ^ 2 := by
        calc |h| * |(x + h) ^ (m + 1) - x ^ (m + 1)|
            ≤ |h| * (((m + 1 : ℕ) : ℝ) * R ^ m * |h|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg h)
          _ = ((m + 1 : ℕ) : ℝ) * R ^ m * (|h| ^ 2) := by ring
          _ = ((m + 1 : ℕ) : ℝ) * R ^ m * h ^ 2 := by rw [sq_abs]
      cases m with
      | zero =>
        simp only [Nat.zero_add, pow_zero] at ih h1 h2 ⊢
        have h3 : |x| * |(x + h) ^ 1 - x ^ 1 - (1 : ℝ) * 1 * h| = 0 := by
          have : (x + h) ^ 1 - x ^ 1 - (1 : ℝ) * 1 * h = 0 := by ring
          rw [this, abs_zero, mul_zero]
        norm_num at h1 h2 h3 ⊢
        nlinarith
      | succ m =>
        have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
        have hsub2 : m + 1 + 1 - 2 = m := by omega
        rw [hsub1, hsub2] at ih
        have h3 : |x| * |(x + h) ^ (m + 2) - x ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * h| ≤
            R * ((((m + 2) * (m + 1) : ℕ) : ℝ) * R ^ m * h ^ 2) :=
          mul_le_mul hx ih (abs_nonneg _) hR
        rw [show m + 1 + 1 + 1 - 2 = m + 1 by omega]
        have hcalc : R * ((((m + 2) * (m + 1) : ℕ) : ℝ) * R ^ m * h ^ 2) +
            ((m + 2 : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 =
            (((m + 2) * (m + 2) : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 := by
          push_cast; rw [pow_succ]; ring
        have hle_coeff : (((m + 2) * (m + 2) : ℕ) : ℝ) ≤ (((m + 3) * (m + 2) : ℕ) : ℝ) := by
          exact_mod_cast (by nlinarith : (m + 2) * (m + 2) ≤ (m + 3) * (m + 2))
        have hfin : (((m + 2) * (m + 2) : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 ≤
            (((m + 3) * (m + 2) : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_coeff (by positivity)) (sq_nonneg h)
        linarith

private lemma tsum_abs_le_tsum {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hle : ∀ k, |f k| ≤ g k) : |∑' k, f k| ≤ ∑' k, g k := by
  have h1 : ∑' k, f k ≤ ∑' k, g k := hf.tsum_le_tsum (fun k => le_trans (le_abs_self _) (hle k)) hg
  have h2 : -(∑' k, f k) ≤ ∑' k, g k := by
    rw [← tsum_neg]
    exact hf.neg.tsum_le_tsum (fun k => le_trans (neg_le_abs _) (hle k)) hg
  exact abs_le.mpr ⟨by linarith, h1⟩

/-! ### `TINT-PRO-00021` (§4.5.2): Derivadas, acotación y ceros de `sin` y `cos` -/

/-- `TINT-PRO-00021` (Parte 1): Convergencia absoluta global, valores en `0` y derivadas
`sin'(x) = cos(x)`, `cos'(x) = -sin(x)` en todo `ℝ`. -/
theorem TINT_PRO_00021_deriv :
    (∀ x : ℝ, Summable (fun k : ℕ => |((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * x ^ (2 * k + 1)|) ∧
      Summable (fun k : ℕ => |((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) * x ^ (2 * k)|)) ∧
    TINT_DEF_00013_sin 0 = 0 ∧
    TINT_DEF_00013_cos 0 = 1 ∧
    (∀ x : ℝ, HasDerivAt TINT_DEF_00013_sin (TINT_DEF_00013_cos x) x) ∧
    (∀ x : ℝ, HasDerivAt TINT_DEF_00013_cos (-TINT_DEF_00013_sin x) x) := by
  have hsin0 : TINT_DEF_00013_sin 0 = 0 := by
    unfold TINT_DEF_00013_sin
    have hz : ∀ k : ℕ, ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * (0 : ℝ) ^ (2 * k + 1) = 0 := fun k => by simp
    simp_rw [hz]; exact tsum_zero
  have hcos0 : TINT_DEF_00013_cos 0 = 1 := by
    unfold TINT_DEF_00013_cos
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      have hne : 2 * k ≠ 0 := by omega
      simp [zero_pow hne]
  have hdsin : ∀ x : ℝ, HasDerivAt TINT_DEF_00013_sin (TINT_DEF_00013_cos x) x := by
    intro x
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    set R : ℝ := |x| + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    let maj : ℕ → ℝ := fun k => match k with
      | 0 => 0
      | k + 1 => R ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
    have hmaj_sum : Summable maj := by
      have hs : Summable (fun k : ℕ => R ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) :=
        (summable_pow_div_factorial hR).comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
      rw [← summable_nat_add_iff 1]
      exact hs
    let C : ℝ := ∑' k : ℕ, maj k
    have hC_nn : 0 ≤ C := tsum_nonneg fun k => by cases k <;> dsimp [maj] <;> positivity
    intro ε hε
    refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity), fun h hne hhd => ?_⟩
    rw [Real.dist_eq, sub_zero] at hhd
    have hh1 : |h| < 1 := lt_of_lt_of_le hhd (min_le_left _ _)
    have hh2 : |h| < ε / (C + 1) := lt_of_lt_of_le hhd (min_le_right _ _)
    have hxR : |x| ≤ R := by dsimp [R]; linarith
    have hxhR : |x + h| ≤ R := by dsimp [R]; linarith [abs_add_le x h]
    rw [Real.dist_eq, smul_eq_mul]
    have hdiff_tsum : h⁻¹ * (TINT_DEF_00013_sin (x + h) - TINT_DEF_00013_sin x) - TINT_DEF_00013_cos x =
        ∑' k : ℕ, (((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
          ((x + h) ^ (2 * k + 1) - x ^ (2 * k + 1) - ((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k) * h)) / h := by
      unfold TINT_DEF_00013_sin TINT_DEF_00013_cos
      rw [← (summable_sin_term (x + h)).tsum_sub (summable_sin_term x),
        ← tsum_mul_left, ← ((summable_sin_term (x + h)).sub (summable_sin_term x)).mul_left h⁻¹ |>.tsum_sub
          (summable_cos_term x)]
      congr 1; funext k
      have hfac : ((2 * k + 1).factorial : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
      have hneh : h ≠ 0 := hne
      rw [hfac]
      field_simp
    rw [hdiff_tsum]
    have hterm_le : ∀ k : ℕ,
        |(((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
          ((x + h) ^ (2 * k + 1) - x ^ (2 * k + 1) - ((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k) * h)) / h| ≤
        maj k * |h| := by
      intro k
      cases k with
      | zero =>
        simp [maj]
      | succ k =>
        dsimp only [maj]
        have htb := pow_taylor_bound (2 * (k + 1) + 1) hR hxR hxhR
        have hs1 : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        have hs2 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
        rw [hs1, hs2] at htb
        rw [abs_div, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((2 * (k + 1) + 1).factorial : ℝ))]
        have hfac2 : ((2 * (k + 1) + 1).factorial : ℝ) =
            (((2 * (k + 1) + 1) * (2 * (k + 1)) : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
          have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
          have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [h1, Nat.factorial_succ, show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
          push_cast; ring
        have hh_pos : 0 < |h| := abs_pos.mpr hne
        rw [div_le_iff₀ hh_pos]
        calc 1 / ((2 * (k + 1) + 1).factorial : ℝ) *
              |(x + h) ^ (2 * (k + 1) + 1) - x ^ (2 * (k + 1) + 1) -
                ((2 * (k + 1) + 1 : ℕ) : ℝ) * x ^ (2 * (k + 1)) * h|
            ≤ 1 / ((2 * (k + 1) + 1).factorial : ℝ) *
              ((((2 * (k + 1) + 1) * (2 * (k + 1)) : ℕ) : ℝ) * R ^ (2 * k + 1) * h ^ 2) :=
              mul_le_mul_of_nonneg_left htb (by positivity)
          _ = (R ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * (|h| * |h|) := by
              rw [hfac2, ← sq, sq_abs]
              have hne_c : (((2 * (k + 1) + 1) * (2 * (k + 1)) : ℕ) : ℝ) ≠ 0 := by positivity
              have hne_f : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
              field_simp
          _ = R ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * |h| * |h| := by ring
    have hsum_lhs : Summable (fun k : ℕ =>
        (((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) *
          ((x + h) ^ (2 * k + 1) - x ^ (2 * k + 1) - ((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k) * h)) / h) :=
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (hmaj_sum.mul_right |h|))
    have hbound := tsum_abs_le_tsum hsum_lhs (hmaj_sum.mul_right |h|) hterm_le
    rw [tsum_mul_right] at hbound
    have hC_lt : C * |h| < ε := by
      calc C * |h| ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hh2) hC_nn
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
    exact lt_of_le_of_lt hbound hC_lt
  have hdcos : ∀ x : ℝ, HasDerivAt TINT_DEF_00013_cos (-TINT_DEF_00013_sin x) x := by
    intro x
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    set R : ℝ := |x| + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    let maj : ℕ → ℝ := fun k => match k with
      | 0 => 0
      | k + 1 => R ^ (2 * k) / ((2 * k).factorial : ℝ)
    have hmaj_sum : Summable maj := by
      have hs : Summable (fun k : ℕ => R ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
        (summable_pow_div_factorial hR).comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)
      rw [← summable_nat_add_iff 1]
      exact hs
    let C : ℝ := ∑' k : ℕ, maj k
    have hC_nn : 0 ≤ C := tsum_nonneg fun k => by cases k <;> dsimp [maj] <;> positivity
    intro ε hε
    refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity), fun h hne hhd => ?_⟩
    rw [Real.dist_eq, sub_zero] at hhd
    have hh1 : |h| < 1 := lt_of_lt_of_le hhd (min_le_left _ _)
    have hh2 : |h| < ε / (C + 1) := lt_of_lt_of_le hhd (min_le_right _ _)
    have hxR : |x| ≤ R := by dsimp [R]; linarith
    have hxhR : |x + h| ≤ R := by dsimp [R]; linarith [abs_add_le x h]
    rw [Real.dist_eq, smul_eq_mul, sub_neg_eq_add]
    let dterm : ℕ → ℝ := fun k => match k with
      | 0 => 0
      | k + 1 => ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * x ^ (2 * k + 1)
    have hdterm_sum : Summable dterm := by
      rw [← summable_nat_add_iff 1]; exact summable_sin_term x
    have hsin_eq : TINT_DEF_00013_sin x = ∑' k : ℕ, dterm k := by
      rw [hdterm_sum.tsum_eq_zero_add]
      simp only [dterm, zero_add]; rfl
    have hdiff_tsum : h⁻¹ * (TINT_DEF_00013_cos (x + h) - TINT_DEF_00013_cos x) + TINT_DEF_00013_sin x =
        ∑' k : ℕ, (((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) *
          ((x + h) ^ (2 * k) - x ^ (2 * k) - ((2 * k : ℕ) : ℝ) * x ^ (2 * k - 1) * h)) / h := by
      rw [hsin_eq]
      unfold TINT_DEF_00013_cos
      rw [← (summable_cos_term (x + h)).tsum_sub (summable_cos_term x),
        ← tsum_mul_left, ← (((summable_cos_term (x + h)).sub (summable_cos_term x)).mul_left h⁻¹).tsum_add
          hdterm_sum]
      congr 1; funext k
      cases k with
      | zero => simp [dterm]
      | succ k =>
        dsimp only [dterm]
        have hfac : ((2 * (k + 1)).factorial : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
          have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [h1, Nat.factorial_succ]; push_cast; ring
        have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have hne1 : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
        have hneh : h ≠ 0 := hne
        rw [hsub, hfac, pow_succ (-1 : ℝ) k]
        field_simp; ring
    rw [hdiff_tsum]
    have hterm_le : ∀ k : ℕ,
        |(((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) *
          ((x + h) ^ (2 * k) - x ^ (2 * k) - ((2 * k : ℕ) : ℝ) * x ^ (2 * k - 1) * h)) / h| ≤
        maj k * |h| := by
      intro k
      cases k with
      | zero => simp [maj]
      | succ k =>
        dsimp only [maj]
        have htb := pow_taylor_bound (2 * (k + 1)) hR hxR hxhR
        have hs1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have hs2 : 2 * (k + 1) - 2 = 2 * k := by omega
        rw [hs1, hs2] at htb
        rw [hs1]
        rw [abs_div, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((2 * (k + 1)).factorial : ℝ))]
        have hfac2 : ((2 * (k + 1)).factorial : ℝ) =
            (((2 * (k + 1)) * (2 * k + 1) : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
          have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [h1, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hh_pos : 0 < |h| := abs_pos.mpr hne
        rw [div_le_iff₀ hh_pos]
        calc 1 / ((2 * (k + 1)).factorial : ℝ) *
              |(x + h) ^ (2 * (k + 1)) - x ^ (2 * (k + 1)) -
                ((2 * (k + 1) : ℕ) : ℝ) * x ^ (2 * k + 1) * h|
            ≤ 1 / ((2 * (k + 1)).factorial : ℝ) *
              ((((2 * (k + 1)) * (2 * k + 1) : ℕ) : ℝ) * R ^ (2 * k) * h ^ 2) :=
              mul_le_mul_of_nonneg_left htb (by positivity)
          _ = (R ^ (2 * k) / ((2 * k).factorial : ℝ)) * (|h| * |h|) := by
              rw [hfac2, ← sq, sq_abs]
              have hne_c : (((2 * (k + 1)) * (2 * k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
              have hne_f : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
              field_simp
          _ = R ^ (2 * k) / ((2 * k).factorial : ℝ) * |h| * |h| := by ring
    have hsum_lhs : Summable (fun k : ℕ =>
        (((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) *
          ((x + h) ^ (2 * k) - x ^ (2 * k) - ((2 * k : ℕ) : ℝ) * x ^ (2 * k - 1) * h)) / h) :=
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (hmaj_sum.mul_right |h|))
    have hbound := tsum_abs_le_tsum hsum_lhs (hmaj_sum.mul_right |h|) hterm_le
    rw [tsum_mul_right] at hbound
    have hC_lt : C * |h| < ε := by
      calc C * |h| ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hh2) hC_nn
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
    exact lt_of_le_of_lt hbound hC_lt
  exact ⟨fun x => ⟨summable_sin_abs x, summable_cos_abs x⟩, hsin0, hcos0, hdsin, hdcos⟩

/-- `TINT-PRO-00021` (Parte 2): Identidad pitagórica `sin² x + cos² x = 1` y acotación
`|sin x| ≤ 1`, `|cos x| ≤ 1` para todo `x ∈ ℝ`. -/
theorem TINT_PRO_00021_pythagorean (x : ℝ) :
    (TINT_DEF_00013_sin x) ^ 2 + (TINT_DEF_00013_cos x) ^ 2 = 1 ∧
    |TINT_DEF_00013_sin x| ≤ 1 ∧
    |TINT_DEF_00013_cos x| ≤ 1 := by
  let S : ℝ → ℝ := fun t => TINT_DEF_00013_sin t * TINT_DEF_00013_sin t +
      TINT_DEF_00013_cos t * TINT_DEF_00013_cos t
  have hSderiv : ∀ t : ℝ, HasDerivAt S 0 t := by
    intro t
    have h1 := (TINT_PRO_00021_deriv.2.2.2.1 t).mul (TINT_PRO_00021_deriv.2.2.2.1 t)
    have h2 := (TINT_PRO_00021_deriv.2.2.2.2 t).mul (TINT_PRO_00021_deriv.2.2.2.2 t)
    have h3 := h1.add h2
    have h0 : TINT_DEF_00013_cos t * TINT_DEF_00013_sin t +
        TINT_DEF_00013_sin t * TINT_DEF_00013_cos t +
        (-TINT_DEF_00013_sin t * TINT_DEF_00013_cos t +
          TINT_DEF_00013_cos t * -TINT_DEF_00013_sin t) = 0 := by ring
    rwa [h0] at h3
  have hconst : S x = S 0 :=
    is_const_of_deriv_eq_zero (fun t => (hSderiv t).differentiableAt)
      (fun t => (hSderiv t).deriv) x 0
  have hS0 : S 0 = 1 := by
    dsimp [S]; rw [TINT_PRO_00021_deriv.2.1, TINT_PRO_00021_deriv.2.2.1]; norm_num
  have hpyth : (TINT_DEF_00013_sin x) ^ 2 + (TINT_DEF_00013_cos x) ^ 2 = 1 := by
    rw [hS0] at hconst; dsimp [S] at hconst; nlinarith
  have hsin_bd : |TINT_DEF_00013_sin x| ≤ 1 := by
    rw [abs_le]
    have hsq : (TINT_DEF_00013_sin x) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (TINT_DEF_00013_cos x)]
    exact ⟨by nlinarith, by nlinarith⟩
  have hcos_bd : |TINT_DEF_00013_cos x| ≤ 1 := by
    rw [abs_le]
    have hsq : (TINT_DEF_00013_cos x) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (TINT_DEF_00013_sin x)]
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨hpyth, hsin_bd, hcos_bd⟩

/-- Constante `π := 2 · inf { x > 0 | cos(x) = 0 }` construida desde la serie de potencias. -/
noncomputable def TINT_PRO_00021_pi : ℝ :=
  2 * sInf { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 }

/-- `TINT-PRO-00021` (Parte 3): `π ∈ (0, 4)`, `cos(π/2) = 0`, `sin(π/2) = 1`, desplazamientos
por `π/2` y valores exactos `sin(kπ) = 0`, `cos(kπ) = (-1)^k` para todo `k : ℕ`. -/
theorem TINT_PRO_00021_pi_and_zeros :
    0 < TINT_PRO_00021_pi ∧ TINT_PRO_00021_pi < 4 ∧
    TINT_DEF_00013_cos (TINT_PRO_00021_pi / 2) = 0 ∧
    TINT_DEF_00013_sin (TINT_PRO_00021_pi / 2) = 1 ∧
    (∀ x : ℝ, TINT_DEF_00013_sin (x + TINT_PRO_00021_pi / 2) = TINT_DEF_00013_cos x ∧
      TINT_DEF_00013_cos (x + TINT_PRO_00021_pi / 2) = -TINT_DEF_00013_sin x) ∧
    (∀ k : ℕ, TINT_DEF_00013_sin ((k : ℝ) * TINT_PRO_00021_pi) = 0 ∧
      TINT_DEF_00013_cos ((k : ℝ) * TINT_PRO_00021_pi) = (-1 : ℝ) ^ k) := by
  -- Paso 1: `cos(2) ≤ -1/3 < 0` agrupando pares consecutivos de la serie alternante
  have hcos2 : TINT_DEF_00013_cos 2 ≤ -(1 / 3 : ℝ) := by
    let term : ℕ → ℝ := fun k => ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) * (2 : ℝ) ^ (2 * k)
    have hpartial : ∀ M : ℕ, ∑ k ∈ Finset.range (2 * M + 3), term k ≤ -(1 / 3 : ℝ) := by
      intro M
      induction M with
      | zero =>
        simp [Finset.sum_range_succ, term, Nat.factorial]
        norm_num
      | succ M ih =>
        have hstep : 2 * (M + 1) + 3 = (2 * M + 3) + 1 + 1 := by omega
        rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
        have hpair : term (2 * M + 3) + term (2 * M + 4) ≤ 0 := by
          dsimp only [term]
          have hodd : (-1 : ℝ) ^ (2 * M + 3) = -1 := by
            rw [pow_succ, pow_add, pow_mul]; norm_num
          have heven : (-1 : ℝ) ^ (2 * M + 4) = 1 := by
            rw [show 2 * M + 4 = 2 * (M + 2) by omega, pow_mul]; norm_num
          rw [hodd, heven]
          have hfac : ((2 * (2 * M + 4)).factorial : ℝ) =
              ((4 * M + 8 : ℕ) : ℝ) * ((4 * M + 7 : ℕ) : ℝ) * ((2 * (2 * M + 3)).factorial : ℝ) := by
            have h1 : 2 * (2 * M + 4) = (4 * M + 7) + 1 := by omega
            have h2 : 4 * M + 7 = (2 * (2 * M + 3)) + 1 := by omega
            rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]; push_cast; ring
          have hpow : (2 : ℝ) ^ (2 * (2 * M + 4)) = 4 * (2 : ℝ) ^ (2 * (2 * M + 3)) := by
            have h1 : 2 * (2 * M + 4) = 2 * (2 * M + 3) + 2 := by omega
            rw [h1, pow_add]; norm_num; ring
          rw [hfac, hpow]
          have hpos_f : (0 : ℝ) < ((2 * (2 * M + 3)).factorial : ℝ) := by positivity
          have hpos_p : (0 : ℝ) < (2 : ℝ) ^ (2 * (2 * M + 3)) := by positivity
          have hprod_ge : (4 : ℝ) ≤ ((4 * M + 8 : ℕ) : ℝ) * ((4 * M + 7 : ℕ) : ℝ) := by
            have h1 : (8 : ℝ) ≤ ((4 * M + 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 4 * M + 8)
            have h2 : (7 : ℝ) ≤ ((4 * M + 7 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ 4 * M + 7)
            nlinarith
          have hdiv_le : 4 / (((4 * M + 8 : ℕ) : ℝ) * ((4 * M + 7 : ℕ) : ℝ)) ≤ 1 :=
            (div_le_one (by positivity)).mpr hprod_ge
          have hcalc : (-1 / ((2 * (2 * M + 3)).factorial : ℝ)) * (2 : ℝ) ^ (2 * (2 * M + 3)) +
              1 / (((4 * M + 8 : ℕ) : ℝ) * ((4 * M + 7 : ℕ) : ℝ) * ((2 * (2 * M + 3)).factorial : ℝ)) *
                (4 * (2 : ℝ) ^ (2 * (2 * M + 3))) =
              ((2 : ℝ) ^ (2 * (2 * M + 3)) / ((2 * (2 * M + 3)).factorial : ℝ)) *
                (4 / (((4 * M + 8 : ℕ) : ℝ) * ((4 * M + 7 : ℕ) : ℝ)) - 1) := by
            have hne1 : ((2 * (2 * M + 3)).factorial : ℝ) ≠ 0 := ne_of_gt hpos_f
            have hne2 : ((4 * M + 8 : ℕ) : ℝ) ≠ 0 := by positivity
            have hne3 : ((4 * M + 7 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp; ring
          rw [hcalc]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        linarith
    have htend : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (2 * M + 3), term k)
        Filter.atTop (nhds (TINT_DEF_00013_cos 2)) :=
      (summable_cos_term 2).hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) (fun b => ⟨b, by omega⟩))
    exact le_of_tendsto htend (Filter.Eventually.of_forall hpartial)
  -- Paso 2: Existencia del primer cero positivo `c₀ ∈ (0, 2)` vía Bolzano / TVI
  have hcos_cont : Continuous TINT_DEF_00013_cos :=
    continuous_iff_continuousAt.mpr fun t => (TINT_PRO_00021_deriv.2.2.2.2 t).continuousAt
  let Z : Set ℝ := { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 }
  have hZ_nonempty : Z.Nonempty := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (TINT_DEF_00013_cos 2) (TINT_DEF_00013_cos 0) := by
      rw [TINT_PRO_00021_deriv.2.2.1]; exact ⟨by linarith, by norm_num⟩
    obtain ⟨z, hz_cc, hz_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2)
      hcos_cont.continuousOn h0_mem
    have hz_pos : 0 < z := by
      rcases eq_or_lt_of_le hz_cc.1 with rfl | hlt
      · rw [TINT_PRO_00021_deriv.2.2.1] at hz_eq; norm_num at hz_eq
      · exact hlt
    exact ⟨z, hz_pos, hz_eq⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun x hx => le_of_lt hx.1⟩
  set c₀ : ℝ := sInf Z with hc₀_def
  have hpi_half : TINT_PRO_00021_pi / 2 = c₀ := by
    unfold TINT_PRO_00021_pi; rw [hc₀_def]; ring
  have hc₀_zero : TINT_DEF_00013_cos c₀ = 0 := by
    by_contra hne
    have hcont_c₀ := hcos_cont.continuousAt (x := c₀)
    rw [Metric.continuousAt_iff] at hcont_c₀
    obtain ⟨δ, hδ, hδspec⟩ := hcont_c₀ (|TINT_DEF_00013_cos c₀|) (abs_pos.mpr hne)
    obtain ⟨z, hzZ, hz_lt⟩ := exists_lt_of_csInf_lt hZ_nonempty (show c₀ < c₀ + δ by linarith)
    have hz_ge : c₀ ≤ z := csInf_le hZ_bdd hzZ
    have hdist : dist z c₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hd := hδspec hdist
    rw [Real.dist_eq, hzZ.2, zero_sub, abs_neg] at hd
    linarith
  have hc₀_pos : 0 < c₀ := by
    have hnn : 0 ≤ c₀ := le_csInf hZ_nonempty (fun x hx => le_of_lt hx.1)
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, TINT_PRO_00021_deriv.2.2.1] at hc₀_zero; norm_num at hc₀_zero
    · exact hpos
  have hc₀_lt2 : c₀ < 2 := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (TINT_DEF_00013_cos 2) (TINT_DEF_00013_cos 0) := by
      rw [TINT_PRO_00021_deriv.2.2.1]; exact ⟨by linarith, by norm_num⟩
    obtain ⟨z, hz_cc, hz_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2)
      hcos_cont.continuousOn h0_mem
    have hz_pos : 0 < z := by
      rcases eq_or_lt_of_le hz_cc.1 with rfl | hlt
      · rw [TINT_PRO_00021_deriv.2.2.1] at hz_eq; norm_num at hz_eq
      · exact hlt
    have hc₀_le2 : c₀ ≤ 2 := le_trans (csInf_le hZ_bdd ⟨hz_pos, hz_eq⟩) hz_cc.2
    rcases eq_or_lt_of_le hc₀_le2 with h2 | hlt
    · rw [h2] at hc₀_zero; linarith
    · exact hlt
  -- Paso 3: `sin(c₀) = 1` usando positividad de las sumas parciales impares `T_{2M+1} ≥ c₀ / 3 > 0`
  have hsin_c₀_pos : c₀ / 3 ≤ TINT_DEF_00013_sin c₀ := by
    let term : ℕ → ℝ := fun k => ((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) * c₀ ^ (2 * k + 1)
    have hpair_nn : ∀ m : ℕ, 0 ≤ term (2 * m) + term (2 * m + 1) := by
      intro m
      dsimp only [term]
      have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, heven]; ring
      rw [heven, hodd]
      have hfac : ((2 * (2 * m + 1) + 1).factorial : ℝ) =
          ((4 * m + 3 : ℕ) : ℝ) * ((4 * m + 2 : ℕ) : ℝ) * ((2 * (2 * m) + 1).factorial : ℝ) := by
        have h1 : 2 * (2 * m + 1) + 1 = (4 * m + 2) + 1 := by omega
        have h2 : 4 * m + 2 = (2 * (2 * m) + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]; push_cast; ring
      have hpow : c₀ ^ (2 * (2 * m + 1) + 1) = c₀ ^ 2 * c₀ ^ (2 * (2 * m) + 1) := by
        have h1 : 2 * (2 * m + 1) + 1 = 2 * (2 * m) + 1 + 2 := by omega
        rw [h1, pow_add]; ring
      rw [hfac, hpow]
      have hden_ge : c₀ ^ 2 ≤ ((4 * m + 3 : ℕ) : ℝ) * ((4 * m + 2 : ℕ) : ℝ) := by
        have h1 : (3 : ℝ) ≤ ((4 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 4 * m + 3)
        have h2 : (2 : ℝ) ≤ ((4 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 4 * m + 2)
        nlinarith
      have hdiv_le : c₀ ^ 2 / (((4 * m + 3 : ℕ) : ℝ) * ((4 * m + 2 : ℕ) : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr hden_ge
      have hcalc : (1 / ((2 * (2 * m) + 1).factorial : ℝ)) * c₀ ^ (2 * (2 * m) + 1) +
          (-1 / (((4 * m + 3 : ℕ) : ℝ) * ((4 * m + 2 : ℕ) : ℝ) * ((2 * (2 * m) + 1).factorial : ℝ))) *
            (c₀ ^ 2 * c₀ ^ (2 * (2 * m) + 1)) =
          (c₀ ^ (2 * (2 * m) + 1) / ((2 * (2 * m) + 1).factorial : ℝ)) *
            (1 - c₀ ^ 2 / (((4 * m + 3 : ℕ) : ℝ) * ((4 * m + 2 : ℕ) : ℝ))) := by
        have hne1 : ((2 * (2 * m) + 1).factorial : ℝ) ≠ 0 := by positivity
        have hne2 : ((4 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne3 : ((4 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [hcalc]
      exact mul_nonneg (by positivity) (by linarith)
    have hpartial : ∀ M : ℕ, c₀ / 3 ≤ ∑ k ∈ Finset.range (2 * M + 2), term k := by
      intro M
      induction M with
      | zero =>
        simp [Finset.sum_range_succ, term, Nat.factorial]
        have hc2 : c₀ ^ 2 < 4 := by nlinarith
        nlinarith
      | succ M ih =>
        have hstep : 2 * (M + 1) + 2 = (2 * M + 2) + 1 + 1 := by omega
        rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
        have hp := hpair_nn (M + 1)
        have h2m : 2 * (M + 1) = 2 * M + 2 := by omega
        rw [h2m, show 2 * M + 2 + 1 = 2 * M + 3 by omega] at hp
        linarith
    have htend : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (2 * M + 2), term k)
        Filter.atTop (nhds (TINT_DEF_00013_sin c₀)) :=
      (summable_sin_term c₀).hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) (fun b => ⟨b, by omega⟩))
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hpartial)
  have hsin_c₀ : TINT_DEF_00013_sin c₀ = 1 := by
    have hpyth := (TINT_PRO_00021_pythagorean c₀).1
    rw [hc₀_zero] at hpyth
    nlinarith
  -- Paso 4: Identidades de desplazamiento `sin(x + c₀) = cos(x)` y `cos(x + c₀) = -sin(x)`
  have hshift : ∀ x : ℝ, TINT_DEF_00013_sin (x + c₀) = TINT_DEF_00013_cos x ∧
      TINT_DEF_00013_cos (x + c₀) = -TINT_DEF_00013_sin x := by
    let φ : ℝ → ℝ := fun t =>
      (TINT_DEF_00013_sin (t + c₀) - TINT_DEF_00013_cos t) *
        (TINT_DEF_00013_sin (t + c₀) - TINT_DEF_00013_cos t) +
      (TINT_DEF_00013_cos (t + c₀) + TINT_DEF_00013_sin t) *
        (TINT_DEF_00013_cos (t + c₀) + TINT_DEF_00013_sin t)
    have hφd : ∀ t : ℝ, HasDerivAt φ 0 t := by
      intro t
      have ha : HasDerivAt (fun s => s + c₀) 1 t := (hasDerivAt_id t).add_const c₀
      have hs1 : HasDerivAt (fun s => TINT_DEF_00013_sin (s + c₀)) (TINT_DEF_00013_cos (t + c₀)) t := by
        have h := (TINT_PRO_00021_deriv.2.2.2.1 (t + c₀)).comp t ha
        simpa only [Function.comp_def, mul_one] using h
      have hc1 : HasDerivAt (fun s => TINT_DEF_00013_cos (s + c₀)) (-TINT_DEF_00013_sin (t + c₀)) t := by
        have h := (TINT_PRO_00021_deriv.2.2.2.2 (t + c₀)).comp t ha
        simpa only [Function.comp_def, mul_one] using h
      have hdA : HasDerivAt (fun s => TINT_DEF_00013_sin (s + c₀) - TINT_DEF_00013_cos s)
          (TINT_DEF_00013_cos (t + c₀) - -TINT_DEF_00013_sin t) t :=
        hs1.sub (TINT_PRO_00021_deriv.2.2.2.2 t)
      have hdB : HasDerivAt (fun s => TINT_DEF_00013_cos (s + c₀) + TINT_DEF_00013_sin s)
          (-TINT_DEF_00013_sin (t + c₀) + TINT_DEF_00013_cos t) t :=
        hc1.add (TINT_PRO_00021_deriv.2.2.2.1 t)
      have hdφ := (hdA.mul hdA).add (hdB.mul hdB)
      have h0 : (TINT_DEF_00013_cos (t + c₀) - -TINT_DEF_00013_sin t) *
          (TINT_DEF_00013_sin (t + c₀) - TINT_DEF_00013_cos t) +
          (TINT_DEF_00013_sin (t + c₀) - TINT_DEF_00013_cos t) *
          (TINT_DEF_00013_cos (t + c₀) - -TINT_DEF_00013_sin t) +
          ((-TINT_DEF_00013_sin (t + c₀) + TINT_DEF_00013_cos t) *
          (TINT_DEF_00013_cos (t + c₀) + TINT_DEF_00013_sin t) +
          (TINT_DEF_00013_cos (t + c₀) + TINT_DEF_00013_sin t) *
          (-TINT_DEF_00013_sin (t + c₀) + TINT_DEF_00013_cos t)) = 0 := by ring
      have hφ_eq : (((fun s => TINT_DEF_00013_sin (s + c₀) - TINT_DEF_00013_cos s) *
          (fun s => TINT_DEF_00013_sin (s + c₀) - TINT_DEF_00013_cos s)) +
          ((fun s => TINT_DEF_00013_cos (s + c₀) + TINT_DEF_00013_sin s) *
          (fun s => TINT_DEF_00013_cos (s + c₀) + TINT_DEF_00013_sin s))) = φ := rfl
      rw [hφ_eq, h0] at hdφ
      exact hdφ
    intro x
    have hφx : φ x = φ 0 :=
      is_const_of_deriv_eq_zero (fun t => (hφd t).differentiableAt) (fun t => (hφd t).deriv) x 0
    have hφ0 : φ 0 = 0 := by
      dsimp [φ]
      rw [zero_add, hsin_c₀, hc₀_zero, TINT_PRO_00021_deriv.2.1, TINT_PRO_00021_deriv.2.2.1]
      ring
    rw [hφ0] at hφx
    dsimp [φ] at hφx
    have hA0 : TINT_DEF_00013_sin (x + c₀) - TINT_DEF_00013_cos x = 0 := by
      nlinarith [mul_self_nonneg (TINT_DEF_00013_sin (x + c₀) - TINT_DEF_00013_cos x),
                 mul_self_nonneg (TINT_DEF_00013_cos (x + c₀) + TINT_DEF_00013_sin x)]
    have hB0 : TINT_DEF_00013_cos (x + c₀) + TINT_DEF_00013_sin x = 0 := by
      nlinarith [mul_self_nonneg (TINT_DEF_00013_sin (x + c₀) - TINT_DEF_00013_cos x),
                 mul_self_nonneg (TINT_DEF_00013_cos (x + c₀) + TINT_DEF_00013_sin x)]
    exact ⟨by linarith, by linarith⟩
  have hpi_mult : ∀ k : ℕ, TINT_DEF_00013_sin ((k : ℝ) * TINT_PRO_00021_pi) = 0 ∧
      TINT_DEF_00013_cos ((k : ℝ) * TINT_PRO_00021_pi) = (-1 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      simp [TINT_PRO_00021_deriv.2.1, TINT_PRO_00021_deriv.2.2.1]
    | succ k ih =>
      have heq : ((k + 1 : ℕ) : ℝ) * TINT_PRO_00021_pi =
          ((k : ℝ) * TINT_PRO_00021_pi + c₀) + c₀ := by
        push_cast; linarith [hpi_half]
      rw [heq, (hshift _).1, (hshift _).2, (hshift _).2, (hshift _).1, ih.1, ih.2, pow_succ]
      constructor <;> ring
  refine ⟨by linarith [hpi_half], by linarith [hpi_half], by rw [hpi_half, hc₀_zero],
    by rw [hpi_half, hsin_c₀], fun x => by rw [hpi_half]; exact hshift x, hpi_mult⟩

/-! ### `TINT-LEM-00007` (§4.5.3): Núcleo oscilante `h(t) = t² sin(1/t)` y mayor punto crítico `c(δ)` -/

/-- Núcleo oscilante `h(0) = 0`, `h(t) = t² sin(1/t)` para `t ≠ 0`. -/
noncomputable def TINT_LEM_00007_kernel (t : ℝ) : ℝ :=
  if t = 0 then 0 else t ^ 2 * TINT_DEF_00013_sin (1 / t)

/-- Derivada exacta `h'(0) = 0`, `h'(t) = 2t sin(1/t) - cos(1/t)` para `t ≠ 0`. -/
noncomputable def TINT_LEM_00007_kernelDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0 else 2 * t * TINT_DEF_00013_sin (1 / t) - TINT_DEF_00013_cos (1 / t)

/-- Mayor punto crítico `c(δ) := sup { t ∈ (0, δ] : h'(t) = 0 }` en `(0, δ]`. -/
noncomputable def TINT_LEM_00007_maxCrit (δ : ℝ) : ℝ :=
  sSup { t : ℝ | 0 < t ∧ t ≤ δ ∧ TINT_LEM_00007_kernelDeriv t = 0 }

/-- `TINT-LEM-00007`: Todas las propiedades analíticas del núcleo `h(t) = t² sin(1/t)` y de `c(δ)`. -/
theorem TINT_LEM_00007_kernel_properties :
    (∀ t : ℝ, HasDerivAt TINT_LEM_00007_kernel (TINT_LEM_00007_kernelDeriv t) t) ∧
    ContinuousOn TINT_LEM_00007_kernelDeriv (Set.Ioi 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, |TINT_LEM_00007_kernel t| ≤ t ^ 2 ∧
      |TINT_LEM_00007_kernelDeriv t| ≤ 3) ∧
    (∀ k : ℕ, 1 ≤ k →
      TINT_LEM_00007_kernelDeriv (1 / ((k : ℝ) * TINT_PRO_00021_pi)) = (-1 : ℝ) ^ (k + 1)) ∧
    (∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      let c := TINT_LEM_00007_maxCrit δ
      0 < c ∧ c ≤ δ ∧ TINT_LEM_00007_kernelDeriv c = 0 ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) δ, TINT_LEM_00007_kernelDeriv t = 0 → t ≤ c) ∧
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧
        ∀ k : ℕ, k₀ + 1 ≤ k →
          0 < 1 / ((k : ℝ) * TINT_PRO_00021_pi) ∧
          1 / ((k : ℝ) * TINT_PRO_00021_pi) < c ∧
          TINT_LEM_00007_kernelDeriv (1 / ((k : ℝ) * TINT_PRO_00021_pi)) = (-1 : ℝ) ^ (k + 1)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt TINT_LEM_00007_kernel (TINT_LEM_00007_kernelDeriv t) t := by
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨ε, hε, fun h hne hhd => ?_⟩
      rw [Real.dist_eq, sub_zero] at hhd
      rw [Real.dist_eq, smul_eq_mul, zero_add]
      have hk0 : TINT_LEM_00007_kernel 0 = 0 := by simp [TINT_LEM_00007_kernel]
      have hkd0 : TINT_LEM_00007_kernelDeriv 0 = 0 := by simp [TINT_LEM_00007_kernelDeriv]
      have hkh : TINT_LEM_00007_kernel h = h ^ 2 * TINT_DEF_00013_sin (1 / h) := by
        have hne' : h ≠ 0 := hne
        unfold TINT_LEM_00007_kernel; rw [if_neg hne']
      rw [hk0, hkd0, hkh, sub_zero, sub_zero]
      have hsimp : h⁻¹ * (h ^ 2 * TINT_DEF_00013_sin (1 / h)) = h * TINT_DEF_00013_sin (1 / h) := by
        have hne' : h ≠ 0 := hne; field_simp
      rw [hsimp, abs_mul]
      calc |h| * |TINT_DEF_00013_sin (1 / h)| ≤ |h| * 1 :=
            mul_le_mul_of_nonneg_left (TINT_PRO_00021_pythagorean _).2.1 (abs_nonneg h)
        _ < ε := by linarith
    · have hinv : HasDerivAt (fun s : ℝ => 1 / s) (-(1 / t ^ 2)) t := by
        have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
        convert h1 using 1 <;> simp [one_div]
      have hsin_inv : HasDerivAt (fun s : ℝ => TINT_DEF_00013_sin (1 / s))
          (TINT_DEF_00013_cos (1 / t) * (-(1 / t ^ 2))) t :=
        (TINT_PRO_00021_deriv.2.2.2.1 (1 / t)).comp t hinv
      have hsq : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hprod : HasDerivAt (fun s : ℝ => (s * s) * TINT_DEF_00013_sin (1 / s))
          ((1 * t + t * 1) * TINT_DEF_00013_sin (1 / t) +
            (t * t) * (TINT_DEF_00013_cos (1 / t) * (-(1 / t ^ 2)))) t :=
        hsq.mul hsin_inv
      have hval : (1 * t + t * 1) * TINT_DEF_00013_sin (1 / t) +
          (t * t) * (TINT_DEF_00013_cos (1 / t) * (-(1 / t ^ 2))) =
          TINT_LEM_00007_kernelDeriv t := by
        unfold TINT_LEM_00007_kernelDeriv; rw [if_neg ht]
        field_simp; ring
      rw [hval] at hprod
      refine hprod.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds ht] with s hs
      unfold TINT_LEM_00007_kernel
      rw [if_neg hs]; ring
  have hcont_pos : ContinuousOn TINT_LEM_00007_kernelDeriv (Set.Ioi 0) := by
    have hsin_c : Continuous TINT_DEF_00013_sin :=
      continuous_iff_continuousAt.mpr fun t => (TINT_PRO_00021_deriv.2.2.2.1 t).continuousAt
    have hcos_c : Continuous TINT_DEF_00013_cos :=
      continuous_iff_continuousAt.mpr fun t => (TINT_PRO_00021_deriv.2.2.2.2 t).continuousAt
    have hinv_c : ContinuousOn (fun t : ℝ => 1 / t) (Set.Ioi 0) :=
      continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt ht)
    have hform : ContinuousOn (fun t : ℝ => 2 * t * TINT_DEF_00013_sin (1 / t) -
        TINT_DEF_00013_cos (1 / t)) (Set.Ioi 0) :=
      ((continuousOn_const.mul continuousOn_id).mul (hsin_c.comp_continuousOn hinv_c)).sub
        (hcos_c.comp_continuousOn hinv_c)
    refine hform.congr fun t ht => ?_
    unfold TINT_LEM_00007_kernelDeriv
    rw [if_neg (ne_of_gt ht)]
  have hbounds : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |TINT_LEM_00007_kernel t| ≤ t ^ 2 ∧ |TINT_LEM_00007_kernelDeriv t| ≤ 3 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [TINT_LEM_00007_kernel, TINT_LEM_00007_kernelDeriv]
    · unfold TINT_LEM_00007_kernel TINT_LEM_00007_kernelDeriv
      rw [if_neg ht0, if_neg ht0]
      have hs := (TINT_PRO_00021_pythagorean (1 / t)).2.1
      have hc := (TINT_PRO_00021_pythagorean (1 / t)).2.2
      constructor
      · rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
        calc t ^ 2 * |TINT_DEF_00013_sin (1 / t)| ≤ t ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hs (sq_nonneg t)
          _ = t ^ 2 := mul_one _
      · calc |2 * t * TINT_DEF_00013_sin (1 / t) - TINT_DEF_00013_cos (1 / t)|
            ≤ |2 * t * TINT_DEF_00013_sin (1 / t)| + |TINT_DEF_00013_cos (1 / t)| := abs_sub _ _
          _ = 2 * t * |TINT_DEF_00013_sin (1 / t)| + |TINT_DEF_00013_cos (1 / t)| := by
              rw [abs_mul, abs_of_nonneg (by linarith [ht.1])]
          _ ≤ 2 * t * 1 + 1 := by linarith [mul_le_mul_of_nonneg_left hs (by linarith [ht.1] : 0 ≤ 2 * t)]
          _ ≤ 3 := by linarith [ht.2]
  have htk : ∀ k : ℕ, 1 ≤ k →
      TINT_LEM_00007_kernelDeriv (1 / ((k : ℝ) * TINT_PRO_00021_pi)) = (-1 : ℝ) ^ (k + 1) := by
    intro k hk
    have hpi := TINT_PRO_00021_pi_and_zeros.1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have ht_ne : (1 / ((k : ℝ) * TINT_PRO_00021_pi)) ≠ 0 := by positivity
    unfold TINT_LEM_00007_kernelDeriv
    rw [if_neg ht_ne, one_div_one_div, (TINT_PRO_00021_pi_and_zeros.2.2.2.2.2 k).1,
      (TINT_PRO_00021_pi_and_zeros.2.2.2.2.2 k).2, mul_zero, zero_sub, pow_succ]
    ring
  refine ⟨hderiv, hcont_pos, hbounds, htk, fun δ hδ => ?_⟩
  dsimp only
  have hpi := TINT_PRO_00021_pi_and_zeros.1
  let Zδ : Set ℝ := { t : ℝ | 0 < t ∧ t ≤ δ ∧ TINT_LEM_00007_kernelDeriv t = 0 }
  obtain ⟨k₀, hk₀_gt⟩ := exists_nat_gt (1 / (δ * TINT_PRO_00021_pi))
  let k₁ : ℕ := max k₀ 1
  have hk₁_ge1 : 1 ≤ k₁ := le_max_right _ _
  have htk₁_le : 1 / ((k₁ : ℝ) * TINT_PRO_00021_pi) ≤ δ := by
    have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
    have h1 : 1 / (δ * TINT_PRO_00021_pi) < (k₁ : ℝ) :=
      lt_of_lt_of_le hk₀_gt (by exact_mod_cast le_max_left k₀ 1)
    have h2 : 1 < (k₁ : ℝ) * (δ * TINT_PRO_00021_pi) := by
      have := (div_lt_iff₀ (mul_pos hδ.1 hpi)).mp h1; linarith
    rw [div_le_iff₀ (mul_pos hk₁_pos hpi)]
    linarith
  set t1 : ℝ := 1 / (((k₁ + 1 : ℕ) : ℝ) * TINT_PRO_00021_pi)
  set t0 : ℝ := 1 / ((k₁ : ℝ) * TINT_PRO_00021_pi)
  have ht1_pos : 0 < t1 := by dsimp [t1]; positivity
  have ht1_lt_t0 : t1 < t0 := by
    dsimp [t1, t0]
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    have : (k₁ : ℝ) < ((k₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k₁
    nlinarith
  have ht0_le : t0 ≤ δ := htk₁_le
  have hcont_seg : ContinuousOn TINT_LEM_00007_kernelDeriv (Set.Icc t1 t0) :=
    hcont_pos.mono (fun t ht => lt_of_lt_of_le ht1_pos ht.1)
  have hv1 : TINT_LEM_00007_kernelDeriv t1 = (-1 : ℝ) ^ (k₁ + 2) := htk (k₁ + 1) (by omega)
  have hv0 : TINT_LEM_00007_kernelDeriv t0 = (-1 : ℝ) ^ (k₁ + 1) := htk k₁ hk₁_ge1
  have hz0_ex : ∃ z₀ ∈ Set.Ioo t1 t0, TINT_LEM_00007_kernelDeriv z₀ = 0 := by
    rcases Nat.even_or_odd k₁ with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : TINT_LEM_00007_kernelDeriv t1 = 1 := by
        rw [hv1, hm, show m + m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
      have h0 : TINT_LEM_00007_kernelDeriv t0 = -1 := by
        rw [hv0, hm, show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
      have h0_mem : (0 : ℝ) ∈ Set.Icc (TINT_LEM_00007_kernelDeriv t0) (TINT_LEM_00007_kernelDeriv t1) := by
        rw [h0, h1]; exact ⟨by norm_num, by norm_num⟩
      obtain ⟨z, hz_cc, hzeq⟩ := intermediate_value_Icc' (le_of_lt ht1_lt_t0) hcont_seg h0_mem
      have hz1 : t1 < z := lt_of_le_of_ne hz_cc.1 (by rintro rfl; linarith)
      have hz2 : z < t0 := lt_of_le_of_ne hz_cc.2 (by rintro rfl; linarith)
      exact ⟨z, ⟨hz1, hz2⟩, hzeq⟩
    · have h1 : TINT_LEM_00007_kernelDeriv t1 = -1 := by
        rw [hv1, hm, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      have h0 : TINT_LEM_00007_kernelDeriv t0 = 1 := by
        rw [hv0, hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
      have h0_mem : (0 : ℝ) ∈ Set.Icc (TINT_LEM_00007_kernelDeriv t1) (TINT_LEM_00007_kernelDeriv t0) := by
        rw [h1, h0]; exact ⟨by norm_num, by norm_num⟩
      obtain ⟨z, hz_cc, hzeq⟩ := intermediate_value_Icc (le_of_lt ht1_lt_t0) hcont_seg h0_mem
      have hz1 : t1 < z := lt_of_le_of_ne hz_cc.1 (by rintro rfl; linarith)
      have hz2 : z < t0 := lt_of_le_of_ne hz_cc.2 (by rintro rfl; linarith)
      exact ⟨z, ⟨hz1, hz2⟩, hzeq⟩
  obtain ⟨z₀, hz₀_oo, hz₀_eq⟩ := hz0_ex
  have hz₀_mem : z₀ ∈ Zδ := ⟨lt_trans ht1_pos hz₀_oo.1, le_trans (le_of_lt hz₀_oo.2) ht0_le, hz₀_eq⟩
  have hZδ_ne : Zδ.Nonempty := ⟨z₀, hz₀_mem⟩
  have hZδ_bdd : BddAbove Zδ := ⟨δ, fun t ht => ht.2.1⟩
  have ht1_lt_c : t1 < TINT_LEM_00007_maxCrit δ :=
    lt_of_lt_of_le hz₀_oo.1 (le_csSup hZδ_bdd hz₀_mem)
  have hc_pos : 0 < TINT_LEM_00007_maxCrit δ := lt_trans ht1_pos ht1_lt_c
  have hc_le : TINT_LEM_00007_maxCrit δ ≤ δ := csSup_le hZδ_ne (fun t ht => ht.2.1)
  have hc_zero : TINT_LEM_00007_kernelDeriv (TINT_LEM_00007_maxCrit δ) = 0 := by
    by_contra hne
    have hcont_c : ContinuousAt TINT_LEM_00007_kernelDeriv (TINT_LEM_00007_maxCrit δ) :=
      hcont_pos.continuousAt (Ioi_mem_nhds hc_pos)
    rw [Metric.continuousAt_iff] at hcont_c
    obtain ⟨ρ, hρ, hρspec⟩ := hcont_c (|TINT_LEM_00007_kernelDeriv (TINT_LEM_00007_maxCrit δ)|) (abs_pos.mpr hne)
    obtain ⟨z, hzZ, hz_gt⟩ := exists_lt_of_lt_csSup hZδ_ne
      (show TINT_LEM_00007_maxCrit δ - ρ < TINT_LEM_00007_maxCrit δ by linarith)
    have hz_le : z ≤ TINT_LEM_00007_maxCrit δ := le_csSup hZδ_bdd hzZ
    have hdist : dist z (TINT_LEM_00007_maxCrit δ) < ρ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have hd := hρspec hdist
    rw [Real.dist_eq, hzZ.2.2, zero_sub, abs_neg] at hd
    linarith
  refine ⟨hc_pos, hc_le, hc_zero, fun t ht htz => le_csSup hZδ_bdd ⟨ht.1, ht.2, htz⟩,
    k₁, hk₁_ge1, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hle_t1 : 1 / ((k : ℝ) * TINT_PRO_00021_pi) ≤ t1 := by
    dsimp [t1]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have : ((k₁ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  exact ⟨by positivity, lt_of_le_of_lt hle_t1 ht1_lt_c, htk k (by omega)⟩

/-! ### `TINT-DEF-00014` (§4.5.4) y `TINT-PRO-00022` (§4.5.5): Bloque elemental `g_{u, v}` y función de Volterra `V` -/

/-- Bloque elemental simétrico de Volterra `g_{u, v}` sobre `[u, v]`. -/
noncomputable def TINT_DEF_00014_block (u v x : ℝ) : ℝ :=
  let c := TINT_LEM_00007_maxCrit ((v - u) / 2)
  if x ≤ u + c then TINT_LEM_00007_kernel (x - u)
  else if x < v - c then TINT_LEM_00007_kernel c
  else TINT_LEM_00007_kernel (v - x)

/-- Derivada exacta `g'_{u, v}` del bloque elemental de Volterra sobre `[u, v]`. -/
noncomputable def TINT_DEF_00014_blockDeriv (u v x : ℝ) : ℝ :=
  let c := TINT_LEM_00007_maxCrit ((v - u) / 2)
  if x ≤ u + c then TINT_LEM_00007_kernelDeriv (x - u)
  else if x < v - c then 0
  else -TINT_LEM_00007_kernelDeriv (v - x)

open Classical in
/-- Función de Volterra `V : ℝ → ℝ` ensamblada sobre `[0, 1]`: vale `0` en `K` y `g_{u, v}` en
cada hueco abierto retirado `(u, v) = J_{n+1, j}`. -/
noncomputable def TINT_DEF_00014_volterra (x : ℝ) : ℝ :=
  if h : ∃ p : Σ n : ℕ, Fin (2 ^ n), x ∈ TINT_EXA_00004_svcGap p.1 p.2 then
    let p := Classical.choose h
    TINT_DEF_00014_block (TINT_EXA_00004_svcGapLeft p.1 p.2) (TINT_EXA_00004_svcGapRight p.1 p.2) x
  else 0

open Classical in
/-- Derivada global `V' : ℝ → ℝ` de la función de Volterra sobre `[0, 1]`. -/
noncomputable def TINT_DEF_00014_volterraDeriv (x : ℝ) : ℝ :=
  if h : ∃ p : Σ n : ℕ, Fin (2 ^ n), x ∈ TINT_EXA_00004_svcGap p.1 p.2 then
    let p := Classical.choose h
    TINT_DEF_00014_blockDeriv (TINT_EXA_00004_svcGapLeft p.1 p.2) (TINT_EXA_00004_svcGapRight p.1 p.2) x
  else 0

/-- Pegado bilateral de derivadas laterales en un punto `x₀`. -/
private lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {d x₀ : ℝ}
    (hL : HasDerivWithinAt f d (Set.Iic x₀) x₀)
    (hR : HasDerivWithinAt f d (Set.Ici x₀) x₀) :
    HasDerivAt f d x₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hL hR
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hspec₁⟩ := hL ε hε
  obtain ⟨δ₂, hδ₂, hspec₂⟩ := hR ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist => ?_⟩
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · exact hspec₁ ⟨le_of_lt hlt, ne_of_lt hlt⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
  · exact hspec₂ ⟨le_of_lt hgt, ne_of_gt hgt⟩ (lt_of_lt_of_le hdist (min_le_right _ _))

/-- `TINT-PRO-00022`: Derivabilidad en todo `[u, v]` (y derivabilidad bilateral en `(u, v)`),
ajuste nulo en extremos, envolvente cuadrática bilateral, cota `|g'_{u, v}| ≤ 3` y
oscilación `±1` en `(u, u + c)`. -/
theorem TINT_PRO_00022_block_properties {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1) :
    let c := TINT_LEM_00007_maxCrit ((v - u) / 2)
    (0 < c ∧ u + c ≤ v - c) ∧
    (∀ x ∈ Set.Icc u v, HasDerivWithinAt (TINT_DEF_00014_block u v)
      (TINT_DEF_00014_blockDeriv u v x) (Set.Icc u v) x) ∧
    (∀ x ∈ Set.Ioo u v, HasDerivAt (TINT_DEF_00014_block u v)
      (TINT_DEF_00014_blockDeriv u v x) x) ∧
    (TINT_DEF_00014_block u v u = 0 ∧ TINT_DEF_00014_block u v v = 0 ∧
      TINT_DEF_00014_blockDeriv u v u = 0 ∧ TINT_DEF_00014_blockDeriv u v v = 0) ∧
    (∀ x ∈ Set.Icc u v, |TINT_DEF_00014_block u v x| ≤ min ((x - u) ^ 2) ((v - x) ^ 2)) ∧
    (∀ x ∈ Set.Icc u v, |TINT_DEF_00014_blockDeriv u v x| ≤ 3) ∧
    (∃ x_pos ∈ Set.Ioo u (u + c), TINT_DEF_00014_blockDeriv u v x_pos = 1) ∧
    (∃ x_neg ∈ Set.Ioo u (u + c), TINT_DEF_00014_blockDeriv u v x_neg = -1) := by
  set δ : ℝ := (v - u) / 2 with hδ_def
  have hδ_mem : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hcrit := TINT_LEM_00007_kernel_properties.2.2.2.2 δ hδ_mem
  set c : ℝ := TINT_LEM_00007_maxCrit δ with hc_def
  have hc_pos : 0 < c := hcrit.1
  have hc_le : c ≤ δ := hcrit.2.1
  have hc_zero : TINT_LEM_00007_kernelDeriv c = 0 := hcrit.2.2.1
  have huc_le_vc : u + c ≤ v - c := by linarith [hδ_def]
  have hkern_d := TINT_LEM_00007_kernel_properties.1
  have hkern_bd := TINT_LEM_00007_kernel_properties.2.2.1
  -- Derivada lateral izquierda/derecha de `h(x - u)` y `h(v - x)`
  have hd_left : ∀ x : ℝ, HasDerivAt (fun t => TINT_LEM_00007_kernel (t - u))
      (TINT_LEM_00007_kernelDeriv (x - u)) x := fun x => by
    have h := (hkern_d (x - u)).comp x ((hasDerivAt_id x).sub_const u)
    rw [mul_one] at h
    exact h
  have hd_right : ∀ x : ℝ, HasDerivAt (fun t => TINT_LEM_00007_kernel (v - t))
      (-TINT_LEM_00007_kernelDeriv (v - x)) x := fun x => by
    have h1 : HasDerivAt (fun t => v - t) (-1) x := by
      have h := (hasDerivAt_const x v).sub (hasDerivAt_id x)
      rw [zero_sub] at h
      exact h
    have h := (hkern_d (v - x)).comp x h1
    rw [mul_neg_one] at h
    exact h
  -- Derivabilidad bilateral en TODO `x ∈ ℝ`! (De hecho `block u v` es derivable en todo `ℝ`!)
  have hd_all : ∀ x : ℝ, HasDerivAt (TINT_DEF_00014_block u v) (TINT_DEF_00014_blockDeriv u v x) x := by
    intro x
    rcases lt_trichotomy x (u + c) with hlt1 | rfl | hgt1
    · have hval : TINT_DEF_00014_blockDeriv u v x = TINT_LEM_00007_kernelDeriv (x - u) := by
        unfold TINT_DEF_00014_blockDeriv; rw [← hδ_def, ← hc_def, if_pos (le_of_lt hlt1)]
      rw [hval]
      refine (hd_left x).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hlt1] with t ht
      unfold TINT_DEF_00014_block; rw [← hδ_def, ← hc_def, if_pos (le_of_lt ht)]
    · -- Punto de empalme `x = u + c` (incluye el caso límite `u + c = v - c`)
      have hval : TINT_DEF_00014_blockDeriv u v (u + c) = 0 := by
        unfold TINT_DEF_00014_blockDeriv
        rw [← hδ_def, ← hc_def, if_pos le_rfl, add_sub_cancel_left, hc_zero]
      rw [hval]
      have hL : HasDerivWithinAt (TINT_DEF_00014_block u v) 0 (Set.Iic (u + c)) (u + c) := by
        have h1 : HasDerivWithinAt (fun t => TINT_LEM_00007_kernel (t - u)) 0
            (Set.Iic (u + c)) (u + c) := by
          have := (hd_left (u + c)).hasDerivWithinAt (s := Set.Iic (u + c))
          rwa [add_sub_cancel_left, hc_zero] at this
        refine h1.congr (fun t ht => ?_) ?_
        · unfold TINT_DEF_00014_block; dsimp only; rw [← hδ_def, ← hc_def, if_pos (Set.mem_Iic.mp ht)]
        · unfold TINT_DEF_00014_block; dsimp only; rw [← hδ_def, ← hc_def, if_pos le_rfl]
      have hR : HasDerivWithinAt (TINT_DEF_00014_block u v) 0 (Set.Ici (u + c)) (u + c) := by
        rcases eq_or_lt_of_le huc_le_vc with heq | hlt
        · have h1 : HasDerivWithinAt (fun t => TINT_LEM_00007_kernel (v - t)) 0
              (Set.Ici (u + c)) (u + c) := by
            have := (hd_right (u + c)).hasDerivWithinAt (s := Set.Ici (u + c))
            have hvc : v - (u + c) = c := by linarith
            rwa [hvc, hc_zero, neg_zero] at this
          refine h1.congr (fun t ht => ?_) ?_
          · rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
            · unfold TINT_DEF_00014_block; dsimp only
              rw [← hδ_def, ← hc_def, if_pos le_rfl, add_sub_cancel_left]
              congr 1; linarith
            · unfold TINT_DEF_00014_block; dsimp only
              rw [← hδ_def, ← hc_def, if_neg (not_le.mpr hgt), if_neg (not_lt.mpr (by linarith))]
          · unfold TINT_DEF_00014_block; dsimp only
            rw [← hδ_def, ← hc_def, if_pos le_rfl, add_sub_cancel_left]
            congr 1; linarith
        · have h1 : HasDerivWithinAt (fun _ : ℝ => TINT_LEM_00007_kernel c) 0
              (Set.Ici (u + c)) (u + c) := (hasDerivAt_const (u + c) _).hasDerivWithinAt
          refine h1.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hlt), self_mem_nhdsWithin]
              with t ht1 ht2
            rcases eq_or_lt_of_le (Set.mem_Ici.mp ht2) with rfl | hgt
            · unfold TINT_DEF_00014_block; dsimp only
              rw [← hδ_def, ← hc_def, if_pos le_rfl, add_sub_cancel_left]
            · unfold TINT_DEF_00014_block; dsimp only
              rw [← hδ_def, ← hc_def, if_neg (not_le.mpr hgt), if_pos ht1]
          · unfold TINT_DEF_00014_block; dsimp only
            rw [← hδ_def, ← hc_def, if_pos le_rfl, add_sub_cancel_left]
      exact hasDerivAt_of_left_right hL hR
    · rcases lt_trichotomy x (v - c) with hlt2 | rfl | hgt2
      · have hval : TINT_DEF_00014_blockDeriv u v x = 0 := by
          unfold TINT_DEF_00014_blockDeriv
          rw [← hδ_def, ← hc_def, if_neg (not_le.mpr hgt1), if_pos hlt2]
        rw [hval]
        refine (hasDerivAt_const x (TINT_LEM_00007_kernel c)).congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds hgt1, eventually_lt_nhds hlt2] with t ht1 ht2
        unfold TINT_DEF_00014_block
        rw [← hδ_def, ← hc_def, if_neg (not_le.mpr ht1), if_pos ht2]
      · -- Segundo punto de empalme `x = v - c` (con `u + c < v - c`)
        have hval : TINT_DEF_00014_blockDeriv u v (v - c) = 0 := by
          unfold TINT_DEF_00014_blockDeriv
          rw [← hδ_def, ← hc_def, if_neg (not_le.mpr hgt1), if_neg (lt_irrefl _),
            sub_sub_cancel, hc_zero, neg_zero]
        rw [hval]
        have hL : HasDerivWithinAt (TINT_DEF_00014_block u v) 0 (Set.Iic (v - c)) (v - c) := by
          have h1 : HasDerivWithinAt (fun _ : ℝ => TINT_LEM_00007_kernel c) 0
              (Set.Iic (v - c)) (v - c) := (hasDerivAt_const (v - c) _).hasDerivWithinAt
          refine h1.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hgt1), self_mem_nhdsWithin]
              with t ht1 ht2
            rcases eq_or_lt_of_le (Set.mem_Iic.mp ht2) with rfl | hlt
            · unfold TINT_DEF_00014_block; dsimp only
              rw [← hδ_def, ← hc_def, if_neg (not_le.mpr hgt1), if_neg (lt_irrefl _), sub_sub_cancel]
            · unfold TINT_DEF_00014_block; dsimp only
              rw [← hδ_def, ← hc_def, if_neg (not_le.mpr ht1), if_pos hlt]
          · unfold TINT_DEF_00014_block; dsimp only
            rw [← hδ_def, ← hc_def, if_neg (not_le.mpr hgt1), if_neg (lt_irrefl _), sub_sub_cancel]
        have hR : HasDerivWithinAt (TINT_DEF_00014_block u v) 0 (Set.Ici (v - c)) (v - c) := by
          have h1 : HasDerivWithinAt (fun t => TINT_LEM_00007_kernel (v - t)) 0
              (Set.Ici (v - c)) (v - c) := by
            have := (hd_right (v - c)).hasDerivWithinAt (s := Set.Ici (v - c))
            rwa [sub_sub_cancel, hc_zero, neg_zero] at this
          refine h1.congr (fun t ht => ?_) ?_
          · unfold TINT_DEF_00014_block
            rw [← hδ_def, ← hc_def, if_neg (not_le.mpr (lt_of_lt_of_le hgt1 ht)),
              if_neg (not_lt.mpr ht)]
          · unfold TINT_DEF_00014_block
            rw [← hδ_def, ← hc_def, if_neg (not_le.mpr hgt1), if_neg (lt_irrefl _)]
        exact hasDerivAt_of_left_right hL hR
      · have hval : TINT_DEF_00014_blockDeriv u v x = -TINT_LEM_00007_kernelDeriv (v - x) := by
          unfold TINT_DEF_00014_blockDeriv
          rw [← hδ_def, ← hc_def, if_neg (not_le.mpr hgt1), if_neg (not_lt.mpr (le_of_lt hgt2))]
        rw [hval]
        refine (hd_right x).congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds hgt2] with t ht
        unfold TINT_DEF_00014_block
        rw [← hδ_def, ← hc_def, if_neg (not_le.mpr (lt_of_le_of_lt huc_le_vc ht)),
          if_neg (not_lt.mpr (le_of_lt ht))]
  -- Valores y derivadas en los extremos `u` y `v`
  have hends : TINT_DEF_00014_block u v u = 0 ∧ TINT_DEF_00014_block u v v = 0 ∧
      TINT_DEF_00014_blockDeriv u v u = 0 ∧ TINT_DEF_00014_blockDeriv u v v = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold TINT_DEF_00014_block
      rw [← hδ_def, ← hc_def, if_pos (by linarith), sub_self]; simp [TINT_LEM_00007_kernel]
    · unfold TINT_DEF_00014_block
      rw [← hδ_def, ← hc_def, if_neg (by linarith), if_neg (by linarith), sub_self]
      simp [TINT_LEM_00007_kernel]
    · unfold TINT_DEF_00014_blockDeriv
      rw [← hδ_def, ← hc_def, if_pos (by linarith), sub_self]; simp [TINT_LEM_00007_kernelDeriv]
    · unfold TINT_DEF_00014_blockDeriv
      rw [← hδ_def, ← hc_def, if_neg (by linarith), if_neg (by linarith), sub_self]
      simp [TINT_LEM_00007_kernelDeriv]
  -- Envolvente cuadrática bilateral
  have henv : ∀ x ∈ Set.Icc u v, |TINT_DEF_00014_block u v x| ≤ min ((x - u) ^ 2) ((v - x) ^ 2) := by
    intro x hx
    unfold TINT_DEF_00014_block; dsimp only; rw [← hδ_def, ← hc_def]
    split_ifs with h1 h2
    · have ht_cc : x - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2, hu0, hv1]⟩
      have hb := (hkern_bd (x - u) ht_cc).1
      have hle : x - u ≤ v - x := by linarith [h1, huc_le_vc]
      have hsq : (x - u) ^ 2 ≤ (v - x) ^ 2 := by nlinarith [hx.1]
      rw [min_eq_left hsq]; exact hb
    · push Not at h1
      have hc_cc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hc_pos, le_trans hc_le hδ_mem.2⟩
      have hb := (hkern_bd c hc_cc).1
      refine le_min ?_ ?_
      · exact le_trans hb (by nlinarith [hc_pos, h1])
      · exact le_trans hb (by nlinarith [hc_pos, h2])
    · push Not at h1 h2
      have ht_cc : v - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1, hu0, hv1]⟩
      have hb := (hkern_bd (v - x) ht_cc).1
      have hle : v - x ≤ x - u := by linarith [h2, huc_le_vc]
      have hsq : (v - x) ^ 2 ≤ (x - u) ^ 2 := by nlinarith [hx.2]
      rw [min_eq_right hsq]; exact hb
  -- Acotación uniforme `|g'_{u, v}| ≤ 3`
  have hd_bd : ∀ x ∈ Set.Icc u v, |TINT_DEF_00014_blockDeriv u v x| ≤ 3 := by
    intro x hx
    unfold TINT_DEF_00014_blockDeriv; dsimp only; rw [← hδ_def, ← hc_def]
    split_ifs with h1 h2
    · exact (hkern_bd (x - u) ⟨by linarith [hx.1], by linarith [hx.2, hu0, hv1]⟩).2
    · norm_num
    · rw [abs_neg]
      exact (hkern_bd (v - x) ⟨by linarith [hx.2], by linarith [hx.1, hu0, hv1]⟩).2
  -- Oscilación entre `+1` y `-1` en `(u, u + c)`
  obtain ⟨k₀, _, hk₀spec⟩ := hcrit.2.2.2.2
  have h1 := hk₀spec (k₀ + 1) le_rfl
  have h2 := hk₀spec (k₀ + 2) (by omega)
  let t1 := 1 / (((k₀ + 1 : ℕ) : ℝ) * TINT_PRO_00021_pi)
  let t2 := 1 / (((k₀ + 2 : ℕ) : ℝ) * TINT_PRO_00021_pi)
  have hd_t1 : TINT_DEF_00014_blockDeriv u v (u + t1) = (-1 : ℝ) ^ (k₀ + 2) := by
    unfold TINT_DEF_00014_blockDeriv
    rw [← hδ_def, ← hc_def, if_pos (by linarith [h1.2.1]), add_sub_cancel_left]
    exact h1.2.2
  have hd_t2 : TINT_DEF_00014_blockDeriv u v (u + t2) = (-1 : ℝ) ^ (k₀ + 3) := by
    unfold TINT_DEF_00014_blockDeriv
    rw [← hδ_def, ← hc_def, if_pos (by linarith [h2.2.1]), add_sub_cancel_left]
    exact h2.2.2
  have hosc : (∃ x_pos ∈ Set.Ioo u (u + c), TINT_DEF_00014_blockDeriv u v x_pos = 1) ∧
      (∃ x_neg ∈ Set.Ioo u (u + c), TINT_DEF_00014_blockDeriv u v x_neg = -1) := by
    rcases Nat.even_or_odd k₀ with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨⟨u + t1, ⟨by linarith [h1.1], by linarith [h1.2.1]⟩, ?_⟩,
              ⟨u + t2, ⟨by linarith [h2.1], by linarith [h2.2.1]⟩, ?_⟩⟩
      · rw [hd_t1, hm, show m + m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
      · rw [hd_t2, hm, show m + m + 3 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    · refine ⟨⟨u + t2, ⟨by linarith [h2.1], by linarith [h2.2.1]⟩, ?_⟩,
              ⟨u + t1, ⟨by linarith [h1.1], by linarith [h1.2.1]⟩, ?_⟩⟩
      · rw [hd_t2, hm, show 2 * m + 1 + 3 = 2 * (m + 2) by omega, pow_mul]; norm_num
      · rw [hd_t1, hm, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  exact ⟨⟨hc_pos, huc_le_vc⟩, fun x _ => (hd_all x).hasDerivWithinAt, fun x _ => hd_all x,
    hends, henv, hd_bd, hosc.1, hosc.2⟩

/-! ### `TINT-THM-00021` (§4.5.6): Teorema de Volterra (1881) -/

private lemma volterra_eq_block_on_gap {n : ℕ} {j : Fin (2 ^ n)} {x : ℝ}
    (hx : x ∈ TINT_EXA_00004_svcGap n j) :
    TINT_DEF_00014_volterra x =
      TINT_DEF_00014_block (TINT_EXA_00004_svcGapLeft n j) (TINT_EXA_00004_svcGapRight n j) x ∧
    TINT_DEF_00014_volterraDeriv x =
      TINT_DEF_00014_blockDeriv (TINT_EXA_00004_svcGapLeft n j) (TINT_EXA_00004_svcGapRight n j) x := by
  classical
  have hex : ∃ p : Σ m : ℕ, Fin (2 ^ m), x ∈ TINT_EXA_00004_svcGap p.1 p.2 := ⟨⟨n, j⟩, hx⟩
  have huniq : Classical.choose hex = ⟨n, j⟩ := by
    by_contra hne
    exact Set.disjoint_left.mp (svcGaps_pairwise_disjoint hne) (Classical.choose_spec hex) hx
  unfold TINT_DEF_00014_volterra TINT_DEF_00014_volterraDeriv
  rw [dif_pos hex, dif_pos hex, huniq]
  exact ⟨rfl, rfl⟩

private lemma volterra_zero_on_K {x : ℝ} (hx : x ∈ TINT_EXA_00004_svcSet) :
    TINT_DEF_00014_volterra x = 0 ∧ TINT_DEF_00014_volterraDeriv x = 0 := by
  classical
  have hnot : ¬ ∃ p : Σ m : ℕ, Fin (2 ^ m), x ∈ TINT_EXA_00004_svcGap p.1 p.2 := by
    rintro ⟨⟨n, j⟩, hgap⟩
    have hc : x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet := by
      rw [svc_compl_eq_iUnion_gaps]
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, hgap⟩⟩
    exact hc.2 hx
  unfold TINT_DEF_00014_volterra TINT_DEF_00014_volterraDeriv
  rw [dif_neg hnot, dif_neg hnot]
  exact ⟨rfl, rfl⟩

/-- `TINT-THM-00021` (Teorema de Volterra, 1881):
`V` es derivable en todo `[0, 1]` con derivada globalmente acotada `|V'| ≤ 3`, oscilación
`ω(V'; x₀) ≥ 2` en todo `x₀ ∈ K`, brecha `S(V', P) - s(V', P) ≥ 1` para toda partición `P`,
y por tanto `V' ∉ ℛ([0, 1])`. -/
theorem TINT_THM_00021_volterra :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt TINT_DEF_00014_volterra (TINT_DEF_00014_volterraDeriv x) (Set.Icc 0 1) x) ∧
    (∀ x ∈ TINT_EXA_00004_svcSet, TINT_DEF_00014_volterraDeriv x = 0) ∧
    (∀ (n : ℕ) (j : Fin (2 ^ n)) (x : ℝ), x ∈ TINT_EXA_00004_svcGap n j →
      TINT_DEF_00014_volterraDeriv x =
        TINT_DEF_00014_blockDeriv (TINT_EXA_00004_svcGapLeft n j) (TINT_EXA_00004_svcGapRight n j) x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, |TINT_DEF_00014_volterraDeriv x| ≤ 3) ∧
    (∀ x₀ ∈ TINT_EXA_00004_svcSet, 2 ≤ TINT_DEF_00006_pointOsc 0 1 TINT_DEF_00014_volterraDeriv x₀) ∧
    (TINT_EXA_00004_svcSet ⊆ TINT_DEF_00006_oscGeSet 0 1 TINT_DEF_00014_volterraDeriv 2 ∧
      TINT_DEF_00006_oscGeSet 0 1 TINT_DEF_00014_volterraDeriv 2 ⊆
        TINT_DEF_00006_discontSet 0 1 TINT_DEF_00014_volterraDeriv) ∧
    (∀ P : TINT_DEF_00003_Partition 0 1 zero_lt_one,
      1 ≤ TINT_DEF_00004_upperSum TINT_DEF_00014_volterraDeriv P -
        TINT_DEF_00004_lowerSum TINT_DEF_00014_volterraDeriv P) ∧
    TINT_DEF_00014_volterraDeriv ∉ TINT_NOT_00002_RiemannSet zero_lt_one := by
  classical
  have hKsub : TINT_EXA_00004_svcSet ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx; have h0 := Set.mem_iInter.mp hx 0; rwa [svcStage_zero] at h0
  have hgap_ends : ∀ (n : ℕ) (j : Fin (2 ^ n)),
      0 ≤ TINT_EXA_00004_svcGapLeft n j ∧
      TINT_EXA_00004_svcGapLeft n j < TINT_EXA_00004_svcGapRight n j ∧
      TINT_EXA_00004_svcGapRight n j ≤ 1 := by
    intro n j
    have hsub := svcInterval_subset_Icc01 n j
    have hrec := svcLen_recurrence n
    refine ⟨?_, svcGap_lt n j, ?_⟩
    · have := (hsub ⟨le_rfl, by linarith [svcLen_pos n]⟩).1
      unfold TINT_EXA_00004_svcGapLeft; linarith [svcLen_pos (n + 1)]
    · have := (hsub ⟨by linarith [svcLen_pos n], le_rfl⟩).2
      unfold TINT_EXA_00004_svcGapRight; linarith [svcLen_pos (n + 1)]
  -- Parte (1): Derivabilidad en todo `[0, 1]`
  have hderiv_all : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt TINT_DEF_00014_volterra (TINT_DEF_00014_volterraDeriv x₀) (Set.Icc 0 1) x₀ := by
    intro x₀ hx₀
    by_cases hx₀K : x₀ ∈ TINT_EXA_00004_svcSet
    · have hz0 := volterra_zero_on_K hx₀K
      rw [hz0.2, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨ε, hε, fun x hx hdist => ?_⟩
      have hne : x ≠ x₀ := hx.2
      have hquad : |TINT_DEF_00014_volterra x| ≤ (x - x₀) ^ 2 := by
        by_cases hxK : x ∈ TINT_EXA_00004_svcSet
        · rw [(volterra_zero_on_K hxK).1, abs_zero]; exact sq_nonneg _
        · have hxc : x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet := ⟨hx.1, hxK⟩
          rw [svc_compl_eq_iUnion_gaps] at hxc
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxc
          obtain ⟨j, hgap⟩ := Set.mem_iUnion.mp hn
          rw [(volterra_eq_block_on_gap hgap).1]
          have he := hgap_ends n j
          have hbp := TINT_PRO_00022_block_properties he.1 he.2.1 he.2.2
          have henv := hbp.2.2.2.2.1 x ⟨le_of_lt hgap.1, le_of_lt hgap.2⟩
          -- `x₀ ∈ K` no pertenece al hueco abierto `(u, v)`, luego `x₀ ≤ u` o `v ≤ x₀`
          have hx₀_not : x₀ ∉ TINT_EXA_00004_svcGap n j := by
            intro hm
            have hc : x₀ ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet := by
              rw [svc_compl_eq_iUnion_gaps]
              exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, hm⟩⟩
            exact hc.2 hx₀K
          unfold TINT_EXA_00004_svcGap at hgap hx₀_not
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hx₀_not
          rcases hx₀_not with hle | hge
          · exact le_trans henv (le_trans (min_le_left _ _) (by nlinarith [hgap.1]))
          · exact le_trans henv (le_trans (min_le_right _ _) (by nlinarith [hgap.2]))
      rw [Real.dist_eq, slope_def_field, hz0.1, sub_zero, sub_zero, abs_div]
      have hpos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hle : |TINT_DEF_00014_volterra x| / |x - x₀| ≤ |x - x₀| := by
        rw [div_le_iff₀ hpos, ← sq, sq_abs]; exact hquad
      rw [Real.dist_eq] at hdist
      exact lt_of_le_of_lt hle hdist
    · have hxc : x₀ ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet := ⟨hx₀, hx₀K⟩
      rw [svc_compl_eq_iUnion_gaps] at hxc
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxc
      obtain ⟨j, hgap⟩ := Set.mem_iUnion.mp hn
      have he := hgap_ends n j
      have hbp := TINT_PRO_00022_block_properties he.1 he.2.1 he.2.2
      have hd_at := hbp.2.2.1 x₀ hgap
      rw [← (volterra_eq_block_on_gap hgap).2] at hd_at
      have hd_V : HasDerivAt TINT_DEF_00014_volterra (TINT_DEF_00014_volterraDeriv x₀) x₀ := by
        refine hd_at.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hgap] with t ht
        exact (volterra_eq_block_on_gap ht).1
      exact hd_V.hasDerivWithinAt
  -- Parte (2): `|V'(x)| ≤ 3` en `[0, 1]`
  have hbd_V' : ∀ x ∈ Set.Icc (0 : ℝ) 1, |TINT_DEF_00014_volterraDeriv x| ≤ 3 := by
    intro x hx
    by_cases hxK : x ∈ TINT_EXA_00004_svcSet
    · rw [(volterra_zero_on_K hxK).2]; norm_num
    · have hxc : x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet := ⟨hx, hxK⟩
      rw [svc_compl_eq_iUnion_gaps] at hxc
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxc
      obtain ⟨j, hgap⟩ := Set.mem_iUnion.mp hn
      rw [(volterra_eq_block_on_gap hgap).2]
      have he := hgap_ends n j
      exact (TINT_PRO_00022_block_properties he.1 he.2.1 he.2.2).2.2.2.2.2.1 x
        ⟨le_of_lt hgap.1, le_of_lt hgap.2⟩
  have hbd_V'_pair : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (-3 : ℝ) ≤ TINT_DEF_00014_volterraDeriv x ∧ TINT_DEF_00014_volterraDeriv x ≤ 3 :=
    fun x hx => abs_le.mp (hbd_V' x hx)
  -- Parte (3): `ω(V'; x₀) ≥ 2` para todo `x₀ ∈ K`
  have hosc_K : ∀ x₀ ∈ TINT_EXA_00004_svcSet,
      2 ≤ TINT_DEF_00006_pointOsc 0 1 TINT_DEF_00014_volterraDeriv x₀ := by
    intro x₀ hx₀
    unfold TINT_DEF_00006_pointOsc
    refine le_csInf ⟨TINT_DEF_00006_setOsc TINT_DEF_00014_volterraDeriv
        (Set.Icc 0 1 ∩ Set.Ioo (x₀ - 1) (x₀ + 1)), 1, one_pos, rfl⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨n, j, hgap_sub⟩ := TINT_PRO_00019_nowhere_dense.2 x₀ hx₀ δ hδ
    have he := hgap_ends n j
    have hbp := TINT_PRO_00022_block_properties he.1 he.2.1 he.2.2
    obtain ⟨xp, hxp_oo, hxp_val⟩ := hbp.2.2.2.2.2.2.1
    obtain ⟨xn, hxn_oo, hxn_val⟩ := hbp.2.2.2.2.2.2.2
    have hxp_gap : xp ∈ TINT_EXA_00004_svcGap n j :=
      ⟨hxp_oo.1, lt_of_lt_of_le hxp_oo.2 (by linarith [hbp.1.1, hbp.1.2])⟩
    have hxn_gap : xn ∈ TINT_EXA_00004_svcGap n j :=
      ⟨hxn_oo.1, lt_of_lt_of_le hxn_oo.2 (by linarith [hbp.1.1, hbp.1.2])⟩
    have hxp_mem : xp ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (x₀ - δ) (x₀ + δ) :=
      ⟨svcInterval_subset_Icc01 n j (svcGap_subset_interval n j hxp_gap), hgap_sub hxp_gap⟩
    have hxn_mem : xn ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (x₀ - δ) (x₀ + δ) :=
      ⟨svcInterval_subset_Icc01 n j (svcGap_subset_interval n j hxn_gap), hgap_sub hxn_gap⟩
    have hVp : TINT_DEF_00014_volterraDeriv xp = 1 := by
      rw [(volterra_eq_block_on_gap hxp_gap).2, hxp_val]
    have hVn : TINT_DEF_00014_volterraDeriv xn = -1 := by
      rw [(volterra_eq_block_on_gap hxn_gap).2, hxn_val]
    have hba : BddAbove (TINT_DEF_00014_volterraDeriv '' (Set.Icc 0 1 ∩ Set.Ioo (x₀ - δ) (x₀ + δ))) :=
      ⟨3, by rintro _ ⟨t, ht, rfl⟩; exact (hbd_V'_pair t ht.1).2⟩
    have hbb : BddBelow (TINT_DEF_00014_volterraDeriv '' (Set.Icc 0 1 ∩ Set.Ioo (x₀ - δ) (x₀ + δ))) :=
      ⟨-3, by rintro _ ⟨t, ht, rfl⟩; exact (hbd_V'_pair t ht.1).1⟩
    have h1 := le_csSup hba ⟨xp, hxp_mem, rfl⟩
    have h2 := csInf_le hbb ⟨xn, hxn_mem, rfl⟩
    unfold TINT_DEF_00006_setOsc
    linarith
  have hsub_D2 : TINT_EXA_00004_svcSet ⊆ TINT_DEF_00006_oscGeSet 0 1 TINT_DEF_00014_volterraDeriv 2 :=
    fun x hx => ⟨hKsub hx, hosc_K x hx⟩
  have hD2_sub_D : TINT_DEF_00006_oscGeSet 0 1 TINT_DEF_00014_volterraDeriv 2 ⊆
      TINT_DEF_00006_discontSet 0 1 TINT_DEF_00014_volterraDeriv := by
    intro x hx
    refine ⟨hx.1, fun hcont => ?_⟩
    have h0 := (TINT_PRO_00013_continuousWithinAt_iff_pointOsc_zero hbd_V' hx.1).mp hcont
    linarith [hx.2]
  -- Parte (4): `S(V', P) - s(V', P) ≥ 1` para toda partición `P`, luego `V' ∉ ℛ([0, 1])`
  have hgap_darboux : ∀ P : TINT_DEF_00003_Partition 0 1 zero_lt_one,
      1 ≤ TINT_DEF_00004_upperSum TINT_DEF_00014_volterraDeriv P -
        TINT_DEF_00004_lowerSum TINT_DEF_00014_volterraDeriv P := by
    intro P
    let B : Finset (Fin P.n) := Finset.univ.filter
      (fun k => (Set.Ioo (P.leftPt k) (P.rightPt k) ∩ TINT_EXA_00004_svcSet).Nonempty)
    have hosc_ge2 : ∀ k ∈ B,
        2 ≤ TINT_DEF_00004_subSup TINT_DEF_00014_volterraDeriv P k -
          TINT_DEF_00004_subInf TINT_DEF_00014_volterraDeriv P k := by
      intro k hk
      obtain ⟨z, hz_oo, hz_K⟩ := (Finset.mem_filter.mp hk).2
      let ρ : ℝ := min (z - P.leftPt k) (P.rightPt k - z)
      have hρ : 0 < ρ := lt_min (sub_pos.mpr hz_oo.1) (sub_pos.mpr hz_oo.2)
      have hsub : Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (z - ρ) (z + ρ) ⊆ Set.Icc (P.leftPt k) (P.rightPt k) := by
        intro t ht
        have h1 : ρ ≤ z - P.leftPt k := min_le_left _ _
        have h2 : ρ ≤ P.rightPt k - z := min_le_right _ _
        exact ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
      have hne_z : (Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (z - ρ) (z + ρ)).Nonempty :=
        ⟨z, hKsub hz_K, by linarith, by linarith⟩
      have hmono := TINT_PRO_00013_setOsc_mono hbd_V' hne_z hsub (P.subinterval_subset_Icc k)
      have hp_le : TINT_DEF_00006_pointOsc 0 1 TINT_DEF_00014_volterraDeriv z ≤
          TINT_DEF_00006_setOsc TINT_DEF_00014_volterraDeriv
            (Set.Icc 0 1 ∩ Set.Ioo (z - ρ) (z + ρ)) := by
        unfold TINT_DEF_00006_pointOsc
        refine csInf_le ⟨0, ?_⟩ ⟨ρ, hρ, rfl⟩
        rintro _ ⟨r, hr, rfl⟩
        have hba' : BddAbove (TINT_DEF_00014_volterraDeriv '' (Set.Icc 0 1 ∩ Set.Ioo (z - r) (z + r))) :=
          ⟨3, by rintro _ ⟨t, ht, rfl⟩; exact (hbd_V'_pair t ht.1).2⟩
        have hbb' : BddBelow (TINT_DEF_00014_volterraDeriv '' (Set.Icc 0 1 ∩ Set.Ioo (z - r) (z + r))) :=
          ⟨-3, by rintro _ ⟨t, ht, rfl⟩; exact (hbd_V'_pair t ht.1).1⟩
        have h1 := le_csSup hba' ⟨z, ⟨hKsub hz_K, by linarith, by linarith⟩, rfl⟩
        have h2 := csInf_le hbb' ⟨z, ⟨hKsub hz_K, by linarith, by linarith⟩, rfl⟩
        unfold TINT_DEF_00006_setOsc; linarith
      have hge2 := hosc_K z hz_K
      unfold TINT_DEF_00006_setOsc at hmono hp_le
      unfold TINT_DEF_00004_subSup TINT_DEF_00004_subInf
      linarith
    have hdiff_ge_2B : 2 * ∑ k ∈ B, P.width k ≤
        TINT_DEF_00004_upperSum TINT_DEF_00014_volterraDeriv P -
        TINT_DEF_00004_lowerSum TINT_DEF_00014_volterraDeriv P := by
      unfold TINT_DEF_00004_upperSum TINT_DEF_00004_lowerSum
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      calc ∑ k ∈ B, 2 * P.width k
          ≤ ∑ k ∈ B, (TINT_DEF_00004_subSup TINT_DEF_00014_volterraDeriv P k -
              TINT_DEF_00004_subInf TINT_DEF_00014_volterraDeriv P k) * P.width k :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hosc_ge2 k hk) (le_of_lt (P.width_pos k))
        _ ≤ ∑ k : Fin P.n, (TINT_DEF_00004_subSup TINT_DEF_00014_volterraDeriv P k -
              TINT_DEF_00004_subInf TINT_DEF_00014_volterraDeriv P k) * P.width k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => ?_
            have hba : BddAbove (TINT_DEF_00014_volterraDeriv '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
              ⟨3, by rintro _ ⟨t, ht, rfl⟩; exact (hbd_V'_pair t (P.subinterval_subset_Icc k ht)).2⟩
            have hbb : BddBelow (TINT_DEF_00014_volterraDeriv '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
              ⟨-3, by rintro _ ⟨t, ht, rfl⟩; exact (hbd_V'_pair t (P.subinterval_subset_Icc k ht)).1⟩
            have h1 := le_csSup hba ⟨P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
            have h2 := csInf_le hbb ⟨P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
            exact mul_nonneg (by unfold TINT_DEF_00004_subSup TINT_DEF_00004_subInf; linarith)
              (le_of_lt (P.width_pos k))
        _ = ∑ k : Fin P.n, (TINT_DEF_00004_subSup TINT_DEF_00014_volterraDeriv P k * P.width k -
              TINT_DEF_00004_subInf TINT_DEF_00014_volterraDeriv P k * P.width k) :=
            Finset.sum_congr rfl fun k _ => by ring
    -- Probamos `∑ k ∈ B, P.width k ≥ 1/2` cubriendo `K` por `{(x_{k-1}, x_k)}_{k ∈ B}` y entornos de nodos
    have hB_ge_half : (1 / 2 : ℝ) ≤ ∑ k ∈ B, P.width k := by
      by_contra hlt
      push Not at hlt
      set η : ℝ := 1 / 2 - ∑ k ∈ B, P.width k with hη_def
      have hη : 0 < η := sub_pos.mpr hlt
      let eB := B.equivFin
      let M : ℕ := B.card + (P.n + 1)
      let a' : Fin M → ℝ := fun idx =>
        if h : idx.val < B.card then P.leftPt (eB.symm ⟨idx.val, h⟩).val
        else P.pts ⟨idx.val - B.card, by have := idx.isLt; dsimp [M] at this; omega⟩ -
          η / (2 * ((P.n + 1 : ℕ) : ℝ))
      let b' : Fin M → ℝ := fun idx =>
        if h : idx.val < B.card then P.rightPt (eB.symm ⟨idx.val, h⟩).val
        else P.pts ⟨idx.val - B.card, by have := idx.isLt; dsimp [M] at this; omega⟩ +
          η / (2 * ((P.n + 1 : ℕ) : ℝ))
      have hab' : ∀ idx : Fin M, a' idx < b' idx := by
        intro idx; dsimp only [a', b']
        split_ifs with h
        · exact P.leftPt_lt_rightPt _
        · have hpos : (0 : ℝ) < η / (2 * ((P.n + 1 : ℕ) : ℝ)) := by positivity
          linarith
      have hcov' : TINT_EXA_00004_svcSet ⊆ ⋃ idx : Fin M, Set.Ioo (a' idx) (b' idx) := by
        intro x hxK
        obtain ⟨k, hk⟩ := partition_exists_subinterval_mem P (hKsub hxK)
        by_cases hL : x = P.leftPt k
        · let j : Fin (P.n + 1) := k.castSucc
          let idx : Fin M := ⟨B.card + j.val, by dsimp [M]; omega⟩
          refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
          have hnot : ¬ idx.val < B.card := by dsimp [idx]; omega
          dsimp only [a', b']
          rw [dif_neg hnot, dif_neg hnot]
          have hj_eq : (⟨idx.val - B.card, by dsimp [idx, M]; omega⟩ : Fin (P.n + 1)) = j :=
            Fin.ext (by dsimp [idx]; omega)
          rw [hj_eq]
          have hpos : (0 : ℝ) < η / (2 * ((P.n + 1 : ℕ) : ℝ)) := by positivity
          change P.leftPt k - _ < x ∧ x < P.leftPt k + _
          rw [hL]; exact ⟨by linarith, by linarith⟩
        · by_cases hR : x = P.rightPt k
          · let j : Fin (P.n + 1) := k.succ
            let idx : Fin M := ⟨B.card + j.val, by dsimp [M]; omega⟩
            refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
            have hnot : ¬ idx.val < B.card := by dsimp [idx]; omega
            dsimp only [a', b']
            rw [dif_neg hnot, dif_neg hnot]
            have hj_eq : (⟨idx.val - B.card, by dsimp [idx, M]; omega⟩ : Fin (P.n + 1)) = j :=
              Fin.ext (by dsimp [idx]; omega)
            rw [hj_eq]
            have hpos : (0 : ℝ) < η / (2 * ((P.n + 1 : ℕ) : ℝ)) := by positivity
            change P.rightPt k - _ < x ∧ x < P.rightPt k + _
            rw [hR]; exact ⟨by linarith, by linarith⟩
          · have hx_oo : x ∈ Set.Ioo (P.leftPt k) (P.rightPt k) :=
              ⟨lt_of_le_of_ne hk.1 (Ne.symm hL), lt_of_le_of_ne hk.2 hR⟩
            have hkB : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨x, hx_oo, hxK⟩⟩
            let idx : Fin M := ⟨(eB ⟨k, hkB⟩).val, by dsimp [M]; omega⟩
            refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
            have hlt_i : idx.val < B.card := (eB ⟨k, hkB⟩).isLt
            dsimp only [a', b']
            rw [dif_pos hlt_i, dif_pos hlt_i]
            have heq_e : (⟨idx.val, hlt_i⟩ : Fin B.card) = eB ⟨k, hkB⟩ := Fin.ext rfl
            rw [heq_e, Equiv.symm_apply_apply]
            exact hx_oo
      have hgt := TINT_PRO_00019_finite_cover_gt_half a' b' hab' hcov'
      have hsum_eq : ∑ idx : Fin M, (b' idx - a' idx) = ∑ k ∈ B, P.width k + η := by
        rw [Fin.sum_univ_add]
        have hpartL : ∑ i : Fin B.card, (b' (Fin.castAdd (P.n + 1) i) - a' (Fin.castAdd (P.n + 1) i)) =
            ∑ k ∈ B, P.width k := by
          have h1 : ∀ i : Fin B.card,
              b' (Fin.castAdd (P.n + 1) i) - a' (Fin.castAdd (P.n + 1) i) =
              P.width (eB.symm i).val := by
            intro i
            have hlt_i : (Fin.castAdd (P.n + 1) i).val < B.card := i.isLt
            dsimp only [a', b']
            rw [dif_pos hlt_i, dif_pos hlt_i]
            rfl
          simp_rw [h1]
          rw [← Finset.sum_attach B]
          exact Fintype.sum_equiv eB.symm _ _ fun _ => rfl
        have hpartR : ∑ j : Fin (P.n + 1), (b' (Fin.natAdd B.card j) - a' (Fin.natAdd B.card j)) = η := by
          have h1 : ∀ j : Fin (P.n + 1),
              b' (Fin.natAdd B.card j) - a' (Fin.natAdd B.card j) = η / ((P.n + 1 : ℕ) : ℝ) := by
            intro j
            have hnot : ¬ (Fin.natAdd B.card j).val < B.card := by simp
            dsimp only [a', b']
            rw [dif_neg hnot, dif_neg hnot]; ring
          simp_rw [h1]
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          exact mul_div_cancel₀ η (by positivity)
        rw [hpartL, hpartR]
      linarith [hη_def]
    linarith
  have hnot_int : TINT_DEF_00014_volterraDeriv ∉ TINT_NOT_00002_RiemannSet zero_lt_one := by
    intro hint
    obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion zero_lt_one hbd_V'_pair).mp hint 1 one_pos
    linarith [hgap_darboux P]
  exact ⟨hderiv_all, fun x hx => (volterra_zero_on_K hx).2,
    fun _ _ _ hgap => (volterra_eq_block_on_gap hgap).2,
    hbd_V', hosc_K, ⟨hsub_D2, hD2_sub_D⟩, hgap_darboux, hnot_int⟩

/-! ### `TINT-COR-00005` (§4.5.7): Irreductibilidad de la hipótesis `G' ∈ ℛ([a, b])` en TFC II -/

/-- `TINT-COR-00005`: En TFC II (`TINT-THM-00010`), la hipótesis `G' ∈ ℛ([a, b])` no puede
suprimirse ni sustituirse por la acotación de `G'`: la función de Volterra `V` es derivable
en todo `[0, 1]` con `V(0) = V(1) = 0`, `|V'| ≤ 3` y `V' ∉ ℛ([0, 1])`. -/
theorem TINT_COR_00005_ftc2_integrability_essential :
    ∃ (V V' : ℝ → ℝ),
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt V (V' x) (Set.Icc 0 1) x) ∧
      V 0 = 0 ∧ V 1 = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |V' x| ≤ 3) ∧
      V' ∉ TINT_NOT_00002_RiemannSet zero_lt_one := by
  have h0K : (0 : ℝ) ∈ TINT_EXA_00004_svcSet := TINT_PRO_00019_structure.2.2.2.2.1
  have h1K : (1 : ℝ) ∈ TINT_EXA_00004_svcSet := TINT_PRO_00019_structure.2.2.2.2.2.1
  exact ⟨TINT_DEF_00014_volterra, TINT_DEF_00014_volterraDeriv,
    TINT_THM_00021_volterra.1,
    (volterra_zero_on_K h0K).1, (volterra_zero_on_K h1K).1,
    TINT_THM_00021_volterra.2.2.2.1,
    TINT_THM_00021_volterra.2.2.2.2.2.2.2⟩

end TratadoIntegracion.Chapter4.Volterra
