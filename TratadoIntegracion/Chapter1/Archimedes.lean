import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import TratadoIntegracion.Chapter1.PowerSums
import TratadoIntegracion.Chapter1.Exhaustion

/-!
# Capítulo 1 (§§1.4–1.5) — Cuadratura de la parábola, esfera de Arquímedes e indivisibles

Certificación formal de nivel `lean-structural` sobre `ℝ` para los cuatro
resultados de las Secciones 1.4 y 1.5 del *Tratado de integración* (`TINT-C01 v1.0.0`):

- `TINT-PRO-00005` (`Proposición 1.4.1`): razón `1/4` de los triángulos inscritos
  de Arquímedes en el segmento parabólico;
- `TINT-THM-00002` (`Teorema 1.4.2`): cuadratura de la parábola `y = x²` por
  rectángulos equidistantes (Parte 1) y del segmento parabólico por descomposición
  arquimediana `4/3 T` (Parte 2);
- `TINT-PRO-00006` (`Proposición 1.5.1`): volumen de la semiesfera (`[0, R]` y
  `[-R, 0]`), volumen de la esfera `4/3 π R³` y razón `2/3` respecto del cilindro
  circunscrito `2 π R³`;
- `TINT-CEX-00002` (`Contraejemplo 1.5.2`): fracaso de los indivisibles sin
  control del espesor (segmentos `C` y `H`; triángulos `T₁` y `T₂`).
-/

namespace TratadoIntegracion.Chapter1.Archimedes

open Filter Topology Finset
open TratadoIntegracion.Chapter1.PowerSums
open TratadoIntegracion.Chapter1.Exhaustion

/-! ## `TINT-PRO-00005` — Proposición 1.4.1: Razón `1/4` de los triángulos inscritos de Arquímedes -/

/-- Altura vertical del segmento parabólico `g_{a,b}(x) = (b - x)(x - a)`. -/
def TINT_PRO_00005_parabolicHeight (a b x : ℝ) : ℝ :=
  (b - x) * (x - a)

/-- Techo triangular inscrito de Arquímedes `t_{a,b}(x)` sobre `[a, b]`. -/
noncomputable def TINT_PRO_00005_archTriangleRoof (a b x : ℝ) : ℝ :=
  if x ≤ (a + b) / 2 then (b - a) / 2 * (x - a) else (b - a) / 2 * (b - x)

/-- Área elemental `T(a, b) = (1/2)(b - a) · t_{a,b}((a+b)/2)` del triángulo inscrito. -/
noncomputable def TINT_PRO_00005_archTriangleArea (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (b - a) * TINT_PRO_00005_archTriangleRoof a b ((a + b) / 2)

/-- `TINT-PRO-00005` Parte (1) — Fórmula cúbica `T(a, b) = (b - a)³ / 8`. -/
theorem TINT_PRO_00005_triangle_area_formula (a b : ℝ) :
    TINT_PRO_00005_archTriangleRoof a b ((a + b) / 2) = (b - a) ^ 2 / 4 ∧
    TINT_PRO_00005_archTriangleArea a b = (b - a) ^ 3 / 8 := by
  have hroof : TINT_PRO_00005_archTriangleRoof a b ((a + b) / 2) = (b - a) ^ 2 / 4 := by
    unfold TINT_PRO_00005_archTriangleRoof
    rw [if_pos le_rfl]
    ring
  refine ⟨hroof, ?_⟩
  unfold TINT_PRO_00005_archTriangleArea
  rw [hroof]
  ring

/-- `TINT-PRO-00005` Parte (2) — Razón `1/8` en cada subtriángulo y `1/4` en su suma. -/
theorem TINT_PRO_00005_quarter_ratio (a b : ℝ) :
    let m := (a + b) / 2
    TINT_PRO_00005_archTriangleArea a m = (1 / 8 : ℝ) * TINT_PRO_00005_archTriangleArea a b ∧
    TINT_PRO_00005_archTriangleArea m b = (1 / 8 : ℝ) * TINT_PRO_00005_archTriangleArea a b ∧
    TINT_PRO_00005_archTriangleArea a m + TINT_PRO_00005_archTriangleArea m b =
      (1 / 4 : ℝ) * TINT_PRO_00005_archTriangleArea a b := by
  dsimp only
  have h1 := (TINT_PRO_00005_triangle_area_formula a b).2
  have h2 := (TINT_PRO_00005_triangle_area_formula a ((a + b) / 2)).2
  have h3 := (TINT_PRO_00005_triangle_area_formula ((a + b) / 2) b).2
  rw [h1, h2, h3]
  refine ⟨by ring, by ring, by ring⟩

/-- `TINT-PRO-00005` Parte (3) — Identidad puntual del resto `g_{a,b} - t_{a,b}`. -/
theorem TINT_PRO_00005_residual_heights (a b x : ℝ) :
    let m := (a + b) / 2
    (a ≤ x → x ≤ m →
      TINT_PRO_00005_parabolicHeight a b x - TINT_PRO_00005_archTriangleRoof a b x =
        TINT_PRO_00005_parabolicHeight a m x) ∧
    (m ≤ x → x ≤ b →
      TINT_PRO_00005_parabolicHeight a b x - TINT_PRO_00005_archTriangleRoof a b x =
        TINT_PRO_00005_parabolicHeight m b x) := by
  dsimp only
  constructor
  · intro _ hxm
    unfold TINT_PRO_00005_parabolicHeight TINT_PRO_00005_archTriangleRoof
    rw [if_pos hxm]
    ring
  · intro hmx _
    unfold TINT_PRO_00005_parabolicHeight TINT_PRO_00005_archTriangleRoof
    by_cases hle : x ≤ (a + b) / 2
    · have heq : x = (a + b) / 2 := le_antisymm hle hmx
      rw [if_pos hle, heq]
      ring
    · rw [if_neg hle]
      ring

/-! ## `TINT-THM-00002` — Teorema 1.4.2: Cuadratura de la parábola y del segmento parabólico -/

/-- Lema auxiliar: `c / n → 0` para cualquier constante real `c`. -/
private lemma tendsto_const_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 := h1.const_mul c
  simpa [div_eq_mul_inv, mul_one] using h2

/-- Lema auxiliar: el término `k = 0` no altera la suma de cuadrados. -/
private lemma sum_Icc_zero_sq (m : ℕ) :
    (∑ k ∈ Finset.Icc 0 m, ((k : ℝ) ^ 2)) = ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (m + 1)),
        Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih]

/-- `TINT-THM-00002` Parte (1) — Cuadratura de `y = x²` sobre `[0, b]` por rectángulos equidistantes. -/
theorem TINT_THM_00002_quadrature_x_sq
    {b : ℝ} (hb : 0 < b)
    (𝒜 : TINT_DEF_00001_AdmissibleArea 0 b hb (fun x => x ^ 2)) :
    𝒜.area 0 b = b ^ 3 / 3 := by
  let I : ℕ → ℝ := fun n => (b ^ 3 / (n : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 0 (n - 1), ((k : ℝ) ^ 2)
  let C : ℕ → ℝ := fun n => (b ^ 3 / (n : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)
  have hgap_eq : ∀ n : ℕ, 1 ≤ n → C n - I n = b ^ 3 / (n : ℝ) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hzero : (∑ k ∈ Finset.Icc 0 m, ((k : ℝ) ^ 2)) = ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2) :=
      sum_Icc_zero_sq m
    have hsplit : (∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ) ^ 2)) =
        (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2)) + ((m + 1 : ℕ) : ℝ) ^ 2 :=
      Finset.sum_Icc_succ_top (f := fun k : ℕ => (k : ℝ) ^ 2) (Nat.succ_le_succ (Nat.zero_le m))
    have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [C, I]
    rw [hsub, hzero, hsplit]
    field_simp [hpos]
    ring
  have hGap : Tendsto (fun n => C n - I n) atTop (nhds 0) := by
    have hlim := tendsto_const_div_nat (b ^ 3)
    refine hlim.congr' ?_
    exact eventually_atTop.mpr ⟨1, fun n hn => (hgap_eq n hn).symm⟩
  have hA : ∀ n, 1 ≤ n → I n ≤ 𝒜.area 0 b ∧ 𝒜.area 0 b ≤ C n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    let x : ℕ → ℝ := fun k => (k : ℝ) * b / (n : ℝ)
    have hx0 : x 0 = 0 := by simp [x]
    have hxn : x n = b := by
      dsimp only [x]
      field_simp [ne_of_gt hn_pos]
    have hstep : ∀ k, k < n → x k ≤ x (k + 1) := by
      intro k _
      dsimp only [x]
      have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hmul : (k : ℝ) * b ≤ ((k + 1 : ℕ) : ℝ) * b := mul_le_mul_of_nonneg_right hk (le_of_lt hb)
      exact div_le_div_of_nonneg_right hmul (le_of_lt hn_pos)
    have hadd := TINT_PRO_00004_finite_additivity 𝒜 n hn x (by rw [hx0]) (by rw [hxn]) hstep
    rw [hx0, hxn] at hadd
    have hbound_k : ∀ k ∈ Finset.Icc 1 n,
        (x (k - 1)) ^ 2 * (b / (n : ℝ)) ≤ 𝒜.area (x (k - 1)) (x k) ∧
        𝒜.area (x (k - 1)) (x k) ≤ (x k) ^ 2 * (b / (n : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_le : k ≤ n := hk.2
      have hk1_le : k - 1 ≤ k := Nat.sub_le k 1
      have h0_le : 0 ≤ x (k - 1) := by
        dsimp only [x]; positivity
      have hle_xk : x (k - 1) ≤ x k := by
        dsimp only [x]
        have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1_le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast (le_of_lt hb)) (le_of_lt hn_pos)
      have hxk_le : x k ≤ b := by
        dsimp only [x]
        have hcast : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
        rw [div_le_iff₀ hn_pos]
        nlinarith
      have hdiff : x k - x (k - 1) = b / (n : ℝ) := by
        dsimp only [x]
        have hk1 : 1 ≤ k := hk.1
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; norm_num
        rw [hcast]
        ring
      have hA3 := 𝒜.A3_bounds (x (k - 1)) (x k) ((x (k - 1)) ^ 2) ((x k) ^ 2)
        h0_le hle_xk hxk_le (fun t ht1 ht2 => by
          have ht0 : 0 ≤ t := le_trans h0_le ht1
          constructor <;> nlinarith)
      rw [hdiff] at hA3
      exact hA3
    have hsum_lo : (∑ k ∈ Finset.Icc 1 n, (x (k - 1)) ^ 2 * (b / (n : ℝ))) ≤ 𝒜.area 0 b := by
      rw [hadd]
      exact Finset.sum_le_sum (fun k hk => (hbound_k k hk).1)
    have hsum_hi : 𝒜.area 0 b ≤ ∑ k ∈ Finset.Icc 1 n, (x k) ^ 2 * (b / (n : ℝ)) := by
      rw [hadd]
      exact Finset.sum_le_sum (fun k hk => (hbound_k k hk).2)
    have hI_eq : (∑ k ∈ Finset.Icc 1 n, (x (k - 1)) ^ 2 * (b / (n : ℝ))) = I n := by
      dsimp only [I, x]
      have hreindex : (∑ k ∈ Finset.Icc 1 n, (((k - 1 : ℕ) : ℝ) * b / (n : ℝ)) ^ 2 * (b / (n : ℝ))) =
          ∑ j ∈ Finset.Icc 0 (n - 1), ((j : ℝ) * b / (n : ℝ)) ^ 2 * (b / (n : ℝ)) := by
        refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk ⊢
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
          dsimp only at heq
          omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          refine ⟨j + 1, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Icc]
          omega
        · intro k _
          rfl
      rw [hreindex, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hC_eq : (∑ k ∈ Finset.Icc 1 n, (x k) ^ 2 * (b / (n : ℝ))) = C n := by
      dsimp only [C, x]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hI_eq] at hsum_lo
    rw [hC_eq] at hsum_hi
    exact ⟨hsum_lo, hsum_hi⟩
  have hB : ∀ n, 1 ≤ n → I n ≤ b ^ 3 / 3 ∧ b ^ 3 / 3 ≤ C n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hfac : 0 < b ^ 3 / (n : ℝ) ^ 3 := by positivity
    have hcor := TINT_COR_00001_archimedean_squares_bounds n hn
    have h1 := mul_lt_mul_of_pos_left hcor.1 hfac
    have h2 := mul_lt_mul_of_pos_left hcor.2 hfac
    have hmid : (b ^ 3 / (n : ℝ) ^ 3) * ((n : ℝ) ^ 3 / 3) = b ^ 3 / 3 := by
      field_simp [ne_of_gt hn_pos]
    rw [hmid] at h1 h2
    exact ⟨le_of_lt h1, le_of_lt h2⟩
  exact TINT_THM_00001_exhaustion_unique hGap hA hB

/-- Extensión por cero de una función fuera de un intervalo cerrado `[u, v]`. -/
noncomputable def TINT_THM_00002_extZero (u v : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if u ≤ x ∧ x ≤ v then f x else 0

/-- Lema auxiliar local: área exacta de cualquier función que coincide con `c x + d` en `[u, v]`. -/
private lemma area_affine_on_subinterval
    {a b : ℝ} {hab : a < b} {h : ℝ → ℝ}
    (𝒜 : TINT_DEF_00001_AdmissibleArea a b hab h)
    {u v c d : ℝ} (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    (haff : ∀ x, u ≤ x → x ≤ v → h x = c * x + d) :
    𝒜.area u v = (h u + h v) / 2 * (v - u) := by
  let L : ℝ := (c * u + d) * (v - u) + c * (v - u) ^ 2 / 2
  have hL_eq : L = (h u + h v) / 2 * (v - u) := by
    rw [haff u le_rfl (le_of_lt huv), haff v (le_of_lt huv) le_rfl]
    dsimp only [L]
    ring
  rw [← hL_eq]
  let I : ℕ → ℝ := fun n => L - |c| * (v - u) ^ 2 / (2 * (n : ℝ))
  let C : ℕ → ℝ := fun n => L + |c| * (v - u) ^ 2 / (2 * (n : ℝ))
  have hGap : Tendsto (fun n => C n - I n) atTop (nhds 0) := by
    have hlim := tendsto_const_div_nat (|c| * (v - u) ^ 2)
    refine hlim.congr (fun n => ?_)
    dsimp only [C, I]
    ring
  have hL_bounds : ∀ n, 1 ≤ n → I n ≤ L ∧ L ≤ C n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hnonneg : 0 ≤ |c| * (v - u) ^ 2 / (2 * (n : ℝ)) := by positivity
    dsimp only [I, C]
    constructor <;> linarith
  have hA_bounds : ∀ n, 1 ≤ n → I n ≤ 𝒜.area u v ∧ 𝒜.area u v ≤ C n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    let Δ : ℝ := (v - u) / (n : ℝ)
    have hΔ_pos : 0 < Δ := div_pos (by linarith) hn_pos
    let y : ℕ → ℝ := fun k => u + (k : ℝ) * Δ
    have hy0 : y 0 = u := by simp [y]
    have hyn : y n = v := by
      dsimp only [y, Δ]
      field_simp [ne_of_gt hn_pos]
      ring
    have hstep : ∀ k, k < n → y k ≤ y (k + 1) := by
      intro k _
      dsimp only [y]
      push_cast
      nlinarith
    have hadd := TINT_PRO_00004_finite_additivity 𝒜 n hn y (by rw [hy0]; exact hau)
      (by rw [hyn]; exact hvb) hstep
    rw [hy0, hyn] at hadd
    have hsum1 := TINT_PRO_00001_sum_naturals n
    have hsum_prev : (∑ k ∈ Finset.Icc 1 n, ((k - 1 : ℕ) : ℝ)) =
        (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hrewrite : (∑ k ∈ Finset.Icc 1 n, ((k - 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) - 1) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        rw [Nat.cast_sub hk.1]
        norm_num
      rw [hrewrite, Finset.sum_sub_distrib, hsum1]
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      ring
    have hcard : (∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) = (n : ℝ) := by
      simp
    have hsum_right : (∑ k ∈ Finset.Icc 1 n, (c * y k + d) * Δ) =
        L + c * (v - u) ^ 2 / (2 * (n : ℝ)) := by
      have hexp : ∀ k ∈ Finset.Icc 1 n,
          (c * y k + d) * Δ = (c * u + d) * Δ * 1 + (c * Δ ^ 2) * (k : ℝ) := by
        intro k _
        dsimp only [y]
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hcard, hsum1]
      dsimp only [L, Δ]
      field_simp [ne_of_gt hn_pos]
      ring
    have hsum_left : (∑ k ∈ Finset.Icc 1 n, (c * y (k - 1) + d) * Δ) =
        L - c * (v - u) ^ 2 / (2 * (n : ℝ)) := by
      have hexp : ∀ k ∈ Finset.Icc 1 n,
          (c * y (k - 1) + d) * Δ = (c * u + d) * Δ * 1 + (c * Δ ^ 2) * ((k - 1 : ℕ) : ℝ) := by
        intro k _
        dsimp only [y]
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hcard, hsum_prev]
      dsimp only [L, Δ]
      field_simp [ne_of_gt hn_pos]
      ring
    by_cases hc : 0 ≤ c
    · have habs : |c| = c := abs_of_nonneg hc
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          (c * y (k - 1) + d) * Δ ≤ 𝒜.area (y (k - 1)) (y k) ∧
          𝒜.area (y (k - 1)) (y k) ≤ (c * y k + d) * Δ := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have h1 : u ≤ y (k - 1) :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hΔ_pos))
        have h2 : y (k - 1) ≤ y k := by
          dsimp only [y]
          have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          have hmul := mul_le_mul_of_nonneg_right hcast (le_of_lt hΔ_pos)
          linarith
        have h3 : y k ≤ v := by
          dsimp only [y, Δ]
          have hcast : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
          have hmul : (k : ℝ) * ((v - u) / (n : ℝ)) ≤ (n : ℝ) * ((v - u) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcast (le_of_lt hΔ_pos)
          have hcan : (n : ℝ) * ((v - u) / (n : ℝ)) = v - u := by field_simp [ne_of_gt hn_pos]
          linarith
        have hdiff : y k - y (k - 1) = Δ := by
          dsimp only [y]
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk.1]; norm_num
          rw [hcast]
          ring
        have hA3 := 𝒜.A3_bounds (y (k - 1)) (y k) (c * y (k - 1) + d) (c * y k + d)
          (le_trans hau h1) h2 (le_trans h3 hvb) (fun t ht1 ht2 => by
            rw [haff t (le_trans h1 ht1) (le_trans ht2 h3)]
            have hm1 := mul_le_mul_of_nonneg_left ht1 hc
            have hm2 := mul_le_mul_of_nonneg_left ht2 hc
            exact ⟨by linarith, by linarith⟩)
        rw [hdiff] at hA3
        exact hA3
      have hlo := Finset.sum_le_sum (fun k hk => (hterm k hk).1)
      have hhi := Finset.sum_le_sum (fun k hk => (hterm k hk).2)
      rw [← hadd, hsum_left] at hlo
      rw [← hadd, hsum_right] at hhi
      dsimp only [I, C]
      rw [habs]
      exact ⟨hlo, hhi⟩
    · push Not at hc
      have habs : |c| = -c := abs_of_neg hc
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          (c * y k + d) * Δ ≤ 𝒜.area (y (k - 1)) (y k) ∧
          𝒜.area (y (k - 1)) (y k) ≤ (c * y (k - 1) + d) * Δ := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have h1 : u ≤ y (k - 1) :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hΔ_pos))
        have h2 : y (k - 1) ≤ y k := by
          dsimp only [y]
          have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          have hmul := mul_le_mul_of_nonneg_right hcast (le_of_lt hΔ_pos)
          linarith
        have h3 : y k ≤ v := by
          dsimp only [y, Δ]
          have hcast : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
          have hmul : (k : ℝ) * ((v - u) / (n : ℝ)) ≤ (n : ℝ) * ((v - u) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcast (le_of_lt hΔ_pos)
          have hcan : (n : ℝ) * ((v - u) / (n : ℝ)) = v - u := by field_simp [ne_of_gt hn_pos]
          linarith
        have hdiff : y k - y (k - 1) = Δ := by
          dsimp only [y]
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk.1]; norm_num
          rw [hcast]
          ring
        have hA3 := 𝒜.A3_bounds (y (k - 1)) (y k) (c * y k + d) (c * y (k - 1) + d)
          (le_trans hau h1) h2 (le_trans h3 hvb) (fun t ht1 ht2 => by
            rw [haff t (le_trans h1 ht1) (le_trans ht2 h3)]
            have hm1 := mul_le_mul_of_nonpos_left ht2 (le_of_lt hc)
            have hm2 := mul_le_mul_of_nonpos_left ht1 (le_of_lt hc)
            exact ⟨by linarith, by linarith⟩)
        rw [hdiff] at hA3
        exact hA3
      have hlo := Finset.sum_le_sum (fun k hk => (hterm k hk).1)
      have hhi := Finset.sum_le_sum (fun k hk => (hterm k hk).2)
      rw [← hadd, hsum_right] at hlo
      rw [← hadd, hsum_left] at hhi
      dsimp only [I, C]
      rw [habs]
      have hneg : -c * (v - u) ^ 2 / (2 * (n : ℝ)) = -(c * (v - u) ^ 2 / (2 * (n : ℝ))) := by ring
      rw [hneg]
      constructor <;> linarith
  exact TINT_THM_00001_exhaustion_unique hGap hA_bounds hL_bounds

/-- `TINT-THM-00002` Parte (2) — Cuadratura arquimediana del segmento parabólico `4/3 T(a, b)`. -/
theorem TINT_THM_00002_quadrature_parabolic_segment
    {a b : ℝ} {hab : a < b} {F : Set (ℝ → ℝ)}
    (𝒜 : TINT_DEF_00001_AdditiveAreaFamily a b hab F)
    (hF_sub : ∀ f ∈ F, ∀ g ∈ F, (fun x => f x - g x) ∈ F)
    (hF_g : TINT_PRO_00005_parabolicHeight a b ∈ F)
    (hF_t_ext : ∀ u v, a ≤ u → u < v → v ≤ b →
      TINT_THM_00002_extZero u v (TINT_PRO_00005_archTriangleRoof u v) ∈ F)
    (hF_g_ext : ∀ u v, a ≤ u → u < v → v ≤ b →
      TINT_THM_00002_extZero u v (TINT_PRO_00005_parabolicHeight u v) ∈ F) :
    𝒜.area (TINT_PRO_00005_parabolicHeight a b) a b =
      (4 / 3 : ℝ) * TINT_PRO_00005_archTriangleArea a b ∧
    𝒜.area (TINT_PRO_00005_parabolicHeight a b) a b = (b - a) ^ 3 / 6 := by
  let gtilde := fun u v => TINT_THM_00002_extZero u v (TINT_PRO_00005_parabolicHeight u v)
  let ttilde := fun u v => TINT_THM_00002_extZero u v (TINT_PRO_00005_archTriangleRoof u v)
  -- Paso 1: Área del techo triangular extendido ttilde u v sobre [u, v]
  have harea_t : ∀ u v, a ≤ u → u < v → v ≤ b →
      𝒜.area (ttilde u v) u v = TINT_PRO_00005_archTriangleArea u v := by
    intro u v hau huv hvb
    let w := (u + v) / 2
    have huw : u < w := by dsimp only [w]; linarith
    have hwv : w < v := by dsimp only [w]; linarith
    have htf : ttilde u v ∈ F := hF_t_ext u v hau huv hvb
    have hsplit := 𝒜.A2_add (ttilde u v) htf u w v hau (le_of_lt huw) (le_of_lt hwv) hvb
    have hleft := area_affine_on_subinterval (𝒜.toAdmissible htf) hau huw (le_trans (le_of_lt hwv) hvb)
      (c := (v - u) / 2) (d := -((v - u) / 2 * u)) (fun x hux hxw => by
        dsimp only [ttilde, TINT_THM_00002_extZero, TINT_PRO_00005_archTriangleRoof]
        rw [if_pos ⟨hux, le_trans hxw (le_of_lt hwv)⟩, if_pos hxw]
        ring)
    have hright := area_affine_on_subinterval (𝒜.toAdmissible htf) (le_trans hau (le_of_lt huw)) hwv hvb
      (c := -((v - u) / 2)) (d := (v - u) / 2 * v) (fun x hwx hxv => by
        dsimp only [ttilde, TINT_THM_00002_extZero, TINT_PRO_00005_archTriangleRoof]
        rw [if_pos ⟨le_trans (le_of_lt huw) hwx, hxv⟩]
        by_cases hle : x ≤ w
        · have heq : x = w := le_antisymm hle hwx
          rw [if_pos hle, heq]
          dsimp only [w]
          ring
        · rw [if_neg hle]
          ring)
    have htu : ttilde u v u = 0 := by
      dsimp only [ttilde, TINT_THM_00002_extZero, TINT_PRO_00005_archTriangleRoof]
      rw [if_pos ⟨le_rfl, le_of_lt huv⟩, if_pos (le_of_lt huw)]
      ring
    have htv : ttilde u v v = 0 := by
      dsimp only [ttilde, TINT_THM_00002_extZero, TINT_PRO_00005_archTriangleRoof]
      rw [if_pos ⟨le_of_lt huv, le_rfl⟩, if_neg (not_le.mpr hwv)]
      ring
    have htw : ttilde u v w = (v - u) ^ 2 / 4 := by
      dsimp only [ttilde, TINT_THM_00002_extZero]
      rw [if_pos ⟨le_of_lt huw, le_of_lt hwv⟩]
      exact (TINT_PRO_00005_triangle_area_formula u v).1
    have hT := (TINT_PRO_00005_triangle_area_formula u v).2
    dsimp only [TINT_DEF_00001_AdditiveAreaFamily.toAdmissible] at hleft hright
    rw [hsplit, hleft, hright, htu, htv, htw, hT]
    dsimp only [w]
    ring
  -- Paso 2: Recurrencia exacta de Arquímedes usando A4 y localidad (TINT-PRO-00004(4))
  have hrec : ∀ u v, a ≤ u → u < v → v ≤ b →
      let w := (u + v) / 2
      𝒜.area (gtilde u v) u v =
        TINT_PRO_00005_archTriangleArea u v +
        𝒜.area (gtilde u w) u w + 𝒜.area (gtilde w v) w v := by
    intro u v hau huv hvb
    dsimp only
    let w := (u + v) / 2
    have huw : u < w := by dsimp only [w]; linarith
    have hwv : w < v := by dsimp only [w]; linarith
    have hgf : gtilde u v ∈ F := hF_g_ext u v hau huv hvb
    have htf : ttilde u v ∈ F := hF_t_ext u v hau huv hvb
    let r : ℝ → ℝ := fun x => gtilde u v x - ttilde u v x
    have hrf : r ∈ F := hF_sub _ hgf _ htf
    have hsum_eq : (fun x => ttilde u v x + r x) = gtilde u v := by
      funext x; dsimp only [r]; ring
    have hsumf : (fun x => ttilde u v x + r x) ∈ F := by rw [hsum_eq]; exact hgf
    have hA4 := 𝒜.A4_add_fun (ttilde u v) r htf hrf hsumf u v hau (le_of_lt huv) hvb
    rw [hsum_eq] at hA4
    have hr_split := 𝒜.A2_add r hrf u w v hau (le_of_lt huw) (le_of_lt hwv) hvb
    have hgl : gtilde u w ∈ F := hF_g_ext u w hau huw (le_trans (le_of_lt hwv) hvb)
    have hgr : gtilde w v ∈ F := hF_g_ext w v (le_trans hau (le_of_lt huw)) hwv hvb
    have hloc_l : 𝒜.area r u w = 𝒜.area (gtilde u w) u w := by
      refine TINT_PRO_00004_locality 𝒜 hrf hgl (hF_sub _ hrf _ hgl) hau (le_of_lt huw)
        (le_trans (le_of_lt hwv) hvb) (fun x hux hxw => ?_)
      dsimp only [r, gtilde, ttilde, TINT_THM_00002_extZero]
      rw [if_pos ⟨hux, le_trans hxw (le_of_lt hwv)⟩, if_pos ⟨hux, le_trans hxw (le_of_lt hwv)⟩,
          if_pos ⟨hux, hxw⟩]
      exact (TINT_PRO_00005_residual_heights u v x).1 hux hxw
    have hloc_r : 𝒜.area r w v = 𝒜.area (gtilde w v) w v := by
      refine TINT_PRO_00004_locality 𝒜 hrf hgr (hF_sub _ hrf _ hgr) (le_trans hau (le_of_lt huw))
        (le_of_lt hwv) hvb (fun x hwx hxv => ?_)
      dsimp only [r, gtilde, ttilde, TINT_THM_00002_extZero]
      rw [if_pos ⟨le_trans (le_of_lt huw) hwx, hxv⟩, if_pos ⟨le_trans (le_of_lt huw) hwx, hxv⟩,
          if_pos ⟨hwx, hxv⟩]
      exact (TINT_PRO_00005_residual_heights u v x).2 hwx hxv
    rw [hA4, harea_t u v hau huv hvb, hr_split, hloc_l, hloc_r]
    ring
  -- Paso 3: Coincidencia de g_{a,b} con gtilde a b en [a, b] por localidad
  have hgab_eq : 𝒜.area (TINT_PRO_00005_parabolicHeight a b) a b = 𝒜.area (gtilde a b) a b := by
    have hgaf : gtilde a b ∈ F := hF_g_ext a b le_rfl hab le_rfl
    refine TINT_PRO_00004_locality 𝒜 hF_g hgaf (hF_sub _ hF_g _ hgaf) le_rfl (le_of_lt hab) le_rfl
      (fun x hax hxb => ?_)
    dsimp only [gtilde, TINT_THM_00002_extZero]
    rw [if_pos ⟨hax, hxb⟩]
  -- Paso 4: Inducción diádica sobre n ≥ 0
  let z : ℕ → ℕ → ℝ := fun n j => a + (j : ℝ) * ((b - a) / (2 : ℝ) ^ n)
  have hz_step : ∀ n j, j < 2 ^ n →
      a ≤ z n j ∧ z n j < z n (j + 1) ∧ z n (j + 1) ≤ b ∧
      z n (j + 1) - z n j = (b - a) / (2 : ℝ) ^ n := by
    intro n j hj
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdpos : 0 < (b - a) / (2 : ℝ) ^ n := div_pos (by linarith) h2pos
    have hj_le : (j + 1 : ℕ) ≤ 2 ^ n := hj
    have hj_cast : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hj_le
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [z]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    · dsimp only [z]; push_cast; nlinarith
    · dsimp only [z]
      have hmul : ((j + 1 : ℕ) : ℝ) * ((b - a) / (2 : ℝ) ^ n) ≤
          (2 : ℝ) ^ n * ((b - a) / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right hj_cast (le_of_lt hdpos)
      have hcan : (2 : ℝ) ^ n * ((b - a) / (2 : ℝ) ^ n) = b - a := by field_simp [ne_of_gt h2pos]
      linarith
    · dsimp only [z]; push_cast; ring
  have hmid_dyadic : ∀ n j, (z n j + z n (j + 1)) / 2 = z (n + 1) (2 * j + 1) ∧
      z n j = z (n + 1) (2 * j) ∧ z n (j + 1) = z (n + 1) (2 * j + 2) := by
    intro n j
    dsimp only [z]
    refine ⟨?_, ?_, ?_⟩ <;> (push_cast; rw [pow_succ]; ring)
  let R : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range (2 ^ n), 𝒜.area (gtilde (z n j) (z n (j + 1))) (z n j) (z n (j + 1))
  have hind : ∀ n : ℕ,
      𝒜.area (gtilde a b) a b =
        TINT_PRO_00005_archTriangleArea a b * (∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k) + R n := by
    intro n
    induction n with
    | zero =>
      dsimp only [R]
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add,
                 Finset.range_one, Finset.sum_singleton]
      have hz0 : z 0 0 = a := by simp [z]
      have hz1 : z 0 1 = b := by simp [z]
      rw [hz0, hz1]
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, mul_add]
      have hR_split : R n =
          TINT_PRO_00005_archTriangleArea a b * (1 / 4 : ℝ) ^ n + R (n + 1) := by
        dsimp only [R]
        have hstep_term : ∀ j ∈ Finset.range (2 ^ n),
            𝒜.area (gtilde (z n j) (z n (j + 1))) (z n j) (z n (j + 1)) =
              TINT_PRO_00005_archTriangleArea a b / (8 : ℝ) ^ n +
              (𝒜.area (gtilde (z (n + 1) (2 * j)) (z (n + 1) (2 * j + 1)))
                  (z (n + 1) (2 * j)) (z (n + 1) (2 * j + 1)) +
               𝒜.area (gtilde (z (n + 1) (2 * j + 1)) (z (n + 1) (2 * j + 2)))
                  (z (n + 1) (2 * j + 1)) (z (n + 1) (2 * j + 2))) := by
          intro j hj
          rw [Finset.mem_range] at hj
          obtain ⟨h1, h2, h3, hdiff⟩ := hz_step n j hj
          have hr := hrec (z n j) (z n (j + 1)) h1 h2 h3
          obtain ⟨hm, hl, hr'⟩ := hmid_dyadic n j
          have hTsub : TINT_PRO_00005_archTriangleArea (z n j) (z n (j + 1)) =
              TINT_PRO_00005_archTriangleArea a b / (8 : ℝ) ^ n := by
            rw [(TINT_PRO_00005_triangle_area_formula _ _).2,
                (TINT_PRO_00005_triangle_area_formula _ _).2, hdiff]
            have h8 : ((2 : ℝ) ^ n) ^ 3 = (8 : ℝ) ^ n := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [div_pow, h8]
            ring
          rw [hr, hm, ← hl, ← hr', hTsub]
          ring
        rw [Finset.sum_congr rfl hstep_term, Finset.sum_add_distrib]
        have hsum_T : (∑ _j ∈ Finset.range (2 ^ n),
            TINT_PRO_00005_archTriangleArea a b / (8 : ℝ) ^ n) =
            TINT_PRO_00005_archTriangleArea a b * (1 / 4 : ℝ) ^ n := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h4 : (2 : ℝ) ^ n / (8 : ℝ) ^ n = (1 / 4 : ℝ) ^ n := by
            rw [← div_pow]; norm_num
          calc
            (2 : ℝ) ^ n * (TINT_PRO_00005_archTriangleArea a b / (8 : ℝ) ^ n)
                = TINT_PRO_00005_archTriangleArea a b * ((2 : ℝ) ^ n / (8 : ℝ) ^ n) := by ring
            _ = TINT_PRO_00005_archTriangleArea a b * (1 / 4 : ℝ) ^ n := by rw [h4]
        have hsum_even_odd :
            (∑ j ∈ Finset.range (2 ^ n),
              (𝒜.area (gtilde (z (n + 1) (2 * j)) (z (n + 1) (2 * j + 1)))
                  (z (n + 1) (2 * j)) (z (n + 1) (2 * j + 1)) +
               𝒜.area (gtilde (z (n + 1) (2 * j + 1)) (z (n + 1) (2 * j + 2)))
                  (z (n + 1) (2 * j + 1)) (z (n + 1) (2 * j + 2)))) =
            ∑ j ∈ Finset.range (2 ^ (n + 1)),
              𝒜.area (gtilde (z (n + 1) j) (z (n + 1) (j + 1)))
                (z (n + 1) j) (z (n + 1) (j + 1)) := by
          have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          rw [h2pow]
          have hpair : ∀ (M : ℕ) (φ : ℕ → ℝ),
              (∑ j ∈ Finset.range M, (φ (2 * j) + φ (2 * j + 1))) =
                ∑ k ∈ Finset.range (2 * M), φ k := by
            intro M φ
            induction M with
            | zero => simp
            | succ M ihM =>
              have h2M : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
              rw [Finset.sum_range_succ, ihM, h2M, Finset.sum_range_succ, Finset.sum_range_succ]
              ring
          exact hpair (2 ^ n) (fun k =>
            𝒜.area (gtilde (z (n + 1) k) (z (n + 1) (k + 1)))
              (z (n + 1) k) (z (n + 1) (k + 1)))
        rw [hsum_T, hsum_even_odd]
      linarith
  -- Paso 5: Acotación del resto R_n y exhaución
  have hT_pos : 0 < TINT_PRO_00005_archTriangleArea a b := by
    rw [(TINT_PRO_00005_triangle_area_formula a b).2]
    have hba : 0 < b - a := by linarith
    positivity
  have hR_bounds : ∀ n : ℕ, 0 ≤ R n ∧ R n ≤ 2 * TINT_PRO_00005_archTriangleArea a b * (1 / 4 : ℝ) ^ n := by
    intro n
    dsimp only [R]
    have hterm : ∀ j ∈ Finset.range (2 ^ n),
        0 ≤ 𝒜.area (gtilde (z n j) (z n (j + 1))) (z n j) (z n (j + 1)) ∧
        𝒜.area (gtilde (z n j) (z n (j + 1))) (z n j) (z n (j + 1)) ≤
          2 * TINT_PRO_00005_archTriangleArea a b / (8 : ℝ) ^ n := by
      intro j hj
      rw [Finset.mem_range] at hj
      obtain ⟨h1, h2, h3, hdiff⟩ := hz_step n j hj
      have hgf := hF_g_ext (z n j) (z n (j + 1)) h1 h2 h3
      let δ := (b - a) / (2 : ℝ) ^ n
      have hA3 := 𝒜.A3_bounds _ hgf (z n j) (z n (j + 1)) 0 (δ ^ 2 / 4) h1 (le_of_lt h2) h3
        (fun x hx1 hx2 => by
          dsimp only [gtilde, TINT_THM_00002_extZero, TINT_PRO_00005_parabolicHeight]
          rw [if_pos ⟨hx1, hx2⟩]
          have hsum_pq : (z n (j + 1) - x) + (x - z n j) = δ := by linarith
          constructor
          · nlinarith
          · have hsq : 0 ≤ ((z n (j + 1) - x) - (x - z n j)) ^ 2 := sq_nonneg _
            nlinarith)
      rw [zero_mul, hdiff] at hA3
      refine ⟨hA3.1, le_trans hA3.2 ?_⟩
      rw [(TINT_PRO_00005_triangle_area_formula a b).2]
      have h8 : ((2 : ℝ) ^ n) ^ 3 = (8 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      dsimp only [δ]
      have hpow : ((b - a) / (2 : ℝ) ^ n) ^ 2 / 4 * ((b - a) / (2 : ℝ) ^ n) =
          (b - a) ^ 3 / (4 * ((2 : ℝ) ^ n) ^ 3) := by ring
      rw [hpow, h8]
      exact le_of_eq (by ring)
    refine ⟨Finset.sum_nonneg (fun j hj => (hterm j hj).1), ?_⟩
    have hsum_le := Finset.sum_le_sum (fun j hj => (hterm j hj).2)
    refine le_trans hsum_le ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h4 : (2 : ℝ) ^ n / (8 : ℝ) ^ n = (1 / 4 : ℝ) ^ n := by
      rw [← div_pow]; norm_num
    have hcalc : (2 : ℝ) ^ n * (2 * TINT_PRO_00005_archTriangleArea a b / (8 : ℝ) ^ n) =
        2 * TINT_PRO_00005_archTriangleArea a b * ((2 : ℝ) ^ n / (8 : ℝ) ^ n) := by ring
    rw [hcalc, h4]
  let S : ℕ → ℝ := fun n =>
    (4 / 3 : ℝ) * TINT_PRO_00005_archTriangleArea a b * (1 - (1 / 4 : ℝ) ^ n)
  let U : ℕ → ℝ := fun n =>
    S n + 2 * TINT_PRO_00005_archTriangleArea a b * (1 / 4 : ℝ) ^ n
  have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k) =
      (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hGap : Tendsto (fun n => U n - S n) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul := hpow.const_mul (2 * TINT_PRO_00005_archTriangleArea a b)
    simpa [U, S] using hmul
  have hA_bounds : ∀ n, 1 ≤ n →
      S n ≤ 𝒜.area (TINT_PRO_00005_parabolicHeight a b) a b ∧
      𝒜.area (TINT_PRO_00005_parabolicHeight a b) a b ≤ U n := by
    intro n _
    rw [hgab_eq, hind n, hgeom n]
    have hRb := hR_bounds n
    dsimp only [S, U]
    constructor <;> linarith
  have hB_bounds : ∀ n, 1 ≤ n →
      S n ≤ (4 / 3 : ℝ) * TINT_PRO_00005_archTriangleArea a b ∧
      (4 / 3 : ℝ) * TINT_PRO_00005_archTriangleArea a b ≤ U n := by
    intro n _
    have h4pos : 0 < (1 / 4 : ℝ) ^ n := by positivity
    dsimp only [S, U]
    constructor <;> nlinarith
  have hmain := TINT_THM_00001_exhaustion_unique hGap hA_bounds hB_bounds
  refine ⟨hmain, ?_⟩
  rw [hmain, (TINT_PRO_00005_triangle_area_formula a b).2]
  ring

/-! ## `TINT-PRO-00006` — Proposición 1.5.1: Volumen de la semiesfera y de la esfera -/

/-- `TINT-PRO-00006` (Proposición 1.5.1 — Volumen de la semiesfera, de la esfera y razón `2/3`
con el cilindro circunscrito). -/
theorem TINT_PRO_00006_sphere_volume
    {R pi_c : ℝ} (hR : 0 < R) (hpi : 0 < pi_c)
    (𝒜_A : TINT_DEF_00001_AdmissibleArea (-R) R (by linarith) (fun z => pi_c * (R ^ 2 - z ^ 2)))
    (𝒜_C : TINT_DEF_00001_AdmissibleArea (-R) R (by linarith) (fun _ => pi_c * R ^ 2)) :
    𝒜_A.area 0 R = (2 / 3 : ℝ) * pi_c * R ^ 3 ∧
    𝒜_A.area (-R) 0 = (2 / 3 : ℝ) * pi_c * R ^ 3 ∧
    𝒜_A.area (-R) R = (4 / 3 : ℝ) * pi_c * R ^ 3 ∧
    𝒜_C.area (-R) R = 2 * pi_c * R ^ 3 ∧
    𝒜_A.area (-R) R / 𝒜_C.area (-R) R = 2 / 3 := by
  let Vm : ℕ → ℝ := fun n =>
    pi_c * R ^ 3 * (1 - (1 / (n : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2))
  let Vp : ℕ → ℝ := fun n =>
    pi_c * R ^ 3 * (1 - (1 / (n : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 0 (n - 1), ((k : ℝ) ^ 2))
  have hpiR : 0 < pi_c * R ^ 3 := by positivity
  have hgap_eq : ∀ n : ℕ, 1 ≤ n → Vp n - Vm n = pi_c * R ^ 3 / (n : ℝ) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hzero : (∑ k ∈ Finset.Icc 0 m, ((k : ℝ) ^ 2)) = ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2) :=
      sum_Icc_zero_sq m
    have hsplit : (∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ) ^ 2)) =
        (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2)) + ((m + 1 : ℕ) : ℝ) ^ 2 :=
      Finset.sum_Icc_succ_top (f := fun k : ℕ => (k : ℝ) ^ 2) (Nat.succ_le_succ (Nat.zero_le m))
    have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [Vp, Vm]
    rw [hsub, hzero, hsplit]
    field_simp [hpos]
    ring
  have hGap : Tendsto (fun n => Vp n - Vm n) atTop (nhds 0) := by
    refine (tendsto_const_div_nat (pi_c * R ^ 3)).congr' ?_
    exact eventually_atTop.mpr ⟨1, fun n hn => (hgap_eq n hn).symm⟩
  have htarget : ∀ n, 1 ≤ n →
      Vm n ≤ (2 / 3 : ℝ) * pi_c * R ^ 3 ∧ (2 / 3 : ℝ) * pi_c * R ^ 3 ≤ Vp n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hcor := TINT_COR_00001_archimedean_squares_bounds n hn
    have hinv : 0 < 1 / (n : ℝ) ^ 3 := by positivity
    have h1 := mul_lt_mul_of_pos_left hcor.1 hinv
    have h2 := mul_lt_mul_of_pos_left hcor.2 hinv
    have hmid : (1 / (n : ℝ) ^ 3) * ((n : ℝ) ^ 3 / 3) = 1 / 3 := by
      field_simp [ne_of_gt hn_pos]
    rw [hmid] at h1 h2
    dsimp only [Vm, Vp]
    constructor <;> nlinarith
  -- Hemisferio superior [0, R]
  have hupper_bounds : ∀ n, 1 ≤ n → Vm n ≤ 𝒜_A.area 0 R ∧ 𝒜_A.area 0 R ≤ Vp n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    let z : ℕ → ℝ := fun k => (k : ℝ) * R / (n : ℝ)
    have hz0 : z 0 = 0 := by simp [z]
    have hzn : z n = R := by dsimp only [z]; field_simp [ne_of_gt hn_pos]
    have hstep : ∀ k, k < n → z k ≤ z (k + 1) := by
      intro k _
      dsimp only [z]
      push_cast
      have : (k : ℝ) * R ≤ ((k : ℝ) + 1) * R := by nlinarith
      exact div_le_div_of_nonneg_right this (le_of_lt hn_pos)
    have hadd := TINT_PRO_00004_finite_additivity 𝒜_A n hn z (by rw [hz0]; linarith)
      (by rw [hzn]) hstep
    rw [hz0, hzn] at hadd
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        pi_c * (R ^ 2 - (z k) ^ 2) * (R / (n : ℝ)) ≤ 𝒜_A.area (z (k - 1)) (z k) ∧
        𝒜_A.area (z (k - 1)) (z k) ≤ pi_c * (R ^ 2 - (z (k - 1)) ^ 2) * (R / (n : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have h0 : 0 ≤ z (k - 1) := by dsimp only [z]; positivity
      have h1 : z (k - 1) ≤ z k := by
        dsimp only [z]
        have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (le_of_lt hR)) (le_of_lt hn_pos)
      have h2 : z k ≤ R := by
        dsimp only [z]
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
        rw [div_le_iff₀ hn_pos]; nlinarith
      have hdiff : z k - z (k - 1) = R / (n : ℝ) := by
        dsimp only [z]
        rw [Nat.cast_sub hk.1]
        ring
      have hA3 := 𝒜_A.A3_bounds (z (k - 1)) (z k) (pi_c * (R ^ 2 - (z k) ^ 2))
        (pi_c * (R ^ 2 - (z (k - 1)) ^ 2)) (by linarith) h1 h2 (fun t ht1 ht2 => by
          have hsq1 : (z (k - 1)) ^ 2 ≤ t ^ 2 := by nlinarith
          have hsq2 : t ^ 2 ≤ (z k) ^ 2 := by nlinarith
          constructor <;> nlinarith)
      rw [hdiff] at hA3
      exact hA3
    have hlo := Finset.sum_le_sum (fun k hk => (hterm k hk).1)
    have hhi := Finset.sum_le_sum (fun k hk => (hterm k hk).2)
    rw [← hadd] at hlo hhi
    have hcard : (∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) = (n : ℝ) := by simp
    have hlo_eq : (∑ k ∈ Finset.Icc 1 n, pi_c * (R ^ 2 - (z k) ^ 2) * (R / (n : ℝ))) = Vm n := by
      have hexp : ∀ k ∈ Finset.Icc 1 n,
          pi_c * (R ^ 2 - (z k) ^ 2) * (R / (n : ℝ)) =
            (pi_c * R ^ 3 / (n : ℝ)) * 1 - (pi_c * R ^ 3 / (n : ℝ) ^ 3) * (k : ℝ) ^ 2 := by
        intro k _; dsimp only [z]; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcard]
      dsimp only [Vm]
      field_simp [ne_of_gt hn_pos]
    have hhi_eq : (∑ k ∈ Finset.Icc 1 n, pi_c * (R ^ 2 - (z (k - 1)) ^ 2) * (R / (n : ℝ))) = Vp n := by
      have hreindex : (∑ k ∈ Finset.Icc 1 n, pi_c * (R ^ 2 - (z (k - 1)) ^ 2) * (R / (n : ℝ))) =
          ∑ j ∈ Finset.Icc 0 (n - 1), pi_c * (R ^ 2 - (z j) ^ 2) * (R / (n : ℝ)) := by
        refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
          dsimp only at heq; omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          refine ⟨j + 1, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · intro _ _; rfl
      have hexp : ∀ j ∈ Finset.Icc 0 (n - 1),
          pi_c * (R ^ 2 - (z j) ^ 2) * (R / (n : ℝ)) =
            (pi_c * R ^ 3 / (n : ℝ)) * 1 - (pi_c * R ^ 3 / (n : ℝ) ^ 3) * (j : ℝ) ^ 2 := by
        intro j _; dsimp only [z]; ring
      have hcard0 : (∑ _j ∈ Finset.Icc 0 (n - 1), (1 : ℝ)) = (n : ℝ) := by
        simp only [Finset.sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, mul_one]
        have : n - 1 + 1 = n := Nat.sub_add_cancel hn
        rw [this]
      rw [hreindex, Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hcard0]
      dsimp only [Vp]
      field_simp [ne_of_gt hn_pos]
    rw [hlo_eq] at hlo
    rw [hhi_eq] at hhi
    exact ⟨hlo, hhi⟩
  have hupper : 𝒜_A.area 0 R = (2 / 3 : ℝ) * pi_c * R ^ 3 :=
    TINT_THM_00001_exhaustion_unique hGap hupper_bounds htarget
  -- Hemisferio inferior [-R, 0]
  have hlower_bounds : ∀ n, 1 ≤ n → Vm n ≤ 𝒜_A.area (-R) 0 ∧ 𝒜_A.area (-R) 0 ≤ Vp n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    let w : ℕ → ℝ := fun k => -R + (k : ℝ) * R / (n : ℝ)
    have hw0 : w 0 = -R := by simp [w]
    have hwn : w n = 0 := by dsimp only [w]; field_simp [ne_of_gt hn_pos]; ring
    have hstep : ∀ k, k < n → w k ≤ w (k + 1) := by
      intro k _
      dsimp only [w]
      push_cast
      have : (k : ℝ) * R / (n : ℝ) ≤ ((k : ℝ) + 1) * R / (n : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hn_pos)
      linarith
    have hadd := TINT_PRO_00004_finite_additivity 𝒜_A n hn w (by rw [hw0])
      (by rw [hwn]; linarith) hstep
    rw [hw0, hwn] at hadd
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        pi_c * (R ^ 2 - (w (k - 1)) ^ 2) * (R / (n : ℝ)) ≤ 𝒜_A.area (w (k - 1)) (w k) ∧
        𝒜_A.area (w (k - 1)) (w k) ≤ pi_c * (R ^ 2 - (w k) ^ 2) * (R / (n : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have h0 : -R ≤ w (k - 1) := by
        dsimp only [w]
        have : 0 ≤ ((k - 1 : ℕ) : ℝ) * R / (n : ℝ) := by positivity
        linarith
      have h1 : w (k - 1) ≤ w k := by
        dsimp only [w]
        have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hmul : ((k - 1 : ℕ) : ℝ) * R / (n : ℝ) ≤ (k : ℝ) * R / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (le_of_lt hR)) (le_of_lt hn_pos)
        linarith
      have h2 : w k ≤ 0 := by
        dsimp only [w]
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
        have hmul : (k : ℝ) * R / (n : ℝ) ≤ R := by rw [div_le_iff₀ hn_pos]; nlinarith
        linarith
      have hdiff : w k - w (k - 1) = R / (n : ℝ) := by
        dsimp only [w]
        rw [Nat.cast_sub hk.1]
        ring
      have hA3 := 𝒜_A.A3_bounds (w (k - 1)) (w k) (pi_c * (R ^ 2 - (w (k - 1)) ^ 2))
        (pi_c * (R ^ 2 - (w k) ^ 2)) h0 h1 (by linarith) (fun t ht1 ht2 => by
          have hsq1 : (w k) ^ 2 ≤ t ^ 2 := by nlinarith
          have hsq2 : t ^ 2 ≤ (w (k - 1)) ^ 2 := by nlinarith
          constructor <;> nlinarith)
      rw [hdiff] at hA3
      exact hA3
    have hlo := Finset.sum_le_sum (fun k hk => (hterm k hk).1)
    have hhi := Finset.sum_le_sum (fun k hk => (hterm k hk).2)
    rw [← hadd] at hlo hhi
    have hlo_eq : (∑ k ∈ Finset.Icc 1 n, pi_c * (R ^ 2 - (w (k - 1)) ^ 2) * (R / (n : ℝ))) = Vm n := by
      have hreindex : (∑ k ∈ Finset.Icc 1 n, pi_c * (R ^ 2 - (w (k - 1)) ^ 2) * (R / (n : ℝ))) =
          ∑ j ∈ Finset.Icc 1 n, pi_c * (R ^ 2 - ((j : ℝ) * R / (n : ℝ)) ^ 2) * (R / (n : ℝ)) := by
        refine Finset.sum_nbij (fun k => n - k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
          dsimp only at heq; omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          refine ⟨n - j + 1, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk.1]; norm_num
          have hcast2 : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
            push_cast [Nat.cast_sub hk.2]; ring
          dsimp only [w]
          rw [hcast1, hcast2]
          have hsq : (-R + ((k : ℝ) - 1) * R / (n : ℝ)) ^ 2 =
              (((n : ℝ) - (k : ℝ) + 1) * R / (n : ℝ)) ^ 2 := by
            field_simp [ne_of_gt hn_pos]; ring
          rw [hsq]
      have hexp : ∀ j ∈ Finset.Icc 1 n,
          pi_c * (R ^ 2 - ((j : ℝ) * R / (n : ℝ)) ^ 2) * (R / (n : ℝ)) =
            (pi_c * R ^ 3 / (n : ℝ)) * 1 - (pi_c * R ^ 3 / (n : ℝ) ^ 3) * (j : ℝ) ^ 2 := by
        intro j _; ring
      have hcard : (∑ _j ∈ Finset.Icc 1 n, (1 : ℝ)) = (n : ℝ) := by simp
      rw [hreindex, Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hcard]
      dsimp only [Vm]
      field_simp [ne_of_gt hn_pos]
    have hhi_eq : (∑ k ∈ Finset.Icc 1 n, pi_c * (R ^ 2 - (w k) ^ 2) * (R / (n : ℝ))) = Vp n := by
      have hreindex : (∑ k ∈ Finset.Icc 1 n, pi_c * (R ^ 2 - (w k) ^ 2) * (R / (n : ℝ))) =
          ∑ i ∈ Finset.Icc 0 (n - 1), pi_c * (R ^ 2 - ((i : ℝ) * R / (n : ℝ)) ^ 2) * (R / (n : ℝ)) := by
        refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
          dsimp only at heq; omega
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_Icc] at hi
          refine ⟨n - i, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk.2
          dsimp only [w]
          rw [hcast]
          have hsq : (-R + (k : ℝ) * R / (n : ℝ)) ^ 2 = (((n : ℝ) - (k : ℝ)) * R / (n : ℝ)) ^ 2 := by
            field_simp [ne_of_gt hn_pos]; ring
          rw [hsq]
      have hexp : ∀ i ∈ Finset.Icc 0 (n - 1),
          pi_c * (R ^ 2 - ((i : ℝ) * R / (n : ℝ)) ^ 2) * (R / (n : ℝ)) =
            (pi_c * R ^ 3 / (n : ℝ)) * 1 - (pi_c * R ^ 3 / (n : ℝ) ^ 3) * (i : ℝ) ^ 2 := by
        intro i _; ring
      have hcard0 : (∑ _i ∈ Finset.Icc 0 (n - 1), (1 : ℝ)) = (n : ℝ) := by
        simp only [Finset.sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, mul_one]
        have : n - 1 + 1 = n := Nat.sub_add_cancel hn
        rw [this]
      rw [hreindex, Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hcard0]
      dsimp only [Vp]
      field_simp [ne_of_gt hn_pos]
    rw [hlo_eq] at hlo
    rw [hhi_eq] at hhi
    exact ⟨hlo, hhi⟩
  have hlower : 𝒜_A.area (-R) 0 = (2 / 3 : ℝ) * pi_c * R ^ 3 :=
    TINT_THM_00001_exhaustion_unique hGap hlower_bounds htarget
  have htotal : 𝒜_A.area (-R) R = (4 / 3 : ℝ) * pi_c * R ^ 3 := by
    rw [𝒜_A.A2_add (-R) 0 R le_rfl (by linarith) (le_of_lt hR) le_rfl, hlower, hupper]
    ring
  have hcyl : 𝒜_C.area (-R) R = 2 * pi_c * R ^ 3 := by
    have hc := TINT_PRO_00004_const 𝒜_C (c := pi_c * R ^ 2) le_rfl (by linarith) le_rfl
      (fun _ _ _ => rfl)
    rw [hc]
    ring
  refine ⟨hupper, hlower, htotal, hcyl, ?_⟩
  rw [htotal, hcyl]
  have hne : pi_c * R ^ 3 ≠ 0 := ne_of_gt hpiR
  field_simp [hne]
  ring

/-! ## `TINT-CEX-00002` — Contraejemplo 1.5.2: Fracaso de los indivisibles sin control del espesor -/

/-- Longitud euclidiana del segmento entre dos puntos en `ℝ × ℝ`. -/
noncomputable def TINT_CEX_00002_segLength (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2)

/-- `TINT-CEX-00002` (Contraejemplo 1.5.2 — Fracaso de los indivisibles sin control del espesor).
Parte (1): biyección horizontal entre el cateto `C` y la hipotenusa `H` con longitudes
`1 < √2`. Parte (2): igualdad de secciones horizontales y área `1/2` entre el triángulo
rectángulo `T₁` y su imagen cizallada `T₂`, pero perímetros estrictamente distintos
`2 + √2 < 1 + √2 + √5`. -/
theorem TINT_CEX_00002_indivisibles_failure :
    -- (1) Biyección horizontal Φ(0, y) = (y, y) entre C y H con long(C) = 1 < √2 = long(H)
    (let C : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
     let H : Set (ℝ × ℝ) := {p | p.1 = p.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
     let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, p.2)
     let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => (0, p.2)
     (∀ p ∈ C, Φ p ∈ H ∧ (Φ p).2 = p.2 ∧ Ψ (Φ p) = p) ∧
     (∀ q ∈ H, Ψ q ∈ C ∧ (Ψ q).2 = q.2 ∧ Φ (Ψ q) = q) ∧
     TINT_CEX_00002_segLength (0, 0) (0, 1) = 1 ∧
     TINT_CEX_00002_segLength (0, 0) (1, 1) = Real.sqrt 2 ∧
     TINT_CEX_00002_segLength (0, 0) (0, 1) < TINT_CEX_00002_segLength (0, 0) (1, 1)) ∧
    -- (2) Triángulos T₁ y T₂: misma sección horizontal (1 - y) y área 1/2, distinto perímetro
    ((∀ y : ℝ, 0 ≤ y → y ≤ 1 → ((1 - y) - 0 = 1 - y ∧ (1 + y) - 2 * y = 1 - y)) ∧
     (1 / 2 : ℝ) * 1 * 1 = 1 / 2 ∧
     let perim₁ := TINT_CEX_00002_segLength (0, 0) (1, 0) +
                   TINT_CEX_00002_segLength (0, 0) (0, 1) +
                   TINT_CEX_00002_segLength (1, 0) (0, 1)
     let perim₂ := TINT_CEX_00002_segLength (0, 0) (1, 0) +
                   TINT_CEX_00002_segLength (1, 0) (2, 1) +
                   TINT_CEX_00002_segLength (0, 0) (2, 1)
     perim₁ = 2 + Real.sqrt 2 ∧
     perim₂ = 1 + Real.sqrt 2 + Real.sqrt 5 ∧
     perim₁ < perim₂) := by
  have h10 : TINT_CEX_00002_segLength (0, 0) (1, 0) = 1 := by
    unfold TINT_CEX_00002_segLength; norm_num
  have h01 : TINT_CEX_00002_segLength (0, 0) (0, 1) = 1 := by
    unfold TINT_CEX_00002_segLength; norm_num
  have h11 : TINT_CEX_00002_segLength (0, 0) (1, 1) = Real.sqrt 2 := by
    unfold TINT_CEX_00002_segLength; norm_num
  have h10_01 : TINT_CEX_00002_segLength (1, 0) (0, 1) = Real.sqrt 2 := by
    unfold TINT_CEX_00002_segLength; norm_num
  have h10_21 : TINT_CEX_00002_segLength (1, 0) (2, 1) = Real.sqrt 2 := by
    unfold TINT_CEX_00002_segLength; norm_num
  have h00_21 : TINT_CEX_00002_segLength (0, 0) (2, 1) = Real.sqrt 5 := by
    unfold TINT_CEX_00002_segLength; norm_num
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · refine ⟨?_, ?_, h01, h11, ?_⟩
    · rintro ⟨x, y⟩ ⟨hx0, hy0, hy1⟩
      dsimp only at hx0 hy0 hy1
      subst hx0
      exact ⟨⟨rfl, hy0, hy1⟩, rfl, rfl⟩
    · rintro ⟨x, y⟩ ⟨hxy, hy0, hy1⟩
      dsimp only at hxy hy0 hy1
      subst hxy
      exact ⟨⟨rfl, hy0, hy1⟩, rfl, rfl⟩
    · rw [h01, h11]; exact hsqrt2
  · refine ⟨fun y _ _ => ⟨by ring, by ring⟩, by norm_num, ?_, ?_, ?_⟩
    · rw [h10, h01, h10_01]; ring
    · rw [h10, h10_21, h00_21]
    · rw [h10, h01, h10_01, h10_21, h00_21]; linarith

end TratadoIntegracion.Chapter1.Archimedes
