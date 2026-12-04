import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.RiemannEquiv
import TratadoIntegracion.Chapter2.AlgebraProperties
import TratadoIntegracion.Chapter2.Pathologies
import TratadoIntegracion.Chapter2.FTC
import TratadoIntegracion.Chapter3.OscillationMeasureZero
import TratadoIntegracion.Chapter4.SmithVolterraCantor

/-!
# Capítulo 4, Sección 4.4 — Crisis II: Incompletitud cuadrática de `ℛ([a, b])`

Certificación en nivel `lean-structural` de los cinco resultados de §4.4 de `TINT-C04 v1.0.0`
(`choice-use: none` en todos los nodos):

- `TINT-DEF-00012`: Producto interno `⟨f, g⟩`, seminorma `‖f‖₂`, pseudodistancia `d₂`, sucesiones
  de Cauchy y convergencia en `d₂`.
- `TINT-PRO-00020`: Desigualdad de Cauchy–Schwarz, desigualdad de Minkowski, homogeneidad,
  carácter de pseudométrica y no separación (pico puntual y función de Thomae).
- `TINT-LEM-00006`: Densidad de los puntos de continuidad en `ℛ([a, b])` (recursión determinista
  sin elección), anulación en puntos de continuidad y criterio inverso de integral nula.
- `TINT-THM-00020`: Incompletitud cuadrática de `(ℛ([0, 1]), d₂)` en la bola uniformemente acotada
  `0 ≤ h_n ≤ 1` mediante `h_n := 1_{K_n}` (etapas de Smith–Volterra–Cantor).
- `TINT-CEX-00012`: Contraste no acotado en `(ℛ([0, 1]), d₂)` mediante truncamientos `u_n` de `x^{-1/4}`.

Sin importaciones de teoría de la medida ni integrales preconstruidas de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter4.QuadraticIncompleteness

open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.RiemannEquiv
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.Pathologies
open TratadoIntegracion.Chapter2.FTC
open TratadoIntegracion.Chapter3
open TratadoIntegracion.Chapter4.SmithVolterraCantor

/-! ### `TINT-DEF-00012` (§4.4.1): Producto interno, seminorma `‖·‖₂` y pseudodistancia `d₂` -/

/-- Producto interno cuadrático `⟨f, g⟩ := ∫_a^b f(x) g(x) dx` en `ℛ([a, b])`. -/
noncomputable def TINT_DEF_00012_innerProd {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) : ℝ :=
  TINT_NOT_00002_integral hab (fun x => f x * g x)

/-- Seminorma cuadrática `‖f‖₂ := (∫_a^b f(x)² dx)^{1/2}`. -/
noncomputable def TINT_DEF_00012_norm2 {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (TINT_DEF_00012_innerProd hab f f)

/-- Pseudodistancia cuadrática `d₂(f, g) := ‖f - g‖₂`. -/
noncomputable def TINT_DEF_00012_dist2 {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) : ℝ :=
  TINT_DEF_00012_norm2 hab (fun x => f x - g x)

/-- Sucesión de Cauchy en `(ℛ([a, b]), d₂)`. -/
def TINT_DEF_00012_IsCauchyD2 {a b : ℝ} (hab : a < b) (fseq : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, TINT_DEF_00012_dist2 hab (fseq m) (fseq n) < ε

/-- Convergencia en `(ℛ([a, b]), d₂)` hacia `f`. -/
def TINT_DEF_00012_TendstoD2 {a b : ℝ} (hab : a < b) (fseq : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  Filter.Tendsto (fun n => TINT_DEF_00012_dist2 hab (fseq n) f) Filter.atTop (nhds 0)

/-! ### Lemas auxiliares de integración para cuadrados y diferencias -/

private lemma integral_sub_of_mem {a b : ℝ} {hab : a < b} {f g : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) (hg : g ∈ TINT_NOT_00002_RiemannSet hab) :
    (fun x => f x - g x) ∈ TINT_NOT_00002_RiemannSet hab ∧
    TINT_NOT_00002_integral hab (fun x => f x - g x) =
      TINT_NOT_00002_integral hab f - TINT_NOT_00002_integral hab g := by
  have hneg := TINT_PRO_00010_smul hg (-1)
  have hadd := TINT_PRO_00010_add hf hneg.1
  have heq : (fun x => f x - g x) = (fun x => f x + (-1) * g x) := by funext x; ring
  rw [heq]
  exact ⟨hadd.1, by rw [hadd.2, hneg.2]; ring⟩

private lemma innerProd_self_nonneg {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) :
    0 ≤ TINT_DEF_00012_innerProd hab f f := by
  have hsq : (fun x => f x * f x) ∈ TINT_NOT_00002_RiemannSet hab := TINT_PRO_00010_mul hf hf
  have h0 : (fun _ : ℝ => (0 : ℝ)) ∈ TINT_NOT_00002_RiemannSet hab :=
    (TINT_THM_00008_continuous_integrable hab continuousOn_const).1
  have h0v : TINT_NOT_00002_integral hab (fun _ : ℝ => (0 : ℝ)) = 0 := by
    have hb := TINT_PRO_00010_bounds h0 (m := 0) (M := 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    linarith
  have hm := TINT_PRO_00010_mono h0 hsq (fun x _ => mul_self_nonneg (f x))
  unfold TINT_DEF_00012_innerProd
  linarith

private lemma norm2_sq {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) :
    (TINT_DEF_00012_norm2 hab f) ^ 2 = TINT_DEF_00012_innerProd hab f f :=
  Real.sq_sqrt (innerProd_self_nonneg hf)

private lemma norm2_nonneg {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    0 ≤ TINT_DEF_00012_norm2 hab f := Real.sqrt_nonneg _

private lemma dist2_nonneg {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) :
    0 ≤ TINT_DEF_00012_dist2 hab f g := Real.sqrt_nonneg _

private lemma innerProd_symm {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) :
    TINT_DEF_00012_innerProd hab f g = TINT_DEF_00012_innerProd hab g f := by
  unfold TINT_DEF_00012_innerProd
  congr 1; funext x; ring

/-! ### `TINT-PRO-00020` (§4.4.2): Cauchy–Schwarz, Minkowski, pseudométrica y no separación -/

/-- `TINT-PRO-00020` (Parte 1 — Desigualdad de Cauchy–Schwarz):
`|⟨f, g⟩| ≤ ‖f‖₂ · ‖g‖₂` para cualesquiera `f, g ∈ ℛ([a, b])`. -/
theorem TINT_PRO_00020_cauchy_schwarz {a b : ℝ} {hab : a < b} {f g : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) (hg : g ∈ TINT_NOT_00002_RiemannSet hab) :
    |TINT_DEF_00012_innerProd hab f g| ≤ TINT_DEF_00012_norm2 hab f * TINT_DEF_00012_norm2 hab g := by
  have hff_int := TINT_PRO_00010_mul hf hf
  have hfg_int := TINT_PRO_00010_mul hf hg
  have hgg_int := TINT_PRO_00010_mul hg hg
  have hquad : ∀ t : ℝ, 0 ≤ TINT_DEF_00012_innerProd hab f f +
      2 * t * TINT_DEF_00012_innerProd hab f g + t ^ 2 * TINT_DEF_00012_innerProd hab g g := by
    intro t
    have htg := TINT_PRO_00010_smul hg t
    have hsum := TINT_PRO_00010_add hf htg.1
    have hnn := innerProd_self_nonneg hsum.1
    have hexp : (fun x => (f x + t * g x) * (f x + t * g x)) =
        (fun x => f x * f x + (2 * t) * (f x * g x) + t ^ 2 * (g x * g x)) := by
      funext x; ring
    have h2t := TINT_PRO_00010_smul hfg_int (2 * t)
    have ht2 := TINT_PRO_00010_smul hgg_int (t ^ 2)
    have ha1 := TINT_PRO_00010_add hff_int h2t.1
    have ha2 := TINT_PRO_00010_add ha1.1 ht2.1
    unfold TINT_DEF_00012_innerProd at hnn ⊢
    rw [hexp, ha2.2, ha1.2, h2t.2, ht2.2] at hnn
    exact hnn
  set A := TINT_DEF_00012_innerProd hab f f
  set B := TINT_DEF_00012_innerProd hab f g
  set C := TINT_DEF_00012_innerProd hab g g
  have hA_nn : 0 ≤ A := innerProd_self_nonneg hf
  have hC_nn : 0 ≤ C := innerProd_self_nonneg hg
  have hsq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
    · have hB0 : B = 0 := by
        by_contra hBne
        have h := hquad (-(A + 1) / (2 * B))
        rw [← hC0, mul_zero, add_zero] at h
        have hcalc : A + 2 * (-(A + 1) / (2 * B)) * B = -1 := by
          have : (2 : ℝ) * B ≠ 0 := mul_ne_zero two_ne_zero hBne
          field_simp; ring
        linarith
      rw [hB0, ← hC0]; norm_num
    · have h := hquad (-B / C)
      have hCne : C ≠ 0 := ne_of_gt hCpos
      have hcalc : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
        field_simp; ring
      rw [hcalc, le_div_iff₀ hCpos, zero_mul] at h
      linarith
  have hprod_nn : 0 ≤ TINT_DEF_00012_norm2 hab f * TINT_DEF_00012_norm2 hab g :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq_eq : (TINT_DEF_00012_norm2 hab f * TINT_DEF_00012_norm2 hab g) ^ 2 = A * C := by
    rw [mul_pow, norm2_sq hf, norm2_sq hg]
  have habs_sq : |B| ^ 2 ≤ (TINT_DEF_00012_norm2 hab f * TINT_DEF_00012_norm2 hab g) ^ 2 := by
    rw [sq_abs, hsq_eq]; exact hsq
  nlinarith [sq_nonneg (|B| - TINT_DEF_00012_norm2 hab f * TINT_DEF_00012_norm2 hab g), abs_nonneg B]

/-- `TINT-PRO-00020` (Parte 2 — Minkowski, homogeneidad y carácter de pseudométrica):
`‖cf‖₂ = |c|‖f‖₂`, `‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂`, `|‖f‖₂ - ‖g‖₂| ≤ d₂(f, g)` y axiomas de pseudométrica. -/
theorem TINT_PRO_00020_minkowski_pseudometric {a b : ℝ} {hab : a < b} {f g h : ℝ → ℝ} (c : ℝ)
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab)
    (hg : g ∈ TINT_NOT_00002_RiemannSet hab)
    (hh : h ∈ TINT_NOT_00002_RiemannSet hab) :
    TINT_DEF_00012_norm2 hab (fun x => c * f x) = |c| * TINT_DEF_00012_norm2 hab f ∧
    TINT_DEF_00012_norm2 hab (fun x => f x + g x) ≤ TINT_DEF_00012_norm2 hab f + TINT_DEF_00012_norm2 hab g ∧
    |TINT_DEF_00012_norm2 hab f - TINT_DEF_00012_norm2 hab g| ≤ TINT_DEF_00012_dist2 hab f g ∧
    TINT_DEF_00012_dist2 hab f f = 0 ∧
    TINT_DEF_00012_dist2 hab f g = TINT_DEF_00012_dist2 hab g f ∧
    0 ≤ TINT_DEF_00012_dist2 hab f g ∧
    TINT_DEF_00012_dist2 hab f h ≤ TINT_DEF_00012_dist2 hab f g + TINT_DEF_00012_dist2 hab g h := by
  have hhom : ∀ (k : ℝ) (u : ℝ → ℝ), u ∈ TINT_NOT_00002_RiemannSet hab →
      TINT_DEF_00012_norm2 hab (fun x => k * u x) = |k| * TINT_DEF_00012_norm2 hab u := by
    intro k u hu
    have huu := TINT_PRO_00010_mul hu hu
    have hk2 := TINT_PRO_00010_smul huu (k ^ 2)
    have heq : (fun x => (k * u x) * (k * u x)) = (fun x => k ^ 2 * (u x * u x)) := by funext x; ring
    unfold TINT_DEF_00012_norm2 TINT_DEF_00012_innerProd
    rw [heq, hk2.2, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs]
  have hmink : ∀ (u v : ℝ → ℝ),
      u ∈ TINT_NOT_00002_RiemannSet hab → v ∈ TINT_NOT_00002_RiemannSet hab →
      TINT_DEF_00012_norm2 hab (fun x => u x + v x) ≤
        TINT_DEF_00012_norm2 hab u + TINT_DEF_00012_norm2 hab v := by
    intro u v hu hv
    have huv_int := TINT_PRO_00010_add hu hv
    have huu := TINT_PRO_00010_mul hu hu
    have huv := TINT_PRO_00010_mul hu hv
    have hvv := TINT_PRO_00010_mul hv hv
    have h2uv := TINT_PRO_00010_smul huv 2
    have ha1 := TINT_PRO_00010_add huu h2uv.1
    have ha2 := TINT_PRO_00010_add ha1.1 hvv
    have hexp : (fun x => (u x + v x) * (u x + v x)) =
        (fun x => u x * u x + 2 * (u x * v x) + v x * v x) := by funext x; ring
    have hsq_eq : (TINT_DEF_00012_norm2 hab (fun x => u x + v x)) ^ 2 =
        (TINT_DEF_00012_norm2 hab u) ^ 2 + 2 * TINT_DEF_00012_innerProd hab u v +
        (TINT_DEF_00012_norm2 hab v) ^ 2 := by
      rw [norm2_sq huv_int.1, norm2_sq hu, norm2_sq hv]
      unfold TINT_DEF_00012_innerProd
      rw [hexp, ha2.2, ha1.2, h2uv.2]
    have hcs := TINT_PRO_00020_cauchy_schwarz hu hv
    have hB_le : TINT_DEF_00012_innerProd hab u v ≤
        TINT_DEF_00012_norm2 hab u * TINT_DEF_00012_norm2 hab v :=
      le_trans (le_abs_self _) hcs
    have hsq_le : (TINT_DEF_00012_norm2 hab (fun x => u x + v x)) ^ 2 ≤
        (TINT_DEF_00012_norm2 hab u + TINT_DEF_00012_norm2 hab v) ^ 2 := by
      nlinarith
    have h1_nn : 0 ≤ TINT_DEF_00012_norm2 hab (fun x => u x + v x) := Real.sqrt_nonneg _
    have h2_nn : 0 ≤ TINT_DEF_00012_norm2 hab u + TINT_DEF_00012_norm2 hab v :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hsymm : TINT_DEF_00012_dist2 hab f g = TINT_DEF_00012_dist2 hab g f := by
    unfold TINT_DEF_00012_dist2
    have heq : (fun x => g x - f x) = (fun x => (-1 : ℝ) * (f x - g x)) := by funext x; ring
    rw [heq, hhom (-1) _ (integral_sub_of_mem hf hg).1]
    norm_num
  have hrev : |TINT_DEF_00012_norm2 hab f - TINT_DEF_00012_norm2 hab g| ≤
      TINT_DEF_00012_dist2 hab f g := by
    rw [abs_le]
    have h1 : TINT_DEF_00012_norm2 hab f ≤ TINT_DEF_00012_dist2 hab f g + TINT_DEF_00012_norm2 hab g := by
      have heq : f = fun x => (f x - g x) + g x := by funext x; ring
      conv_lhs => rw [heq]
      exact hmink _ _ (integral_sub_of_mem hf hg).1 hg
    have h2 : TINT_DEF_00012_norm2 hab g ≤ TINT_DEF_00012_dist2 hab g f + TINT_DEF_00012_norm2 hab f := by
      have heq : g = fun x => (g x - f x) + f x := by funext x; ring
      conv_lhs => rw [heq]
      exact hmink _ _ (integral_sub_of_mem hg hf).1 hf
    rw [← hsymm] at h2
    exact ⟨by linarith, by linarith⟩
  have hself : TINT_DEF_00012_dist2 hab f f = 0 := by
    unfold TINT_DEF_00012_dist2 TINT_DEF_00012_norm2 TINT_DEF_00012_innerProd
    have h0 : (fun x => (f x - f x) * (f x - f x)) = (fun _ : ℝ => (0 : ℝ)) := by funext x; ring
    rw [h0]
    have h0i := (TINT_THM_00008_continuous_integrable hab (f := fun _ : ℝ => (0 : ℝ)) continuousOn_const).1
    have h0v : TINT_NOT_00002_integral hab (fun _ : ℝ => (0 : ℝ)) = 0 := by
      have hb := TINT_PRO_00010_bounds h0i (m := 0) (M := 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
      linarith
    rw [h0v, Real.sqrt_zero]
  have htri : TINT_DEF_00012_dist2 hab f h ≤
      TINT_DEF_00012_dist2 hab f g + TINT_DEF_00012_dist2 hab g h := by
    unfold TINT_DEF_00012_dist2
    have heq : (fun x => f x - h x) = (fun x => (f x - g x) + (g x - h x)) := by funext x; ring
    rw [heq]
    exact hmink _ _ (integral_sub_of_mem hf hg).1 (integral_sub_of_mem hg hh).1
  exact ⟨hhom c f hf, hmink f g hf hg, hrev, hself, hsymm, Real.sqrt_nonneg _, htri⟩

/-- `TINT-PRO-00020` (Parte 3 — No separación de `d₂`):
tanto el pico puntual `e = 1_{a}` en `[a, b]` como la función de Thomae `T` en `[0, 1]`
son no nulas pero satisfacen `‖·‖₂ = 0`. -/
theorem TINT_PRO_00020_non_separation {a b : ℝ} (hab : a < b) :
    (∃ e : ℝ → ℝ, e ∈ TINT_NOT_00002_RiemannSet hab ∧ e a ≠ 0 ∧ TINT_DEF_00012_norm2 hab e = 0) ∧
    (TINT_EXA_00002_thomae ∈ TINT_NOT_00002_RiemannSet zero_lt_one ∧
      TINT_EXA_00002_thomae 0 ≠ 0 ∧
      TINT_DEF_00012_norm2 zero_lt_one TINT_EXA_00002_thomae = 0) := by
  classical
  constructor
  · let e : ℝ → ℝ := fun x => if x = a then 1 else 0
    have h0i := (TINT_THM_00008_continuous_integrable hab (f := fun _ : ℝ => (0 : ℝ)) continuousOn_const).1
    have h0v : TINT_NOT_00002_integral hab (fun _ : ℝ => (0 : ℝ)) = 0 := by
      have hb := TINT_PRO_00010_bounds h0i (m := 0) (M := 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
      linarith
    have hmod := TINT_PRO_00010_finite_mod h0i {a} (h := e) (fun x _ hx => by
      simp only [Finset.mem_singleton] at hx; simp [e, if_neg hx])
    have he2 : (fun x => e x * e x) = e := by
      funext x; dsimp [e]; split_ifs <;> norm_num
    refine ⟨e, hmod.1, by simp [e], ?_⟩
    unfold TINT_DEF_00012_norm2 TINT_DEF_00012_innerProd
    rw [he2, hmod.2, h0v, Real.sqrt_zero]
  · have hT := TINT_PRO_00012_thomae_properties
    have hT_int : TINT_EXA_00002_thomae ∈ TINT_NOT_00002_RiemannSet zero_lt_one := hT.2.2.2.1
    have hT_val : TINT_NOT_00002_integral zero_lt_one TINT_EXA_00002_thomae = 0 := hT.2.2.2.2
    have hT0 : TINT_EXA_00002_thomae 0 ≠ 0 := by rw [TINT_EXA_00002_thomae_zero]; norm_num
    have hT_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ TINT_EXA_00002_thomae x ∧ TINT_EXA_00002_thomae x ≤ 1 := by
      intro x _
      by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
      · obtain ⟨q, rfl⟩ := hrat
        rw [TINT_EXA_00002_thomae_rat]
        have hpos : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
        exact ⟨by positivity, div_le_one_of_le₀ hpos (by positivity)⟩
      · rw [TINT_EXA_00002_thomae_irr hrat]; exact ⟨le_rfl, by norm_num⟩
    have hsq_int := TINT_PRO_00010_mul hT_int hT_int
    have hle : TINT_DEF_00012_innerProd zero_lt_one TINT_EXA_00002_thomae TINT_EXA_00002_thomae ≤ 0 := by
      unfold TINT_DEF_00012_innerProd
      calc TINT_NOT_00002_integral zero_lt_one (fun x => TINT_EXA_00002_thomae x * TINT_EXA_00002_thomae x)
          ≤ TINT_NOT_00002_integral zero_lt_one TINT_EXA_00002_thomae := by
            refine TINT_PRO_00010_mono hsq_int hT_int fun x hx => ?_
            have hb := hT_bd x hx
            nlinarith
        _ = 0 := hT_val
    have hnn := innerProd_self_nonneg hT_int
    refine ⟨hT_int, hT0, ?_⟩
    unfold TINT_DEF_00012_norm2
    have heq0 : TINT_DEF_00012_innerProd zero_lt_one TINT_EXA_00002_thomae TINT_EXA_00002_thomae = 0 :=
      le_antisymm hle hnn
    rw [heq0, Real.sqrt_zero]

/-! ### `TINT-LEM-00006` (§4.4.3): Densidad de puntos de continuidad y anulación -/

/-- Paso determinista (vía `Nat.find`) de la recursión de intervalos encajados: dado `[u, v] ⊆ [a, b]`
y `h ∈ ℛ([a, b])`, encuentra el tercio central `[u', v'] ⊆ (u, v)` de un subintervalo con oscilación `< 1 / (k + 1)`. -/
private lemma exists_middle_third_small_osc {a b u v : ℝ} {hab : a < b}
    (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) (k : ℕ)
    {h : ℝ → ℝ} (hh : h ∈ TINT_NOT_00002_RiemannSet hab) :
    ∃ u' v' : ℝ, u < u' ∧ u' < v' ∧ v' < v ∧
      TINT_DEF_00006_setOsc h (Set.Icc u' v') < 1 / ((k : ℝ) + 1) := by
  obtain ⟨m, M, hbd⟩ := hh.1
  have hsub_int : h ∈ TINT_NOT_00002_RiemannSet huv :=
    TINT_PRO_00011_subinterval hh hu huv hv
  have hM_abs : ∀ x ∈ Set.Icc a b, |h x| ≤ max |m| |M| := fun x hx => by
    rw [abs_le]
    have h1 := hbd x hx
    exact ⟨by linarith [neg_le_abs m, le_max_left |m| |M|], by linarith [le_abs_self M, le_max_right |m| |M|]⟩
  have hbd_uv : ∀ x ∈ Set.Icc u v, m ≤ h x ∧ h x ≤ M := fun x hx =>
    hbd x ⟨le_trans hu hx.1, le_trans hx.2 hv⟩
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion huv hbd_uv).mp hsub_int
    ((v - u) / ((k : ℝ) + 1)) (by positivity)
  -- Existe algún subintervalo `r : Fin P.n` con `subSup - subInf < 1 / (k + 1)`
  have hex_r : ∃ r : Fin P.n,
      TINT_DEF_00004_subSup h P r - TINT_DEF_00004_subInf h P r < 1 / ((k : ℝ) + 1) := by
    by_contra hall
    push Not at hall
    have hge : (v - u) / ((k : ℝ) + 1) ≤
        TINT_DEF_00004_upperSum h P - TINT_DEF_00004_lowerSum h P := by
      unfold TINT_DEF_00004_upperSum TINT_DEF_00004_lowerSum
      rw [← Finset.sum_sub_distrib]
      calc (v - u) / ((k : ℝ) + 1)
          = (1 / ((k : ℝ) + 1)) * (v - u) := by ring
        _ = (1 / ((k : ℝ) + 1)) * ∑ r : Fin P.n, P.width r := by rw [TINT_LEM_00003_sum_widths P]
        _ = ∑ r : Fin P.n, (1 / ((k : ℝ) + 1)) * P.width r := Finset.mul_sum _ _ _
        _ ≤ ∑ r : Fin P.n, (TINT_DEF_00004_subSup h P r - TINT_DEF_00004_subInf h P r) * P.width r :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hall r) (le_of_lt (P.width_pos r))
        _ = ∑ r : Fin P.n, (TINT_DEF_00004_subSup h P r * P.width r -
              TINT_DEF_00004_subInf h P r * P.width r) :=
            Finset.sum_congr rfl fun r _ => by ring
    linarith
  obtain ⟨r, hr⟩ := hex_r
  let u' : ℝ := P.leftPt r + P.width r / 3
  let v' : ℝ := P.rightPt r - P.width r / 3
  have hw : 0 < P.width r := P.width_pos r
  have huL : u ≤ P.leftPt r := (P.subset_Icc _ (P.pts_mem r.castSucc)).1
  have hvR : P.rightPt r ≤ v := (P.subset_Icc _ (P.pts_mem r.succ)).2
  have hu_lt : u < u' := by dsimp [u']; linarith
  have huv' : u' < v' := by dsimp [u', v', TINT_DEF_00003_Partition.width] at hw ⊢; linarith
  have hv_lt : v' < v := by dsimp [v']; linarith
  have hsub_r : Set.Icc u' v' ⊆ Set.Icc (P.leftPt r) (P.rightPt r) := fun x hx =>
    ⟨by dsimp [u'] at hx; linarith [hx.1], by dsimp [v'] at hx; linarith [hx.2]⟩
  have hosc_le : TINT_DEF_00006_setOsc h (Set.Icc u' v') ≤
      TINT_DEF_00004_subSup h P r - TINT_DEF_00004_subInf h P r :=
    TINT_PRO_00013_setOsc_mono hM_abs ⟨u', le_rfl, le_of_lt huv'⟩ hsub_r
      (fun x hx => ⟨le_trans hu (P.subinterval_subset_Icc r hx).1, le_trans (P.subinterval_subset_Icc r hx).2 hv⟩)
  exact ⟨u', v', hu_lt, huv', hv_lt, lt_of_le_of_lt hosc_le hr⟩

/-- `TINT-LEM-00006` (Parte 1): Toda `h ∈ ℛ([a, b])` posee un punto de continuidad en cada
subintervalo abierto `(u, v) ⊆ [a, b]` (sin usar Lebesgue–Vitali ni `AC_omega`). -/
theorem TINT_LEM_00006_dense_continuity {a b u v : ℝ} {hab : a < b}
    (hu : a ≤ u) (huv : u < v) (hv : v ≤ b)
    {h : ℝ → ℝ} (hh : h ∈ TINT_NOT_00002_RiemannSet hab) :
    ∃ x₀ ∈ Set.Ioo u v, ContinuousWithinAt h (Set.Icc a b) x₀ := by
  classical
  -- Construimos la sucesión encajada `(u_k, v_k)` por recursión sobre `k : ℕ`
  let State := { p : ℝ × ℝ // a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b }
  have step : ∀ (k : ℕ) (s : State),
      { s' : State // s.val.1 < s'.val.1 ∧ s'.val.2 < s.val.2 ∧
        TINT_DEF_00006_setOsc h (Set.Icc s'.val.1 s'.val.2) < 1 / ((k : ℝ) + 1) } := by
    intro k s
    have hex := exists_middle_third_small_osc s.prop.1 s.prop.2.1 s.prop.2.2 k hh
    let u' := Classical.choose hex
    have h1 := Classical.choose_spec hex
    let v' := Classical.choose h1
    have h2 := Classical.choose_spec h1
    exact ⟨⟨(u', v'), le_trans s.prop.1 (le_of_lt h2.1), h2.2.1, le_trans (le_of_lt h2.2.2.1) s.prop.2.2⟩,
      h2.1, h2.2.2.1, h2.2.2.2⟩
  let seq : ℕ → State := Nat.rec ⟨(u, v), hu, huv, hv⟩ (fun k s => (step k s).val)
  have hstep_prop : ∀ k : ℕ,
      (seq k).val.1 < (seq (k + 1)).val.1 ∧
      (seq (k + 1)).val.2 < (seq k).val.2 ∧
      TINT_DEF_00006_setOsc h (Set.Icc (seq (k + 1)).val.1 (seq (k + 1)).val.2) < 1 / ((k : ℝ) + 1) :=
    fun k => (step k (seq k)).prop
  have hu_strict : StrictMono (fun k => (seq k).val.1) :=
    strictMono_nat_of_lt_succ fun k => (hstep_prop k).1
  have hv_strict : StrictAnti (fun k => (seq k).val.2) :=
    strictAnti_nat_of_succ_lt fun k => (hstep_prop k).2.1
  have huv_all : ∀ j k : ℕ, (seq j).val.1 < (seq k).val.2 := by
    intro j k
    rcases le_total j k with hjk | hkj
    · exact lt_of_le_of_lt (hu_strict.monotone hjk) (seq k).prop.2.1
    · exact lt_of_lt_of_le (seq j).prop.2.1 (hv_strict.antitone hkj)
  let x₀ : ℝ := sSup (Set.range (fun k : ℕ => (seq k).val.1))
  have hbdd : BddAbove (Set.range (fun k : ℕ => (seq k).val.1)) :=
    ⟨(seq 0).val.2, by rintro _ ⟨k, rfl⟩; exact le_of_lt (huv_all k 0)⟩
  have hx₀_in : ∀ k : ℕ, (seq k).val.1 < x₀ ∧ x₀ < (seq k).val.2 := by
    intro k
    have h1 : (seq k).val.1 < x₀ :=
      lt_of_lt_of_le (hu_strict (Nat.lt_succ_self k)) (le_csSup hbdd ⟨k + 1, rfl⟩)
    have h2 : x₀ ≤ (seq (k + 1)).val.2 :=
      csSup_le ⟨(seq 0).val.1, 0, rfl⟩ (by rintro _ ⟨j, rfl⟩; exact le_of_lt (huv_all j (k + 1)))
    exact ⟨h1, lt_of_le_of_lt h2 (hv_strict (Nat.lt_succ_self k))⟩
  have hx₀_uv : x₀ ∈ Set.Ioo u v := hx₀_in 0
  have hx₀_ab : x₀ ∈ Set.Icc a b :=
    ⟨le_trans hu (le_of_lt hx₀_uv.1), le_trans (le_of_lt hx₀_uv.2) hv⟩
  refine ⟨x₀, hx₀_uv, ?_⟩
  obtain ⟨m, M, hbd⟩ := hh.1
  have hM_abs : ∀ x ∈ Set.Icc a b, |h x| ≤ max |m| |M| := fun x hx => by
    rw [abs_le]
    have h1 := hbd x hx
    exact ⟨by linarith [neg_le_abs m, le_max_left |m| |M|], by linarith [le_abs_self M, le_max_right |m| |M|]⟩
  rw [TINT_PRO_00013_continuousWithinAt_iff_pointOsc_zero hM_abs hx₀_ab]
  have hnn : 0 ≤ TINT_DEF_00006_pointOsc a b h x₀ := by
    unfold TINT_DEF_00006_pointOsc
    refine le_csInf ⟨TINT_DEF_00006_setOsc h (Set.Icc a b ∩ Set.Ioo (x₀ - 1) (x₀ + 1)), 1, one_pos, rfl⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    have hne : (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)).Nonempty :=
      ⟨x₀, hx₀_ab, by linarith, by linarith⟩
    have hba : BddAbove (h '' (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ))) :=
      ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact (hbd t ht.1).2⟩
    have hbb : BddBelow (h '' (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ))) :=
      ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact (hbd t ht.1).1⟩
    have h1 := le_csSup hba ⟨x₀, hne.choose_spec |> fun _ => ⟨hx₀_ab, by linarith, by linarith⟩, rfl⟩
    have h2 := csInf_le hbb ⟨x₀, ⟨hx₀_ab, by linarith, by linarith⟩, rfl⟩
    unfold TINT_DEF_00006_setOsc; linarith
  have hle_all : ∀ k : ℕ, TINT_DEF_00006_pointOsc a b h x₀ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hmem := hx₀_in (k + 1)
    let δ : ℝ := min (x₀ - (seq (k + 1)).val.1) ((seq (k + 1)).val.2 - x₀)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2)
    have hsub_I : Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ) ⊆
        Set.Icc (seq (k + 1)).val.1 (seq (k + 1)).val.2 := by
      intro t ht
      have h1 : δ ≤ x₀ - (seq (k + 1)).val.1 := min_le_left _ _
      have h2 : δ ≤ (seq (k + 1)).val.2 - x₀ := min_le_right _ _
      exact ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
    have hne_I : (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)).Nonempty :=
      ⟨x₀, hx₀_ab, by linarith, by linarith⟩
    have hosc_le := TINT_PRO_00013_setOsc_mono hM_abs hne_I hsub_I
      (fun t ht => ⟨le_trans (seq (k + 1)).prop.1 ht.1, le_trans ht.2 (seq (k + 1)).prop.2.2⟩)
    have hp_le : TINT_DEF_00006_pointOsc a b h x₀ ≤
        TINT_DEF_00006_setOsc h (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)) := by
      unfold TINT_DEF_00006_pointOsc
      refine csInf_le ⟨0, ?_⟩ ⟨δ, hδ, rfl⟩
      rintro _ ⟨r, hr, rfl⟩
      have hba' : BddAbove (h '' (Set.Icc a b ∩ Set.Ioo (x₀ - r) (x₀ + r))) :=
        ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact (hbd t ht.1).2⟩
      have hbb' : BddBelow (h '' (Set.Icc a b ∩ Set.Ioo (x₀ - r) (x₀ + r))) :=
        ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact (hbd t ht.1).1⟩
      have h1 := le_csSup hba' ⟨x₀, ⟨hx₀_ab, by linarith, by linarith⟩, rfl⟩
      have h2 := csInf_le hbb' ⟨x₀, ⟨hx₀_ab, by linarith, by linarith⟩, rfl⟩
      unfold TINT_DEF_00006_setOsc; linarith
    exact le_trans hp_le (le_trans hosc_le (le_of_lt (hstep_prop k).2.2))
  by_contra hne
  have hpos : 0 < TINT_DEF_00006_pointOsc a b h x₀ := lt_of_le_of_ne hnn (Ne.symm hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / TINT_DEF_00006_pointOsc a b h x₀)
  have hle := hle_all k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlt : 1 / ((k : ℝ) + 1) < TINT_DEF_00006_pointOsc a b h x₀ := by
    rw [div_lt_iff₀ hk1]
    have := (div_lt_iff₀ hpos).mp hk
    nlinarith
  linarith

/-- `TINT-LEM-00006` (Parte 2): Si `h ∈ ℛ([a, b])`, `h ≥ 0` en `[a, b]` y `∫_a^b h = 0`,
entonces `h(x₀) = 0` en todo punto `x₀ ∈ [a, b]` donde `h` es continua. -/
theorem TINT_LEM_00006_zero_at_continuity {a b x₀ : ℝ} {hab : a < b}
    {h : ℝ → ℝ} (hh : h ∈ TINT_NOT_00002_RiemannSet hab)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ h x)
    (hint0 : TINT_NOT_00002_integral hab h = 0)
    (hx₀ : x₀ ∈ Set.Icc a b) (hcont : ContinuousWithinAt h (Set.Icc a b) x₀) :
    h x₀ = 0 := by
  by_contra hne
  have hpos : 0 < h x₀ := lt_of_le_of_ne (hnn x₀ hx₀) (Ne.symm hne)
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hδspec⟩ := hcont (h x₀ / 2) (by linarith)
  -- Subintervalo cerrado no degenerado `[c, d] ⊆ [a, b] ∩ (x₀ - δ, x₀ + δ)`
  have hex_cd : ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧
      ∀ x ∈ Set.Icc c d, h x₀ / 2 ≤ h x := by
    by_cases hlt : x₀ < b
    · let d := min b (x₀ + δ / 2)
      have hcd : x₀ < d := lt_min hlt (by linarith)
      refine ⟨x₀, d, hx₀.1, hcd, min_le_left _ _, fun x hx => ?_⟩
      have hxab : x ∈ Set.Icc a b := ⟨le_trans hx₀.1 hx.1, le_trans hx.2 (min_le_left _ _)⟩
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have : x ≤ x₀ + δ / 2 := le_trans hx.2 (min_le_right _ _)
        exact ⟨by linarith [hx.1], by linarith⟩
      have hd := hδspec hxab hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    · have hxb : x₀ = b := le_antisymm hx₀.2 (not_lt.mp hlt)
      let c := max a (b - δ / 2)
      have hcd : c < b := max_lt hab (by linarith)
      refine ⟨c, b, le_max_left _ _, hcd, le_rfl, fun x hx => ?_⟩
      have hxab : x ∈ Set.Icc a b := ⟨le_trans (le_max_left _ _) hx.1, hx.2⟩
      have hdist : dist x x₀ < δ := by
        rw [hxb, Real.dist_eq, abs_lt]
        have : b - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
        exact ⟨by linarith, by linarith [hx.2]⟩
      have hd := hδspec hxab hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
  obtain ⟨c, d, hac, hcd, hdb, hge⟩ := hex_cd
  have hsub_int := TINT_PRO_00011_subinterval hh hac hcd hdb
  obtain ⟨m, M, hbd⟩ := hh.1
  have hI_cd_pos : (h x₀ / 2) * (d - c) ≤ TINT_NOT_00002_integral hcd h :=
    (TINT_PRO_00010_bounds hsub_int (m := h x₀ / 2) (M := M) (fun x hx =>
      ⟨hge x hx, (hbd x ⟨le_trans hac hx.1, le_trans hx.2 hdb⟩).2⟩)).1
  have hI_cd_le : TINT_NOT_00002_integral hcd h ≤ TINT_NOT_00002_integral hab h := by
    -- Acotamos `∫_c^d h ≤ ∫_a^d h ≤ ∫_a^b h` por aditividad y no negatividad
    have hle_ad : TINT_NOT_00002_integral hcd h ≤
        TINT_NOT_00002_integral (lt_of_le_of_lt hac hcd) h := by
      rcases eq_or_lt_of_le hac with rfl | hac_lt
      · exact le_rfl
      · have hbd_ad : ∀ x ∈ Set.Icc a d, m ≤ h x ∧ h x ≤ M :=
          fun x hx => hbd x ⟨hx.1, le_trans hx.2 hdb⟩
        have hadd := TINT_PRO_00011_interval_additivity hac_lt hcd hbd_ad
        have had_int := TINT_PRO_00011_subinterval hh le_rfl (lt_trans hac_lt hcd) hdb
        have hac_int := (hadd.1.mp had_int).1
        have hnn_ac : 0 ≤ TINT_NOT_00002_integral hac_lt h :=
          (TINT_PRO_00010_bounds hac_int (m := 0) (M := M) (fun x hx =>
            ⟨hnn x ⟨hx.1, le_trans hx.2 (le_trans (le_of_lt hcd) hdb)⟩,
             (hbd x ⟨hx.1, le_trans hx.2 (le_trans (le_of_lt hcd) hdb)⟩).2⟩)).1 |> fun h1 => by
               linarith [show (0 : ℝ) * (c - a) = 0 by ring]
        rw [hadd.2 had_int]; linarith
    rcases eq_or_lt_of_le hdb with rfl | hdb_lt
    · exact hle_ad
    · have had_lt : a < d := lt_of_le_of_lt hac hcd
      have hadd := TINT_PRO_00011_interval_additivity had_lt hdb_lt hbd
      have hdb_int := (hadd.1.mp hh).2
      have hnn_db : 0 ≤ TINT_NOT_00002_integral hdb_lt h :=
        (TINT_PRO_00010_bounds hdb_int (m := 0) (M := M) (fun x hx =>
          ⟨hnn x ⟨le_trans (le_of_lt had_lt) hx.1, hx.2⟩,
           (hbd x ⟨le_trans (le_of_lt had_lt) hx.1, hx.2⟩).2⟩)).1 |> fun h1 => by
             linarith [show (0 : ℝ) * (b - d) = 0 by ring]
      rw [hadd.2 hh]; linarith
  have hpos_prod : 0 < (h x₀ / 2) * (d - c) := mul_pos (by linarith) (sub_pos.mpr hcd)
  linarith

/-- `TINT-LEM-00006` (Parte 3): Si `h ∈ ℛ([a, b])` se anula en todo punto de continuidad en `[a, b]`,
entonces `∫_a^b |h| = 0` y `‖h‖₂ = 0`. -/
theorem TINT_LEM_00006_zero_if_zero_at_continuity {a b : ℝ} {hab : a < b}
    {h : ℝ → ℝ} (hh : h ∈ TINT_NOT_00002_RiemannSet hab)
    (hzero : ∀ x₀ ∈ Set.Icc a b, ContinuousWithinAt h (Set.Icc a b) x₀ → h x₀ = 0) :
    TINT_NOT_00002_integral hab (fun x => |h x|) = 0 ∧ TINT_DEF_00012_norm2 hab h = 0 := by
  have hlow0 : ∀ (g : ℝ → ℝ), (∀ x, 0 ≤ g x) → (∀ x, h x = 0 → g x = 0) →
      g ∈ TINT_NOT_00002_RiemannSet hab → TINT_NOT_00002_integral hab g = 0 := by
    intro g hg_nn hg0 hg_int
    have hlow_sum : ∀ P : TINT_DEF_00003_Partition a b hab, TINT_DEF_00004_lowerSum g P = 0 := by
      intro P
      unfold TINT_DEF_00004_lowerSum
      refine Finset.sum_eq_zero fun k _ => ?_
      have hu : a ≤ P.leftPt k := (P.subset_Icc _ (P.pts_mem k.castSucc)).1
      have hv : P.rightPt k ≤ b := (P.subset_Icc _ (P.pts_mem k.succ)).2
      obtain ⟨c, hc_oo, hc_cont⟩ := TINT_LEM_00006_dense_continuity hu (P.leftPt_lt_rightPt k) hv hh
      have hc_ab : c ∈ Set.Icc a b := ⟨le_trans hu (le_of_lt hc_oo.1), le_trans (le_of_lt hc_oo.2) hv⟩
      have hgc : g c = 0 := hg0 c (hzero c hc_ab hc_cont)
      have h0mem : (0 : ℝ) ∈ g '' Set.Icc (P.leftPt k) (P.rightPt k) :=
        ⟨c, ⟨le_of_lt hc_oo.1, le_of_lt hc_oo.2⟩, hgc⟩
      have hbdd : BddBelow (g '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
        ⟨0, by rintro _ ⟨t, _, rfl⟩; exact hg_nn t⟩
      have hinf0 : TINT_DEF_00004_subInf g P k = 0 :=
        le_antisymm (csInf_le hbdd h0mem) (le_csInf ⟨0, h0mem⟩ fun _ ⟨t, _, ht⟩ => by rw [← ht]; exact hg_nn t)
      rw [hinf0, zero_mul]
    unfold TINT_NOT_00002_integral TINT_DEF_00005_lowerIntegral
    have hrange : Set.range (TINT_DEF_00004_lowerSum (hab := hab) g) = {0} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, rfl⟩; exact hlow_sum P
      · rintro rfl; exact ⟨TINT_LEM_00003_equidistant hab 1 le_rfl, hlow_sum _⟩
    rw [hrange, csSup_singleton]
  have habs_int := (TINT_PRO_00010_abs hh).1
  have hsq_int := TINT_PRO_00010_mul hh hh
  have h1 := hlow0 (fun x => |h x|) (fun x => abs_nonneg _) (fun x hx => by rw [hx, abs_zero]) habs_int
  have h2 := hlow0 (fun x => h x * h x) (fun x => mul_self_nonneg _) (fun x hx => by rw [hx, mul_zero]) hsq_int
  refine ⟨h1, ?_⟩
  unfold TINT_DEF_00012_norm2 TINT_DEF_00012_innerProd
  rw [h2, Real.sqrt_zero]

/-! ### `TINT-THM-00020` (§4.4.4): Incompletitud cuadrática en la bola uniformemente acotada -/

open Classical in
/-- Indicatriz `h_n := 1_{K_n}` de la etapa `n` del conjunto de Smith–Volterra–Cantor. -/
noncomputable def TINT_THM_00020_svcStageIndicator (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ TINT_EXA_00004_svcStage n then 1 else 0

/-- Integral de la indicatriz de cualquier subintervalo cerrado `[c, d] ⊆ [0, 1]` con `c < d`. -/
private lemma indicator_Icc_integrable_and_val {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    let ind : ℝ → ℝ := fun x => if x ∈ Set.Icc c d then 1 else 0
    ind ∈ TINT_NOT_00002_RiemannSet zero_lt_one ∧
    TINT_NOT_00002_integral zero_lt_one ind = d - c := by
  classical
  intro ind
  have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ ind x ∧ ind x ≤ 1 := fun x _ => by
    dsimp [ind]; split_ifs <;> norm_num
  have hconst_int : ∀ (u v r : ℝ) (huv : u < v),
      (fun _ : ℝ => r) ∈ TINT_NOT_00002_RiemannSet huv ∧
      TINT_NOT_00002_integral huv (fun _ : ℝ => r) = r * (v - u) := by
    intro u v r huv
    have hi := (TINT_THM_00008_continuous_integrable huv (f := fun _ : ℝ => r) continuousOn_const).1
    have hb := TINT_PRO_00010_bounds hi (m := r) (M := r) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    exact ⟨hi, le_antisymm hb.2 hb.1⟩
  have hcd_int : ind ∈ TINT_NOT_00002_RiemannSet hcd ∧
      TINT_NOT_00002_integral hcd ind = d - c := by
    have h1 := hconst_int c d 1 hcd
    have hmod := TINT_PRO_00010_finite_mod h1.1 (∅ : Finset ℝ) (h := ind)
      (fun x hx _ => by dsimp [ind]; rw [if_pos hx])
    exact ⟨hmod.1, by rw [hmod.2, h1.2, one_mul]⟩
  -- Primero extendemos `[c, d]` a `[0, d]`
  have h0d : ind ∈ TINT_NOT_00002_RiemannSet (lt_of_le_of_lt hc hcd) ∧
      TINT_NOT_00002_integral (lt_of_le_of_lt hc hcd) ind = d - c := by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · exact hcd_int
    · have h0c : ind ∈ TINT_NOT_00002_RiemannSet hc_pos ∧
          TINT_NOT_00002_integral hc_pos ind = 0 := by
        have h0 := hconst_int 0 c 0 hc_pos
        have hmod := TINT_PRO_00010_finite_mod h0.1 {c} (h := ind) (fun x hx hne => by
          simp only [Finset.mem_singleton] at hne
          dsimp [ind]
          rw [if_neg (fun hm => hne (le_antisymm hx.2 hm.1))])
        exact ⟨hmod.1, by rw [hmod.2, h0.2, zero_mul]⟩
      have hadd := TINT_PRO_00011_interval_additivity hc_pos hcd
        (fun x hx => hbd x ⟨hx.1, le_trans hx.2 hd⟩)
      have hint := hadd.1.mpr ⟨h0c.1, hcd_int.1⟩
      exact ⟨hint, by rw [hadd.2 hint, h0c.2, hcd_int.2, zero_add]⟩
  -- Ahora extendemos `[0, d]` a `[0, 1]`
  rcases eq_or_lt_of_le hd with rfl | hd_lt
  · exact h0d
  · have hd1 : ind ∈ TINT_NOT_00002_RiemannSet hd_lt ∧
        TINT_NOT_00002_integral hd_lt ind = 0 := by
      have h0 := hconst_int d 1 0 hd_lt
      have hmod := TINT_PRO_00010_finite_mod h0.1 {d} (h := ind) (fun x hx hne => by
        simp only [Finset.mem_singleton] at hne
        dsimp [ind]
        rw [if_neg (fun hm => hne (le_antisymm hm.2 hx.1))])
      exact ⟨hmod.1, by rw [hmod.2, h0.2, zero_mul]⟩
    have hadd := TINT_PRO_00011_interval_additivity (lt_of_le_of_lt hc hcd) hd_lt hbd
    have hint := hadd.1.mpr ⟨h0d.1, hd1.1⟩
    exact ⟨hint, by rw [hadd.2 hint, h0d.2, hd1.2, add_zero]⟩

private lemma finset_sum_integrable {ι : Type*} {a b : ℝ} {hab : a < b}
    (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, F i ∈ TINT_NOT_00002_RiemannSet hab) :
    (fun x => ∑ i ∈ s, F i x) ∈ TINT_NOT_00002_RiemannSet hab ∧
    TINT_NOT_00002_integral hab (fun x => ∑ i ∈ s, F i x) =
      ∑ i ∈ s, TINT_NOT_00002_integral hab (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := (TINT_THM_00008_continuous_integrable hab (f := fun _ : ℝ => (0 : ℝ)) continuousOn_const).1
    have h0v : TINT_NOT_00002_integral hab (fun _ : ℝ => (0 : ℝ)) = 0 := by
      have hb := TINT_PRO_00010_bounds h0 (m := 0) (M := 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
      linarith
    exact ⟨h0, h0v⟩
  | @insert j s hj ih =>
    have ih' := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hadd := TINT_PRO_00010_add (hF j (Finset.mem_insert_self j s)) ih'.1
    have heq : (fun x => ∑ i ∈ insert j s, F i x) = fun x => F j x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert hj
    rw [heq, Finset.sum_insert hj]
    exact ⟨hadd.1, by rw [hadd.2, ih'.2]⟩

/-- `TINT-THM-00020`: Las indicatrices `h_n = 1_{K_n}` cumplen `h_n ∈ ℛ([0, 1])`, `0 ≤ h_n ≤ 1`,
`‖h_n‖₂² = ∫_0^1 h_n = 1/2 + 2^{-(n+1)}`, forman una sucesión de Cauchy en `(ℛ([0, 1]), d₂)` y
no existe ninguna `h ∈ ℛ([0, 1])` tal que `d₂(h_n, h) → 0`. -/
theorem TINT_THM_00020_bounded_incompleteness :
    (∀ n : ℕ,
      TINT_THM_00020_svcStageIndicator n ∈ TINT_NOT_00002_RiemannSet zero_lt_one ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ TINT_THM_00020_svcStageIndicator n x ∧
        TINT_THM_00020_svcStageIndicator n x ≤ 1) ∧
      (TINT_DEF_00012_norm2 zero_lt_one (TINT_THM_00020_svcStageIndicator n)) ^ 2 =
        1 / 2 + (1 / 2 : ℝ) ^ (n + 1) ∧
      TINT_NOT_00002_integral zero_lt_one (TINT_THM_00020_svcStageIndicator n) =
        1 / 2 + (1 / 2 : ℝ) ^ (n + 1)) ∧
    TINT_DEF_00012_IsCauchyD2 zero_lt_one TINT_THM_00020_svcStageIndicator ∧
    (∀ h ∈ TINT_NOT_00002_RiemannSet zero_lt_one,
      ¬ TINT_DEF_00012_TendstoD2 zero_lt_one TINT_THM_00020_svcStageIndicator h) := by
  classical
  -- Parte (1): `h_n = ∑_{j : Fin (2^n)} 1_{I_{n, j}}`
  have hpart1 : ∀ n : ℕ,
      TINT_THM_00020_svcStageIndicator n ∈ TINT_NOT_00002_RiemannSet zero_lt_one ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ TINT_THM_00020_svcStageIndicator n x ∧
        TINT_THM_00020_svcStageIndicator n x ≤ 1) ∧
      (TINT_DEF_00012_norm2 zero_lt_one (TINT_THM_00020_svcStageIndicator n)) ^ 2 =
        1 / 2 + (1 / 2 : ℝ) ^ (n + 1) ∧
      TINT_NOT_00002_integral zero_lt_one (TINT_THM_00020_svcStageIndicator n) =
        1 / 2 + (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    let F : Fin (2 ^ n) → ℝ → ℝ := fun j x => if x ∈ TINT_EXA_00004_svcInterval n j then 1 else 0
    have hsum_eq : TINT_THM_00020_svcStageIndicator n = fun x => ∑ j : Fin (2 ^ n), F j x := by
      funext x
      unfold TINT_THM_00020_svcStageIndicator TINT_EXA_00004_svcStage
      by_cases hx : x ∈ ⋃ j : Fin (2 ^ n), TINT_EXA_00004_svcInterval n j
      · rw [if_pos hx]
        obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hx
        rw [Finset.sum_eq_single j₀]
        · dsimp [F]; rw [if_pos hj₀]
        · intro j _ hne
          dsimp [F]
          have hnot : x ∉ TINT_EXA_00004_svcInterval n j :=
            Set.disjoint_left.mp (svcInterval_disjoint n hne.symm) hj₀
          rw [if_neg hnot]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · rw [if_neg hx]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        dsimp [F]
        have hnot : x ∉ TINT_EXA_00004_svcInterval n j := fun hm =>
          hx (Set.mem_iUnion.mpr ⟨j, hm⟩)
        rw [if_neg hnot]
    have hF_each : ∀ j : Fin (2 ^ n),
        F j ∈ TINT_NOT_00002_RiemannSet zero_lt_one ∧
        TINT_NOT_00002_integral zero_lt_one (F j) = TINT_EXA_00004_svcLen n := by
      intro j
      have hsub := svcInterval_subset_Icc01 n j
      have hc : 0 ≤ TINT_EXA_00004_svcLeft n j :=
        (hsub ⟨le_rfl, by linarith [svcLen_pos n]⟩).1
      have hd : TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen n ≤ 1 :=
        (hsub ⟨by linarith [svcLen_pos n], le_rfl⟩).2
      have hcd : TINT_EXA_00004_svcLeft n j < TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen n :=
        by linarith [svcLen_pos n]
      have hres := indicator_Icc_integrable_and_val hc hcd hd
      have hFeq : F j = fun x => if x ∈ Set.Icc (TINT_EXA_00004_svcLeft n j)
          (TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen n) then 1 else 0 := by
        funext x; dsimp [F, TINT_EXA_00004_svcInterval]; split_ifs <;> rfl
      rw [hFeq]
      exact ⟨hres.1, by rw [hres.2]; ring⟩
    have hS := finset_sum_integrable (Finset.univ : Finset (Fin (2 ^ n))) F (fun j _ => (hF_each j).1)
    have hint : TINT_THM_00020_svcStageIndicator n ∈ TINT_NOT_00002_RiemannSet zero_lt_one := by
      rw [hsum_eq]; exact hS.1
    have hval : TINT_NOT_00002_integral zero_lt_one (TINT_THM_00020_svcStageIndicator n) =
        1 / 2 + (1 / 2 : ℝ) ^ (n + 1) := by
      rw [hsum_eq, hS.2]
      calc ∑ j : Fin (2 ^ n), TINT_NOT_00002_integral zero_lt_one (F j)
          = ∑ _j : Fin (2 ^ n), TINT_EXA_00004_svcLen n :=
            Finset.sum_congr rfl fun j _ => (hF_each j).2
        _ = (2 : ℝ) ^ n * TINT_EXA_00004_svcLen n := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = 1 / 2 + (1 / 2 : ℝ) ^ (n + 1) := svcLen_total n
    have hsq_eq : (fun x => TINT_THM_00020_svcStageIndicator n x *
        TINT_THM_00020_svcStageIndicator n x) = TINT_THM_00020_svcStageIndicator n := by
      funext x; unfold TINT_THM_00020_svcStageIndicator; split_ifs <;> norm_num
    have hnorm_sq : (TINT_DEF_00012_norm2 zero_lt_one (TINT_THM_00020_svcStageIndicator n)) ^ 2 =
        1 / 2 + (1 / 2 : ℝ) ^ (n + 1) := by
      rw [norm2_sq hint]; unfold TINT_DEF_00012_innerProd; rw [hsq_eq, hval]
    have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ TINT_THM_00020_svcStageIndicator n x ∧
        TINT_THM_00020_svcStageIndicator n x ≤ 1 := fun x _ => by
      unfold TINT_THM_00020_svcStageIndicator; split_ifs <;> norm_num
    exact ⟨hint, hbd, hnorm_sq, hval⟩
  -- Parte (2): Sucesión de Cauchy en `d₂`
  have hcauchy : TINT_DEF_00012_IsCauchyD2 zero_lt_one TINT_THM_00020_svcStageIndicator := by
    intro ε hε
    have ht0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 (ε ^ 2) (sq_pos_of_pos hε)
    have hdist_le : ∀ {p q : ℕ}, p ≤ q →
        (TINT_DEF_00012_dist2 zero_lt_one (TINT_THM_00020_svcStageIndicator q)
          (TINT_THM_00020_svcStageIndicator p)) ^ 2 =
        (1 / 2 : ℝ) ^ (p + 1) - (1 / 2 : ℝ) ^ (q + 1) := by
      intro p q hpq
      have hsub_int := (integral_sub_of_mem (hpart1 q).1 (hpart1 p).1).1
      rw [TINT_DEF_00012_dist2, norm2_sq hsub_int]
      unfold TINT_DEF_00012_innerProd
      have hsq : (fun x => (TINT_THM_00020_svcStageIndicator q x -
          TINT_THM_00020_svcStageIndicator p x) *
          (TINT_THM_00020_svcStageIndicator q x - TINT_THM_00020_svcStageIndicator p x)) =
          (fun x => TINT_THM_00020_svcStageIndicator p x - TINT_THM_00020_svcStageIndicator q x) := by
        funext x
        unfold TINT_THM_00020_svcStageIndicator
        split_ifs with hq hp hp
        · ring
        · exact absurd (svcStage_antitone hpq hq) hp
        · ring
        · ring
      rw [hsq, (integral_sub_of_mem (hpart1 p).1 (hpart1 q).1).2,
        (hpart1 p).2.2.2, (hpart1 q).2.2.2]
      ring
    refine ⟨N, fun m hm n hn => ?_⟩
    have hpow_lt : ∀ k : ℕ, N ≤ k → (1 / 2 : ℝ) ^ (k + 1) < ε ^ 2 := by
      intro k hk
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
      have h2 : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k := by
        rw [pow_succ]; nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]
      linarith
    rcases le_total n m with hnm | hmn
    · have hd2 := hdist_le hnm
      have hlt : (TINT_DEF_00012_dist2 zero_lt_one (TINT_THM_00020_svcStageIndicator m)
          (TINT_THM_00020_svcStageIndicator n)) ^ 2 < ε ^ 2 := by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
        linarith [hpow_lt n hn]
      have hnn : 0 ≤ TINT_DEF_00012_dist2 zero_lt_one (TINT_THM_00020_svcStageIndicator m)
          (TINT_THM_00020_svcStageIndicator n) := Real.sqrt_nonneg _
      nlinarith
    · have hsym := (TINT_PRO_00020_minkowski_pseudometric (1 : ℝ) (hpart1 m).1 (hpart1 n).1 (hpart1 n).1).2.2.2.2.1
      rw [hsym]
      have hd2 := hdist_le hmn
      have hlt : (TINT_DEF_00012_dist2 zero_lt_one (TINT_THM_00020_svcStageIndicator n)
          (TINT_THM_00020_svcStageIndicator m)) ^ 2 < ε ^ 2 := by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
        linarith [hpow_lt m hm]
      have hnn : 0 ≤ TINT_DEF_00012_dist2 zero_lt_one (TINT_THM_00020_svcStageIndicator n)
          (TINT_THM_00020_svcStageIndicator m) := Real.sqrt_nonneg _
      nlinarith
  -- Parte (3): Inexistencia de límite en `ℛ([0, 1])`
  refine ⟨hpart1, hcauchy, fun h hh htend => ?_⟩
  have hsq_h_int := TINT_PRO_00010_mul hh hh
  obtain ⟨m_h, M_h, hbd_h⟩ := hsq_h_int.1
  -- Paso 3a: sobre la clausura `[u, v]` de todo hueco `J_{n₀+1, j}`, `∫_u^v h² = 0`
  have hgap_zero : ∀ (n₀ : ℕ) (j : Fin (2 ^ n₀)),
      TINT_NOT_00002_integral (svcGap_lt n₀ j) (fun x => h x * h x) = 0 := by
    intro n₀ j
    set u := TINT_EXA_00004_svcGapLeft n₀ j
    set v := TINT_EXA_00004_svcGapRight n₀ j
    have huv : u < v := svcGap_lt n₀ j
    have hsub01 := svcInterval_subset_Icc01 n₀ j
    have hrec := svcLen_recurrence n₀
    have hu0 : 0 ≤ u := by
      have := (hsub01 ⟨le_rfl, by linarith [svcLen_pos n₀]⟩).1
      dsimp only [u, TINT_EXA_00004_svcGapLeft]; linarith [svcLen_pos (n₀ + 1)]
    have hv1 : v ≤ 1 := by
      have := (hsub01 ⟨by linarith [svcLen_pos n₀], le_rfl⟩).2
      dsimp only [v, TINT_EXA_00004_svcGapRight]; linarith [svcLen_pos (n₀ + 1)]
    have hsub_int := TINT_PRO_00011_subinterval hsq_h_int hu0 huv hv1
    have hnn : 0 ≤ TINT_NOT_00002_integral huv (fun x => h x * h x) := by
      have h0i := (TINT_THM_00008_continuous_integrable huv (f := fun _ : ℝ => (0 : ℝ)) continuousOn_const).1
      have h0v : TINT_NOT_00002_integral huv (fun _ : ℝ => (0 : ℝ)) = 0 := by
        have hb := TINT_PRO_00010_bounds h0i (m := 0) (M := 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
        linarith
      linarith [TINT_PRO_00010_mono h0i hsub_int (fun x _ => mul_self_nonneg (h x))]
    by_contra hne
    have hpos : 0 < TINT_NOT_00002_integral huv (fun x => h x * h x) := lt_of_le_of_ne hnn (Ne.symm hne)
    rw [TINT_DEF_00012_TendstoD2, Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (Real.sqrt (TINT_NOT_00002_integral huv (fun x => h x * h x))) (Real.sqrt_pos.mpr hpos)
    let n := max N (n₀ + 1)
    have hnN : N ≤ n := le_max_left _ _
    have hnn0 : n₀ + 1 ≤ n := le_max_right _ _
    have hdist_lt : TINT_DEF_00012_dist2 zero_lt_one (TINT_THM_00020_svcStageIndicator n) h <
        Real.sqrt (TINT_NOT_00002_integral huv (fun x => h x * h x)) := by
      have := hN n hnN
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (dist2_nonneg _ _ _)] at this
    -- En `(u, v)`, `h_n = 0`, luego `(h_n - h)² = h²` fuera de `{u, v}`
    have hdiff_int := (integral_sub_of_mem (hpart1 n).1 hh).1
    have hdiff2_int := TINT_PRO_00010_mul hdiff_int hdiff_int
    have hdiff2_uv := TINT_PRO_00011_subinterval hdiff2_int hu0 huv hv1
    have heq_uv : TINT_NOT_00002_integral huv (fun x => h x * h x) =
        TINT_NOT_00002_integral huv (fun x => (TINT_THM_00020_svcStageIndicator n x - h x) *
          (TINT_THM_00020_svcStageIndicator n x - h x)) := by
      have hmod := TINT_PRO_00010_finite_mod hsub_int {u, v}
        (h := fun x => (TINT_THM_00020_svcStageIndicator n x - h x) *
          (TINT_THM_00020_svcStageIndicator n x - h x))
        (fun x hx hnot => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hx_oo : x ∈ TINT_EXA_00004_svcGap n₀ j :=
            ⟨lt_of_le_of_ne hx.1 (Ne.symm hnot.1), lt_of_le_of_ne hx.2 hnot.2⟩
          have hx_notKn : x ∉ TINT_EXA_00004_svcStage n := by
            intro hm
            have hm1 := svcStage_antitone hnn0 hm
            rw [svcStage_succ_eq_diff] at hm1
            exact hm1.2 (Set.mem_iUnion.mpr ⟨j, hx_oo⟩)
          simp only [TINT_THM_00020_svcStageIndicator, if_neg hx_notKn]; ring)
      exact hmod.2.symm
    -- Y `∫_u^v (h_n - h)² ≤ ∫_0^1 (h_n - h)² = d₂(h_n, h)²`
    have hle_01 : TINT_NOT_00002_integral huv
        (fun x => (TINT_THM_00020_svcStageIndicator n x - h x) *
          (TINT_THM_00020_svcStageIndicator n x - h x)) ≤
        (TINT_DEF_00012_dist2 zero_lt_one (TINT_THM_00020_svcStageIndicator n) h) ^ 2 := by
      rw [TINT_DEF_00012_dist2, norm2_sq hdiff_int]
      unfold TINT_DEF_00012_innerProd
      obtain ⟨m1, M1, hbd1⟩ := hdiff2_int.1
      have hnn_int : ∀ {p q : ℝ} (hpq : p < q) (hp0 : 0 ≤ p) (hq1 : q ≤ 1),
          0 ≤ TINT_NOT_00002_integral hpq (fun x => (TINT_THM_00020_svcStageIndicator n x - h x) *
            (TINT_THM_00020_svcStageIndicator n x - h x)) := by
        intro p q hpq hp0 hq1
        have hi := TINT_PRO_00011_subinterval hdiff2_int hp0 hpq hq1
        have h0i := (TINT_THM_00008_continuous_integrable hpq (f := fun _ : ℝ => (0 : ℝ)) continuousOn_const).1
        have h0v : TINT_NOT_00002_integral hpq (fun _ : ℝ => (0 : ℝ)) = 0 := by
          have hb := TINT_PRO_00010_bounds h0i (m := 0) (M := 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
          linarith
        linarith [TINT_PRO_00010_mono h0i hi (fun x _ => mul_self_nonneg _)]
      have hle_0v : TINT_NOT_00002_integral huv (fun x => (TINT_THM_00020_svcStageIndicator n x - h x) *
          (TINT_THM_00020_svcStageIndicator n x - h x)) ≤
          TINT_NOT_00002_integral (lt_of_le_of_lt hu0 huv)
            (fun x => (TINT_THM_00020_svcStageIndicator n x - h x) *
              (TINT_THM_00020_svcStageIndicator n x - h x)) := by
        rcases eq_or_lt_of_le hu0 with h0u | hu_pos
        · have hcast : ∀ (u' : ℝ) (hu' : u' < v) (he : (0 : ℝ) = u'),
              TINT_NOT_00002_integral hu' (fun x => (TINT_THM_00020_svcStageIndicator n x - h x) *
                (TINT_THM_00020_svcStageIndicator n x - h x)) ≤
              TINT_NOT_00002_integral (lt_of_le_of_lt hu0 huv)
                (fun x => (TINT_THM_00020_svcStageIndicator n x - h x) *
                  (TINT_THM_00020_svcStageIndicator n x - h x)) := by
            intro u' hu' he; subst he; exact le_rfl
          exact hcast u huv h0u
        · have hadd := TINT_PRO_00011_interval_additivity hu_pos huv
            (fun x hx => hbd1 x ⟨hx.1, le_trans hx.2 hv1⟩)
          have h0v_int := TINT_PRO_00011_subinterval hdiff2_int le_rfl (lt_trans hu_pos huv) hv1
          rw [hadd.2 h0v_int]
          linarith [hnn_int hu_pos le_rfl (le_trans (le_of_lt huv) hv1)]
      rcases eq_or_lt_of_le hv1 with hv_eq | hv_lt
      · have hcast : ∀ (v' : ℝ) (hv' : 0 < v') (he : v' = 1),
            TINT_NOT_00002_integral hv' (fun x => (TINT_THM_00020_svcStageIndicator n x - h x) *
              (TINT_THM_00020_svcStageIndicator n x - h x)) =
            TINT_NOT_00002_integral zero_lt_one (fun x => (TINT_THM_00020_svcStageIndicator n x - h x) *
              (TINT_THM_00020_svcStageIndicator n x - h x)) := by
          intro v' hv' he; subst he; rfl
        rw [← hcast v (lt_of_le_of_lt hu0 huv) hv_eq]
        exact hle_0v
      · have hadd := TINT_PRO_00011_interval_additivity (lt_of_le_of_lt hu0 huv) hv_lt hbd1
        rw [hadd.2 hdiff2_int]
        linarith [hnn_int hv_lt (le_of_lt (lt_of_le_of_lt hu0 huv)) le_rfl]
    have hsq_lt : (TINT_DEF_00012_dist2 zero_lt_one (TINT_THM_00020_svcStageIndicator n) h) ^ 2 <
        TINT_NOT_00002_integral huv (fun x => h x * h x) := by
      have hnn_d : 0 ≤ TINT_DEF_00012_dist2 zero_lt_one (TINT_THM_00020_svcStageIndicator n) h :=
        Real.sqrt_nonneg _
      have hsq_r : (Real.sqrt (TINT_NOT_00002_integral huv (fun x => h x * h x))) ^ 2 =
          TINT_NOT_00002_integral huv (fun x => h x * h x) := Real.sq_sqrt (le_of_lt hpos)
      nlinarith
    linarith
  -- Paso 3b: `h(x₀) = 0` en todo punto de continuidad `x₀ ∈ [0, 1]` de `h`
  have hzero_cont : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ContinuousWithinAt h (Set.Icc 0 1) x₀ → h x₀ = 0 := by
    intro x₀ hx₀ hcont
    by_contra hne
    have habs_pos : 0 < |h x₀| := abs_pos.mpr hne
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hδspec⟩ := hcont (|h x₀| / 2) (by linarith)
    -- En `(0, 1) ∩ (x₀ - δ, x₀ + δ)` hay un subintervalo no degenerado que no está contenido en `K`
    let p := max (0 : ℝ) (x₀ - δ / 2)
    let q := min (1 : ℝ) (x₀ + δ / 2)
    have hpq : p < q := by
      dsimp [p, q]
      exact max_lt (lt_min one_pos (by linarith [hx₀.1])) (lt_min (by linarith [hx₀.2]) (by linarith))
    have hnot_sub := TINT_PRO_00019_nowhere_dense.1 p q hpq
    rw [Set.not_subset] at hnot_sub
    obtain ⟨y, hy_pq, hy_notK⟩ := hnot_sub
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (le_max_left _ _) hy_pq.1, le_trans hy_pq.2 (min_le_left _ _)⟩
    have hy_compl : y ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet := ⟨hy01, hy_notK⟩
    rw [svc_compl_eq_iUnion_gaps] at hy_compl
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hy_compl
    obtain ⟨j, hy_gap⟩ := Set.mem_iUnion.mp hn₀
    -- Intersección de `(u, v)` y `(x₀ - δ, x₀ + δ)` contiene un intervalo cerrado no degenerado `[c, d]`
    set u := TINT_EXA_00004_svcGapLeft n₀ j
    set v := TINT_EXA_00004_svcGapRight n₀ j
    have hy_δ : x₀ - δ < y ∧ y < x₀ + δ :=
      ⟨by have := le_trans (le_max_right (0 : ℝ) (x₀ - δ / 2)) hy_pq.1; linarith,
       by have := le_trans hy_pq.2 (min_le_right (1 : ℝ) (x₀ + δ / 2)); linarith⟩
    let c := (max u (x₀ - δ) + y) / 2
    let d := (y + min v (x₀ + δ)) / 2
    have huc : u < c := by dsimp [c]; linarith [le_max_left u (x₀ - δ), hy_gap.1]
    have hcd : c < d := by
      dsimp [c, d]
      have h1 : max u (x₀ - δ) < y := max_lt hy_gap.1 hy_δ.1
      have h2 : y < min v (x₀ + δ) := lt_min hy_gap.2 hy_δ.2
      linarith
    have hdv : d < v := by dsimp [d]; linarith [min_le_left v (x₀ + δ), hy_gap.2]
    have hsub_01 := svcInterval_subset_Icc01 n₀ j
    have hrec := svcLen_recurrence n₀
    have hu0 : 0 ≤ u := by
      have := (hsub_01 ⟨le_rfl, by linarith [svcLen_pos n₀]⟩).1
      dsimp only [u, TINT_EXA_00004_svcGapLeft]; linarith [svcLen_pos (n₀ + 1)]
    have hv1 : v ≤ 1 := by
      have := (hsub_01 ⟨by linarith [svcLen_pos n₀], le_rfl⟩).2
      dsimp only [v, TINT_EXA_00004_svcGapRight]; linarith [svcLen_pos (n₀ + 1)]
    have hge_cd : ∀ x ∈ Set.Icc c d, (|h x₀| / 2) ^ 2 ≤ h x * h x := by
      intro x hx
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hu0, huc, hx.1], by linarith [hv1, hdv, hx.2]⟩
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : x₀ - δ < c := by dsimp [c]; linarith [le_max_right u (x₀ - δ), hy_δ.1]
        have h2 : d < x₀ + δ := by dsimp [d]; linarith [min_le_right v (x₀ + δ), hy_δ.2]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hd := hδspec hx01 hdist
      rw [Real.dist_eq] at hd
      have habs_ge : |h x₀| / 2 ≤ |h x| := by
        have := abs_sub_abs_le_abs_sub (h x₀) (h x)
        rw [abs_sub_comm] at this
        linarith
      have hsq_h : (|h x₀| / 2) ^ 2 ≤ |h x| ^ 2 := by nlinarith
      rw [sq_abs] at hsq_h
      calc (|h x₀| / 2) ^ 2 ≤ h x ^ 2 := hsq_h
        _ = h x * h x := sq (h x)
    have hcd_int := TINT_PRO_00011_subinterval hsq_h_int (by linarith [hu0, huc]) hcd (by linarith [hv1, hdv])
    have hI_cd_pos : (|h x₀| / 2) ^ 2 * (d - c) ≤ TINT_NOT_00002_integral hcd (fun x => h x * h x) :=
      (TINT_PRO_00010_bounds hcd_int (m := (|h x₀| / 2) ^ 2) (M := M_h) (fun x hx =>
        ⟨hge_cd x hx, (hbd_h x ⟨by linarith [hu0, huc, hx.1], by linarith [hv1, hdv, hx.2]⟩).2⟩)).1
    have hI_cd_le : TINT_NOT_00002_integral hcd (fun x => h x * h x) ≤
        TINT_NOT_00002_integral (svcGap_lt n₀ j) (fun x => h x * h x) := by
      have huv_int := TINT_PRO_00011_subinterval hsq_h_int hu0 (svcGap_lt n₀ j) hv1
      have hbd_uv : ∀ x ∈ Set.Icc u v, m_h ≤ h x * h x ∧ h x * h x ≤ M_h :=
        fun x hx => hbd_h x ⟨le_trans hu0 hx.1, le_trans hx.2 hv1⟩
      have hadd1 := TINT_PRO_00011_interval_additivity huc hcd
        (fun x hx => hbd_uv x ⟨hx.1, le_trans hx.2 (le_of_lt hdv)⟩)
      have hadd2 := TINT_PRO_00011_interval_additivity (lt_trans huc hcd) hdv hbd_uv
      have hud_int := (hadd2.1.mp huv_int).1
      have hnn1 : 0 ≤ TINT_NOT_00002_integral huc (fun x => h x * h x) := innerProd_self_nonneg
        (TINT_PRO_00011_subinterval hh hu0 huc (by linarith [hcd, hdv, hv1]))
      have hnn2 : 0 ≤ TINT_NOT_00002_integral hdv (fun x => h x * h x) := innerProd_self_nonneg
        (TINT_PRO_00011_subinterval hh (by linarith [hu0, huc, hcd]) hdv hv1)
      rw [hadd2.2 huv_int, hadd1.2 hud_int]
      linarith
    have hprod_pos : 0 < (|h x₀| / 2) ^ 2 * (d - c) := mul_pos (by positivity) (sub_pos.mpr hcd)
    linarith [hgap_zero n₀ j]
  -- Paso 3c: `‖h‖₂ = 0`, en contradicción con `‖h_n‖₂² > 1/2` y `d₂(h_n, h) → 0`
  have hnorm_h0 : TINT_DEF_00012_norm2 zero_lt_one h = 0 :=
    (TINT_LEM_00006_zero_if_zero_at_continuity hh hzero_cont).2
  rw [TINT_DEF_00012_TendstoD2, Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  have hd_lt : TINT_DEF_00012_dist2 zero_lt_one (TINT_THM_00020_svcStageIndicator N) h < 1 / 2 := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (dist2_nonneg _ _ _)] at this
  have hrev := (TINT_PRO_00020_minkowski_pseudometric (1 : ℝ) (hpart1 N).1 hh hh).2.2.1
  rw [hnorm_h0, sub_zero, abs_of_nonneg (norm2_nonneg _ _)] at hrev
  have hnorm_lt : TINT_DEF_00012_norm2 zero_lt_one (TINT_THM_00020_svcStageIndicator N) < 1 / 2 :=
    lt_of_le_of_lt hrev hd_lt
  have hsq_lt : (TINT_DEF_00012_norm2 zero_lt_one (TINT_THM_00020_svcStageIndicator N)) ^ 2 < 1 / 4 := by
    have hnn := norm2_nonneg zero_lt_one (TINT_THM_00020_svcStageIndicator N)
    nlinarith
  have hsq_eq := (hpart1 N).2.2.1
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) := by positivity
  linarith

/-! ### `TINT-CEX-00012` (§4.4.5): Contraste no acotado en `(ℛ([0, 1]), d₂)` -/

/-- Truncamiento continuo `u_n` (`n ≥ 1`) de `x^{-1/4}` a altura `n^{1/4}`. -/
noncomputable def TINT_CEX_00012_truncInvFourth (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / (n : ℝ) then Real.sqrt (Real.sqrt (n : ℝ)) else 1 / Real.sqrt (Real.sqrt x)

private lemma hasDerivAt_two_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) (1 / Real.sqrt x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  refine ⟨min (x / 2) (ε * x * Real.sqrt x), lt_min (by linarith) (by positivity), fun h hne hhd => ?_⟩
  rw [Real.dist_eq, sub_zero] at hhd
  have hh_lt1 : |h| < x / 2 := lt_of_lt_of_le hhd (min_le_left _ _)
  have hh_lt2 : |h| < ε * x * Real.sqrt x := lt_of_lt_of_le hhd (min_le_right _ _)
  have hxh_pos : 0 < x + h := by have := abs_lt.mp hh_lt1; linarith
  have hsxh : 0 < Real.sqrt (x + h) := Real.sqrt_pos.mpr hxh_pos
  have hsum_pos : 0 < Real.sqrt (x + h) + Real.sqrt x := by linarith
  have hdiff : Real.sqrt (x + h) - Real.sqrt x = h / (Real.sqrt (x + h) + Real.sqrt x) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    have h1 : Real.sqrt (x + h) * Real.sqrt (x + h) = x + h := Real.mul_self_sqrt (le_of_lt hxh_pos)
    have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
    nlinarith
  have hslope : h⁻¹ • (2 * Real.sqrt (x + h) - 2 * Real.sqrt x) =
      2 / (Real.sqrt (x + h) + Real.sqrt x) := by
    rw [smul_eq_mul, ← mul_sub, hdiff]
    have hne' : h ≠ 0 := hne
    have hsum_ne : Real.sqrt (x + h) + Real.sqrt x ≠ 0 := ne_of_gt hsum_pos
    field_simp
  rw [Real.dist_eq, hslope]
  have hsub_eq : 2 / (Real.sqrt (x + h) + Real.sqrt x) - 1 / Real.sqrt x =
      (Real.sqrt x - Real.sqrt (x + h)) / (Real.sqrt x * (Real.sqrt (x + h) + Real.sqrt x)) := by
    have h1 : Real.sqrt x ≠ 0 := ne_of_gt hsx
    have h2 : Real.sqrt (x + h) + Real.sqrt x ≠ 0 := ne_of_gt hsum_pos
    field_simp; ring
  rw [hsub_eq, abs_div, abs_of_pos (mul_pos hsx hsum_pos)]
  have hnum : |Real.sqrt x - Real.sqrt (x + h)| = |h| / (Real.sqrt (x + h) + Real.sqrt x) := by
    rw [abs_sub_comm, hdiff, abs_div, abs_of_pos hsum_pos]
  rw [hnum, div_div]
  have hden : x * Real.sqrt x ≤ Real.sqrt x * (Real.sqrt (x + h) + Real.sqrt x) ^ 2 := by
    have h1 : Real.sqrt x ≤ Real.sqrt (x + h) + Real.sqrt x := by linarith
    have h2 : x ≤ (Real.sqrt (x + h) + Real.sqrt x) ^ 2 := by
      have : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt (le_of_lt hx)).symm
      nlinarith
    have h3 : x * Real.sqrt x ≤ (Real.sqrt (x + h) + Real.sqrt x) ^ 2 * Real.sqrt x :=
      mul_le_mul_of_nonneg_right h2 (le_of_lt hsx)
    linarith
  have hden_eq : (Real.sqrt (x + h) + Real.sqrt x) * (Real.sqrt x * (Real.sqrt (x + h) + Real.sqrt x)) =
      Real.sqrt x * (Real.sqrt (x + h) + Real.sqrt x) ^ 2 := by ring
  rw [hden_eq]
  rw [div_lt_iff₀ (by positivity)]
  have hle : ε * (x * Real.sqrt x) ≤ ε * (Real.sqrt x * (Real.sqrt (x + h) + Real.sqrt x) ^ 2) :=
    mul_le_mul_of_nonneg_left hden (le_of_lt hε)
  linarith

/-- `TINT-CEX-00012`: Cada `u_n` (`n ≥ 1`) es continua en `[0, 1]` (luego pertenece a `ℛ([0, 1])`),
`(u_{n+1})` es de Cauchy en `(ℛ([0, 1]), d₂)` y no existe `u ∈ ℛ([0, 1])` con `d₂(u_{n+1}, u) → 0`. -/
theorem TINT_CEX_00012_unbounded_incompleteness :
    (∀ n : ℕ, 1 ≤ n →
      ContinuousOn (TINT_CEX_00012_truncInvFourth n) (Set.Icc 0 1) ∧
      TINT_CEX_00012_truncInvFourth n ∈ TINT_NOT_00002_RiemannSet zero_lt_one) ∧
    TINT_DEF_00012_IsCauchyD2 zero_lt_one (fun n => TINT_CEX_00012_truncInvFourth (n + 1)) ∧
    (∀ u ∈ TINT_NOT_00002_RiemannSet zero_lt_one,
      ¬ TINT_DEF_00012_TendstoD2 zero_lt_one (fun n => TINT_CEX_00012_truncInvFourth (n + 1)) u) := by
  have hcont_each : ∀ n : ℕ, 1 ≤ n →
      ContinuousOn (TINT_CEX_00012_truncInvFourth n) (Set.Icc 0 1) ∧
      TINT_CEX_00012_truncInvFourth n ∈ TINT_NOT_00002_RiemannSet zero_lt_one := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have heq_closed : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        TINT_CEX_00012_truncInvFourth n x =
        1 / Real.sqrt (Real.sqrt (max (1 / (n : ℝ)) x)) := by
      intro x _
      unfold TINT_CEX_00012_truncInvFourth
      by_cases hx : x ≤ 1 / (n : ℝ)
      · rw [if_pos hx, max_eq_left hx, Real.sqrt_div one_pos.le, Real.sqrt_one,
          Real.sqrt_div one_pos.le, Real.sqrt_one, one_div_one_div]
      · rw [if_neg hx, max_eq_right (le_of_lt (not_le.mp hx))]
    have hcont_c : ContinuousOn (fun x : ℝ => 1 / Real.sqrt (Real.sqrt (max (1 / (n : ℝ)) x)))
        (Set.Icc 0 1) := by
      refine continuousOn_const.div ?_ (fun x _ => ?_)
      · exact ((Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
          (continuous_const.max continuous_id))).continuousOn)
      · have hpos : 0 < max (1 / (n : ℝ)) x := lt_of_lt_of_le (by positivity) (le_max_left _ _)
        exact ne_of_gt (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpos))
    have hc : ContinuousOn (TINT_CEX_00012_truncInvFourth n) (Set.Icc 0 1) :=
      hcont_c.congr heq_closed
    exact ⟨hc, (TINT_THM_00008_continuous_integrable zero_lt_one hc).1⟩
  have hCauchy : TINT_DEF_00012_IsCauchyD2 zero_lt_one (fun n => TINT_CEX_00012_truncInvFourth (n + 1)) := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / ε ^ 4)
    have hpair : ∀ {p q : ℕ}, 1 ≤ p → p < q →
        (TINT_DEF_00012_dist2 zero_lt_one (TINT_CEX_00012_truncInvFourth q)
          (TINT_CEX_00012_truncInvFourth p)) ^ 2 < 2 / Real.sqrt (p : ℝ) := by
      intro p q hp hpq
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have h0q : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      have hqp : 1 / (q : ℝ) < 1 / (p : ℝ) := by
        rw [one_div_lt_one_div hq_pos hp_pos]; exact_mod_cast hpq
      have hp1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast hp
      have huq_int := (hcont_each q (by omega)).2
      have hup_int := (hcont_each p hp).2
      have hdiff_int := (integral_sub_of_mem huq_int hup_int).1
      have hdiff2_int := TINT_PRO_00010_mul hdiff_int hdiff_int
      rw [TINT_DEF_00012_dist2, norm2_sq hdiff_int]
      unfold TINT_DEF_00012_innerProd
      -- Acotamos `∫_0^1 (u_q - u_p)² = ∫_0^{1/p} (u_q - u_p)² ≤ ∫_0^{1/p} u_q²`
      have h0p : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      have heq_0p : TINT_NOT_00002_integral zero_lt_one
          (fun x => (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x) *
            (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x)) =
          TINT_NOT_00002_integral h0p
            (fun x => (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x) *
              (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x)) := by
        rcases eq_or_lt_of_le hp1 with hp_eq | hp_lt
        · have hcast : ∀ (u : ℝ) (hu : 0 < u) (he : u = 1),
              TINT_NOT_00002_integral zero_lt_one
                (fun x => (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x) *
                  (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x)) =
              TINT_NOT_00002_integral hu
                (fun x => (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x) *
                  (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x)) := by
            intro u hu he; subst he; rfl
          exact hcast (1 / (p : ℝ)) h0p hp_eq
        · obtain ⟨m1, M1, hbd1⟩ := hdiff2_int.1
          have hadd := TINT_PRO_00011_interval_additivity h0p hp_lt hbd1
          have hp1_int := (hadd.1.mp hdiff2_int).2
          have hI_tail : TINT_NOT_00002_integral hp_lt
              (fun x => (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x) *
                (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x)) = 0 := by
            have h0i := (TINT_THM_00008_continuous_integrable hp_lt (f := fun _ : ℝ => (0 : ℝ)) continuousOn_const).1
            have h0v : TINT_NOT_00002_integral hp_lt (fun _ : ℝ => (0 : ℝ)) = 0 := by
              have hb := TINT_PRO_00010_bounds h0i (m := 0) (M := 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
              linarith
            have hmod := TINT_PRO_00010_finite_mod h0i {1 / (p : ℝ)}
              (h := fun x => (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x) *
                (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x))
              (fun x hx hne => by
                simp only [Finset.mem_singleton] at hne
                have hgt_p : 1 / (p : ℝ) < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
                have hgt_q : 1 / (q : ℝ) < x := lt_trans hqp hgt_p
                unfold TINT_CEX_00012_truncInvFourth
                rw [if_neg (not_le.mpr hgt_q), if_neg (not_le.mpr hgt_p)]; ring)
            rw [hmod.2, h0v]
          rw [hadd.2 hdiff2_int, hI_tail, add_zero]
      rw [heq_0p]
      have huq2_int := TINT_PRO_00010_mul huq_int huq_int
      have hle_uq2 : TINT_NOT_00002_integral h0p
          (fun x => (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x) *
            (TINT_CEX_00012_truncInvFourth q x - TINT_CEX_00012_truncInvFourth p x)) ≤
          TINT_NOT_00002_integral h0p (fun x => TINT_CEX_00012_truncInvFourth q x *
            TINT_CEX_00012_truncInvFourth q x) := by
        refine TINT_PRO_00010_mono
          (TINT_PRO_00011_subinterval hdiff2_int le_rfl h0p hp1)
          (TINT_PRO_00011_subinterval huq2_int le_rfl h0p hp1)
          (fun x hx => ?_)
        have hup_le_uq : TINT_CEX_00012_truncInvFourth p x ≤ TINT_CEX_00012_truncInvFourth q x := by
          unfold TINT_CEX_00012_truncInvFourth
          rw [if_pos hx.2]
          split_ifs with hxq
          · exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt hpq))
          · push Not at hxq
            have hx_pos : 0 < x := lt_trans h0q hxq
            have h1 : Real.sqrt (Real.sqrt x) ≤ Real.sqrt (Real.sqrt (1 / (p : ℝ))) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hx.2)
            have h2 : Real.sqrt (Real.sqrt (1 / (p : ℝ))) = 1 / Real.sqrt (Real.sqrt (p : ℝ)) := by
              rw [Real.sqrt_div one_pos.le, Real.sqrt_one, Real.sqrt_div one_pos.le, Real.sqrt_one]
            rw [h2] at h1
            have hsp : 0 < Real.sqrt (Real.sqrt (p : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_pos)
            have hsx : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
            rw [le_div_iff₀ hsx]
            have := (le_div_iff₀ hsp).mp h1
            linarith
        have hup_nn : 0 ≤ TINT_CEX_00012_truncInvFourth p x := by
          unfold TINT_CEX_00012_truncInvFourth; rw [if_pos hx.2]; exact Real.sqrt_nonneg _
        nlinarith
      -- Calculamos `∫_0^{1/p} u_q² = ∫_0^{1/q} √q + ∫_{1/q}^{1/p} x^{-1/2} = 1/√q + 2(1/√p - 1/√q)`
      obtain ⟨m2, M2, hbd2⟩ := huq2_int.1
      have hadd := TINT_PRO_00011_interval_additivity h0q hqp
        (fun x hx => hbd2 x ⟨hx.1, le_trans hx.2 hp1⟩)
      have h0p_int := TINT_PRO_00011_subinterval huq2_int le_rfl h0p hp1
      have hI1 : TINT_NOT_00002_integral h0q
          (fun x => TINT_CEX_00012_truncInvFourth q x * TINT_CEX_00012_truncInvFourth q x) =
          1 / Real.sqrt (q : ℝ) := by
        have hci := (TINT_THM_00008_continuous_integrable h0q continuousOn_const (f := fun _ => Real.sqrt (q : ℝ))).1
        have hcv : TINT_NOT_00002_integral h0q (fun _ : ℝ => Real.sqrt (q : ℝ)) =
            Real.sqrt (q : ℝ) * (1 / (q : ℝ) - 0) := by
          have hb := TINT_PRO_00010_bounds hci (m := Real.sqrt (q : ℝ)) (M := Real.sqrt (q : ℝ))
            (fun _ _ => ⟨le_rfl, le_rfl⟩)
          exact le_antisymm hb.2 hb.1
        have hmod := TINT_PRO_00010_finite_mod hci (∅ : Finset ℝ)
          (h := fun x => TINT_CEX_00012_truncInvFourth q x * TINT_CEX_00012_truncInvFourth q x)
          (fun x hx _ => by
            unfold TINT_CEX_00012_truncInvFourth
            rw [if_pos hx.2, Real.mul_self_sqrt (Real.sqrt_nonneg _)])
        rw [hmod.2, hcv, sub_zero]
        have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
        have hmul : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt (le_of_lt hq_pos)
        rw [eq_div_iff (ne_of_gt hsq_pos)]
        have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
        calc Real.sqrt (q : ℝ) * (1 / (q : ℝ)) * Real.sqrt (q : ℝ)
            = (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) / (q : ℝ) := by ring
          _ = (q : ℝ) / (q : ℝ) := by rw [hmul]
          _ = 1 := div_self hq_ne
      have hI2 : TINT_NOT_00002_integral hqp
          (fun x => TINT_CEX_00012_truncInvFourth q x * TINT_CEX_00012_truncInvFourth q x) =
          2 / Real.sqrt (p : ℝ) - 2 / Real.sqrt (q : ℝ) := by
        have hqp_int := (hadd.1.mp h0p_int).2
        have hGc : ContinuousOn (fun t : ℝ => 2 * Real.sqrt t) (Set.Icc (1 / (q : ℝ)) (1 / (p : ℝ))) :=
          (continuous_const.mul Real.continuous_sqrt).continuousOn
        have hGd : ∀ x ∈ Set.Ioo (1 / (q : ℝ)) (1 / (p : ℝ)),
            HasDerivAt (fun t : ℝ => 2 * Real.sqrt t)
              (TINT_CEX_00012_truncInvFourth q x * TINT_CEX_00012_truncInvFourth q x) x := by
          intro x hx
          have hx_pos : 0 < x := lt_trans h0q hx.1
          have hval : TINT_CEX_00012_truncInvFourth q x * TINT_CEX_00012_truncInvFourth q x =
              1 / Real.sqrt x := by
            unfold TINT_CEX_00012_truncInvFourth
            rw [if_neg (not_le.mpr hx.1), one_div_mul_one_div, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
          rw [hval]
          exact hasDerivAt_two_sqrt hx_pos
        rw [TINT_THM_00010_ftc2 hqp_int hGc hGd]
        dsimp only [TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_NOT_00001_evalBar]
        rw [Real.sqrt_div one_pos.le, Real.sqrt_one, Real.sqrt_div one_pos.le, Real.sqrt_one]
        ring
      have hsq_pos : 0 < 1 / Real.sqrt (q : ℝ) := by positivity
      rw [hadd.2 h0p_int, hI1, hI2] at hle_uq2
      have hsimp_rhs : 1 / Real.sqrt (q : ℝ) + (2 / Real.sqrt (p : ℝ) - 2 / Real.sqrt (q : ℝ)) =
          2 / Real.sqrt (p : ℝ) - 1 / Real.sqrt (q : ℝ) := by ring
      linarith
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hsym := (TINT_PRO_00020_minkowski_pseudometric (1 : ℝ)
        (hcont_each (m + 1) (by omega)).2 (hcont_each (n + 1) (by omega)).2
        (hcont_each (n + 1) (by omega)).2).2.2.2.2.1
      rw [hsym]
      have hd2 := hpair (p := m + 1) (q := n + 1) (by omega) (by omega)
      have hm_gt : 4 / ε ^ 4 < ((m + 1 : ℕ) : ℝ) := by
        have : (N₀ : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ < m + 1)
        linarith
      have h2sq : 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) < ε ^ 2 := by
        have hmp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hmp)]
        have h4 : 4 < ((m + 1 : ℕ) : ℝ) * ε ^ 4 :=
          (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 4)).mp hm_gt
        have hsq_eq : (ε ^ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 = ε ^ 4 * ((m + 1 : ℕ) : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hmp)]; ring
        nlinarith [show 0 < ε ^ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) by positivity]
      have hnn := dist2_nonneg zero_lt_one (TINT_CEX_00012_truncInvFourth (n + 1))
        (TINT_CEX_00012_truncInvFourth (m + 1))
      nlinarith
    · have h0 := (TINT_PRO_00020_minkowski_pseudometric (1 : ℝ)
        (hcont_each (m + 1) (by omega)).2 (hcont_each (m + 1) (by omega)).2
        (hcont_each (m + 1) (by omega)).2).2.2.2.1
      rw [h0]; exact hε
    · have hd2 := hpair (p := n + 1) (q := m + 1) (by omega) (by omega)
      have hn_gt : 4 / ε ^ 4 < ((n + 1 : ℕ) : ℝ) := by
        have : (N₀ : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ < n + 1)
        linarith
      have h2sq : 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) < ε ^ 2 := by
        have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hnp)]
        have h4 : 4 < ((n + 1 : ℕ) : ℝ) * ε ^ 4 :=
          (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 4)).mp hn_gt
        have hsq_eq : (ε ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 = ε ^ 4 * ((n + 1 : ℕ) : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hnp)]; ring
        nlinarith [show 0 < ε ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) by positivity]
      have hnn := dist2_nonneg zero_lt_one (TINT_CEX_00012_truncInvFourth (m + 1))
        (TINT_CEX_00012_truncInvFourth (n + 1))
      nlinarith
  refine ⟨hcont_each, hCauchy, fun u hu htend => ?_⟩
  obtain ⟨m_u, M_u, hbd_u⟩ := hu.1
  let M : ℝ := max (|m_u|) (|M_u|)
  have hu_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ M := fun x hx =>
    le_trans (le_abs_self _) (by
      rcases le_or_gt (u x) 0 with hle | hgt
      · rw [abs_of_nonpos hle]; exact le_trans (by linarith [(hbd_u x hx).1, neg_le_abs m_u]) (le_max_left _ _)
      · rw [abs_of_pos hgt]; exact le_trans (le_trans (hbd_u x hx).2 (le_abs_self _)) (le_max_right _ _))
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg m_u) (le_max_left _ _)
  let L : ℝ := M + 1
  have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith
  let δ : ℝ := 1 / (2 * L) ^ 4
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    have h2L : (2 : ℝ) ≤ 2 * L := by linarith
    have : (2 : ℝ) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by norm_num) h2L 4
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * L) ^ 4)
  rw [TINT_DEF_00012_TendstoD2, Metric.tendsto_atTop] at htend
  obtain ⟨N₁, hN₁⟩ := htend (Real.sqrt δ) (Real.sqrt_pos.mpr hδ_pos)
  let n := max N₀ N₁
  have hn_gt : (2 * L) ^ 4 < ((n + 1 : ℕ) : ℝ) := by
    have : (N₀ : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ < n + 1)
    linarith
  have hd_lt : TINT_DEF_00012_dist2 zero_lt_one (TINT_CEX_00012_truncInvFourth (n + 1)) u < Real.sqrt δ := by
    have := hN₁ n (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (dist2_nonneg _ _ _)] at this
  -- En `[0, δ]`, `u_{n+1}(x) ≥ 2L`, luego `(u_{n+1}(x) - u(x))² ≥ 1`
  have hge1 : ∀ x ∈ Set.Icc (0 : ℝ) δ,
      1 ≤ (TINT_CEX_00012_truncInvFourth (n + 1) x - u x) *
        (TINT_CEX_00012_truncInvFourth (n + 1) x - u x) := by
    intro x hx
    have h2L_le : 2 * L ≤ TINT_CEX_00012_truncInvFourth (n + 1) x := by
      have hsq2L : Real.sqrt (Real.sqrt ((2 * L) ^ 4)) = 2 * L := by
        have h4 : (2 * L) ^ 4 = ((2 * L) ^ 2) ^ 2 := by ring
        rw [h4, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      unfold TINT_CEX_00012_truncInvFourth
      split_ifs with hxn
      · rw [← hsq2L]
        exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (le_of_lt hn_gt))
      · push Not at hxn
        have hx_pos : 0 < x := lt_trans (by positivity) hxn
        have h1 : Real.sqrt (Real.sqrt x) ≤ Real.sqrt (Real.sqrt δ) :=
          Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hx.2)
        have h2 : Real.sqrt (Real.sqrt δ) = 1 / (2 * L) := by
          dsimp [δ]
          rw [Real.sqrt_div one_pos.le, Real.sqrt_one, Real.sqrt_div one_pos.le, Real.sqrt_one, hsq2L]
        rw [h2] at h1
        have hsx : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
        rw [le_div_iff₀ hsx]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp h1
        linarith
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, le_trans hx.2 (le_of_lt hδ_lt1)⟩
    have hdiff_ge : 1 ≤ TINT_CEX_00012_truncInvFourth (n + 1) x - u x := by
      have := hu_le x hx01
      dsimp [L] at h2L_le
      linarith
    nlinarith
  have hdiff_int := (integral_sub_of_mem (hcont_each (n + 1) (by omega)).2 hu).1
  have hdiff2_int := TINT_PRO_00010_mul hdiff_int hdiff_int
  obtain ⟨m1, M1, hbd1⟩ := hdiff2_int.1
  have hadd := TINT_PRO_00011_interval_additivity hδ_pos hδ_lt1 hbd1
  have h0δ_int := (hadd.1.mp hdiff2_int).1
  have hδ1_int := (hadd.1.mp hdiff2_int).2
  have hI0δ : δ ≤ TINT_NOT_00002_integral hδ_pos
      (fun x => (TINT_CEX_00012_truncInvFourth (n + 1) x - u x) *
        (TINT_CEX_00012_truncInvFourth (n + 1) x - u x)) := by
    have hb := (TINT_PRO_00010_bounds h0δ_int (m := 1) (M := M1) (fun x hx =>
      ⟨hge1 x hx, (hbd1 x ⟨hx.1, le_trans hx.2 (le_of_lt hδ_lt1)⟩).2⟩)).1
    linarith
  have hIδ1 : 0 ≤ TINT_NOT_00002_integral hδ_lt1
      (fun x => (TINT_CEX_00012_truncInvFourth (n + 1) x - u x) *
        (TINT_CEX_00012_truncInvFourth (n + 1) x - u x)) := by
    have h0i := (TINT_THM_00008_continuous_integrable hδ_lt1 (f := fun _ : ℝ => (0 : ℝ)) continuousOn_const).1
    have h0v : TINT_NOT_00002_integral hδ_lt1 (fun _ : ℝ => (0 : ℝ)) = 0 := by
      have hb := TINT_PRO_00010_bounds h0i (m := 0) (M := 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
      linarith
    linarith [TINT_PRO_00010_mono h0i hδ1_int (fun x _ => mul_self_nonneg _)]
  have hd2_ge : δ ≤ (TINT_DEF_00012_dist2 zero_lt_one (TINT_CEX_00012_truncInvFourth (n + 1)) u) ^ 2 := by
    rw [TINT_DEF_00012_dist2, norm2_sq hdiff_int]
    unfold TINT_DEF_00012_innerProd
    rw [hadd.2 hdiff2_int]
    linarith
  have hd2_lt : (TINT_DEF_00012_dist2 zero_lt_one (TINT_CEX_00012_truncInvFourth (n + 1)) u) ^ 2 < δ := by
    have hnn := dist2_nonneg zero_lt_one (TINT_CEX_00012_truncInvFourth (n + 1)) u
    have hsq := Real.sq_sqrt (le_of_lt hδ_pos)
    nlinarith
  linarith

end TratadoIntegracion.Chapter4.QuadraticIncompleteness
