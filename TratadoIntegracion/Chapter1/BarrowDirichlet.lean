import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import TratadoIntegracion.Chapter1.Exhaustion

/-!
# Capítulo 1 (§§1.7–1.8) — Teorema de Barrow–Newton–Leibniz y la función de Dirichlet

Certificación formal de nivel `lean-structural` sobre `ℝ` para los seis
resultados de las Secciones 1.7 y 1.8 del *Tratado de integración* (`TINT-C01 v1.0.0`):

- `TINT-THM-00004` (`Teorema 1.7.1`): enlace derivada-área de Barrow–Newton–Leibniz
  (`HasDerivWithinAt` sobre `[a, b]` cubriendo interior y extremos, más cotas
  de Weierstrass `m_h ≤ (F(x₀ + h) - F(x₀))/h ≤ M_h`);
- `TINT-NOT-00001` (`Notación 1.7.2`): barra vertical de evaluación `G(b) - G(a)`;
- `TINT-COR-00002` (`Corolario 1.7.3`): regla de Newton–Leibniz y unicidad
  condicional del funcional de área admisible sobre funciones continuas;
- `TINT-CEX-00003` (`Contraejemplo 1.7.4`): la continuidad puntual en Barrow es
  esencial (función escalón en `[0, 2]`, `F(x) = max(x - 1, 0)` continua pero
  no derivable en `x₀ = 1`);
- `TINT-EXA-00001` (`Ejemplo 1.8.1`): la función de Dirichlet `D` sobre `[0, 1]`;
- `TINT-PRO-00008` (`Proposición 1.8.2`): discontinuidad universal de `D` en
  `[0, 1]` e inexistencia de primitiva en `(0, 1)` vía el teorema de Darboux.
-/

namespace TratadoIntegracion.Chapter1.BarrowDirichlet

open Filter Topology
open TratadoIntegracion.Chapter1.Exhaustion

/-! ## `TINT-THM-00004` — Teorema 1.7.1: Enlace derivada-área (Barrow–Newton–Leibniz) -/

/-- `TINT-THM-00004` Parte (1) — Derivabilidad en todo punto de continuidad `x₀ ∈ [a, b]`
(interior y extremos cubiertos mediante `HasDerivWithinAt` sobre `Set.Icc a b`). -/
theorem TINT_THM_00004_barrow_deriv
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (𝒜 : TINT_DEF_00001_AdmissibleArea a b hab f)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    (hf : ContinuousWithinAt f (Set.Icc a b) x₀) :
    HasDerivWithinAt (fun x => 𝒜.area a x) (f x₀) (Set.Icc a b) x₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont := Metric.continuousWithinAt_iff.mp hf (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hδ_prop⟩ := hcont
  refine ⟨δ, hδ, fun x hx_mem hdist => ?_⟩
  rcases hx_mem with ⟨hx_Icc, hx_ne⟩
  rw [Set.mem_singleton_iff] at hx_ne
  rw [Real.dist_eq] at hdist
  have hslope_eq : slope (fun t => 𝒜.area a t) x₀ x = (𝒜.area a x - 𝒜.area a x₀) / (x - x₀) := by
    rw [slope_def_field]
  rw [hslope_eq, Real.dist_eq]
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · -- Caso x < x₀
    have hpos : 0 < x₀ - x := by linarith
    have hsplit := 𝒜.A2_add a x x₀ le_rfl hx_Icc.1 (le_of_lt hlt) hx₀.2
    have hdiff_eq : 𝒜.area a x₀ - 𝒜.area a x = 𝒜.area x x₀ := by linarith
    have hA3 := 𝒜.A3_bounds x x₀ (f x₀ - ε / 2) (f x₀ + ε / 2) hx_Icc.1 (le_of_lt hlt) hx₀.2
      (fun t ht1 ht2 => by
        have ht_Icc : t ∈ Set.Icc a b := ⟨le_trans hx_Icc.1 ht1, le_trans ht2 hx₀.2⟩
        have ht_dist : dist t x₀ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          rw [abs_of_neg (by linarith)] at hdist
          linarith
        have hft := hδ_prop ht_Icc ht_dist
        rw [Real.dist_eq, abs_lt] at hft
        constructor <;> linarith)
    rw [← hdiff_eq] at hA3
    have hquo : (𝒜.area a x - 𝒜.area a x₀) / (x - x₀) = (𝒜.area a x₀ - 𝒜.area a x) / (x₀ - x) := by
      have hne1 : x - x₀ ≠ 0 := by linarith
      have hne2 : x₀ - x ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    rw [hquo]
    have hlo : f x₀ - ε / 2 ≤ (𝒜.area a x₀ - 𝒜.area a x) / (x₀ - x) :=
      (le_div_iff₀ hpos).mpr hA3.1
    have hhi : (𝒜.area a x₀ - 𝒜.area a x) / (x₀ - x) ≤ f x₀ + ε / 2 :=
      (div_le_iff₀ hpos).mpr hA3.2
    rw [abs_lt]
    constructor <;> linarith
  · -- Caso x > x₀
    have hpos : 0 < x - x₀ := by linarith
    have hsplit := 𝒜.A2_add a x₀ x le_rfl hx₀.1 (le_of_lt hgt) hx_Icc.2
    have hdiff_eq : 𝒜.area a x - 𝒜.area a x₀ = 𝒜.area x₀ x := by linarith
    have hA3 := 𝒜.A3_bounds x₀ x (f x₀ - ε / 2) (f x₀ + ε / 2) hx₀.1 (le_of_lt hgt) hx_Icc.2
      (fun t ht1 ht2 => by
        have ht_Icc : t ∈ Set.Icc a b := ⟨le_trans hx₀.1 ht1, le_trans ht2 hx_Icc.2⟩
        have ht_dist : dist t x₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          rw [abs_of_pos hpos] at hdist
          linarith
        have hft := hδ_prop ht_Icc ht_dist
        rw [Real.dist_eq, abs_lt] at hft
        constructor <;> linarith)
    rw [← hdiff_eq] at hA3
    have hlo : f x₀ - ε / 2 ≤ (𝒜.area a x - 𝒜.area a x₀) / (x - x₀) :=
      (le_div_iff₀ hpos).mpr hA3.1
    have hhi : (𝒜.area a x - 𝒜.area a x₀) / (x - x₀) ≤ f x₀ + ε / 2 :=
      (div_le_iff₀ hpos).mpr hA3.2
    rw [abs_lt]
    constructor <;> linarith

/-- `TINT-THM-00004` Parte (2) — Encierro del cociente incremental entre el mínimo `m_h`
y el máximo `M_h` de `f` sobre `[x₀, x₀ + h]` (Weierstrass). -/
theorem TINT_THM_00004_barrow_weierstrass_bounds
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (𝒜 : TINT_DEF_00001_AdmissibleArea a b hab f)
    {x₀ h : ℝ} (hax₀ : a ≤ x₀) (hh : 0 < h) (hxb : x₀ + h ≤ b)
    (hf : ContinuousOn f (Set.Icc x₀ (x₀ + h))) :
    ∃ m_h M_h : ℝ,
      (∃ t₁ ∈ Set.Icc x₀ (x₀ + h), f t₁ = m_h) ∧
      (∃ t₂ ∈ Set.Icc x₀ (x₀ + h), f t₂ = M_h) ∧
      (∀ t ∈ Set.Icc x₀ (x₀ + h), m_h ≤ f t ∧ f t ≤ M_h) ∧
      m_h ≤ (𝒜.area a (x₀ + h) - 𝒜.area a x₀) / h ∧
      (𝒜.area a (x₀ + h) - 𝒜.area a x₀) / h ≤ M_h := by
  have hne : (Set.Icc x₀ (x₀ + h)).Nonempty := ⟨x₀, le_rfl, by linarith⟩
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨t₂, ht₂_mem, ht₂_max⟩ := isCompact_Icc.exists_isMaxOn hne hf
  refine ⟨f t₁, f t₂, ⟨t₁, ht₁_mem, rfl⟩, ⟨t₂, ht₂_mem, rfl⟩,
    fun t ht => ⟨ht₁_min ht, ht₂_max ht⟩, ?_, ?_⟩
  · have hsplit := 𝒜.A2_add a x₀ (x₀ + h) le_rfl hax₀ (by linarith) hxb
    have hdiff : 𝒜.area a (x₀ + h) - 𝒜.area a x₀ = 𝒜.area x₀ (x₀ + h) := by linarith
    have hA3 := 𝒜.A3_bounds x₀ (x₀ + h) (f t₁) (f t₂) hax₀ (by linarith) hxb
      (fun t ht1 ht2 => ⟨ht₁_min ⟨ht1, ht2⟩, ht₂_max ⟨ht1, ht2⟩⟩)
    rw [← hdiff, add_sub_cancel_left] at hA3
    exact (le_div_iff₀ hh).mpr hA3.1
  · have hsplit := 𝒜.A2_add a x₀ (x₀ + h) le_rfl hax₀ (by linarith) hxb
    have hdiff : 𝒜.area a (x₀ + h) - 𝒜.area a x₀ = 𝒜.area x₀ (x₀ + h) := by linarith
    have hA3 := 𝒜.A3_bounds x₀ (x₀ + h) (f t₁) (f t₂) hax₀ (by linarith) hxb
      (fun t ht1 ht2 => ⟨ht₁_min ⟨ht1, ht2⟩, ht₂_max ⟨ht1, ht2⟩⟩)
    rw [← hdiff, add_sub_cancel_left] at hA3
    exact (div_le_iff₀ hh).mpr hA3.2

/-! ## `TINT-NOT-00001` — Notación 1.7.2: Barra vertical de evaluación -/

/-- `TINT-NOT-00001` (Notación 1.7.2 — Barra vertical de evaluación `G(x)|_a^b := G(b) - G(a)`). -/
def TINT_NOT_00001_evalBar (G : ℝ → ℝ) (a b : ℝ) : ℝ :=
  G b - G a

/-! ## `TINT-COR-00002` — Corolario 1.7.3: Regla de Newton–Leibniz y unicidad condicional -/

/-- `TINT-COR-00002` Parte (1) — Regla de evaluación de Newton–Leibniz. -/
theorem TINT_COR_00002_newton_leibniz
    {a b : ℝ} {hab : a < b} {f G : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (𝒜 : TINT_DEF_00001_AdmissibleArea a b hab f)
    (hGc : ContinuousOn G (Set.Icc a b))
    (hGd : ∀ x ∈ Set.Ioo a b, HasDerivAt G (f x) x) :
    𝒜.area a b = TINT_NOT_00001_evalBar G a b := by
  let F : ℝ → ℝ := fun x => 𝒜.area a x
  let H : ℝ → ℝ := fun x => F x - G x
  have hFd_within : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (f x) (Set.Icc a b) x :=
    fun x hx => TINT_THM_00004_barrow_deriv 𝒜 hx (hf x hx)
  have hFc : ContinuousOn F (Set.Icc a b) :=
    fun x hx => (hFd_within x hx).continuousWithinAt
  have hHc : ContinuousOn H (Set.Icc a b) := hFc.sub hGc
  have hHd : ∀ x ∈ Set.Ioo a b, HasDerivAt H 0 x := by
    intro x hx
    have hF_at : HasDerivAt F (f x) x :=
      (hFd_within x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hsub : HasDerivAt (fun t => F t - G t) (f x - f x) x := hF_at.sub (hGd x hx)
    rw [sub_self] at hsub
    exact hsub
  obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) hab hHc hHd
  have hH_eq : H b = H a := by
    have hba : b - a ≠ 0 := by linarith
    have h0 : (H b - H a) / (b - a) = 0 := hc_eq.symm
    have := (div_eq_zero_iff.mp h0).resolve_right hba
    linarith
  have hFa : F a = 0 := 𝒜.A1_zero a le_rfl (le_of_lt hab)
  dsimp only [H, F, TINT_NOT_00001_evalBar] at hH_eq hFa ⊢
  linarith

/-- `TINT-COR-00002` Parte (2) — Unicidad condicional del funcional de área admisible
para funciones continuas sobre `[a, b]`. -/
theorem TINT_COR_00002_admissible_unique
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (𝒜₁ 𝒜₂ : TINT_DEF_00001_AdmissibleArea a b hab f) :
    ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → 𝒜₁.area u v = 𝒜₂.area u v := by
  have hF_eq : ∀ x ∈ Set.Icc a b, 𝒜₁.area a x = 𝒜₂.area a x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · rw [𝒜₁.A1_zero a le_rfl (le_of_lt hab), 𝒜₂.A1_zero a le_rfl (le_of_lt hab)]
    · let ℬ₁ : TINT_DEF_00001_AdmissibleArea a x hax f :=
        { area := 𝒜₁.area
          A1_zero := fun u hau hux => 𝒜₁.A1_zero u hau (le_trans hux hx.2)
          A2_add := fun u v w hau huv hvw hwx =>
            𝒜₁.A2_add u v w hau huv hvw (le_trans hwx hx.2)
          A3_bounds := fun u v m M hau huv hvx h =>
            𝒜₁.A3_bounds u v m M hau huv (le_trans hvx hx.2) h }
      have hF₂_d : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun s => 𝒜₂.area a s) (f t) (Set.Icc a b) t :=
        fun t ht => TINT_THM_00004_barrow_deriv 𝒜₂ ht (hf t ht)
      have hF₂_cb : ContinuousOn (fun s => 𝒜₂.area a s) (Set.Icc a b) :=
        fun t ht => (hF₂_d t ht).continuousWithinAt
      have hF₂_c : ContinuousOn (fun s => 𝒜₂.area a s) (Set.Icc a x) :=
        hF₂_cb.mono (Set.Icc_subset_Icc_right hx.2)
      have hF₂_oo : ∀ t ∈ Set.Ioo a x, HasDerivAt (fun s => 𝒜₂.area a s) (f t) t := by
        intro t ht
        have ht_oo : t ∈ Set.Ioo a b := ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩
        exact (hF₂_d t ⟨le_of_lt ht_oo.1, le_of_lt ht_oo.2⟩).hasDerivAt
          (Icc_mem_nhds ht_oo.1 ht_oo.2)
      have hnl := TINT_COR_00002_newton_leibniz
        (hf.mono (Set.Icc_subset_Icc_right hx.2)) ℬ₁ hF₂_c hF₂_oo
      dsimp only [ℬ₁, TINT_NOT_00001_evalBar] at hnl
      rw [𝒜₂.A1_zero a le_rfl (le_of_lt hab), sub_zero] at hnl
      exact hnl
  intro u v hau huv hvb
  have h1 := 𝒜₁.A2_add a u v le_rfl hau huv hvb
  have h2 := 𝒜₂.A2_add a u v le_rfl hau huv hvb
  have hu := hF_eq u ⟨hau, le_trans huv hvb⟩
  have hv := hF_eq v ⟨le_trans hau huv, hvb⟩
  linarith

/-! ## `TINT-CEX-00003` — Contraejemplo 1.7.4: Continuidad puntual esencial en Barrow -/

/-- Función escalón en `[0, 2]` con salto en `t = 1`. -/
noncomputable def TINT_CEX_00003_stepFun (t : ℝ) : ℝ :=
  if t < 1 then 0 else 1

/-- `TINT-CEX-00003` Parte (1) — Funcional de área admisible explícito para la función escalón
sobre `[0, 2]`: `𝒜(f; u, v) = max v 1 - max u 1`. -/
noncomputable def TINT_CEX_00003_stepArea :
    TINT_DEF_00001_AdmissibleArea 0 2 (by norm_num) TINT_CEX_00003_stepFun where
  area u v := max v 1 - max u 1
  A1_zero u _ _ := sub_self _
  A2_add u v w _ _ _ _ := by ring
  A3_bounds u v m M _ huv _ hbounds := by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · by_cases hv1 : v ≤ 1
      · have hu1 : u ≤ 1 := le_trans (le_of_lt hlt) hv1
        rw [max_eq_right hv1, max_eq_right hu1, sub_self]
        have hmid : (u + v) / 2 < 1 := by linarith
        have hfb := hbounds ((u + v) / 2) (by linarith) (by linarith)
        dsimp only [TINT_CEX_00003_stepFun] at hfb
        rw [if_pos hmid] at hfb
        constructor <;> nlinarith
      · push Not at hv1
        by_cases hu1 : 1 ≤ u
        · rw [max_eq_left (le_of_lt hv1), max_eq_left hu1]
          have hfb := hbounds u le_rfl (le_of_lt hlt)
          dsimp only [TINT_CEX_00003_stepFun] at hfb
          rw [if_neg (not_lt.mpr hu1)] at hfb
          constructor <;> nlinarith
        · push Not at hu1
          rw [max_eq_left (le_of_lt hv1), max_eq_right (le_of_lt hu1)]
          have hf_u := hbounds u le_rfl (le_of_lt hlt)
          have hf_v := hbounds v (le_of_lt hlt) le_rfl
          dsimp only [TINT_CEX_00003_stepFun] at hf_u hf_v
          rw [if_pos hu1] at hf_u
          rw [if_neg (not_lt.mpr (le_of_lt hv1))] at hf_v
          constructor <;> nlinarith

/-- `TINT-CEX-00003` Parte (2) — La función acumulada `F(x) = max(x - 1, 0)` es continua en
`[0, 2]`, posee derivadas laterales distintas `F'_-(1) = 0 ≠ 1 = F'_+(1)` y no es derivable en `1`. -/
theorem TINT_CEX_00003_continuity_essential :
    (∀ x ∈ Set.Icc (0 : ℝ) 2, TINT_CEX_00003_stepArea.area 0 x = max (x - 1) 0) ∧
    ContinuousOn (fun x => TINT_CEX_00003_stepArea.area 0 x) (Set.Icc 0 2) ∧
    HasDerivWithinAt (fun x => TINT_CEX_00003_stepArea.area 0 x) 0 (Set.Iio 1) 1 ∧
    HasDerivWithinAt (fun x => TINT_CEX_00003_stepArea.area 0 x) 1 (Set.Ioi 1) 1 ∧
    ¬ DifferentiableWithinAt ℝ (fun x => TINT_CEX_00003_stepArea.area 0 x) (Set.Icc 0 2) 1 := by
  have hformula : ∀ x : ℝ, TINT_CEX_00003_stepArea.area 0 x = max (x - 1) 0 := by
    intro x
    change max x 1 - max (0 : ℝ) 1 = max (x - 1) 0
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    rcases le_total x 1 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hcont : ContinuousOn (fun x => TINT_CEX_00003_stepArea.area 0 x) (Set.Icc 0 2) := by
    have hfun : (fun x => TINT_CEX_00003_stepArea.area 0 x) = fun x => max (x - 1) 0 :=
      funext hformula
    rw [hfun]
    exact ((continuous_id.sub continuous_const).max continuous_const).continuousOn
  have hleft : HasDerivWithinAt (fun x => TINT_CEX_00003_stepArea.area 0 x) 0 (Set.Iio 1) 1 := by
    have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iio 1) 1 := hasDerivWithinAt_const 1 _ 0
    refine h0.congr ?_ ?_
    · intro x hx
      rw [hformula, max_eq_right (by linarith [Set.mem_Iio.mp hx])]
    · rw [hformula]; norm_num
  have hright : HasDerivWithinAt (fun x => TINT_CEX_00003_stepArea.area 0 x) 1 (Set.Ioi 1) 1 := by
    have h1 : HasDerivWithinAt (fun x : ℝ => x - 1) 1 (Set.Ioi 1) 1 := by
      simpa using (hasDerivWithinAt_id (1 : ℝ) (Set.Ioi 1)).sub_const 1
    refine h1.congr ?_ ?_
    · intro x hx
      rw [hformula, max_eq_left (by linarith [Set.mem_Ioi.mp hx])]
    · rw [hformula]; norm_num
  have hnot_diff : ¬ DifferentiableWithinAt ℝ (fun x => TINT_CEX_00003_stepArea.area 0 x)
      (Set.Icc 0 2) 1 := by
    intro hdiff
    have hL := hdiff.hasDerivWithinAt
    have hL_at := hL.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have hL0 : derivWithin (fun x => TINT_CEX_00003_stepArea.area 0 x) (Set.Icc 0 2) 1 = 0 :=
      (uniqueDiffWithinAt_Iio (1 : ℝ)).eq_deriv (Set.Iio 1)
        (hL_at.hasDerivWithinAt (s := Set.Iio 1)) hleft
    have hL1 : derivWithin (fun x => TINT_CEX_00003_stepArea.area 0 x) (Set.Icc 0 2) 1 = 1 :=
      (uniqueDiffWithinAt_Ioi (1 : ℝ)).eq_deriv (Set.Ioi 1)
        (hL_at.hasDerivWithinAt (s := Set.Ioi 1)) hright
    linarith
  exact ⟨fun x _ => hformula x, hcont, hleft, hright, hnot_diff⟩

/-! ## `TINT-EXA-00001` y `TINT-PRO-00008` — Función de Dirichlet: discontinuidad y sin primitiva -/

open Classical in
/-- `TINT-EXA-00001` (Ejemplo 1.8.1 — La función de Dirichlet sobre `[0, 1]`). -/
noncomputable def TINT_EXA_00001_dirichlet (x : ℝ) : ℝ :=
  if ∃ q : ℚ, (q : ℝ) = x then 1 else 0

/-- `TINT-PRO-00008` Parte (1) — La función de Dirichlet no es continua en ningún punto
`x₀ ∈ [0, 1]` (relativamente a `[0, 1]`). -/
theorem TINT_PRO_00008_dirichlet_nowhere_continuous :
    ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
      ¬ ContinuousWithinAt TINT_EXA_00001_dirichlet (Set.Icc 0 1) x₀ := by
  intro x₀ hx₀ hcont
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 2) (by norm_num)
  let L : ℝ := max 0 (x₀ - δ / 2)
  let R : ℝ := min 1 (x₀ + δ / 2)
  have hLR : L < R := by
    dsimp only [L, R]
    refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)
    · norm_num
    · linarith [hx₀.1]
    · linarith [hx₀.2]
    · linarith
  obtain ⟨q, hLq, hqR⟩ := exists_rat_btwn hLR
  obtain ⟨w, hw_irr, hLw, hwR⟩ := exists_irrational_btwn hLR
  have hq_Icc : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hLq),
     le_of_lt (lt_of_lt_of_le hqR (min_le_left _ _))⟩
  have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hLw),
     le_of_lt (lt_of_lt_of_le hwR (min_le_left _ _))⟩
  have hq_dist : dist (q : ℝ) x₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    have h1 : x₀ - δ / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hLq
    have h2 : (q : ℝ) < x₀ + δ / 2 := lt_of_lt_of_le hqR (min_le_right _ _)
    constructor <;> linarith
  have hw_dist : dist w x₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    have h1 : x₀ - δ / 2 < w := lt_of_le_of_lt (le_max_right _ _) hLw
    have h2 : w < x₀ + δ / 2 := lt_of_lt_of_le hwR (min_le_right _ _)
    constructor <;> linarith
  have hDq : TINT_EXA_00001_dirichlet (q : ℝ) = 1 := by
    unfold TINT_EXA_00001_dirichlet
    rw [if_pos (⟨q, rfl⟩ : ∃ r : ℚ, (r : ℝ) = (q : ℝ))]
  have hDw : TINT_EXA_00001_dirichlet w = 0 := by
    unfold TINT_EXA_00001_dirichlet
    rw [if_neg]
    rintro ⟨r, hr⟩
    exact hw_irr ⟨r, hr⟩
  have hd1 := hδ_prop hq_Icc hq_dist
  have hd2 := hδ_prop hw_Icc hw_dist
  rw [hDq, Real.dist_eq, abs_lt] at hd1
  rw [hDw, Real.dist_eq, abs_lt] at hd2
  linarith

/-- `TINT-PRO-00008` Parte (2) — La función de Dirichlet no admite ninguna primitiva `G`
derivable en `(0, 1)` (por el teorema de Darboux). -/
theorem TINT_PRO_00008_dirichlet_no_antiderivative :
    ¬ ∃ G : ℝ → ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (TINT_EXA_00001_dirichlet x) x := by
  rintro ⟨G, hG⟩
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (by norm_num : (0 : ℝ) < 1)
  obtain ⟨w, hw_irr, hw0, hw1⟩ := exists_irrational_btwn (by norm_num : (0 : ℝ) < 1)
  have hDq : TINT_EXA_00001_dirichlet (q : ℝ) = 1 := by
    unfold TINT_EXA_00001_dirichlet
    rw [if_pos (⟨q, rfl⟩ : ∃ r : ℚ, (r : ℝ) = (q : ℝ))]
  have hDw : TINT_EXA_00001_dirichlet w = 0 := by
    unfold TINT_EXA_00001_dirichlet
    rw [if_neg]; rintro ⟨r, hr⟩; exact hw_irr ⟨r, hr⟩
  have hne : (q : ℝ) ≠ w := fun h => hw_irr ⟨q, h⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Caso q < w: G'(q) = 1 > 1/2 > 0 = G'(w)
    have hderiv_Icc : ∀ x ∈ Set.Icc (q : ℝ) w,
        HasDerivWithinAt G (TINT_EXA_00001_dirichlet x) (Set.Icc (q : ℝ) w) x := fun x hx =>
      (hG x ⟨lt_of_lt_of_le hq0 hx.1, lt_of_le_of_lt hx.2 hw1⟩).hasDerivWithinAt
    have hma : (1 / 2 : ℝ) < TINT_EXA_00001_dirichlet (q : ℝ) := by rw [hDq]; norm_num
    have hmb : TINT_EXA_00001_dirichlet w < (1 / 2 : ℝ) := by rw [hDw]; norm_num
    obtain ⟨c, _, hc⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt (le_of_lt hlt) hderiv_Icc hma hmb
    unfold TINT_EXA_00001_dirichlet at hc
    split_ifs at hc <;> norm_num at hc
  · -- Caso w < q: G'(w) = 0 < 1/2 < 1 = G'(q)
    have hderiv_Icc : ∀ x ∈ Set.Icc w (q : ℝ),
        HasDerivWithinAt G (TINT_EXA_00001_dirichlet x) (Set.Icc w (q : ℝ)) x := fun x hx =>
      (hG x ⟨lt_of_lt_of_le hw0 hx.1, lt_of_le_of_lt hx.2 hq1⟩).hasDerivWithinAt
    have hma : TINT_EXA_00001_dirichlet w < (1 / 2 : ℝ) := by rw [hDw]; norm_num
    have hmb : (1 / 2 : ℝ) < TINT_EXA_00001_dirichlet (q : ℝ) := by rw [hDq]; norm_num
    obtain ⟨c, _, hc⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt (le_of_lt hgt) hderiv_Icc hma hmb
    unfold TINT_EXA_00001_dirichlet at hc
    split_ifs at hc <;> norm_num at hc

end TratadoIntegracion.Chapter1.BarrowDirichlet
