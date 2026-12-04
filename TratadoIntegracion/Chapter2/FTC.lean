import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter1.BarrowDirichlet
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.AlgebraProperties

/-!
# Capítulo 2 (§2.6) — Teorema Fundamental del Cálculo, integración por partes y cambio de variable

Certificación formal de nivel `lean-structural` sobre `ℝ` para los cuatro
teoremas de la Sección 2.6 del *Tratado de integración* (`TINT-C02 v1.0.0`):

- `TINT-THM-00009` (`Teorema 2.6.1` — TFC I): condición de Lipschitz y continuidad
  uniforme de `F(x) = ∫_a^x f` para `f ∈ ℛ([a, b])`, derivabilidad relativa
  `HasDerivWithinAt F (f x₀) (Set.Icc a b) x₀` en todo punto de continuidad `x₀`,
  y existencia de primitiva en todo `[a, b]` cuando `f` es continua;
- `TINT-THM-00010` (`Teorema 2.6.2` — TFC II): para `f ∈ ℛ([a, b])` y `G` continua
  en `[a, b]` con `HasDerivAt G (f x) x` en `(a, b)`, `∫_a^b f = G(b) - G(a)`;
- `TINT-THM-00011` (`Teorema 2.6.3` — Integración por partes): para `u, v` continuas
  en `[a, b]` con derivadas `f, g ∈ ℛ([a, b])` en `(a, b)`,
  `∫_a^b u · g = evalBar (u · v) a b - ∫_a^b f · v`;
- `TINT-THM-00012` (`Teorema 2.6.4` — Cambio de variable): para `f` continua en
  `[a, b]` y `φ : [c, d] → [a, b]` continua con derivada `g ∈ ℛ([c, d])` en `(c, d)`,
  `∫_c^d (f ∘ φ) · g = ∫_{φ(c)}^{φ(d)} f` (integral orientada).
-/

namespace TratadoIntegracion.Chapter2.FTC

open Filter Topology
open TratadoIntegracion.Chapter1.Exhaustion
open TratadoIntegracion.Chapter1.BarrowDirichlet
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.AlgebraProperties

/-! ## `TINT-THM-00009` — Teorema 2.6.1: Primera parte del Teorema Fundamental del Cálculo (TFC I) -/

/-- `TINT-THM-00009` (Teorema 2.6.1 — TFC I):
(1) `F(x) = ∫_a^x f` es `K`-Lipschitz y uniformemente continua en `[a, b]`;
(2) en todo punto de continuidad `x₀ ∈ [a, b]` de `f`, `F` es derivable en `[a, b]` con `F'(x₀) = f(x₀)`;
(3) si `f` es continua en todo `[a, b]`, entonces `F` es una primitiva de `f` en todo `[a, b]`. -/
theorem TINT_THM_00009_ftc1
    {a b K : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab)
    (hK0 : 0 ≤ K) (hK : ∀ t ∈ Set.Icc a b, |f t| ≤ K) :
    let F : ℝ → ℝ := fun x => TINT_CNV_00001_orientedIntegral f a x
    (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |F x - F y| ≤ K * |x - y|) ∧
    UniformContinuousOn F (Set.Icc a b) ∧
    (∀ x₀ ∈ Set.Icc a b, ContinuousWithinAt f (Set.Icc a b) x₀ →
      HasDerivWithinAt F (f x₀) (Set.Icc a b) x₀) := by
  intro F
  have hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |F x - F y| ≤ K * |x - y| := by
    intro x hx y hy
    have hdiff : F x - F y = TINT_CNV_00001_orientedIntegral f y x := by
      have hchasles := TINT_COR_00003_oriented_add hf ⟨le_rfl, le_of_lt hab⟩ hy hx
      dsimp only [F]
      linarith
    rw [hdiff]
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · rw [TINT_CNV_00001_of_lt f hyx, abs_of_pos (sub_pos.mpr hyx)]
      have hfyx := TINT_PRO_00011_subinterval hf hy.1 hyx hx.2
      have hbd := TINT_PRO_00010_bounds hfyx (fun t ht =>
        abs_le.mp (hK t ⟨le_trans hy.1 ht.1, le_trans ht.2 hx.2⟩))
      rw [abs_le]
      constructor <;> linarith
    · rw [TINT_CNV_00001_self, sub_self, abs_zero, mul_zero]
    · rw [TINT_CNV_00001_swap f y x, abs_neg, TINT_CNV_00001_of_lt f hxy,
          abs_sub_comm, abs_of_pos (sub_pos.mpr hxy)]
      have hfxy := TINT_PRO_00011_subinterval hf hx.1 hxy hy.2
      have hbd := TINT_PRO_00010_bounds hfxy (fun t ht =>
        abs_le.mp (hK t ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩))
      rw [abs_le]
      constructor <;> linarith
  have huc : UniformContinuousOn F (Set.Icc a b) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have hden : 0 < K + 1 := by positivity
    refine ⟨ε / (K + 1), div_pos hε hden, fun x hx y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hlip x hx y hy
    have h2 : K * |x - y| < (K + 1) * (ε / (K + 1)) := by
      have ha := abs_nonneg (x - y)
      have hstep1 : K * |x - y| ≤ (K + 1) * |x - y| := by nlinarith
      have hstep2 : (K + 1) * |x - y| < (K + 1) * (ε / (K + 1)) :=
        mul_lt_mul_of_pos_left hdist hden
      linarith
    have hcan : (K + 1) * (ε / (K + 1)) = ε := by field_simp [ne_of_gt hden]
    linarith
  have hderiv : ∀ x₀ ∈ Set.Icc a b, ContinuousWithinAt f (Set.Icc a b) x₀ →
      HasDerivWithinAt F (f x₀) (Set.Icc a b) x₀ := by
    intro x₀ hx₀ hf_cont
    let 𝒜 := (TINT_COR_00003_riemannAreaFamily hab).toAdmissible hf
    exact TINT_THM_00004_barrow_deriv 𝒜 hx₀ hf_cont
  exact ⟨hlip, huc, hderiv⟩

/-- `TINT-THM-00009` Parte (3) — Existencia de primitiva en todo `[a, b]` para toda
integranda continua `f`. -/
theorem TINT_THM_00009_ftc1_continuous
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    let F : ℝ → ℝ := fun x => TINT_CNV_00001_orientedIntegral f a x
    ContinuousOn F (Set.Icc a b) ∧
    ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (f x) (Set.Icc a b) x := by
  intro F
  have hf_int := (TINT_THM_00008_continuous_integrable hab hf).1
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (f x) (Set.Icc a b) x := by
    intro x hx
    let 𝒜 := (TINT_COR_00003_riemannAreaFamily hab).toAdmissible hf_int
    exact TINT_THM_00004_barrow_deriv 𝒜 hx (hf x hx)
  exact ⟨fun x hx => (hderiv x hx).continuousWithinAt, hderiv⟩

/-! ## `TINT-THM-00010` — Teorema 2.6.2: Segunda parte del Teorema Fundamental del Cálculo (TFC II) -/

/-- Suma telescópica auxiliar sobre una partición `P`. -/
private lemma sum_Ico_sub_ftc (g : ℕ → ℝ) :
    ∀ p q : ℕ, p ≤ q → ∑ m ∈ Finset.Ico p q, (g (m + 1) - g m) = g q - g p := by
  intro p q hpq
  induction q with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0; simp
  | succ q ih =>
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · simp
    · have hle : p ≤ q := by omega
      rw [Finset.sum_Ico_succ_top hle, ih hle]; ring

private lemma telescope_G {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (G : ℝ → ℝ) :
    (∑ k : Fin P.n, (G (P.rightPt k) - G (P.leftPt k))) = G b - G a := by
  let g : ℕ → ℝ := fun m => if h : m < P.n + 1 then G (P.pts ⟨m, h⟩) else G b
  have hsum : (∑ k : Fin P.n, (G (P.rightPt k) - G (P.leftPt k))) =
      ∑ m ∈ Finset.Ico 0 P.n, (g (m + 1) - g m) := by
    refine Finset.sum_nbij (fun k : Fin P.n => k.val) ?_ ?_ ?_ ?_
    · intro k _; rw [Finset.mem_Ico]; exact ⟨Nat.zero_le _, k.isLt⟩
    · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro k _
      dsimp only [TINT_DEF_00003_Partition.rightPt, TINT_DEF_00003_Partition.leftPt, g]
      rw [dif_pos (by omega : k.val + 1 < P.n + 1), dif_pos (by omega : k.val < P.n + 1)]
      rfl
  rw [hsum, sum_Ico_sub_ftc g 0 P.n (Nat.zero_le _)]
  dsimp only [g]
  rw [dif_pos (Nat.lt_succ_self P.n), dif_pos (Nat.succ_pos P.n)]
  have hlast : (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n := rfl
  have hzero : (⟨0, Nat.succ_pos P.n⟩ : Fin (P.n + 1)) = 0 := rfl
  rw [hlast, hzero, P.pts_last, P.pts_zero]

/-- `TINT-THM-00010` (Teorema 2.6.2 — TFC II):
si `f ∈ ℛ([a, b])` y `G` es continua en `[a, b]` con `G'(x) = f(x)` en `(a, b)`, entonces
`∫_a^b f = evalBar G a b = G(b) - G(a)`. -/
theorem TINT_THM_00010_ftc2
    {a b : ℝ} {hab : a < b} {f G : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab)
    (hGc : ContinuousOn G (Set.Icc a b))
    (hGd : ∀ x ∈ Set.Ioo a b, HasDerivAt G (f x) x) :
    TINT_NOT_00002_integral hab f = TINT_NOT_00001_evalBar G a b := by
  obtain ⟨m, M, hbd⟩ := hf.1
  have hsand : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00004_lowerSum f P ≤ G b - G a ∧ G b - G a ≤ TINT_DEF_00004_upperSum f P := by
    intro P
    have hterm : ∀ k : Fin P.n,
        TINT_DEF_00004_subInf f P k * P.width k ≤ G (P.rightPt k) - G (P.leftPt k) ∧
        G (P.rightPt k) - G (P.leftPt k) ≤ TINT_DEF_00004_subSup f P k * P.width k := by
      intro k
      have hsub := P.subinterval_subset_Icc k
      have hGc_k : ContinuousOn G (Set.Icc (P.leftPt k) (P.rightPt k)) := hGc.mono hsub
      have hGd_k : ∀ x ∈ Set.Ioo (P.leftPt k) (P.rightPt k), HasDerivAt G (f x) x := by
        intro x hx
        have hL : a ≤ P.leftPt k := (P.subset_Icc _ (P.pts_mem k.castSucc)).1
        have hR : P.rightPt k ≤ b := (P.subset_Icc _ (P.pts_mem k.succ)).2
        exact hGd x ⟨lt_of_le_of_lt hL hx.1, lt_of_lt_of_le hx.2 hR⟩
      obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope G f (P.leftPt_lt_rightPt k) hGc_k hGd_k
      have hξ_cc : ξ ∈ Set.Icc (P.leftPt k) (P.rightPt k) := ⟨le_of_lt hξ_oo.1, le_of_lt hξ_oo.2⟩
      have hGdiff : G (P.rightPt k) - G (P.leftPt k) = f ξ * P.width k := by
        have hw : P.width k ≠ 0 := ne_of_gt (P.width_pos k)
        change G (P.rightPt k) - G (P.leftPt k) = f ξ * (P.rightPt k - P.leftPt k)
        have h1 : (G (P.rightPt k) - G (P.leftPt k)) / (P.rightPt k - P.leftPt k) = f ξ := hξ_eq.symm
        exact (div_eq_iff hw).mp h1
      have hlo : TINT_DEF_00004_subInf f P k ≤ f ξ := by
        refine csInf_le ⟨m, ?_⟩ ⟨ξ, hξ_cc, rfl⟩
        rintro _ ⟨t, ht, rfl⟩; exact (hbd t (hsub ht)).1
      have hhi : f ξ ≤ TINT_DEF_00004_subSup f P k := by
        refine le_csSup ⟨M, ?_⟩ ⟨ξ, hξ_cc, rfl⟩
        rintro _ ⟨t, ht, rfl⟩; exact (hbd t (hsub ht)).2
      rw [hGdiff]
      exact ⟨mul_le_mul_of_nonneg_right hlo (le_of_lt (P.width_pos k)),
             mul_le_mul_of_nonneg_right hhi (le_of_lt (P.width_pos k))⟩
    have hlo_sum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => (hterm k).1)
    have hhi_sum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => (hterm k).2)
    rw [telescope_G P G] at hlo_sum hhi_sum
    exact ⟨hlo_sum, hhi_sum⟩
  have hle1 : TINT_DEF_00005_lowerIntegral hab f ≤ G b - G a := by
    unfold TINT_DEF_00005_lowerIntegral
    refine csSup_le ⟨TINT_DEF_00004_lowerSum f (TINT_LEM_00003_equidistant hab 1 le_rfl),
      TINT_LEM_00003_equidistant hab 1 le_rfl, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    exact (hsand P).1
  have hle2 : G b - G a ≤ TINT_DEF_00005_upperIntegral hab f := by
    unfold TINT_DEF_00005_upperIntegral
    refine le_csInf ⟨TINT_DEF_00004_upperSum f (TINT_LEM_00003_equidistant hab 1 le_rfl),
      TINT_LEM_00003_equidistant hab 1 le_rfl, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    exact (hsand P).2
  have heq : TINT_DEF_00005_lowerIntegral hab f = TINT_DEF_00005_upperIntegral hab f := hf.2
  dsimp only [TINT_NOT_00002_integral, TINT_NOT_00001_evalBar]
  linarith

/-! ## `TINT-THM-00011` — Teorema 2.6.3: Integración por partes -/

/-- `TINT-THM-00011` (Teorema 2.6.3 — Integración por partes):
si `u, v` son continuas en `[a, b]` con derivadas `f, g ∈ ℛ([a, b])` en `(a, b)`, entonces
`u · g, f · v ∈ ℛ([a, b])` y `∫_a^b u · g = evalBar (u · v) a b - ∫_a^b f · v`. -/
theorem TINT_THM_00011_integration_by_parts
    {a b : ℝ} {hab : a < b} {u v f g : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) (hg : g ∈ TINT_NOT_00002_RiemannSet hab)
    (hud : ∀ x ∈ Set.Ioo a b, HasDerivAt u (f x) x)
    (hvd : ∀ x ∈ Set.Ioo a b, HasDerivAt v (g x) x) :
    (fun x => u x * g x) ∈ TINT_NOT_00002_RiemannSet hab ∧
    (fun x => f x * v x) ∈ TINT_NOT_00002_RiemannSet hab ∧
    TINT_NOT_00002_integral hab (fun x => u x * g x) =
      TINT_NOT_00001_evalBar (fun x => u x * v x) a b -
        TINT_NOT_00002_integral hab (fun x => f x * v x) := by
  have hu_int := (TINT_THM_00008_continuous_integrable hab hu).1
  have hv_int := (TINT_THM_00008_continuous_integrable hab hv).1
  have hug_int := TINT_PRO_00010_mul hu_int hg
  have hfv_int := TINT_PRO_00010_mul hf hv_int
  have hsum := TINT_PRO_00010_add hfv_int hug_int
  have hG_cont : ContinuousOn (fun x => u x * v x) (Set.Icc a b) := hu.mul hv
  have hG_deriv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t => u t * v t) (f x * v x + u x * g x) x := fun x hx =>
    (hud x hx).mul (hvd x hx)
  have hftc := TINT_THM_00010_ftc2 hsum.1 hG_cont hG_deriv
  refine ⟨hug_int, hfv_int, ?_⟩
  linarith [hsum.2, hftc]

/-! ## `TINT-THM-00012` — Teorema 2.6.4: Cambio de variable -/

/-- `TINT-THM-00012` (Teorema 2.6.4 — Cambio de variable en la integral de Riemann–Darboux):
si `φ : [c, d] → [a, b]` es continua en `[c, d]` con derivada `g ∈ ℛ([c, d])` en `(c, d)`,
y `f` es continua en `[a, b]`, entonces `(f ∘ φ) · g ∈ ℛ([c, d])` y
`∫_c^d f(φ(t)) g(t) dt = ∫_{φ(c)}^{φ(d)} f` (integral orientada). -/
theorem TINT_THM_00012_change_of_variables
    {a b c d : ℝ} {hab : a < b} {hcd : c < d} {φ g f : ℝ → ℝ}
    (hφc : ContinuousOn φ (Set.Icc c d))
    (hφ_maps : Set.MapsTo φ (Set.Icc c d) (Set.Icc a b))
    (hg : g ∈ TINT_NOT_00002_RiemannSet hcd)
    (hφd : ∀ t ∈ Set.Ioo c d, HasDerivAt φ (g t) t)
    (hf : ContinuousOn f (Set.Icc a b)) :
    (fun t => f (φ t) * g t) ∈ TINT_NOT_00002_RiemannSet hcd ∧
    TINT_NOT_00002_integral hcd (fun t => f (φ t) * g t) =
      TINT_CNV_00001_orientedIntegral f (φ c) (φ d) := by
  have hfφ_cont : ContinuousOn (fun t => f (φ t)) (Set.Icc c d) := hf.comp hφc hφ_maps
  have hfφ_int := (TINT_THM_00008_continuous_integrable hcd hfφ_cont).1
  have hprod_int := TINT_PRO_00010_mul hfφ_int hg
  have hf_int := (TINT_THM_00008_continuous_integrable hab hf).1
  let F : ℝ → ℝ := fun x => TINT_CNV_00001_orientedIntegral f a x
  have hF := TINT_THM_00009_ftc1_continuous (hab := hab) hf
  let H : ℝ → ℝ := fun t => F (φ t)
  have hHc : ContinuousOn H (Set.Icc c d) := hF.1.comp hφc hφ_maps
  have hHd : ∀ t ∈ Set.Ioo c d, HasDerivAt H (f (φ t) * g t) t := by
    intro t ht
    have ht_cc : t ∈ Set.Icc c d := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hFd : HasDerivWithinAt F (f (φ t)) (Set.Icc a b) (φ t) :=
      hF.2 (φ t) (hφ_maps ht_cc)
    have hφw : HasDerivWithinAt φ (g t) (Set.Ioo c d) t := (hφd t ht).hasDerivWithinAt
    have hmaps_oo : Set.MapsTo φ (Set.Ioo c d) (Set.Icc a b) :=
      hφ_maps.mono_left Set.Ioo_subset_Icc_self
    have hcomp : HasDerivWithinAt H (f (φ t) * g t) (Set.Ioo c d) t :=
      HasDerivWithinAt.comp t hFd hφw hmaps_oo
    exact hcomp.hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
  have hftc := TINT_THM_00010_ftc2 hprod_int hHc hHd
  have hφc_mem : φ c ∈ Set.Icc a b := hφ_maps ⟨le_rfl, le_of_lt hcd⟩
  have hφd_mem : φ d ∈ Set.Icc a b := hφ_maps ⟨le_of_lt hcd, le_rfl⟩
  have hchasles := TINT_COR_00003_oriented_add hf_int ⟨le_rfl, le_of_lt hab⟩ hφc_mem hφd_mem
  refine ⟨hprod_int, ?_⟩
  dsimp only [TINT_NOT_00001_evalBar, H, F] at hftc
  linarith

end TratadoIntegracion.Chapter2.FTC
