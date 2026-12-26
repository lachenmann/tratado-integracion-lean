import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.RiemannEquiv
import TratadoIntegracion.Chapter13.CousinGauge

/-!
# Capítulo 13 (§§13.3 y 13.5) — Integral de Henstock–Kurzweil, criterio de Cauchy, Henstock–Saks y continuidad

Certificación formal de nivel `lean-structural` sobre `ℝ` (100 % `choice-use: none`)
para los seis resultados de las Secciones 13.3 y 13.5 del *Tratado de integración*
(`TINT-C13 v1.0.0`):

- `TINT-DEF-00054` (`Definición 13.3.1`): integral de Henstock–Kurzweil y convención degenerada;
- `TINT-PRO-00062` (`Proposición 13.3.2`): unicidad, linealidad, monotonía y extensión de Riemann;
- `TINT-THM-00068` (`Teorema 13.3.3`): criterio de Cauchy sin elección numerable;
- `TINT-PRO-00063` (`Proposición 13.3.4`): aditividad en subintervalos y restricción;
- `TINT-LEM-00018` (`Lema 13.5.1`): lema de Henstock–Saks (global y absoluto);
- `TINT-THM-00069` (`Teorema 13.5.2`): continuidad de la integral indefinida y TFC I en
  puntos de continuidad.
-/

namespace TratadoIntegracion.Chapter13.HKIntegralBasic

open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.RiemannEquiv
open TratadoIntegracion.Chapter13.CousinGauge

/-! ## `TINT-DEF-00054` — Definición 13.3.1: La integral de Henstock–Kurzweil -/

/-- `TINT-DEF-00054` — Relación `f` es Henstock–Kurzweil integrable en `[a, b]` con valor `A`
(incluyendo la convención degenerada `a = b → A = 0`). -/
def TINT_DEF_00054_HasHKIntegral (a b : ℝ) (f : ℝ → ℝ) (A : ℝ) : Prop :=
  if hab : a < b then
    ∀ ε > 0, ∃ δ, TINT_DEF_00053_IsGauge a b δ ∧
      ∀ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
        TINT_DEF_00053_IsDeltaFine δ P tag →
          |TINT_DEF_00003_riemannSum f P tag - A| < ε
  else a = b ∧ A = 0

/-- `TINT-DEF-00054` — Predicado `f ∈ ℋ𝒦([a, b])`. -/
def TINT_DEF_00054_HKIntegrable (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, TINT_DEF_00054_HasHKIntegral a b f A

open Classical in
/-- `TINT-DEF-00054` — Valor canónico `ℋ𝒦∫_a^b f` (con valor `0` si `a = b` o fuera del dominio). -/
noncomputable def TINT_DEF_00054_hkIntegral (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  if h : TINT_DEF_00054_HKIntegrable a b f then h.choose else 0

lemma TINT_DEF_00054_hkIntegrable_self (a : ℝ) (f : ℝ → ℝ) :
    TINT_DEF_00054_HKIntegrable a a f :=
  ⟨0, by simp [TINT_DEF_00054_HasHKIntegral]⟩

@[simp]
lemma TINT_DEF_00054_hkIntegral_self (a : ℝ) (f : ℝ → ℝ) :
    TINT_DEF_00054_hkIntegral a a f = 0 := by
  have h := TINT_DEF_00054_hkIntegrable_self a f
  unfold TINT_DEF_00054_hkIntegral
  rw [dif_pos h]
  have hs := h.choose_spec
  simp [TINT_DEF_00054_HasHKIntegral] at hs
  exact hs

/-! ## `TINT-PRO-00062` — Proposición 13.3.2: Unicidad, linealidad, monotonía y extensión de Riemann -/

/-- `TINT-PRO-00062` Parte (1) — Unicidad de la integral de Henstock–Kurzweil. -/
theorem TINT_PRO_00062_unique {a b : ℝ} {f : ℝ → ℝ} {A₁ A₂ : ℝ}
    (h1 : TINT_DEF_00054_HasHKIntegral a b f A₁)
    (h2 : TINT_DEF_00054_HasHKIntegral a b f A₂) :
    A₁ = A₂ := by
  by_cases hab : a < b
  · simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab] at h1 h2
    by_contra hne
    have hpos : 0 < |A₁ - A₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ₁, hδ₁, hs₁⟩ := h1 (|A₁ - A₂| / 2) (half_pos hpos)
    obtain ⟨δ₂, hδ₂, hs₂⟩ := h2 (|A₁ - A₂| / 2) (half_pos hpos)
    let δ : ℝ → ℝ := fun t => min (δ₁ t) (δ₂ t)
    have hδ : TINT_DEF_00053_IsGauge a b δ :=
      (TINT_PRO_00061_gauge_min_and_mono (hab := hab) (δ' := δ₁) (δ := δ₁)).1 hδ₁ hδ₂
    obtain ⟨P, tag, hfine⟩ := TINT_THM_00067_cousin_lemma hab hδ
    have hf₁ : TINT_DEF_00053_IsDeltaFine δ₁ P tag :=
      ((TINT_PRO_00061_gauge_min_and_mono (hab := hab) (δ₁ := δ₁) (δ₂ := δ₂)).2 (fun t _ => min_le_left _ _)).1 P tag hfine
    have hf₂ : TINT_DEF_00053_IsDeltaFine δ₂ P tag :=
      ((TINT_PRO_00061_gauge_min_and_mono (hab := hab) (δ₁ := δ₁) (δ₂ := δ₂)).2 (fun t _ => min_le_right _ _)).1 P tag hfine
    have hA₁ := hs₁ P tag hf₁
    have hA₂ := hs₂ P tag hf₂
    have htri : |A₁ - A₂| ≤
        |TINT_DEF_00003_riemannSum f P tag - A₁| +
        |TINT_DEF_00003_riemannSum f P tag - A₂| := by
      have hsym : |TINT_DEF_00003_riemannSum f P tag - A₁| =
          |A₁ - TINT_DEF_00003_riemannSum f P tag| := abs_sub_comm _ _
      rw [hsym]
      simpa [sub_add_sub_cancel] using
        abs_add_le (A₁ - TINT_DEF_00003_riemannSum f P tag)
          (TINT_DEF_00003_riemannSum f P tag - A₂)
    linarith
  · simp only [TINT_DEF_00054_HasHKIntegral, dif_neg hab] at h1 h2
    linarith

lemma TINT_DEF_00054_hkIntegral_spec {a b : ℝ} {f : ℝ → ℝ}
    (h : TINT_DEF_00054_HKIntegrable a b f) :
    TINT_DEF_00054_HasHKIntegral a b f (TINT_DEF_00054_hkIntegral a b f) := by
  unfold TINT_DEF_00054_hkIntegral
  rw [dif_pos h]
  exact h.choose_spec

lemma TINT_DEF_00054_hkIntegral_eq {a b : ℝ} {f : ℝ → ℝ} {A : ℝ}
    (h : TINT_DEF_00054_HasHKIntegral a b f A) :
    TINT_DEF_00054_hkIntegral a b f = A :=
  TINT_PRO_00062_unique (TINT_DEF_00054_hkIntegral_spec ⟨A, h⟩) h

/-- `TINT-PRO-00062` Parte (2a) — Linealidad de la integral de Henstock–Kurzweil. -/
theorem TINT_PRO_00062_linearity {a b α β : ℝ} {f g : ℝ → ℝ} {A B : ℝ}
    (hf : TINT_DEF_00054_HasHKIntegral a b f A)
    (hg : TINT_DEF_00054_HasHKIntegral a b g B) :
    TINT_DEF_00054_HasHKIntegral a b (fun x => α * f x + β * g x) (α * A + β * B) := by
  by_cases hab : a < b
  · simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab] at hf hg ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, hs₁⟩ := hf (ε / (2 * (|α| + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hs₂⟩ := hg (ε / (2 * (|β| + 1))) (by positivity)
    let δ : ℝ → ℝ := fun t => min (δ₁ t) (δ₂ t)
    refine ⟨δ, (TINT_PRO_00061_gauge_min_and_mono (hab := hab) (δ' := δ₁) (δ := δ₁)).1 hδ₁ hδ₂, fun P tag hfine => ?_⟩
    have hf₁ := ((TINT_PRO_00061_gauge_min_and_mono (hab := hab) (δ₁ := δ₁) (δ₂ := δ₂)).2 (fun t _ => min_le_left _ _)).1 P tag hfine
    have hf₂ := ((TINT_PRO_00061_gauge_min_and_mono (hab := hab) (δ₁ := δ₁) (δ₂ := δ₂)).2 (fun t _ => min_le_right _ _)).1 P tag hfine
    have hsum : TINT_DEF_00003_riemannSum (fun x => α * f x + β * g x) P tag =
        α * TINT_DEF_00003_riemannSum f P tag + β * TINT_DEF_00003_riemannSum g P tag := by
      unfold TINT_DEF_00003_riemannSum
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have h1 := hs₁ P tag hf₁
    have h2 := hs₂ P tag hf₂
    have hb₁ : |α| * |TINT_DEF_00003_riemannSum f P tag - A| < ε / 2 := by
      calc |α| * |TINT_DEF_00003_riemannSum f P tag - A|
          ≤ |α| * (ε / (2 * (|α| + 1))) := mul_le_mul_of_nonneg_left (le_of_lt h1) (abs_nonneg α)
        _ < (|α| + 1) * (ε / (2 * (|α| + 1))) := by
            apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [show |α| + 1 ≠ 0 by positivity]
    have hb₂ : |β| * |TINT_DEF_00003_riemannSum g P tag - B| < ε / 2 := by
      calc |β| * |TINT_DEF_00003_riemannSum g P tag - B|
          ≤ |β| * (ε / (2 * (|β| + 1))) := mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg β)
        _ < (|β| + 1) * (ε / (2 * (|β| + 1))) := by
            apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [show |β| + 1 ≠ 0 by positivity]
    have hrew : α * TINT_DEF_00003_riemannSum f P tag + β * TINT_DEF_00003_riemannSum g P tag -
        (α * A + β * B) =
        α * (TINT_DEF_00003_riemannSum f P tag - A) +
        β * (TINT_DEF_00003_riemannSum g P tag - B) := by ring
    rw [hsum, hrew]
    calc |α * (TINT_DEF_00003_riemannSum f P tag - A) +
          β * (TINT_DEF_00003_riemannSum g P tag - B)|
        ≤ |α * (TINT_DEF_00003_riemannSum f P tag - A)| +
          |β * (TINT_DEF_00003_riemannSum g P tag - B)| := abs_add_le _ _
      _ = |α| * |TINT_DEF_00003_riemannSum f P tag - A| +
          |β| * |TINT_DEF_00003_riemannSum g P tag - B| := by rw [abs_mul, abs_mul]
      _ < ε / 2 + ε / 2 := add_lt_add hb₁ hb₂
      _ = ε := by ring
  · simp only [TINT_DEF_00054_HasHKIntegral, dif_neg hab] at hf hg ⊢
    exact ⟨hf.1, by rw [hf.2, hg.2]; ring⟩

/-- Función nula es HK-integrable con integral `0`. -/
lemma TINT_PRO_00062_zero {a b : ℝ} (hab : a ≤ b) :
    TINT_DEF_00054_HasHKIntegral a b (fun _ => 0) 0 := by
  by_cases hlt : a < b
  · simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hlt]
    intro ε hε
    refine ⟨fun _ => 1, fun _ _ => zero_lt_one, fun P tag _ => ?_⟩
    simp [TINT_DEF_00003_riemannSum, hε]
  · simp only [TINT_DEF_00054_HasHKIntegral, dif_neg hlt]
    exact ⟨le_antisymm hab (le_of_not_gt hlt), trivial⟩

/-- `TINT-PRO-00062` Parte (2b) — Monotonía de la integral de Henstock–Kurzweil. -/
theorem TINT_PRO_00062_mono {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ g x)
    (hf : TINT_DEF_00054_HKIntegrable a b f)
    (hg : TINT_DEF_00054_HKIntegrable a b g) :
    TINT_DEF_00054_hkIntegral a b f ≤ TINT_DEF_00054_hkIntegral a b g := by
  by_cases hlt : a < b
  · have hsub : TINT_DEF_00054_HasHKIntegral a b (fun x => g x - f x)
        (TINT_DEF_00054_hkIntegral a b g - TINT_DEF_00054_hkIntegral a b f) := by
      have hlin := TINT_PRO_00062_linearity (α := 1) (β := -1)
        (TINT_DEF_00054_hkIntegral_spec hg) (TINT_DEF_00054_hkIntegral_spec hf)
      simpa [sub_eq_add_neg] using hlin
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hlt] at hsub
    suffices hnn : 0 ≤ TINT_DEF_00054_hkIntegral a b g - TINT_DEF_00054_hkIntegral a b f by linarith
    by_contra hneg
    push Not at hneg
    set H := TINT_DEF_00054_hkIntegral a b g - TINT_DEF_00054_hkIntegral a b f
    obtain ⟨δ, hδ, hs⟩ := hsub (-H) (by linarith)
    obtain ⟨P, tag, hfine⟩ := TINT_THM_00067_cousin_lemma hlt hδ
    have hRnn : 0 ≤ TINT_DEF_00003_riemannSum (fun x => g x - f x) P tag := by
      refine Finset.sum_nonneg (fun k _ => mul_nonneg ?_ (le_of_lt (P.width_pos k)))
      have hk := hle (tag.ξ k) (P.subinterval_subset_Icc k (tag.mem_sub k))
      linarith
    have hcl := hs P tag hfine
    rw [abs_lt] at hcl
    linarith
  · have heq : a = b := le_antisymm hab (le_of_not_gt hlt)
    subst heq
    simp

/-- `TINT-PRO-00062` Parte (3) — Extensión fiel de la integral de Riemann–Darboux. -/
theorem TINT_PRO_00062_extends_riemann {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) :
    TINT_DEF_00054_HKIntegrable a b f ∧
    TINT_DEF_00054_hkIntegral a b f = TINT_NOT_00002_integral hab f := by
  have hhas : TINT_DEF_00054_HasHKIntegral a b f (TINT_NOT_00002_integral hab f) := by
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab]
    intro ε hε
    obtain ⟨r, hr, hspec⟩ := (TINT_THM_00007_darboux_iff_riemann hab f
      (TINT_NOT_00002_integral hab f)).mp ⟨hf, rfl⟩ ε hε
    refine ⟨fun _ => r / 2, fun _ _ => half_pos hr, fun P tag hfine => ?_⟩
    have hmesh : P.mesh < r := by
      have hm := ((TINT_PRO_00061_const_vs_variable_mesh (hab := hab)).1 (r / 2) (half_pos hr) P tag).2 hfine
      linarith
    exact hspec P tag hmesh
  exact ⟨⟨_, hhas⟩, TINT_DEF_00054_hkIntegral_eq hhas⟩

/-- Constante es HK-integrable con valor `c * (b - a)`. -/
lemma TINT_PRO_00062_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    TINT_DEF_00054_HasHKIntegral a b (fun _ => c) (c * (b - a)) := by
  by_cases hlt : a < b
  · simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hlt]
    intro ε hε
    refine ⟨fun _ => 1, fun _ _ => zero_lt_one, fun P tag _ => ?_⟩
    have hsum : TINT_DEF_00003_riemannSum (fun _ => c) P tag = c * (b - a) := by
      unfold TINT_DEF_00003_riemannSum
      rw [← Finset.mul_sum, TINT_LEM_00003_sum_widths P]
    rw [hsum, sub_self, abs_zero]
    exact hε
  · have heq : a = b := le_antisymm hab (le_of_not_gt hlt)
    subst heq
    simp [TINT_DEF_00054_HasHKIntegral]

/-! ## `TINT-THM-00068` — Teorema 13.3.3: Criterio de Cauchy sin elección numerable -/

/-- `TINT-THM-00068` (Teorema 13.3.3 — Criterio de Cauchy para `ℋ𝒦`, `choice-use: none`):
demostrado tomando `A = sSup {sInf Σ(δ) | δ ∈ 𝒢}` sobre toda la familia de calibres
con conjunto de sumas acotado. -/
theorem TINT_THM_00068_cauchy_criterion {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    TINT_DEF_00054_HKIntegrable a b f ↔
      ∀ ε > 0, ∃ δ, TINT_DEF_00053_IsGauge a b δ ∧
        ∀ (P₁ : TINT_DEF_00003_Partition a b hab) (tag₁ : TINT_DEF_00003_Tag P₁)
          (P₂ : TINT_DEF_00003_Partition a b hab) (tag₂ : TINT_DEF_00003_Tag P₂),
          TINT_DEF_00053_IsDeltaFine δ P₁ tag₁ →
          TINT_DEF_00053_IsDeltaFine δ P₂ tag₂ →
          |TINT_DEF_00003_riemannSum f P₁ tag₁ - TINT_DEF_00003_riemannSum f P₂ tag₂| < ε := by
  constructor
  · rintro ⟨A, hA⟩ ε hε
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab] at hA
    obtain ⟨δ, hδ, hs⟩ := hA (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun P₁ tag₁ P₂ tag₂ hf₁ hf₂ => ?_⟩
    have h1 := hs P₁ tag₁ hf₁
    have h2 := hs P₂ tag₂ hf₂
    have htri : |TINT_DEF_00003_riemannSum f P₁ tag₁ - TINT_DEF_00003_riemannSum f P₂ tag₂| ≤
        |TINT_DEF_00003_riemannSum f P₁ tag₁ - A| +
        |TINT_DEF_00003_riemannSum f P₂ tag₂ - A| := by
      have hsym : |TINT_DEF_00003_riemannSum f P₂ tag₂ - A| =
          |A - TINT_DEF_00003_riemannSum f P₂ tag₂| := abs_sub_comm _ _
      rw [hsym]
      simpa [sub_add_sub_cancel] using
        abs_add_le (TINT_DEF_00003_riemannSum f P₁ tag₁ - A)
          (A - TINT_DEF_00003_riemannSum f P₂ tag₂)
    linarith
  · intro hC
    let Sigma : (ℝ → ℝ) → Set ℝ := fun δ =>
      {s | ∃ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
        TINT_DEF_00053_IsDeltaFine δ P tag ∧ TINT_DEF_00003_riemannSum f P tag = s}
    let G : Set (ℝ → ℝ) := {δ | TINT_DEF_00053_IsGauge a b δ ∧ BddBelow (Sigma δ) ∧ BddAbove (Sigma δ)}
    have hSigma_ne : ∀ δ, TINT_DEF_00053_IsGauge a b δ → (Sigma δ).Nonempty := by
      intro δ hδ
      obtain ⟨P, tag, hf⟩ := TINT_THM_00067_cousin_lemma hab hδ
      exact ⟨_, P, tag, hf, rfl⟩

    have hcauchy_mem_G : ∀ {η : ℝ} {δ : ℝ → ℝ}, 0 < η → TINT_DEF_00053_IsGauge a b δ →
        (∀ (P₁ : TINT_DEF_00003_Partition a b hab) (tag₁ : TINT_DEF_00003_Tag P₁)
           (P₂ : TINT_DEF_00003_Partition a b hab) (tag₂ : TINT_DEF_00003_Tag P₂),
           TINT_DEF_00053_IsDeltaFine δ P₁ tag₁ → TINT_DEF_00053_IsDeltaFine δ P₂ tag₂ →
           |TINT_DEF_00003_riemannSum f P₁ tag₁ - TINT_DEF_00003_riemannSum f P₂ tag₂| < η) →
        δ ∈ G := by
      intro η δ _ hδ hcl
      obtain ⟨s0, P0, tag0, hf0, rfl⟩ := hSigma_ne δ hδ
      refine ⟨hδ, ⟨TINT_DEF_00003_riemannSum f P0 tag0 - η, ?_⟩,
                  ⟨TINT_DEF_00003_riemannSum f P0 tag0 + η, ?_⟩⟩
      · rintro _ ⟨P, tag, hf, rfl⟩
        have h := hcl P tag P0 tag0 hf hf0; rw [abs_lt] at h; linarith
      · rintro _ ⟨P, tag, hf, rfl⟩
        have h := hcl P tag P0 tag0 hf hf0; rw [abs_lt] at h; linarith
    obtain ⟨δ0, hδ0, hcl0⟩ := hC 1 zero_lt_one
    have hG_ne : G.Nonempty := ⟨δ0, hcauchy_mem_G zero_lt_one hδ0 hcl0⟩
    have huv_le : ∀ δ₁ ∈ G, ∀ δ₂ ∈ G, sInf (Sigma δ₁) ≤ sSup (Sigma δ₂) := by
      intro δ₁ h1 δ₂ h2
      let δ := fun t => min (δ₁ t) (δ₂ t)
      have hδ : TINT_DEF_00053_IsGauge a b δ :=
        (TINT_PRO_00061_gauge_min_and_mono (hab := hab) (δ' := δ₁) (δ := δ₁)).1 h1.1 h2.1
      obtain ⟨P, tag, hf⟩ := TINT_THM_00067_cousin_lemma hab hδ
      have hf₁ := ((TINT_PRO_00061_gauge_min_and_mono (hab := hab) (δ₁ := δ₁) (δ₂ := δ₂)).2 (fun t _ => min_le_left _ _)).1 P tag hf
      have hf₂ := ((TINT_PRO_00061_gauge_min_and_mono (hab := hab) (δ₁ := δ₁) (δ₂ := δ₂)).2 (fun t _ => min_le_right _ _)).1 P tag hf
      have hm₁ : TINT_DEF_00003_riemannSum f P tag ∈ Sigma δ₁ := ⟨P, tag, hf₁, rfl⟩
      have hm₂ : TINT_DEF_00003_riemannSum f P tag ∈ Sigma δ₂ := ⟨P, tag, hf₂, rfl⟩
      exact le_trans (csInf_le h1.2.1 hm₁) (le_csSup h2.2.2 hm₂)
    let U : Set ℝ := (fun δ => sInf (Sigma δ)) '' G
    have hU_ne : U.Nonempty := hG_ne.image _
    have hU_bdd : ∀ δ₂ ∈ G, sSup (Sigma δ₂) ∈ upperBounds U := by
      intro δ₂ h2
      rintro _ ⟨δ₁, h1, rfl⟩
      exact huv_le δ₁ h1 δ₂ h2
    have hU_bddAbove : BddAbove U := by
      obtain ⟨δ₂, h2⟩ := hG_ne
      exact ⟨sSup (Sigma δ₂), hU_bdd δ₂ h2⟩
    let A := sSup U
    have hA_between : ∀ δ ∈ G, sInf (Sigma δ) ≤ A ∧ A ≤ sSup (Sigma δ) := by
      intro δ hδG
      exact ⟨le_csSup hU_bddAbove ⟨δ, hδG, rfl⟩, csSup_le hU_ne (hU_bdd δ hδG)⟩
    refine ⟨A, ?_⟩
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab]
    intro ε hε
    obtain ⟨δ, hδ, hcl⟩ := hC (ε / 2) (half_pos hε)
    have hδG : δ ∈ G := hcauchy_mem_G (half_pos hε) hδ hcl
    have hAB := hA_between δ hδG
    refine ⟨δ, hδ, fun P tag hf => ?_⟩
    have hlo : TINT_DEF_00003_riemannSum f P tag - ε / 2 ≤ sInf (Sigma δ) := by
      refine le_csInf (hSigma_ne δ hδ) ?_
      rintro _ ⟨Q, tagQ, hfQ, rfl⟩
      have h := hcl Q tagQ P tag hfQ hf; rw [abs_lt] at h; linarith
    have hhi : sSup (Sigma δ) ≤ TINT_DEF_00003_riemannSum f P tag + ε / 2 := by
      refine csSup_le (hSigma_ne δ hδ) ?_
      rintro _ ⟨Q, tagQ, hfQ, rfl⟩
      have h := hcl Q tagQ P tag hfQ hf; rw [abs_lt] at h; linarith
    rw [abs_lt]
    constructor <;> linarith

/-! ## `TINT-PRO-00063` — Proposición 13.3.4: Aditividad en subintervalos y restricción -/

/-- `TINT-PRO-00063` — Aditividad en subintervalos para `a < c < b`. -/
theorem TINT_PRO_00063_interval_additivity {a c b : ℝ} (hac : a < c) (hcb : c < b) (f : ℝ → ℝ) :
    (TINT_DEF_00054_HKIntegrable a b f ↔
      TINT_DEF_00054_HKIntegrable a c f ∧ TINT_DEF_00054_HKIntegrable c b f) ∧
    (TINT_DEF_00054_HKIntegrable a b f →
      TINT_DEF_00054_hkIntegral a b f =
        TINT_DEF_00054_hkIntegral a c f + TINT_DEF_00054_hkIntegral c b f) := by
  have hab : a < b := lt_trans hac hcb
  have hrev : ∀ {A₁ A₂ : ℝ},
      TINT_DEF_00054_HasHKIntegral a c f A₁ →
      TINT_DEF_00054_HasHKIntegral c b f A₂ →
      TINT_DEF_00054_HasHKIntegral a b f (A₁ + A₂) := by
    intro A₁ A₂ h₁ h₂
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hac, dif_pos hcb, dif_pos hab] at h₁ h₂ ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, hs₁⟩ := h₁ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hs₂⟩ := h₂ (ε / 2) (half_pos hε)
    let δ : ℝ → ℝ := fun t =>
      if t < c then min (δ₁ t) (c - t)
      else if t = c then min (δ₁ c) (δ₂ c)
      else min (δ₂ t) (t - c)
    have hδ_gauge : TINT_DEF_00053_IsGauge a b δ := by
      intro t ht
      dsimp only [δ]
      by_cases hlt : t < c
      · rw [if_pos hlt]; exact lt_min (hδ₁ t ⟨ht.1, le_of_lt hlt⟩) (by linarith)
      · rw [if_neg hlt]
        by_cases heq : t = c
        · rw [if_pos heq]
          exact lt_min (hδ₁ c ⟨le_of_lt hac, le_rfl⟩) (hδ₂ c ⟨le_rfl, le_of_lt hcb⟩)
        · rw [if_neg heq]
          have hgt : c < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          exact lt_min (hδ₂ t ⟨le_of_lt hgt, ht.2⟩) (by linarith)
    have hle_δ₁ : ∀ t ∈ Set.Icc a c, δ t ≤ δ₁ t := by
      intro t ht
      dsimp only [δ]
      by_cases hlt : t < c
      · rw [if_pos hlt]; exact min_le_left _ _
      · have heq : t = c := le_antisymm ht.2 (le_of_not_gt hlt)
        rw [if_neg hlt, if_pos heq, heq]; exact min_le_left _ _
    have hle_δ₂ : ∀ t ∈ Set.Icc c b, δ t ≤ δ₂ t := by
      intro t ht
      dsimp only [δ]
      have hnot : ¬ t < c := not_lt_of_ge ht.1
      rw [if_neg hnot]
      by_cases heq : t = c
      · rw [if_pos heq, heq]; exact min_le_right _ _
      · rw [if_neg heq]; exact min_le_left _ _
    have hδ_anchor : ∀ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
        TINT_DEF_00053_IsDeltaFine δ P tag →
        ∀ i : Fin P.n, P.leftPt i ≤ c → c ≤ P.rightPt i → tag.ξ i = c := by
      intro P tag hfine i hL hR
      by_contra hne
      have hf := hfine i
      dsimp only [δ] at hf
      by_cases hlt : tag.ξ i < c
      · rw [if_pos hlt] at hf
        linarith [min_le_right (δ₁ (tag.ξ i)) (c - tag.ξ i)]
      · have hgt : c < tag.ξ i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
        rw [if_neg hlt, if_neg hne] at hf
        linarith [min_le_right (δ₂ (tag.ξ i)) (tag.ξ i - c)]
    refine ⟨δ, hδ_gauge, fun P tag hfine => ?_⟩
    -- Escindir P en c (cortando si es interior)
    have hex_split : ∃ (P₁ : TINT_DEF_00003_Partition a c hac) (tag₁ : TINT_DEF_00003_Tag P₁)
        (P₂ : TINT_DEF_00003_Partition c b hcb) (tag₂ : TINT_DEF_00003_Tag P₂),
        TINT_DEF_00053_IsDeltaFine δ₁ P₁ tag₁ ∧
        TINT_DEF_00053_IsDeltaFine δ₂ P₂ tag₂ ∧
        TINT_DEF_00003_riemannSum f P tag =
          TINT_DEF_00003_riemannSum f P₁ tag₁ + TINT_DEF_00003_riemannSum f P₂ tag₂ := by
      by_cases hc_mem : c ∈ P.nodes
      · obtain ⟨tag₁, tag₂, hfs, hsum⟩ := splitAtNode_spec hac hcb P tag hc_mem
        have hf := hfs δ hfine
        exact ⟨TINT_LEM_00003_restrictLeft hac P hc_mem, tag₁,
          TINT_LEM_00003_restrictRight hcb P hc_mem, tag₂,
          ((TINT_PRO_00061_gauge_min_and_mono (hab := hac) (δ₁ := δ) (δ₂ := δ)).2 hle_δ₁).1 _ tag₁ hf.1,
          ((TINT_PRO_00061_gauge_min_and_mono (hab := hcb) (δ₁ := δ) (δ₂ := δ)).2 hle_δ₂).1 _ tag₂ hf.2,
          hsum f⟩
      · let S : Finset (Fin P.n) := Finset.univ.filter (fun k => c ≤ P.rightPt k)
        have hS_ne : S.Nonempty := by
          let klast : Fin P.n := ⟨P.n - 1, by have := P.n_pos; omega⟩
          refine ⟨klast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hkl : klast.succ = Fin.last P.n := Fin.ext (by simp [klast]; have := P.n_pos; omega)
          change c ≤ P.pts klast.succ; rw [hkl, P.pts_last]; exact le_of_lt hcb
        let i : Fin P.n := S.min' hS_ne
        have hR_ge : c ≤ P.rightPt i := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
        have hL_le : P.leftPt i ≤ c := by
          by_cases hi0 : i.val = 0
          · have heq : i.castSucc = 0 := Fin.ext (by simp [hi0])
            change P.pts i.castSucc ≤ c; rw [heq, P.pts_zero]; exact le_of_lt hac
          · let iprev : Fin P.n := ⟨i.val - 1, by omega⟩
            have hlt : iprev < i := by change i.val - 1 < i.val; omega
            have hnot : iprev ∉ S := fun hm => not_lt_of_ge (Finset.min'_le S iprev hm) hlt
            have hgt : P.rightPt iprev < c := by
              by_contra hle; push Not at hle
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
            have hidx : iprev.succ = i.castSucc := Fin.ext (by simp [iprev]; omega)
            change P.pts i.castSucc ≤ c; rw [← hidx]; exact le_of_lt hgt
        have hL_lt : P.leftPt i < c := lt_of_le_of_ne hL_le (fun h => hc_mem (h ▸ P.pts_mem i.castSucc))
        have hR_lt : c < P.rightPt i := lt_of_le_of_ne hR_ge (fun h => hc_mem (h.symm ▸ P.pts_mem i.succ))
        have htag_c : tag.ξ i = c := hδ_anchor P tag hfine i hL_le hR_ge
        have hL' : P.leftPt i < tag.ξ i := by rw [htag_c]; exact hL_lt
        have hR' : tag.ξ i < P.rightPt i := by rw [htag_c]; exact hR_lt
        let cut := TINT_DEF_00053_cutAtTag P tag i hL' hR'
        have hc_cut : c ∈ cut.1.nodes := by
          rw [← htag_c]; exact TINT_DEF_00053_cutAtTag_node_mem P tag i hL' hR'
        have hcut_fine : TINT_DEF_00053_IsDeltaFine δ cut.1 cut.2 :=
          TINT_DEF_00053_cutAtTag_fine δ P tag i hL' hR' hfine
        have hcut_sum : TINT_DEF_00003_riemannSum f cut.1 cut.2 =
            TINT_DEF_00003_riemannSum f P tag :=
          TINT_DEF_00053_cutAtTag_riemannSum f P tag i hL' hR'
        obtain ⟨tag₁, tag₂, hfs, hsum⟩ := splitAtNode_spec hac hcb cut.1 cut.2 hc_cut
        have hf := hfs δ hcut_fine
        exact ⟨TINT_LEM_00003_restrictLeft hac cut.1 hc_cut, tag₁,
          TINT_LEM_00003_restrictRight hcb cut.1 hc_cut, tag₂,
          ((TINT_PRO_00061_gauge_min_and_mono (hab := hac) (δ₁ := δ) (δ₂ := δ)).2 hle_δ₁).1 _ tag₁ hf.1,
          ((TINT_PRO_00061_gauge_min_and_mono (hab := hcb) (δ₁ := δ) (δ₂ := δ)).2 hle_δ₂).1 _ tag₂ hf.2,
          by rw [← hcut_sum, hsum f]⟩
    obtain ⟨P₁, tag₁, P₂, tag₂, hf₁, hf₂, hsum⟩ := hex_split
    have h1 := hs₁ P₁ tag₁ hf₁
    have h2 := hs₂ P₂ tag₂ hf₂
    rw [hsum]
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  have hfwd : TINT_DEF_00054_HKIntegrable a b f →
      TINT_DEF_00054_HKIntegrable a c f ∧ TINT_DEF_00054_HKIntegrable c b f := by
    intro hInt
    constructor
    · rw [TINT_THM_00068_cauchy_criterion hac f]
      intro ε hε
      obtain ⟨δ, hδ, hC⟩ := (TINT_THM_00068_cauchy_criterion hab f).mp hInt ε hε
      have hδ₁ : TINT_DEF_00053_IsGauge a c δ := fun t ht => hδ t ⟨ht.1, le_trans ht.2 (le_of_lt hcb)⟩
      have hδ₂ : TINT_DEF_00053_IsGauge c b δ := fun t ht => hδ t ⟨le_trans (le_of_lt hac) ht.1, ht.2⟩
      obtain ⟨R, tagR, hfR⟩ := TINT_THM_00067_cousin_lemma hcb hδ₂
      refine ⟨δ, hδ₁, fun P₁ tag₁ Q₁ tagQ₁ hfP₁ hfQ₁ => ?_⟩
      obtain ⟨P, tagP, hfjP, hsP⟩ := joinTagged_spec hac hcb P₁ tag₁ R tagR
      obtain ⟨Q, tagQ, hfjQ, hsQ⟩ := joinTagged_spec hac hcb Q₁ tagQ₁ R tagR
      have hfP := hfjP δ δ δ (fun _ _ => le_rfl) (fun _ _ => le_rfl) hfP₁ hfR
      have hfQ := hfjQ δ δ δ (fun _ _ => le_rfl) (fun _ _ => le_rfl) hfQ₁ hfR
      have hclose := hC P tagP Q tagQ hfP hfQ
      rw [hsP f, hsQ f] at hclose
      simpa [add_sub_add_right_eq_sub] using hclose
    · rw [TINT_THM_00068_cauchy_criterion hcb f]
      intro ε hε
      obtain ⟨δ, hδ, hC⟩ := (TINT_THM_00068_cauchy_criterion hab f).mp hInt ε hε
      have hδ₁ : TINT_DEF_00053_IsGauge a c δ := fun t ht => hδ t ⟨ht.1, le_trans ht.2 (le_of_lt hcb)⟩
      have hδ₂ : TINT_DEF_00053_IsGauge c b δ := fun t ht => hδ t ⟨le_trans (le_of_lt hac) ht.1, ht.2⟩
      obtain ⟨L, tagL, hfL⟩ := TINT_THM_00067_cousin_lemma hac hδ₁
      refine ⟨δ, hδ₂, fun P₂ tag₂ Q₂ tagQ₂ hfP₂ hfQ₂ => ?_⟩
      obtain ⟨P, tagP, hfjP, hsP⟩ := joinTagged_spec hac hcb L tagL P₂ tag₂
      obtain ⟨Q, tagQ, hfjQ, hsQ⟩ := joinTagged_spec hac hcb L tagL Q₂ tagQ₂
      have hfP := hfjP δ δ δ (fun _ _ => le_rfl) (fun _ _ => le_rfl) hfL hfP₂
      have hfQ := hfjQ δ δ δ (fun _ _ => le_rfl) (fun _ _ => le_rfl) hfL hfQ₂
      have hclose := hC P tagP Q tagQ hfP hfQ
      rw [hsP f, hsQ f] at hclose
      simpa [add_sub_add_left_eq_sub] using hclose
  refine ⟨⟨hfwd, fun ⟨h₁, h₂⟩ => ⟨_, hrev (TINT_DEF_00054_hkIntegral_spec h₁)
    (TINT_DEF_00054_hkIntegral_spec h₂)⟩⟩, fun hInt => ?_⟩
  obtain ⟨h₁, h₂⟩ := hfwd hInt
  exact TINT_DEF_00054_hkIntegral_eq
    (hrev (TINT_DEF_00054_hkIntegral_spec h₁) (TINT_DEF_00054_hkIntegral_spec h₂))

/-- Restricción a cualquier subintervalo cerrado `[u, v] ⊆ [a, b]` (`u ≤ v`). -/
theorem TINT_PRO_00063_subinterval {a b u v : ℝ} {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    TINT_DEF_00054_HKIntegrable u v f := by
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · exact TINT_DEF_00054_hkIntegrable_self u f
  · have h_ub : TINT_DEF_00054_HKIntegrable u b f := by
      rcases eq_or_lt_of_le hau with rfl | hau_lt
      · exact hf
      · exact ((TINT_PRO_00063_interval_additivity hau_lt (lt_of_lt_of_le huv_lt hvb) f).1.mp hf).2
    rcases eq_or_lt_of_le hvb with rfl | hvb_lt
    · exact h_ub
    · exact ((TINT_PRO_00063_interval_additivity huv_lt hvb_lt f).1.mp h_ub).1

/-- Aditividad en `a ≤ c ≤ b` (incluyendo casos degenerados). -/
lemma TINT_PRO_00063_add_le {a c b : ℝ} {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f) (hac : a ≤ c) (hcb : c ≤ b) :
    TINT_DEF_00054_hkIntegral a b f =
      TINT_DEF_00054_hkIntegral a c f + TINT_DEF_00054_hkIntegral c b f := by
  rcases eq_or_lt_of_le hac with rfl | hac_lt
  · simp
  · rcases eq_or_lt_of_le hcb with rfl | hcb_lt
    · simp
    · exact (TINT_PRO_00063_interval_additivity hac_lt hcb_lt f).2 hf

/-! ## `TINT-LEM-00018` — Lema 13.5.1: Lema de Henstock–Saks (1961) -/

/-- Lema inductivo para completar los huecos de una cadena ordenada de subintervalos `δ`-finos
dentro de `[a, s]`. -/
private lemma henstock_saks_complete_chain {a b : ℝ} {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f) {δ : ℝ → ℝ} (hδ : TINT_DEF_00053_IsGauge a b δ) :
    ∀ (L : List (ℝ × ℝ × ℝ)) (s : ℝ),
      a ≤ s → s ≤ b →
      L.Pairwise (fun p q => p.2.1 ≤ q.1) →
      (∀ p ∈ L, a ≤ p.1 ∧ p.1 < p.2.1 ∧ p.2.1 ≤ s ∧ p.1 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧
        p.2.2 - δ p.2.2 < p.1 ∧ p.2.1 < p.2.2 + δ p.2.2) →
      ∀ {η : ℝ}, 0 < η → a < s →
      ∃ (has : a < s) (P : TINT_DEF_00003_Partition a s has) (tag : TINT_DEF_00003_Tag P),
        TINT_DEF_00053_IsDeltaFine δ P tag ∧
        |(TINT_DEF_00003_riemannSum f P tag - TINT_DEF_00054_hkIntegral a s f) -
          (L.map (fun p => f p.2.2 * (p.2.1 - p.1) - TINT_DEF_00054_hkIntegral p.1 p.2.1 f)).sum| ≤ η := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro s _ hsb _ _ η hη has
    have hfs : TINT_DEF_00054_HKIntegrable a s f := TINT_PRO_00063_subinterval hf le_rfl (le_of_lt has) hsb
    have hspec := TINT_DEF_00054_hkIntegral_spec hfs
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos has] at hspec
    obtain ⟨δ₁, hδ₁, hs₁⟩ := hspec η hη
    let δ' := fun t => min (δ t) (δ₁ t)
    have hδ' : TINT_DEF_00053_IsGauge a s δ' :=
      (TINT_PRO_00061_gauge_min_and_mono (hab := has) (δ' := δ) (δ := δ)).1
        (fun t ht => hδ t ⟨ht.1, le_trans ht.2 hsb⟩) hδ₁
    obtain ⟨P, tag, hfine⟩ := TINT_THM_00067_cousin_lemma has hδ'
    have hfδ := ((TINT_PRO_00061_gauge_min_and_mono (hab := has) (δ₁ := δ) (δ₂ := δ₁)).2 (fun t _ => min_le_left _ _)).1 P tag hfine
    have hfδ₁ := ((TINT_PRO_00061_gauge_min_and_mono (hab := has) (δ₁ := δ) (δ₂ := δ₁)).2 (fun t _ => min_le_right _ _)).1 P tag hfine
    refine ⟨has, P, tag, hfδ, ?_⟩
    simp only [List.map_nil, List.sum_nil, sub_zero]
    exact le_of_lt (hs₁ P tag hfδ₁)
  | append_singleton L' p ih =>
    intro s _ hsb hpw hall η hη has
    rcases p with ⟨u, v, ξ⟩
    have hp_spec := hall (u, v, ξ) (by simp)
    have hau : a ≤ u := hp_spec.1
    have huv : u < v := hp_spec.2.1
    have hvs : v ≤ s := hp_spec.2.2.1
    have hξ_mem : u ≤ ξ ∧ ξ ≤ v := ⟨hp_spec.2.2.2.1, hp_spec.2.2.2.2.1⟩
    have hξ_fine : ξ - δ ξ < u ∧ v < ξ + δ ξ := ⟨hp_spec.2.2.2.2.2.1, hp_spec.2.2.2.2.2.2⟩
    have hpw_L' : L'.Pairwise (fun q r => q.2.1 ≤ r.1) := (List.pairwise_append.mp hpw).1
    have hrel_L' : ∀ q ∈ L', q.2.1 ≤ u := fun q hq =>
      (List.pairwise_append.mp hpw).2.2 q hq (u, v, ξ) (by simp)
    have hall_L' : ∀ q ∈ L', a ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 ≤ u ∧ q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧
        q.2.2 - δ q.2.2 < q.1 ∧ q.2.1 < q.2.2 + δ q.2.2 := by
      intro q hq
      have hqs := hall q (List.mem_append_left _ hq)
      exact ⟨hqs.1, hqs.2.1, hrel_L' q hq, hqs.2.2.2.1, hqs.2.2.2.2.1,
        hqs.2.2.2.2.2.1, hqs.2.2.2.2.2.2⟩
    -- Construir partición en [a, v]
    have hav : a < v := lt_of_le_of_lt hau huv
    have hstep_av : ∃ (PM : TINT_DEF_00003_Partition a v hav) (tagM : TINT_DEF_00003_Tag PM),
        TINT_DEF_00053_IsDeltaFine δ PM tagM ∧
        |(TINT_DEF_00003_riemannSum f PM tagM - TINT_DEF_00054_hkIntegral a v f) -
          ((L' ++ [(u, v, ξ)]).map (fun q => f q.2.2 * (q.2.1 - q.1) - TINT_DEF_00054_hkIntegral q.1 q.2.1 f)).sum| ≤
          η / 2 := by
      rcases eq_or_lt_of_le hau with rfl | hau_lt
      · -- L' debe ser vacío porque cada elemento es no degenerado en [a, a]
        have hL'_nil : L' = [] := by
          by_contra hne
          obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil L' hne
          have h := hall_L' q hq
          linarith
        subst hL'_nil
        refine ⟨singlePartition huv, singleTag huv ξ hξ_mem,
          singlePartition_fine huv δ ξ hξ_mem hξ_fine.1 hξ_fine.2, ?_⟩
        rw [singlePartition_riemannSum huv f ξ hξ_mem]
        simp [half_pos hη |> le_of_lt]
      · obtain ⟨_, PL, tagL, hfL, herrL⟩ := ih u hau (le_trans (le_of_lt huv) (le_trans hvs hsb))
          hpw_L' hall_L' (half_pos hη) hau_lt
        let Pstep := singlePartition huv
        let tagStep := singleTag huv ξ hξ_mem
        have hfStep : TINT_DEF_00053_IsDeltaFine δ Pstep tagStep :=
          singlePartition_fine huv δ ξ hξ_mem hξ_fine.1 hξ_fine.2
        obtain ⟨PM, tagM, hfj, hsj⟩ := joinTagged_spec hau_lt huv PL tagL Pstep tagStep
        refine ⟨PM, tagM, hfj δ δ δ (fun _ _ => le_rfl) (fun _ _ => le_rfl) hfL hfStep, ?_⟩
        have hadd := TINT_PRO_00063_add_le
          (TINT_PRO_00063_subinterval hf le_rfl (le_of_lt hav) (le_trans hvs hsb))
          (le_of_lt hau_lt) (le_of_lt huv)
        rw [hsj f, singlePartition_riemannSum huv f ξ hξ_mem, hadd]
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have hrew : (TINT_DEF_00003_riemannSum f PL tagL + f ξ * (v - u) -
            (TINT_DEF_00054_hkIntegral a u f + TINT_DEF_00054_hkIntegral u v f)) -
            ((L'.map (fun q => f q.2.2 * (q.2.1 - q.1) - TINT_DEF_00054_hkIntegral q.1 q.2.1 f)).sum +
              (f ξ * (v - u) - TINT_DEF_00054_hkIntegral u v f)) =
            (TINT_DEF_00003_riemannSum f PL tagL - TINT_DEF_00054_hkIntegral a u f) -
            (L'.map (fun q => f q.2.2 * (q.2.1 - q.1) - TINT_DEF_00054_hkIntegral q.1 q.2.1 f)).sum := by
          ring
        rw [hrew]
        exact herrL
    obtain ⟨PM, tagM, hfM, herrM⟩ := hstep_av
    rcases eq_or_lt_of_le hvs with rfl | hvs_lt
    · exact ⟨has, PM, tagM, hfM, le_trans herrM (by linarith)⟩
    · have hfvs : TINT_DEF_00054_HKIntegrable v s f :=
        TINT_PRO_00063_subinterval hf (le_of_lt hav) (le_of_lt hvs_lt) hsb
      have hspecR := TINT_DEF_00054_hkIntegral_spec hfvs
      simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hvs_lt] at hspecR
      obtain ⟨δR, hδR, hsR⟩ := hspecR (η / 2) (half_pos hη)
      let δ' := fun t => min (δ t) (δR t)
      have hδ' : TINT_DEF_00053_IsGauge v s δ' :=
        (TINT_PRO_00061_gauge_min_and_mono (hab := hvs_lt) (δ' := δ) (δ := δ)).1
          (fun t ht => hδ t ⟨le_trans (le_of_lt hav) ht.1, le_trans ht.2 hsb⟩) hδR
      obtain ⟨PR, tagR, hfR⟩ := TINT_THM_00067_cousin_lemma hvs_lt hδ'
      have hfRδ := ((TINT_PRO_00061_gauge_min_and_mono (hab := hvs_lt) (δ₁ := δ) (δ₂ := δR)).2 (fun t _ => min_le_left _ _)).1 PR tagR hfR
      have hfRδR := ((TINT_PRO_00061_gauge_min_and_mono (hab := hvs_lt) (δ₁ := δ) (δ₂ := δR)).2 (fun t _ => min_le_right _ _)).1 PR tagR hfR
      obtain ⟨P, tag, hfj, hsj⟩ := joinTagged_spec hav hvs_lt PM tagM PR tagR
      refine ⟨has, P, tag, hfj δ δ δ (fun _ _ => le_rfl) (fun _ _ => le_rfl) hfM hfRδ, ?_⟩
      have hadd := TINT_PRO_00063_add_le
        (TINT_PRO_00063_subinterval hf le_rfl (le_of_lt has) hsb)
        (le_of_lt hav) (le_of_lt hvs_lt)
      rw [hsj f, hadd]
      have hrew : (TINT_DEF_00003_riemannSum f PM tagM + TINT_DEF_00003_riemannSum f PR tagR -
          (TINT_DEF_00054_hkIntegral a v f + TINT_DEF_00054_hkIntegral v s f)) -
          ((L' ++ [(u, v, ξ)]).map (fun q => f q.2.2 * (q.2.1 - q.1) - TINT_DEF_00054_hkIntegral q.1 q.2.1 f)).sum =
          ((TINT_DEF_00003_riemannSum f PM tagM - TINT_DEF_00054_hkIntegral a v f) -
            ((L' ++ [(u, v, ξ)]).map (fun q => f q.2.2 * (q.2.1 - q.1) - TINT_DEF_00054_hkIntegral q.1 q.2.1 f)).sum) +
          (TINT_DEF_00003_riemannSum f PR tagR - TINT_DEF_00054_hkIntegral v s f) := by ring
      rw [hrew]
      have htri := abs_add_le
        ((TINT_DEF_00003_riemannSum f PM tagM - TINT_DEF_00054_hkIntegral a v f) -
          ((L' ++ [(u, v, ξ)]).map (fun q => f q.2.2 * (q.2.1 - q.1) - TINT_DEF_00054_hkIntegral q.1 q.2.1 f)).sum)
        (TINT_DEF_00003_riemannSum f PR tagR - TINT_DEF_00054_hkIntegral v s f)
      have hR := hsR PR tagR hfRδR
      linarith

/-- Reindexación de una subpartición etiquetada mediante un subconjunto `S : Finset (Fin Q.m)`. -/
private noncomputable def filterSubpartition {a b : ℝ}
    (Q : TINT_DEF_00053_TaggedSubpartition a b) (S : Finset (Fin Q.m)) :
    TINT_DEF_00053_TaggedSubpartition a b :=
  let e : Fin S.card ≃ {j : Fin Q.m // j ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
  { m := S.card
    u k := Q.u (e k).1
    v k := Q.v (e k).1
    ξ k := Q.ξ (e k).1
    left_ge k := Q.left_ge (e k).1
    lt_right k := Q.lt_right (e k).1
    right_le k := Q.right_le (e k).1
    tag_mem k := Q.tag_mem (e k).1
    disjoint_Ioo k₁ k₂ hne :=
      Q.disjoint_Ioo (e k₁).1 (e k₂).1 (fun h => hne (e.injective (Subtype.ext h))) }

/-- `TINT-LEM-00018` (Lema 13.5.1 — Lema de Henstock–Saks):
si `|S(f, P, tag) - A| < ε` para toda partición etiquetada `δ`-fina de `[a, b]`, entonces
para toda subpartición etiquetada `δ`-fina `Q` se cumplen tanto la cota global `≤ ε`
como la cota absoluta `≤ 2 * ε`. -/
theorem TINT_LEM_00018_henstock_saks {a b A ε : ℝ} (hab : a < b) {f : ℝ → ℝ} {δ : ℝ → ℝ}
    (hA : TINT_DEF_00054_HasHKIntegral a b f A)
    (_hε : 0 < ε) (hδ : TINT_DEF_00053_IsGauge a b δ)
    (hfine_A : ∀ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
      TINT_DEF_00053_IsDeltaFine δ P tag → |TINT_DEF_00003_riemannSum f P tag - A| < ε)
    (Q : TINT_DEF_00053_TaggedSubpartition a b)
    (hQ : TINT_DEF_00053_IsDeltaFineSub δ Q) :
    |∑ j : Fin Q.m, (f (Q.ξ j) * (Q.v j - Q.u j) - TINT_DEF_00054_hkIntegral (Q.u j) (Q.v j) f)| ≤ ε ∧
    ∑ j : Fin Q.m, |f (Q.ξ j) * (Q.v j - Q.u j) - TINT_DEF_00054_hkIntegral (Q.u j) (Q.v j) f| ≤ 2 * ε := by
  have hfInt : TINT_DEF_00054_HKIntegrable a b f := ⟨A, hA⟩
  have hA_eq : TINT_DEF_00054_hkIntegral a b f = A := TINT_DEF_00054_hkIntegral_eq hA
  have hpart1 : ∀ (R : TINT_DEF_00053_TaggedSubpartition a b),
      TINT_DEF_00053_IsDeltaFineSub δ R →
      |∑ j : Fin R.m, (f (R.ξ j) * (R.v j - R.u j) - TINT_DEF_00054_hkIntegral (R.u j) (R.v j) f)| ≤ ε := by
    intro R hR
    let σ : Equiv.Perm (Fin R.m) := Tuple.sort R.u
    let L : List (ℝ × ℝ × ℝ) := List.ofFn (fun i : Fin R.m => (R.u (σ i), R.v (σ i), R.ξ (σ i)))
    have hL_pw : L.Pairwise (fun p q => p.2.1 ≤ q.1) := by
      dsimp only [L]
      rw [List.pairwise_ofFn]
      intro i j hij
      have hule : R.u (σ i) ≤ R.u (σ j) := Tuple.monotone_sort R.u (le_of_lt hij)
      have hne : σ i ≠ σ j := fun h => ne_of_lt hij (σ.injective h)
      by_contra hgt
      push Not at hgt
      have hdisj := Set.disjoint_left.mp (R.disjoint_Ioo (σ i) (σ j) hne)
      have hlt_v : R.u (σ j) < R.v (σ j) := R.lt_right (σ j)
      let x := (R.u (σ j) + min (R.v (σ i)) (R.v (σ j))) / 2
      have hx1 : x ∈ Set.Ioo (R.u (σ i)) (R.v (σ i)) :=
        ⟨by dsimp only [x]; linarith [lt_min hgt hlt_v],
         by dsimp only [x]; linarith [min_le_left (R.v (σ i)) (R.v (σ j)), lt_min hgt hlt_v]⟩
      have hx2 : x ∈ Set.Ioo (R.u (σ j)) (R.v (σ j)) :=
        ⟨by dsimp only [x]; linarith [lt_min hgt hlt_v],
         by dsimp only [x]; linarith [min_le_right (R.v (σ i)) (R.v (σ j)), lt_min hgt hlt_v]⟩
      exact hdisj hx1 hx2
    have hL_all : ∀ p ∈ L, a ≤ p.1 ∧ p.1 < p.2.1 ∧ p.2.1 ≤ b ∧ p.1 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧
        p.2.2 - δ p.2.2 < p.1 ∧ p.2.1 < p.2.2 + δ p.2.2 := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨R.left_ge (σ i), R.lt_right (σ i), R.right_le (σ i),
        (R.tag_mem (σ i)).1, (R.tag_mem (σ i)).2, (hR (σ i)).1, (hR (σ i)).2⟩
    have hL_sum :
        (L.map (fun p => f p.2.2 * (p.2.1 - p.1) - TINT_DEF_00054_hkIntegral p.1 p.2.1 f)).sum =
        ∑ j : Fin R.m, (f (R.ξ j) * (R.v j - R.u j) - TINT_DEF_00054_hkIntegral (R.u j) (R.v j) f) := by
      dsimp only [L]
      rw [List.map_ofFn, List.sum_ofFn]
      exact Equiv.sum_comp σ (fun j => f (R.ξ j) * (R.v j - R.u j) - TINT_DEF_00054_hkIntegral (R.u j) (R.v j) f)
    refine le_of_forall_pos_lt_add (fun η hη => ?_)
    obtain ⟨_, P, tag, hfP, herr⟩ := henstock_saks_complete_chain hfInt hδ L b (le_of_lt hab) le_rfl
      hL_pw hL_all (half_pos hη) hab
    rw [hA_eq, hL_sum] at herr
    have hPA := hfine_A P tag hfP
    set E := ∑ j : Fin R.m, (f (R.ξ j) * (R.v j - R.u j) - TINT_DEF_00054_hkIntegral (R.u j) (R.v j) f)
    have htri : |E| ≤ |TINT_DEF_00003_riemannSum f P tag - A| +
        |(TINT_DEF_00003_riemannSum f P tag - A) - E| := by
      have hrew : E = (TINT_DEF_00003_riemannSum f P tag - A) -
          ((TINT_DEF_00003_riemannSum f P tag - A) - E) := by ring
      have h := abs_sub (TINT_DEF_00003_riemannSum f P tag - A)
        ((TINT_DEF_00003_riemannSum f P tag - A) - E)
      rwa [← hrew] at h
    linarith
  refine ⟨hpart1 Q hQ, ?_⟩
  let e : Fin Q.m → ℝ := fun j => f (Q.ξ j) * (Q.v j - Q.u j) - TINT_DEF_00054_hkIntegral (Q.u j) (Q.v j) f
  let Sp : Finset (Fin Q.m) := Finset.univ.filter (fun j => 0 ≤ e j)
  let Sn : Finset (Fin Q.m) := Finset.univ.filter (fun j => ¬ 0 ≤ e j)
  have hfilter_sum : ∀ (S : Finset (Fin Q.m)),
      (∑ k : Fin (filterSubpartition Q S).m,
        (f ((filterSubpartition Q S).ξ k) * ((filterSubpartition Q S).v k - (filterSubpartition Q S).u k) -
          TINT_DEF_00054_hkIntegral ((filterSubpartition Q S).u k) ((filterSubpartition Q S).v k) f)) =
      ∑ j ∈ S, e j := by
    intro S
    dsimp only [filterSubpartition, e]
    let eqv : Fin S.card ≃ {j : Fin Q.m // j ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
    change (∑ k : Fin S.card, e (eqv k).1) = ∑ j ∈ S, e j
    rw [Equiv.sum_comp eqv (fun x : {j : Fin Q.m // j ∈ S} => e x.1)]
    exact Finset.sum_coe_sort S e
  have hSp_fine : TINT_DEF_00053_IsDeltaFineSub δ (filterSubpartition Q Sp) := fun k => hQ _
  have hSn_fine : TINT_DEF_00053_IsDeltaFineSub δ (filterSubpartition Q Sn) := fun k => hQ _
  have hp_sum : ∑ j ∈ Sp, e j ≤ ε := by
    have h1 := hpart1 (filterSubpartition Q Sp) hSp_fine
    rw [hfilter_sum Sp] at h1
    exact (abs_le.mp h1).2
  have hn_sum : ∑ j ∈ Sn, (-e j) ≤ ε := by
    have h1 := hpart1 (filterSubpartition Q Sn) hSn_fine
    rw [hfilter_sum Sn] at h1
    have hneg := (abs_le.mp h1).1
    rw [Finset.sum_neg_distrib]
    linarith
  have habs_split : ∑ j : Fin Q.m, |e j| = (∑ j ∈ Sp, e j) + (∑ j ∈ Sn, (-e j)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin Q.m => 0 ≤ e j)]
    congr 1
    · exact Finset.sum_congr rfl (fun j hj => abs_of_nonneg (Finset.mem_filter.mp hj).2)
    · exact Finset.sum_congr rfl (fun j hj =>
        abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hj).2))
  linarith

/-! ## `TINT-THM-00069` — Teorema 13.5.2: Continuidad de la integral indefinida y TFC I -/

/-- Subpartición etiquetada unaria `{([u, v], ξ)}`. -/
private def singletonSubpartition {a b u v ξ : ℝ}
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) (hξ : u ≤ ξ ∧ ξ ≤ v) :
    TINT_DEF_00053_TaggedSubpartition a b where
  m := 1
  u _ := u
  v _ := v
  ξ _ := ξ
  left_ge _ := hau
  lt_right _ := huv
  right_le _ := hvb
  tag_mem _ := hξ
  disjoint_Ioo j k hne := absurd (Subsingleton.elim j k) hne

/-- `TINT-THM-00069` (Teorema 13.5.2 — Continuidad de la integral indefinida y TFC I en
puntos de continuidad). -/
theorem TINT_THM_00069_indef_continuous_and_ftc1_cont {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f) :
    let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
    ContinuousOn F (Set.Icc a b) ∧
    (∀ c ∈ Set.Icc a b, ContinuousWithinAt f (Set.Icc a b) c →
      HasDerivWithinAt F (f c) (Set.Icc a b) c) := by
  intro F
  have hF_diff : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      F v - F u = TINT_DEF_00054_hkIntegral u v f := by
    intro u v hau huv hvb
    have hadd := TINT_PRO_00063_add_le (TINT_PRO_00063_subinterval hf le_rfl (le_trans hau huv) hvb) hau huv
    dsimp only [F]; linarith
  constructor
  · -- Parte (1): Continuidad de F en [a, b]
    rw [Metric.continuousOn_iff]
    intro c hc ε hε
    have hspec := TINT_DEF_00054_hkIntegral_spec hf
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab] at hspec
    obtain ⟨δ, hδ, hfine_A⟩ := hspec (ε / 2) (half_pos hε)
    let η := min (δ c) (ε / (2 * (|f c| + 1)))
    have hη_pos : 0 < η := lt_min (hδ c hc) (by positivity)
    refine ⟨η, hη_pos, fun x hx hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · let Q := singletonSubpartition hx.1 hlt hc.2 ⟨le_of_lt hlt, le_rfl⟩
      have hQ_fine : TINT_DEF_00053_IsDeltaFineSub δ Q := by
        intro j
        have hcx : c - x < δ c := by
          have := (abs_lt.mp hdist).1; linarith [min_le_left (δ c) (ε / (2 * (|f c| + 1)))]
        exact ⟨by dsimp only [Q, singletonSubpartition]; linarith,
               by dsimp only [Q, singletonSubpartition]; linarith [hδ c hc]⟩
      have hHS := (TINT_LEM_00018_henstock_saks hab (TINT_DEF_00054_hkIntegral_spec hf)
        (half_pos hε) hδ hfine_A Q hQ_fine).1
      have hHS' : |f c * (c - x) - (F c - F x)| ≤ ε / 2 := by
        rw [hF_diff hx.1 (le_of_lt hlt) hc.2]
        simpa [Q, singletonSubpartition] using hHS
      have hcx_lt : c - x < ε / (2 * (|f c| + 1)) := by
        have := (abs_lt.mp hdist).1; linarith [min_le_right (δ c) (ε / (2 * (|f c| + 1)))]
      have hfc_bd : |f c| * (c - x) < ε / 2 := by
        calc |f c| * (c - x)
            ≤ |f c| * (ε / (2 * (|f c| + 1))) := mul_le_mul_of_nonneg_left (le_of_lt hcx_lt) (abs_nonneg _)
          _ < (|f c| + 1) * (ε / (2 * (|f c| + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε / 2 := by field_simp [show |f c| + 1 ≠ 0 by positivity]
      have htri : |F x - F c| ≤ |f c * (c - x) - (F c - F x)| + |f c| * (c - x) := by
        have hrew : F x - F c = (f c * (c - x) - (F c - F x)) - f c * (c - x) := by ring
        rw [hrew]
        calc |(f c * (c - x) - (F c - F x)) - f c * (c - x)|
            ≤ |f c * (c - x) - (F c - F x)| + |f c * (c - x)| := abs_sub _ _
          _ = |f c * (c - x) - (F c - F x)| + |f c| * (c - x) := by
              rw [abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      linarith
    · simp [hε]
    · let Q := singletonSubpartition hc.1 hgt hx.2 ⟨le_rfl, le_of_lt hgt⟩
      have hQ_fine : TINT_DEF_00053_IsDeltaFineSub δ Q := by
        intro j
        have hxc : x - c < δ c := by
          have := (abs_lt.mp hdist).2; linarith [min_le_left (δ c) (ε / (2 * (|f c| + 1)))]
        exact ⟨by dsimp only [Q, singletonSubpartition]; linarith [hδ c hc],
               by dsimp only [Q, singletonSubpartition]; linarith⟩
      have hHS := (TINT_LEM_00018_henstock_saks hab (TINT_DEF_00054_hkIntegral_spec hf)
        (half_pos hε) hδ hfine_A Q hQ_fine).1
      have hHS' : |f c * (x - c) - (F x - F c)| ≤ ε / 2 := by
        rw [hF_diff hc.1 (le_of_lt hgt) hx.2]
        simpa [Q, singletonSubpartition] using hHS
      have hxc_lt : x - c < ε / (2 * (|f c| + 1)) := by
        have := (abs_lt.mp hdist).2; linarith [min_le_right (δ c) (ε / (2 * (|f c| + 1)))]
      have hfc_bd : |f c| * (x - c) < ε / 2 := by
        calc |f c| * (x - c)
            ≤ |f c| * (ε / (2 * (|f c| + 1))) := mul_le_mul_of_nonneg_left (le_of_lt hxc_lt) (abs_nonneg _)
          _ < (|f c| + 1) * (ε / (2 * (|f c| + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε / 2 := by field_simp [show |f c| + 1 ≠ 0 by positivity]
      have htri : |F x - F c| ≤ |f c * (x - c) - (F x - F c)| + |f c| * (x - c) := by
        have hrew : F x - F c = f c * (x - c) - (f c * (x - c) - (F x - F c)) := by ring
        have h := abs_sub (f c * (x - c)) (f c * (x - c) - (F x - F c))
        rw [← hrew, abs_mul, abs_of_pos (sub_pos.mpr hgt), add_comm] at h
        exact h
      linarith
  · -- Parte (2): TFC I en puntos de continuidad de f (por monotonía en una única ventana η₁)
    intro c hc hf_cont
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rw [Metric.continuousWithinAt_iff] at hf_cont
    obtain ⟨η₁, hη₁, hfc⟩ := hf_cont (ε / 2) (half_pos hε)
    refine ⟨η₁, hη₁, fun x hx hdist => ?_⟩
    rcases hx with ⟨hxIcc, hne⟩
    rw [Real.dist_eq] at hdist ⊢
    change |(x - c)⁻¹ * (F x - F c) - f c| < ε
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfx_int : TINT_DEF_00054_HKIntegrable x c f :=
        TINT_PRO_00063_subinterval hf hxIcc.1 (le_of_lt hlt) hc.2
      have hlo : (f c - ε / 2) * (c - x) ≤ F c - F x := by
        rw [hF_diff hxIcc.1 (le_of_lt hlt) hc.2]
        have hc_lo := TINT_PRO_00062_const (le_of_lt hlt) (f c - ε / 2)
        have h := TINT_PRO_00062_mono (le_of_lt hlt) (fun t ht => by
          have htI : t ∈ Set.Icc a b := ⟨le_trans hxIcc.1 ht.1, le_trans ht.2 hc.2⟩
          have htd : dist t c < η₁ := by
            rw [Real.dist_eq, abs_lt]; have := abs_lt.mp hdist; constructor <;> linarith [ht.1, ht.2]
          have hft := hfc htI htd; rw [Real.dist_eq, abs_lt] at hft; linarith)
          ⟨_, hc_lo⟩ hfx_int
        rwa [TINT_DEF_00054_hkIntegral_eq hc_lo] at h
      have hhi : F c - F x ≤ (f c + ε / 2) * (c - x) := by
        rw [hF_diff hxIcc.1 (le_of_lt hlt) hc.2]
        have hc_hi := TINT_PRO_00062_const (le_of_lt hlt) (f c + ε / 2)
        have h := TINT_PRO_00062_mono (le_of_lt hlt) (fun t ht => by
          have htI : t ∈ Set.Icc a b := ⟨le_trans hxIcc.1 ht.1, le_trans ht.2 hc.2⟩
          have htd : dist t c < η₁ := by
            rw [Real.dist_eq, abs_lt]; have := abs_lt.mp hdist; constructor <;> linarith [ht.1, ht.2]
          have hft := hfc htI htd; rw [Real.dist_eq, abs_lt] at hft; linarith)
          hfx_int ⟨_, hc_hi⟩
        rwa [TINT_DEF_00054_hkIntegral_eq hc_hi] at h
      have hpos : 0 < c - x := sub_pos.mpr hlt
      have heq_sl : (x - c)⁻¹ * (F x - F c) = (F c - F x) / (c - x) := by
        field_simp [ne_of_gt hpos, sub_ne_zero.mpr hne]; ring
      rw [heq_sl, abs_lt]
      have hl : f c - ε / 2 ≤ (F c - F x) / (c - x) := (le_div_iff₀ hpos).mpr hlo
      have hh : (F c - F x) / (c - x) ≤ f c + ε / 2 := (div_le_iff₀ hpos).mpr hhi
      constructor <;> linarith
    · have hfx_int : TINT_DEF_00054_HKIntegrable c x f :=
        TINT_PRO_00063_subinterval hf hc.1 (le_of_lt hgt) hxIcc.2
      have hlo : (f c - ε / 2) * (x - c) ≤ F x - F c := by
        rw [hF_diff hc.1 (le_of_lt hgt) hxIcc.2]
        have hc_lo := TINT_PRO_00062_const (le_of_lt hgt) (f c - ε / 2)
        have h := TINT_PRO_00062_mono (le_of_lt hgt) (fun t ht => by
          have htI : t ∈ Set.Icc a b := ⟨le_trans hc.1 ht.1, le_trans ht.2 hxIcc.2⟩
          have htd : dist t c < η₁ := by
            rw [Real.dist_eq, abs_lt]; have := abs_lt.mp hdist; constructor <;> linarith [ht.1, ht.2]
          have hft := hfc htI htd; rw [Real.dist_eq, abs_lt] at hft; linarith)
          ⟨_, hc_lo⟩ hfx_int
        rwa [TINT_DEF_00054_hkIntegral_eq hc_lo] at h
      have hhi : F x - F c ≤ (f c + ε / 2) * (x - c) := by
        rw [hF_diff hc.1 (le_of_lt hgt) hxIcc.2]
        have hc_hi := TINT_PRO_00062_const (le_of_lt hgt) (f c + ε / 2)
        have h := TINT_PRO_00062_mono (le_of_lt hgt) (fun t ht => by
          have htI : t ∈ Set.Icc a b := ⟨le_trans hc.1 ht.1, le_trans ht.2 hxIcc.2⟩
          have htd : dist t c < η₁ := by
            rw [Real.dist_eq, abs_lt]; have := abs_lt.mp hdist; constructor <;> linarith [ht.1, ht.2]
          have hft := hfc htI htd; rw [Real.dist_eq, abs_lt] at hft; linarith)
          hfx_int ⟨_, hc_hi⟩
        rwa [TINT_DEF_00054_hkIntegral_eq hc_hi] at h
      have hpos : 0 < x - c := sub_pos.mpr hgt
      have heq_sl : (x - c)⁻¹ * (F x - F c) = (F x - F c) / (x - c) := by
        field_simp [ne_of_gt hpos]
      rw [heq_sl, abs_lt]
      have hl : f c - ε / 2 ≤ (F x - F c) / (x - c) := (le_div_iff₀ hpos).mpr hlo
      have hh : (F x - F c) / (x - c) ≤ f c + ε / 2 := (div_le_iff₀ hpos).mpr hhi
      constructor <;> linarith

end TratadoIntegracion.Chapter13.HKIntegralBasic
