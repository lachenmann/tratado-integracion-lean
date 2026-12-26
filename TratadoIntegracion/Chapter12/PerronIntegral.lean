/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter4.Volterra
import TratadoIntegracion.Chapter9.MonotoneDifferentiation

/-!
# Capítulo 12 (§12.5) — La integral de Perron (1914)

Formalización fiel (`TINT-LEAN-0013`, Fase 2/2) de:
- `TINT-LEM-00016` (§12.5.1): lema de monotonía por derivados de Dini.
- `TINT-DEF-00052` (§12.5.2): mayorantes, minorantes, integrales superior e inferior de Perron,
  espacio `𝒫([a, b])` e integral `perronIntegral`.
- `TINT-PRO-00059` (§12.5.3): separación, linealidad y monotonía, aditividad en subintervalos y
  extensión exacta de Riemann (`ℛ([a, b]) ⊆ 𝒫([a, b])`).
- `TINT-THM-00066` (§12.5.4): Teorema Fundamental del Cálculo de Perron para toda derivada finita
  e inclusión estricta `ℛ([0, 1]) ⊂neq 𝒫([0, 1])` vía la función de Volterra (`TINT-THM-00021`).

Aislamiento fundacional (`DQA-18`): los cuatro nodos son `choice-use: none` (cero `AC`, cero
`AC_omega`, cero `DC`).
-/

noncomputable section

namespace TratadoIntegracion.Chapter12.PerronIntegral

open Filter Topology
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter4.Volterra
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter9.MonotoneDifferentiation

/-! ### Auxiliares locales para `ExtReal` y derivados de Dini -/

private lemma ext_le_posInf (u : TINT_DEF_00015_ExtReal) :
    u ≤ TINT_DEF_00015_ExtReal.posInf := by
  cases u <;> simp [LE.le, TINT_DEF_00015_ExtReal.le]

private lemma ext_negInf_le (u : TINT_DEF_00015_ExtReal) :
    TINT_DEF_00015_ExtReal.negInf ≤ u := by
  cases u <;> simp [LE.le, TINT_DEF_00015_ExtReal.le]

private lemma ext_finite_le_iff {r s : ℝ} :
    TINT_DEF_00015_ExtReal.finite r ≤ .finite s ↔ r ≤ s := Iff.rfl

private lemma ext_finite_lt_iff {r s : ℝ} :
    TINT_DEF_00015_ExtReal.finite r < .finite s ↔ r < s := Iff.rfl

private lemma ext_le_extSup_of_mem {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal}
    (hx : x ∈ A) : x ≤ TINT_PRO_00023_extSup A :=
  (TINT_PRO_00023_isLUB_extSup A).1 hx

private lemma extSup_le_of_ub {A : Set TINT_DEF_00015_ExtReal} {u : TINT_DEF_00015_ExtReal}
    (h : ∀ x ∈ A, x ≤ u) : TINT_PRO_00023_extSup A ≤ u :=
  (TINT_PRO_00023_isLUB_extSup A).2 h

private lemma extInf_le_of_mem {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal}
    (hx : x ∈ A) : TINT_PRO_00023_extInf A ≤ x :=
  (TINT_PRO_00023_isGLB_extInf A).1 hx

private lemma le_extInf_of_lb {A : Set TINT_DEF_00015_ExtReal} {l : TINT_DEF_00015_ExtReal}
    (h : ∀ x ∈ A, l ≤ x) : l ≤ TINT_PRO_00023_extInf A :=
  (TINT_PRO_00023_isGLB_extInf A).2 h

private lemma diniLowerRight_le_diniUpperRight {a b : ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x < b) :
    TINT_DEF_00043_diniLowerRight a b f x ≤ TINT_DEF_00043_diniUpperRight a b f x := by
  refine extSup_le_of_ub ?_
  rintro _ ⟨δ₁, hδ₁, rfl⟩
  refine le_extInf_of_lb ?_
  rintro _ ⟨δ₂, hδ₂, rfl⟩
  let h := min (min δ₁ δ₂) (b - x) / 2
  have hh : 0 < h := by
    dsimp only [h]; have := lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hx); linarith
  have h1 : h < min δ₁ (b - x) := by
    dsimp only [h]
    linarith [lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hx),
      min_le_min_right (b - x) (min_le_left δ₁ δ₂)]
  have h2 : h < min δ₂ (b - x) := by
    dsimp only [h]
    linarith [lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hx),
      min_le_min_right (b - x) (min_le_right δ₁ δ₂)]
  exact le_trans (extInf_le_of_mem ⟨h, hh, h1, rfl⟩) (ext_le_extSup_of_mem ⟨h, hh, h2, rfl⟩)

private lemma diniLowerLeft_le_diniUpperLeft {a b : ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : a < x) :
    TINT_DEF_00043_diniLowerLeft a b f x ≤ TINT_DEF_00043_diniUpperLeft a b f x := by
  refine extSup_le_of_ub ?_
  rintro _ ⟨δ₁, hδ₁, rfl⟩
  refine le_extInf_of_lb ?_
  rintro _ ⟨δ₂, hδ₂, rfl⟩
  let h := min (min δ₁ δ₂) (x - a) / 2
  have hh : 0 < h := by
    dsimp only [h]; have := lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hx); linarith
  have h1 : h < min δ₁ (x - a) := by
    dsimp only [h]
    linarith [lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hx),
      min_le_min_right (x - a) (min_le_left δ₁ δ₂)]
  have h2 : h < min δ₂ (x - a) := by
    dsimp only [h]
    linarith [lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hx),
      min_le_min_right (x - a) (min_le_right δ₁ δ₂)]
  exact le_trans (extInf_le_of_mem ⟨h, hh, h1, rfl⟩) (ext_le_extSup_of_mem ⟨h, hh, h2, rfl⟩)

private lemma finite_lt_diniLowerRight_exists {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (hr : TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00043_diniLowerRight a b f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < min δ (b - x) → r < (f (x + h) - f x) / h := by
  have hex : ∃ u ∈ { u | ∃ δ : ℝ, 0 < δ ∧
      u = TINT_PRO_00023_extInf { v | ∃ h : ℝ, 0 < h ∧ h < min δ (b - x) ∧
        v = .finite ((f (x + h) - f x) / h) } }, TINT_DEF_00015_ExtReal.finite r < u := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (extSup_le_of_ub hno) hr
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ := hex
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  exact ext_finite_lt_iff.mp (lt_of_lt_of_le hlt (extInf_le_of_mem ⟨h, hh, hhδ, rfl⟩))

private lemma diniUpperRight_lt_finite_exists {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (hr : TINT_DEF_00043_diniUpperRight a b f x < TINT_DEF_00015_ExtReal.finite r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < min δ (b - x) → (f (x + h) - f x) / h < r := by
  have hex : ∃ u ∈ { u | ∃ δ : ℝ, 0 < δ ∧
      u = TINT_PRO_00023_extSup { v | ∃ h : ℝ, 0 < h ∧ h < min δ (b - x) ∧
        v = .finite ((f (x + h) - f x) / h) } }, u < TINT_DEF_00015_ExtReal.finite r := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (le_extInf_of_lb hno) hr
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ := hex
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  have hmem : TINT_DEF_00015_ExtReal.finite ((f (x + h) - f x) / h) ∈
      { v | ∃ h' : ℝ, 0 < h' ∧ h' < min δ (b - x) ∧
        v = .finite ((f (x + h') - f x) / h') } := ⟨h, hh, hhδ, rfl⟩
  exact ext_finite_lt_iff.mp (lt_of_le_of_lt (ext_le_extSup_of_mem hmem) hlt)

private lemma finite_lt_diniLowerLeft_exists {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (hr : TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00043_diniLowerLeft a b f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < min δ (x - a) → r < (f x - f (x - h)) / h := by
  have hex : ∃ u ∈ { u | ∃ δ : ℝ, 0 < δ ∧
      u = TINT_PRO_00023_extInf { v | ∃ h : ℝ, 0 < h ∧ h < min δ (x - a) ∧
        v = .finite ((f x - f (x - h)) / h) } }, TINT_DEF_00015_ExtReal.finite r < u := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (extSup_le_of_ub hno) hr
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ := hex
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  exact ext_finite_lt_iff.mp (lt_of_lt_of_le hlt (extInf_le_of_mem ⟨h, hh, hhδ, rfl⟩))

private lemma diniUpperLeft_lt_finite_exists {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (hr : TINT_DEF_00043_diniUpperLeft a b f x < TINT_DEF_00015_ExtReal.finite r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < min δ (x - a) → (f x - f (x - h)) / h < r := by
  have hex : ∃ u ∈ { u | ∃ δ : ℝ, 0 < δ ∧
      u = TINT_PRO_00023_extSup { v | ∃ h : ℝ, 0 < h ∧ h < min δ (x - a) ∧
        v = .finite ((f x - f (x - h)) / h) } }, u < TINT_DEF_00015_ExtReal.finite r := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (le_extInf_of_lb hno) hr
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ := hex
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  have hmem : TINT_DEF_00015_ExtReal.finite ((f x - f (x - h)) / h) ∈
      { v | ∃ h' : ℝ, 0 < h' ∧ h' < min δ (x - a) ∧
        v = .finite ((f x - f (x - h')) / h') } := ⟨h, hh, hhδ, rfl⟩
  exact ext_finite_lt_iff.mp (lt_of_le_of_lt (ext_le_extSup_of_mem hmem) hlt)

private lemma le_diniLowerRight_of_eventually {a b : ℝ} {f : ℝ → ℝ} {x r δ : ℝ}
    (hδ : 0 < δ) (hprop : ∀ h : ℝ, 0 < h → h < min δ (b - x) → r ≤ (f (x + h) - f x) / h) :
    TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerRight a b f x := by
  refine le_trans ?_ (ext_le_extSup_of_mem ⟨δ, hδ, rfl⟩)
  refine le_extInf_of_lb ?_
  rintro _ ⟨h, hh, hhδ, rfl⟩
  exact ext_finite_le_iff.mpr (hprop h hh hhδ)

private lemma le_diniLowerLeft_of_eventually {a b : ℝ} {f : ℝ → ℝ} {x r δ : ℝ}
    (hδ : 0 < δ) (hprop : ∀ h : ℝ, 0 < h → h < min δ (x - a) → r ≤ (f x - f (x - h)) / h) :
    TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerLeft a b f x := by
  refine le_trans ?_ (ext_le_extSup_of_mem ⟨δ, hδ, rfl⟩)
  refine le_extInf_of_lb ?_
  rintro _ ⟨h, hh, hhδ, rfl⟩
  exact ext_finite_le_iff.mpr (hprop h hh hhδ)

private lemma diniUpperRight_le_of_eventually {a b : ℝ} {f : ℝ → ℝ} {x r δ : ℝ}
    (hδ : 0 < δ) (hprop : ∀ h : ℝ, 0 < h → h < min δ (b - x) → (f (x + h) - f x) / h ≤ r) :
    TINT_DEF_00043_diniUpperRight a b f x ≤ TINT_DEF_00015_ExtReal.finite r := by
  refine le_trans (extInf_le_of_mem ⟨δ, hδ, rfl⟩) ?_
  refine extSup_le_of_ub ?_
  rintro _ ⟨h, hh, hhδ, rfl⟩
  exact ext_finite_le_iff.mpr (hprop h hh hhδ)

private lemma diniUpperLeft_le_of_eventually {a b : ℝ} {f : ℝ → ℝ} {x r δ : ℝ}
    (hδ : 0 < δ) (hprop : ∀ h : ℝ, 0 < h → h < min δ (x - a) → (f x - f (x - h)) / h ≤ r) :
    TINT_DEF_00043_diniUpperLeft a b f x ≤ TINT_DEF_00015_ExtReal.finite r := by
  refine le_trans (extInf_le_of_mem ⟨δ, hδ, rfl⟩) ?_
  refine extSup_le_of_ub ?_
  rintro _ ⟨h, hh, hhδ, rfl⟩
  exact ext_finite_le_iff.mpr (hprop h hh hhδ)

private lemma le_diniLowerRight_of_forall_sub {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (h : ∀ η : ℝ, 0 < η → TINT_DEF_00015_ExtReal.finite (r - η) ≤ TINT_DEF_00043_diniLowerRight a b f x) :
    TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerRight a b f x := by
  cases hv : TINT_DEF_00043_diniLowerRight a b f x with
  | posInf => exact ext_le_posInf _
  | negInf =>
    have := h 1 zero_lt_one; rw [hv] at this; exact (nomatch this)
  | finite s =>
    refine ext_finite_le_iff.mpr ?_
    by_contra hlt; push Not at hlt
    have := h ((r - s) / 2) (by linarith); rw [hv] at this
    exact not_le_of_gt (by linarith : s < r - (r - s) / 2) (ext_finite_le_iff.mp this)

private lemma le_diniLowerLeft_of_forall_sub {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (h : ∀ η : ℝ, 0 < η → TINT_DEF_00015_ExtReal.finite (r - η) ≤ TINT_DEF_00043_diniLowerLeft a b f x) :
    TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerLeft a b f x := by
  cases hv : TINT_DEF_00043_diniLowerLeft a b f x with
  | posInf => exact ext_le_posInf _
  | negInf =>
    have := h 1 zero_lt_one; rw [hv] at this; exact (nomatch this)
  | finite s =>
    refine ext_finite_le_iff.mpr ?_
    by_contra hlt; push Not at hlt
    have := h ((r - s) / 2) (by linarith); rw [hv] at this
    exact not_le_of_gt (by linarith : s < r - (r - s) / 2) (ext_finite_le_iff.mp this)

private lemma diniUpperRight_le_of_forall_add {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (h : ∀ η : ℝ, 0 < η → TINT_DEF_00043_diniUpperRight a b f x ≤ TINT_DEF_00015_ExtReal.finite (r + η)) :
    TINT_DEF_00043_diniUpperRight a b f x ≤ TINT_DEF_00015_ExtReal.finite r := by
  cases hv : TINT_DEF_00043_diniUpperRight a b f x with
  | negInf => exact ext_negInf_le _
  | posInf =>
    have := h 1 zero_lt_one; rw [hv] at this; exact (nomatch this)
  | finite s =>
    refine ext_finite_le_iff.mpr ?_
    by_contra hlt; push Not at hlt
    have := h ((s - r) / 2) (by linarith); rw [hv] at this
    exact not_le_of_gt (by linarith : r + (s - r) / 2 < s) (ext_finite_le_iff.mp this)

private lemma diniUpperLeft_le_of_forall_add {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (h : ∀ η : ℝ, 0 < η → TINT_DEF_00043_diniUpperLeft a b f x ≤ TINT_DEF_00015_ExtReal.finite (r + η)) :
    TINT_DEF_00043_diniUpperLeft a b f x ≤ TINT_DEF_00015_ExtReal.finite r := by
  cases hv : TINT_DEF_00043_diniUpperLeft a b f x with
  | negInf => exact ext_negInf_le _
  | posInf =>
    have := h 1 zero_lt_one; rw [hv] at this; exact (nomatch this)
  | finite s =>
    refine ext_finite_le_iff.mpr ?_
    by_contra hlt; push Not at hlt
    have := h ((s - r) / 2) (by linarith); rw [hv] at this
    exact not_le_of_gt (by linarith : r + (s - r) / 2 < s) (ext_finite_le_iff.mp this)

private lemma dni_neg_right_clean {a b : ℝ} {f : ℝ → ℝ} {x : ℝ} :
    ∀ r : ℝ,
      (TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerRight a b (fun t => -f t) x ↔
        TINT_DEF_00043_diniUpperRight a b f x ≤ TINT_DEF_00015_ExtReal.finite (-r)) ∧
      (TINT_DEF_00043_diniUpperRight a b (fun t => -f t) x ≤ TINT_DEF_00015_ExtReal.finite r ↔
        TINT_DEF_00015_ExtReal.finite (-r) ≤ TINT_DEF_00043_diniLowerRight a b f x) := fun r => by
  have h1 : TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerRight a b (fun t => -f t) x ↔
      TINT_DEF_00043_diniUpperRight a b f x ≤ TINT_DEF_00015_ExtReal.finite (-r) := by
    constructor
    · intro h
      refine diniUpperRight_le_of_forall_add fun η hη => ?_
      obtain ⟨δ, hδ, hprop⟩ := finite_lt_diniLowerRight_exists (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : r - η < r)) h)
      refine diniUpperRight_le_of_eventually hδ fun k hk hkδ => ?_
      have hq := hprop k hk hkδ
      have hrew : (-f (x + k) - -f x) / k = -((f (x + k) - f x) / k) := by ring
      linarith
    · intro h
      refine le_diniLowerRight_of_forall_sub fun η hη => ?_
      obtain ⟨δ, hδ, hprop⟩ := diniUpperRight_lt_finite_exists (lt_of_le_of_lt h (ext_finite_lt_iff.mpr (by linarith : -r < -r + η)))
      refine le_diniLowerRight_of_eventually hδ fun k hk hkδ => ?_
      have hq := hprop k hk hkδ
      have hrew : (-f (x + k) - -f x) / k = -((f (x + k) - f x) / k) := by ring
      linarith
  have h2 : TINT_DEF_00043_diniUpperRight a b (fun t => -f t) x ≤ TINT_DEF_00015_ExtReal.finite r ↔
      TINT_DEF_00015_ExtReal.finite (-r) ≤ TINT_DEF_00043_diniLowerRight a b f x := by
    constructor
    · intro h
      refine le_diniLowerRight_of_forall_sub fun η hη => ?_
      obtain ⟨δ, hδ, hprop⟩ := diniUpperRight_lt_finite_exists (lt_of_le_of_lt h (ext_finite_lt_iff.mpr (by linarith : r < r + η)))
      refine le_diniLowerRight_of_eventually hδ fun k hk hkδ => ?_
      have hq := hprop k hk hkδ
      have hrew : (-f (x + k) - -f x) / k = -((f (x + k) - f x) / k) := by ring
      linarith
    · intro h
      refine diniUpperRight_le_of_forall_add fun η hη => ?_
      obtain ⟨δ, hδ, hprop⟩ := finite_lt_diniLowerRight_exists (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : -r - η < -r)) h)
      refine diniUpperRight_le_of_eventually hδ fun k hk hkδ => ?_
      have hq := hprop k hk hkδ
      have hrew : (-f (x + k) - -f x) / k = -((f (x + k) - f x) / k) := by ring
      linarith
  exact ⟨h1, h2⟩

private lemma dni_neg_left_clean {a b : ℝ} {f : ℝ → ℝ} {x : ℝ} :
    ∀ r : ℝ,
      (TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerLeft a b (fun t => -f t) x ↔
        TINT_DEF_00043_diniUpperLeft a b f x ≤ TINT_DEF_00015_ExtReal.finite (-r)) ∧
      (TINT_DEF_00043_diniUpperLeft a b (fun t => -f t) x ≤ TINT_DEF_00015_ExtReal.finite r ↔
        TINT_DEF_00015_ExtReal.finite (-r) ≤ TINT_DEF_00043_diniLowerLeft a b f x) := fun r => by
  have h1 : TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerLeft a b (fun t => -f t) x ↔
      TINT_DEF_00043_diniUpperLeft a b f x ≤ TINT_DEF_00015_ExtReal.finite (-r) := by
    constructor
    · intro h
      refine diniUpperLeft_le_of_forall_add fun η hη => ?_
      obtain ⟨δ, hδ, hprop⟩ := finite_lt_diniLowerLeft_exists (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : r - η < r)) h)
      refine diniUpperLeft_le_of_eventually hδ fun k hk hkδ => ?_
      have hq := hprop k hk hkδ
      have hrew : (-f x - -f (x - k)) / k = -((f x - f (x - k)) / k) := by ring
      linarith
    · intro h
      refine le_diniLowerLeft_of_forall_sub fun η hη => ?_
      obtain ⟨δ, hδ, hprop⟩ := diniUpperLeft_lt_finite_exists (lt_of_le_of_lt h (ext_finite_lt_iff.mpr (by linarith : -r < -r + η)))
      refine le_diniLowerLeft_of_eventually hδ fun k hk hkδ => ?_
      have hq := hprop k hk hkδ
      have hrew : (-f x - -f (x - k)) / k = -((f x - f (x - k)) / k) := by ring
      linarith
  have h2 : TINT_DEF_00043_diniUpperLeft a b (fun t => -f t) x ≤ TINT_DEF_00015_ExtReal.finite r ↔
      TINT_DEF_00015_ExtReal.finite (-r) ≤ TINT_DEF_00043_diniLowerLeft a b f x := by
    constructor
    · intro h
      refine le_diniLowerLeft_of_forall_sub fun η hη => ?_
      obtain ⟨δ, hδ, hprop⟩ := diniUpperLeft_lt_finite_exists (lt_of_le_of_lt h (ext_finite_lt_iff.mpr (by linarith : r < r + η)))
      refine le_diniLowerLeft_of_eventually hδ fun k hk hkδ => ?_
      have hq := hprop k hk hkδ
      have hrew : (-f x - -f (x - k)) / k = -((f x - f (x - k)) / k) := by ring
      linarith
    · intro h
      refine diniUpperLeft_le_of_forall_add fun η hη => ?_
      obtain ⟨δ, hδ, hprop⟩ := finite_lt_diniLowerLeft_exists (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : -r - η < -r)) h)
      refine diniUpperLeft_le_of_eventually hδ fun k hk hkδ => ?_
      have hq := hprop k hk hkδ
      have hrew : (-f x - -f (x - k)) / k = -((f x - f (x - k)) / k) := by ring
      linarith
  exact ⟨h1, h2⟩

private lemma dni_smul_pos {a b α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} {x : ℝ} {r : ℝ} :
    (TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerRight a b f x →
      TINT_DEF_00015_ExtReal.finite (α * r) ≤ TINT_DEF_00043_diniLowerRight a b (fun t => α * f t) x) ∧
    (TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerLeft a b f x →
      TINT_DEF_00015_ExtReal.finite (α * r) ≤ TINT_DEF_00043_diniLowerLeft a b (fun t => α * f t) x) ∧
    (TINT_DEF_00043_diniUpperRight a b f x ≤ TINT_DEF_00015_ExtReal.finite r →
      TINT_DEF_00043_diniUpperRight a b (fun t => α * f t) x ≤ TINT_DEF_00015_ExtReal.finite (α * r)) ∧
    (TINT_DEF_00043_diniUpperLeft a b f x ≤ TINT_DEF_00015_ExtReal.finite r →
      TINT_DEF_00043_diniUpperLeft a b (fun t => α * f t) x ≤ TINT_DEF_00015_ExtReal.finite (α * r)) := by
  refine ⟨fun h => le_diniLowerRight_of_forall_sub fun η hη => ?_,
          fun h => le_diniLowerLeft_of_forall_sub fun η hη => ?_,
          fun h => diniUpperRight_le_of_forall_add fun η hη => ?_,
          fun h => diniUpperLeft_le_of_forall_add fun η hη => ?_⟩
  · obtain ⟨δ, hδ, hprop⟩ := finite_lt_diniLowerRight_exists
      (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith [div_pos hη hα] : r - η / α < r)) h)
    refine le_diniLowerRight_of_eventually hδ fun k hk hkδ => ?_
    have hq := hprop k hk hkδ
    have : (α * f (x + k) - α * f x) / k = α * ((f (x + k) - f x) / k) := by ring
    rw [this]; nlinarith [mul_div_cancel₀ η hα.ne']
  · obtain ⟨δ, hδ, hprop⟩ := finite_lt_diniLowerLeft_exists
      (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith [div_pos hη hα] : r - η / α < r)) h)
    refine le_diniLowerLeft_of_eventually hδ fun k hk hkδ => ?_
    have hq := hprop k hk hkδ
    have : (α * f x - α * f (x - k)) / k = α * ((f x - f (x - k)) / k) := by ring
    rw [this]; nlinarith [mul_div_cancel₀ η hα.ne']
  · obtain ⟨δ, hδ, hprop⟩ := diniUpperRight_lt_finite_exists
      (lt_of_le_of_lt h (ext_finite_lt_iff.mpr (by linarith [div_pos hη hα] : r < r + η / α)))
    refine diniUpperRight_le_of_eventually hδ fun k hk hkδ => ?_
    have hq := hprop k hk hkδ
    have : (α * f (x + k) - α * f x) / k = α * ((f (x + k) - f x) / k) := by ring
    rw [this]; nlinarith [mul_div_cancel₀ η hα.ne']
  · obtain ⟨δ, hδ, hprop⟩ := diniUpperLeft_lt_finite_exists
      (lt_of_le_of_lt h (ext_finite_lt_iff.mpr (by linarith [div_pos hη hα] : r < r + η / α)))
    refine diniUpperLeft_le_of_eventually hδ fun k hk hkδ => ?_
    have hq := hprop k hk hkδ
    have : (α * f x - α * f (x - k)) / k = α * ((f x - f (x - k)) / k) := by ring
    rw [this]; nlinarith [mul_div_cancel₀ η hα.ne']

/-! ### `TINT-LEM-00016` (§12.5.1) — Lema de monotonía por derivados de Dini -/

/-- `TINT-LEM-00016` (Parte 1): Si `H` es continua en `[a, b]` (`a < b`) y `D⁺ H(x) ≥ 0`
para todo `x ∈ [a, b)`, entonces `H` es no decreciente en `[a, b]`. -/
theorem TINT_LEM_00016_dini_monotone_right {a b : ℝ} (_hab : a < b) {H : ℝ → ℝ}
    (hcont : ContinuousOn H (Set.Icc a b))
    (hD : ∀ x ∈ Set.Ico a b, TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniUpperRight a b H x) :
    MonotoneOn H (Set.Icc a b) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  suffices hε_all : ∀ ε : ℝ, 0 < ε → H u - ε * (v - u) ≤ H v by
    by_contra hbad; push Not at hbad
    have h := hε_all ((H u - H v) / (2 * (v - u))) (by positivity)
    have hcalc : (H u - H v) / (2 * (v - u)) * (v - u) = (H u - H v) / 2 := by
      field_simp [sub_ne_zero.mpr hlt.ne']
    linarith
  intro ε hε
  let Hε : ℝ → ℝ := fun x => H x + ε * (x - a)
  have hHε_cont : ContinuousOn Hε (Set.Icc a b) :=
    hcont.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  let S : Set ℝ := { x ∈ Set.Icc u v | Hε u ≤ Hε x }
  have hS_ne : S.Nonempty := ⟨u, ⟨le_rfl, le_of_lt hlt⟩, le_rfl⟩
  have hS_bdd : BddAbove S := ⟨v, fun _ hx => hx.1.2⟩
  let c := sSup S
  have hc_ge_u : u ≤ c := le_csSup hS_bdd ⟨⟨le_rfl, le_of_lt hlt⟩, le_rfl⟩
  have hc_le_v : c ≤ v := csSup_le hS_ne fun _ hx => hx.1.2
  have hc_Icc : c ∈ Set.Icc a b := ⟨le_trans hu.1 hc_ge_u, le_trans hc_le_v hv.2⟩
  have hc_mem : c ∈ S := by
    refine ⟨⟨hc_ge_u, hc_le_v⟩, ?_⟩
    by_contra hclt; push Not at hclt
    obtain ⟨δ, hδ, hprop⟩ := Metric.continuousWithinAt_iff.mp (hHε_cont c hc_Icc)
      (Hε u - Hε c) (by linarith)
    obtain ⟨x, hxS, hxc⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : c - δ < c)
    have hx_le : x ≤ c := le_csSup hS_bdd hxS
    have hx_Icc : x ∈ Set.Icc a b := ⟨le_trans hu.1 hxS.1.1, le_trans hxS.1.2 hv.2⟩
    have hdist : dist x c < δ := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx_le)]; linarith
    have hclose := hprop hx_Icc hdist; rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2, hxS.2]
  have hc_eq_v : c = v := by
    by_contra hne
    have hcv : c < v := lt_of_le_of_ne hc_le_v hne
    have hc_Ico : c ∈ Set.Ico a b := ⟨le_trans hu.1 hc_ge_u, lt_of_lt_of_le hcv hv.2⟩
    have hD_c := hD c hc_Ico
    have hlt_sup : TINT_DEF_00015_ExtReal.finite (-(ε / 2)) <
        TINT_PRO_00023_extSup { w | ∃ h : ℝ, 0 < h ∧ h < min (v - c) (b - c) ∧
          w = .finite ((H (c + h) - H c) / h) } := by
      have h1 := le_trans hD_c (extInf_le_of_mem ⟨v - c, sub_pos.mpr hcv, rfl⟩)
      exact lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : -(ε / 2) < 0)) h1
    have hex : ∃ w ∈ { w | ∃ h : ℝ, 0 < h ∧ h < min (v - c) (b - c) ∧
        w = .finite ((H (c + h) - H c) / h) }, TINT_DEF_00015_ExtReal.finite (-(ε / 2)) < w := by
      by_contra hno; push Not at hno
      exact not_lt_of_ge (extSup_le_of_ub hno) hlt_sup
    obtain ⟨_, ⟨h, hh, hh_lt, rfl⟩, hq⟩ := hex
    have hq_r : -(ε / 2) < (H (c + h) - H c) / h := ext_finite_lt_iff.mp hq
    have hinc : 0 < Hε (c + h) - Hε c := by
      have hslope : (Hε (c + h) - Hε c) / h = (H (c + h) - H c) / h + ε := by
        dsimp only [Hε]; field_simp [hh.ne']; ring
      have : 0 < (Hε (c + h) - Hε c) / h := by linarith
      exact (div_pos_iff_of_pos_right hh).mp this
    have hch_mem : c + h ∈ S :=
      ⟨⟨by linarith, by linarith [lt_of_lt_of_le hh_lt (min_le_left _ _)]⟩, by linarith [hc_mem.2]⟩
    linarith [le_csSup hS_bdd hch_mem]
  have hHv : Hε u ≤ Hε v := hc_eq_v ▸ hc_mem.2
  dsimp only [Hε] at hHv; linarith

/-- `TINT-LEM-00016`: Lema de monotonía por derivados de Dini (versiones derecha e izquierda,
tanto con `D⁺`/`D⁻` como con `D₊`/`D₋`). -/
theorem TINT_LEM_00016_dini_monotone {a b : ℝ} (hab : a < b) {H : ℝ → ℝ}
    (hcont : ContinuousOn H (Set.Icc a b)) :
    ((∀ x ∈ Set.Ico a b, TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniUpperRight a b H x) →
      MonotoneOn H (Set.Icc a b)) ∧
    ((∀ x ∈ Set.Ico a b, TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniLowerRight a b H x) →
      MonotoneOn H (Set.Icc a b)) ∧
    ((∀ x ∈ Set.Ioc a b, TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniUpperLeft a b H x) →
      MonotoneOn H (Set.Icc a b)) ∧
    ((∀ x ∈ Set.Ioc a b, TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniLowerLeft a b H x) →
      MonotoneOn H (Set.Icc a b)) := by
  have hR_up : (∀ x ∈ Set.Ico a b, TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniUpperRight a b H x) →
      MonotoneOn H (Set.Icc a b) := TINT_LEM_00016_dini_monotone_right hab hcont
  have hR_lo : (∀ x ∈ Set.Ico a b, TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniLowerRight a b H x) →
      MonotoneOn H (Set.Icc a b) := fun hD =>
    hR_up fun x hx => le_trans (hD x hx) (diniLowerRight_le_diniUpperRight hx.2)
  have hL_up : (∀ x ∈ Set.Ioc a b, TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniUpperLeft a b H x) →
      MonotoneOn H (Set.Icc a b) := fun hD => by
    let K : ℝ → ℝ := fun y => -H (-y)
    have hK_cont : ContinuousOn K (Set.Icc (-b) (-a)) :=
      (hcont.comp continuous_neg.continuousOn fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩).neg
    have hK_mono : MonotoneOn K (Set.Icc (-b) (-a)) :=
      TINT_LEM_00016_dini_monotone_right (by linarith : -b < -a) hK_cont fun y hy => by
        have hx : -y ∈ Set.Ioc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hEq : TINT_DEF_00043_diniUpperRight (-b) (-a) K y =
            TINT_DEF_00043_diniUpperLeft a b H (-y) := by
          have hb_eq : -a - y = -y - a := by ring
          unfold TINT_DEF_00043_diniUpperRight TINT_DEF_00043_diniUpperLeft
          congr 1; ext u; constructor
          · rintro ⟨δ, hδ, rfl⟩
            refine ⟨δ, hδ, ?_⟩; congr 1; ext v; constructor
            · rintro ⟨h, hh, hhδ, rfl⟩
              exact ⟨h, hh, by rwa [← hb_eq],
                by dsimp only [K]; rw [show -(y + h) = -y - h by ring]; congr 1; ring⟩
            · rintro ⟨h, hh, hhδ, rfl⟩
              exact ⟨h, hh, by rwa [hb_eq],
                by dsimp only [K]; rw [show -(y + h) = -y - h by ring]; congr 1; ring⟩
          · rintro ⟨δ, hδ, rfl⟩
            refine ⟨δ, hδ, ?_⟩; congr 1; ext v; constructor
            · rintro ⟨h, hh, hhδ, rfl⟩
              exact ⟨h, hh, by rwa [hb_eq],
                by dsimp only [K]; rw [show -(y + h) = -y - h by ring]; congr 1; ring⟩
            · rintro ⟨h, hh, hhδ, rfl⟩
              exact ⟨h, hh, by rwa [← hb_eq],
                by dsimp only [K]; rw [show -(y + h) = -y - h by ring]; congr 1; ring⟩
        rw [hEq]; exact hD (-y) hx
    intro u hu v hv huv
    have h := hK_mono ⟨by linarith [hv.2], by linarith [hv.1]⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith : -v ≤ -u)
    dsimp only [K] at h; rw [neg_neg, neg_neg] at h; linarith
  have hL_lo : (∀ x ∈ Set.Ioc a b, TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniLowerLeft a b H x) →
      MonotoneOn H (Set.Icc a b) := fun hD =>
    hL_up fun x hx => le_trans (hD x hx) (diniLowerLeft_le_diniUpperLeft hx.1)
  exact ⟨hR_up, hR_lo, hL_up, hL_lo⟩

/-! ### `TINT-DEF-00052` (§12.5.2) — Mayorantes, minorantes e integral de Perron -/

/-- `TINT-DEF-00052` (Parte 1): `M` es una mayorante de `f` en `[a, b]`. -/
def TINT_DEF_00052_IsMajorant (a b : ℝ) (f M : ℝ → ℝ) : Prop :=
  ContinuousOn M (Set.Icc a b) ∧
  M a = 0 ∧
  (∀ x ∈ Set.Ico a b,
    TINT_DEF_00015_ExtReal.negInf < TINT_DEF_00043_diniLowerRight a b M x ∧
    TINT_DEF_00015_ExtReal.finite (f x) ≤ TINT_DEF_00043_diniLowerRight a b M x) ∧
  (∀ x ∈ Set.Ioc a b,
    TINT_DEF_00015_ExtReal.negInf < TINT_DEF_00043_diniLowerLeft a b M x ∧
    TINT_DEF_00015_ExtReal.finite (f x) ≤ TINT_DEF_00043_diniLowerLeft a b M x)

/-- `TINT-DEF-00052` (Parte 2): `m` es una minorante de `f` en `[a, b]`. -/
def TINT_DEF_00052_IsMinorant (a b : ℝ) (f m : ℝ → ℝ) : Prop :=
  ContinuousOn m (Set.Icc a b) ∧
  m a = 0 ∧
  (∀ x ∈ Set.Ico a b,
    TINT_DEF_00043_diniUpperRight a b m x < TINT_DEF_00015_ExtReal.posInf ∧
    TINT_DEF_00043_diniUpperRight a b m x ≤ TINT_DEF_00015_ExtReal.finite (f x)) ∧
  (∀ x ∈ Set.Ioc a b,
    TINT_DEF_00043_diniUpperLeft a b m x < TINT_DEF_00015_ExtReal.posInf ∧
    TINT_DEF_00043_diniUpperLeft a b m x ≤ TINT_DEF_00015_ExtReal.finite (f x))

/-- `TINT-DEF-00052` (Parte 3a): Integral superior de Perron en `ExtReal`. -/
def TINT_DEF_00052_upperPerron (a b : ℝ) (f : ℝ → ℝ) : TINT_DEF_00015_ExtReal :=
  TINT_PRO_00023_extInf { v | ∃ M : ℝ → ℝ, TINT_DEF_00052_IsMajorant a b f M ∧ v = .finite (M b) }

/-- `TINT-DEF-00052` (Parte 3b): Integral inferior de Perron en `ExtReal`. -/
def TINT_DEF_00052_lowerPerron (a b : ℝ) (f : ℝ → ℝ) : TINT_DEF_00015_ExtReal :=
  TINT_PRO_00023_extSup { v | ∃ m : ℝ → ℝ, TINT_DEF_00052_IsMinorant a b f m ∧ v = .finite (m b) }

/-- `TINT-DEF-00052` (Parte 4a): `f` es Perron-integrable en `[a, b]` (`f ∈ 𝒫([a, b])`). -/
def TINT_DEF_00052_PerronIntegrable (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  (∃ M : ℝ → ℝ, TINT_DEF_00052_IsMajorant a b f M) ∧
  (∃ m : ℝ → ℝ, TINT_DEF_00052_IsMinorant a b f m) ∧
  ∃ I : ℝ,
    TINT_DEF_00052_lowerPerron a b f = .finite I ∧
    TINT_DEF_00052_upperPerron a b f = .finite I

/-- `TINT-DEF-00052` (Parte 4b): Valor de la integral de Perron (con convención `0` en `a = b`). -/
def TINT_DEF_00052_perronIntegral (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  if a = b then 0
  else match TINT_DEF_00052_upperPerron a b f with
    | .finite I => I
    | _ => 0

/-! ### `TINT-PRO-00059` (§12.5.3) — Propiedades estructurales de la integral de Perron -/

/-- `TINT-PRO-00059` (Parte 1): Separación `M - m` monótona, `m b ≤ M b` y `𝒫_inf ≤ 𝒫_sup`. -/
theorem TINT_PRO_00059_separation {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} :
    (∀ M m : ℝ → ℝ, TINT_DEF_00052_IsMajorant a b f M → TINT_DEF_00052_IsMinorant a b f m →
      MonotoneOn (fun x => M x - m x) (Set.Icc a b) ∧ m b ≤ M b) ∧
    TINT_DEF_00052_lowerPerron a b f ≤ TINT_DEF_00052_upperPerron a b f := by
  have hsep : ∀ M m : ℝ → ℝ, TINT_DEF_00052_IsMajorant a b f M → TINT_DEF_00052_IsMinorant a b f m →
      MonotoneOn (fun x => M x - m x) (Set.Icc a b) ∧ m b ≤ M b := fun M m hM hm => by
    have hmono : MonotoneOn (fun x => M x - m x) (Set.Icc a b) :=
      (TINT_LEM_00016_dini_monotone hab (hM.1.sub hm.1)).2.1 fun x hx =>
        le_diniLowerRight_of_forall_sub fun η hη => by
          obtain ⟨δ₁, hδ₁, hp₁⟩ := finite_lt_diniLowerRight_exists
            (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : f x - η / 2 < f x)) (hM.2.2.1 x hx).2)
          obtain ⟨δ₂, hδ₂, hp₂⟩ := diniUpperRight_lt_finite_exists
            (lt_of_le_of_lt (hm.2.2.1 x hx).2 (ext_finite_lt_iff.mpr (by linarith : f x < f x + η / 2)))
          refine le_diniLowerRight_of_eventually (lt_min hδ₁ hδ₂) fun h hh hhδ => ?_
          have h1 := hp₁ h hh (lt_of_lt_of_le hhδ (min_le_min_right _ (min_le_left _ _)))
          have h2 := hp₂ h hh (lt_of_lt_of_le hhδ (min_le_min_right _ (min_le_right _ _)))
          change 0 - η ≤ ((M (x + h) - m (x + h)) - (M x - m x)) / h
          have hrew : ((M (x + h) - m (x + h)) - (M x - m x)) / h =
              (M (x + h) - M x) / h - (m (x + h) - m x) / h := by ring
          rw [hrew]; linarith
    have hle := hmono ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)
    exact ⟨hmono, by linarith [hM.2.1, hm.2.1]⟩
  refine ⟨hsep, ?_⟩
  refine extSup_le_of_ub ?_
  rintro _ ⟨m, hm, rfl⟩
  refine le_extInf_of_lb ?_
  rintro _ ⟨M, hM, rfl⟩
  exact ext_finite_le_iff.mpr (hsep M m hM hm).2

private lemma perron_eps_criterion {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} :
    TINT_DEF_00052_PerronIntegrable a b f ↔
    ∀ ε : ℝ, 0 < ε → ∃ M m : ℝ → ℝ,
      TINT_DEF_00052_IsMajorant a b f M ∧ TINT_DEF_00052_IsMinorant a b f m ∧ M b - m b < ε := by
  constructor
  · rintro ⟨⟨M₀, hM₀⟩, ⟨m₀, hm₀⟩, I, hlo, hhi⟩ ε hε
    have hexM : ∃ v ∈ { v | ∃ M, TINT_DEF_00052_IsMajorant a b f M ∧ v = .finite (M b) },
        v < TINT_DEF_00015_ExtReal.finite (I + ε / 2) := by
      by_contra hno; push Not at hno
      have := le_extInf_of_lb hno; change TINT_DEF_00015_ExtReal.finite (I + ε / 2) ≤ TINT_DEF_00052_upperPerron a b f at this
      rw [hhi] at this; exact not_le_of_gt (by linarith : I < I + ε / 2) (ext_finite_le_iff.mp this)
    have hexm : ∃ v ∈ { v | ∃ m, TINT_DEF_00052_IsMinorant a b f m ∧ v = .finite (m b) },
        TINT_DEF_00015_ExtReal.finite (I - ε / 2) < v := by
      by_contra hno; push Not at hno
      have := extSup_le_of_ub hno; change TINT_DEF_00052_lowerPerron a b f ≤ TINT_DEF_00015_ExtReal.finite (I - ε / 2) at this
      rw [hlo] at this; exact not_le_of_gt (by linarith : I - ε / 2 < I) (ext_finite_le_iff.mp this)
    obtain ⟨_, ⟨M, hM, rfl⟩, hMb⟩ := hexM
    obtain ⟨_, ⟨m, hm, rfl⟩, hmb⟩ := hexm
    exact ⟨M, m, hM, hm, by linarith [ext_finite_lt_iff.mp hMb, ext_finite_lt_iff.mp hmb]⟩
  · intro hcrit
    obtain ⟨M₀, m₀, hM₀, hm₀, _⟩ := hcrit 1 zero_lt_one
    have hsep := (TINT_PRO_00059_separation hab (f := f)).2
    have hlo_ne_negInf : TINT_DEF_00052_lowerPerron a b f ≠ .negInf := by
      have hle : TINT_DEF_00015_ExtReal.finite (m₀ b) ≤ TINT_DEF_00052_lowerPerron a b f :=
        ext_le_extSup_of_mem ⟨m₀, hm₀, rfl⟩
      intro heq; rw [heq] at hle; exact (nomatch hle)
    have hhi_ne_posInf : TINT_DEF_00052_upperPerron a b f ≠ .posInf := by
      have hle : TINT_DEF_00052_upperPerron a b f ≤ TINT_DEF_00015_ExtReal.finite (M₀ b) :=
        extInf_le_of_mem ⟨M₀, hM₀, rfl⟩
      intro heq; rw [heq] at hle; exact (nomatch hle)
    cases hlo : TINT_DEF_00052_lowerPerron a b f with
    | negInf => exact (hlo_ne_negInf hlo).elim
    | posInf =>
      rw [hlo] at hsep
      cases hhi : TINT_DEF_00052_upperPerron a b f with
      | posInf => exact (hhi_ne_posInf hhi).elim
      | negInf => rw [hhi] at hsep; exact (nomatch hsep)
      | finite _ => rw [hhi] at hsep; exact (nomatch hsep)
    | finite I₁ =>
      cases hhi : TINT_DEF_00052_upperPerron a b f with
      | posInf => exact (hhi_ne_posInf hhi).elim
      | negInf => rw [hlo, hhi] at hsep; exact (nomatch hsep)
      | finite I₂ =>
        rw [hlo, hhi] at hsep
        have h12 : I₁ ≤ I₂ := ext_finite_le_iff.mp hsep
        have heq : I₁ = I₂ := by
          by_contra hne
          have hlt : I₁ < I₂ := lt_of_le_of_ne h12 hne
          obtain ⟨M, m, hM, hm, hgap⟩ := hcrit (I₂ - I₁) (by linarith)
          have hm_le : m b ≤ I₁ := ext_finite_le_iff.mp (by
            have := ext_le_extSup_of_mem (A := { v | ∃ m, TINT_DEF_00052_IsMinorant a b f m ∧ v = .finite (m b) }) ⟨m, hm, rfl⟩
            change _ ≤ TINT_DEF_00052_lowerPerron a b f at this; rwa [hlo] at this)
          have hI₂_le : I₂ ≤ M b := ext_finite_le_iff.mp (by
            have := extInf_le_of_mem (A := { v | ∃ M, TINT_DEF_00052_IsMajorant a b f M ∧ v = .finite (M b) }) ⟨M, hM, rfl⟩
            change TINT_DEF_00052_upperPerron a b f ≤ _ at this; rwa [hhi] at this)
          linarith
        exact ⟨⟨M₀, hM₀⟩, ⟨m₀, hm₀⟩, I₁, hlo, heq ▸ hhi⟩

private lemma perron_bounds_of_maj_min {a b : ℝ} (hab : a < b) {f M m : ℝ → ℝ}
    (hf : TINT_DEF_00052_PerronIntegrable a b f)
    (hM : TINT_DEF_00052_IsMajorant a b f M) (hm : TINT_DEF_00052_IsMinorant a b f m) :
    m b ≤ TINT_DEF_00052_perronIntegral a b f ∧ TINT_DEF_00052_perronIntegral a b f ≤ M b := by
  obtain ⟨_, _, I, hlo, hhi⟩ := hf
  have hval : TINT_DEF_00052_perronIntegral a b f = I := by
    unfold TINT_DEF_00052_perronIntegral; rw [if_neg hab.ne, hhi]
  rw [hval]
  refine ⟨ext_finite_le_iff.mp ?_, ext_finite_le_iff.mp ?_⟩
  · have := ext_le_extSup_of_mem (A := { v | ∃ m, TINT_DEF_00052_IsMinorant a b f m ∧ v = .finite (m b) }) ⟨m, hm, rfl⟩
    change _ ≤ TINT_DEF_00052_lowerPerron a b f at this; rwa [hlo] at this
  · have := extInf_le_of_mem (A := { v | ∃ M, TINT_DEF_00052_IsMajorant a b f M ∧ v = .finite (M b) }) ⟨M, hM, rfl⟩
    change TINT_DEF_00052_upperPerron a b f ≤ _ at this; rwa [hhi] at this

private lemma maj_min_add {a b : ℝ} {f g M₁ M₂ m₁ m₂ : ℝ → ℝ}
    (hM₁ : TINT_DEF_00052_IsMajorant a b f M₁) (hM₂ : TINT_DEF_00052_IsMajorant a b g M₂)
    (hm₁ : TINT_DEF_00052_IsMinorant a b f m₁) (hm₂ : TINT_DEF_00052_IsMinorant a b g m₂) :
    TINT_DEF_00052_IsMajorant a b (fun x => f x + g x) (fun x => M₁ x + M₂ x) ∧
    TINT_DEF_00052_IsMinorant a b (fun x => f x + g x) (fun x => m₁ x + m₂ x) := by
  constructor
  · refine ⟨hM₁.1.add hM₂.1, by simp [hM₁.2.1, hM₂.2.1], fun x hx => ?_, fun x hx => ?_⟩
    · have hge : TINT_DEF_00015_ExtReal.finite (f x + g x) ≤
          TINT_DEF_00043_diniLowerRight a b (fun t => M₁ t + M₂ t) x :=
        le_diniLowerRight_of_forall_sub fun η hη => by
          obtain ⟨δ₁, hδ₁, hp₁⟩ := finite_lt_diniLowerRight_exists
            (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : f x - η / 2 < f x)) (hM₁.2.2.1 x hx).2)
          obtain ⟨δ₂, hδ₂, hp₂⟩ := finite_lt_diniLowerRight_exists
            (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : g x - η / 2 < g x)) (hM₂.2.2.1 x hx).2)
          refine le_diniLowerRight_of_eventually (lt_min hδ₁ hδ₂) fun h hh hhδ => ?_
          have h1 := hp₁ h hh (lt_of_lt_of_le hhδ (min_le_min_right _ (min_le_left _ _)))
          have h2 := hp₂ h hh (lt_of_lt_of_le hhδ (min_le_min_right _ (min_le_right _ _)))
          have hrew : ((M₁ (x + h) + M₂ (x + h)) - (M₁ x + M₂ x)) / h =
              (M₁ (x + h) - M₁ x) / h + (M₂ (x + h) - M₂ x) / h := by ring
          rw [hrew]; linarith
      exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hge, hge⟩
    · have hge : TINT_DEF_00015_ExtReal.finite (f x + g x) ≤
          TINT_DEF_00043_diniLowerLeft a b (fun t => M₁ t + M₂ t) x :=
        le_diniLowerLeft_of_forall_sub fun η hη => by
          obtain ⟨δ₁, hδ₁, hp₁⟩ := finite_lt_diniLowerLeft_exists
            (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : f x - η / 2 < f x)) (hM₁.2.2.2 x hx).2)
          obtain ⟨δ₂, hδ₂, hp₂⟩ := finite_lt_diniLowerLeft_exists
            (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : g x - η / 2 < g x)) (hM₂.2.2.2 x hx).2)
          refine le_diniLowerLeft_of_eventually (lt_min hδ₁ hδ₂) fun h hh hhδ => ?_
          have h1 := hp₁ h hh (lt_of_lt_of_le hhδ (min_le_min_right _ (min_le_left _ _)))
          have h2 := hp₂ h hh (lt_of_lt_of_le hhδ (min_le_min_right _ (min_le_right _ _)))
          have hrew : ((M₁ x + M₂ x) - (M₁ (x - h) + M₂ (x - h))) / h =
              (M₁ x - M₁ (x - h)) / h + (M₂ x - M₂ (x - h)) / h := by ring
          rw [hrew]; linarith
      exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hge, hge⟩
  · refine ⟨hm₁.1.add hm₂.1, by simp [hm₁.2.1, hm₂.2.1], fun x hx => ?_, fun x hx => ?_⟩
    · have hle : TINT_DEF_00043_diniUpperRight a b (fun t => m₁ t + m₂ t) x ≤
          TINT_DEF_00015_ExtReal.finite (f x + g x) :=
        diniUpperRight_le_of_forall_add fun η hη => by
          obtain ⟨δ₁, hδ₁, hp₁⟩ := diniUpperRight_lt_finite_exists
            (lt_of_le_of_lt (hm₁.2.2.1 x hx).2 (ext_finite_lt_iff.mpr (by linarith : f x < f x + η / 2)))
          obtain ⟨δ₂, hδ₂, hp₂⟩ := diniUpperRight_lt_finite_exists
            (lt_of_le_of_lt (hm₂.2.2.1 x hx).2 (ext_finite_lt_iff.mpr (by linarith : g x < g x + η / 2)))
          refine diniUpperRight_le_of_eventually (lt_min hδ₁ hδ₂) fun h hh hhδ => ?_
          have h1 := hp₁ h hh (lt_of_lt_of_le hhδ (min_le_min_right _ (min_le_left _ _)))
          have h2 := hp₂ h hh (lt_of_lt_of_le hhδ (min_le_min_right _ (min_le_right _ _)))
          have hrew : ((m₁ (x + h) + m₂ (x + h)) - (m₁ x + m₂ x)) / h =
              (m₁ (x + h) - m₁ x) / h + (m₂ (x + h) - m₂ x) / h := by ring
          rw [hrew]; linarith
      exact ⟨lt_of_le_of_lt hle (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]), hle⟩
    · have hle : TINT_DEF_00043_diniUpperLeft a b (fun t => m₁ t + m₂ t) x ≤
          TINT_DEF_00015_ExtReal.finite (f x + g x) :=
        diniUpperLeft_le_of_forall_add fun η hη => by
          obtain ⟨δ₁, hδ₁, hp₁⟩ := diniUpperLeft_lt_finite_exists
            (lt_of_le_of_lt (hm₁.2.2.2 x hx).2 (ext_finite_lt_iff.mpr (by linarith : f x < f x + η / 2)))
          obtain ⟨δ₂, hδ₂, hp₂⟩ := diniUpperLeft_lt_finite_exists
            (lt_of_le_of_lt (hm₂.2.2.2 x hx).2 (ext_finite_lt_iff.mpr (by linarith : g x < g x + η / 2)))
          refine diniUpperLeft_le_of_eventually (lt_min hδ₁ hδ₂) fun h hh hhδ => ?_
          have h1 := hp₁ h hh (lt_of_lt_of_le hhδ (min_le_min_right _ (min_le_left _ _)))
          have h2 := hp₂ h hh (lt_of_lt_of_le hhδ (min_le_min_right _ (min_le_right _ _)))
          have hrew : ((m₁ x + m₂ x) - (m₁ (x - h) + m₂ (x - h))) / h =
              (m₁ x - m₁ (x - h)) / h + (m₂ x - m₂ (x - h)) / h := by ring
          rw [hrew]; linarith
      exact ⟨lt_of_le_of_lt hle (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]), hle⟩

private lemma maj_min_smul_pos {a b α : ℝ} (hα : 0 < α) {f M m : ℝ → ℝ}
    (hM : TINT_DEF_00052_IsMajorant a b f M) (hm : TINT_DEF_00052_IsMinorant a b f m) :
    TINT_DEF_00052_IsMajorant a b (fun x => α * f x) (fun x => α * M x) ∧
    TINT_DEF_00052_IsMinorant a b (fun x => α * f x) (fun x => α * m x) := by
  refine ⟨⟨continuousOn_const.mul hM.1, by simp [hM.2.1],
      fun x hx => ?_, fun x hx => ?_⟩,
    ⟨continuousOn_const.mul hm.1, by simp [hm.2.1],
      fun x hx => ?_, fun x hx => ?_⟩⟩
  · have hge := (dni_smul_pos hα).1 (hM.2.2.1 x hx).2
    exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hge, hge⟩
  · have hge := (dni_smul_pos hα).2.1 (hM.2.2.2 x hx).2
    exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hge, hge⟩
  · have hle := (dni_smul_pos hα).2.2.1 (hm.2.2.1 x hx).2
    exact ⟨lt_of_le_of_lt hle (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]), hle⟩
  · have hle := (dni_smul_pos hα).2.2.2 (hm.2.2.2 x hx).2
    exact ⟨lt_of_le_of_lt hle (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]), hle⟩

private lemma maj_min_neg {a b : ℝ} {f M m : ℝ → ℝ}
    (hM : TINT_DEF_00052_IsMajorant a b f M) (hm : TINT_DEF_00052_IsMinorant a b f m) :
    TINT_DEF_00052_IsMajorant a b (fun x => -f x) (fun x => -m x) ∧
    TINT_DEF_00052_IsMinorant a b (fun x => -f x) (fun x => -M x) := by
  refine ⟨⟨hm.1.neg, by simp [hm.2.1], fun x hx => ?_, fun x hx => ?_⟩,
    ⟨hM.1.neg, by simp [hM.2.1], fun x hx => ?_, fun x hx => ?_⟩⟩
  · have hge := (dni_neg_right_clean (-f x)).1.mpr (by simpa using (hm.2.2.1 x hx).2)
    exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hge, hge⟩
  · have hge := (dni_neg_left_clean (-f x)).1.mpr (by simpa using (hm.2.2.2 x hx).2)
    exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hge, hge⟩
  · have hle := (dni_neg_right_clean (-f x)).2.mpr (by simpa using (hM.2.2.1 x hx).2)
    exact ⟨lt_of_le_of_lt hle (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]), hle⟩
  · have hle := (dni_neg_left_clean (-f x)).2.mpr (by simpa using (hM.2.2.2 x hx).2)
    exact ⟨lt_of_le_of_lt hle (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]), hle⟩

private lemma perron_zero_int {a b : ℝ} (hab : a < b) :
    TINT_DEF_00052_PerronIntegrable a b (fun _ => 0) ∧
    TINT_DEF_00052_perronIntegral a b (fun _ => 0) = 0 := by
  have hzM : TINT_DEF_00052_IsMajorant a b (fun _ => 0) (fun _ => 0) :=
    ⟨continuousOn_const, rfl,
      fun x _ => by
        have h := le_diniLowerRight_of_eventually (a := a) (b := b) (f := fun _ => (0 : ℝ)) (x := x)
          (r := 0) zero_lt_one (fun k _ _ => by norm_num)
        exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) h, h⟩,
      fun x _ => by
        have h := le_diniLowerLeft_of_eventually (a := a) (b := b) (f := fun _ => (0 : ℝ)) (x := x)
          (r := 0) zero_lt_one (fun k _ _ => by norm_num)
        exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) h, h⟩⟩
  have hzm : TINT_DEF_00052_IsMinorant a b (fun _ => 0) (fun _ => 0) :=
    ⟨continuousOn_const, rfl,
      fun x _ => by
        have h := diniUpperRight_le_of_eventually (a := a) (b := b) (f := fun _ => (0 : ℝ)) (x := x)
          (r := 0) zero_lt_one (fun k _ _ => by norm_num)
        exact ⟨lt_of_le_of_lt h (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]), h⟩,
      fun x _ => by
        have h := diniUpperLeft_le_of_eventually (a := a) (b := b) (f := fun _ => (0 : ℝ)) (x := x)
          (r := 0) zero_lt_one (fun k _ _ => by norm_num)
        exact ⟨lt_of_le_of_lt h (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]), h⟩⟩
  have hp : TINT_DEF_00052_PerronIntegrable a b (fun _ => 0) :=
    (perron_eps_criterion hab).mpr fun ε hε => ⟨_, _, hzM, hzm, by linarith⟩
  have hb := perron_bounds_of_maj_min hab hp hzM hzm
  exact ⟨hp, le_antisymm hb.2 hb.1⟩

/-- `TINT-PRO-00059` (Parte 2): Linealidad y monotonía de la integral de Perron. -/
theorem TINT_PRO_00059_linearity_and_mono {a b : ℝ} (hab : a < b) :
    (∀ f g : ℝ → ℝ, ∀ α β : ℝ,
      TINT_DEF_00052_PerronIntegrable a b f → TINT_DEF_00052_PerronIntegrable a b g →
      TINT_DEF_00052_PerronIntegrable a b (fun x => α * f x + β * g x) ∧
      TINT_DEF_00052_perronIntegral a b (fun x => α * f x + β * g x) =
        α * TINT_DEF_00052_perronIntegral a b f + β * TINT_DEF_00052_perronIntegral a b g) ∧
    (∀ f g : ℝ → ℝ,
      TINT_DEF_00052_PerronIntegrable a b f → TINT_DEF_00052_PerronIntegrable a b g →
      (∀ x ∈ Set.Icc a b, f x ≤ g x) →
      TINT_DEF_00052_perronIntegral a b f ≤ TINT_DEF_00052_perronIntegral a b g) := by
  have hadd : ∀ f g : ℝ → ℝ,
      TINT_DEF_00052_PerronIntegrable a b f → TINT_DEF_00052_PerronIntegrable a b g →
      TINT_DEF_00052_PerronIntegrable a b (fun x => f x + g x) ∧
      TINT_DEF_00052_perronIntegral a b (fun x => f x + g x) =
        TINT_DEF_00052_perronIntegral a b f + TINT_DEF_00052_perronIntegral a b g := fun f g hf hg => by
    have hpi : TINT_DEF_00052_PerronIntegrable a b (fun x => f x + g x) :=
      (perron_eps_criterion hab).mpr fun ε hε => by
        obtain ⟨M₁, m₁, hM₁, hm₁, hg₁⟩ := (perron_eps_criterion hab).mp hf (ε / 2) (by linarith)
        obtain ⟨M₂, m₂, hM₂, hm₂, hg₂⟩ := (perron_eps_criterion hab).mp hg (ε / 2) (by linarith)
        exact ⟨_, _, (maj_min_add hM₁ hM₂ hm₁ hm₂).1, (maj_min_add hM₁ hM₂ hm₁ hm₂).2, by linarith⟩
    have heq : TINT_DEF_00052_perronIntegral a b (fun x => f x + g x) =
        TINT_DEF_00052_perronIntegral a b f + TINT_DEF_00052_perronIntegral a b g := by
      refine eq_of_forall_dist_le fun ε hε => ?_
      rw [Real.dist_eq]
      obtain ⟨M₁, m₁, hM₁, hm₁, hg₁⟩ := (perron_eps_criterion hab).mp hf (ε / 2) (by linarith)
      obtain ⟨M₂, m₂, hM₂, hm₂, hg₂⟩ := (perron_eps_criterion hab).mp hg (ε / 2) (by linarith)
      have hb1 := perron_bounds_of_maj_min hab hf hM₁ hm₁
      have hb2 := perron_bounds_of_maj_min hab hg hM₂ hm₂
      have hbfg := perron_bounds_of_maj_min hab hpi (maj_min_add hM₁ hM₂ hm₁ hm₂).1 (maj_min_add hM₁ hM₂ hm₁ hm₂).2
      rw [abs_le]; constructor <;> linarith
    exact ⟨hpi, heq⟩
  have hsmul : ∀ (α : ℝ) (f : ℝ → ℝ),
      TINT_DEF_00052_PerronIntegrable a b f →
      TINT_DEF_00052_PerronIntegrable a b (fun x => α * f x) ∧
      TINT_DEF_00052_perronIntegral a b (fun x => α * f x) =
        α * TINT_DEF_00052_perronIntegral a b f := fun α f hf => by
    rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · have hαp : 0 < -α := by linarith
      have hpi : TINT_DEF_00052_PerronIntegrable a b (fun x => α * f x) :=
        (perron_eps_criterion hab).mpr fun ε hε => by
          obtain ⟨M, m, hM, hm, hgap⟩ := (perron_eps_criterion hab).mp hf (ε / (-α)) (div_pos hε hαp)
          have hn := maj_min_neg hM hm
          have hs := maj_min_smul_pos hαp hn.1 hn.2
          have hfeq : (fun x => (-α) * -f x) = fun x => α * f x := funext fun x => by ring
          rw [hfeq] at hs
          refine ⟨_, _, hs.1, hs.2, ?_⟩
          have : (-α) * -m b - (-α) * -M b = (-α) * (M b - m b) := by ring
          rw [this]; nlinarith [mul_div_cancel₀ ε hαp.ne']
      have heq : TINT_DEF_00052_perronIntegral a b (fun x => α * f x) =
          α * TINT_DEF_00052_perronIntegral a b f := by
        refine eq_of_forall_dist_le fun ε hε => ?_
        rw [Real.dist_eq]
        obtain ⟨M, m, hM, hm, hgap⟩ := (perron_eps_criterion hab).mp hf (ε / (-α)) (div_pos hε hαp)
        have hn := maj_min_neg hM hm
        have hs := maj_min_smul_pos hαp hn.1 hn.2
        have hfeq : (fun x => (-α) * -f x) = fun x => α * f x := funext fun x => by ring
        rw [hfeq] at hs
        have hb := perron_bounds_of_maj_min hab hf hM hm
        have hbs := perron_bounds_of_maj_min hab hpi hs.1 hs.2
        have hbd : (-α) * (M b - m b) < ε := by nlinarith [mul_div_cancel₀ ε hαp.ne']
        rw [abs_le]; constructor <;> nlinarith
      exact ⟨hpi, heq⟩
    · simpa using perron_zero_int hab
    · have hpi : TINT_DEF_00052_PerronIntegrable a b (fun x => α * f x) :=
        (perron_eps_criterion hab).mpr fun ε hε => by
          obtain ⟨M, m, hM, hm, hgap⟩ := (perron_eps_criterion hab).mp hf (ε / α) (div_pos hε hpos)
          have hs := maj_min_smul_pos hpos hM hm
          refine ⟨_, _, hs.1, hs.2, ?_⟩
          have : α * M b - α * m b = α * (M b - m b) := by ring
          rw [this]; nlinarith [mul_div_cancel₀ ε hpos.ne']
      have heq : TINT_DEF_00052_perronIntegral a b (fun x => α * f x) =
          α * TINT_DEF_00052_perronIntegral a b f := by
        refine eq_of_forall_dist_le fun ε hε => ?_
        rw [Real.dist_eq]
        obtain ⟨M, m, hM, hm, hgap⟩ := (perron_eps_criterion hab).mp hf (ε / α) (div_pos hε hpos)
        have hs := maj_min_smul_pos hpos hM hm
        have hb := perron_bounds_of_maj_min hab hf hM hm
        have hbs := perron_bounds_of_maj_min hab hpi hs.1 hs.2
        have hbd : α * (M b - m b) < ε := by nlinarith [mul_div_cancel₀ ε hpos.ne']
        rw [abs_le]; constructor <;> nlinarith
      exact ⟨hpi, heq⟩
  refine ⟨fun f g α β hf hg => ?_, fun f g hf hg hfg => ?_⟩
  · have h1 := hsmul α f hf
    have h2 := hsmul β g hg
    have h3 := hadd _ _ h1.1 h2.1
    exact ⟨h3.1, by rw [h3.2, h1.2, h2.2]⟩
  · by_contra hbad; push Not at hbad
    obtain ⟨M, m, hM, hm, hgap⟩ := (perron_eps_criterion hab).mp hg
      (TINT_DEF_00052_perronIntegral a b f - TINT_DEF_00052_perronIntegral a b g) (by linarith)
    have hM_f : TINT_DEF_00052_IsMajorant a b f M :=
      ⟨hM.1, hM.2.1,
        fun x hx => ⟨(hM.2.2.1 x hx).1, le_trans (ext_finite_le_iff.mpr (hfg x ⟨hx.1, le_of_lt hx.2⟩)) (hM.2.2.1 x hx).2⟩,
        fun x hx => ⟨(hM.2.2.2 x hx).1, le_trans (ext_finite_le_iff.mpr (hfg x ⟨le_of_lt hx.1, hx.2⟩)) (hM.2.2.2 x hx).2⟩⟩
    have ⟨_, ⟨m', hm'⟩, _⟩ := hf
    have hbf := (perron_bounds_of_maj_min hab hf hM_f hm').2
    have hbg := perron_bounds_of_maj_min hab hg hM hm
    linarith

private lemma ext_eq_of_le_iff {u v : TINT_DEF_00015_ExtReal}
    (hiff : ∀ r : ℝ, TINT_DEF_00015_ExtReal.finite r ≤ u ↔ TINT_DEF_00015_ExtReal.finite r ≤ v) :
    u = v := by
  match u, v with
  | .negInf, .negInf => rfl
  | .posInf, .posInf => rfl
  | .negInf, .posInf => exact (nomatch (hiff 0).mpr (ext_le_posInf _))
  | .negInf, .finite s => exact (nomatch (hiff s).mpr le_rfl)
  | .posInf, .negInf => exact (nomatch (hiff 0).mp (ext_le_posInf _))
  | .finite r, .negInf => exact (nomatch (hiff r).mp le_rfl)
  | .posInf, .finite s => exact absurd (ext_finite_le_iff.mp ((hiff (s + 1)).mp (ext_le_posInf _))) (by linarith)
  | .finite r, .posInf => exact absurd (ext_finite_le_iff.mp ((hiff (r + 1)).mpr (ext_le_posInf _))) (by linarith)
  | .finite r, .finite s =>
    exact congrArg _ (le_antisymm
      (ext_finite_le_iff.mp ((hiff r).mp le_rfl))
      (ext_finite_le_iff.mp ((hiff s).mpr le_rfl)))

private lemma ext_eq_of_ge_iff {u v : TINT_DEF_00015_ExtReal}
    (hiff : ∀ r : ℝ, u ≤ TINT_DEF_00015_ExtReal.finite r ↔ v ≤ TINT_DEF_00015_ExtReal.finite r) :
    u = v := by
  match u, v with
  | .negInf, .negInf => rfl
  | .posInf, .posInf => rfl
  | .negInf, .posInf => exact (nomatch (hiff 0).mp (ext_negInf_le _))
  | .posInf, .negInf => exact (nomatch (hiff 0).mpr (ext_negInf_le _))
  | .posInf, .finite s => exact (nomatch (hiff s).mpr le_rfl)
  | .finite r, .posInf => exact (nomatch (hiff r).mp le_rfl)
  | .negInf, .finite s => exact absurd (ext_finite_le_iff.mp ((hiff (s - 1)).mp (ext_negInf_le _))) (by linarith)
  | .finite r, .negInf => exact absurd (ext_finite_le_iff.mp ((hiff (r - 1)).mpr (ext_negInf_le _))) (by linarith)
  | .finite r, .finite s =>
    exact congrArg _ (le_antisymm
      (ext_finite_le_iff.mp ((hiff s).mpr le_rfl))
      (ext_finite_le_iff.mp ((hiff r).mp le_rfl)))

private lemma dini_congr_right {a b a' b' : ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hx : x < b) (hx' : x < b') (heq : ∀ y, x ≤ y → y < min b b' → f y = g y) :
    TINT_DEF_00043_diniLowerRight a b f x = TINT_DEF_00043_diniLowerRight a' b' g x ∧
    TINT_DEF_00043_diniUpperRight a b f x = TINT_DEF_00043_diniUpperRight a' b' g x := by
  have hL : ∀ r : ℝ, TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerRight a b f x ↔
      TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerRight a' b' g x := fun r => by
    constructor <;> intro h <;> refine le_diniLowerRight_of_forall_sub fun η hη => ?_
    · obtain ⟨δ, hδ, hp⟩ := finite_lt_diniLowerRight_exists (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : r - η < r)) h)
      refine le_diniLowerRight_of_eventually (lt_min hδ (sub_pos.mpr hx)) fun k hk hkδ => ?_
      have hkb : k < b - x := lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have hkb' : k < b' - x := lt_of_lt_of_le hkδ (min_le_right _ _)
      have hfg1 : f (x + k) = g (x + k) := heq (x + k) (by linarith) (lt_min (by linarith) (by linarith))
      have hfg0 : f x = g x := heq x le_rfl (lt_min hx hx')
      rw [← hfg1, ← hfg0]
      exact le_of_lt (hp k hk (lt_min (lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_left _ _))) hkb))
    · obtain ⟨δ, hδ, hp⟩ := finite_lt_diniLowerRight_exists (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : r - η < r)) h)
      refine le_diniLowerRight_of_eventually (lt_min hδ (sub_pos.mpr hx')) fun k hk hkδ => ?_
      have hkb' : k < b' - x := lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have hkb : k < b - x := lt_of_lt_of_le hkδ (min_le_right _ _)
      have hfg1 : f (x + k) = g (x + k) := heq (x + k) (by linarith) (lt_min (by linarith) (by linarith))
      have hfg0 : f x = g x := heq x le_rfl (lt_min hx hx')
      rw [hfg1, hfg0]
      exact le_of_lt (hp k hk (lt_min (lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_left _ _))) hkb'))
  have hU : ∀ r : ℝ, TINT_DEF_00043_diniUpperRight a b f x ≤ TINT_DEF_00015_ExtReal.finite r ↔
      TINT_DEF_00043_diniUpperRight a' b' g x ≤ TINT_DEF_00015_ExtReal.finite r := fun r => by
    constructor <;> intro h <;> refine diniUpperRight_le_of_forall_add fun η hη => ?_
    · obtain ⟨δ, hδ, hp⟩ := diniUpperRight_lt_finite_exists (lt_of_le_of_lt h (ext_finite_lt_iff.mpr (by linarith : r < r + η)))
      refine diniUpperRight_le_of_eventually (lt_min hδ (sub_pos.mpr hx)) fun k hk hkδ => ?_
      have hkb : k < b - x := lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have hkb' : k < b' - x := lt_of_lt_of_le hkδ (min_le_right _ _)
      have hfg1 : f (x + k) = g (x + k) := heq (x + k) (by linarith) (lt_min (by linarith) (by linarith))
      have hfg0 : f x = g x := heq x le_rfl (lt_min hx hx')
      rw [← hfg1, ← hfg0]
      exact le_of_lt (hp k hk (lt_min (lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_left _ _))) hkb))
    · obtain ⟨δ, hδ, hp⟩ := diniUpperRight_lt_finite_exists (lt_of_le_of_lt h (ext_finite_lt_iff.mpr (by linarith : r < r + η)))
      refine diniUpperRight_le_of_eventually (lt_min hδ (sub_pos.mpr hx')) fun k hk hkδ => ?_
      have hkb' : k < b' - x := lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have hkb : k < b - x := lt_of_lt_of_le hkδ (min_le_right _ _)
      have hfg1 : f (x + k) = g (x + k) := heq (x + k) (by linarith) (lt_min (by linarith) (by linarith))
      have hfg0 : f x = g x := heq x le_rfl (lt_min hx hx')
      rw [hfg1, hfg0]
      exact le_of_lt (hp k hk (lt_min (lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_left _ _))) hkb'))
  exact ⟨ext_eq_of_le_iff hL, ext_eq_of_ge_iff hU⟩

private lemma dini_congr_left {a b a' b' : ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hx : a < x) (hx' : a' < x) (heq : ∀ y, max a a' < y → y ≤ x → f y = g y) :
    TINT_DEF_00043_diniLowerLeft a b f x = TINT_DEF_00043_diniLowerLeft a' b' g x ∧
    TINT_DEF_00043_diniUpperLeft a b f x = TINT_DEF_00043_diniUpperLeft a' b' g x := by
  have hL : ∀ r : ℝ, TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerLeft a b f x ↔
      TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerLeft a' b' g x := fun r => by
    constructor <;> intro h <;> refine le_diniLowerLeft_of_forall_sub fun η hη => ?_
    · obtain ⟨δ, hδ, hp⟩ := finite_lt_diniLowerLeft_exists (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : r - η < r)) h)
      refine le_diniLowerLeft_of_eventually (lt_min hδ (sub_pos.mpr hx)) fun k hk hkδ => ?_
      have hka : k < x - a := lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have hka' : k < x - a' := lt_of_lt_of_le hkδ (min_le_right _ _)
      have hfg1 : f (x - k) = g (x - k) := heq (x - k) (max_lt (by linarith) (by linarith)) (by linarith)
      have hfg0 : f x = g x := heq x (max_lt hx hx') le_rfl
      rw [← hfg1, ← hfg0]
      exact le_of_lt (hp k hk (lt_min (lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_left _ _))) hka))
    · obtain ⟨δ, hδ, hp⟩ := finite_lt_diniLowerLeft_exists (lt_of_lt_of_le (ext_finite_lt_iff.mpr (by linarith : r - η < r)) h)
      refine le_diniLowerLeft_of_eventually (lt_min hδ (sub_pos.mpr hx')) fun k hk hkδ => ?_
      have hka' : k < x - a' := lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have hka : k < x - a := lt_of_lt_of_le hkδ (min_le_right _ _)
      have hfg1 : f (x - k) = g (x - k) := heq (x - k) (max_lt (by linarith) (by linarith)) (by linarith)
      have hfg0 : f x = g x := heq x (max_lt hx hx') le_rfl
      rw [hfg1, hfg0]
      exact le_of_lt (hp k hk (lt_min (lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_left _ _))) hka'))
  have hU : ∀ r : ℝ, TINT_DEF_00043_diniUpperLeft a b f x ≤ TINT_DEF_00015_ExtReal.finite r ↔
      TINT_DEF_00043_diniUpperLeft a' b' g x ≤ TINT_DEF_00015_ExtReal.finite r := fun r => by
    constructor <;> intro h <;> refine diniUpperLeft_le_of_forall_add fun η hη => ?_
    · obtain ⟨δ, hδ, hp⟩ := diniUpperLeft_lt_finite_exists (lt_of_le_of_lt h (ext_finite_lt_iff.mpr (by linarith : r < r + η)))
      refine diniUpperLeft_le_of_eventually (lt_min hδ (sub_pos.mpr hx)) fun k hk hkδ => ?_
      have hka : k < x - a := lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have hka' : k < x - a' := lt_of_lt_of_le hkδ (min_le_right _ _)
      have hfg1 : f (x - k) = g (x - k) := heq (x - k) (max_lt (by linarith) (by linarith)) (by linarith)
      have hfg0 : f x = g x := heq x (max_lt hx hx') le_rfl
      rw [← hfg1, ← hfg0]
      exact le_of_lt (hp k hk (lt_min (lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_left _ _))) hka))
    · obtain ⟨δ, hδ, hp⟩ := diniUpperLeft_lt_finite_exists (lt_of_le_of_lt h (ext_finite_lt_iff.mpr (by linarith : r < r + η)))
      refine diniUpperLeft_le_of_eventually (lt_min hδ (sub_pos.mpr hx')) fun k hk hkδ => ?_
      have hka' : k < x - a' := lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have hka : k < x - a := lt_of_lt_of_le hkδ (min_le_right _ _)
      have hfg1 : f (x - k) = g (x - k) := heq (x - k) (max_lt (by linarith) (by linarith)) (by linarith)
      have hfg0 : f x = g x := heq x (max_lt hx hx') le_rfl
      rw [hfg1, hfg0]
      exact le_of_lt (hp k hk (lt_min (lt_of_lt_of_le hkδ (le_trans (min_le_left _ _) (min_le_left _ _))) hka'))
  exact ⟨ext_eq_of_le_iff hL, ext_eq_of_ge_iff hU⟩

/-- `TINT-PRO-00059` (Parte 3): Aditividad en subintervalos `[a, c]` y `[c, b]`. -/
theorem TINT_PRO_00059_interval_additivity {a b c : ℝ} (hac : a < c) (hcb : c < b) (f : ℝ → ℝ) :
    (TINT_DEF_00052_PerronIntegrable a b f ↔
      TINT_DEF_00052_PerronIntegrable a c f ∧ TINT_DEF_00052_PerronIntegrable c b f) ∧
    (TINT_DEF_00052_PerronIntegrable a b f →
      TINT_DEF_00052_perronIntegral a b f =
        TINT_DEF_00052_perronIntegral a c f + TINT_DEF_00052_perronIntegral c b f) := by
  have hab : a < b := lt_trans hac hcb
  have hsub_maj : ∀ M, TINT_DEF_00052_IsMajorant a b f M →
      TINT_DEF_00052_IsMajorant a c f M ∧ TINT_DEF_00052_IsMajorant c b f (fun x => M x - M c) :=
    fun M hM => by
      refine ⟨⟨hM.1.mono fun x hx => ⟨hx.1, le_trans hx.2 (le_of_lt hcb)⟩, hM.2.1,
          fun x hx => by
            have heq := (dini_congr_right (a := a) (b := c) (a' := a) (b' := b)
              hx.2 (lt_trans hx.2 hcb) (f := M) (g := M) (fun _ _ _ => rfl)).1
            rw [heq]; exact hM.2.2.1 x ⟨hx.1, lt_trans hx.2 hcb⟩,
          fun x hx => by
            have heq := (dini_congr_left (a := a) (b := c) (a' := a) (b' := b)
              hx.1 hx.1 (f := M) (g := M) (fun _ _ _ => rfl)).1
            rw [heq]; exact hM.2.2.2 x ⟨hx.1, le_trans hx.2 (le_of_lt hcb)⟩⟩,
        ⟨(hM.1.mono fun x hx => ⟨le_trans (le_of_lt hac) hx.1, hx.2⟩).sub continuousOn_const, sub_self _,
          fun x hx => by
            have hshift : ∀ y, ((M y - M c) - (M x - M c)) = M y - M x := fun _ => by ring
            have heq : TINT_DEF_00043_diniLowerRight c b (fun y => M y - M c) x =
                TINT_DEF_00043_diniLowerRight a b M x := by
              unfold TINT_DEF_00043_diniLowerRight; congr 1; ext u; constructor <;>
              (rintro ⟨δ, hδ, rfl⟩; refine ⟨δ, hδ, ?_⟩; congr 1; ext v; constructor <;>
                (rintro ⟨h, hh, hhδ, rfl⟩; exact ⟨h, hh, hhδ, by simp only [hshift]⟩))
            rw [heq]; exact hM.2.2.1 x ⟨le_trans (le_of_lt hac) hx.1, hx.2⟩,
          fun x hx => by
            have hshift : ∀ y, ((M x - M c) - (M y - M c)) = M x - M y := fun _ => by ring
            have heq_l : TINT_DEF_00043_diniLowerLeft c b (fun y => M y - M c) x =
                TINT_DEF_00043_diniLowerLeft c b M x := by
              unfold TINT_DEF_00043_diniLowerLeft; congr 1; ext u; constructor <;>
              (rintro ⟨δ, hδ, rfl⟩; refine ⟨δ, hδ, ?_⟩; congr 1; ext v; constructor <;>
                (rintro ⟨h, hh, hhδ, rfl⟩; exact ⟨h, hh, hhδ, by simp only [hshift]⟩))
            rw [heq_l, (dini_congr_left (a := c) (b := b) (a' := a) (b' := b)
              hx.1 (lt_trans hac hx.1) (f := M) (g := M) (fun _ _ _ => rfl)).1]
            exact hM.2.2.2 x ⟨lt_trans hac hx.1, hx.2⟩⟩⟩
  have hsub_min : ∀ m, TINT_DEF_00052_IsMinorant a b f m →
      TINT_DEF_00052_IsMinorant a c f m ∧ TINT_DEF_00052_IsMinorant c b f (fun x => m x - m c) :=
    fun m hm => by
      refine ⟨⟨hm.1.mono fun x hx => ⟨hx.1, le_trans hx.2 (le_of_lt hcb)⟩, hm.2.1,
          fun x hx => by
            have heq := (dini_congr_right (a := a) (b := c) (a' := a) (b' := b)
              hx.2 (lt_trans hx.2 hcb) (f := m) (g := m) (fun _ _ _ => rfl)).2
            rw [heq]; exact hm.2.2.1 x ⟨hx.1, lt_trans hx.2 hcb⟩,
          fun x hx => by
            have heq := (dini_congr_left (a := a) (b := c) (a' := a) (b' := b)
              hx.1 hx.1 (f := m) (g := m) (fun _ _ _ => rfl)).2
            rw [heq]; exact hm.2.2.2 x ⟨hx.1, le_trans hx.2 (le_of_lt hcb)⟩⟩,
        ⟨(hm.1.mono fun x hx => ⟨le_trans (le_of_lt hac) hx.1, hx.2⟩).sub continuousOn_const, sub_self _,
          fun x hx => by
            have hshift : ∀ y, ((m y - m c) - (m x - m c)) = m y - m x := fun _ => by ring
            have heq : TINT_DEF_00043_diniUpperRight c b (fun y => m y - m c) x =
                TINT_DEF_00043_diniUpperRight a b m x := by
              unfold TINT_DEF_00043_diniUpperRight; congr 1; ext u; constructor <;>
              (rintro ⟨δ, hδ, rfl⟩; refine ⟨δ, hδ, ?_⟩; congr 1; ext v; constructor <;>
                (rintro ⟨h, hh, hhδ, rfl⟩; exact ⟨h, hh, hhδ, by simp only [hshift]⟩))
            rw [heq]; exact hm.2.2.1 x ⟨le_trans (le_of_lt hac) hx.1, hx.2⟩,
          fun x hx => by
            have hshift : ∀ y, ((m x - m c) - (m y - m c)) = m x - m y := fun _ => by ring
            have heq_l : TINT_DEF_00043_diniUpperLeft c b (fun y => m y - m c) x =
                TINT_DEF_00043_diniUpperLeft c b m x := by
              unfold TINT_DEF_00043_diniUpperLeft; congr 1; ext u; constructor <;>
              (rintro ⟨δ, hδ, rfl⟩; refine ⟨δ, hδ, ?_⟩; congr 1; ext v; constructor <;>
                (rintro ⟨h, hh, hhδ, rfl⟩; exact ⟨h, hh, hhδ, by simp only [hshift]⟩))
            rw [heq_l, (dini_congr_left (a := c) (b := b) (a' := a) (b' := b)
              hx.1 (lt_trans hac hx.1) (f := m) (g := m) (fun _ _ _ => rfl)).2]
            exact hm.2.2.2 x ⟨lt_trans hac hx.1, hx.2⟩⟩⟩
  have hglue_maj : ∀ (g : ℝ → ℝ) M₁ M₂, TINT_DEF_00052_IsMajorant a c g M₁ → TINT_DEF_00052_IsMajorant c b g M₂ →
      TINT_DEF_00052_IsMajorant a b g (fun x => if x ≤ c then M₁ x else M₁ c + M₂ x) :=
    fun g M₁ M₂ h₁ h₂ => by
      let M : ℝ → ℝ := fun x => if x ≤ c then M₁ x else M₁ c + M₂ x
      have hM_cont : ContinuousOn M (Set.Icc a b) := by
        have h1c : ContinuousOn (fun x => if x ≤ c then M₁ x else M₁ c + M₂ x) (Set.Icc a c) :=
          h₁.1.congr fun x hx => if_pos hx.2
        have h2c : ContinuousOn (fun x => if x ≤ c then M₁ x else M₁ c + M₂ x) (Set.Icc c b) :=
          ((continuousOn_const (c := M₁ c)).add h₂.1).congr fun x hx => by
            by_cases hxc : x ≤ c
            · change (if x ≤ c then M₁ x else M₁ c + M₂ x) = M₁ c + M₂ x
              rw [if_pos hxc, le_antisymm hxc hx.1, h₂.2.1, add_zero]
            · change (if x ≤ c then M₁ x else M₁ c + M₂ x) = M₁ c + M₂ x
              rw [if_neg hxc]
        rw [show Set.Icc a b = Set.Icc a c ∪ Set.Icc c b from
          (Set.Icc_union_Icc_eq_Icc (le_of_lt hac) (le_of_lt hcb)).symm]
        exact h1c.union_of_isClosed h2c isClosed_Icc isClosed_Icc
      refine ⟨hM_cont, by simp [le_of_lt hac, h₁.2.1], fun x hx => ?_, fun x hx => ?_⟩
      · by_cases hxc : x < c
        · have heq := (dini_congr_right (a := a) (b := b) (a' := a) (b' := c) hx.2 hxc
            (f := M) (g := M₁) fun y _ hylt => by
            dsimp only [M]; exact if_pos (le_of_lt (lt_of_lt_of_le hylt (min_le_right _ _)))).1
          rw [heq]; exact h₁.2.2.1 x ⟨hx.1, hxc⟩
        · have hcx : c ≤ x := not_lt.mp hxc
          have heq := (dini_congr_right (a := a) (b := b) (a' := c) (b' := b) hx.2 hx.2
            (f := M) (g := fun y => M₁ c + M₂ y) fun y hy _ => by
            by_cases hyc : y ≤ c
            · dsimp only [M]; rw [if_pos hyc, le_antisymm hyc (le_trans hcx hy), h₂.2.1, add_zero]
            · dsimp only [M]; exact if_neg hyc).1
          have hsh : TINT_DEF_00043_diniLowerRight c b (fun y => M₁ c + M₂ y) x =
              TINT_DEF_00043_diniLowerRight c b M₂ x := by
            unfold TINT_DEF_00043_diniLowerRight; congr 1; ext u; constructor <;>
            (rintro ⟨δ, hδ, rfl⟩; refine ⟨δ, hδ, ?_⟩; congr 1; ext v; constructor <;>
              (rintro ⟨h, hh, hhδ, rfl⟩; exact ⟨h, hh, hhδ, by congr 1; ring⟩))
          rw [heq, hsh]; exact h₂.2.2.1 x ⟨hcx, hx.2⟩
      · by_cases hxc : x ≤ c
        · have heq := (dini_congr_left (a := a) (b := b) (a' := a) (b' := c) hx.1 hx.1
            (f := M) (g := M₁) fun y _ hyx => if_pos (le_trans hyx hxc)).1
          rw [heq]; exact h₁.2.2.2 x ⟨hx.1, hxc⟩
        · have hcx : c < x := not_le.mp hxc
          have heq := (dini_congr_left (a := a) (b := b) (a' := c) (b' := b) hx.1 hcx
            (f := M) (g := fun y => M₁ c + M₂ y) fun y hy _ =>
            if_neg (not_le.mpr (lt_of_le_of_lt (le_max_right a c) hy))).1
          have hsh : TINT_DEF_00043_diniLowerLeft c b (fun y => M₁ c + M₂ y) x =
              TINT_DEF_00043_diniLowerLeft c b M₂ x := by
            unfold TINT_DEF_00043_diniLowerLeft; congr 1; ext u; constructor <;>
            (rintro ⟨δ, hδ, rfl⟩; refine ⟨δ, hδ, ?_⟩; congr 1; ext v; constructor <;>
              (rintro ⟨h, hh, hhδ, rfl⟩; exact ⟨h, hh, hhδ, by congr 1; ring⟩))
          rw [heq, hsh]; exact h₂.2.2.2 x ⟨hcx, hx.2⟩
  have hglue_min : ∀ m₁ m₂, TINT_DEF_00052_IsMinorant a c f m₁ → TINT_DEF_00052_IsMinorant c b f m₂ →
      TINT_DEF_00052_IsMinorant a b f (fun x => if x ≤ c then m₁ x else m₁ c + m₂ x) :=
    fun m₁ m₂ h₁ h₂ => by
      have hm1 : TINT_DEF_00052_IsMajorant a c (fun x => -f x) (fun x => -m₁ x) :=
        ⟨h₁.1.neg, by simp [h₁.2.1],
          fun x hx => by
            have hg := (dni_neg_right_clean (-f x)).1.mpr (by simpa using (h₁.2.2.1 x hx).2)
            exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hg, hg⟩,
          fun x hx => by
            have hg := (dni_neg_left_clean (-f x)).1.mpr (by simpa using (h₁.2.2.2 x hx).2)
            exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hg, hg⟩⟩
      have hm2 : TINT_DEF_00052_IsMajorant c b (fun x => -f x) (fun x => -m₂ x) :=
        ⟨h₂.1.neg, by simp [h₂.2.1],
          fun x hx => by
            have hg := (dni_neg_right_clean (-f x)).1.mpr (by simpa using (h₂.2.2.1 x hx).2)
            exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hg, hg⟩,
          fun x hx => by
            have hg := (dni_neg_left_clean (-f x)).1.mpr (by simpa using (h₂.2.2.2 x hx).2)
            exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hg, hg⟩⟩
      have hg := hglue_maj (fun x => -f x) _ _ hm1 hm2
      let m : ℝ → ℝ := fun x => if x ≤ c then m₁ x else m₁ c + m₂ x
      have hneg_eq : (fun x => if x ≤ c then -m₁ x else -m₁ c + -m₂ x) = fun x => -m x :=
        funext fun x => by
          dsimp only [m]
          by_cases hxc : x ≤ c
          · simp [hxc]
          · simp [hxc]; ring
      have hcont_m : ContinuousOn m (Set.Icc a b) := by
        have h := hg.1.neg; rw [hneg_eq] at h
        exact h.congr fun x _ => by change m x = - -m x; ring
      refine ⟨hcont_m, by simp [h₁.2.1, le_of_lt hac], fun x hx => ?_, fun x hx => ?_⟩
      · have h1 : TINT_DEF_00015_ExtReal.finite (-f x) ≤
            TINT_DEF_00043_diniLowerRight a b (fun y => -m y) x := by
          have := (hg.2.2.1 x hx).2; rwa [hneg_eq] at this
        have hle : TINT_DEF_00043_diniUpperRight a b m x ≤ TINT_DEF_00015_ExtReal.finite (f x) := by
          have := (dni_neg_right_clean (a := a) (b := b) (f := m) (x := x) (-f x)).1.mp h1
          simpa only [neg_neg] using this
        exact ⟨lt_of_le_of_lt hle (show TINT_DEF_00015_ExtReal.finite (f x) < .posInf by trivial), hle⟩
      · have h1 : TINT_DEF_00015_ExtReal.finite (-f x) ≤
            TINT_DEF_00043_diniLowerLeft a b (fun y => -m y) x := by
          have := (hg.2.2.2 x hx).2; rwa [hneg_eq] at this
        have hle : TINT_DEF_00043_diniUpperLeft a b m x ≤ TINT_DEF_00015_ExtReal.finite (f x) := by
          have := (dni_neg_left_clean (a := a) (b := b) (f := m) (x := x) (-f x)).1.mp h1
          simpa only [neg_neg] using this
        exact ⟨lt_of_le_of_lt hle (show TINT_DEF_00015_ExtReal.finite (f x) < .posInf by trivial), hle⟩
  have hiff : TINT_DEF_00052_PerronIntegrable a b f ↔
      TINT_DEF_00052_PerronIntegrable a c f ∧ TINT_DEF_00052_PerronIntegrable c b f := by
    constructor
    · intro hf
      refine ⟨(perron_eps_criterion hac).mpr fun ε hε => ?_, (perron_eps_criterion hcb).mpr fun ε hε => ?_⟩
      · obtain ⟨M, m, hM, hm, hgap⟩ := (perron_eps_criterion hab).mp hf ε hε
        have hmono := (TINT_PRO_00059_separation hab).1 M m hM hm
        have hcb_nn : 0 ≤ (M b - m b) - (M c - m c) :=
          sub_nonneg.mpr (hmono.1 ⟨le_of_lt hac, le_of_lt hcb⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hcb))
        exact ⟨M, m, (hsub_maj M hM).1, (hsub_min m hm).1, by linarith⟩
      · obtain ⟨M, m, hM, hm, hgap⟩ := (perron_eps_criterion hab).mp hf ε hε
        have hmono := (TINT_PRO_00059_separation hab).1 M m hM hm
        have hac_nn : 0 ≤ M c - m c := by
          have := hmono.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hac, le_of_lt hcb⟩ (le_of_lt hac)
          linarith [hM.2.1, hm.2.1]
        exact ⟨_, _, (hsub_maj M hM).2, (hsub_min m hm).2, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact (perron_eps_criterion hab).mpr fun ε hε => by
        obtain ⟨M₁, m₁, hM₁, hm₁, hg₁⟩ := (perron_eps_criterion hac).mp h1 (ε / 2) (by linarith)
        obtain ⟨M₂, m₂, hM₂, hm₂, hg₂⟩ := (perron_eps_criterion hcb).mp h2 (ε / 2) (by linarith)
        exact ⟨_, _, hglue_maj f M₁ M₂ hM₁ hM₂, hglue_min m₁ m₂ hm₁ hm₂, by
          simp only [if_neg (not_le.mpr hcb)]; linarith⟩
  refine ⟨hiff, fun hf => ?_⟩
  obtain ⟨h1, h2⟩ := hiff.mp hf
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  obtain ⟨M, m, hM, hm, hgap⟩ := (perron_eps_criterion hab).mp hf ε hε
  have hb := perron_bounds_of_maj_min hab hf hM hm
  have hb1 := perron_bounds_of_maj_min hac h1 (hsub_maj M hM).1 (hsub_min m hm).1
  have hb2 := perron_bounds_of_maj_min hcb h2 (hsub_maj M hM).2 (hsub_min m hm).2
  rw [abs_le]; constructor <;> linarith

/-- Función continua lineal a trozos con pendientes `c k` en los subintervalos de `P`. -/
def pwLinear {a b : ℝ} {hab : a < b} (P : TINT_DEF_00003_Partition a b hab) (c : Fin P.n → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin P.n, c k * (max (min x (P.rightPt k)) (P.leftPt k) - P.leftPt k)

/-- `TINT-PRO-00059` (Parte 4): Toda función Riemann–Darboux integrable es Perron-integrable
y ambas integrales coinciden (`ℛ([a, b]) ⊆ 𝒫([a, b])`). -/
theorem TINT_PRO_00059_extends_riemann {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) :
    TINT_DEF_00052_PerronIntegrable a b f ∧
    TINT_DEF_00052_perronIntegral a b f = TINT_NOT_00002_integral hab f := by
  have hbd := hf.1
  have hp_maj_min : ∀ (P : TINT_DEF_00003_Partition a b hab),
      TINT_DEF_00052_IsMajorant a b f (pwLinear P (fun k => TINT_DEF_00004_subSup f P k)) ∧
      TINT_DEF_00052_IsMinorant a b f (pwLinear P (fun k => TINT_DEF_00004_subInf f P k)) ∧
      pwLinear P (fun k => TINT_DEF_00004_subSup f P k) b = TINT_DEF_00004_upperSum f P ∧
      pwLinear P (fun k => TINT_DEF_00004_subInf f P k) b = TINT_DEF_00004_lowerSum f P := fun P => by
    have hcont : ∀ c, ContinuousOn (pwLinear P c) (Set.Icc a b) := fun c =>
      (continuous_finsetSum _ fun k _ =>
        continuous_const.mul (((continuous_id.min continuous_const).max continuous_const).sub continuous_const)).continuousOn
    have hat_a : ∀ c, pwLinear P c a = 0 := fun c => by
      unfold pwLinear
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : a ≤ P.leftPt k := (P.subinterval_subset_Icc k ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩).1
      have h2 : a ≤ P.rightPt k := le_trans h1 (le_of_lt (P.leftPt_lt_rightPt k))
      rw [min_eq_left h2, max_eq_right h1, sub_self, mul_zero]
    have hat_b : ∀ c, pwLinear P c b = ∑ k : Fin P.n, c k * P.width k := fun c => by
      unfold pwLinear
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : P.leftPt k ≤ P.rightPt k := le_of_lt (P.leftPt_lt_rightPt k)
      have h2 : P.rightPt k ≤ b := (P.subinterval_subset_Icc k ⟨h1, le_rfl⟩).2
      rw [min_eq_right h2, max_eq_left h1]; rfl
    have hslope_R : ∀ (c : Fin P.n → ℝ) (x : ℝ), x ∈ Set.Ico a b →
        ∃ j : Fin P.n, x ∈ Set.Icc (P.leftPt j) (P.rightPt j) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < min δ (b - x) →
            (pwLinear P c (x + h) - pwLinear P c x) / h = c j := fun c x hx => by
      have hex_j : ∃ j : Fin P.n, P.leftPt j ≤ x ∧ x < P.rightPt j := by
        let S : Finset (Fin P.n) := Finset.univ.filter fun i => x < P.rightPt i
        have hSne : S.Nonempty := ⟨⟨P.n - 1, by have := P.n_pos; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have : P.rightPt ⟨P.n - 1, by have := P.n_pos; omega⟩ = b := by
              unfold TINT_DEF_00003_Partition.rightPt
              have hlast : (⟨P.n - 1, by have := P.n_pos; omega⟩ : Fin P.n).succ = Fin.last P.n :=
                Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; have := P.n_pos; omega)
              rw [hlast]; exact P.pts_last
            rw [this]; exact hx.2⟩⟩
        let j := S.min' hSne
        have hj_gt : x < P.rightPt j := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        have hj_le : P.leftPt j ≤ x := by
          by_cases h0 : j.val = 0
          · have : P.leftPt j = a := by
              unfold TINT_DEF_00003_Partition.leftPt
              have : j.castSucc = 0 := Fin.ext h0
              rw [this]; exact P.pts_zero
            rw [this]; exact hx.1
          · by_contra hlt; push Not at hlt
            let j' : Fin P.n := ⟨j.val - 1, by omega⟩
            have hrel : P.rightPt j' = P.leftPt j := by
              unfold TINT_DEF_00003_Partition.rightPt TINT_DEF_00003_Partition.leftPt
              congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, j']; omega)
            have hj'_mem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel ▸ hlt⟩
            have := Finset.min'_le S j' hj'_mem
            change j.val ≤ j.val - 1 at this; omega
        exact ⟨j, hj_le, hj_gt⟩
      obtain ⟨j, hjl, hjr⟩ := hex_j
      refine ⟨j, ⟨hjl, le_of_lt hjr⟩, P.rightPt j - x, sub_pos.mpr hjr, fun h hh hhδ => ?_⟩
      have hx_lt : x + h < P.rightPt j := by linarith [lt_of_lt_of_le hhδ (min_le_left _ _)]
      unfold pwLinear; rw [← Finset.sum_sub_distrib]
      have hsum : ∑ k : Fin P.n,
          (c k * (max (min (x + h) (P.rightPt k)) (P.leftPt k) - P.leftPt k) -
           c k * (max (min x (P.rightPt k)) (P.leftPt k) - P.leftPt k)) = c j * h := by
        rw [Finset.sum_eq_single j]
        · rw [min_eq_left (le_of_lt hx_lt), min_eq_left (le_of_lt hjr),
              max_eq_left (by linarith), max_eq_left hjl]; ring
        · intro k _ hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hrk_le : P.rightPt k ≤ P.leftPt j :=
              P.pts.monotone (show k.succ ≤ j.castSucc by change k.val + 1 ≤ j.val; exact hlt)
            rw [min_eq_right (by linarith), min_eq_right (by linarith), sub_self]
          · have hlk_ge : P.rightPt j ≤ P.leftPt k :=
              P.pts.monotone (show j.succ ≤ k.castSucc by change j.val + 1 ≤ k.val; exact hgt)
            rw [min_eq_left (by linarith [P.leftPt_lt_rightPt k]), min_eq_left (by linarith [P.leftPt_lt_rightPt k]),
                max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
        · intro hn; exact (hn (Finset.mem_univ j)).elim
      rw [hsum, mul_div_cancel_right₀ _ hh.ne']
    have hslope_L : ∀ (c : Fin P.n → ℝ) (x : ℝ), x ∈ Set.Ioc a b →
        ∃ j : Fin P.n, x ∈ Set.Icc (P.leftPt j) (P.rightPt j) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < min δ (x - a) →
            (pwLinear P c x - pwLinear P c (x - h)) / h = c j := fun c x hx => by
      have hex_j : ∃ j : Fin P.n, P.leftPt j < x ∧ x ≤ P.rightPt j := by
        let S : Finset (Fin P.n) := Finset.univ.filter fun i => x ≤ P.rightPt i
        have hSne : S.Nonempty := ⟨⟨P.n - 1, by have := P.n_pos; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have : P.rightPt ⟨P.n - 1, by have := P.n_pos; omega⟩ = b := by
              unfold TINT_DEF_00003_Partition.rightPt
              have hlast : (⟨P.n - 1, by have := P.n_pos; omega⟩ : Fin P.n).succ = Fin.last P.n :=
                Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; have := P.n_pos; omega)
              rw [hlast]; exact P.pts_last
            rw [this]; exact hx.2⟩⟩
        let j := S.min' hSne
        have hj_ge : x ≤ P.rightPt j := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        have hj_lt : P.leftPt j < x := by
          by_cases h0 : j.val = 0
          · have : P.leftPt j = a := by
              unfold TINT_DEF_00003_Partition.leftPt
              have : j.castSucc = 0 := Fin.ext h0
              rw [this]; exact P.pts_zero
            rw [this]; exact hx.1
          · by_contra hle; push Not at hle
            let j' : Fin P.n := ⟨j.val - 1, by omega⟩
            have hrel : P.rightPt j' = P.leftPt j := by
              unfold TINT_DEF_00003_Partition.rightPt TINT_DEF_00003_Partition.leftPt
              congr 1; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, j']; omega)
            have hj'_mem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel ▸ hle⟩
            have := Finset.min'_le S j' hj'_mem
            change j.val ≤ j.val - 1 at this; omega
        exact ⟨j, hj_lt, hj_ge⟩
      obtain ⟨j, hjl, hjr⟩ := hex_j
      refine ⟨j, ⟨le_of_lt hjl, hjr⟩, x - P.leftPt j, sub_pos.mpr hjl, fun h hh hhδ => ?_⟩
      have hx_gt : P.leftPt j < x - h := by linarith [lt_of_lt_of_le hhδ (min_le_left _ _)]
      unfold pwLinear; rw [← Finset.sum_sub_distrib]
      have hsum : ∑ k : Fin P.n,
          (c k * (max (min x (P.rightPt k)) (P.leftPt k) - P.leftPt k) -
           c k * (max (min (x - h) (P.rightPt k)) (P.leftPt k) - P.leftPt k)) = c j * h := by
        rw [Finset.sum_eq_single j]
        · rw [min_eq_left hjr, min_eq_left (by linarith),
              max_eq_left (le_of_lt hjl), max_eq_left (le_of_lt hx_gt)]; ring
        · intro k _ hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hrk_le : P.rightPt k ≤ P.leftPt j :=
              P.pts.monotone (show k.succ ≤ j.castSucc by change k.val + 1 ≤ j.val; exact hlt)
            rw [min_eq_right (by linarith), min_eq_right (by linarith), sub_self]
          · have hlk_ge : P.rightPt j ≤ P.leftPt k :=
              P.pts.monotone (show j.succ ≤ k.castSucc by change j.val + 1 ≤ k.val; exact hgt)
            rw [min_eq_left (by linarith [P.leftPt_lt_rightPt k]), min_eq_left (by linarith [P.leftPt_lt_rightPt k]),
                max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
        · intro hn; exact (hn (Finset.mem_univ j)).elim
      rw [hsum, mul_div_cancel_right₀ _ hh.ne']
    obtain ⟨mB, MB, hB⟩ := hbd
    have hsup_ge : ∀ (j : Fin P.n) (x : ℝ), x ∈ Set.Icc (P.leftPt j) (P.rightPt j) →
        f x ≤ TINT_DEF_00004_subSup f P j := fun j x hx =>
      le_csSup ⟨MB, by rintro _ ⟨y, hy, rfl⟩; exact (hB y (P.subinterval_subset_Icc j hy)).2⟩ ⟨x, hx, rfl⟩
    have hinf_le : ∀ (j : Fin P.n) (x : ℝ), x ∈ Set.Icc (P.leftPt j) (P.rightPt j) →
        TINT_DEF_00004_subInf f P j ≤ f x := fun j x hx =>
      csInf_le ⟨mB, by rintro _ ⟨y, hy, rfl⟩; exact (hB y (P.subinterval_subset_Icc j hy)).1⟩ ⟨x, hx, rfl⟩
    refine ⟨⟨hcont _, hat_a _, fun x hx => ?_, fun x hx => ?_⟩,
            ⟨hcont _, hat_a _, fun x hx => ?_, fun x hx => ?_⟩,
            hat_b _, hat_b _⟩
    · obtain ⟨j, hxj, δ, hδ, hq⟩ := hslope_R (fun k => TINT_DEF_00004_subSup f P k) x hx
      have hge := le_diniLowerRight_of_eventually (a := a) (b := b) (r := f x) hδ
        (fun h hh hhδ => by rw [hq h hh hhδ]; exact hsup_ge j x hxj)
      exact ⟨lt_of_lt_of_le (show TINT_DEF_00015_ExtReal.negInf < .finite (f x) by trivial) hge, hge⟩
    · obtain ⟨j, hxj, δ, hδ, hq⟩ := hslope_L (fun k => TINT_DEF_00004_subSup f P k) x hx
      have hge := le_diniLowerLeft_of_eventually (a := a) (b := b) (r := f x) hδ
        (fun h hh hhδ => by rw [hq h hh hhδ]; exact hsup_ge j x hxj)
      exact ⟨lt_of_lt_of_le (show TINT_DEF_00015_ExtReal.negInf < .finite (f x) by trivial) hge, hge⟩
    · obtain ⟨j, hxj, δ, hδ, hq⟩ := hslope_R (fun k => TINT_DEF_00004_subInf f P k) x hx
      have hle := diniUpperRight_le_of_eventually (a := a) (b := b) (r := f x) hδ
        (fun h hh hhδ => by rw [hq h hh hhδ]; exact hinf_le j x hxj)
      exact ⟨lt_of_le_of_lt hle (show TINT_DEF_00015_ExtReal.finite (f x) < .posInf by trivial), hle⟩
    · obtain ⟨j, hxj, δ, hδ, hq⟩ := hslope_L (fun k => TINT_DEF_00004_subInf f P k) x hx
      have hle := diniUpperLeft_le_of_eventually (a := a) (b := b) (r := f x) hδ
        (fun h hh hhδ => by rw [hq h hh hhδ]; exact hinf_le j x hxj)
      exact ⟨lt_of_le_of_lt hle (show TINT_DEF_00015_ExtReal.finite (f x) < .posInf by trivial), hle⟩
  obtain ⟨mB, MB, hB⟩ := hbd
  have hp_int : TINT_DEF_00052_PerronIntegrable a b f :=
    (perron_eps_criterion hab).mpr fun ε hε => by
      obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion hab hB).mp hf ε hε
      have h := hp_maj_min P
      exact ⟨_, _, h.1, h.2.1, by rw [h.2.2.1, h.2.2.2]; exact hP⟩
  refine ⟨hp_int, ?_⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion hab hB).mp hf ε hε
  have h := hp_maj_min P
  have hbp := perron_bounds_of_maj_min hab hp_int h.1 h.2.1
  rw [h.2.2.1, h.2.2.2] at hbp
  have hbr : TINT_DEF_00004_lowerSum f P ≤ TINT_NOT_00002_integral hab f ∧
      TINT_NOT_00002_integral hab f ≤ TINT_DEF_00004_upperSum f P := by
    have hlow : TINT_DEF_00004_lowerSum f P ≤ TINT_DEF_00005_lowerIntegral hab f :=
      le_csSup ⟨TINT_DEF_00004_upperSum f P, by
        rintro _ ⟨Q, rfl⟩; exact TINT_PRO_00009_lower_le_upper hB Q P⟩ ⟨P, rfl⟩
    have hup : TINT_DEF_00005_upperIntegral hab f ≤ TINT_DEF_00004_upperSum f P :=
      csInf_le ⟨TINT_DEF_00004_lowerSum f P, by
        rintro _ ⟨Q, rfl⟩; exact TINT_PRO_00009_lower_le_upper hB P Q⟩ ⟨P, rfl⟩
    have heq_r : TINT_NOT_00002_integral hab f = TINT_DEF_00005_lowerIntegral hab f := rfl
    exact ⟨heq_r ▸ hlow, by rw [TINT_NOT_00002_integral_eq_upper hf]; exact hup⟩
  rw [abs_le]; constructor <;> linarith

/-! ### `TINT-THM-00066` (§12.5.4) — TFC universal de Perron e inclusión estricta -/

/-- `TINT-THM-00066` (Parte 1): Si `F` admite derivada finita `F'` relativa a `[a, b]` en todo
punto de `[a, b]`, entonces `F' ∈ 𝒫([a, b])` y `perronIntegral a b F' = F b - F a`. -/
theorem TINT_THM_00066_perron_ftc {a b : ℝ} (hab : a < b) {F F' : ℝ → ℝ}
    (hF : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (F' x) (Set.Icc a b) x) :
    TINT_DEF_00052_PerronIntegrable a b F' ∧
    TINT_DEF_00052_perronIntegral a b F' = F b - F a := by
  let M : ℝ → ℝ := fun x => F x - F a
  have hM_cont : ContinuousOn M (Set.Icc a b) :=
    ContinuousOn.sub (fun x hx => (hF x hx).continuousWithinAt) continuousOn_const
  have hR_dini : ∀ x ∈ Set.Ico a b,
      TINT_DEF_00043_diniLowerRight a b M x = .finite (F' x) ∧
      TINT_DEF_00043_diniUpperRight a b M x = .finite (F' x) := fun x hx => by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp (hF x ⟨hx.1, le_of_lt hx.2⟩)
    have hev : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ h : ℝ, 0 < h → h < min δ (b - x) →
          F' x - η ≤ (M (x + h) - M x) / h ∧ (M (x + h) - M x) / h ≤ F' x + η := fun η hη => by
      obtain ⟨δ, hδ, hprop⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht η hη
      refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
      have hmem : x + h ∈ Set.Icc a b \ {x} :=
        ⟨⟨by linarith [hx.1], by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)]⟩, fun heq => by
          have := Set.mem_singleton_iff.mp heq; linarith⟩
      have hdist : dist (x + h) x < δ := by
        rw [Real.dist_eq, show x + h - x = h by ring, abs_of_pos hh]
        exact lt_of_lt_of_le hhδ (min_le_left _ _)
      have hcl := hprop hmem hdist
      rw [Real.dist_eq, slope_def_field, show x + h - x = h by ring] at hcl
      have hrew : (M (x + h) - M x) / h = (F (x + h) - F x) / h := by dsimp only [M]; ring
      rw [hrew]; exact ⟨by linarith [(abs_lt.mp hcl).1], by linarith [(abs_lt.mp hcl).2]⟩
    have hlo_ge : TINT_DEF_00015_ExtReal.finite (F' x) ≤ TINT_DEF_00043_diniLowerRight a b M x :=
      le_diniLowerRight_of_forall_sub fun η hη => by
        obtain ⟨δ, hδ, hp⟩ := hev η hη
        exact le_diniLowerRight_of_eventually hδ fun h hh hhδ => (hp h hh hhδ).1
    have hup_le : TINT_DEF_00043_diniUpperRight a b M x ≤ TINT_DEF_00015_ExtReal.finite (F' x) :=
      diniUpperRight_le_of_forall_add fun η hη => by
        obtain ⟨δ, hδ, hp⟩ := hev η hη
        exact diniUpperRight_le_of_eventually hδ fun h hh hhδ => (hp h hh hhδ).2
    have hord := diniLowerRight_le_diniUpperRight (a := a) (f := M) hx.2
    exact ⟨le_antisymm (le_trans hord hup_le) hlo_ge, le_antisymm hup_le (le_trans hlo_ge hord)⟩
  have hL_dini : ∀ x ∈ Set.Ioc a b,
      TINT_DEF_00043_diniLowerLeft a b M x = .finite (F' x) ∧
      TINT_DEF_00043_diniUpperLeft a b M x = .finite (F' x) := fun x hx => by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp (hF x ⟨le_of_lt hx.1, hx.2⟩)
    have hev : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ h : ℝ, 0 < h → h < min δ (x - a) →
          F' x - η ≤ (M x - M (x - h)) / h ∧ (M x - M (x - h)) / h ≤ F' x + η := fun η hη => by
      obtain ⟨δ, hδ, hprop⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht η hη
      refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
      have hmem : x - h ∈ Set.Icc a b \ {x} :=
        ⟨⟨by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)], by linarith [hx.2]⟩, fun heq => by
          have := Set.mem_singleton_iff.mp heq; linarith⟩
      have hdist : dist (x - h) x < δ := by
        rw [Real.dist_eq, show x - h - x = -h by ring, abs_neg, abs_of_pos hh]
        exact lt_of_lt_of_le hhδ (min_le_left _ _)
      have hcl := hprop hmem hdist
      rw [Real.dist_eq, slope_def_field] at hcl
      have hrew : (M x - M (x - h)) / h = (F (x - h) - F x) / (x - h - x) := by
        dsimp only [M]; field_simp [hh.ne']; ring
      rw [hrew]; exact ⟨by linarith [(abs_lt.mp hcl).1], by linarith [(abs_lt.mp hcl).2]⟩
    have hlo_ge : TINT_DEF_00015_ExtReal.finite (F' x) ≤ TINT_DEF_00043_diniLowerLeft a b M x :=
      le_diniLowerLeft_of_forall_sub fun η hη => by
        obtain ⟨δ, hδ, hp⟩ := hev η hη
        exact le_diniLowerLeft_of_eventually hδ fun h hh hhδ => (hp h hh hhδ).1
    have hup_le : TINT_DEF_00043_diniUpperLeft a b M x ≤ TINT_DEF_00015_ExtReal.finite (F' x) :=
      diniUpperLeft_le_of_forall_add fun η hη => by
        obtain ⟨δ, hδ, hp⟩ := hev η hη
        exact diniUpperLeft_le_of_eventually hδ fun h hh hhδ => (hp h hh hhδ).2
    have hord := diniLowerLeft_le_diniUpperLeft (b := b) (f := M) hx.1
    exact ⟨le_antisymm (le_trans hord hup_le) hlo_ge, le_antisymm hup_le (le_trans hlo_ge hord)⟩
  have hM_maj : TINT_DEF_00052_IsMajorant a b F' M :=
    ⟨hM_cont, sub_self _,
      fun x hx => by rw [(hR_dini x hx).1]; exact ⟨by simp [LT.lt, TINT_DEF_00015_ExtReal.lt], le_rfl⟩,
      fun x hx => by rw [(hL_dini x hx).1]; exact ⟨by simp [LT.lt, TINT_DEF_00015_ExtReal.lt], le_rfl⟩⟩
  have hM_min : TINT_DEF_00052_IsMinorant a b F' M :=
    ⟨hM_cont, sub_self _,
      fun x hx => by rw [(hR_dini x hx).2]; exact ⟨by simp [LT.lt, TINT_DEF_00015_ExtReal.lt], le_rfl⟩,
      fun x hx => by rw [(hL_dini x hx).2]; exact ⟨by simp [LT.lt, TINT_DEF_00015_ExtReal.lt], le_rfl⟩⟩
  have hp : TINT_DEF_00052_PerronIntegrable a b F' :=
    (perron_eps_criterion hab).mpr fun ε hε => ⟨M, M, hM_maj, hM_min, by linarith⟩
  have hb := perron_bounds_of_maj_min hab hp hM_maj hM_min
  exact ⟨hp, le_antisymm hb.2 hb.1⟩

/-- `TINT-THM-00066` (Parte 2): Inclusión estricta `ℛ([0, 1]) ⊂neq 𝒫([0, 1])` vía la derivada
de la función de Volterra (`TINT-THM-00021`). -/
theorem TINT_THM_00066_strict_inclusion :
    (∀ f : ℝ → ℝ, f ∈ TINT_NOT_00002_RiemannSet zero_lt_one →
      TINT_DEF_00052_PerronIntegrable 0 1 f) ∧
    ∃ f : ℝ → ℝ,
      TINT_DEF_00052_PerronIntegrable 0 1 f ∧
      f ∉ TINT_NOT_00002_RiemannSet zero_lt_one := by
  refine ⟨fun f hf => (TINT_PRO_00059_extends_riemann zero_lt_one hf).1,
    TINT_DEF_00014_volterraDeriv, ?_, ?_⟩
  · exact (TINT_THM_00066_perron_ftc zero_lt_one TINT_THM_00021_volterra.1).1
  · exact TINT_THM_00021_volterra.2.2.2.2.2.2.2

end TratadoIntegracion.Chapter12.PerronIntegral
