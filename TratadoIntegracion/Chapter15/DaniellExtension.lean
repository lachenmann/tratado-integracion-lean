import TratadoIntegracion.Chapter15.DaniellElementary
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter8.RealPowersLp

/-!
# Capítulo 15, Secciones 15.3–15.4 — Cono `ℰ_↑`, espacio `ℒ¹(I)` y teoremas de convergencia de Daniell

Certificación en nivel `lean-structural` sobre `ℝ` de los ocho resultados de §§15.3–15.4 de
`TINT-C15 v1.0.0` (100 % libre de `AC` pleno y `DC`; cero imports ni referencias a Vitali):

- `TINT-DEF-00057` (`none`): Conos `ℰ_↑`, `ℰ_↓` e integrales monótonas `I_↑`, `I_↓` en `ℝ̄`.
- `TINT-PRO-00067` (`none`): Buena definición, extensión de `I`, monotonía, cono convexo,
  estabilidad reticular e identidad modular en `(ℰ_↑, I_↑)` y `(ℰ_↓, I_↓)`.
- `TINT-LEM-00021` (`AC_omega`): Cerradura de `ℰ_↑` bajo límites puntuales crecientes y
  `I_↑(sup_k u_k) = sup_k I_↑(u_k)`.
- `TINT-DEF-00058` (`none`): Integrales superior `Ī` e inferior `I̲`, espacio `ℒ¹(I)`,
  integral extendida `Î`, conjuntos `I`-nulos y propiedades `I`-c.t.p.
- `TINT-PRO-00068` (`AC_omega`): Consistencia con `I_↑`, separación `I̲ ≤ Ī`, monotonía,
  homogeneidad positiva, subaditividad finita y numerable, conjuntos `I`-nulos y finitud
  `I`-c.t.p. bajo `Ī(|f|) < +∞`.
- `TINT-THM-00080` (`AC_omega`): Criterio bilateral del sándwich funcional, invariancia
  `I`-c.t.p., estabilidad bajo `f⁺, f⁻, |f|`, finitud `I`-c.t.p., estructura de retículo
  vectorial para `f +_I g`, monotonía, desigualdad triangular y densidad de `ℰ` en `ℒ¹(I)`.
- `TINT-THM-00081` (`AC_omega`): Teorema de convergencia monótona de Daniell (Beppo Levi
  funcional) para sucesiones crecientes `I`-c.t.p. y para series no negativas.
- `TINT-COR-00026` (`AC_omega`): Lema de Fatou, teorema de convergencia dominada y completitud
  de Banach de `L¹(I) := ℒ¹(I) / ~_I` (Riesz–Fischer), densidad de `[ℰ]` y extracción de
  subsucesión convergente `I`-c.t.p.

Construcción enteramente propia sobre nuestra infraestructura `Chapter1..Chapter8`, sin atajos
externos (`DQA-14`, `DQA-18`).
-/

namespace TratadoIntegracion.Chapter15.DaniellExtension

open Filter
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter15.DaniellElementary

/-! ### Auxiliares aritméticos en `ExtReal` (`TINT_DEF_00015_ExtReal`) -/

/-- Suma en `ℝ̄` que coincide con `TINT_DEF_00015_addPartial` sobre todo su dominio definido
`TINT_DEF_00015_AddDefined` (en particular en `(-∞, +∞]` y en `[-∞, +∞)`). -/
def extAddD : TINT_DEF_00015_ExtReal → TINT_DEF_00015_ExtReal → TINT_DEF_00015_ExtReal
  | .finite r, .finite s => .finite (r + s)
  | .posInf, .finite _ => .posInf
  | .finite _, .posInf => .posInf
  | .posInf, .posInf => .posInf
  | .negInf, _ => .negInf
  | _, .negInf => .negInf

lemma extAddD_eq_addPartial {a b : TINT_DEF_00015_ExtReal} (h : TINT_DEF_00015_AddDefined a b) :
    TINT_DEF_00015_addPartial a b = some (extAddD a b) := by
  cases a <;> cases b <;> simp [TINT_DEF_00015_AddDefined, TINT_DEF_00015_addPartial, extAddD] at h ⊢

@[simp] lemma extAddD_finite (r s : ℝ) :
    extAddD (.finite r) (.finite s) = .finite (r + s) := rfl

lemma extAddD_comm (a b : TINT_DEF_00015_ExtReal) :
    extAddD a b = extAddD b a := by
  cases a <;> cases b <;> first | rfl | exact congrArg TINT_DEF_00015_ExtReal.finite (add_comm _ _)

lemma extAddD_assoc_of_ne_negInf {a b c : TINT_DEF_00015_ExtReal}
    (ha : a ≠ .negInf) (hb : b ≠ .negInf) (hc : c ≠ .negInf) :
    extAddD (extAddD a b) c = extAddD a (extAddD b c) := by
  cases a <;> cases b <;> cases c <;>
    first | exact False.elim (ha rfl) | exact False.elim (hb rfl) | exact False.elim (hc rfl)
          | rfl | exact congrArg TINT_DEF_00015_ExtReal.finite (add_assoc _ _ _)

lemma extAddD_zero_left (a : TINT_DEF_00015_ExtReal) : extAddD (.finite 0) a = a := by
  cases a <;> simp [extAddD]

lemma extAddD_zero_right (a : TINT_DEF_00015_ExtReal) : extAddD a (.finite 0) = a := by
  cases a <;> simp [extAddD]

lemma extAddD_ne_negInf {a b : TINT_DEF_00015_ExtReal}
    (ha : a ≠ .negInf) (hb : b ≠ .negInf) : extAddD a b ≠ .negInf := by
  cases a <;> cases b <;>
    first | exact False.elim (ha rfl) | exact False.elim (hb rfl) | simp [extAddD]

lemma extAddD_ne_posInf {a b : TINT_DEF_00015_ExtReal}
    (ha : a ≠ .posInf) (hb : b ≠ .posInf) : extAddD a b ≠ .posInf := by
  cases a <;> cases b <;>
    first | exact False.elim (ha rfl) | exact False.elim (hb rfl) | simp [extAddD]

lemma extAddD_mono {a a' b b' : TINT_DEF_00015_ExtReal}
    (ha : a ≤ a') (hb : b ≤ b')
    (hdef : TINT_DEF_00015_AddDefined a b) (hdef' : TINT_DEF_00015_AddDefined a' b') :
    extAddD a b ≤ extAddD a' b' := by
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    first
    | exact False.elim hdef
    | exact False.elim hdef'
    | exact False.elim ha
    | exact False.elim hb
    | trivial
    | exact add_le_add (α := ℝ) ha hb

lemma neg_extAddD {a b : TINT_DEF_00015_ExtReal} (h : TINT_DEF_00015_AddDefined a b) :
    -(extAddD a b) = extAddD (-a) (-b) := by
  cases a <;> cases b <;>
    first
    | exact False.elim h
    | rfl
    | exact congrArg TINT_DEF_00015_ExtReal.finite (neg_add _ _)

lemma extSmul_finite (α r : ℝ) : extSmul α (.finite r) = .finite (α * r) := rfl

lemma extSmul_zero (x : TINT_DEF_00015_ExtReal) : extSmul 0 x = .finite 0 := by
  unfold extSmul
  cases x with
  | negInf => exact TINT_CNV_00002_zero_mul_negInf
  | posInf => exact TINT_CNV_00002_zero_mul_posInf
  | finite r => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp

lemma extSmul_posInf {α : ℝ} (hα : 0 < α) : extSmul α .posInf = .posInf := by
  unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
  have h : α > 0 := hα
  simp only [if_pos h]

lemma extSmul_negInf {α : ℝ} (hα : 0 < α) : extSmul α .negInf = .negInf := by
  unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
  have h : α > 0 := hα
  simp only [if_pos h]

lemma extSmul_posInf_of_neg {α : ℝ} (hα : α < 0) : extSmul α .posInf = .negInf := by
  unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
  have h1 : ¬ (α > 0) := not_lt.mpr (le_of_lt hα)
  simp only [if_neg h1, if_pos hα]

lemma extSmul_negInf_of_neg {α : ℝ} (hα : α < 0) : extSmul α .negInf = .posInf := by
  unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
  have h1 : ¬ (α > 0) := not_lt.mpr (le_of_lt hα)
  simp only [if_neg h1, if_pos hα]

lemma extSmul_neg_one (x : TINT_DEF_00015_ExtReal) : extSmul (-1) x = -x := by
  cases x with
  | finite r => rw [extSmul_finite]; congr 1; ring
  | posInf => exact extSmul_posInf_of_neg (by norm_num)
  | negInf => exact extSmul_negInf_of_neg (by norm_num)

lemma extSmul_one (x : TINT_DEF_00015_ExtReal) : extSmul 1 x = x := by
  cases x with
  | finite r => rw [extSmul_finite]; congr 1; ring
  | posInf => exact extSmul_posInf zero_lt_one
  | negInf => exact extSmul_negInf zero_lt_one

lemma extLimInf_congr_at {X Y : Type*} {f : ℕ → X → TINT_DEF_00015_ExtReal}
    {g : ℕ → Y → TINT_DEF_00015_ExtReal} {x : X} {y : Y} (h : ∀ n, f n x = g n y) :
    extLimInf f x = extLimInf g y := by
  unfold extLimInf extSeqSup extSeqInf; simp_rw [h]

lemma extLimSup_congr_at {X Y : Type*} {f : ℕ → X → TINT_DEF_00015_ExtReal}
    {g : ℕ → Y → TINT_DEF_00015_ExtReal} {x : X} {y : Y} (h : ∀ n, f n x = g n y) :
    extLimSup f x = extLimSup g y := by
  unfold extLimSup extSeqInf extSeqSup; simp_rw [h]

lemma addDefined_of_ne_negInf {a b : TINT_DEF_00015_ExtReal}
    (ha : a ≠ .negInf) (hb : b ≠ .negInf) : TINT_DEF_00015_AddDefined a b := by
  cases a <;> cases b <;>
    first | exact False.elim (ha rfl) | exact False.elim (hb rfl) | trivial

lemma addDefined_of_ne_posInf {a b : TINT_DEF_00015_ExtReal}
    (ha : a ≠ .posInf) (hb : b ≠ .posInf) : TINT_DEF_00015_AddDefined a b := by
  cases a <;> cases b <;>
    first | exact False.elim (ha rfl) | exact False.elim (hb rfl) | trivial

lemma le_extSup' {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal} (hx : x ∈ A) :
    x ≤ TINT_PRO_00023_extSup A := (TINT_PRO_00023_isLUB_extSup A).1 hx

lemma extSup_le' {A : Set TINT_DEF_00015_ExtReal} {u : TINT_DEF_00015_ExtReal}
    (hu : ∀ x ∈ A, x ≤ u) : TINT_PRO_00023_extSup A ≤ u := (TINT_PRO_00023_isLUB_extSup A).2 hu

lemma extInf_le' {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal} (hx : x ∈ A) :
    TINT_PRO_00023_extInf A ≤ x := (TINT_PRO_00023_isGLB_extInf A).1 hx

lemma le_extInf' {A : Set TINT_DEF_00015_ExtReal} {l : TINT_DEF_00015_ExtReal}
    (hl : ∀ x ∈ A, l ≤ x) : l ≤ TINT_PRO_00023_extInf A := (TINT_PRO_00023_isGLB_extInf A).2 hl

lemma extSup_mono' {A B : Set TINT_DEF_00015_ExtReal} (hAB : A ⊆ B) :
    TINT_PRO_00023_extSup A ≤ TINT_PRO_00023_extSup B :=
  extSup_le' fun _ hx => le_extSup' (hAB hx)

lemma extInf_mono' {A B : Set TINT_DEF_00015_ExtReal} (hAB : A ⊆ B) :
    TINT_PRO_00023_extInf B ≤ TINT_PRO_00023_extInf A :=
  le_extInf' fun _ hx => extInf_le' (hAB hx)

lemma exists_lt_of_lt_extSup' {A : Set TINT_DEF_00015_ExtReal} {b : TINT_DEF_00015_ExtReal}
    (h : b < TINT_PRO_00023_extSup A) : ∃ x ∈ A, b < x := by
  by_contra hnot; push Not at hnot
  exact not_le_of_gt h (extSup_le' hnot)

lemma exists_lt_of_extInf_lt' {A : Set TINT_DEF_00015_ExtReal} {b : TINT_DEF_00015_ExtReal}
    (h : TINT_PRO_00023_extInf A < b) : ∃ x ∈ A, x < b := by
  by_contra hnot; push Not at hnot
  exact not_le_of_gt h (le_extInf' hnot)

lemma extSup_range_finite_add {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b) :
    TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (a n + b n)) =
      extAddD (TINT_PRO_00023_extSup (Set.range fun n => .finite (a n)))
              (TINT_PRO_00023_extSup (Set.range fun n => .finite (b n))) := by
  set Sa := TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (a n))
  set Sb := TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (b n))
  have hSa_ne : Sa ≠ .negInf := fun h => by
    have hle : TINT_DEF_00015_ExtReal.finite (a 0) ≤ Sa := le_extSup' ⟨0, rfl⟩
    rw [h] at hle; exact hle
  have hSb_ne : Sb ≠ .negInf := fun h => by
    have hle : TINT_DEF_00015_ExtReal.finite (b 0) ≤ Sb := le_extSup' ⟨0, rfl⟩
    rw [h] at hle; exact hle
  apply le_antisymm
  · refine extSup_le' ?_
    rintro _ ⟨n, rfl⟩
    exact extAddD_mono
      (le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (a k)) ⟨n, rfl⟩)
      (le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (b k)) ⟨n, rfl⟩)
      trivial (addDefined_of_ne_negInf hSa_ne hSb_ne)
  · cases hSa : Sa with
    | negInf => exact False.elim (hSa_ne hSa)
    | posInf =>
      cases hSb : Sb with
      | negInf => exact False.elim (hSb_ne hSb)
      | posInf | finite _ =>
        change TINT_DEF_00015_ExtReal.posInf ≤ _
        cases hS : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (a n + b n)) with
        | posInf => exact le_refl _
        | negInf =>
          exfalso
          have hle : TINT_DEF_00015_ExtReal.finite (a 0 + b 0) ≤
              TINT_PRO_00023_extSup (Set.range fun n => .finite (a n + b n)) := le_extSup' ⟨0, rfl⟩
          rw [hS] at hle; exact hle
        | finite M =>
          exfalso
          have hlt : TINT_DEF_00015_ExtReal.finite (M - b 0) < Sa := by rw [hSa]; trivial
          obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_extSup' hlt
          have hle : TINT_DEF_00015_ExtReal.finite (a n + b n) ≤ .finite M := by
            rw [← hS]; exact le_extSup' ⟨n, rfl⟩
          have hbn : b 0 ≤ b n := hb (Nat.zero_le n)
          have h1 : M - b 0 < a n := hn
          have h2 : a n + b n ≤ M := hle
          linarith
    | finite ra =>
      cases hSb : Sb with
      | negInf => exact False.elim (hSb_ne hSb)
      | posInf =>
        change TINT_DEF_00015_ExtReal.posInf ≤ _
        cases hS : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (a n + b n)) with
        | posInf => exact le_refl _
        | negInf =>
          exfalso
          have hle : TINT_DEF_00015_ExtReal.finite (a 0 + b 0) ≤
              TINT_PRO_00023_extSup (Set.range fun n => .finite (a n + b n)) := le_extSup' ⟨0, rfl⟩
          rw [hS] at hle; exact hle
        | finite M =>
          exfalso
          have hlt : TINT_DEF_00015_ExtReal.finite (M - a 0) < Sb := by rw [hSb]; trivial
          obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_extSup' hlt
          have hle : TINT_DEF_00015_ExtReal.finite (a n + b n) ≤ .finite M := by
            rw [← hS]; exact le_extSup' ⟨n, rfl⟩
          have han : a 0 ≤ a n := ha (Nat.zero_le n)
          have h1 : M - a 0 < b n := hn
          have h2 : a n + b n ≤ M := hle
          linarith
      | finite rb =>
        change TINT_DEF_00015_ExtReal.finite (ra + rb) ≤ _
        cases hS : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (a n + b n)) with
        | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
        | negInf =>
          exfalso
          have hle : TINT_DEF_00015_ExtReal.finite (a 0 + b 0) ≤
              TINT_PRO_00023_extSup (Set.range fun n => .finite (a n + b n)) := le_extSup' ⟨0, rfl⟩
          rw [hS] at hle; exact hle
        | finite M =>
          show ra + rb ≤ M
          by_contra hlt
          push Not at hlt
          let ε : ℝ := (ra + rb - M) / 2
          have hε : 0 < ε := by dsimp [ε]; linarith
          obtain ⟨_, ⟨n₁, rfl⟩, hn₁⟩ := exists_lt_of_lt_extSup'
            (show TINT_DEF_00015_ExtReal.finite (ra - ε) < Sa by rw [hSa]; show ra - ε < ra; linarith)
          obtain ⟨_, ⟨n₂, rfl⟩, hn₂⟩ := exists_lt_of_lt_extSup'
            (show TINT_DEF_00015_ExtReal.finite (rb - ε) < Sb by rw [hSb]; show rb - ε < rb; linarith)
          let N := max n₁ n₂
          have hle : TINT_DEF_00015_ExtReal.finite (a N + b N) ≤ .finite M := by
            rw [← hS]; exact le_extSup' ⟨N, rfl⟩
          have h1 : ra - ε < a n₁ := hn₁
          have h2 : rb - ε < b n₂ := hn₂
          have h3 : a n₁ ≤ a N := ha (le_max_left _ _)
          have h4 : b n₂ ≤ b N := hb (le_max_right _ _)
          have h5 : a N + b N ≤ M := hle
          dsimp [ε] at h1 h2
          linarith

lemma extSup_range_finite_smul {a : ℕ → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (α * a n)) =
      extSmul α (TINT_PRO_00023_extSup (Set.range fun n => .finite (a n))) := by
  set Sa := TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (a n))
  have hSa_ne : Sa ≠ .negInf := fun h => by
    have hle : TINT_DEF_00015_ExtReal.finite (a 0) ≤ Sa := le_extSup' ⟨0, rfl⟩
    rw [h] at hle; exact hle
  rcases eq_or_lt_of_le hα with rfl | hpos
  · have hrg : (Set.range fun n : ℕ => TINT_DEF_00015_ExtReal.finite (0 * a n)) = {.finite 0} := by
      ext x; simp
    rw [hrg]
    have hl : TINT_PRO_00023_extSup {.finite 0} = .finite 0 :=
      le_antisymm (extSup_le' (by rintro _ rfl; exact le_rfl)) (le_extSup' rfl)
    rw [hl]
    unfold extSmul
    cases Sa with
    | negInf => exact TINT_CNV_00002_zero_mul_negInf.symm
    | posInf => exact TINT_CNV_00002_zero_mul_posInf.symm
    | finite r => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
  · have hsmul_pos : ∀ x : TINT_DEF_00015_ExtReal, x ≠ .negInf →
        (extSmul α x = match x with | .finite r => .finite (α * r) | .posInf => .posInf | .negInf => .negInf) := by
      intro x _
      cases x with
      | finite r => exact extSmul_finite α r
      | posInf => exact extSmul_posInf hpos
      | negInf => exact extSmul_negInf hpos
    rw [hsmul_pos Sa hSa_ne]
    cases hSa : Sa with
    | negInf => exact False.elim (hSa_ne hSa)
    | posInf =>
      apply le_antisymm (TINT_DEF_00015_ExtReal.le_posInf _)
      cases hS : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (α * a n)) with
      | posInf => exact le_refl _
      | negInf =>
        exfalso
        have hle : TINT_DEF_00015_ExtReal.finite (α * a 0) ≤
            TINT_PRO_00023_extSup (Set.range fun n => .finite (α * a n)) := le_extSup' ⟨0, rfl⟩
        rw [hS] at hle; exact hle
      | finite M =>
        exfalso
        obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_extSup'
          (show TINT_DEF_00015_ExtReal.finite (M / α) < Sa by rw [hSa]; trivial)
        have hle : TINT_DEF_00015_ExtReal.finite (α * a n) ≤ .finite M := by
          rw [← hS]; exact le_extSup' ⟨n, rfl⟩
        have h1 : M / α < a n := hn
        have h2 : α * a n ≤ M := hle
        have h3 := (div_lt_iff₀ hpos).mp h1
        linarith
    | finite r =>
      apply le_antisymm
      · refine extSup_le' ?_
        rintro _ ⟨n, rfl⟩
        have hle : TINT_DEF_00015_ExtReal.finite (a n) ≤ .finite r := by
          rw [← hSa]; exact le_extSup' ⟨n, rfl⟩
        exact show α * a n ≤ α * r from mul_le_mul_of_nonneg_left (show a n ≤ r from hle) (le_of_lt hpos)
      · cases hS : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (α * a n)) with
        | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
        | negInf =>
          exfalso
          have hle : TINT_DEF_00015_ExtReal.finite (α * a 0) ≤
              TINT_PRO_00023_extSup (Set.range fun n => .finite (α * a n)) := le_extSup' ⟨0, rfl⟩
          rw [hS] at hle; exact hle
        | finite M =>
          show α * r ≤ M
          have hr_le : r ≤ M / α := by
            have hle : Sa ≤ .finite (M / α) := by
              refine extSup_le' ?_
              rintro _ ⟨n, rfl⟩
              have h1 : TINT_DEF_00015_ExtReal.finite (α * a n) ≤ .finite M := by
                rw [← hS]; exact le_extSup' ⟨n, rfl⟩
              exact (le_div_iff₀' hpos).mpr h1
            rw [hSa] at hle; exact hle
          exact (le_div_iff₀' hpos).mp hr_le

lemma extSup_range_finite_max {a b : ℕ → ℝ} (_ha : Monotone a) (_hb : Monotone b) :
    TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (max (a n) (b n))) =
      max (TINT_PRO_00023_extSup (Set.range fun n => .finite (a n)))
          (TINT_PRO_00023_extSup (Set.range fun n => .finite (b n))) := by
  apply le_antisymm
  · refine extSup_le' ?_
    rintro _ ⟨n, rfl⟩
    dsimp only
    rcases le_total (a n) (b n) with h | h
    · rw [max_eq_right h]
      exact le_trans (le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (b k)) ⟨n, rfl⟩)
        (le_max_right _ _)
    · rw [max_eq_left h]
      exact le_trans (le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (a k)) ⟨n, rfl⟩)
        (le_max_left _ _)
  · refine max_le (extSup_le' ?_) (extSup_le' ?_)
    · rintro _ ⟨n, rfl⟩
      exact le_trans (show TINT_DEF_00015_ExtReal.finite (a n) ≤ .finite (max (a n) (b n)) from
          show a n ≤ max (a n) (b n) from le_max_left _ _)
        (le_extSup' ⟨n, rfl⟩)
    · rintro _ ⟨n, rfl⟩
      exact le_trans (show TINT_DEF_00015_ExtReal.finite (b n) ≤ .finite (max (a n) (b n)) from
          show b n ≤ max (a n) (b n) from le_max_right _ _)
        (le_extSup' ⟨n, rfl⟩)

lemma extSup_range_finite_min {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b) :
    TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (min (a n) (b n))) =
      min (TINT_PRO_00023_extSup (Set.range fun n => .finite (a n)))
          (TINT_PRO_00023_extSup (Set.range fun n => .finite (b n))) := by
  set Sa := TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (a n))
  set Sb := TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (b n))
  apply le_antisymm
  · refine le_min (extSup_le' ?_) (extSup_le' ?_)
    · rintro _ ⟨n, rfl⟩
      exact le_trans (show TINT_DEF_00015_ExtReal.finite (min (a n) (b n)) ≤ .finite (a n) from
          show min (a n) (b n) ≤ a n from min_le_left _ _)
        (le_extSup' ⟨n, rfl⟩)
    · rintro _ ⟨n, rfl⟩
      exact le_trans (show TINT_DEF_00015_ExtReal.finite (min (a n) (b n)) ≤ .finite (b n) from
          show min (a n) (b n) ≤ b n from min_le_right _ _)
        (le_extSup' ⟨n, rfl⟩)
  · by_contra hlt
    have hlt' : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (min (a n) (b n))) <
        min Sa Sb := not_le.mp hlt
    cases hS : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (min (a n) (b n))) with
    | posInf => rw [hS] at hlt'; exact not_lt_of_ge (TINT_DEF_00015_ExtReal.le_posInf _) hlt'
    | negInf =>
      have hle : TINT_DEF_00015_ExtReal.finite (min (a 0) (b 0)) ≤
          TINT_PRO_00023_extSup (Set.range fun n => .finite (min (a n) (b n))) := le_extSup' ⟨0, rfl⟩
      rw [hS] at hle; exact hle
    | finite M =>
      rw [hS] at hlt'
      have hltA : TINT_DEF_00015_ExtReal.finite M < Sa := lt_of_lt_of_le hlt' (min_le_left _ _)
      have hltB : TINT_DEF_00015_ExtReal.finite M < Sb := lt_of_lt_of_le hlt' (min_le_right _ _)
      obtain ⟨_, ⟨n₁, rfl⟩, hn₁⟩ := exists_lt_of_lt_extSup' hltA
      obtain ⟨_, ⟨n₂, rfl⟩, hn₂⟩ := exists_lt_of_lt_extSup' hltB
      let N := max n₁ n₂
      have hle : TINT_DEF_00015_ExtReal.finite (min (a N) (b N)) ≤ .finite M := by
        rw [← hS]; exact le_extSup' ⟨N, rfl⟩
      have h1 : M < a N := lt_of_lt_of_le hn₁ (ha (le_max_left _ _))
      have h2 : M < b N := lt_of_lt_of_le hn₂ (hb (le_max_right _ _))
      have h3 : min (a N) (b N) ≤ M := hle
      exact not_lt_of_ge h3 (lt_min h1 h2)

/-! ### `TINT-DEF-00057` (§15.3.1, `none`): Conos `ℰ_↑`, `ℰ_↓` e integrales `I_↑`, `I_↓` -/

/-- `TINT-DEF-00057` (Parte 1): Cono `ℰ_↑` de límites puntuales crecientes de sucesiones en `ℰ`. -/
def TINT_DEF_00057_UpCone {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    Set (X → TINT_DEF_00015_ExtReal) :=
  { u | ∃ f : ℕ → X → ℝ,
      (∀ n, f n ∈ D.lattice.carrier) ∧
      (∀ n x, f n x ≤ f (n + 1) x) ∧
      ∀ x, u x = TINT_PRO_00023_extSup (Set.range fun n => .finite (f n x)) }

/-- `TINT-DEF-00057` (Parte 3): Cono opuesto `ℰ_↓ := -ℰ_↑`. -/
def TINT_DEF_00057_DownCone {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    Set (X → TINT_DEF_00015_ExtReal) :=
  { v | (fun x => -v x) ∈ TINT_DEF_00057_UpCone D }

open Classical in
/-- `TINT-DEF-00057` (Parte 2): Integral monótona superior `I_↑(u) ∈ (-∞, +∞]`. -/
noncomputable def TINT_DEF_00057_upIntegral {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (u : X → TINT_DEF_00015_ExtReal) : TINT_DEF_00015_ExtReal :=
  if h : u ∈ TINT_DEF_00057_UpCone D then
    TINT_PRO_00023_extSup (Set.range fun n => .finite (D.integral (h.choose n)))
  else .posInf

/-- `TINT-DEF-00057` (Parte 3): Integral monótona inferior `I_↓(v) := -I_↑(-v) ∈ [-∞, +∞)`. -/
noncomputable def TINT_DEF_00057_downIntegral {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (v : X → TINT_DEF_00015_ExtReal) : TINT_DEF_00015_ExtReal :=
  -(TINT_DEF_00057_upIntegral D (fun x => -v x))

/-! ### `TINT-PRO-00067` (§15.3.2, `none`): Propiedades de `(ℰ_↑, I_↑)` y `(ℰ_↓, I_↓)` -/

private lemma upCone_mono_repr {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {f g : ℕ → X → ℝ}
    (hf : ∀ n, f n ∈ D.lattice.carrier) (hg : ∀ m, g m ∈ D.lattice.carrier)
    (_hf_inc : ∀ n x, f n x ≤ f (n + 1) x) (hg_inc : ∀ m x, g m x ≤ g (m + 1) x)
    (hle : ∀ x, TINT_PRO_00023_extSup (Set.range fun n => .finite (f n x)) ≤
                TINT_PRO_00023_extSup (Set.range fun m => .finite (g m x))) :
    TINT_PRO_00023_extSup (Set.range fun n => .finite (D.integral (f n))) ≤
      TINT_PRO_00023_extSup (Set.range fun m => .finite (D.integral (g m))) := by
  have hd3_equiv := TINT_PRO_00066_d3_equivalences D.lattice D.integral D.d1_linear D.d2_pos
  have hP3 := hd3_equiv.2.mp (hd3_equiv.1.mp D.d3_mono_zero)
  refine extSup_le' ?_
  rintro _ ⟨n, rfl⟩
  exact hP3 g (f n) hg (hf n) hg_inc fun x =>
    le_trans (le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (f k x)) ⟨n, rfl⟩) (hle x)

private lemma upIntegral_eq_of_repr {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {u : X → TINT_DEF_00015_ExtReal} {f : ℕ → X → ℝ}
    (hf : ∀ n, f n ∈ D.lattice.carrier) (hf_inc : ∀ n x, f n x ≤ f (n + 1) x)
    (hu : ∀ x, u x = TINT_PRO_00023_extSup (Set.range fun n => .finite (f n x))) :
    TINT_DEF_00057_upIntegral D u =
      TINT_PRO_00023_extSup (Set.range fun n => .finite (D.integral (f n))) := by
  have hmem : u ∈ TINT_DEF_00057_UpCone D := ⟨f, hf, hf_inc, hu⟩
  unfold TINT_DEF_00057_upIntegral
  rw [dif_pos hmem]
  have hspec := hmem.choose_spec
  apply le_antisymm
  · exact upCone_mono_repr D hspec.1 hf hspec.2.1 hf_inc fun x => by rw [← hspec.2.2 x, ← hu x]
  · exact upCone_mono_repr D hf hspec.1 hf_inc hspec.2.1 fun x => by rw [← hu x, ← hspec.2.2 x]

private lemma upCone_ne_negInf {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {u : X → TINT_DEF_00015_ExtReal} (hu : u ∈ TINT_DEF_00057_UpCone D) :
    (∀ x, u x ≠ .negInf) ∧ TINT_DEF_00057_upIntegral D u ≠ .negInf := by
  obtain ⟨f, hf, hf_inc, hrepr⟩ := hu
  constructor
  · intro x hneg
    have hle : TINT_DEF_00015_ExtReal.finite (f 0 x) ≤ u x := by
      rw [hrepr x]; exact le_extSup' ⟨0, rfl⟩
    rw [hneg] at hle; exact hle
  · intro hneg
    have hle : TINT_DEF_00015_ExtReal.finite (D.integral (f 0)) ≤ TINT_DEF_00057_upIntegral D u := by
      rw [upIntegral_eq_of_repr D hf hf_inc hrepr]; exact le_extSup' ⟨0, rfl⟩
    rw [hneg] at hle; exact hle

private lemma ofRealFun_mem_upCone {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {f : X → ℝ} (hf : f ∈ D.lattice.carrier) :
    ofRealFun f ∈ TINT_DEF_00057_UpCone D ∧
      TINT_DEF_00057_upIntegral D (ofRealFun f) = .finite (D.integral f) := by
  have hconst : ∀ x, ofRealFun f x =
      TINT_PRO_00023_extSup (Set.range fun _ : ℕ => TINT_DEF_00015_ExtReal.finite (f x)) := fun x =>
    le_antisymm (le_extSup' ⟨0, rfl⟩) (extSup_le' (by rintro _ ⟨_, rfl⟩; exact le_rfl))
  refine ⟨⟨fun _ => f, fun _ => hf, fun _ _ => le_rfl, hconst⟩, ?_⟩
  rw [upIntegral_eq_of_repr D (fun _ => hf) (fun _ _ => le_rfl) hconst]
  exact le_antisymm (extSup_le' (by rintro _ ⟨_, rfl⟩; exact le_rfl)) (le_extSup' ⟨0, rfl⟩)

/-- `TINT-PRO-00067` (Parte 1 — Cono superior `(ℰ_↑, I_↑)`): buena definición, extensión de `I`,
monotonía, cono convexo, estabilidad reticular e identidad modular. -/
theorem TINT_PRO_00067_upCone_props {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    (∀ {u : X → TINT_DEF_00015_ExtReal} {f : ℕ → X → ℝ},
      (∀ n, f n ∈ D.lattice.carrier) → (∀ n x, f n x ≤ f (n + 1) x) →
      (∀ x, u x = TINT_PRO_00023_extSup (Set.range fun n => .finite (f n x))) →
      TINT_DEF_00057_upIntegral D u =
        TINT_PRO_00023_extSup (Set.range fun n => .finite (D.integral (f n)))) ∧
    (∀ {f : X → ℝ}, f ∈ D.lattice.carrier →
      ofRealFun f ∈ TINT_DEF_00057_UpCone D ∧
      TINT_DEF_00057_upIntegral D (ofRealFun f) = .finite (D.integral f)) ∧
    (∀ {u w : X → TINT_DEF_00015_ExtReal},
      u ∈ TINT_DEF_00057_UpCone D → w ∈ TINT_DEF_00057_UpCone D →
      (∀ x, u x ≤ w x) → TINT_DEF_00057_upIntegral D u ≤ TINT_DEF_00057_upIntegral D w) ∧
    (∀ {u w : X → TINT_DEF_00015_ExtReal} {α : ℝ},
      u ∈ TINT_DEF_00057_UpCone D → w ∈ TINT_DEF_00057_UpCone D → 0 ≤ α →
      (fun x => extAddD (u x) (w x)) ∈ TINT_DEF_00057_UpCone D ∧
      TINT_DEF_00057_upIntegral D (fun x => extAddD (u x) (w x)) =
        extAddD (TINT_DEF_00057_upIntegral D u) (TINT_DEF_00057_upIntegral D w) ∧
      (fun x => extSmul α (u x)) ∈ TINT_DEF_00057_UpCone D ∧
      TINT_DEF_00057_upIntegral D (fun x => extSmul α (u x)) =
        extSmul α (TINT_DEF_00057_upIntegral D u)) ∧
    (∀ {u w : X → TINT_DEF_00015_ExtReal},
      u ∈ TINT_DEF_00057_UpCone D → w ∈ TINT_DEF_00057_UpCone D →
      (fun x => max (u x) (w x)) ∈ TINT_DEF_00057_UpCone D ∧
      (fun x => min (u x) (w x)) ∈ TINT_DEF_00057_UpCone D ∧
      extAddD (TINT_DEF_00057_upIntegral D (fun x => max (u x) (w x)))
              (TINT_DEF_00057_upIntegral D (fun x => min (u x) (w x))) =
        extAddD (TINT_DEF_00057_upIntegral D u) (TINT_DEF_00057_upIntegral D w)) := by
  refine ⟨fun hf hinc hu => upIntegral_eq_of_repr D hf hinc hu,
    fun hf => ofRealFun_mem_upCone D hf, ?_, ?_, ?_⟩
  · rintro u w ⟨f, hf, hf_inc, hfu⟩ ⟨g, hg, hg_inc, hgw⟩ hle
    rw [upIntegral_eq_of_repr D hf hf_inc hfu, upIntegral_eq_of_repr D hg hg_inc hgw]
    exact upCone_mono_repr D hf hg hf_inc hg_inc fun x => by rw [← hfu x, ← hgw x]; exact hle x
  · rintro u w α ⟨f, hf, hf_inc, hfu⟩ ⟨g, hg, hg_inc, hgw⟩ hα
    have hadd_repr : ∀ x, extAddD (u x) (w x) =
        TINT_PRO_00023_extSup (Set.range fun n => .finite (f n x + g n x)) := fun x => by
      rw [hfu x, hgw x]
      exact (extSup_range_finite_add (monotone_nat_of_le_succ fun n => hf_inc n x)
        (monotone_nat_of_le_succ fun n => hg_inc n x)).symm
    have hadd_mem : (fun x => extAddD (u x) (w x)) ∈ TINT_DEF_00057_UpCone D :=
      ⟨fun n x => f n x + g n x, fun n => D.lattice.add_mem (hf n) (hg n),
       fun n x => add_le_add (hf_inc n x) (hg_inc n x), hadd_repr⟩
    have hadd_val : TINT_DEF_00057_upIntegral D (fun x => extAddD (u x) (w x)) =
        extAddD (TINT_DEF_00057_upIntegral D u) (TINT_DEF_00057_upIntegral D w) := by
      rw [upIntegral_eq_of_repr D (fun n => D.lattice.add_mem (hf n) (hg n))
        (fun n x => add_le_add (hf_inc n x) (hg_inc n x)) hadd_repr,
        upIntegral_eq_of_repr D hf hf_inc hfu, upIntegral_eq_of_repr D hg hg_inc hgw]
      simp_rw [fun n => D.integral_add (hf n) (hg n)]
      exact extSup_range_finite_add
        (monotone_nat_of_le_succ fun n => D.integral_mono (hf n) (hf (n + 1)) (hf_inc n))
        (monotone_nat_of_le_succ fun n => D.integral_mono (hg n) (hg (n + 1)) (hg_inc n))
    have hsmul_repr : ∀ x, extSmul α (u x) =
        TINT_PRO_00023_extSup (Set.range fun n => .finite (α * f n x)) := fun x => by
      rw [hfu x]; exact (extSup_range_finite_smul hα).symm
    have hsmul_mem : (fun x => extSmul α (u x)) ∈ TINT_DEF_00057_UpCone D :=
      ⟨fun n x => α * f n x, fun n => D.lattice.smul_mem (hf n) α,
       fun n x => mul_le_mul_of_nonneg_left (hf_inc n x) hα, hsmul_repr⟩
    have hsmul_val : TINT_DEF_00057_upIntegral D (fun x => extSmul α (u x)) =
        extSmul α (TINT_DEF_00057_upIntegral D u) := by
      rw [upIntegral_eq_of_repr D (fun n => D.lattice.smul_mem (hf n) α)
        (fun n x => mul_le_mul_of_nonneg_left (hf_inc n x) hα) hsmul_repr,
        upIntegral_eq_of_repr D hf hf_inc hfu]
      simp_rw [fun n => D.integral_smul (hf n) α]
      exact extSup_range_finite_smul hα
    exact ⟨hadd_mem, hadd_val, hsmul_mem, hsmul_val⟩
  · rintro u w ⟨f, hf, hf_inc, hfu⟩ ⟨g, hg, hg_inc, hgw⟩
    have hmax_repr : ∀ x, max (u x) (w x) =
        TINT_PRO_00023_extSup (Set.range fun n => .finite (max (f n x) (g n x))) := fun x => by
      rw [hfu x, hgw x]
      exact (extSup_range_finite_max (monotone_nat_of_le_succ fun n => hf_inc n x)
        (monotone_nat_of_le_succ fun n => hg_inc n x)).symm
    have hmin_repr : ∀ x, min (u x) (w x) =
        TINT_PRO_00023_extSup (Set.range fun n => .finite (min (f n x) (g n x))) := fun x => by
      rw [hfu x, hgw x]
      exact (extSup_range_finite_min (monotone_nat_of_le_succ fun n => hf_inc n x)
        (monotone_nat_of_le_succ fun n => hg_inc n x)).symm
    have hmax_mem : (fun x => max (u x) (w x)) ∈ TINT_DEF_00057_UpCone D :=
      ⟨fun n x => max (f n x) (g n x), fun n => D.lattice.sup_mem (hf n) (hg n),
       fun n x => max_le_max (hf_inc n x) (hg_inc n x), hmax_repr⟩
    have hmin_mem : (fun x => min (u x) (w x)) ∈ TINT_DEF_00057_UpCone D :=
      ⟨fun n x => min (f n x) (g n x), fun n => D.lattice.inf_mem (hf n) (hg n),
       fun n x => min_le_min (hf_inc n x) (hg_inc n x), hmin_repr⟩
    refine ⟨hmax_mem, hmin_mem, ?_⟩
    have hmod : ∀ {f g : X → ℝ}, f ∈ D.lattice.carrier → g ∈ D.lattice.carrier →
        D.integral (fun x => max (f x) (g x)) + D.integral (fun x => min (f x) (g x)) =
          D.integral f + D.integral g :=
      (TINT_PRO_00066_mono_triangle_modular D.lattice D.integral D.d1_linear D.d2_pos).2.2
    rw [upIntegral_eq_of_repr D (fun n => D.lattice.sup_mem (hf n) (hg n))
      (fun n x => max_le_max (hf_inc n x) (hg_inc n x)) hmax_repr,
      upIntegral_eq_of_repr D (fun n => D.lattice.inf_mem (hf n) (hg n))
      (fun n x => min_le_min (hf_inc n x) (hg_inc n x)) hmin_repr,
      upIntegral_eq_of_repr D hf hf_inc hfu, upIntegral_eq_of_repr D hg hg_inc hgw]
    rw [← extSup_range_finite_add
      (monotone_nat_of_le_succ fun n => D.integral_mono (D.lattice.sup_mem (hf n) (hg n))
        (D.lattice.sup_mem (hf (n + 1)) (hg (n + 1))) (fun x => max_le_max (hf_inc n x) (hg_inc n x)))
      (monotone_nat_of_le_succ fun n => D.integral_mono (D.lattice.inf_mem (hf n) (hg n))
        (D.lattice.inf_mem (hf (n + 1)) (hg (n + 1))) (fun x => min_le_min (hf_inc n x) (hg_inc n x))),
      ← extSup_range_finite_add
      (monotone_nat_of_le_succ fun n => D.integral_mono (hf n) (hf (n + 1)) (hf_inc n))
      (monotone_nat_of_le_succ fun n => D.integral_mono (hg n) (hg (n + 1)) (hg_inc n))]
    congr 1; ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, by rw [← hmod (hf n) (hg n)]; exact hn⟩,
           fun ⟨n, hn⟩ => ⟨n, by rw [hmod (hf n) (hg n)]; exact hn⟩⟩

private lemma neg_max_eq_min_neg (a b : TINT_DEF_00015_ExtReal) : -(max a b) = min (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr h)]
  · rw [max_eq_left h, min_eq_left (TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr h)]

private lemma neg_min_eq_max_neg (a b : TINT_DEF_00015_ExtReal) : -(min a b) = max (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr h)]
  · rw [min_eq_right h, max_eq_right (TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr h)]

private lemma neg_extSmul_nn {α : ℝ} (hα : 0 ≤ α) (x : TINT_DEF_00015_ExtReal) :
    -(extSmul α x) = extSmul α (-x) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · unfold extSmul
    cases x with
    | finite r => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
    | posInf => rw [TINT_CNV_00002_zero_mul_posInf, TINT_DEF_00015_ExtReal.neg_posInf,
        TINT_CNV_00002_zero_mul_negInf]; simp
    | negInf => rw [TINT_CNV_00002_zero_mul_negInf, TINT_DEF_00015_ExtReal.neg_negInf,
        TINT_CNV_00002_zero_mul_posInf]; simp
  · cases x with
    | finite r =>
      rw [extSmul_finite]; show TINT_DEF_00015_ExtReal.finite (-(α * r)) = .finite (α * -r); ring_nf
    | posInf => rw [extSmul_posInf hpos, TINT_DEF_00015_ExtReal.neg_posInf, extSmul_negInf hpos]
    | negInf => rw [extSmul_negInf hpos, TINT_DEF_00015_ExtReal.neg_negInf, extSmul_posInf hpos]

/-- `TINT-PRO-00067` (Parte 2 — Cono inferior `(ℰ_↓, I_↓)`): propiedades duales por simetría. -/
theorem TINT_PRO_00067_downCone_props {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    (∀ {f : X → ℝ}, f ∈ D.lattice.carrier →
      ofRealFun f ∈ TINT_DEF_00057_DownCone D ∧
      TINT_DEF_00057_downIntegral D (ofRealFun f) = .finite (D.integral f)) ∧
    (∀ {v w : X → TINT_DEF_00015_ExtReal},
      v ∈ TINT_DEF_00057_DownCone D → w ∈ TINT_DEF_00057_DownCone D →
      (∀ x, v x ≤ w x) → TINT_DEF_00057_downIntegral D v ≤ TINT_DEF_00057_downIntegral D w) ∧
    (∀ {v w : X → TINT_DEF_00015_ExtReal} {α : ℝ},
      v ∈ TINT_DEF_00057_DownCone D → w ∈ TINT_DEF_00057_DownCone D → 0 ≤ α →
      (fun x => extAddD (v x) (w x)) ∈ TINT_DEF_00057_DownCone D ∧
      TINT_DEF_00057_downIntegral D (fun x => extAddD (v x) (w x)) =
        extAddD (TINT_DEF_00057_downIntegral D v) (TINT_DEF_00057_downIntegral D w) ∧
      (fun x => extSmul α (v x)) ∈ TINT_DEF_00057_DownCone D ∧
      TINT_DEF_00057_downIntegral D (fun x => extSmul α (v x)) =
        extSmul α (TINT_DEF_00057_downIntegral D v)) ∧
    (∀ {v w : X → TINT_DEF_00015_ExtReal},
      v ∈ TINT_DEF_00057_DownCone D → w ∈ TINT_DEF_00057_DownCone D →
      (fun x => max (v x) (w x)) ∈ TINT_DEF_00057_DownCone D ∧
      (fun x => min (v x) (w x)) ∈ TINT_DEF_00057_DownCone D ∧
      extAddD (TINT_DEF_00057_downIntegral D (fun x => max (v x) (w x)))
              (TINT_DEF_00057_downIntegral D (fun x => min (v x) (w x))) =
        extAddD (TINT_DEF_00057_downIntegral D v) (TINT_DEF_00057_downIntegral D w)) := by
  have hup := TINT_PRO_00067_upCone_props D
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    have hneg := hup.2.1 (D.lattice.neg_mem hf)
    have hEq : (fun x => -(ofRealFun f x)) = ofRealFun (fun x => -f x) := rfl
    refine ⟨by show (fun x => -(ofRealFun f x)) ∈ TINT_DEF_00057_UpCone D; rw [hEq]; exact hneg.1, ?_⟩
    unfold TINT_DEF_00057_downIntegral
    rw [hEq, hneg.2, D.integral_neg hf]; simp
  · intro v w hv hw hle
    unfold TINT_DEF_00057_downIntegral
    rw [TINT_DEF_00015_ExtReal.neg_le_neg_iff]
    exact hup.2.2.1 hw hv fun x => TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr (hle x)
  · intro v w α hv hw hα
    have hnv := upCone_ne_negInf D hv
    have hnw := upCone_ne_negInf D hw
    have hv_np : ∀ x, v x ≠ .posInf := fun x h => hnv.1 x (by rw [h]; rfl)
    have hw_np : ∀ x, w x ≠ .posInf := fun x h => hnw.1 x (by rw [h]; rfl)
    have hadd_eq : (fun x => -(extAddD (v x) (w x))) = fun x => extAddD (-v x) (-w x) :=
      funext fun x => neg_extAddD (addDefined_of_ne_posInf (hv_np x) (hw_np x))
    have h1 := hup.2.2.2.1 hv hw hα
    have hsmul_eq : (fun x => -(extSmul α (v x))) = fun x => extSmul α (-v x) :=
      funext fun x => neg_extSmul_nn hα (v x)
    refine ⟨by show (fun x => -(extAddD (v x) (w x))) ∈ TINT_DEF_00057_UpCone D; rw [hadd_eq]; exact h1.1, ?_,
      by show (fun x => -(extSmul α (v x))) ∈ TINT_DEF_00057_UpCone D; rw [hsmul_eq]; exact h1.2.2.1, ?_⟩
    · unfold TINT_DEF_00057_downIntegral
      rw [hadd_eq, h1.2.1, neg_extAddD (addDefined_of_ne_negInf hnv.2 hnw.2)]
    · unfold TINT_DEF_00057_downIntegral
      rw [hsmul_eq, h1.2.2.2, neg_extSmul_nn hα]
  · intro v w hv hw
    have h1 := hup.2.2.2.2 hv hw
    have hmax_eq : (fun x => -(max (v x) (w x))) = fun x => min (-v x) (-w x) :=
      funext fun x => neg_max_eq_min_neg (v x) (w x)
    have hmin_eq : (fun x => -(min (v x) (w x))) = fun x => max (-v x) (-w x) :=
      funext fun x => neg_min_eq_max_neg (v x) (w x)
    have hnv := upCone_ne_negInf D hv
    have hnw := upCone_ne_negInf D hw
    have hmax_ne := (upCone_ne_negInf D h1.1).2
    have hmin_ne := (upCone_ne_negInf D h1.2.1).2
    refine ⟨by show (fun x => -(max (v x) (w x))) ∈ TINT_DEF_00057_UpCone D; rw [hmax_eq]; exact h1.2.1,
      by show (fun x => -(min (v x) (w x))) ∈ TINT_DEF_00057_UpCone D; rw [hmin_eq]; exact h1.1, ?_⟩
    unfold TINT_DEF_00057_downIntegral
    rw [hmax_eq, hmin_eq,
      ← neg_extAddD (addDefined_of_ne_negInf hmin_ne hmax_ne),
      extAddD_comm, h1.2.2, neg_extAddD (addDefined_of_ne_negInf hnv.2 hnw.2)]

/-! ### `TINT-LEM-00021` (§15.3.3, `AC_omega`): Cerradura de `ℰ_↑` bajo límites crecientes -/

private lemma finset_sup_mem_lattice {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X)
    (f : ℕ → X → ℝ) (hf : ∀ k, f k ∈ E.carrier) :
    ∀ m : ℕ, (fun x => (Finset.range (m + 1)).sup' (by simp) (fun k => f k x)) ∈ E.carrier := by
  intro m
  induction m with
  | zero =>
    have heq : (fun x => (Finset.range 1).sup' (by simp) (fun k => f k x)) = f 0 := by
      funext x; simp
    rw [heq]; exact hf 0
  | succ m ih =>
    have heq : (fun x => (Finset.range (m + 2)).sup' (by simp) (fun k => f k x)) =
        fun x => max ((Finset.range (m + 1)).sup' (by simp) (fun k => f k x)) (f (m + 1) x) := by
      funext x
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun k hk => ?_
        have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · exact le_max_right _ _
        · exact le_trans (Finset.le_sup' (fun j => f j x) (Finset.mem_range.mpr hlt)) (le_max_left _ _)
      · refine max_le (Finset.sup'_le _ _ fun k hk => Finset.le_sup' (fun j => f j x)
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))))
          (Finset.le_sup' (fun j => f j x) (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1))))
    rw [heq]
    exact E.sup_mem ih (hf (m + 1))

/-- `TINT-LEM-00021` (`AC_omega`): Si `(u_k)_{k ≥ 0} ⊆ ℰ_↑` es no decreciente y `U = sup_k u_k`,
entonces `U ∈ ℰ_↑` y `I_↑(U) = sup_k I_↑(u_k)`. -/
theorem TINT_LEM_00021_upCone_monotone_closed {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (u : ℕ → X → TINT_DEF_00015_ExtReal)
    (hu : ∀ k, u k ∈ TINT_DEF_00057_UpCone D)
    (hinc : ∀ k x, u k x ≤ u (k + 1) x) :
    let U : X → TINT_DEF_00015_ExtReal := fun x => TINT_PRO_00023_extSup (Set.range fun k => u k x)
    U ∈ TINT_DEF_00057_UpCone D ∧
    TINT_DEF_00057_upIntegral D U =
      TINT_PRO_00023_extSup (Set.range fun k => TINT_DEF_00057_upIntegral D (u k)) := by
  intro U
  -- Elección numerable (AC_omega): para cada k elegimos una sucesión representante f_k ↑ u_k
  let f : ℕ → ℕ → X → ℝ := fun k => (hu k).choose
  have hf_spec : ∀ k, (∀ n, f k n ∈ D.lattice.carrier) ∧ (∀ n x, f k n x ≤ f k (n + 1) x) ∧
      ∀ x, u k x = TINT_PRO_00023_extSup (Set.range fun n => .finite (f k n x)) :=
    fun k => (hu k).choose_spec
  -- Máximo diagonal h_m(x) := max_{0 ≤ k ≤ m} f_k(m, x)
  let h : ℕ → X → ℝ := fun m x => (Finset.range (m + 1)).sup' (by simp) (fun k => f k m x)
  have hh_mem : ∀ m, h m ∈ D.lattice.carrier := fun m =>
    finset_sup_mem_lattice D.lattice (fun k => f k m) (fun k => (hf_spec k).1 m) m
  have hh_inc : ∀ m x, h m x ≤ h (m + 1) x := fun m x => by
    refine Finset.sup'_le _ _ fun k hk => ?_
    have hk' : k ∈ Finset.range (m + 2) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
    exact le_trans ((hf_spec k).2.1 m x) (Finset.le_sup' (fun j => f j (m + 1) x) hk')
  have hh_le_u : ∀ m x, TINT_DEF_00015_ExtReal.finite (h m x) ≤ u m x := fun m x => by
    have hsup : h m x ≤ (Finset.range (m + 1)).sup' (by simp) (fun k => f k m x) := le_rfl
    have hall : ∀ k ∈ Finset.range (m + 1), TINT_DEF_00015_ExtReal.finite (f k m x) ≤ u m x := fun k hk => by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : TINT_DEF_00015_ExtReal.finite (f k m x) ≤ u k x := by
        rw [(hf_spec k).2.2 x]; exact le_extSup' ⟨m, rfl⟩
      have h2 : u k x ≤ u m x := (monotone_nat_of_le_succ fun j => hinc j x) hkm
      exact le_trans h1 h2
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup' (by simp : (Finset.range (m + 1)).Nonempty)
      (fun k => f k m x)
    change TINT_DEF_00015_ExtReal.finite ((Finset.range (m + 1)).sup' (by simp) (fun k => f k m x)) ≤ u m x
    rw [hmax]
    exact hall k₀ hk₀
  have hU_repr : ∀ x, U x = TINT_PRO_00023_extSup (Set.range fun m => .finite (h m x)) := by
    intro x
    apply le_antisymm
    · refine extSup_le' ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [(hf_spec k).2.2 x]
      refine extSup_le' ?_
      rintro _ ⟨n, rfl⟩
      let m := max k n
      have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
      have h1 : f k n x ≤ f k m x := (monotone_nat_of_le_succ fun j => (hf_spec k).2.1 j x) (le_max_right _ _)
      have h2 : f k m x ≤ h m x := Finset.le_sup' (fun j => f j m x) hk_mem
      exact le_trans (show TINT_DEF_00015_ExtReal.finite (f k n x) ≤ .finite (h m x) from
          show f k n x ≤ h m x from le_trans h1 h2)
        (le_extSup' ⟨m, rfl⟩)
    · refine extSup_le' ?_
      rintro _ ⟨m, rfl⟩
      exact le_trans (hh_le_u m x) (le_extSup' ⟨m, rfl⟩)
  have hU_mem : U ∈ TINT_DEF_00057_UpCone D := ⟨h, hh_mem, hh_inc, hU_repr⟩
  refine ⟨hU_mem, ?_⟩
  have hup := TINT_PRO_00067_upCone_props D
  apply le_antisymm
  · rw [upIntegral_eq_of_repr D hh_mem hh_inc hU_repr]
    refine extSup_le' ?_
    rintro _ ⟨m, rfl⟩
    have h1 : TINT_DEF_00057_upIntegral D (ofRealFun (h m)) ≤ TINT_DEF_00057_upIntegral D (u m) :=
      hup.2.2.1 (hup.2.1 (hh_mem m)).1 (hu m) (hh_le_u m)
    rw [(hup.2.1 (hh_mem m)).2] at h1
    exact le_trans h1 (le_extSup' ⟨m, rfl⟩)
  · refine extSup_le' ?_
    rintro _ ⟨k, rfl⟩
    exact hup.2.2.1 (hu k) hU_mem fun x => le_extSup' ⟨k, rfl⟩

/-! ### `TINT-DEF-00058` (§15.3.4, `none`): Integrales superior/inferior, `ℒ¹(I)` y nulos -/

/-- `TINT-DEF-00058` (Parte 1): Integral superior de Daniell `Ī(f) ∈ ℝ̄`. -/
noncomputable def TINT_DEF_00058_upperIntegral {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (f : X → TINT_DEF_00015_ExtReal) : TINT_DEF_00015_ExtReal :=
  TINT_PRO_00023_extInf
    { r | ∃ u ∈ TINT_DEF_00057_UpCone D, (∀ x, f x ≤ u x) ∧ r = TINT_DEF_00057_upIntegral D u }

/-- `TINT-DEF-00058` (Parte 1): Integral inferior de Daniell `I̲(f) := -Ī(-f) ∈ ℝ̄`. -/
noncomputable def TINT_DEF_00058_lowerIntegral {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (f : X → TINT_DEF_00015_ExtReal) : TINT_DEF_00015_ExtReal :=
  -(TINT_DEF_00058_upperIntegral D (fun x => -f x))

/-- `TINT-DEF-00058` (Parte 2): Espacio `ℒ¹(I)` de funciones Daniell-integrables. -/
def TINT_DEF_00058_DaniellL1 {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    Set (X → TINT_DEF_00015_ExtReal) :=
  { f | ∃ L : ℝ,
      TINT_DEF_00058_lowerIntegral D f = .finite L ∧
      TINT_DEF_00058_upperIntegral D f = .finite L }

/-- `TINT-DEF-00058` (Parte 2): Valor real de la integral extendida `Î(f) ∈ ℝ`. -/
noncomputable def TINT_DEF_00058_daniellIntegral {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (f : X → TINT_DEF_00015_ExtReal) : ℝ :=
  extToReal (TINT_DEF_00058_upperIntegral D f)

/-- `TINT-DEF-00058` (Parte 3): Conjunto `I`-nulo (`Ī(1_N) = 0`). -/
def TINT_DEF_00058_IsDaniellNull {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (N : Set X) : Prop :=
  TINT_DEF_00058_upperIntegral D (extIndicator N) = .finite 0

/-- `TINT-DEF-00058` (Parte 3): Propiedad válida `I`-c.t.p. (fuera de un conjunto `I`-nulo). -/
def TINT_DEF_00058_DaniellAE {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (P : X → Prop) : Prop :=
  TINT_DEF_00058_IsDaniellNull D { x | ¬ P x }

lemma lowerIntegral_eq_extSup_downCone {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (f : X → TINT_DEF_00015_ExtReal) :
    TINT_DEF_00058_lowerIntegral D f =
      TINT_PRO_00023_extSup
        { r | ∃ v ∈ TINT_DEF_00057_DownCone D, (∀ x, v x ≤ f x) ∧ r = TINT_DEF_00057_downIntegral D v } := by
  unfold TINT_DEF_00058_lowerIntegral TINT_DEF_00058_upperIntegral TINT_PRO_00023_extInf
  rw [TINT_DEF_00015_ExtReal.neg_neg]
  congr 1; ext r; simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, hu, hle, hneg⟩
    refine ⟨fun x => -u x, ?_, fun x => ?_, ?_⟩
    · change (fun x => -(-u x)) ∈ TINT_DEF_00057_UpCone D
      simp_rw [TINT_DEF_00015_ExtReal.neg_neg]; exact hu
    · rw [← TINT_DEF_00015_ExtReal.neg_le_neg_iff, TINT_DEF_00015_ExtReal.neg_neg]; exact hle x
    · unfold TINT_DEF_00057_downIntegral
      simp_rw [TINT_DEF_00015_ExtReal.neg_neg]
      rw [← hneg, TINT_DEF_00015_ExtReal.neg_neg]
  · rintro ⟨v, hv, hle, rfl⟩
    refine ⟨fun x => -v x, hv, fun x => TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr (hle x), ?_⟩
    unfold TINT_DEF_00057_downIntegral
    rw [TINT_DEF_00015_ExtReal.neg_neg]

lemma upperIntegral_eq_daniellIntegral {X : Type*} {D : TINT_DEF_00056_DaniellSystem X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : f ∈ TINT_DEF_00058_DaniellL1 D) :
    TINT_DEF_00058_upperIntegral D f = .finite (TINT_DEF_00058_daniellIntegral D f) ∧
    TINT_DEF_00058_lowerIntegral D f = .finite (TINT_DEF_00058_daniellIntegral D f) := by
  obtain ⟨L, hlo, hup⟩ := hf
  have hval : TINT_DEF_00058_daniellIntegral D f = L := by
    unfold TINT_DEF_00058_daniellIntegral; rw [hup]; rfl
  rw [hval]; exact ⟨hup, hlo⟩

/-! ### `TINT-PRO-00068` (§15.3.5, `AC_omega`): Propiedades de `Ī`, `I̲`, nulos y finitud c.t.p. -/

/-- Suma parcial finita en `ℝ̄` usando `extAddD`. -/
def partialSumExt (a : ℕ → TINT_DEF_00015_ExtReal) : ℕ → TINT_DEF_00015_ExtReal
  | 0 => .finite 0
  | m + 1 => extAddD (partialSumExt a m) (a m)

/-- Suma numerable en `[0, +∞]` incrustada en `ℝ̄`, definida como supremo de sumas parciales finitas. -/
noncomputable def extSeriesNN {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal) (x : X) :
    TINT_DEF_00015_ExtReal :=
  TINT_PRO_00023_extSup (Set.range fun m : ℕ => partialSumExt (fun k => f k x) m)

private lemma partialSum_extAddD_mono {a : ℕ → TINT_DEF_00015_ExtReal}
    (ha : ∀ k, TINT_DEF_00015_ExtReal.finite 0 ≤ a k) :
    Monotone (partialSumExt a) := by
  refine monotone_nat_of_le_succ fun m => ?_
  have hnn : ∀ n, TINT_DEF_00015_ExtReal.finite 0 ≤ partialSumExt a n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      have hne1 : partialSumExt a k ≠ .negInf := fun h => by rw [h] at ih; exact ih
      have hne2 : a k ≠ .negInf := fun h => by have := ha k; rw [h] at this; exact this
      simpa [partialSumExt, extAddD_zero_left] using
        extAddD_mono ih (ha k) trivial (addDefined_of_ne_negInf hne1 hne2)
  have hne1 : partialSumExt a m ≠ .negInf := fun h => by have := hnn m; rw [h] at this; exact this
  have hne2 : a m ≠ .negInf := fun h => by have := ha m; rw [h] at this; exact this
  simpa [partialSumExt, extAddD_zero_right] using
    extAddD_mono (le_refl _) (ha m) (addDefined_of_ne_negInf hne1 (by simp))
      (addDefined_of_ne_negInf hne1 hne2)

/-- `TINT-PRO-00068` (`AC_omega`): Propiedades de `Ī` e `I̲`, subaditividad finita y numerable,
estabilidad de conjuntos `I`-nulos y finitud `I`-c.t.p. cuando `Ī(|f|) < +∞`. -/
theorem TINT_PRO_00068_upper_lower_and_null_props {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) :
    -- (1) Acuerdo con I_↑ y separación I̲ ≤ Ī
    (∀ {u : X → TINT_DEF_00015_ExtReal}, u ∈ TINT_DEF_00057_UpCone D →
      TINT_DEF_00058_upperIntegral D u = TINT_DEF_00057_upIntegral D u ∧
      (TINT_DEF_00057_upIntegral D u < .posInf →
        u ∈ TINT_DEF_00058_DaniellL1 D ∧
        TINT_DEF_00058_upperIntegral D u = TINT_DEF_00057_upIntegral D u)) ∧
    (∀ f : X → TINT_DEF_00015_ExtReal,
      TINT_DEF_00058_lowerIntegral D f ≤ TINT_DEF_00058_upperIntegral D f) ∧
    -- (2) Monotonía y homogeneidad positiva
    (∀ {f g : X → TINT_DEF_00015_ExtReal}, (∀ x, f x ≤ g x) →
      TINT_DEF_00058_upperIntegral D f ≤ TINT_DEF_00058_upperIntegral D g ∧
      TINT_DEF_00058_lowerIntegral D f ≤ TINT_DEF_00058_lowerIntegral D g) ∧
    (∀ (f : X → TINT_DEF_00015_ExtReal) {α : ℝ}, 0 ≤ α →
      TINT_DEF_00058_upperIntegral D (fun x => extSmul α (f x)) =
        extSmul α (TINT_DEF_00058_upperIntegral D f) ∧
      TINT_DEF_00058_lowerIntegral D (fun x => extSmul α (f x)) =
        extSmul α (TINT_DEF_00058_lowerIntegral D f)) ∧
    -- (3a) Subaditividad finita bajo buena definición
    (∀ {f g : X → TINT_DEF_00015_ExtReal},
      (∀ x, TINT_DEF_00015_AddDefined (f x) (g x)) →
      TINT_DEF_00015_AddDefined (TINT_DEF_00058_upperIntegral D f) (TINT_DEF_00058_upperIntegral D g) →
      TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤
        extAddD (TINT_DEF_00058_upperIntegral D f) (TINT_DEF_00058_upperIntegral D g)) ∧
    -- (3b) Subaditividad numerable para f_k ≥ 0
    (∀ (f : ℕ → X → TINT_DEF_00015_ExtReal),
      (∀ k x, TINT_DEF_00015_ExtReal.finite 0 ≤ f k x) →
      TINT_DEF_00058_upperIntegral D (extSeriesNN f) ≤
        TINT_PRO_00023_extSup (Set.range fun m : ℕ =>
          partialSumExt (fun k => TINT_DEF_00058_upperIntegral D (f k)) m)) ∧
    -- (4a) Conjuntos I-nulos: ∅, herencia y uniones numerables
    (TINT_DEF_00058_IsDaniellNull D ∅ ∧
      (∀ {A N : Set X}, A ⊆ N → TINT_DEF_00058_IsDaniellNull D N → TINT_DEF_00058_IsDaniellNull D A) ∧
      (∀ N : ℕ → Set X, (∀ k, TINT_DEF_00058_IsDaniellNull D (N k)) →
        TINT_DEF_00058_IsDaniellNull D (⋃ k, N k))) ∧
    -- (4b) f ≥ 0: Ī(f) = 0 ↔ f = 0 I-c.t.p.
    (∀ {f : X → TINT_DEF_00015_ExtReal}, (∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ f x) →
      (TINT_DEF_00058_upperIntegral D f = .finite 0 ↔
        TINT_DEF_00058_DaniellAE D (fun x => f x = .finite 0))) ∧
    -- (4c) Ī(|f|) < +∞ → f finita I-c.t.p.
    (∀ {f : X → TINT_DEF_00015_ExtReal},
      TINT_DEF_00058_upperIntegral D (fun x => (extAbs (f x)).toExtReal) < .posInf →
      TINT_DEF_00058_DaniellAE D (fun x => ∃ r : ℝ, f x = .finite r)) := by
  have hup := TINT_PRO_00067_upCone_props D
  have hdn := TINT_PRO_00067_downCone_props D
  have hsep : ∀ f : X → TINT_DEF_00015_ExtReal,
      TINT_DEF_00058_lowerIntegral D f ≤ TINT_DEF_00058_upperIntegral D f := by
    intro f
    rw [lowerIntegral_eq_extSup_downCone D f]
    refine extSup_le' ?_
    rintro _ ⟨v, hv, hvf, rfl⟩
    refine le_extInf' ?_
    rintro _ ⟨u, hu, hfu, rfl⟩
    have h0_mem := (hup.2.1 D.lattice.zero_mem).1
    have h0_val : TINT_DEF_00057_upIntegral D (ofRealFun (fun _ => 0)) = .finite 0 := by
      rw [(hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
    have hnv := upCone_ne_negInf D hv
    have hnu := upCone_ne_negInf D hu
    have hadd_pos : ∀ x, ofRealFun (fun _ => (0 : ℝ)) x ≤ extAddD (u x) (-v x) := fun x => by
      have hvu : v x ≤ u x := le_trans (hvf x) (hfu x)
      cases hvx : v x with
      | posInf => exact False.elim (hnv.1 x (by rw [hvx]; rfl))
      | negInf =>
        cases hux : u x with
        | negInf => exact False.elim (hnu.1 x hux)
        | finite _ | posInf => simp [ofRealFun, extAddD]
      | finite rv =>
        cases hux : u x with
        | negInf => exact False.elim (hnu.1 x hux)
        | posInf => simp [ofRealFun, extAddD]
        | finite ru =>
          rw [hvx, hux] at hvu
          have h1 : rv ≤ ru := hvu
          show (0 : ℝ) ≤ ru + (-rv); linarith
    have hle0 := hup.2.2.1 h0_mem (hup.2.2.2.1 hu hv le_rfl).1 hadd_pos
    rw [h0_val, (hup.2.2.2.1 hu hv le_rfl).2.1] at hle0
    unfold TINT_DEF_00057_downIntegral
    cases hIu : TINT_DEF_00057_upIntegral D u with
    | negInf => exact False.elim (hnu.2 hIu)
    | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
    | finite ru =>
      cases hIv : TINT_DEF_00057_upIntegral D (fun x => -v x) with
      | negInf => exact False.elim (hnv.2 hIv)
      | posInf => exact TINT_DEF_00015_ExtReal.negInf_le _
      | finite rv =>
        rw [hIu, hIv] at hle0
        have h1 : (0 : ℝ) ≤ ru + rv := hle0
        show -rv ≤ ru; linarith
  have hagree : ∀ {u : X → TINT_DEF_00015_ExtReal}, u ∈ TINT_DEF_00057_UpCone D →
      TINT_DEF_00058_upperIntegral D u = TINT_DEF_00057_upIntegral D u ∧
      (TINT_DEF_00057_upIntegral D u < .posInf →
        u ∈ TINT_DEF_00058_DaniellL1 D ∧
        TINT_DEF_00058_upperIntegral D u = TINT_DEF_00057_upIntegral D u) := by
    intro u hu
    have heq : TINT_DEF_00058_upperIntegral D u = TINT_DEF_00057_upIntegral D u :=
      le_antisymm (extInf_le' ⟨u, hu, fun _ => le_rfl, rfl⟩)
        (le_extInf' (by rintro _ ⟨w, hw, huw, rfl⟩; exact hup.2.2.1 hu hw huw))
    refine ⟨heq, fun hfin => ?_⟩
    have hu_ne := (upCone_ne_negInf D hu).2
    obtain ⟨f, hf, hf_inc, hrepr⟩ := hu
    have hlo_ge : TINT_DEF_00057_upIntegral D u ≤ TINT_DEF_00058_lowerIntegral D u := by
      rw [upIntegral_eq_of_repr D hf hf_inc hrepr, lowerIntegral_eq_extSup_downCone D u]
      refine extSup_le' ?_
      rintro _ ⟨n, rfl⟩
      dsimp only
      have hfn_dn := hdn.1 (hf n)
      rw [← hfn_dn.2]
      exact le_extSup' ⟨ofRealFun (f n), hfn_dn.1, fun x => by rw [hrepr x]; exact le_extSup' ⟨n, rfl⟩, rfl⟩
    have hlo_eq : TINT_DEF_00058_lowerIntegral D u = TINT_DEF_00057_upIntegral D u :=
      le_antisymm (heq ▸ hsep u) hlo_ge
    cases hIu : TINT_DEF_00057_upIntegral D u with
    | negInf => exact False.elim (hu_ne hIu)
    | posInf => rw [hIu] at hfin; exact False.elim (lt_irrefl _ hfin)
    | finite L => exact ⟨⟨L, by rw [hlo_eq, hIu], by rw [heq, hIu]⟩, by rw [heq, hIu]⟩
  have hmono : ∀ {f g : X → TINT_DEF_00015_ExtReal}, (∀ x, f x ≤ g x) →
      TINT_DEF_00058_upperIntegral D f ≤ TINT_DEF_00058_upperIntegral D g ∧
      TINT_DEF_00058_lowerIntegral D f ≤ TINT_DEF_00058_lowerIntegral D g := by
    intro f g hfg
    have hU : TINT_DEF_00058_upperIntegral D f ≤ TINT_DEF_00058_upperIntegral D g :=
      extInf_mono' fun r ⟨u, hu, hgu, hr⟩ => ⟨u, hu, fun x => le_trans (hfg x) (hgu x), hr⟩
    refine ⟨hU, ?_⟩
    unfold TINT_DEF_00058_lowerIntegral
    rw [TINT_DEF_00015_ExtReal.neg_le_neg_iff]
    exact extInf_mono' fun r ⟨u, hu, hfu, hr⟩ =>
      ⟨u, hu, fun x => le_trans (TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr (hfg x)) (hfu x), hr⟩
  have hhomog : ∀ (f : X → TINT_DEF_00015_ExtReal) {α : ℝ}, 0 ≤ α →
      TINT_DEF_00058_upperIntegral D (fun x => extSmul α (f x)) =
        extSmul α (TINT_DEF_00058_upperIntegral D f) ∧
      TINT_DEF_00058_lowerIntegral D (fun x => extSmul α (f x)) =
        extSmul α (TINT_DEF_00058_lowerIntegral D f) := by
    have hU : ∀ (f : X → TINT_DEF_00015_ExtReal) {α : ℝ}, 0 ≤ α →
        TINT_DEF_00058_upperIntegral D (fun x => extSmul α (f x)) =
          extSmul α (TINT_DEF_00058_upperIntegral D f) := by
      intro f α hα
      rcases eq_or_lt_of_le hα with rfl | hpos
      · have hzero : (fun x => extSmul 0 (f x)) = ofRealFun (fun _ => 0) := by
          funext x; unfold extSmul ofRealFun
          cases f x with
          | negInf => exact TINT_CNV_00002_zero_mul_negInf
          | posInf => exact TINT_CNV_00002_zero_mul_posInf
          | finite r => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
        rw [hzero, (hagree (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
        unfold extSmul
        cases TINT_DEF_00058_upperIntegral D f with
        | negInf => exact TINT_CNV_00002_zero_mul_negInf.symm
        | posInf => exact TINT_CNV_00002_zero_mul_posInf.symm
        | finite r => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
      · have hsmul_mono : ∀ {c : ℝ}, 0 < c → ∀ {a b : TINT_DEF_00015_ExtReal},
            a ≤ b → extSmul c a ≤ extSmul c b := fun {c} hc {a b} hab => by
          cases a with
          | negInf => rw [extSmul_negInf hc]; exact TINT_DEF_00015_ExtReal.negInf_le _
          | posInf =>
            cases b with
            | posInf => rw [extSmul_posInf hc]
            | negInf | finite _ => exact False.elim hab
          | finite ra =>
            cases b with
            | negInf => exact False.elim hab
            | posInf => rw [extSmul_posInf hc]; exact TINT_DEF_00015_ExtReal.le_posInf _
            | finite rb =>
              rw [extSmul_finite, extSmul_finite]
              exact show c * ra ≤ c * rb from mul_le_mul_of_nonneg_left (show ra ≤ rb from hab) (le_of_lt hc)
        have hsmul_inv : ∀ {c : ℝ}, 0 < c → ∀ a : TINT_DEF_00015_ExtReal,
            extSmul c (extSmul c⁻¹ a) = a := fun {c} hc a => by
          have hc' : 0 < c⁻¹ := inv_pos.mpr hc
          cases a with
          | negInf => rw [extSmul_negInf hc', extSmul_negInf hc]
          | posInf => rw [extSmul_posInf hc', extSmul_posInf hc]
          | finite r =>
            rw [extSmul_finite, extSmul_finite]
            congr 1; rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul]
        have hle1 : ∀ {c : ℝ} (hc : 0 < c) (g : X → TINT_DEF_00015_ExtReal),
            TINT_DEF_00058_upperIntegral D (fun x => extSmul c (g x)) ≤
              extSmul c (TINT_DEF_00058_upperIntegral D g) := by
          intro c hc g
          cases hIg : TINT_DEF_00058_upperIntegral D g with
          | posInf =>
            rw [extSmul_posInf hc]; exact TINT_DEF_00015_ExtReal.le_posInf _
          | negInf =>
            rw [extSmul_negInf hc]
            by_contra hlt
            have hlt' : TINT_DEF_00015_ExtReal.negInf < TINT_DEF_00058_upperIntegral D (fun x => extSmul c (g x)) :=
              not_le.mp hlt
            cases hIcg : TINT_DEF_00058_upperIntegral D (fun x => extSmul c (g x)) with
            | negInf => rw [hIcg] at hlt'; exact lt_irrefl _ hlt'
            | posInf =>
              obtain ⟨_, ⟨u, hu, hgu, rfl⟩, hult⟩ := exists_lt_of_extInf_lt'
                (show TINT_DEF_00058_upperIntegral D g < .finite 0 by rw [hIg]; trivial)
              have h1 := extInf_le' (A := { r | ∃ w ∈ TINT_DEF_00057_UpCone D, (∀ x, extSmul c (g x) ≤ w x) ∧ r = TINT_DEF_00057_upIntegral D w })
                ⟨fun x => extSmul c (u x), (hup.2.2.2.1 hu hu (le_of_lt hc)).2.2.1,
                 fun x => hsmul_mono hc (hgu x), rfl⟩
              rw [(hup.2.2.2.1 hu hu (le_of_lt hc)).2.2.2] at h1
              have hfin : extSmul c (TINT_DEF_00057_upIntegral D u) < .posInf := by
                cases hIu : TINT_DEF_00057_upIntegral D u with
                | posInf => rw [hIu] at hult; exact False.elim hult
                | negInf => exact False.elim ((upCone_ne_negInf D hu).2 hIu)
                | finite r => unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial; trivial
              have hle_pos : TINT_DEF_00058_upperIntegral D (fun x => extSmul c (g x)) ≤
                  extSmul c (TINT_DEF_00057_upIntegral D u) := h1
              rw [hIcg] at hle_pos
              exact not_lt_of_ge hle_pos hfin
            | finite M =>
              obtain ⟨_, ⟨u, hu, hgu, rfl⟩, hult⟩ := exists_lt_of_extInf_lt'
                (show TINT_DEF_00058_upperIntegral D g < .finite ((M - 1) / c) by rw [hIg]; trivial)
              have h1 : TINT_DEF_00058_upperIntegral D (fun x => extSmul c (g x)) ≤
                  extSmul c (TINT_DEF_00057_upIntegral D u) := by
                rw [← (hup.2.2.2.1 hu hu (le_of_lt hc)).2.2.2]
                exact extInf_le' ⟨fun x => extSmul c (u x), (hup.2.2.2.1 hu hu (le_of_lt hc)).2.2.1,
                  fun x => hsmul_mono hc (hgu x), rfl⟩
              rw [hIcg] at h1
              cases hIu : TINT_DEF_00057_upIntegral D u with
              | posInf => rw [hIu] at hult; exact False.elim hult
              | negInf => exact False.elim ((upCone_ne_negInf D hu).2 hIu)
              | finite ru =>
                rw [hIu] at hult h1
                have hlt_r : ru < (M - 1) / c := hult
                have hle_r : M ≤ c * ru := h1
                have h2 := (lt_div_iff₀' hc).mp hlt_r
                linarith
          | finite r =>
            have hr_eq : extSmul c (.finite r) = .finite (c * r) := rfl
            rw [hr_eq]
            cases hIcg : TINT_DEF_00058_upperIntegral D (fun x => extSmul c (g x)) with
            | negInf => exact TINT_DEF_00015_ExtReal.negInf_le _
            | posInf =>
              exfalso
              obtain ⟨_, ⟨u, hu, hgu, rfl⟩, hult⟩ := exists_lt_of_extInf_lt'
                (show TINT_DEF_00058_upperIntegral D g < .finite (r + 1) by rw [hIg]; show r < r + 1; linarith)
              have h1 : TINT_DEF_00058_upperIntegral D (fun x => extSmul c (g x)) ≤
                  extSmul c (TINT_DEF_00057_upIntegral D u) := by
                rw [← (hup.2.2.2.1 hu hu (le_of_lt hc)).2.2.2]
                exact extInf_le' ⟨fun x => extSmul c (u x), (hup.2.2.2.1 hu hu (le_of_lt hc)).2.2.1,
                  fun x => hsmul_mono hc (hgu x), rfl⟩
              rw [hIcg] at h1
              cases hIu : TINT_DEF_00057_upIntegral D u with
              | posInf => rw [hIu] at hult; exact False.elim hult
              | negInf => exact False.elim ((upCone_ne_negInf D hu).2 hIu)
              | finite ru => rw [hIu] at h1; exact h1
            | finite M =>
              show M ≤ c * r
              by_contra hlt; push Not at hlt
              let ε := (M - c * r) / (2 * c)
              have hε : 0 < ε := div_pos (by linarith) (by positivity)
              obtain ⟨_, ⟨u, hu, hgu, rfl⟩, hult⟩ := exists_lt_of_extInf_lt'
                (show TINT_DEF_00058_upperIntegral D g < .finite (r + ε) by rw [hIg]; show r < r + ε; linarith)
              have h1 : TINT_DEF_00058_upperIntegral D (fun x => extSmul c (g x)) ≤
                  extSmul c (TINT_DEF_00057_upIntegral D u) := by
                rw [← (hup.2.2.2.1 hu hu (le_of_lt hc)).2.2.2]
                exact extInf_le' ⟨fun x => extSmul c (u x), (hup.2.2.2.1 hu hu (le_of_lt hc)).2.2.1,
                  fun x => hsmul_mono hc (hgu x), rfl⟩
              rw [hIcg] at h1
              cases hIu : TINT_DEF_00057_upIntegral D u with
              | posInf => rw [hIu] at hult; exact False.elim hult
              | negInf => exact False.elim ((upCone_ne_negInf D hu).2 hIu)
              | finite ru =>
                rw [hIu] at hult h1
                have hlt_r : ru < r + ε := hult
                have hle_r : M ≤ c * ru := h1
                have hcr : c * (r + ε) = c * r + (M - c * r) / 2 := by dsimp [ε]; field_simp
                have h2 : c * ru < c * (r + ε) := mul_lt_mul_of_pos_left hlt_r hc
                linarith
        apply le_antisymm (hle1 hpos f)
        have hback := hle1 (inv_pos.mpr hpos) (fun x => extSmul α (f x))
        have hrew : (fun x => extSmul α⁻¹ (extSmul α (f x))) = f := funext fun x => by
          have := hsmul_inv (inv_pos.mpr hpos) (f x); simpa [inv_inv] using this
        rw [hrew] at hback
        have h2 := hsmul_mono hpos hback
        rwa [hsmul_inv hpos] at h2
    intro f α hα
    refine ⟨hU f hα, ?_⟩
    unfold TINT_DEF_00058_lowerIntegral
    have hneg_eq : (fun x => -(extSmul α (f x))) = fun x => extSmul α (-f x) :=
      funext fun x => neg_extSmul_nn hα (f x)
    rw [hneg_eq, hU (fun x => -f x) hα, neg_extSmul_nn hα]
  have hsubadd_fin : ∀ {f g : X → TINT_DEF_00015_ExtReal},
      (∀ x, TINT_DEF_00015_AddDefined (f x) (g x)) →
      TINT_DEF_00015_AddDefined (TINT_DEF_00058_upperIntegral D f) (TINT_DEF_00058_upperIntegral D g) →
      TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤
        extAddD (TINT_DEF_00058_upperIntegral D f) (TINT_DEF_00058_upperIntegral D g) := by
    intro f g hfg hdef
    cases hIf : TINT_DEF_00058_upperIntegral D f with
    | posInf =>
      cases hIg : TINT_DEF_00058_upperIntegral D g with
      | negInf => rw [hIf, hIg] at hdef; exact False.elim hdef
      | finite _ | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
    | negInf =>
      have hneg_case : ∀ B : ℝ, TINT_DEF_00058_upperIntegral D g < .finite B →
          TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤ .negInf := by
        intro B hB
        cases hIs : TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) with
        | negInf => exact le_refl _
        | posInf =>
          exfalso
          obtain ⟨_, ⟨w, hw, hgw, rfl⟩, hwB⟩ := exists_lt_of_extInf_lt' hB
          obtain ⟨_, ⟨u, hu, hfu, rfl⟩, huA⟩ := exists_lt_of_extInf_lt'
            (show TINT_DEF_00058_upperIntegral D f < .finite 0 by rw [hIf]; trivial)
          have hadd_le : ∀ x, extAddD (f x) (g x) ≤ extAddD (u x) (w x) := fun x =>
            extAddD_mono (hfu x) (hgw x) (hfg x)
              (addDefined_of_ne_negInf ((upCone_ne_negInf D hu).1 x) ((upCone_ne_negInf D hw).1 x))
          have hle := extInf_le' (A := { r | ∃ z ∈ TINT_DEF_00057_UpCone D,
              (∀ x, extAddD (f x) (g x) ≤ z x) ∧ r = TINT_DEF_00057_upIntegral D z })
            ⟨fun x => extAddD (u x) (w x), (hup.2.2.2.1 hu hw le_rfl).1, hadd_le, rfl⟩
          rw [(hup.2.2.2.1 hu hw le_rfl).2.1] at hle
          cases hIu : TINT_DEF_00057_upIntegral D u with
          | posInf => rw [hIu] at huA; exact huA
          | negInf => exact (upCone_ne_negInf D hu).2 hIu
          | finite ru =>
            cases hIw : TINT_DEF_00057_upIntegral D w with
            | posInf => rw [hIw] at hwB; exact hwB
            | negInf => exact (upCone_ne_negInf D hw).2 hIw
            | finite rw' =>
              rw [hIu, hIw] at hle
              change TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤ .finite (ru + rw') at hle
              rw [hIs] at hle; exact hle
        | finite m =>
          exfalso
          obtain ⟨_, ⟨w, hw, hgw, rfl⟩, hwB⟩ := exists_lt_of_extInf_lt' hB
          obtain ⟨_, ⟨u, hu, hfu, rfl⟩, huA⟩ := exists_lt_of_extInf_lt'
            (show TINT_DEF_00058_upperIntegral D f < .finite (m - B - 1) by rw [hIf]; trivial)
          have hadd_le : ∀ x, extAddD (f x) (g x) ≤ extAddD (u x) (w x) := fun x =>
            extAddD_mono (hfu x) (hgw x) (hfg x)
              (addDefined_of_ne_negInf ((upCone_ne_negInf D hu).1 x) ((upCone_ne_negInf D hw).1 x))
          have hle := extInf_le' (A := { r | ∃ z ∈ TINT_DEF_00057_UpCone D,
              (∀ x, extAddD (f x) (g x) ≤ z x) ∧ r = TINT_DEF_00057_upIntegral D z })
            ⟨fun x => extAddD (u x) (w x), (hup.2.2.2.1 hu hw le_rfl).1, hadd_le, rfl⟩
          rw [(hup.2.2.2.1 hu hw le_rfl).2.1] at hle
          cases hIu : TINT_DEF_00057_upIntegral D u with
          | posInf => rw [hIu] at huA; exact huA
          | negInf => exact (upCone_ne_negInf D hu).2 hIu
          | finite ru =>
            cases hIw : TINT_DEF_00057_upIntegral D w with
            | posInf => rw [hIw] at hwB; exact hwB
            | negInf => exact (upCone_ne_negInf D hw).2 hIw
            | finite rw' =>
              rw [hIu] at huA; rw [hIw] at hwB; rw [hIu, hIw] at hle
              change TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤ .finite (ru + rw') at hle
              rw [hIs] at hle
              have h1 : m ≤ ru + rw' := hle
              have h2 : ru < m - B - 1 := huA
              have h3 : rw' < B := hwB
              linarith
      cases hIg : TINT_DEF_00058_upperIntegral D g with
      | posInf => rw [hIf, hIg] at hdef; exact False.elim hdef
      | negInf => exact hneg_case 0 (by rw [hIg]; trivial)
      | finite rg => exact hneg_case (rg + 1) (by rw [hIg]; show rg < rg + 1; linarith)
    | finite rf =>
      cases hIg : TINT_DEF_00058_upperIntegral D g with
      | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
      | negInf =>
        change TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤ .negInf
        let B : ℝ := rf + 1
        have hB : TINT_DEF_00058_upperIntegral D f < .finite B := by
          rw [hIf]; show rf < rf + 1; linarith
        cases hIs : TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) with
        | negInf => exact le_refl _
        | posInf =>
          exfalso
          obtain ⟨_, ⟨u, hu, hfu, rfl⟩, huB⟩ := exists_lt_of_extInf_lt' hB
          obtain ⟨_, ⟨w, hw, hgw, rfl⟩, hwA⟩ := exists_lt_of_extInf_lt'
            (show TINT_DEF_00058_upperIntegral D g < .finite 0 by rw [hIg]; trivial)
          have hadd_le : ∀ x, extAddD (f x) (g x) ≤ extAddD (u x) (w x) := fun x =>
            extAddD_mono (hfu x) (hgw x) (hfg x)
              (addDefined_of_ne_negInf ((upCone_ne_negInf D hu).1 x) ((upCone_ne_negInf D hw).1 x))
          have hle := extInf_le' (A := { r | ∃ z ∈ TINT_DEF_00057_UpCone D,
              (∀ x, extAddD (f x) (g x) ≤ z x) ∧ r = TINT_DEF_00057_upIntegral D z })
            ⟨fun x => extAddD (u x) (w x), (hup.2.2.2.1 hu hw le_rfl).1, hadd_le, rfl⟩
          rw [(hup.2.2.2.1 hu hw le_rfl).2.1] at hle
          cases hIu : TINT_DEF_00057_upIntegral D u with
          | posInf => rw [hIu] at huB; exact huB
          | negInf => exact (upCone_ne_negInf D hu).2 hIu
          | finite ru =>
            cases hIw : TINT_DEF_00057_upIntegral D w with
            | posInf => rw [hIw] at hwA; exact hwA
            | negInf => exact (upCone_ne_negInf D hw).2 hIw
            | finite rw' =>
              rw [hIu, hIw] at hle
              change TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤ .finite (ru + rw') at hle
              rw [hIs] at hle; exact hle
        | finite m =>
          exfalso
          obtain ⟨_, ⟨u, hu, hfu, rfl⟩, huB⟩ := exists_lt_of_extInf_lt' hB
          obtain ⟨_, ⟨w, hw, hgw, rfl⟩, hwA⟩ := exists_lt_of_extInf_lt'
            (show TINT_DEF_00058_upperIntegral D g < .finite (m - B - 1) by rw [hIg]; trivial)
          have hadd_le : ∀ x, extAddD (f x) (g x) ≤ extAddD (u x) (w x) := fun x =>
            extAddD_mono (hfu x) (hgw x) (hfg x)
              (addDefined_of_ne_negInf ((upCone_ne_negInf D hu).1 x) ((upCone_ne_negInf D hw).1 x))
          have hle := extInf_le' (A := { r | ∃ z ∈ TINT_DEF_00057_UpCone D,
              (∀ x, extAddD (f x) (g x) ≤ z x) ∧ r = TINT_DEF_00057_upIntegral D z })
            ⟨fun x => extAddD (u x) (w x), (hup.2.2.2.1 hu hw le_rfl).1, hadd_le, rfl⟩
          rw [(hup.2.2.2.1 hu hw le_rfl).2.1] at hle
          cases hIu : TINT_DEF_00057_upIntegral D u with
          | posInf => rw [hIu] at huB; exact huB
          | negInf => exact (upCone_ne_negInf D hu).2 hIu
          | finite ru =>
            cases hIw : TINT_DEF_00057_upIntegral D w with
            | posInf => rw [hIw] at hwA; exact hwA
            | negInf => exact (upCone_ne_negInf D hw).2 hIw
            | finite rw' =>
              rw [hIu] at huB; rw [hIw] at hwA; rw [hIu, hIw] at hle
              change TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤ .finite (ru + rw') at hle
              rw [hIs] at hle
              have h1 : m ≤ ru + rw' := hle
              have h2 : rw' < m - B - 1 := hwA
              have h3 : ru < B := huB
              linarith
      | finite rg =>
        change TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤ .finite (rf + rg)
        cases hIs : TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) with
        | negInf => exact TINT_DEF_00015_ExtReal.negInf_le _
        | posInf =>
          exfalso
          obtain ⟨_, ⟨u, hu, hfu, rfl⟩, hu1⟩ := exists_lt_of_extInf_lt'
            (show TINT_DEF_00058_upperIntegral D f < .finite (rf + 1) by rw [hIf]; show rf < rf + 1; linarith)
          obtain ⟨_, ⟨w, hw, hgw, rfl⟩, hw1⟩ := exists_lt_of_extInf_lt'
            (show TINT_DEF_00058_upperIntegral D g < .finite (rg + 1) by rw [hIg]; show rg < rg + 1; linarith)
          have hadd_le : ∀ x, extAddD (f x) (g x) ≤ extAddD (u x) (w x) := fun x =>
            extAddD_mono (hfu x) (hgw x) (hfg x)
              (addDefined_of_ne_negInf ((upCone_ne_negInf D hu).1 x) ((upCone_ne_negInf D hw).1 x))
          have hle := extInf_le' (A := { r | ∃ z ∈ TINT_DEF_00057_UpCone D,
              (∀ x, extAddD (f x) (g x) ≤ z x) ∧ r = TINT_DEF_00057_upIntegral D z })
            ⟨fun x => extAddD (u x) (w x), (hup.2.2.2.1 hu hw le_rfl).1, hadd_le, rfl⟩
          rw [(hup.2.2.2.1 hu hw le_rfl).2.1] at hle
          cases hIu : TINT_DEF_00057_upIntegral D u with
          | posInf => rw [hIu] at hu1; exact hu1
          | negInf => exact (upCone_ne_negInf D hu).2 hIu
          | finite ru =>
            cases hIw : TINT_DEF_00057_upIntegral D w with
            | posInf => rw [hIw] at hw1; exact hw1
            | negInf => exact (upCone_ne_negInf D hw).2 hIw
            | finite rw' =>
              rw [hIu, hIw] at hle
              change TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤ .finite (ru + rw') at hle
              rw [hIs] at hle; exact hle
        | finite M =>
          show M ≤ rf + rg
          by_contra hlt; push Not at hlt
          let ε := (M - (rf + rg)) / 3
          have hε : 0 < ε := by dsimp [ε]; linarith
          obtain ⟨_, ⟨u, hu, hfu, rfl⟩, hu1⟩ := exists_lt_of_extInf_lt'
            (show TINT_DEF_00058_upperIntegral D f < .finite (rf + ε) by rw [hIf]; show rf < rf + ε; linarith)
          obtain ⟨_, ⟨w, hw, hgw, rfl⟩, hw1⟩ := exists_lt_of_extInf_lt'
            (show TINT_DEF_00058_upperIntegral D g < .finite (rg + ε) by rw [hIg]; show rg < rg + ε; linarith)
          have hadd_le : ∀ x, extAddD (f x) (g x) ≤ extAddD (u x) (w x) := fun x =>
            extAddD_mono (hfu x) (hgw x) (hfg x)
              (addDefined_of_ne_negInf ((upCone_ne_negInf D hu).1 x) ((upCone_ne_negInf D hw).1 x))
          have hle := extInf_le' (A := { r | ∃ z ∈ TINT_DEF_00057_UpCone D,
              (∀ x, extAddD (f x) (g x) ≤ z x) ∧ r = TINT_DEF_00057_upIntegral D z })
            ⟨fun x => extAddD (u x) (w x), (hup.2.2.2.1 hu hw le_rfl).1, hadd_le, rfl⟩
          rw [(hup.2.2.2.1 hu hw le_rfl).2.1] at hle
          cases hIu : TINT_DEF_00057_upIntegral D u with
          | posInf => rw [hIu] at hu1; exact hu1
          | negInf => exact (upCone_ne_negInf D hu).2 hIu
          | finite ru =>
            cases hIw : TINT_DEF_00057_upIntegral D w with
            | posInf => rw [hIw] at hw1; exact hw1
            | negInf => exact (upCone_ne_negInf D hw).2 hIw
            | finite rw' =>
              rw [hIu] at hu1; rw [hIw] at hw1; rw [hIu, hIw] at hle
              change TINT_DEF_00058_upperIntegral D (fun x => extAddD (f x) (g x)) ≤ .finite (ru + rw') at hle
              rw [hIs] at hle
              have h1 : M ≤ ru + rw' := hle
              have h2 : ru < rf + ε := hu1
              have h3 : rw' < rg + ε := hw1
              dsimp [ε] at h2 h3; linarith
  -- (3b) Subaditividad numerable para f_k ≥ 0 (AC_omega + TINT-LEM-00021)
  have hsubadd_cnt : ∀ (f : ℕ → X → TINT_DEF_00015_ExtReal),
      (∀ k x, TINT_DEF_00015_ExtReal.finite 0 ≤ f k x) →
      TINT_DEF_00058_upperIntegral D (extSeriesNN f) ≤
        TINT_PRO_00023_extSup (Set.range fun m : ℕ =>
          partialSumExt (fun k => TINT_DEF_00058_upperIntegral D (f k)) m) := by
    intro f hnn
    set S := TINT_PRO_00023_extSup (Set.range fun m : ℕ =>
      partialSumExt (fun k => TINT_DEF_00058_upperIntegral D (f k)) m)
    have hfk_nn : ∀ k, TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00058_upperIntegral D (f k) := fun k => by
      have h0 : TINT_DEF_00058_upperIntegral D (ofRealFun (fun _ => 0)) = .finite 0 := by
        rw [(hagree (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
      rw [← h0]; exact (hmono (hnn k)).1
    cases hS : S with
    | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
    | negInf =>
      exfalso
      have hle : TINT_DEF_00015_ExtReal.finite 0 ≤ S := le_extSup' ⟨0, rfl⟩
      rw [hS] at hle; exact hle
    | finite M =>
      have hfk_fin : ∀ k, ∃ rk : ℝ, 0 ≤ rk ∧ TINT_DEF_00058_upperIntegral D (f k) = .finite rk := by
        intro k
        have hpk := hfk_nn k
        have hle_M : TINT_DEF_00058_upperIntegral D (f k) ≤ .finite M := by
          have h1 : TINT_DEF_00058_upperIntegral D (f k) ≤
              partialSumExt (fun j => TINT_DEF_00058_upperIntegral D (f j)) (k + 1) := by
            have hnn_k : TINT_DEF_00015_ExtReal.finite 0 ≤
                partialSumExt (fun j => TINT_DEF_00058_upperIntegral D (f j)) k :=
              partialSum_extAddD_mono hfk_nn (Nat.zero_le k)
            have hne1 : partialSumExt (fun j => TINT_DEF_00058_upperIntegral D (f j)) k ≠ .negInf := by
              intro h; rw [h] at hnn_k; exact hnn_k
            have hne2 : TINT_DEF_00058_upperIntegral D (f k) ≠ .negInf := by
              intro h; rw [h] at hpk; exact hpk
            simpa [partialSumExt, extAddD_zero_left] using
              extAddD_mono hnn_k (le_refl _) (addDefined_of_ne_negInf (by simp) hne2)
                (addDefined_of_ne_negInf hne1 hne2)
          exact le_trans h1 (hS ▸ le_extSup' ⟨k + 1, rfl⟩)
        cases hIfk : TINT_DEF_00058_upperIntegral D (f k) with
        | negInf => rw [hIfk] at hpk; exact False.elim hpk
        | posInf => rw [hIfk] at hle_M; exact False.elim hle_M
        | finite rk => rw [hIfk] at hpk; exact ⟨rk, hpk, rfl⟩
      -- Para todo ε > 0 mostramos Ī(extSeriesNN f) ≤ M + ε
      have hle_eps : ∀ ε > 0, TINT_DEF_00058_upperIntegral D (extSeriesNN f) ≤ .finite (M + ε) := by
        intro ε hε
        have hex : ∀ k : ℕ, ∃ u ∈ TINT_DEF_00057_UpCone D, (∀ x, f k x ≤ u x) ∧
            ∃ ru : ℝ, TINT_DEF_00057_upIntegral D u = .finite ru ∧
              ru < (hfk_fin k).choose + ε / 2 ^ (k + 1) := by
          intro k
          set rk := (hfk_fin k).choose
          have hrk : TINT_DEF_00058_upperIntegral D (f k) = .finite rk := (hfk_fin k).choose_spec.2
          have hlt : TINT_DEF_00058_upperIntegral D (f k) < .finite (rk + ε / 2 ^ (k + 1)) := by
            rw [hrk]
            show rk < rk + ε / 2 ^ (k + 1)
            have : (0 : ℝ) < ε / 2 ^ (k + 1) := by positivity
            linarith
          obtain ⟨_, ⟨u, hu, hfu, rfl⟩, hult⟩ := exists_lt_of_extInf_lt' hlt
          cases hIu : TINT_DEF_00057_upIntegral D u with
          | posInf => rw [hIu] at hult; exact False.elim hult
          | negInf => exact False.elim ((upCone_ne_negInf D hu).2 hIu)
          | finite ru => rw [hIu] at hult; exact ⟨u, hu, hfu, ru, hIu, hult⟩
        let useq : ℕ → X → TINT_DEF_00015_ExtReal := fun k => (hex k).choose
        have hu_mem : ∀ k, useq k ∈ TINT_DEF_00057_UpCone D := fun k => (hex k).choose_spec.1
        have hu_ge : ∀ k x, f k x ≤ useq k x := fun k => (hex k).choose_spec.2.1
        have hu_nn : ∀ k x, TINT_DEF_00015_ExtReal.finite 0 ≤ useq k x := fun k x => le_trans (hnn k x) (hu_ge k x)
        let ruseq : ℕ → ℝ := fun k => (hex k).choose_spec.2.2.choose
        have hru_eq : ∀ k, TINT_DEF_00057_upIntegral D (useq k) = .finite (ruseq k) :=
          fun k => (hex k).choose_spec.2.2.choose_spec.1
        have hru_lt : ∀ k, ruseq k < (hfk_fin k).choose + ε / 2 ^ (k + 1) :=
          fun k => (hex k).choose_spec.2.2.choose_spec.2
        let Upart : ℕ → X → TINT_DEF_00015_ExtReal := fun m x =>
          partialSumExt (fun k => useq k x) m
        have hUpart_mem : ∀ m, Upart m ∈ TINT_DEF_00057_UpCone D ∧
            TINT_DEF_00057_upIntegral D (Upart m) = .finite (∑ k ∈ Finset.range m, ruseq k) := by
          intro m
          induction m with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            have h0eq : Upart 0 = ofRealFun (fun _ => 0) := rfl
            rw [h0eq]
            refine ⟨(hup.2.1 D.lattice.zero_mem).1, ?_⟩
            rw [(hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
          | succ m ih =>
            have h1 := hup.2.2.2.1 ih.1 (hu_mem m) le_rfl
            refine ⟨h1.1, ?_⟩
            change TINT_DEF_00057_upIntegral D (fun x => extAddD (Upart m x) (useq m x)) = _
            rw [h1.2.1, ih.2, hru_eq m, Finset.sum_range_succ]; rfl
        have hUpart_inc : ∀ m x, Upart m x ≤ Upart (m + 1) x := fun m x =>
          partialSum_extAddD_mono (fun k => hu_nn k x) (Nat.le_succ m)
        have hclos := TINT_LEM_00021_upCone_monotone_closed D Upart (fun m => (hUpart_mem m).1) hUpart_inc
        have hser_le : ∀ x, extSeriesNN f x ≤
            TINT_PRO_00023_extSup (Set.range fun m => Upart m x) := by
          intro x
          refine extSup_le' ?_
          rintro _ ⟨m, rfl⟩
          have hpm : partialSumExt (fun k => f k x) m ≤ Upart m x := by
            induction m with
            | zero => exact le_rfl
            | succ k ih =>
              have hne1 : partialSumExt (fun j => f j x) k ≠ .negInf := by
                intro h; have hge := partialSum_extAddD_mono (fun j => hnn j x) (Nat.zero_le k)
                rw [h] at hge; exact hge
              have hne2 : f k x ≠ .negInf := fun h => by have := hnn k x; rw [h] at this; exact this
              exact extAddD_mono ih (hu_ge k x) (addDefined_of_ne_negInf hne1 hne2)
                (addDefined_of_ne_negInf ((upCone_ne_negInf D (hUpart_mem k).1).1 x)
                  ((upCone_ne_negInf D (hu_mem k)).1 x))
          exact le_trans hpm (le_extSup' ⟨m, rfl⟩)
        have hU_le : TINT_DEF_00058_upperIntegral D (extSeriesNN f) ≤
            TINT_PRO_00023_extSup (Set.range fun m => TINT_DEF_00057_upIntegral D (Upart m)) := by
          rw [← hclos.2]
          exact extInf_le' ⟨_, hclos.1, hser_le, rfl⟩
        refine le_trans hU_le (extSup_le' ?_)
        rintro _ ⟨m, rfl⟩
        dsimp only
        rw [(hUpart_mem m).2]
        have hsum_r : partialSumExt (fun k => TINT_DEF_00058_upperIntegral D (f k)) m =
            .finite (∑ k ∈ Finset.range m, (hfk_fin k).choose) := by
          induction m with
          | zero => simp [partialSumExt]
          | succ k ih =>
            simp only [Finset.sum_range_succ, partialSumExt]
            have hrk : TINT_DEF_00058_upperIntegral D (f k) = .finite (hfk_fin k).choose :=
              (hfk_fin k).choose_spec.2
            rw [ih]; exact congrArg (extAddD _) hrk
        have hsum_le_M : ∑ k ∈ Finset.range m, (hfk_fin k).choose ≤ M := by
          have hle : TINT_DEF_00015_ExtReal.finite (∑ k ∈ Finset.range m, (hfk_fin k).choose) ≤ .finite M := by
            rw [← hsum_r, ← hS]; exact le_extSup' ⟨m, rfl⟩
          exact hle
        have hgeom : ∑ k ∈ Finset.range m, ε / 2 ^ (k + 1) ≤ ε := by
          have h1 : ∀ n : ℕ, ∑ k ∈ Finset.range n, ε / 2 ^ (k + 1) = ε * (1 - (1 / 2 : ℝ) ^ n) := by
            intro n; induction n with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih]
              have hdiv : ε / (2 : ℝ) ^ (k + 1) = ε * ((1 / 2 : ℝ) ^ k * (1 / 2)) := by
                rw [div_eq_mul_inv, ← inv_pow, ← one_div, pow_succ]
              rw [hdiv, pow_succ]; ring
          rw [h1 m]
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
          nlinarith
        have hsum_ru : ∑ k ∈ Finset.range m, ruseq k ≤
            (∑ k ∈ Finset.range m, (hfk_fin k).choose) + ∑ k ∈ Finset.range m, ε / 2 ^ (k + 1) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun k _ => le_of_lt (hru_lt k)
        show ∑ k ∈ Finset.range m, ruseq k ≤ M + ε
        linarith
      cases hI : TINT_DEF_00058_upperIntegral D (extSeriesNN f) with
      | negInf => exact TINT_DEF_00015_ExtReal.negInf_le _
      | posInf =>
        exfalso
        have h1 := hle_eps 1 zero_lt_one
        rw [hI] at h1; exact h1
      | finite r =>
        show r ≤ M
        by_contra hlt; push Not at hlt
        have h1 := hle_eps ((r - M) / 2) (by linarith)
        rw [hI] at h1
        have h2 : r ≤ M + (r - M) / 2 := h1
        linarith
  -- (4a) Conjuntos I-nulos
  have hnull_empty : TINT_DEF_00058_IsDaniellNull D ∅ := by
    unfold TINT_DEF_00058_IsDaniellNull
    have hEq : extIndicator (∅ : Set X) = ofRealFun (fun _ => 0) := by
      funext x; simp [extIndicator, TINT_DEF_00024_indicator, ofRealFun]
    rw [hEq, (hagree (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
  have hnull_sub : ∀ {A N : Set X}, A ⊆ N → TINT_DEF_00058_IsDaniellNull D N →
      TINT_DEF_00058_IsDaniellNull D A := by
    intro A N hAN hN
    unfold TINT_DEF_00058_IsDaniellNull at hN ⊢
    apply le_antisymm
    · rw [← hN]
      exact (hmono fun x => by
        unfold extIndicator TINT_DEF_00024_indicator
        by_cases hx : x ∈ A
        · rw [if_pos hx, if_pos (hAN hx)]
        · rw [if_neg hx]; split_ifs <;> norm_num).1
    · have h0 : TINT_DEF_00058_upperIntegral D (ofRealFun (fun _ => 0)) = .finite 0 := by
        rw [(hagree (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
      rw [← h0]
      exact (hmono fun x => by
        unfold ofRealFun extIndicator TINT_DEF_00024_indicator
        split_ifs <;> norm_num).1
  have hnull_iUnion : ∀ N : ℕ → Set X, (∀ k, TINT_DEF_00058_IsDaniellNull D (N k)) →
      TINT_DEF_00058_IsDaniellNull D (⋃ k, N k) := by
    intro N hN
    unfold TINT_DEF_00058_IsDaniellNull at hN ⊢
    have hnn : ∀ k x, TINT_DEF_00015_ExtReal.finite 0 ≤ extIndicator (N k) x := fun k x => by
      unfold extIndicator TINT_DEF_00024_indicator; split_ifs <;> norm_num
    have hle_ser : ∀ x, extIndicator (⋃ k, N k) x ≤ extSeriesNN (fun k => extIndicator (N k)) x := by
      intro x
      by_cases hx : x ∈ ⋃ k, N k
      · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
        have h1 : extIndicator (⋃ j, N j) x = .finite 1 := by
          unfold extIndicator TINT_DEF_00024_indicator; rw [if_pos hx]
        have h2 : extIndicator (N k) x = .finite 1 := by
          unfold extIndicator TINT_DEF_00024_indicator; rw [if_pos hxk]
        rw [h1]
        have hpk : TINT_DEF_00015_ExtReal.finite 1 ≤
            partialSumExt (fun j => extIndicator (N j) x) (k + 1) := by
          have hge := partialSum_extAddD_mono (fun j => hnn j x) (Nat.zero_le k)
          have hne : partialSumExt (fun j => extIndicator (N j) x) k ≠ .negInf := by
            intro h; rw [h] at hge; exact hge
          have hstep := extAddD_mono hge (show .finite 1 ≤ extIndicator (N k) x by rw [h2])
            trivial (addDefined_of_ne_negInf hne (by rw [h2]; simp))
          simpa [partialSumExt, extAddD_zero_left] using hstep
        exact le_trans hpk (le_extSup' ⟨k + 1, rfl⟩)
      · have h0 : extIndicator (⋃ j, N j) x = .finite 0 := by
          unfold extIndicator TINT_DEF_00024_indicator; rw [if_neg hx]
        rw [h0]
        exact le_extSup' ⟨0, rfl⟩
    have hsum0 : ∀ m : ℕ,
        partialSumExt (fun k => TINT_DEF_00058_upperIntegral D (extIndicator (N k))) m = .finite 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih => simp only [partialSumExt]; rw [ih, hN k]; simp
    have htop := le_trans (hmono hle_ser).1 (hsubadd_cnt (fun k => extIndicator (N k)) hnn)
    have hsup0 : TINT_PRO_00023_extSup (Set.range fun m : ℕ =>
        partialSumExt (fun k => TINT_DEF_00058_upperIntegral D (extIndicator (N k))) m) ≤ .finite 0 :=
      extSup_le' (by rintro _ ⟨m, rfl⟩; dsimp only; rw [hsum0 m])
    apply le_antisymm (le_trans htop hsup0)
    have h0 : TINT_DEF_00058_upperIntegral D (ofRealFun (fun _ => 0)) = .finite 0 := by
      rw [(hagree (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
    rw [← h0]
    exact (hmono fun x => by unfold ofRealFun extIndicator TINT_DEF_00024_indicator; split_ifs <;> norm_num).1
  -- (4b) f ≥ 0: Ī(f) = 0 ↔ f = 0 I-c.t.p.
  have hzero_ae : ∀ {f : X → TINT_DEF_00015_ExtReal},
      (∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ f x) →
      (TINT_DEF_00058_upperIntegral D f = .finite 0 ↔
        TINT_DEF_00058_DaniellAE D (fun x => f x = .finite 0)) := by
    intro f hnn
    constructor
    · intro hf0
      unfold TINT_DEF_00058_DaniellAE
      have hsub : { x : X | ¬ f x = .finite 0 } ⊆ ⋃ k : ℕ, { x : X | TINT_DEF_00015_ExtReal.finite (1 / ((k : ℝ) + 1)) ≤ f x } := by
        intro x hx
        cases hfx : f x with
        | negInf => have := hnn x; rw [hfx] at this; exact False.elim this
        | posInf =>
          exact Set.mem_iUnion.mpr ⟨0, show TINT_DEF_00015_ExtReal.finite (1 / (((0 : ℕ) : ℝ) + 1)) ≤ f x by
            rw [hfx]; exact TINT_DEF_00015_ExtReal.le_posInf _⟩
        | finite r =>
          have hr0 : 0 ≤ r := by have := hnn x; rw [hfx] at this; exact this
          have hne : r ≠ 0 := fun h => hx (by rw [hfx, h])
          have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hne)
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / r)
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          show TINT_DEF_00015_ExtReal.finite (1 / ((k : ℝ) + 1)) ≤ f x
          rw [hfx]
          show (1 / ((k : ℝ) + 1)) ≤ r
          have h1 : 1 < (k : ℝ) * r := (div_lt_iff₀ hrpos).mp hk
          have h2 : 1 ≤ ((k : ℝ) + 1) * r := by nlinarith
          exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      refine hnull_sub hsub (hnull_iUnion _ fun k => ?_)
      unfold TINT_DEF_00058_IsDaniellNull
      have hle_kf : ∀ x, extIndicator { y : X | TINT_DEF_00015_ExtReal.finite (1 / ((k : ℝ) + 1)) ≤ f y } x ≤
          extSmul ((k : ℝ) + 1) (f x) := by
        intro x
        unfold extIndicator TINT_DEF_00024_indicator
        by_cases hx : x ∈ { y : X | TINT_DEF_00015_ExtReal.finite (1 / ((k : ℝ) + 1)) ≤ f y }
        · rw [if_pos hx]
          have hx' : TINT_DEF_00015_ExtReal.finite (1 / ((k : ℝ) + 1)) ≤ f x := hx
          cases hfx : f x with
          | negInf => rw [hfx] at hx'; exact False.elim hx'
          | posInf =>
            rw [extSmul_posInf (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
            exact TINT_DEF_00015_ExtReal.le_posInf _
          | finite r =>
            rw [hfx] at hx'
            have h1 : 1 / ((k : ℝ) + 1) ≤ r := hx'
            show (1 : ℝ) ≤ ((k : ℝ) + 1) * r
            have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp h1
            linarith
        · rw [if_neg hx]
          cases hfx : f x with
          | negInf => have := hnn x; rw [hfx] at this; exact False.elim this
          | posInf =>
            rw [extSmul_posInf (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
            exact TINT_DEF_00015_ExtReal.le_posInf _
          | finite r =>
            have hr0 : 0 ≤ r := by have := hnn x; rw [hfx] at this; exact this
            show (0 : ℝ) ≤ ((k : ℝ) + 1) * r; positivity
      have h1 := (hmono hle_kf).1
      rw [(hhomog f (by positivity)).1, hf0] at h1
      have hzero : extSmul ((k : ℝ) + 1) (.finite 0) = .finite 0 := by
        unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial; simp
      rw [hzero] at h1
      apply le_antisymm h1
      have h0 : TINT_DEF_00058_upperIntegral D (ofRealFun (fun _ => 0)) = .finite 0 := by
        rw [(hagree (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
      rw [← h0]
      exact (hmono fun x => by unfold ofRealFun extIndicator TINT_DEF_00024_indicator; split_ifs <;> norm_num).1
    · intro hae
      set N := { x : X | ¬ f x = .finite 0 }
      have hN : TINT_DEF_00058_upperIntegral D (extIndicator N) = .finite 0 := hae
      have hle_ser : ∀ x, f x ≤ extSeriesNN (fun _ : ℕ => extIndicator N) x := by
        intro x
        by_cases hx : x ∈ N
        · have h1 : extIndicator N x = .finite 1 := by
            unfold extIndicator TINT_DEF_00024_indicator; rw [if_pos hx]
          have hinf : extSeriesNN (fun _ : ℕ => extIndicator N) x = .posInf := by
            apply le_antisymm (TINT_DEF_00015_ExtReal.le_posInf _)
            have hpart : ∀ m : ℕ,
                partialSumExt (fun _ => extIndicator N x) m = .finite (m : ℝ) := by
              intro m; induction m with
              | zero => simp [partialSumExt]
              | succ k ih => simp only [partialSumExt]; rw [ih, h1]; simp [extAddD]
            cases hS : extSeriesNN (fun _ : ℕ => extIndicator N) x with
            | posInf => exact le_refl _
            | negInf =>
              have hle : TINT_DEF_00015_ExtReal.finite 0 ≤ extSeriesNN (fun _ : ℕ => extIndicator N) x :=
                le_extSup' ⟨0, rfl⟩
              rw [hS] at hle; exact hle
            | finite M =>
              exfalso
              obtain ⟨m, hm⟩ := exists_nat_gt M
              have hle : TINT_DEF_00015_ExtReal.finite (m : ℝ) ≤ .finite M := by
                rw [← hpart m, ← hS]; exact le_extSup' ⟨m, rfl⟩
              exact not_lt_of_ge hle hm
          rw [hinf]; exact TINT_DEF_00015_ExtReal.le_posInf _
        · have hfx : f x = .finite 0 := not_not.mp hx
          rw [hfx]; exact le_extSup' ⟨0, rfl⟩
      have hsum0 : ∀ m : ℕ,
          partialSumExt (fun _ => TINT_DEF_00058_upperIntegral D (extIndicator N)) m = .finite 0 := by
        intro m; induction m with
        | zero => rfl
        | succ k ih => simp only [partialSumExt]; rw [ih, hN]; simp
      have htop := le_trans (hmono hle_ser).1
        (hsubadd_cnt (fun _ => extIndicator N) (fun _ x => by
          unfold extIndicator TINT_DEF_00024_indicator; split_ifs <;> norm_num))
      have hsup0 : TINT_PRO_00023_extSup (Set.range fun m : ℕ =>
          partialSumExt (fun _ => TINT_DEF_00058_upperIntegral D (extIndicator N)) m) ≤ .finite 0 :=
        extSup_le' (by rintro _ ⟨m, rfl⟩; dsimp only; rw [hsum0 m])
      apply le_antisymm (le_trans htop hsup0)
      have h0 : TINT_DEF_00058_upperIntegral D (ofRealFun (fun _ => 0)) = .finite 0 := by
        rw [(hagree (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
      rw [← h0]; exact (hmono hnn).1
  -- (4c) Ī(|f|) < +∞ → f finita I-c.t.p.
  have hfin_ae : ∀ {f : X → TINT_DEF_00015_ExtReal},
      TINT_DEF_00058_upperIntegral D (fun x => (extAbs (f x)).toExtReal) < .posInf →
      TINT_DEF_00058_DaniellAE D (fun x => ∃ r : ℝ, f x = .finite r) := by
    intro f hlt
    unfold TINT_DEF_00058_DaniellAE TINT_DEF_00058_IsDaniellNull
    set E := { x : X | ¬ ∃ r : ℝ, f x = .finite r }
    have hE_nn : TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00058_upperIntegral D (extIndicator E) := by
      have h0 : TINT_DEF_00058_upperIntegral D (ofRealFun (fun _ => 0)) = .finite 0 := by
        rw [(hagree (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
      rw [← h0]
      exact (hmono fun x => by unfold ofRealFun extIndicator TINT_DEF_00024_indicator; split_ifs <;> norm_num).1
    have hle_n : ∀ n : ℕ, extSmul ((n : ℝ) + 1) (TINT_DEF_00058_upperIntegral D (extIndicator E)) ≤
        TINT_DEF_00058_upperIntegral D (fun x => (extAbs (f x)).toExtReal) := by
      intro n
      rw [← (hhomog (extIndicator E) (by positivity)).1]
      refine (hmono fun x => ?_).1
      unfold extIndicator TINT_DEF_00024_indicator
      by_cases hx : x ∈ E
      · rw [if_pos hx]
        cases hfx : f x with
        | finite r => exact False.elim (hx ⟨r, hfx⟩)
        | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
        | negInf => exact TINT_DEF_00015_ExtReal.le_posInf _
      · rw [if_neg hx]
        have hzero : extSmul ((n : ℝ) + 1) (.finite 0) = .finite 0 := by
          unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial; simp
        rw [hzero]
        cases extAbs (f x) with
        | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
        | finite r hr => exact hr
    cases hIa : TINT_DEF_00058_upperIntegral D (fun x => (extAbs (f x)).toExtReal) with
    | posInf => rw [hIa] at hlt; exact False.elim (lt_irrefl _ hlt)
    | negInf =>
      exfalso
      have h0 : TINT_DEF_00058_upperIntegral D (ofRealFun (fun _ => 0)) = .finite 0 := by
        rw [(hagree (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
      have hge : TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00058_upperIntegral D (fun x => (extAbs (f x)).toExtReal) := by
        rw [← h0]; exact (hmono fun x => by cases extAbs (f x) with | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _ | finite r hr => exact hr).1
      rw [hIa] at hge; exact hge
    | finite A =>
      cases hIE : TINT_DEF_00058_upperIntegral D (extIndicator E) with
      | negInf => rw [hIE] at hE_nn; exact False.elim hE_nn
      | posInf =>
        exfalso
        have h1 := hle_n 0
        rw [hIE, hIa] at h1
        have hinf : extSmul (((0 : ℕ) : ℝ) + 1) .posInf = .posInf :=
          extSmul_posInf (by norm_num)
        rw [hinf] at h1; exact h1
      | finite c =>
        have hc0 : 0 ≤ c := by rw [hIE] at hE_nn; exact hE_nn
        have hc_le : c ≤ 0 := by
          by_contra hcpos; push Not at hcpos
          obtain ⟨n, hn⟩ := exists_nat_gt (A / c)
          have h1 := hle_n n
          rw [hIE, hIa] at h1
          have h2 : ((n : ℝ) + 1) * c ≤ A := h1
          have h3 : A < (n : ℝ) * c := (div_lt_iff₀ hcpos).mp hn
          nlinarith
        exact congrArg TINT_DEF_00015_ExtReal.finite (le_antisymm hc_le hc0)
  exact ⟨hagree, hsep, hmono, hhomog, hsubadd_fin, hsubadd_cnt,
    ⟨hnull_empty, hnull_sub, hnull_iUnion⟩, hzero_ae, hfin_ae⟩

/-! ### `TINT-THM-00080` (§15.4.1, `AC_omega`): Sándwich funcional, retículo y densidad de `ℰ` -/

/-- Parte positiva en `ℝ̄`: `max f 0`. -/
noncomputable def extPos {X : Type*} (f : X → TINT_DEF_00015_ExtReal) (x : X) : TINT_DEF_00015_ExtReal :=
  max (f x) (.finite 0)

/-- Parte negativa en `ℝ̄`: `max (-f) 0`. -/
noncomputable def extNeg {X : Type*} (f : X → TINT_DEF_00015_ExtReal) (x : X) : TINT_DEF_00015_ExtReal :=
  max (-f x) (.finite 0)

/-- Valor absoluto en `ℝ̄`: `(extAbs (f x)).toExtReal`. -/
def extAbsE {X : Type*} (f : X → TINT_DEF_00015_ExtReal) (x : X) : TINT_DEF_00015_ExtReal :=
  (extAbs (f x)).toExtReal

private lemma extAbsE_eq_add {X : Type*} (f : X → TINT_DEF_00015_ExtReal) (x : X) :
    extAbsE f x = extAddD (extPos f x) (extNeg f x) := by
  unfold extAbsE extPos extNeg
  cases hfx : f x with
  | posInf =>
    change TINT_DEF_00015_ExtReal.posInf = extAddD (max .posInf (.finite 0)) (max .negInf (.finite 0))
    rw [max_eq_left (TINT_DEF_00015_ExtReal.le_posInf _), max_eq_right (TINT_DEF_00015_ExtReal.negInf_le _)]
    rfl
  | negInf =>
    change TINT_DEF_00015_ExtReal.posInf = extAddD (max .negInf (.finite 0)) (max .posInf (.finite 0))
    rw [max_eq_right (TINT_DEF_00015_ExtReal.negInf_le _), max_eq_left (TINT_DEF_00015_ExtReal.le_posInf _)]
    rfl
  | finite r =>
    change TINT_DEF_00015_ExtReal.finite |r| =
      extAddD (max (.finite r) (.finite 0)) (max (.finite (-r)) (.finite 0))
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left (show TINT_DEF_00015_ExtReal.finite 0 ≤ .finite r from hr),
          max_eq_right (show TINT_DEF_00015_ExtReal.finite (-r) ≤ .finite 0 from neg_nonpos.mpr hr),
          extAddD_finite, add_zero, abs_of_nonneg hr]
    · rw [max_eq_right (show TINT_DEF_00015_ExtReal.finite r ≤ .finite 0 from hr),
          max_eq_left (show TINT_DEF_00015_ExtReal.finite 0 ≤ .finite (-r) from neg_nonneg.mpr hr),
          extAddD_finite, zero_add, abs_of_nonpos hr]

/-- `TINT-THM-00080` (`AC_omega`): Caracterización bilateral por sándwich funcional,
invariancia `I`-c.t.p., estabilidad bajo `f⁺, f⁻, |f|`, finitud `I`-c.t.p., estructura de
retículo vectorial para `f +_I g`, monotonía, desigualdad triangular y densidad de `ℰ` en
`ℒ¹(I)` respecto de `‖f‖_I := Î(|f|)`. -/
theorem TINT_THM_00080_sandwich_lattice_density {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) :
    -- (1) Criterio del sándwich funcional
    (∀ f : X → TINT_DEF_00015_ExtReal,
      f ∈ TINT_DEF_00058_DaniellL1 D ↔
        ∀ ε > 0, ∃ v ∈ TINT_DEF_00057_DownCone D, ∃ u ∈ TINT_DEF_00057_UpCone D,
          ∃ rv ru : ℝ, TINT_DEF_00057_downIntegral D v = .finite rv ∧
            TINT_DEF_00057_upIntegral D u = .finite ru ∧
            (∀ x, v x ≤ f x ∧ f x ≤ u x) ∧ ru - rv < ε) ∧
    -- (2) Invariancia I-c.t.p.
    (∀ {f g : X → TINT_DEF_00015_ExtReal},
      f ∈ TINT_DEF_00058_DaniellL1 D → TINT_DEF_00058_DaniellAE D (fun x => g x = f x) →
      g ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D g = TINT_DEF_00058_daniellIntegral D f) ∧
    -- (3) Estructura de retículo vectorial, finitud I-c.t.p., linealidad, monotonía y triangular
    (∀ {f g : X → TINT_DEF_00015_ExtReal} (α β : ℝ),
      f ∈ TINT_DEF_00058_DaniellL1 D → g ∈ TINT_DEF_00058_DaniellL1 D →
      extPos f ∈ TINT_DEF_00058_DaniellL1 D ∧
      extNeg f ∈ TINT_DEF_00058_DaniellL1 D ∧
      extAbsE f ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_DaniellAE D (fun x => ∃ r : ℝ, f x = .finite r) ∧
      TINT_DEF_00028_l1Add (fun x => extSmul α (f x)) (fun x => extSmul β (g x)) ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D (TINT_DEF_00028_l1Add (fun x => extSmul α (f x)) (fun x => extSmul β (g x))) =
        α * TINT_DEF_00058_daniellIntegral D f + β * TINT_DEF_00058_daniellIntegral D g ∧
      (fun x => max (f x) (g x)) ∈ TINT_DEF_00058_DaniellL1 D ∧
      (fun x => min (f x) (g x)) ∈ TINT_DEF_00058_DaniellL1 D ∧
      (TINT_DEF_00058_DaniellAE D (fun x => f x ≤ g x) →
        TINT_DEF_00058_daniellIntegral D f ≤ TINT_DEF_00058_daniellIntegral D g) ∧
      |TINT_DEF_00058_daniellIntegral D f| ≤ TINT_DEF_00058_daniellIntegral D (extAbsE f)) ∧
    -- (4) Densidad de ℰ en ℒ¹(I) respecto de ‖f‖_I = Î(|f|)
    (∀ {f : X → TINT_DEF_00015_ExtReal}, f ∈ TINT_DEF_00058_DaniellL1 D →
      ∀ ε > 0, ∃ φ ∈ D.lattice.carrier,
        TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub f (ofRealFun φ))) < ε) := by
  have hup := TINT_PRO_00067_upCone_props D
  have hdn := TINT_PRO_00067_downCone_props D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  -- (1) Criterio del sándwich
  have hsand : ∀ f : X → TINT_DEF_00015_ExtReal,
      f ∈ TINT_DEF_00058_DaniellL1 D ↔
        ∀ ε > 0, ∃ v ∈ TINT_DEF_00057_DownCone D, ∃ u ∈ TINT_DEF_00057_UpCone D,
          ∃ rv ru : ℝ, TINT_DEF_00057_downIntegral D v = .finite rv ∧
            TINT_DEF_00057_upIntegral D u = .finite ru ∧
            (∀ x, v x ≤ f x ∧ f x ≤ u x) ∧ ru - rv < ε := by
    intro f
    constructor
    · rintro ⟨L, hlo, hupf⟩ ε hε
      obtain ⟨_, ⟨u, hu, hfu, rfl⟩, hult⟩ := exists_lt_of_extInf_lt'
        (show TINT_DEF_00058_upperIntegral D f < .finite (L + ε / 2) by rw [hupf]; show L < L + ε / 2; linarith)
      have hlo_sup := lowerIntegral_eq_extSup_downCone D f
      obtain ⟨_, ⟨v, hv, hvf, rfl⟩, hvgt⟩ := exists_lt_of_lt_extSup'
        (show TINT_DEF_00015_ExtReal.finite (L - ε / 2) < _ by rw [← hlo_sup, hlo]; show L - ε / 2 < L; linarith)
      cases hIu : TINT_DEF_00057_upIntegral D u with
      | posInf => rw [hIu] at hult; exact False.elim hult
      | negInf => exact False.elim ((upCone_ne_negInf D hu).2 hIu)
      | finite ru =>
        cases hIv : TINT_DEF_00057_downIntegral D v with
        | negInf => rw [hIv] at hvgt; exact False.elim hvgt
        | posInf =>
          exfalso
          have h1 : TINT_DEF_00057_upIntegral D (fun x => -v x) = .negInf := by
            unfold TINT_DEF_00057_downIntegral at hIv
            cases h' : TINT_DEF_00057_upIntegral D (fun x => -v x) with
            | negInf => rfl
            | posInf => rw [h'] at hIv; exact absurd hIv (by simp)
            | finite _ => rw [h'] at hIv; exact absurd hIv (by simp)
          exact (upCone_ne_negInf D hv).2 h1
        | finite rv =>
          rw [hIu] at hult; rw [hIv] at hvgt
          have h1 : ru < L + ε / 2 := hult
          have h2 : L - ε / 2 < rv := hvgt
          exact ⟨v, hv, u, hu, rv, ru, hIv, hIu, fun x => ⟨hvf x, hfu x⟩, by linarith⟩
    · intro h
      obtain ⟨v₀, hv₀, u₀, hu₀, rv₀, ru₀, hIv₀, hIu₀, hbd₀, _⟩ := h 1 zero_lt_one
      have hlo_ge : TINT_DEF_00015_ExtReal.finite rv₀ ≤ TINT_DEF_00058_lowerIntegral D f := by
        rw [lowerIntegral_eq_extSup_downCone D f, ← hIv₀]
        exact le_extSup' ⟨v₀, hv₀, fun x => (hbd₀ x).1, rfl⟩
      have hup_le : TINT_DEF_00058_upperIntegral D f ≤ .finite ru₀ := by
        rw [← hIu₀]
        exact extInf_le' ⟨u₀, hu₀, fun x => (hbd₀ x).2, rfl⟩
      have hsep := hp68.2.1 f
      cases hlo : TINT_DEF_00058_lowerIntegral D f with
      | negInf => rw [hlo] at hlo_ge; exact False.elim hlo_ge
      | posInf =>
        have := le_trans hsep hup_le; rw [hlo] at this; exact False.elim this
      | finite Llo =>
        cases hupf : TINT_DEF_00058_upperIntegral D f with
        | posInf => rw [hupf] at hup_le; exact False.elim hup_le
        | negInf =>
          have := le_trans hlo_ge hsep; rw [hupf] at this; exact False.elim this
        | finite Lup =>
          have hle : Llo ≤ Lup := by rw [hlo, hupf] at hsep; exact hsep
          have heq : Llo = Lup := by
            apply le_antisymm hle
            by_contra hlt; push Not at hlt
            obtain ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, hgap⟩ := h (Lup - Llo) (by linarith)
            have h1 : TINT_DEF_00015_ExtReal.finite rv ≤ .finite Llo := by
              rw [← hlo, lowerIntegral_eq_extSup_downCone D f, ← hIv]
              exact le_extSup' ⟨v, hv, fun x => (hbd x).1, rfl⟩
            have h2 : TINT_DEF_00015_ExtReal.finite Lup ≤ .finite ru := by
              rw [← hupf, ← hIu]
              exact extInf_le' ⟨u, hu, fun x => (hbd x).2, rfl⟩
            have h1' : rv ≤ Llo := h1
            have h2' : Lup ≤ ru := h2
            linarith
          exact ⟨Llo, hlo, by rw [hupf, heq]⟩
  -- (2) Invariancia I-c.t.p.
  have hae_inv : ∀ {f g : X → TINT_DEF_00015_ExtReal},
      f ∈ TINT_DEF_00058_DaniellL1 D → TINT_DEF_00058_DaniellAE D (fun x => g x = f x) →
      g ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D g = TINT_DEF_00058_daniellIntegral D f := by
    intro f g hf hae
    set N := { x : X | ¬ g x = f x }
    let infN : X → TINT_DEF_00015_ExtReal := fun x => if x ∈ N then .posInf else .finite 0
    have hinfN_zero : TINT_DEF_00058_upperIntegral D infN = .finite 0 := by
      refine (hp68.2.2.2.2.2.2.2.1 (f := infN) fun x => by
        dsimp [infN]; split_ifs <;> [exact TINT_DEF_00015_ExtReal.le_posInf _; exact le_rfl]).mpr ?_
      refine hp68.2.2.2.2.2.2.1.2.1 (N := N) (fun x hx => ?_) hae
      by_contra hnot; apply hx; dsimp [infN]; rw [if_neg hnot]
    have hsand_g : ∀ ε > 0, ∃ v ∈ TINT_DEF_00057_DownCone D, ∃ u ∈ TINT_DEF_00057_UpCone D,
        ∃ rv ru : ℝ, TINT_DEF_00057_downIntegral D v = .finite rv ∧
          TINT_DEF_00057_upIntegral D u = .finite ru ∧
          (∀ x, v x ≤ g x ∧ g x ≤ u x) ∧ ru - rv < ε ∧
          ru < TINT_DEF_00058_daniellIntegral D f + ε ∧
          TINT_DEF_00058_daniellIntegral D f - ε < rv := by
      intro ε hε
      obtain ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, hgap⟩ := (hsand f).mp hf (ε / 3) (by linarith)
      obtain ⟨_, ⟨w, hw, hinfw, rfl⟩, hw_lt⟩ := exists_lt_of_extInf_lt'
        (show TINT_DEF_00058_upperIntegral D infN < .finite (ε / 3) by rw [hinfN_zero]; show 0 < ε / 3; linarith)
      have hw_nn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ w x := fun x =>
        le_trans (by dsimp [infN]; split_ifs <;> [exact TINT_DEF_00015_ExtReal.le_posInf _; exact le_rfl]) (hinfw x)
      cases hIw : TINT_DEF_00057_upIntegral D w with
      | posInf => rw [hIw] at hw_lt; exact False.elim hw_lt
      | negInf => exact False.elim ((upCone_ne_negInf D hw).2 hIw)
      | finite rw' =>
        rw [hIw] at hw_lt
        have hrw0 : 0 ≤ rw' := by
          have h0 := hup.2.2.1 (hup.2.1 D.lattice.zero_mem).1 hw hw_nn
          rw [(hup.2.1 D.lattice.zero_mem).2, D.integral_zero, hIw] at h0; exact h0
        have hrw_lt : rw' < ε / 3 := hw_lt
        let u' : X → TINT_DEF_00015_ExtReal := fun x => extAddD (u x) (w x)
        let v' : X → TINT_DEF_00015_ExtReal := fun x => extAddD (v x) (-w x)
        have hu'_mem : u' ∈ TINT_DEF_00057_UpCone D := (hup.2.2.2.1 hu hw le_rfl).1
        have hu'_val : TINT_DEF_00057_upIntegral D u' = .finite (ru + rw') := by
          rw [(hup.2.2.2.1 hu hw le_rfl).2.1, hIu, hIw]; rfl
        have hnw_dn : (fun x => -w x) ∈ TINT_DEF_00057_DownCone D := by
          show (fun x => -(-w x)) ∈ TINT_DEF_00057_UpCone D; simp_rw [TINT_DEF_00015_ExtReal.neg_neg]; exact hw
        have hnw_val : TINT_DEF_00057_downIntegral D (fun x => -w x) = .finite (-rw') := by
          unfold TINT_DEF_00057_downIntegral; simp_rw [TINT_DEF_00015_ExtReal.neg_neg]; rw [hIw]; rfl
        have hv'_mem : v' ∈ TINT_DEF_00057_DownCone D := (hdn.2.2.1 hv hnw_dn le_rfl).1
        have hv'_val : TINT_DEF_00057_downIntegral D v' = .finite (rv + -rw') := by
          rw [(hdn.2.2.1 hv hnw_dn le_rfl).2.1, hIv, hnw_val]; rfl
        have hIf_bd : rv ≤ TINT_DEF_00058_daniellIntegral D f ∧ TINT_DEF_00058_daniellIntegral D f ≤ ru := by
          have hf_eq := upperIntegral_eq_daniellIntegral hf
          have h1 : TINT_DEF_00015_ExtReal.finite rv ≤ TINT_DEF_00058_lowerIntegral D f := by
            rw [lowerIntegral_eq_extSup_downCone D f, ← hIv]
            exact le_extSup' ⟨v, hv, fun x => (hbd x).1, rfl⟩
          have h2 : TINT_DEF_00058_upperIntegral D f ≤ .finite ru := by
            rw [← hIu]; exact extInf_le' ⟨u, hu, fun x => (hbd x).2, rfl⟩
          rw [hf_eq.2] at h1; rw [hf_eq.1] at h2; exact ⟨h1, h2⟩
        refine ⟨v', hv'_mem, u', hu'_mem, rv + -rw', ru + rw', hv'_val, hu'_val, fun x => ?_,
          by linarith, by linarith, by linarith⟩
        by_cases hx : x ∈ N
        · have hwx : w x = .posInf := le_antisymm (TINT_DEF_00015_ExtReal.le_posInf _)
            (by have := hinfw x; dsimp [infN] at this; rwa [if_pos hx] at this)
          have hu'_inf : u' x = .posInf := by
            dsimp [u']; rw [hwx]
            cases hux : u x with
            | negInf => exact False.elim ((upCone_ne_negInf D hu).1 x hux)
            | finite _ | posInf => rfl
          have hv'_inf : v' x = .negInf := by
            dsimp [v']; rw [hwx, TINT_DEF_00015_ExtReal.neg_posInf]
            cases hvx : v x <;> rfl
          rw [hv'_inf, hu'_inf]
          exact ⟨TINT_DEF_00015_ExtReal.negInf_le _, TINT_DEF_00015_ExtReal.le_posInf _⟩
        · have hgf : g x = f x := not_not.mp hx
          rw [hgf]
          have hnu_x := (upCone_ne_negInf D hu).1 x
          have hnw_x := (upCone_ne_negInf D hw).1 x
          have hnv_np : v x ≠ .posInf := fun h => (upCone_ne_negInf D hv).1 x (by rw [h]; rfl)
          have hnw_np : -w x ≠ .posInf := fun h => hnw_x (by rw [← TINT_DEF_00015_ExtReal.neg_neg (w x), h]; rfl)
          constructor
          · have h1 : extAddD (v x) (-w x) ≤ extAddD (v x) (.finite 0) :=
              extAddD_mono (le_refl _)
                (show -w x ≤ .finite 0 from by
                  have h := TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr (hw_nn x)
                  simpa using h)
                (addDefined_of_ne_posInf hnv_np hnw_np) (addDefined_of_ne_posInf hnv_np (by simp))
            rw [extAddD_zero_right] at h1
            exact le_trans h1 (hbd x).1
          · have h2 : extAddD (u x) (.finite 0) ≤ extAddD (u x) (w x) :=
              extAddD_mono (le_refl _) (hw_nn x)
                (addDefined_of_ne_negInf hnu_x (by simp)) (addDefined_of_ne_negInf hnu_x hnw_x)
            rw [extAddD_zero_right] at h2
            exact le_trans (hbd x).2 h2
    have hg_mem : g ∈ TINT_DEF_00058_DaniellL1 D := (hsand g).mpr fun ε hε => by
      obtain ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, hgap, _, _⟩ := hsand_g ε hε
      exact ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, hgap⟩
    refine ⟨hg_mem, ?_⟩
    by_contra hne
    let ε := |TINT_DEF_00058_daniellIntegral D g - TINT_DEF_00058_daniellIntegral D f|
    have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, _, hru_lt, hrv_gt⟩ := hsand_g ε hε
    have hg_eq := upperIntegral_eq_daniellIntegral hg_mem
    have h1 : TINT_DEF_00015_ExtReal.finite rv ≤ .finite (TINT_DEF_00058_daniellIntegral D g) := by
      rw [← hg_eq.2, lowerIntegral_eq_extSup_downCone D g, ← hIv]
      exact le_extSup' ⟨v, hv, fun x => (hbd x).1, rfl⟩
    have h2 : TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D g) ≤ .finite ru := by
      rw [← hg_eq.1, ← hIu]
      exact extInf_le' ⟨u, hu, fun x => (hbd x).2, rfl⟩
    have h1' : rv ≤ TINT_DEF_00058_daniellIntegral D g := h1
    have h2' : TINT_DEF_00058_daniellIntegral D g ≤ ru := h2
    have habs : |TINT_DEF_00058_daniellIntegral D g - TINT_DEF_00058_daniellIntegral D f| < ε :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    exact lt_irrefl ε habs
  -- (3) Reordenamiento riguroso de TINT-C15 v1.0.0: primero α f, f⁺, f⁻, |f|, luego finitud I-c.t.p., luego f +_I g
  have hsmul_L1 : ∀ (α : ℝ) {f : X → TINT_DEF_00015_ExtReal},
      f ∈ TINT_DEF_00058_DaniellL1 D →
      (fun x => extSmul α (f x)) ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D (fun x => extSmul α (f x)) =
        α * TINT_DEF_00058_daniellIntegral D f := by
    have hneg_L1 : ∀ {f : X → TINT_DEF_00015_ExtReal},
        f ∈ TINT_DEF_00058_DaniellL1 D →
        (fun x => -f x) ∈ TINT_DEF_00058_DaniellL1 D ∧
        TINT_DEF_00058_daniellIntegral D (fun x => -f x) = -TINT_DEF_00058_daniellIntegral D f := by
      intro f hf
      have hf_eq := upperIntegral_eq_daniellIntegral hf
      have hup_neg : TINT_DEF_00058_upperIntegral D (fun x => -f x) =
          .finite (-TINT_DEF_00058_daniellIntegral D f) := by
        have h1 := hf_eq.2
        unfold TINT_DEF_00058_lowerIntegral at h1
        have h2 := congrArg Neg.neg h1
        rw [TINT_DEF_00015_ExtReal.neg_neg] at h2
        exact h2
      have hlo_neg : TINT_DEF_00058_lowerIntegral D (fun x => -f x) =
          .finite (-TINT_DEF_00058_daniellIntegral D f) := by
        unfold TINT_DEF_00058_lowerIntegral
        simp_rw [TINT_DEF_00015_ExtReal.neg_neg]
        rw [hf_eq.1]; rfl
      refine ⟨⟨-TINT_DEF_00058_daniellIntegral D f, hlo_neg, hup_neg⟩, ?_⟩
      unfold TINT_DEF_00058_daniellIntegral; rw [hup_neg]; rfl
    intro α f hf
    have hf_eq := upperIntegral_eq_daniellIntegral hf
    by_cases hα : 0 ≤ α
    · have h1 := hp68.2.2.2.1 f hα
      rw [hf_eq.1] at h1; rw [hf_eq.2] at h1
      have hup_eq : TINT_DEF_00058_upperIntegral D (fun x => extSmul α (f x)) =
          .finite (α * TINT_DEF_00058_daniellIntegral D f) := h1.1
      have hlo_eq : TINT_DEF_00058_lowerIntegral D (fun x => extSmul α (f x)) =
          .finite (α * TINT_DEF_00058_daniellIntegral D f) := h1.2
      refine ⟨⟨α * TINT_DEF_00058_daniellIntegral D f, hlo_eq, hup_eq⟩, ?_⟩
      unfold TINT_DEF_00058_daniellIntegral; rw [hup_eq]; rfl
    · have hna : 0 ≤ -α := le_of_lt (neg_pos.mpr (not_le.mp hα))
      have h1 := hp68.2.2.2.1 (fun x => -f x) hna
      have hnf := hneg_L1 hf
      have hnf_eq := upperIntegral_eq_daniellIntegral hnf.1
      rw [hnf_eq.1, hnf_eq.2, hnf.2] at h1
      have hfun_eq : (fun x => extSmul (-α) (-f x)) = fun x => extSmul α (f x) := by
        funext x
        have hpos : 0 < -α := neg_pos.mpr (not_le.mp hα)
        have hneg : α < 0 := not_le.mp hα
        cases f x with
        | finite r => rw [extSmul_finite]; show TINT_DEF_00015_ExtReal.finite ((-α) * (-r)) = .finite (α * r); ring_nf
        | posInf => rw [TINT_DEF_00015_ExtReal.neg_posInf, extSmul_negInf hpos, extSmul_posInf_of_neg hneg]
        | negInf => rw [TINT_DEF_00015_ExtReal.neg_negInf, extSmul_posInf hpos, extSmul_negInf_of_neg hneg]
      rw [hfun_eq] at h1
      have hcalc : (-α) * (-TINT_DEF_00058_daniellIntegral D f) = α * TINT_DEF_00058_daniellIntegral D f := by ring
      have hup_eq : TINT_DEF_00058_upperIntegral D (fun x => extSmul α (f x)) =
          .finite (α * TINT_DEF_00058_daniellIntegral D f) := by
        simpa [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, hcalc] using h1.1
      have hlo_eq : TINT_DEF_00058_lowerIntegral D (fun x => extSmul α (f x)) =
          .finite (α * TINT_DEF_00058_daniellIntegral D f) := by
        simpa [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, hcalc] using h1.2
      refine ⟨⟨α * TINT_DEF_00058_daniellIntegral D f, hlo_eq, hup_eq⟩, ?_⟩
      unfold TINT_DEF_00058_daniellIntegral; rw [hup_eq]; rfl
  -- f⁺, f⁻, |f| ∈ ℒ¹(I) directamente desde el sándwich (sin usar +_I ni finitud I-c.t.p.)
  have hpos_L1 : ∀ {f : X → TINT_DEF_00015_ExtReal}, f ∈ TINT_DEF_00058_DaniellL1 D →
      extPos f ∈ TINT_DEF_00058_DaniellL1 D := by
    intro f hf
    rw [hsand]
    intro ε hε
    obtain ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, hgap⟩ := (hsand f).mp hf ε hε
    have h0_up := (hup.2.1 D.lattice.zero_mem).1
    have h0_dn := (hdn.1 D.lattice.zero_mem).1
    let up' := extPos u
    let vp' := extPos v
    have hup'_mem : up' ∈ TINT_DEF_00057_UpCone D := (hup.2.2.2.2 hu h0_up).1
    have hvp'_mem : vp' ∈ TINT_DEF_00057_DownCone D := (hdn.2.2.2 hv h0_dn).1
    have hnu := upCone_ne_negInf D hu
    have hnv := upCone_ne_negInf D hv
    have hnup' := upCone_ne_negInf D hup'_mem
    have hnvp' := upCone_ne_negInf D hvp'_mem
    have hpt_le : ∀ x, extAddD (up' x) (-vp' x) ≤ extAddD (u x) (-v x) := by
      intro x
      dsimp [up', vp', extPos]
      cases hux : u x with
      | negInf => exact False.elim (hnu.1 x hux)
      | posInf =>
        cases hvx : v x with
        | posInf => exact False.elim (hnv.1 x (by rw [hvx]; rfl))
        | finite _ | negInf => simp [extAddD]
      | finite ru' =>
        cases hvx : v x with
        | posInf => exact False.elim (hnv.1 x (by rw [hvx]; rfl))
        | negInf => simp [extAddD]
        | finite rv' =>
          have hvu : rv' ≤ ru' := by
            have := le_trans (hbd x).1 (hbd x).2
            rw [hvx, hux] at this; exact this
          change extAddD (max (.finite ru') (.finite 0)) (-(max (.finite rv') (.finite 0))) ≤
            .finite (ru' + -rv')
          have hmax_le : max ru' 0 - max rv' 0 ≤ ru' - rv' := by
            rcases le_total ru' 0 with h1 | h1 <;> rcases le_total rv' 0 with h2 | h2 <;>
              simp [h1, h2] <;> linarith
          have hrew : extAddD (max (TINT_DEF_00015_ExtReal.finite ru') (.finite 0))
              (-(max (TINT_DEF_00015_ExtReal.finite rv') (.finite 0))) =
              .finite (max ru' 0 + -(max rv' 0)) := by
            rcases le_total ru' 0 with h1 | h1 <;> rcases le_total rv' 0 with h2 | h2 <;>
              simp [h1, h2, extAddD]
          rw [hrew]; show max ru' 0 + -(max rv' 0) ≤ ru' + -rv'; linarith
    have hI_le := hup.2.2.1 (hup.2.2.2.1 hup'_mem hvp'_mem le_rfl).1 (hup.2.2.2.1 hu hv le_rfl).1 hpt_le
    rw [(hup.2.2.2.1 hup'_mem hvp'_mem le_rfl).2.1, (hup.2.2.2.1 hu hv le_rfl).2.1, hIu] at hI_le
    have hIv_neg : TINT_DEF_00057_upIntegral D (fun x => -v x) = .finite (-rv) := by
      unfold TINT_DEF_00057_downIntegral at hIv
      have h2 := congrArg Neg.neg hIv; rw [TINT_DEF_00015_ExtReal.neg_neg] at h2; exact h2
    rw [hIv_neg] at hI_le
    cases hIup' : TINT_DEF_00057_upIntegral D up' with
    | negInf => exact False.elim (hnup'.2 hIup')
    | posInf =>
      rw [hIup'] at hI_le
      cases hIvp' : TINT_DEF_00057_upIntegral D (fun x => -vp' x) with
      | negInf => exact False.elim (hnvp'.2 hIvp')
      | finite _ | posInf => rw [hIvp'] at hI_le; exact False.elim hI_le
    | finite rup =>
      cases hIvp' : TINT_DEF_00057_upIntegral D (fun x => -vp' x) with
      | negInf => exact False.elim (hnvp'.2 hIvp')
      | posInf => rw [hIup', hIvp'] at hI_le; exact False.elim hI_le
      | finite rvp =>
        rw [hIup', hIvp'] at hI_le
        have hgap' : rup + rvp ≤ ru + -rv := hI_le
        refine ⟨vp', hvp'_mem, up', hup'_mem, -rvp, rup, ?_, hIup', fun x =>
          ⟨max_le_max_right _ (hbd x).1, max_le_max_right _ (hbd x).2⟩, by linarith⟩
        unfold TINT_DEF_00057_downIntegral; rw [hIvp']; rfl
  have habs_L1 : ∀ {f : X → TINT_DEF_00015_ExtReal}, f ∈ TINT_DEF_00058_DaniellL1 D →
      extNeg f ∈ TINT_DEF_00058_DaniellL1 D ∧ extAbsE f ∈ TINT_DEF_00058_DaniellL1 D := by
    intro f hf
    have hnf : (fun x => -f x) ∈ TINT_DEF_00058_DaniellL1 D := by
      have h1 := (hsmul_L1 (-1) hf).1
      have hEq : (fun x => extSmul (-1) (f x)) = fun x => -f x := funext fun x => extSmul_neg_one (f x)
      rwa [hEq] at h1
    have hfp := hpos_L1 hf
    have hfn : extNeg f ∈ TINT_DEF_00058_DaniellL1 D := hpos_L1 hnf
    refine ⟨hfn, (hsand (extAbsE f)).mpr fun ε hε => ?_⟩
    obtain ⟨v₁, hv₁, u₁, hu₁, rv₁, ru₁, hIv₁, hIu₁, hbd₁, hgap₁⟩ := (hsand (extPos f)).mp hfp (ε / 2) (by linarith)
    obtain ⟨v₂, hv₂, u₂, hu₂, rv₂, ru₂, hIv₂, hIu₂, hbd₂, hgap₂⟩ := (hsand (extNeg f)).mp hfn (ε / 2) (by linarith)
    have hnv₁ := upCone_ne_negInf D hv₁; have hnv₂ := upCone_ne_negInf D hv₂
    have hnu₁ := upCone_ne_negInf D hu₁; have hnu₂ := upCone_ne_negInf D hu₂
    refine ⟨fun x => extAddD (v₁ x) (v₂ x), (hdn.2.2.1 hv₁ hv₂ le_rfl).1,
      fun x => extAddD (u₁ x) (u₂ x), (hup.2.2.2.1 hu₁ hu₂ le_rfl).1,
      rv₁ + rv₂, ru₁ + ru₂,
      by rw [(hdn.2.2.1 hv₁ hv₂ le_rfl).2.1, hIv₁, hIv₂]; rfl,
      by rw [(hup.2.2.2.1 hu₁ hu₂ le_rfl).2.1, hIu₁, hIu₂]; rfl,
      fun x => ?_, by linarith⟩
    rw [extAbsE_eq_add f x]
    have hpos_nn : TINT_DEF_00015_ExtReal.finite 0 ≤ extPos f x := le_max_right _ _
    have hneg_nn : TINT_DEF_00015_ExtReal.finite 0 ≤ extNeg f x := le_max_right _ _
    have hdef_pn : TINT_DEF_00015_AddDefined (extPos f x) (extNeg f x) :=
      addDefined_of_ne_negInf (fun h => by rw [h] at hpos_nn; exact hpos_nn)
        (fun h => by rw [h] at hneg_nn; exact hneg_nn)
    exact ⟨extAddD_mono (hbd₁ x).1 (hbd₂ x).1
        (addDefined_of_ne_posInf (fun h => hnv₁.1 x (by rw [h]; rfl)) (fun h => hnv₂.1 x (by rw [h]; rfl))) hdef_pn,
      extAddD_mono (hbd₁ x).2 (hbd₂ x).2 hdef_pn (addDefined_of_ne_negInf (hnu₁.1 x) (hnu₂.1 x))⟩
  -- Ahora deducimos finitud I-c.t.p. de toda f ∈ ℒ¹(I)
  have hfin_L1 : ∀ {f : X → TINT_DEF_00015_ExtReal}, f ∈ TINT_DEF_00058_DaniellL1 D →
      TINT_DEF_00058_DaniellAE D (fun x => ∃ r : ℝ, f x = .finite r) := fun {f} hf => by
    have ha := (habs_L1 hf).2
    have hlt : TINT_DEF_00058_upperIntegral D (extAbsE f) < .posInf := by
      rw [(upperIntegral_eq_daniellIntegral ha).1]; trivial
    exact hp68.2.2.2.2.2.2.2.2 hlt
  -- Suma segura f +_I g en ℒ¹(I)
  have hadd_L1 : ∀ {f g : X → TINT_DEF_00015_ExtReal},
      f ∈ TINT_DEF_00058_DaniellL1 D → g ∈ TINT_DEF_00058_DaniellL1 D →
      TINT_DEF_00028_l1Add f g ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D (TINT_DEF_00028_l1Add f g) =
        TINT_DEF_00058_daniellIntegral D f + TINT_DEF_00058_daniellIntegral D g := by
    intro f g hf hg
    have hN : TINT_DEF_00058_IsDaniellNull D
        ({ x | ¬ ∃ r : ℝ, f x = .finite r } ∪ { x | ¬ ∃ r : ℝ, g x = .finite r }) := by
      let S : ℕ → Set X := fun k => match k with
        | 0 => { x | ¬ ∃ r : ℝ, f x = .finite r }
        | 1 => { x | ¬ ∃ r : ℝ, g x = .finite r }
        | _ => ∅
      have hU : { x | ¬ ∃ r : ℝ, f x = .finite r } ∪ { x | ¬ ∃ r : ℝ, g x = .finite r } ⊆ ⋃ k, S k := by
        rintro x (hx | hx)
        · exact Set.mem_iUnion.mpr ⟨0, hx⟩
        · exact Set.mem_iUnion.mpr ⟨1, hx⟩
      refine hp68.2.2.2.2.2.2.1.2.1 hU (hp68.2.2.2.2.2.2.1.2.2 S fun k => ?_)
      cases k with
      | zero => exact hfin_L1 hf
      | succ k => cases k with | zero => exact hfin_L1 hg | succ _ => exact hp68.2.2.2.2.2.2.1.1
    let f' : X → TINT_DEF_00015_ExtReal := fun x =>
      match f x, g x with | .finite r, .finite _ => .finite r | _, _ => .finite 0
    let g' : X → TINT_DEF_00015_ExtReal := fun x =>
      match f x, g x with | .finite _, .finite s => .finite s | _, _ => .finite 0
    have hf'_ae : TINT_DEF_00058_DaniellAE D (fun x => f' x = f x) :=
      hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
        by_contra hnot; simp at hnot
        obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hnot
        apply hx; dsimp [f']; rw [hr, hs]) hN
    have hg'_ae : TINT_DEF_00058_DaniellAE D (fun x => g' x = g x) :=
      hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
        by_contra hnot; simp at hnot
        obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hnot
        apply hx; dsimp [g']; rw [hr, hs]) hN
    have hf' := hae_inv hf hf'_ae
    have hg' := hae_inv hg hg'_ae
    have hsum_eq : TINT_DEF_00028_l1Add f g = fun x => extAddD (f' x) (g' x) := by
      funext x; unfold TINT_DEF_00028_l1Add; dsimp [f', g']
      cases f x <;> cases g x <;> simp [extAddD]
    rw [hsum_eq]
    have hdef_fg' : ∀ x, TINT_DEF_00015_AddDefined (f' x) (g' x) := fun x => by
      dsimp [f', g']; cases f x <;> cases g x <;> trivial
    have hsand_sum : ∀ ε > 0, ∃ v ∈ TINT_DEF_00057_DownCone D, ∃ u ∈ TINT_DEF_00057_UpCone D,
        ∃ rv ru : ℝ, TINT_DEF_00057_downIntegral D v = .finite rv ∧
          TINT_DEF_00057_upIntegral D u = .finite ru ∧
          (∀ x, v x ≤ extAddD (f' x) (g' x) ∧ extAddD (f' x) (g' x) ≤ u x) ∧
          ru - rv < ε ∧
          rv ≤ TINT_DEF_00058_daniellIntegral D f + TINT_DEF_00058_daniellIntegral D g ∧
          TINT_DEF_00058_daniellIntegral D f + TINT_DEF_00058_daniellIntegral D g ≤ ru := by
      intro ε hε
      obtain ⟨v₁, hv₁, u₁, hu₁, rv₁, ru₁, hIv₁, hIu₁, hbd₁, hgap₁⟩ := (hsand f').mp hf'.1 (ε / 2) (by linarith)
      obtain ⟨v₂, hv₂, u₂, hu₂, rv₂, ru₂, hIv₂, hIu₂, hbd₂, hgap₂⟩ := (hsand g').mp hg'.1 (ε / 2) (by linarith)
      have hnv₁ := upCone_ne_negInf D hv₁; have hnv₂ := upCone_ne_negInf D hv₂
      have hnu₁ := upCone_ne_negInf D hu₁; have hnu₂ := upCone_ne_negInf D hu₂
      have hf'eq := upperIntegral_eq_daniellIntegral hf'.1
      have hg'eq := upperIntegral_eq_daniellIntegral hg'.1
      have h1lo : rv₁ ≤ TINT_DEF_00058_daniellIntegral D f' := by
        have h : TINT_DEF_00015_ExtReal.finite rv₁ ≤ TINT_DEF_00058_lowerIntegral D f' := by
          rw [lowerIntegral_eq_extSup_downCone D f', ← hIv₁]; exact le_extSup' ⟨v₁, hv₁, fun x => (hbd₁ x).1, rfl⟩
        rw [hf'eq.2] at h; exact h
      have h1up : TINT_DEF_00058_daniellIntegral D f' ≤ ru₁ := by
        have h : TINT_DEF_00058_upperIntegral D f' ≤ .finite ru₁ := by
          rw [← hIu₁]; exact extInf_le' ⟨u₁, hu₁, fun x => (hbd₁ x).2, rfl⟩
        rw [hf'eq.1] at h; exact h
      have h2lo : rv₂ ≤ TINT_DEF_00058_daniellIntegral D g' := by
        have h : TINT_DEF_00015_ExtReal.finite rv₂ ≤ TINT_DEF_00058_lowerIntegral D g' := by
          rw [lowerIntegral_eq_extSup_downCone D g', ← hIv₂]; exact le_extSup' ⟨v₂, hv₂, fun x => (hbd₂ x).1, rfl⟩
        rw [hg'eq.2] at h; exact h
      have h2up : TINT_DEF_00058_daniellIntegral D g' ≤ ru₂ := by
        have h : TINT_DEF_00058_upperIntegral D g' ≤ .finite ru₂ := by
          rw [← hIu₂]; exact extInf_le' ⟨u₂, hu₂, fun x => (hbd₂ x).2, rfl⟩
        rw [hg'eq.1] at h; exact h
      refine ⟨fun x => extAddD (v₁ x) (v₂ x), (hdn.2.2.1 hv₁ hv₂ le_rfl).1,
        fun x => extAddD (u₁ x) (u₂ x), (hup.2.2.2.1 hu₁ hu₂ le_rfl).1,
        rv₁ + rv₂, ru₁ + ru₂,
        by rw [(hdn.2.2.1 hv₁ hv₂ le_rfl).2.1, hIv₁, hIv₂]; rfl,
        by rw [(hup.2.2.2.1 hu₁ hu₂ le_rfl).2.1, hIu₁, hIu₂]; rfl,
        fun x => ⟨extAddD_mono (hbd₁ x).1 (hbd₂ x).1
            (addDefined_of_ne_posInf (fun h => hnv₁.1 x (by rw [h]; rfl)) (fun h => hnv₂.1 x (by rw [h]; rfl))) (hdef_fg' x),
          extAddD_mono (hbd₁ x).2 (hbd₂ x).2 (hdef_fg' x) (addDefined_of_ne_negInf (hnu₁.1 x) (hnu₂.1 x))⟩,
        by linarith, by linarith [hf'.2, hg'.2], by linarith [hf'.2, hg'.2]⟩
    have hmem : (fun x => extAddD (f' x) (g' x)) ∈ TINT_DEF_00058_DaniellL1 D :=
      (hsand _).mpr fun ε hε => by
        obtain ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, hgap, _, _⟩ := hsand_sum ε hε
        exact ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, hgap⟩
    refine ⟨hmem, ?_⟩
    by_contra hne
    let ε := |TINT_DEF_00058_daniellIntegral D (fun x => extAddD (f' x) (g' x)) -
        (TINT_DEF_00058_daniellIntegral D f + TINT_DEF_00058_daniellIntegral D g)|
    have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, hgap, hlo_fg, hup_fg⟩ := hsand_sum ε hε
    have hs_eq := upperIntegral_eq_daniellIntegral hmem
    have h1 : rv ≤ TINT_DEF_00058_daniellIntegral D (fun x => extAddD (f' x) (g' x)) := by
      have h : TINT_DEF_00015_ExtReal.finite rv ≤ TINT_DEF_00058_lowerIntegral D (fun x => extAddD (f' x) (g' x)) := by
        rw [lowerIntegral_eq_extSup_downCone D, ← hIv]; exact le_extSup' ⟨v, hv, fun x => (hbd x).1, rfl⟩
      rw [hs_eq.2] at h; exact h
    have h2 : TINT_DEF_00058_daniellIntegral D (fun x => extAddD (f' x) (g' x)) ≤ ru := by
      have h : TINT_DEF_00058_upperIntegral D (fun x => extAddD (f' x) (g' x)) ≤ .finite ru := by
        rw [← hIu]; exact extInf_le' ⟨u, hu, fun x => (hbd x).2, rfl⟩
      rw [hs_eq.1] at h; exact h
    have habs : |TINT_DEF_00058_daniellIntegral D (fun x => extAddD (f' x) (g' x)) -
        (TINT_DEF_00058_daniellIntegral D f + TINT_DEF_00058_daniellIntegral D g)| < ε :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    exact lt_irrefl ε habs
  have hmono_L1 : ∀ {f g : X → TINT_DEF_00015_ExtReal},
      f ∈ TINT_DEF_00058_DaniellL1 D → g ∈ TINT_DEF_00058_DaniellL1 D →
      TINT_DEF_00058_DaniellAE D (fun x => f x ≤ g x) →
      TINT_DEF_00058_daniellIntegral D f ≤ TINT_DEF_00058_daniellIntegral D g := by
    intro f g hf hg hle
    let f' : X → TINT_DEF_00015_ExtReal := fun x => min (f x) (g x)
    have hf'_ae : TINT_DEF_00058_DaniellAE D (fun x => f' x = f x) :=
      hp68.2.2.2.2.2.2.1.2.1 (fun x hx hle' => hx (min_eq_left hle')) hle
    have hf' := hae_inv hf hf'_ae
    rw [← hf'.2]
    have h1 := (hp68.2.2.1 (fun x => min_le_right (f x) (g x))).1
    rw [(upperIntegral_eq_daniellIntegral hf'.1).1, (upperIntegral_eq_daniellIntegral hg).1] at h1
    exact h1
  refine ⟨hsand, hae_inv, ?_, ?_⟩
  · intro f g α β hf hg
    have hfp := hpos_L1 hf
    have ⟨hfn, hfa⟩ := habs_L1 hf
    have hfin := hfin_L1 hf
    have hlin := hadd_L1 (hsmul_L1 α hf).1 (hsmul_L1 β hg).1
    have hlin_val : TINT_DEF_00058_daniellIntegral D
        (TINT_DEF_00028_l1Add (fun x => extSmul α (f x)) (fun x => extSmul β (g x))) =
        α * TINT_DEF_00058_daniellIntegral D f + β * TINT_DEF_00058_daniellIntegral D g := by
      rw [hlin.2, (hsmul_L1 α hf).2, (hsmul_L1 β hg).2]
    -- max f g y min f g: por igualdad I-c.t.p. con g +_I (f -_I g)⁺
    have hneg_g : (fun x => -g x) ∈ TINT_DEF_00058_DaniellL1 D := by
      have h1 := (hsmul_L1 (-1) hg).1
      have hEq : (fun x => extSmul (-1) (g x)) = fun x => -g x := funext fun x => extSmul_neg_one (g x)
      rwa [hEq] at h1
    have hsub_mem : TINT_DEF_00028_l1Sub f g ∈ TINT_DEF_00058_DaniellL1 D :=
      (hadd_L1 hf hneg_g).1
    have hmax_mem : (fun x => max (f x) (g x)) ∈ TINT_DEF_00058_DaniellL1 D := by
      have hcand := (hadd_L1 hg (hpos_L1 hsub_mem)).1
      refine (hae_inv hcand ?_).1
      have hN : TINT_DEF_00058_IsDaniellNull D
          ({ x | ¬ ∃ r : ℝ, f x = .finite r } ∪ { x | ¬ ∃ r : ℝ, g x = .finite r }) := by
        let S : ℕ → Set X := fun k => match k with
          | 0 => { x | ¬ ∃ r : ℝ, f x = .finite r }
          | 1 => { x | ¬ ∃ r : ℝ, g x = .finite r }
          | _ => ∅
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
          rcases hx with hx | hx
          · exact Set.mem_iUnion.mpr ⟨0, hx⟩
          · exact Set.mem_iUnion.mpr ⟨1, hx⟩) (hp68.2.2.2.2.2.2.1.2.2 S fun k => by
          cases k with | zero => exact hfin | succ k => cases k with | zero => exact hfin_L1 hg | succ _ => exact hp68.2.2.2.2.2.2.1.1)
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
      by_contra hnot; simp at hnot
      obtain ⟨⟨rf, hrf⟩, ⟨rg, hrg⟩⟩ := hnot
      apply hx
      have hsub_eq : TINT_DEF_00028_l1Sub f g x = .finite (rf + -rg) := by
        unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add; dsimp only; rw [hrf, hrg]; rfl
      have hpos_eq : extPos (TINT_DEF_00028_l1Sub f g) x = .finite (max (rf + -rg) 0) := by
        unfold extPos; rw [hsub_eq]
        rcases le_total (rf + -rg) 0 with h | h
        · rw [max_eq_right (show TINT_DEF_00015_ExtReal.finite (rf + -rg) ≤ .finite 0 from h), max_eq_right h]
        · rw [max_eq_left (show TINT_DEF_00015_ExtReal.finite 0 ≤ .finite (rf + -rg) from h), max_eq_left h]
      unfold TINT_DEF_00028_l1Add; rw [hrf, hrg, hpos_eq]
      rcases le_total rg rf with h | h
      · rw [max_eq_left (show TINT_DEF_00015_ExtReal.finite rg ≤ .finite rf from h),
            max_eq_left (show (0 : ℝ) ≤ rf + -rg by linarith)]; congr 1; ring
      · rw [max_eq_right (show TINT_DEF_00015_ExtReal.finite rf ≤ .finite rg from h),
            max_eq_right (show rf + -rg ≤ 0 by linarith)]; congr 1; ring
    have hmin_mem : (fun x => min (f x) (g x)) ∈ TINT_DEF_00058_DaniellL1 D := by
      have hcand := (hadd_L1 hf (hsmul_L1 (-1) (hpos_L1 hsub_mem)).1).1
      refine (hae_inv hcand ?_).1
      have hN : TINT_DEF_00058_IsDaniellNull D
          ({ x | ¬ ∃ r : ℝ, f x = .finite r } ∪ { x | ¬ ∃ r : ℝ, g x = .finite r }) := by
        let S : ℕ → Set X := fun k => match k with
          | 0 => { x | ¬ ∃ r : ℝ, f x = .finite r }
          | 1 => { x | ¬ ∃ r : ℝ, g x = .finite r }
          | _ => ∅
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
          rcases hx with hx | hx
          · exact Set.mem_iUnion.mpr ⟨0, hx⟩
          · exact Set.mem_iUnion.mpr ⟨1, hx⟩) (hp68.2.2.2.2.2.2.1.2.2 S fun k => by
          cases k with | zero => exact hfin | succ k => cases k with | zero => exact hfin_L1 hg | succ _ => exact hp68.2.2.2.2.2.2.1.1)
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
      by_contra hnot; simp at hnot
      obtain ⟨⟨rf, hrf⟩, ⟨rg, hrg⟩⟩ := hnot
      apply hx
      have hsub_eq : TINT_DEF_00028_l1Sub f g x = .finite (rf + -rg) := by
        unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add; dsimp only; rw [hrf, hrg]; rfl
      have hpos_eq : extPos (TINT_DEF_00028_l1Sub f g) x = .finite (max (rf + -rg) 0) := by
        unfold extPos; rw [hsub_eq]
        rcases le_total (rf + -rg) 0 with h | h
        · rw [max_eq_right (show TINT_DEF_00015_ExtReal.finite (rf + -rg) ≤ .finite 0 from h), max_eq_right h]
        · rw [max_eq_left (show TINT_DEF_00015_ExtReal.finite 0 ≤ .finite (rf + -rg) from h), max_eq_left h]
      unfold TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
      dsimp only
      rw [hrf, hrg, hpos_eq]
      rcases le_total rg rf with h | h
      · rw [min_eq_right (show TINT_DEF_00015_ExtReal.finite rg ≤ .finite rf from h),
            max_eq_left (show (0 : ℝ) ≤ rf + -rg by linarith)]; congr 1; ring
      · rw [min_eq_left (show TINT_DEF_00015_ExtReal.finite rf ≤ .finite rg from h),
            max_eq_right (show rf + -rg ≤ 0 by linarith)]; congr 1; ring
    have htri : |TINT_DEF_00058_daniellIntegral D f| ≤ TINT_DEF_00058_daniellIntegral D (extAbsE f) := by
      have h1 : TINT_DEF_00058_daniellIntegral D f ≤ TINT_DEF_00058_daniellIntegral D (extAbsE f) :=
        hmono_L1 hf hfa (hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
          exfalso; apply hx
          unfold extAbsE; cases f x with
          | negInf => exact TINT_DEF_00015_ExtReal.negInf_le _
          | posInf => exact le_rfl
          | finite r => exact le_abs_self r) hp68.2.2.2.2.2.2.1.1)
      have hneg_fa := hsmul_L1 (-1) hfa
      have h2 : TINT_DEF_00058_daniellIntegral D (fun x => extSmul (-1) (extAbsE f x)) ≤
          TINT_DEF_00058_daniellIntegral D f :=
        hmono_L1 hneg_fa.1 hf (hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
          exfalso; apply hx
          rw [extSmul_neg_one]
          unfold extAbsE
          cases f x with
          | negInf => exact le_rfl
          | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
          | finite r => show -(|r|) ≤ r; linarith [neg_abs_le r]) hp68.2.2.2.2.2.2.1.1)
      rw [hneg_fa.2] at h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    exact ⟨hfp, hfn, hfa, hfin, hlin.1, hlin_val, hmax_mem, hmin_mem, fun hle => hmono_L1 hf hg hle, htri⟩
  -- (4) Densidad de ℰ en ℒ¹(I)
  · intro f hf ε hε
    obtain ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, hgap⟩ := (hsand f).mp hf (ε / 2) (by linarith)
    have hu_mem : u ∈ TINT_DEF_00057_UpCone D := hu
    obtain ⟨φseq, hφmem, hφinc, hφrepr⟩ := hu
    have hIu_sup : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (D.integral (φseq n))) =
        .finite ru := by
      rw [← upIntegral_eq_of_repr D hφmem hφinc hφrepr, hIu]
    obtain ⟨_, ⟨N, rfl⟩, hNlt⟩ := exists_lt_of_lt_extSup'
      (show TINT_DEF_00015_ExtReal.finite (ru - ε / 2) <
        TINT_PRO_00023_extSup (Set.range fun n => .finite (D.integral (φseq n))) by
          rw [hIu_sup]; show ru - ε / 2 < ru; linarith)
    let φ := φseq N
    have hφ : φ ∈ D.lattice.carrier := hφmem N
    have hφ_le_u : ∀ x, ofRealFun φ x ≤ u x := fun x => by
      rw [hφrepr x]; exact le_extSup' ⟨N, rfl⟩
    have hu_L1 : u ∈ TINT_DEF_00058_DaniellL1 D :=
      (hp68.1 hu_mem).2 (by rw [hIu]; trivial) |>.1
    have hu_val : TINT_DEF_00058_daniellIntegral D u = ru := by
      unfold TINT_DEF_00058_daniellIntegral; rw [(hp68.1 hu_mem).1, hIu]; rfl
    have hφ_L1 : ofRealFun φ ∈ TINT_DEF_00058_DaniellL1 D :=
      (hp68.1 (hup.2.1 hφ).1).2 (by rw [(hup.2.1 hφ).2]; trivial) |>.1
    have hφ_val : TINT_DEF_00058_daniellIntegral D (ofRealFun φ) = D.integral φ := by
      unfold TINT_DEF_00058_daniellIntegral; rw [(hp68.1 (hup.2.1 hφ).1).1, (hup.2.1 hφ).2]; rfl
    have hneg_f : (fun x => -f x) ∈ TINT_DEF_00058_DaniellL1 D := by
      have h1 := (hsmul_L1 (-1) hf).1
      have hEq : (fun x => extSmul (-1) (f x)) = fun x => -f x := funext fun x => extSmul_neg_one (f x)
      rwa [hEq] at h1
    have hneg_φ : (fun x => -ofRealFun φ x) ∈ TINT_DEF_00058_DaniellL1 D := by
      have h1 := (hsmul_L1 (-1) hφ_L1).1
      have hEq : (fun x => extSmul (-1) (ofRealFun φ x)) = fun x => -ofRealFun φ x := by
        funext x; unfold extSmul ofRealFun TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
        show TINT_DEF_00015_ExtReal.finite ((-1 : ℝ) * φ x) = .finite (-φ x); ring_nf
      rwa [hEq] at h1
    have huf := hadd_L1 hu_L1 hneg_f
    have huφ := hadd_L1 hu_L1 hneg_φ
    have hfφ := hadd_L1 hf hneg_φ
    have hsum_rhs := hadd_L1 huf.1 huφ.1
    have hdom_ae : TINT_DEF_00058_DaniellAE D (fun x =>
        extAbsE (TINT_DEF_00028_l1Sub f (ofRealFun φ)) x ≤
          TINT_DEF_00028_l1Add (TINT_DEF_00028_l1Sub u f) (TINT_DEF_00028_l1Sub u (ofRealFun φ)) x) := by
      have hN : TINT_DEF_00058_IsDaniellNull D
          ({ x | ¬ ∃ r : ℝ, u x = .finite r } ∪ { x | ¬ ∃ r : ℝ, f x = .finite r }) := by
        let S : ℕ → Set X := fun k => match k with
          | 0 => { x | ¬ ∃ r : ℝ, u x = .finite r }
          | 1 => { x | ¬ ∃ r : ℝ, f x = .finite r }
          | _ => ∅
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
          rcases hx with hx | hx
          · exact Set.mem_iUnion.mpr ⟨0, hx⟩
          · exact Set.mem_iUnion.mpr ⟨1, hx⟩) (hp68.2.2.2.2.2.2.1.2.2 S fun k => by
          cases k with | zero => exact hfin_L1 hu_L1 | succ k => cases k with | zero => exact hfin_L1 hf | succ _ => exact hp68.2.2.2.2.2.2.1.1)
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
      by_contra hnot; simp at hnot
      obtain ⟨⟨ru', hru'⟩, ⟨rf', hrf'⟩⟩ := hnot
      apply hx
      have hle1 : rf' ≤ ru' := by have := (hbd x).2; rw [hrf', hru'] at this; exact this
      have hle2 : φ x ≤ ru' := by have := hφ_le_u x; rw [hru'] at this; exact this
      unfold extAbsE TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add ofRealFun
      dsimp only
      rw [hrf', hru']
      show |rf' + -φ x| ≤ (ru' + -rf') + (ru' + -φ x)
      rw [abs_le]; constructor <;> linarith
    have hle_int := hmono_L1 (habs_L1 hfφ.1).2 hsum_rhs.1 hdom_ae
    have hneg_val_f : TINT_DEF_00058_daniellIntegral D (fun x => -f x) = -TINT_DEF_00058_daniellIntegral D f := by
      have h1 := (hsmul_L1 (-1) hf).2
      have hEq : (fun x => extSmul (-1) (f x)) = fun x => -f x := funext fun x => extSmul_neg_one (f x)
      rw [hEq] at h1; linarith
    have hneg_val_φ : TINT_DEF_00058_daniellIntegral D (fun x => -ofRealFun φ x) = -D.integral φ := by
      have h1 := (hsmul_L1 (-1) hφ_L1).2
      have hEq : (fun x => extSmul (-1) (ofRealFun φ x)) = fun x => -ofRealFun φ x := by
        funext x; unfold extSmul ofRealFun TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
        show TINT_DEF_00015_ExtReal.finite ((-1 : ℝ) * φ x) = .finite (-φ x); ring_nf
      rw [hEq, hφ_val] at h1; linarith
    have hrv_le_f : rv ≤ TINT_DEF_00058_daniellIntegral D f := by
      have h : TINT_DEF_00015_ExtReal.finite rv ≤ TINT_DEF_00058_lowerIntegral D f := by
        rw [lowerIntegral_eq_extSup_downCone D f, ← hIv]; exact le_extSup' ⟨v, hv, fun x => (hbd x).1, rfl⟩
      rw [(upperIntegral_eq_daniellIntegral hf).2] at h; exact h
    rw [hsum_rhs.2, huf.2, huφ.2, hu_val, hneg_val_f, hneg_val_φ] at hle_int
    change TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub f (ofRealFun φ))) ≤ _ at hle_int
    have hNlt' : ru - ε / 2 < D.integral φ := hNlt
    exact ⟨φ, hφ, by linarith⟩

/-! ### `TINT-THM-00081` (§15.4.2, `AC_omega`): Teorema de convergencia monótona de Daniell -/

/-- `TINT-THM-00081` (`AC_omega`): Teorema de convergencia monótona de Daniell (Beppo Levi
funcional), versión de sucesiones crecientes `I`-c.t.p. y versión de series no negativas. -/
theorem TINT_THM_00081_daniell_mct {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    -- (1) Sucesiones crecientes I-c.t.p.
    (∀ (f : ℕ → X → TINT_DEF_00015_ExtReal) (F : X → TINT_DEF_00015_ExtReal),
      (∀ n, f n ∈ TINT_DEF_00058_DaniellL1 D) →
      (∀ n, TINT_DEF_00058_DaniellAE D (fun x => f n x ≤ f (n + 1) x)) →
      TINT_DEF_00058_DaniellAE D (fun x => F x = TINT_PRO_00023_extSup (Set.range fun n => f n x)) →
      (∃ M : ℝ, ∀ n, TINT_DEF_00058_daniellIntegral D (f n) ≤ M) →
      F ∈ TINT_DEF_00058_DaniellL1 D ∧
      Tendsto (fun n => TINT_DEF_00058_daniellIntegral D (f n)) atTop
        (nhds (TINT_DEF_00058_daniellIntegral D F))) ∧
    -- (2) Series no negativas
    (∀ (g : ℕ → X → TINT_DEF_00015_ExtReal),
      (∀ k, g k ∈ TINT_DEF_00058_DaniellL1 D) →
      (∀ k, TINT_DEF_00058_DaniellAE D (fun x => TINT_DEF_00015_ExtReal.finite 0 ≤ g k x)) →
      (∃ M : ℝ, ∀ m : ℕ, ∑ k ∈ Finset.range m, TINT_DEF_00058_daniellIntegral D (g k) ≤ M) →
      extSeriesNN (fun k x => extPos (g k) x) ∈ TINT_DEF_00058_DaniellL1 D ∧
      HasSum (fun k => TINT_DEF_00058_daniellIntegral D (g k))
        (TINT_DEF_00058_daniellIntegral D (extSeriesNN (fun k x => extPos (g k) x)))) := by
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have hup := TINT_PRO_00067_upCone_props D
  -- Parte (1): MCT
  have hmct : ∀ (f : ℕ → X → TINT_DEF_00015_ExtReal) (F : X → TINT_DEF_00015_ExtReal),
      (∀ n, f n ∈ TINT_DEF_00058_DaniellL1 D) →
      (∀ n, TINT_DEF_00058_DaniellAE D (fun x => f n x ≤ f (n + 1) x)) →
      TINT_DEF_00058_DaniellAE D (fun x => F x = TINT_PRO_00023_extSup (Set.range fun n => f n x)) →
      (∃ M : ℝ, ∀ n, TINT_DEF_00058_daniellIntegral D (f n) ≤ M) →
      F ∈ TINT_DEF_00058_DaniellL1 D ∧
      Tendsto (fun n => TINT_DEF_00058_daniellIntegral D (f n)) atTop
        (nhds (TINT_DEF_00058_daniellIntegral D F)) := by
    intro f F hf hinc hlim ⟨M, hM⟩
    classical
    -- Reunimos todos los conjuntos excepcionales en un único conjunto I-nulo N
    let Nseq : ℕ → Set X := fun k => match k with
      | 0 => { x | ¬ F x = TINT_PRO_00023_extSup (Set.range fun n => f n x) }
      | k + 1 =>
          if k % 2 = 0 then { x | ¬ ∃ r : ℝ, f (k / 2) x = .finite r }
          else { x | ¬ f (k / 2) x ≤ f (k / 2 + 1) x }
    have hN_null : TINT_DEF_00058_IsDaniellNull D (⋃ k, Nseq k) := by
      refine hp68.2.2.2.2.2.2.1.2.2 Nseq fun k => ?_
      cases k with
      | zero => exact hlim
      | succ k =>
        dsimp [Nseq]
        split_ifs
        · exact (h80.2.2.1 1 0 (hf (k / 2)) (hf (k / 2))).2.2.2.1
        · exact hinc (k / 2)
    set N := ⋃ k, Nseq k
    -- Limpiamos f_n y F poniendo 0 en N: obtenemos sucesión real finita puntual creciente
    let f' : ℕ → X → TINT_DEF_00015_ExtReal := fun n x => if x ∈ N then .finite 0 else f n x
    have hf'_ae : ∀ n, TINT_DEF_00058_DaniellAE D (fun x => f' n x = f n x) := fun n =>
      hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
        by_contra hnot; apply hx; dsimp [f']; rw [if_neg hnot]) hN_null
    have hf'_L1 : ∀ n, f' n ∈ TINT_DEF_00058_DaniellL1 D ∧
        TINT_DEF_00058_daniellIntegral D (f' n) = TINT_DEF_00058_daniellIntegral D (f n) :=
      fun n => h80.2.1 (hf n) (hf'_ae n)
    have hf'_fin : ∀ n x, ∃ r : ℝ, f' n x = .finite r := fun n x => by
      dsimp [f']
      by_cases hx : x ∈ N
      · rw [if_pos hx]; exact ⟨0, rfl⟩
      · rw [if_neg hx]
        have hnot : x ∉ Nseq (2 * n + 1) := fun hm => hx (Set.mem_iUnion.mpr ⟨2 * n + 1, hm⟩)
        dsimp [Nseq] at hnot
        have hev : (2 * n) % 2 = 0 := by omega
        have hdiv : (2 * n) / 2 = n := by omega
        rw [if_pos hev, hdiv] at hnot
        exact not_not.mp hnot
    have hf'_inc : ∀ n x, f' n x ≤ f' (n + 1) x := fun n x => by
      dsimp [f']
      by_cases hx : x ∈ N
      · rw [if_pos hx, if_pos hx]
      · rw [if_neg hx, if_neg hx]
        have hnot : x ∉ Nseq (2 * n + 2) := fun hm => hx (Set.mem_iUnion.mpr ⟨2 * n + 2, hm⟩)
        dsimp [Nseq] at hnot
        have hodd : ¬ (2 * n + 1) % 2 = 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        rw [if_neg hodd, hdiv] at hnot
        exact not_not.mp hnot
    let F' : X → TINT_DEF_00015_ExtReal := fun x => TINT_PRO_00023_extSup (Set.range fun n => f' n x)
    have hF'_ae : TINT_DEF_00058_DaniellAE D (fun x => F x = F' x) :=
      hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
        by_contra hnot; apply hx
        have h0 : x ∉ Nseq 0 := fun hm => hnot (Set.mem_iUnion.mpr ⟨0, hm⟩)
        have hFx : F x = TINT_PRO_00023_extSup (Set.range fun n => f n x) := not_not.mp h0
        dsimp [F']; rw [hFx]
        congr 1; ext y; simp only [Set.mem_range]
        exact ⟨fun ⟨n, hn⟩ => ⟨n, by dsimp [f']; rw [if_neg hnot]; exact hn⟩,
               fun ⟨n, hn⟩ => ⟨n, by dsimp [f'] at hn; rw [if_neg hnot] at hn; exact hn⟩⟩) hN_null
    -- Reducción telescópica g_k := f' (k + 1) - f' k ≥ 0
    let d : ℕ → X → TINT_DEF_00015_ExtReal := fun k => TINT_DEF_00028_l1Sub (f' (k + 1)) (f' k)
    have hd_L1 : ∀ k, d k ∈ TINT_DEF_00058_DaniellL1 D ∧
        TINT_DEF_00058_daniellIntegral D (d k) =
          TINT_DEF_00058_daniellIntegral D (f (k + 1)) - TINT_DEF_00058_daniellIntegral D (f k) := by
      intro k
      have hlin := h80.2.2.1 1 (-1) (hf'_L1 (k + 1)).1 (hf'_L1 k).1
      have hEq : TINT_DEF_00028_l1Add (fun x => extSmul 1 (f' (k + 1) x)) (fun x => extSmul (-1) (f' k x)) = d k := by
        funext x; obtain ⟨r1, hr1⟩ := hf'_fin (k + 1) x; obtain ⟨r0, hr0⟩ := hf'_fin k x
        unfold d TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
        dsimp only
        rw [hr1, hr0]; show TINT_DEF_00015_ExtReal.finite (1 * r1 + (-1) * r0) = .finite (r1 + -r0); ring_nf
      rw [hEq] at hlin
      exact ⟨hlin.2.2.2.2.1, by rw [hlin.2.2.2.2.2.1, (hf'_L1 (k + 1)).2, (hf'_L1 k).2]; ring⟩
    have hd_nn : ∀ k x, TINT_DEF_00015_ExtReal.finite 0 ≤ d k x := fun k x => by
      obtain ⟨r1, hr1⟩ := hf'_fin (k + 1) x; obtain ⟨r0, hr0⟩ := hf'_fin k x
      have hle : r0 ≤ r1 := by have := hf'_inc k x; rw [hr0, hr1] at this; exact this
      unfold d TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add; dsimp only; rw [hr1, hr0]
      show (0 : ℝ) ≤ r1 + -r0; linarith
    -- Sucesión de integrales Î(f_n) es creciente y acotada por M, luego converge a L := sup_n Î(f_n)
    have hI_mono : Monotone (fun n => TINT_DEF_00058_daniellIntegral D (f n)) :=
      monotone_nat_of_le_succ fun n => (h80.2.2.1 1 0 (hf n) (hf (n + 1))).2.2.2.2.2.2.2.2.1 (hinc n)
    have hI_bdd : BddAbove (Set.range fun n => TINT_DEF_00058_daniellIntegral D (f n)) :=
      ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
    set L := sSup (Set.range fun n => TINT_DEF_00058_daniellIntegral D (f n))
    have hI_tend : Tendsto (fun n => TINT_DEF_00058_daniellIntegral D (f n)) atTop (nhds L) :=
      tendsto_atTop_ciSup hI_mono hI_bdd
    -- Cotas: L ≤ I̲(F') ≤ Ī(F') ≤ L
    have hL_le_lo : TINT_DEF_00015_ExtReal.finite L ≤ TINT_DEF_00058_lowerIntegral D F' := by
      have hle_n : ∀ n, TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (f n)) ≤
          TINT_DEF_00058_lowerIntegral D F' := fun n => by
        rw [← (hf'_L1 n).2, ← (upperIntegral_eq_daniellIntegral (hf'_L1 n).1).2]
        exact (hp68.2.2.1 fun x => le_extSup' (A := Set.range fun k => f' k x) ⟨n, rfl⟩).2
      cases hlo : TINT_DEF_00058_lowerIntegral D F' with
      | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
      | negInf =>
        exfalso; have := hle_n 0; rw [hlo] at this; exact this
      | finite rlo =>
        show L ≤ rlo
        exact csSup_le ⟨TINT_DEF_00058_daniellIntegral D (f 0), 0, rfl⟩
          (by rintro _ ⟨n, rfl⟩; have := hle_n n; rw [hlo] at this; exact this)
    have hF'_le_ser : ∀ x, F' x ≤ extAddD (f' 0 x) (extSeriesNN d x) := by
      intro x
      refine extSup_le' ?_
      rintro _ ⟨n, rfl⟩
      have htel : f' n x = extAddD (f' 0 x) (partialSumExt (fun k => d k x) n) := by
        induction n with
        | zero => rw [partialSumExt, extAddD_zero_right]
        | succ k ih =>
          obtain ⟨r0, hr0⟩ := hf'_fin 0 x
          obtain ⟨rk, hrk⟩ := hf'_fin k x
          obtain ⟨rk1, hrk1⟩ := hf'_fin (k + 1) x
          have hdk : d k x = .finite (rk1 + -rk) := by
            unfold d TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add; dsimp only; rw [hrk1, hrk]; rfl
          have hacc : partialSumExt (fun j => d j x) k = .finite (rk - r0) := by
            rw [hr0, hrk] at ih
            cases hA : partialSumExt (fun j => d j x) k with
            | negInf => rw [hA] at ih; exact False.elim (by cases ih)
            | posInf => rw [hA] at ih; exact False.elim (by cases ih)
            | finite s => rw [hA, extAddD_finite] at ih; injection ih with h; congr 1; linarith
          simp only [partialSumExt]
          rw [hrk1, hr0, hacc, hdk, extAddD_finite, extAddD_finite]; congr 1; ring
      dsimp only
      rw [htel]
      obtain ⟨r0, hr0⟩ := hf'_fin 0 x
      rw [hr0]
      have hne1 : partialSumExt (fun k => d k x) n ≠ .negInf := by
        intro h; have hge := partialSum_extAddD_mono (fun k => hd_nn k x) (Nat.zero_le n); rw [h] at hge; exact hge
      have hne2 : extSeriesNN d x ≠ .negInf := fun h => by
        have hge : TINT_DEF_00015_ExtReal.finite 0 ≤ extSeriesNN d x :=
          le_extSup' (A := Set.range fun m => partialSumExt (fun k => d k x) m) ⟨0, rfl⟩
        rw [h] at hge; exact hge
      exact extAddD_mono (le_refl _)
        (le_extSup' (A := Set.range fun m => partialSumExt (fun k => d k x) m) ⟨n, rfl⟩)
        (addDefined_of_ne_negInf (by simp) hne1) (addDefined_of_ne_negInf (by simp) hne2)
    have hup_ser_le : TINT_DEF_00058_upperIntegral D (extSeriesNN d) ≤
        .finite (L - TINT_DEF_00058_daniellIntegral D (f 0)) := by
      refine le_trans (hp68.2.2.2.2.2.1 d hd_nn) (extSup_le' ?_)
      rintro _ ⟨m, rfl⟩
      dsimp only
      have hpart : partialSumExt (fun k => TINT_DEF_00058_upperIntegral D (d k)) m =
          .finite (TINT_DEF_00058_daniellIntegral D (f m) - TINT_DEF_00058_daniellIntegral D (f 0)) := by
        induction m with
        | zero => simp [partialSumExt]
        | succ k ih =>
          simp only [partialSumExt]
          rw [ih, (upperIntegral_eq_daniellIntegral (hd_L1 k).1).1, (hd_L1 k).2, extAddD_finite]
          congr 1; ring
      rw [hpart]
      show TINT_DEF_00058_daniellIntegral D (f m) - TINT_DEF_00058_daniellIntegral D (f 0) ≤
        L - TINT_DEF_00058_daniellIntegral D (f 0)
      linarith [le_csSup hI_bdd ⟨m, rfl⟩]
    have hup_F'_le : TINT_DEF_00058_upperIntegral D F' ≤ .finite L := by
      have hdef_x : ∀ x, TINT_DEF_00015_AddDefined (f' 0 x) (extSeriesNN d x) := fun x => by
        obtain ⟨r0, hr0⟩ := hf'_fin 0 x; rw [hr0]
        have hne : extSeriesNN d x ≠ .negInf := fun h => by
          have hge : TINT_DEF_00015_ExtReal.finite 0 ≤ extSeriesNN d x :=
            le_extSup' (A := Set.range fun m => partialSumExt (fun k => d k x) m) ⟨0, rfl⟩
          rw [h] at hge; exact hge
        exact addDefined_of_ne_negInf (by simp) hne
      have hf0_up := (upperIntegral_eq_daniellIntegral (hf'_L1 0).1).1
      rw [(hf'_L1 0).2] at hf0_up
      have hdef_I : TINT_DEF_00015_AddDefined (TINT_DEF_00058_upperIntegral D (f' 0))
          (TINT_DEF_00058_upperIntegral D (extSeriesNN d)) := by
        rw [hf0_up]
        have hne : TINT_DEF_00058_upperIntegral D (extSeriesNN d) ≠ .negInf := fun h => by
          have h0 : TINT_DEF_00058_upperIntegral D (ofRealFun (fun _ => 0)) = .finite 0 := by
            rw [(hp68.1 (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]
          have hge : TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00058_upperIntegral D (extSeriesNN d) := by
            rw [← h0]; exact (hp68.2.2.1 fun x =>
              le_extSup' (A := Set.range fun m => partialSumExt (fun k => d k x) m) ⟨0, rfl⟩).1
          rw [h] at hge; exact hge
        exact addDefined_of_ne_negInf (by simp) hne
      have h1 := le_trans (hp68.2.2.1 hF'_le_ser).1 (hp68.2.2.2.2.1 hdef_x hdef_I)
      have h2 := extAddD_mono (le_of_eq hf0_up) hup_ser_le hdef_I trivial
      rw [extAddD_finite, add_sub_cancel] at h2
      exact le_trans h1 h2
    have hF'_L1 : F' ∈ TINT_DEF_00058_DaniellL1 D :=
      ⟨L, le_antisymm (le_trans (hp68.2.1 F') hup_F'_le) hL_le_lo,
          le_antisymm hup_F'_le (le_trans hL_le_lo (hp68.2.1 F'))⟩
    have hF'_val : TINT_DEF_00058_daniellIntegral D F' = L := by
      unfold TINT_DEF_00058_daniellIntegral
      rw [le_antisymm hup_F'_le (le_trans hL_le_lo (hp68.2.1 F'))]; rfl
    have hF_res := h80.2.1 hF'_L1 hF'_ae
    rw [hF'_val] at hF_res
    exact ⟨hF_res.1, by rw [hF_res.2]; exact hI_tend⟩
  -- Parte (2): Series no negativas
  refine ⟨hmct, fun g hg hgnn ⟨M, hM⟩ => ?_⟩
  let gp : ℕ → X → TINT_DEF_00015_ExtReal := fun k => extPos (g k)
  have hgp_ae : ∀ k, TINT_DEF_00058_DaniellAE D (fun x => gp k x = g k x) := fun k =>
    hp68.2.2.2.2.2.2.1.2.1 (fun x hx hle => hx (max_eq_left hle)) (hgnn k)
  have hgp_L1 : ∀ k, gp k ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D (gp k) = TINT_DEF_00058_daniellIntegral D (g k) :=
    fun k => h80.2.1 (hg k) (hgp_ae k)
  let S : ℕ → X → TINT_DEF_00015_ExtReal := fun m x =>
    partialSumExt (fun k => gp k x) m
  have hS_L1 : ∀ m, S m ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D (S m) =
        ∑ k ∈ Finset.range m, TINT_DEF_00058_daniellIntegral D (g k) := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h0eq : S 0 = ofRealFun (fun _ => 0) := rfl
      rw [h0eq]
      have h0 := (hp68.1 (hup.2.1 D.lattice.zero_mem).1).2
        (by rw [(hup.2.1 D.lattice.zero_mem).2, D.integral_zero]; trivial)
      refine ⟨h0.1, ?_⟩
      unfold TINT_DEF_00058_daniellIntegral
      rw [h0.2, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]; rfl
    | succ m ih =>
      have hadd := h80.2.2.1 1 1 ih.1 (hgp_L1 m).1
      have hsmul1 : ∀ f : X → TINT_DEF_00015_ExtReal, (fun x => extSmul 1 (f x)) = f :=
        fun f => funext fun x => extSmul_one (f x)
      rw [hsmul1, hsmul1] at hadd
      have hS_ae : TINT_DEF_00058_DaniellAE D (fun x => S (m + 1) x = TINT_DEF_00028_l1Add (S m) (gp m) x) := by
        have hN : TINT_DEF_00058_IsDaniellNull D
            ({ x | ¬ ∃ r : ℝ, S m x = .finite r } ∪ { x | ¬ ∃ r : ℝ, gp m x = .finite r }) := by
          let T : ℕ → Set X := fun k => match k with
            | 0 => { x | ¬ ∃ r : ℝ, S m x = .finite r }
            | 1 => { x | ¬ ∃ r : ℝ, gp m x = .finite r }
            | _ => ∅
          refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
            rcases hx with hx | hx
            · exact Set.mem_iUnion.mpr ⟨0, hx⟩
            · exact Set.mem_iUnion.mpr ⟨1, hx⟩) (hp68.2.2.2.2.2.2.1.2.2 T fun k => by
            cases k with
            | zero => exact (h80.2.2.1 1 0 ih.1 ih.1).2.2.2.1
            | succ k => cases k with
              | zero => exact (h80.2.2.1 1 0 (hgp_L1 m).1 (hgp_L1 m).1).2.2.2.1
              | succ _ => exact hp68.2.2.2.2.2.2.1.1)
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
        by_contra hnot; simp at hnot
        obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := hnot
        apply hx
        change extAddD (S m x) (gp m x) = TINT_DEF_00028_l1Add (S m) (gp m) x
        unfold TINT_DEF_00028_l1Add; rw [hr1, hr2]; rfl
      have hres := h80.2.1 hadd.2.2.2.2.1 hS_ae
      refine ⟨hres.1, ?_⟩
      rw [hres.2, hadd.2.2.2.2.2.1, one_mul, one_mul, ih.2, (hgp_L1 m).2, Finset.sum_range_succ]
  have hS_inc : ∀ m, TINT_DEF_00058_DaniellAE D (fun x => S m x ≤ S (m + 1) x) := fun m =>
    hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx (partialSum_extAddD_mono (fun k => le_max_right _ _) (Nat.le_succ m))))
      hp68.2.2.2.2.2.2.1.1
  have hS_mct := hmct S (extSeriesNN gp) (fun m => (hS_L1 m).1) hS_inc
    (hp68.2.2.2.2.2.2.1.2.1 (fun _ hx => False.elim (hx rfl)) hp68.2.2.2.2.2.2.1.1)
    ⟨M, fun m => by rw [(hS_L1 m).2]; exact hM m⟩
  refine ⟨hS_mct.1, ?_⟩
  have hIg_nn : ∀ k, 0 ≤ TINT_DEF_00058_daniellIntegral D (g k) := fun k => by
    have h0 := (hp68.1 (hup.2.1 D.lattice.zero_mem).1).2
      (by rw [(hup.2.1 D.lattice.zero_mem).2, D.integral_zero]; trivial)
    have h0_val : TINT_DEF_00058_daniellIntegral D (ofRealFun (fun _ => 0)) = 0 := by
      unfold TINT_DEF_00058_daniellIntegral; rw [h0.2, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]; rfl
    rw [← h0_val]
    exact (h80.2.2.1 1 0 h0.1 (hg k)).2.2.2.2.2.2.2.2.1 (hgnn k)
  have htend : Tendsto (fun m => ∑ k ∈ Finset.range m, TINT_DEF_00058_daniellIntegral D (g k))
      atTop (nhds (TINT_DEF_00058_daniellIntegral D (extSeriesNN gp))) := by
    simpa [fun m => (hS_L1 m).2] using hS_mct.2
  exact hasSum_iff_tendsto_nat_of_nonneg hIg_nn _ |>.mpr htend

/-! ### `TINT-COR-00026` (§15.4.3, `AC_omega`): Fatou, convergencia dominada y Riesz–Fischer -/

private noncomputable def tailInf {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal) (m : ℕ) :
    ℕ → X → TINT_DEF_00015_ExtReal
  | 0, x => f m x
  | k + 1, x => min (tailInf f m k x) (f (m + k + 1) x)

/-- `TINT-COR-00026` (Parte 1 — Lema de Fatou en `ℒ¹(I)`): si `g ≤ f_n` `I`-c.t.p. con
`g, f_n ∈ ℒ¹(I)` y `liminf_n Î(f_n) < +∞`, entonces `liminf_n f_n ∈ ℒ¹(I)` y
`Î(liminf_n f_n) ≤ liminf_n Î(f_n)`. -/
theorem TINT_COR_00026_daniell_fatou {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (f : ℕ → X → TINT_DEF_00015_ExtReal) (g : X → TINT_DEF_00015_ExtReal)
    (hf : ∀ n, f n ∈ TINT_DEF_00058_DaniellL1 D) (hg : g ∈ TINT_DEF_00058_DaniellL1 D)
    (hge : ∀ n, TINT_DEF_00058_DaniellAE D (fun x => g x ≤ f n x))
    (hliminf_bdd : ∃ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, TINT_DEF_00058_daniellIntegral D (f n) ≤ M) :
    extLimInf f ∈ TINT_DEF_00058_DaniellL1 D ∧
    TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (extLimInf f)) ≤
      TINT_PRO_00023_extSup (Set.range fun m : ℕ =>
        TINT_PRO_00023_extInf (Set.range fun j : ℕ =>
          TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (f (m + j))))) := by
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have hmct := (TINT_THM_00081_daniell_mct D).1
  -- Definimos las colas decrecientes h_m := inf_{j ≥ 0} f_{m + j}
  let tail : ℕ → ℕ → X → TINT_DEF_00015_ExtReal := tailInf f
  let h : ℕ → X → TINT_DEF_00015_ExtReal := fun m x =>
    TINT_PRO_00023_extInf (Set.range fun j : ℕ => f (m + j) x)
  have htail_L1 : ∀ m k, tail m k ∈ TINT_DEF_00058_DaniellL1 D := by
    intro m k; induction k with
    | zero => exact hf m
    | succ k ih => exact (h80.2.2.1 1 0 ih (hf (m + k + 1))).2.2.2.2.2.2.2.1
  have htail_dec : ∀ m k x, tail m (k + 1) x ≤ tail m k x := fun m k x => min_le_left _ _
  have htail_ge_g : ∀ m k, TINT_DEF_00058_DaniellAE D (fun x => g x ≤ tail m k x) := by
    intro m k; induction k with
    | zero => exact hge m
    | succ k ih =>
      have hN : TINT_DEF_00058_IsDaniellNull D
          ({ x | ¬ g x ≤ tail m k x } ∪ { x | ¬ g x ≤ f (m + k + 1) x }) := by
        let S : ℕ → Set X := fun r => match r with
          | 0 => { x | ¬ g x ≤ tail m k x }
          | 1 => { x | ¬ g x ≤ f (m + k + 1) x }
          | _ => ∅
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
          rcases hx with hx | hx
          · exact Set.mem_iUnion.mpr ⟨0, hx⟩
          · exact Set.mem_iUnion.mpr ⟨1, hx⟩) (hp68.2.2.2.2.2.2.1.2.2 S fun r => by
          cases r with | zero => exact ih | succ r => cases r with | zero => exact hge (m + k + 1) | succ _ => exact hp68.2.2.2.2.2.2.1.1)
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
      by_contra hnot; simp at hnot
      exact hx (le_min hnot.1 hnot.2)
  have htail_inf : ∀ m x, h m x = TINT_PRO_00023_extInf (Set.range fun k => tail m k x) := by
    intro m x
    apply le_antisymm
    · refine le_extInf' ?_
      rintro _ ⟨k, rfl⟩
      induction k with
      | zero => exact extInf_le' ⟨0, rfl⟩
      | succ k ih => exact le_min ih (extInf_le' ⟨k + 1, by simp [add_assoc]⟩)
    · refine le_extInf' ?_
      rintro _ ⟨j, rfl⟩
      have hle : tail m j x ≤ f (m + j) x := by
        cases j with
        | zero => exact le_rfl
        | succ k => exact min_le_right _ _
      exact le_trans (extInf_le' ⟨j, rfl⟩) hle
  -- Por MCT aplicado a -tail m k ↑ -h m, cada h m ∈ ℒ¹(I)
  have hneg_L1 : ∀ {u : X → TINT_DEF_00015_ExtReal}, u ∈ TINT_DEF_00058_DaniellL1 D →
      (fun x => -u x) ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D (fun x => -u x) = -TINT_DEF_00058_daniellIntegral D u := by
    intro u hu
    have h1 := h80.2.2.1 (-1) 0 hu hu
    have hneg_ae : TINT_DEF_00058_DaniellAE D (fun x => -u x = TINT_DEF_00028_l1Add (fun y => extSmul (-1) (u y)) (fun y => extSmul 0 (u y)) x) := by
      have hfin := h1.2.2.2.1
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hfin
      by_contra hnot; simp only [Set.mem_setOf_eq, not_not] at hnot
      obtain ⟨r, hr⟩ := hnot
      apply hx
      unfold TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
      dsimp only
      rw [hr]; show TINT_DEF_00015_ExtReal.finite (-r) = .finite ((-1 : ℝ) * r + 0 * r); ring_nf
    have hres := h80.2.1 h1.2.2.2.2.1 hneg_ae
    exact ⟨hres.1, by rw [hres.2, h1.2.2.2.2.2.1]; ring⟩
  have hh_L1 : ∀ m, h m ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (h m)) ≤
        TINT_PRO_00023_extInf (Set.range fun j : ℕ =>
          TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (f (m + j)))) := by
    intro m
    have hneg_sup : ∀ x, -h m x = TINT_PRO_00023_extSup (Set.range fun k => -tail m k x) := by
      intro x; rw [htail_inf m x]
      unfold TINT_PRO_00023_extInf; rw [TINT_DEF_00015_ExtReal.neg_neg]
      congr 1; ext y; simp only [Set.mem_setOf_eq, Set.mem_range]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, by rw [hk, TINT_DEF_00015_ExtReal.neg_neg]⟩,
             fun ⟨k, hk⟩ => ⟨k, by rw [← hk, TINT_DEF_00015_ExtReal.neg_neg]⟩⟩
    have hneg_bdd : ∃ C : ℝ, ∀ k, TINT_DEF_00058_daniellIntegral D (fun x => -tail m k x) ≤ C := by
      refine ⟨-TINT_DEF_00058_daniellIntegral D g, fun k => ?_⟩
      rw [(hneg_L1 (htail_L1 m k)).2]
      have hle := (h80.2.2.1 1 0 hg (htail_L1 m k)).2.2.2.2.2.2.2.2.1 (htail_ge_g m k)
      linarith
    have hmct_neg := hmct (fun k x => -tail m k x) (fun x => -h m x)
      (fun k => (hneg_L1 (htail_L1 m k)).1)
      (fun k => hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx (TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr (htail_dec m k x))))
        hp68.2.2.2.2.2.2.1.1)
      (hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx (hneg_sup x))) hp68.2.2.2.2.2.2.1.1)
      hneg_bdd
    have hhm := hneg_L1 hmct_neg.1
    have hnn_eq : (fun x => -(-h m x)) = h m := funext fun x => TINT_DEF_00015_ExtReal.neg_neg _
    rw [hnn_eq] at hhm
    refine ⟨hhm.1, le_extInf' ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (h80.2.2.1 1 0 hhm.1 (hf (m + j))).2.2.2.2.2.2.2.2.1
      (hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx (extInf_le' ⟨j, rfl⟩))) hp68.2.2.2.2.2.2.1.1)
  -- Ahora h_m ↑ extLimInf f con sup_m Î(h_m) ≤ liminf Î(f_n) ≤ M
  obtain ⟨M, hM⟩ := hliminf_bdd
  have hh_inc : ∀ m x, h m x ≤ h (m + 1) x := fun m x =>
    extInf_mono' (by rintro _ ⟨j, rfl⟩; exact ⟨j + 1, by dsimp only; congr 1; omega⟩)
  have hh_bdd : ∀ m, TINT_DEF_00058_daniellIntegral D (h m) ≤ M := by
    intro m
    obtain ⟨n, hnm, hfn_le⟩ := hM m
    have hle : TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (h m)) ≤
        TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (f n)) :=
      le_trans (hh_L1 m).2
        (extInf_le' (A := Set.range fun j : ℕ =>
          TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (f (m + j))))
          ⟨n - m, by dsimp only; rw [Nat.add_sub_cancel' hnm]⟩)
    exact le_trans hle hfn_le
  have hres := hmct h (extLimInf f) (fun m => (hh_L1 m).1)
    (fun m => hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx (hh_inc m x))) hp68.2.2.2.2.2.2.1.1)
    (hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx rfl)) hp68.2.2.2.2.2.2.1.1)
    ⟨M, hh_bdd⟩
  refine ⟨hres.1, ?_⟩
  set S := TINT_PRO_00023_extSup (Set.range fun m : ℕ =>
    TINT_PRO_00023_extInf (Set.range fun j : ℕ =>
      TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (f (m + j)))))
  cases hS : S with
  | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
  | negInf =>
    exfalso
    have hle : TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (h 0)) ≤ S :=
      le_trans (hh_L1 0).2 (le_extSup' ⟨0, rfl⟩)
    rw [hS] at hle; exact hle
  | finite rS =>
    have hle_m : ∀ m, TINT_DEF_00058_daniellIntegral D (h m) ≤ rS := fun m => by
      have h1 : TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (h m)) ≤ .finite rS := by
        rw [← hS]; exact le_trans (hh_L1 m).2 (le_extSup' ⟨m, rfl⟩)
      exact h1
    exact show TINT_DEF_00058_daniellIntegral D (extLimInf f) ≤ rS from
      le_of_tendsto hres.2 (Eventually.of_forall hle_m)

/-- `TINT-COR-00026` (Parte 2 — Teorema de convergencia dominada de Daniell): si `f_n ∈ ℒ¹(I)`,
`|f_n| ≤ h` `I`-c.t.p. con `h ∈ ℒ¹(I)`, y `f_n → f` `I`-c.t.p., entonces `f ∈ ℒ¹(I)`,
`Î(|f_n -_I f|) → 0` y `Î(f_n) → Î(f)`. -/
theorem TINT_COR_00026_daniell_dct {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (f : ℕ → X → TINT_DEF_00015_ExtReal) (F h : X → TINT_DEF_00015_ExtReal)
    (hf : ∀ n, f n ∈ TINT_DEF_00058_DaniellL1 D) (hh : h ∈ TINT_DEF_00058_DaniellL1 D)
    (hdom : ∀ n, TINT_DEF_00058_DaniellAE D (fun x => extAbsE (f n) x ≤ h x))
    (hconv : TINT_DEF_00058_DaniellAE D (fun x => extLimInf f x = F x ∧ extLimSup f x = F x)) :
    F ∈ TINT_DEF_00058_DaniellL1 D ∧
    Tendsto (fun n => TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f n) F)))
      atTop (nhds 0) ∧
    Tendsto (fun n => TINT_DEF_00058_daniellIntegral D (f n)) atTop
      (nhds (TINT_DEF_00058_daniellIntegral D F)) := by
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have hup := TINT_PRO_00067_upCone_props D
  have hneg_L1 : ∀ {u : X → TINT_DEF_00015_ExtReal}, u ∈ TINT_DEF_00058_DaniellL1 D →
      (fun x => -u x) ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D (fun x => -u x) = -TINT_DEF_00058_daniellIntegral D u := by
    intro u hu
    have h1 := h80.2.2.1 (-1) 0 hu hu
    have hneg_ae : TINT_DEF_00058_DaniellAE D (fun x => -u x = TINT_DEF_00028_l1Add (fun y => extSmul (-1) (u y)) (fun y => extSmul 0 (u y)) x) := by
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) h1.2.2.2.1
      by_contra hnot; simp at hnot
      obtain ⟨r, hr⟩ := hnot; apply hx
      unfold TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
      dsimp only
      rw [hr]; show TINT_DEF_00015_ExtReal.finite (-r) = .finite ((-1 : ℝ) * r + 0 * r); ring_nf
    have hres := h80.2.1 h1.2.2.2.2.1 hneg_ae
    exact ⟨hres.1, by rw [hres.2, h1.2.2.2.2.2.1]; ring⟩
  -- Cota inferior -h ≤ f n y superior f n ≤ h I-c.t.p.
  have hge_nh : ∀ n, TINT_DEF_00058_DaniellAE D (fun x => -h x ≤ f n x) := fun n =>
    hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
      by_contra hnot; simp only [Set.mem_setOf_eq, not_not] at hnot
      apply hx
      cases hfn : f n x with
      | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
      | negInf =>
        have hhinf : h x = .posInf := le_antisymm (TINT_DEF_00015_ExtReal.le_posInf _)
          (by dsimp [extAbsE] at hnot; rw [hfn] at hnot; exact hnot)
        rw [hhinf]; exact le_rfl
      | finite r =>
        dsimp [extAbsE] at hnot; rw [hfn] at hnot
        cases hhx : h x with
        | negInf => rw [hhx] at hnot; exact False.elim hnot
        | posInf => exact TINT_DEF_00015_ExtReal.negInf_le _
        | finite rh =>
          rw [hhx] at hnot
          have h1 : |r| ≤ rh := hnot
          show -rh ≤ r; linarith [(abs_le.mp h1).1]) (hdom n)
  have hle_h : ∀ n, TINT_DEF_00058_DaniellAE D (fun x => f n x ≤ h x) := fun n =>
    hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
      by_contra hnot; simp only [Set.mem_setOf_eq, not_not] at hnot
      apply hx
      cases hfn : f n x with
      | negInf => exact TINT_DEF_00015_ExtReal.negInf_le _
      | posInf =>
        have hhinf : h x = .posInf := le_antisymm (TINT_DEF_00015_ExtReal.le_posInf _)
          (by dsimp [extAbsE] at hnot; rw [hfn] at hnot; exact hnot)
        rw [hhinf]
      | finite r =>
        dsimp [extAbsE] at hnot; rw [hfn] at hnot
        exact le_trans (show TINT_DEF_00015_ExtReal.finite r ≤ .finite |r| from le_abs_self r) hnot) (hdom n)
  -- Fatou en f_n da extLimInf f ∈ ℒ¹(I), luego F ∈ ℒ¹(I) por invariancia I-c.t.p.
  have hfat1 := TINT_COR_00026_daniell_fatou D f (fun x => -h x) hf (hneg_L1 hh).1 hge_nh
    ⟨TINT_DEF_00058_daniellIntegral D h, fun N => ⟨N, le_rfl,
      (h80.2.2.1 1 0 (hf N) hh).2.2.2.2.2.2.2.2.1 (hle_h N)⟩⟩
  have hF_ae_li : TINT_DEF_00058_DaniellAE D (fun x => F x = extLimInf f x) :=
    hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
      by_contra hnot; simp at hnot; exact hx hnot.1.symm) hconv
  have hF_L1 : F ∈ TINT_DEF_00058_DaniellL1 D := (h80.2.1 hfat1.1 hF_ae_li).1
  -- Aplicamos Fatou a g_n := 2 h - |f_n -_I F| ≥ 0 para obtener Î(|f_n -_I F|) → 0
  let diff : ℕ → X → TINT_DEF_00015_ExtReal := fun n => extAbsE (TINT_DEF_00028_l1Sub (f n) F)
  have hdiff_L1 : ∀ n, diff n ∈ TINT_DEF_00058_DaniellL1 D := fun n => by
    have hsub := (h80.2.2.1 1 (-1) (hf n) hF_L1).2.2.2.2.1
    have hsub_ae : TINT_DEF_00058_DaniellAE D (fun x =>
        TINT_DEF_00028_l1Sub (f n) F x =
        TINT_DEF_00028_l1Add (fun y => extSmul 1 (f n y)) (fun y => extSmul (-1) (F y)) x) := by
      have hN : TINT_DEF_00058_IsDaniellNull D
          ({ x | ¬ ∃ r : ℝ, f n x = .finite r } ∪ { x | ¬ ∃ r : ℝ, F x = .finite r }) := by
        let S : ℕ → Set X := fun k => match k with
          | 0 => { x | ¬ ∃ r : ℝ, f n x = .finite r }
          | 1 => { x | ¬ ∃ r : ℝ, F x = .finite r }
          | _ => ∅
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
          rcases hx with hx | hx
          · exact Set.mem_iUnion.mpr ⟨0, hx⟩
          · exact Set.mem_iUnion.mpr ⟨1, hx⟩) (hp68.2.2.2.2.2.2.1.2.2 S fun k => by
          cases k with
          | zero => exact (h80.2.2.1 1 0 (hf n) (hf n)).2.2.2.1
          | succ k => cases k with | zero => exact (h80.2.2.1 1 0 hF_L1 hF_L1).2.2.2.1 | succ _ => exact hp68.2.2.2.2.2.2.1.1)
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
      by_contra hnot; simp at hnot
      obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := hnot; apply hx
      unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
      dsimp only
      rw [hr1, hr2]; show TINT_DEF_00015_ExtReal.finite (r1 + -r2) = .finite (1 * r1 + (-1) * r2); ring_nf
    exact (h80.2.2.1 1 0 (h80.2.1 hsub hsub_ae).1 (h80.2.1 hsub hsub_ae).1).2.2.1
  -- Reunimos todos los nulos para trabajar con cotas limpias en el complemento
  let Nseq : ℕ → Set X := fun k => match k with
    | 0 => { x | ¬ (extLimInf f x = F x ∧ extLimSup f x = F x) }
    | 1 => { x | ¬ ∃ r : ℝ, F x = .finite r }
    | 2 => { x | ¬ ∃ r : ℝ, h x = .finite r }
    | k + 3 =>
        if k % 2 = 0 then { x | ¬ ∃ r : ℝ, f (k / 2) x = .finite r }
        else { x | ¬ extAbsE (f (k / 2)) x ≤ h x }
  have hN_null : TINT_DEF_00058_IsDaniellNull D (⋃ k, Nseq k) := by
    refine hp68.2.2.2.2.2.2.1.2.2 Nseq fun k => ?_
    cases k with
    | zero => exact hconv
    | succ k => cases k with
      | zero => exact (h80.2.2.1 1 0 hF_L1 hF_L1).2.2.2.1
      | succ k => cases k with
        | zero => exact (h80.2.2.1 1 0 hh hh).2.2.2.1
        | succ k =>
          dsimp [Nseq]; split_ifs
          · exact (h80.2.2.1 1 0 (hf (k / 2)) (hf (k / 2))).2.2.2.1
          · exact hdom (k / 2)
  set N := ⋃ k, Nseq k
  -- Fuera de N: |f n x| ≤ h x, |F x| ≤ h x, diff n x ≤ 2 h x y diff n x → 0
  have hout : ∀ x ∉ N, ∃ rF rh : ℝ, F x = .finite rF ∧ h x = .finite rh ∧
      (∀ n, ∃ rfn : ℝ, f n x = .finite rfn ∧ |rfn| ≤ rh) ∧
      |rF| ≤ rh ∧
      Tendsto (fun n => extToReal (diff n x)) atTop (nhds 0) := by
    intro x hx
    have h0 : extLimInf f x = F x ∧ extLimSup f x = F x :=
      not_not.mp fun hm => hx (Set.mem_iUnion.mpr ⟨0, hm⟩)
    have h1 : ∃ r : ℝ, F x = .finite r := not_not.mp fun hm => hx (Set.mem_iUnion.mpr ⟨1, hm⟩)
    have h2 : ∃ r : ℝ, h x = .finite r := not_not.mp fun hm => hx (Set.mem_iUnion.mpr ⟨2, hm⟩)
    obtain ⟨rF, hrF⟩ := h1; obtain ⟨rh, hrh⟩ := h2
    have hfn_ex : ∀ n, ∃ rfn : ℝ, f n x = .finite rfn ∧ |rfn| ≤ rh := fun n => by
      have ha : ∃ r : ℝ, f n x = .finite r := by
        have hnot : x ∉ Nseq (2 * n + 3) := fun hm => hx (Set.mem_iUnion.mpr ⟨2 * n + 3, hm⟩)
        dsimp [Nseq] at hnot
        have hev : (2 * n) % 2 = 0 := by omega
        have hdiv : (2 * n) / 2 = n := by omega
        rw [if_pos hev, hdiv] at hnot; exact not_not.mp hnot
      have hb : extAbsE (f n) x ≤ h x := by
        have hnot : x ∉ Nseq (2 * n + 4) := fun hm => hx (Set.mem_iUnion.mpr ⟨2 * n + 4, hm⟩)
        dsimp [Nseq] at hnot
        have hodd : ¬ (2 * n + 1) % 2 = 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        rw [if_neg hodd, hdiv] at hnot; exact not_not.mp hnot
      obtain ⟨rfn, hrfn⟩ := ha
      refine ⟨rfn, hrfn, ?_⟩
      unfold extAbsE at hb; rw [hrfn, hrh] at hb; exact hb
    let rseq : ℕ → ℝ := fun n => (hfn_ex n).choose
    have hrseq_eq : ∀ n, f n x = .finite (rseq n) := fun n => (hfn_ex n).choose_spec.1
    have hrseq_bd : ∀ n, |rseq n| ≤ rh := fun n => (hfn_ex n).choose_spec.2
    have hlim_r : Tendsto rseq atTop (nhds rF) := by
      have hli : extLimInf (fun n (_ : Unit) => TINT_DEF_00015_ExtReal.finite (rseq n)) () = .finite rF := by
        rw [← hrF, ← h0.1]; exact extLimInf_congr_at fun n => (hrseq_eq n).symm
      have hls : extLimSup (fun n (_ : Unit) => TINT_DEF_00015_ExtReal.finite (rseq n)) () = .finite rF := by
        rw [← hrF, ← h0.2]; exact extLimSup_congr_at fun n => (hrseq_eq n).symm
      exact (extLim_iff_tendsto (fseq := fun n (_ : Unit) => rseq n) (x := ()) (L := rF)).mp ⟨hli, hls⟩
    have hrF_bd : |rF| ≤ rh := le_of_tendsto hlim_r.abs (Eventually.of_forall hrseq_bd)
    have hdiff_lim : Tendsto (fun n => extToReal (diff n x)) atTop (nhds 0) := by
      have heq : (fun n => extToReal (diff n x)) = fun n => |rseq n - rF| := by
        funext n; unfold diff extAbsE TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add; dsimp only
        rw [hrseq_eq n, hrF]; show |rseq n + -rF| = |rseq n - rF|; rw [sub_eq_add_neg]
      rw [heq]
      have ht := (hlim_r.sub (tendsto_const_nhds (x := rF))).abs
      simpa using ht
    exact ⟨rF, rh, hrF, hrh, hfn_ex, hrF_bd, hdiff_lim⟩
  -- Definimos k_n := 2 h -_I diff n ≥ 0 I-c.t.p. y aplicamos Fatou
  let kn : ℕ → X → TINT_DEF_00015_ExtReal := fun n =>
    TINT_DEF_00028_l1Add (fun x => extSmul 2 (h x)) (fun x => extSmul (-1) (diff n x))
  have hkn_L1 : ∀ n, kn n ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D (kn n) =
        2 * TINT_DEF_00058_daniellIntegral D h - TINT_DEF_00058_daniellIntegral D (diff n) := fun n => by
    have h1 := h80.2.2.1 2 (-1) hh (hdiff_L1 n)
    exact ⟨h1.2.2.2.2.1, by rw [h1.2.2.2.2.2.1]; ring⟩
  have h0_L1 : ofRealFun (fun _ : X => (0 : ℝ)) ∈ TINT_DEF_00058_DaniellL1 D :=
    (hp68.1 (hup.2.1 D.lattice.zero_mem).1).2
      (by rw [(hup.2.1 D.lattice.zero_mem).2, D.integral_zero]; trivial) |>.1
  have hkn_nn : ∀ n, TINT_DEF_00058_DaniellAE D (fun x => ofRealFun (fun _ => 0) x ≤ kn n x) := fun n =>
    hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
      by_contra hnot
      obtain ⟨rF, rh, hrF, hrh, hfn_ex, hrF_bd, _⟩ := hout x hnot
      obtain ⟨rfn, hrfn, hrfn_bd⟩ := hfn_ex n
      apply hx
      have hdiff_eq : diff n x = .finite |rfn + -rF| := by
        unfold diff extAbsE TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add; dsimp only; rw [hrfn, hrF]; rfl
      unfold kn TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial ofRealFun
      dsimp only
      rw [hrh, hdiff_eq]
      show (0 : ℝ) ≤ 2 * rh + (-1) * |rfn + -rF|
      have htri : |rfn + -rF| ≤ |rfn| + |rF| := by simpa [abs_neg] using abs_add_le rfn (-rF)
      linarith) hN_null
  have hkn_lim : TINT_DEF_00058_DaniellAE D (fun x => extLimInf kn x = extSmul 2 (h x)) :=
    hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
      by_contra hnot
      obtain ⟨rF, rh, hrF, hrh, hfn_ex, _, hdiff_lim⟩ := hout x hnot
      apply hx
      have hkn_fin : ∀ n, kn n x = .finite (2 * rh - extToReal (diff n x)) := fun n => by
        obtain ⟨rfn, hrfn, _⟩ := hfn_ex n
        have hdiff_eq : diff n x = .finite |rfn + -rF| := by
          unfold diff extAbsE TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add; dsimp only; rw [hrfn, hrF]; rfl
        unfold kn TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
        dsimp only
        rw [hrh, hdiff_eq]
        show TINT_DEF_00015_ExtReal.finite (2 * rh + (-1) * |rfn + -rF|) =
          .finite (2 * rh - |rfn + -rF|)
        ring_nf
      have hlim_k : Tendsto (fun n => 2 * rh - extToReal (diff n x)) atTop (nhds (2 * rh)) := by
        simpa using (tendsto_const_nhds (x := 2 * rh)).sub hdiff_lim
      have hli := ((extLim_iff_tendsto (fseq := fun n (_ : Unit) => 2 * rh - extToReal (diff n x))
        (x := ()) (L := 2 * rh)).mpr hlim_k).1
      have h2h : extSmul 2 (h x) = .finite (2 * rh) := by rw [hrh]; rfl
      rw [h2h, ← hli]; exact extLimInf_congr_at fun n => hkn_fin n) hN_null
  have hdiff_nn_int : ∀ n, 0 ≤ TINT_DEF_00058_daniellIntegral D (diff n) := fun n => by
    have h0_val : TINT_DEF_00058_daniellIntegral D (ofRealFun (fun _ => 0)) = 0 := by
      unfold TINT_DEF_00058_daniellIntegral
      rw [(hp68.1 (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]; rfl
    rw [← h0_val]
    exact (h80.2.2.1 1 0 h0_L1 (hdiff_L1 n)).2.2.2.2.2.2.2.2.1
      (hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx (by
        unfold ofRealFun diff extAbsE; dsimp only
        cases h_abs : extAbs (TINT_DEF_00028_l1Sub (f n) F x) with
        | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
        | finite r hr => exact hr))) hp68.2.2.2.2.2.2.1.1)
  have hfat_k := TINT_COR_00026_daniell_fatou D kn (ofRealFun (fun _ => 0))
    (fun n => (hkn_L1 n).1) h0_L1 hkn_nn
    ⟨2 * TINT_DEF_00058_daniellIntegral D h, fun N => ⟨N, le_rfl, by
      rw [(hkn_L1 N).2]; linarith [hdiff_nn_int N]⟩⟩
  have h2h_val : TINT_DEF_00058_daniellIntegral D (extLimInf kn) = 2 * TINT_DEF_00058_daniellIntegral D h := by
    have h2h := h80.2.2.1 2 0 hh hh
    have h2h_ae : TINT_DEF_00058_DaniellAE D (fun x => extSmul 2 (h x) =
        TINT_DEF_00028_l1Add (fun y => extSmul 2 (h y)) (fun y => extSmul 0 (h y)) x) := by
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) h2h.2.2.2.1
      by_contra hnot; simp at hnot; obtain ⟨r, hr⟩ := hnot; apply hx
      unfold TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
      dsimp only
      rw [hr]; show TINT_DEF_00015_ExtReal.finite (2 * r) = .finite (2 * r + 0 * r); ring_nf
    have h2h_L1 := h80.2.1 h2h.2.2.2.2.1 h2h_ae
    have hres := h80.2.1 h2h_L1.1 hkn_lim
    rw [hres.2, h2h_L1.2, h2h.2.2.2.2.2.1]; ring
  -- De 2 Î(h) ≤ liminf (2 Î(h) - Î(diff n)) se sigue Î(diff n) → 0
  have hdiff_tend : Tendsto (fun n => TINT_DEF_00058_daniellIntegral D (diff n)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : TINT_DEF_00015_ExtReal.finite (2 * TINT_DEF_00058_daniellIntegral D h - ε) <
        TINT_PRO_00023_extSup (Set.range fun m : ℕ =>
          TINT_PRO_00023_extInf (Set.range fun j : ℕ =>
            TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (kn (m + j))))) := by
      refine lt_of_lt_of_le ?_ (h2h_val ▸ hfat_k.2)
      show 2 * TINT_DEF_00058_daniellIntegral D h - ε < 2 * TINT_DEF_00058_daniellIntegral D h
      linarith
    obtain ⟨_, ⟨N₀, rfl⟩, hN₀⟩ := exists_lt_of_lt_extSup' hlt
    refine ⟨N₀, fun n hn => ?_⟩
    have hle : TINT_DEF_00015_ExtReal.finite (2 * TINT_DEF_00058_daniellIntegral D h - ε) <
        TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (kn n)) :=
      lt_of_lt_of_le hN₀
        (extInf_le' (A := Set.range fun j : ℕ =>
          TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (kn (N₀ + j))))
          ⟨n - N₀, by dsimp only; rw [Nat.add_sub_cancel' hn]⟩)
    rw [(hkn_L1 n).2] at hle
    have h1 : 2 * TINT_DEF_00058_daniellIntegral D h - ε <
        2 * TINT_DEF_00058_daniellIntegral D h - TINT_DEF_00058_daniellIntegral D (diff n) := hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdiff_nn_int n)]
    linarith
  refine ⟨hF_L1, hdiff_tend, ?_⟩
  -- |Î(f_n) - Î(F)| = |Î(f_n -_I F)| ≤ Î(|f_n -_I F|) → 0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdiff_tend ε hε
  refine ⟨N₀, fun n hn => ?_⟩
  have hsub := h80.2.2.1 1 (-1) (hf n) hF_L1
  have hsub_ae : TINT_DEF_00058_DaniellAE D (fun x =>
      TINT_DEF_00028_l1Sub (f n) F x =
      TINT_DEF_00028_l1Add (fun y => extSmul 1 (f n y)) (fun y => extSmul (-1) (F y)) x) := by
    have hN' : TINT_DEF_00058_IsDaniellNull D
        ({ x | ¬ ∃ r : ℝ, f n x = .finite r } ∪ { x | ¬ ∃ r : ℝ, F x = .finite r }) := by
      let S : ℕ → Set X := fun k => match k with
        | 0 => { x | ¬ ∃ r : ℝ, f n x = .finite r }
        | 1 => { x | ¬ ∃ r : ℝ, F x = .finite r }
        | _ => ∅
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
        rcases hx with hx | hx
        · exact Set.mem_iUnion.mpr ⟨0, hx⟩
        · exact Set.mem_iUnion.mpr ⟨1, hx⟩) (hp68.2.2.2.2.2.2.1.2.2 S fun k => by
        cases k with
        | zero => exact (h80.2.2.1 1 0 (hf n) (hf n)).2.2.2.1
        | succ k => cases k with | zero => exact (h80.2.2.1 1 0 hF_L1 hF_L1).2.2.2.1 | succ _ => exact hp68.2.2.2.2.2.2.1.1)
    refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN'
    by_contra hnot; simp at hnot
    obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := hnot; apply hx
    unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
    dsimp only
    rw [hr1, hr2]; show TINT_DEF_00015_ExtReal.finite (r1 + -r2) = .finite (1 * r1 + (-1) * r2); ring_nf
  have hsub_res := h80.2.1 hsub.2.2.2.2.1 hsub_ae
  have htri := (h80.2.2.1 1 0 hsub_res.1 hsub_res.1).2.2.2.2.2.2.2.2.2
  rw [hsub_res.2, hsub.2.2.2.2.2.1] at htri
  have h1 := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdiff_nn_int n)] at h1
  rw [Real.dist_eq]
  have hrew : (1 : ℝ) * TINT_DEF_00058_daniellIntegral D (f n) +
      (-1 : ℝ) * TINT_DEF_00058_daniellIntegral D F =
      TINT_DEF_00058_daniellIntegral D (f n) - TINT_DEF_00058_daniellIntegral D F := by ring
  rw [hrew] at htri
  exact lt_of_le_of_lt htri h1

/-! #### Espacio cociente `L¹(I) := ℒ¹(I) / ~_I` y teorema de Riesz–Fischer -/

/-- Relación de equivalencia `I`-c.t.p. sobre el subtipo `{ f // f ∈ ℒ¹(I) }`. -/
def daniellSetoid {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    Setoid { f : X → TINT_DEF_00015_ExtReal // f ∈ TINT_DEF_00058_DaniellL1 D } where
  r f g := TINT_DEF_00058_DaniellAE D (fun x => f.1 x = g.1 x)
  iseqv := by
    have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
    refine ⟨fun _ => hp68.2.2.2.2.2.2.1.2.1 (fun _ hx => hx rfl) hp68.2.2.2.2.2.2.1.1,
      fun h => hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
        by_contra hnot; simp only [Set.mem_setOf_eq, not_not] at hnot
        exact hx hnot.symm) h,
      fun {f g h} hfg hgh => ?_⟩
    let S : ℕ → Set X := fun k => match k with
      | 0 => { x | ¬ f.1 x = g.1 x }
      | 1 => { x | ¬ g.1 x = h.1 x }
      | _ => ∅
    have hU : TINT_DEF_00058_IsDaniellNull D (⋃ k, S k) :=
      hp68.2.2.2.2.2.2.1.2.2 S fun k => by
        cases k with | zero => exact hfg | succ k => cases k with | zero => exact hgh | succ _ => exact hp68.2.2.2.2.2.2.1.1
    refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hU
    by_contra hnot; simp only [Set.mem_iUnion, not_exists] at hnot
    have h1 : f.1 x = g.1 x := not_not.mp (hnot 0)
    have h2 : g.1 x = h.1 x := not_not.mp (hnot 1)
    exact hx (h1.trans h2)

/-- Espacio cociente `L¹(I) := ℒ¹(I) / ~_I`. -/
abbrev TINT_COR_00026_DaniellL1Quot {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :=
  Quotient (daniellSetoid D)

/-- `TINT-COR-00026` (Parte 3 — Teorema de Riesz–Fischer para `L¹(I)`):
el cociente `L¹(I) = ℒ¹(I) / ~_I` con la norma `‖[f]‖₁ = Î(|f|)` es un espacio de Banach real
en el cual `[ℰ]` es denso, y toda sucesión de Cauchy en `ℒ¹(I)` posee un límite `F ∈ ℒ¹(I)`
en seminorma `‖·‖_I` junto con una subsucesión que converge hacia `F` `I`-c.t.p. -/
theorem TINT_COR_00026_daniell_riesz_fischer {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) :
    ∃ N : TINT_DEF_00035_RealNormedSpace (TINT_COR_00026_DaniellL1Quot D),
      (∀ (f : { u : X → TINT_DEF_00015_ExtReal // u ∈ TINT_DEF_00058_DaniellL1 D }),
        N.norm (Quotient.mk (daniellSetoid D) f) = TINT_DEF_00058_daniellIntegral D (extAbsE f.1)) ∧
      TINT_DEF_00035_IsBanachSpace N ∧
      TINT_DEF_00035_IsDenseSet N
        { q | ∃ (φ : X → ℝ) (hφ : φ ∈ D.lattice.carrier),
          q = Quotient.mk (daniellSetoid D)
            ⟨ofRealFun φ, ((TINT_PRO_00068_upper_lower_and_null_props D).1
              ((TINT_PRO_00067_upCone_props D).2.1 hφ).1).2
              (by rw [((TINT_PRO_00067_upCone_props D).2.1 hφ).2]; trivial) |>.1⟩ } ∧
      (∀ (f : ℕ → X → TINT_DEF_00015_ExtReal),
        (∀ n, f n ∈ TINT_DEF_00058_DaniellL1 D) →
        (∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ N₀,
          TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f n) (f m))) < ε) →
        ∃ (F : X → TINT_DEF_00015_ExtReal) (σ : ℕ → ℕ),
          StrictMono σ ∧ F ∈ TINT_DEF_00058_DaniellL1 D ∧
          Tendsto (fun n => TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f n) F)))
            atTop (nhds 0) ∧
          TINT_DEF_00058_DaniellAE D (fun x =>
            extLimInf (fun k => f (σ k)) x = F x ∧ extLimSup (fun k => f (σ k)) x = F x)) := by
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have hup := TINT_PRO_00067_upCone_props D
  have hmct2 := (TINT_THM_00081_daniell_mct D).2
  -- Auxiliar: unión de 2 conjuntos nulos
  have hnull_union : ∀ {A B : Set X}, TINT_DEF_00058_IsDaniellNull D A →
      TINT_DEF_00058_IsDaniellNull D B → TINT_DEF_00058_IsDaniellNull D (A ∪ B) := by
    intro A B hA hB
    let S : ℕ → Set X := fun k => match k with | 0 => A | 1 => B | _ => ∅
    refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
      rcases hx with hx | hx
      · exact Set.mem_iUnion.mpr ⟨0, hx⟩
      · exact Set.mem_iUnion.mpr ⟨1, hx⟩) (hp68.2.2.2.2.2.2.1.2.2 S fun k => by
      cases k with | zero => exact hA | succ k => cases k with | zero => exact hB | succ _ => exact hp68.2.2.2.2.2.2.1.1)
  have h0_L1 : ofRealFun (fun _ : X => (0 : ℝ)) ∈ TINT_DEF_00058_DaniellL1 D :=
    (hp68.1 (hup.2.1 D.lattice.zero_mem).1).2
      (by rw [(hup.2.1 D.lattice.zero_mem).2, D.integral_zero]; trivial) |>.1
  have h0_int : TINT_DEF_00058_daniellIntegral D (ofRealFun (fun _ : X => (0 : ℝ))) = 0 := by
    unfold TINT_DEF_00058_daniellIntegral
    rw [(hp68.1 (hup.2.1 D.lattice.zero_mem).1).1, (hup.2.1 D.lattice.zero_mem).2, D.integral_zero]; rfl
  -- Auxiliar: f ∈ ℒ¹(I) con Î(|f|) = 0 ↔ f = 0 I-c.t.p.
  have hnorm_zero_iff : ∀ {f : X → TINT_DEF_00015_ExtReal} (hf : f ∈ TINT_DEF_00058_DaniellL1 D),
      TINT_DEF_00058_daniellIntegral D (extAbsE f) = 0 ↔
        TINT_DEF_00058_DaniellAE D (fun x => f x = .finite 0) := by
    intro f hf
    have hfa := (h80.2.2.1 1 0 hf hf).2.2.1
    have hnn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ extAbsE f x := fun x => by
      unfold extAbsE; cases extAbs (f x) with | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _ | finite r hr => exact hr
    have heq0 : ∀ x, extAbsE f x = .finite 0 ↔ f x = .finite 0 := fun x => by
      unfold extAbsE; cases f x with
      | posInf => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | negInf => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | finite r =>
        show TINT_DEF_00015_ExtReal.finite |r| = .finite 0 ↔ TINT_DEF_00015_ExtReal.finite r = .finite 0
        constructor
        · intro h; injection h with h'; rw [abs_eq_zero.mp h']
        · intro h; injection h with h'; rw [h', abs_zero]
    constructor
    · intro hz
      have hup0 : TINT_DEF_00058_upperIntegral D (extAbsE f) = .finite 0 := by
        rw [(upperIntegral_eq_daniellIntegral hfa).1, hz]
      have hae := (hp68.2.2.2.2.2.2.2.1 hnn).mp hup0
      exact hp68.2.2.2.2.2.2.1.2.1 (fun x hx h0 => hx ((heq0 x).mp h0)) hae
    · intro hae
      have hae' : TINT_DEF_00058_DaniellAE D (fun x => extAbsE f x = .finite 0) :=
        hp68.2.2.2.2.2.2.1.2.1 (fun x hx h0 => hx ((heq0 x).mpr h0)) hae
      have hup0 := (hp68.2.2.2.2.2.2.2.1 hnn).mpr hae'
      unfold TINT_DEF_00058_daniellIntegral; rw [hup0]; rfl
  -- Paso A: Completitud en ℒ¹(I) con extracción de subsucesión convergente I-c.t.p.
  have hcomplete_L1 : ∀ (f : ℕ → X → TINT_DEF_00015_ExtReal),
      (∀ n, f n ∈ TINT_DEF_00058_DaniellL1 D) →
      (∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ N₀,
        TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f n) (f m))) < ε) →
      ∃ (F : X → TINT_DEF_00015_ExtReal) (σ : ℕ → ℕ),
        StrictMono σ ∧ F ∈ TINT_DEF_00058_DaniellL1 D ∧
        Tendsto (fun n => TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f n) F)))
          atTop (nhds 0) ∧
        TINT_DEF_00058_DaniellAE D (fun x =>
          extLimInf (fun k => f (σ k)) x = F x ∧ extLimSup (fun k => f (σ k)) x = F x) := by
    intro f hf hcauchy
    -- Subsucesión rápida σ(k) con ‖f(σ(k+1)) - f(σ(k))‖_I < 2^{-(k+1)}
    let idx0 : ℕ → ℕ := fun k => (hcauchy (1 / 2 ^ (k + 1)) (by positivity)).choose
    have hidx0 : ∀ k n m, idx0 k ≤ n → idx0 k ≤ m →
        TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f n) (f m))) < 1 / 2 ^ (k + 1) :=
      fun k n m hn hm => (hcauchy (1 / 2 ^ (k + 1)) (by positivity)).choose_spec n hn m hm
    let σ : ℕ → ℕ := fun k => Nat.rec (idx0 0) (fun j prev => max (prev + 1) (idx0 (j + 1))) k
    have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k =>
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hσ_ge : ∀ k, idx0 k ≤ σ k := fun k => by
      cases k with
      | zero => exact le_rfl
      | succ j => exact le_max_right _ _
    let d : ℕ → X → TINT_DEF_00015_ExtReal := fun k => extAbsE (TINT_DEF_00028_l1Sub (f (σ (k + 1))) (f (σ k)))
    have hd_L1 : ∀ k, d k ∈ TINT_DEF_00058_DaniellL1 D := fun k => by
      have hsub := (h80.2.2.1 1 (-1) (hf (σ (k + 1))) (hf (σ k))).2.2.2.2.1
      have hsub_ae : TINT_DEF_00058_DaniellAE D (fun x =>
          TINT_DEF_00028_l1Sub (f (σ (k + 1))) (f (σ k)) x =
          TINT_DEF_00028_l1Add (fun y => extSmul 1 (f (σ (k + 1)) y)) (fun y => extSmul (-1) (f (σ k) y)) x) := by
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_)
          (hnull_union (h80.2.2.1 1 0 (hf (σ (k + 1))) (hf (σ (k + 1)))).2.2.2.1
            (h80.2.2.1 1 0 (hf (σ k)) (hf (σ k))).2.2.2.1)
        by_contra hnot; simp at hnot; obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := hnot; apply hx
        unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
        dsimp only
        rw [hr1, hr2]; show TINT_DEF_00015_ExtReal.finite (r1 + -r2) = .finite (1 * r1 + (-1) * r2); ring_nf
      exact (h80.2.2.1 1 0 (h80.2.1 hsub hsub_ae).1 (h80.2.1 hsub hsub_ae).1).2.2.1
    have hd_lt : ∀ k, TINT_DEF_00058_daniellIntegral D (d k) < 1 / 2 ^ (k + 1) := fun k =>
      hidx0 k (σ (k + 1)) (σ k) (le_trans (hσ_ge k) (le_of_lt (hσ_mono (Nat.lt_succ_self k)))) (hσ_ge k)
    have hd_nn : ∀ k x, TINT_DEF_00015_ExtReal.finite 0 ≤ d k x := fun k x => by
      unfold d extAbsE; cases extAbs _ with | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _ | finite r hr => exact hr
    have hsum_bdd : ∀ m : ℕ, ∑ k ∈ Finset.range m, TINT_DEF_00058_daniellIntegral D (d k) ≤ 1 := by
      intro m
      have hgeom : ∑ k ∈ Finset.range m, (1 / 2 ^ (k + 1) : ℝ) = 1 - (1 / 2 : ℝ) ^ m := by
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, one_div, inv_pow, inv_pow, pow_succ]
          have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp; ring
      have hle : ∑ k ∈ Finset.range m, TINT_DEF_00058_daniellIntegral D (d k) ≤
          ∑ k ∈ Finset.range m, (1 / 2 ^ (k + 1) : ℝ) :=
        Finset.sum_le_sum fun k _ => le_of_lt (hd_lt k)
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      linarith
    have hser := hmct2 d hd_L1
      (fun k => hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx (hd_nn k x))) hp68.2.2.2.2.2.2.1.1)
      ⟨1, hsum_bdd⟩
    have hgp_eq : (fun k x => extPos (d k) x) = d := funext fun k => funext fun x => max_eq_left (hd_nn k x)
    rw [hgp_eq] at hser
    set S := extSeriesNN d
    have hS_fin : TINT_DEF_00058_DaniellAE D (fun x => ∃ r : ℝ, S x = .finite r) :=
      (h80.2.2.1 1 0 hser.1 hser.1).2.2.2.1
    -- Dominante H := |f(σ 0)| +_I S ∈ ℒ¹(I)
    have hH_L1 := (h80.2.2.1 1 1 (h80.2.2.1 1 0 (hf (σ 0)) (hf (σ 0))).2.2.1 hser.1).2.2.2.2.1
    set H := TINT_DEF_00028_l1Add (fun x => extSmul 1 (extAbsE (f (σ 0)) x)) (fun x => extSmul 1 (S x))
    -- Conjunto I-nulo N fuera del cual f(σ k)(x) y S(x) son finitos
    let Nseq : ℕ → Set X := fun k => match k with
      | 0 => { x | ¬ ∃ r : ℝ, S x = .finite r }
      | k + 1 => { x | ¬ ∃ r : ℝ, f (σ k) x = .finite r }
    have hN_null : TINT_DEF_00058_IsDaniellNull D (⋃ k, Nseq k) :=
      hp68.2.2.2.2.2.2.1.2.2 Nseq fun k => by
        cases k with
        | zero => exact hS_fin
        | succ k => exact (h80.2.2.1 1 0 (hf (σ k)) (hf (σ k))).2.2.2.1
    set N := ⋃ k, Nseq k
    let F : X → TINT_DEF_00015_ExtReal := extLimInf (fun k => f (σ k))
    have hout_conv : ∀ x ∉ N,
        (extLimInf (fun k => f (σ k)) x = F x ∧ extLimSup (fun k => f (σ k)) x = F x) ∧
        (∀ k, extAbsE (f (σ k)) x ≤ H x) := by
      intro x hx
      have hS_ex : ∃ rS : ℝ, S x = .finite rS := not_not.mp fun hm => hx (Set.mem_iUnion.mpr ⟨0, hm⟩)
      obtain ⟨rS, hrS⟩ := hS_ex
      have hfk_ex : ∀ k, ∃ rk : ℝ, f (σ k) x = .finite rk := fun k =>
        not_not.mp fun hm => hx (Set.mem_iUnion.mpr ⟨k + 1, hm⟩)
      let rseq : ℕ → ℝ := fun k => (hfk_ex k).choose
      have hrseq : ∀ k, f (σ k) x = .finite (rseq k) := fun k => (hfk_ex k).choose_spec
      have hdk_eq : ∀ k, d k x = .finite |rseq (k + 1) - rseq k| := fun k => by
        unfold d extAbsE TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add; dsimp only
        rw [hrseq (k + 1), hrseq k]; show TINT_DEF_00015_ExtReal.finite |rseq (k + 1) + -rseq k| = _; rw [sub_eq_add_neg]
      have hpart_le : ∀ m, ∑ k ∈ Finset.range m, |rseq (k + 1) - rseq k| ≤ rS := fun m => by
        have hpart : partialSumExt (fun k => d k x) m =
            .finite (∑ k ∈ Finset.range m, |rseq (k + 1) - rseq k|) := by
          induction m with
          | zero => simp [partialSumExt]
          | succ k ih =>
            simp only [partialSumExt]
            rw [ih, hdk_eq k, extAddD_finite, Finset.sum_range_succ]
        have hle : TINT_DEF_00015_ExtReal.finite (∑ k ∈ Finset.range m, |rseq (k + 1) - rseq k|) ≤ .finite rS := by
          rw [← hpart, ← hrS]; exact le_extSup' ⟨m, rfl⟩
        exact hle
      have hsumm : Summable (fun k => |rseq (k + 1) - rseq k|) :=
        summable_of_sum_range_le (fun _ => abs_nonneg _) hpart_le
      have hconv_r : ∃ L : ℝ, Tendsto rseq atTop (nhds L) := by
        have hsum_diff : Summable (fun k => rseq (k + 1) - rseq k) := hsumm.of_abs
        obtain ⟨L', hL'⟩ := hsum_diff
        have ht := hL'.tendsto_sum_nat
        have htel : ∀ m, ∑ k ∈ Finset.range m, (rseq (k + 1) - rseq k) = rseq m - rseq 0 := fun m => by
          induction m with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
        simp_rw [htel] at ht
        exact ⟨L' + rseq 0, by simpa using ht.add (tendsto_const_nhds (x := rseq 0))⟩
      obtain ⟨L, hL⟩ := hconv_r
      have hli_ls := (extLim_iff_tendsto (fseq := fun k (_ : Unit) => rseq k) (x := ()) (L := L)).mpr hL
      have hli_eq : extLimInf (fun k => f (σ k)) x = .finite L := by
        rw [← hli_ls.1]; exact extLimInf_congr_at fun k => hrseq k
      have hls_eq : extLimSup (fun k => f (σ k)) x = .finite L := by
        rw [← hli_ls.2]; exact extLimSup_congr_at fun k => hrseq k
      refine ⟨⟨rfl, by dsimp [F]; rw [hli_eq, hls_eq]⟩, fun k => ?_⟩
      unfold H TINT_DEF_00028_l1Add extSmul extAbsE TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
      dsimp only
      rw [hrseq k, hrseq 0, hrS]
      show |rseq k| ≤ 1 * |rseq 0| + 1 * rS
      have htri : |rseq k| ≤ |rseq 0| + ∑ j ∈ Finset.range k, |rseq (j + 1) - rseq j| := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have h1 : |rseq (k + 1)| ≤ |rseq k| + |rseq (k + 1) - rseq k| := by
            have := abs_add_le (rseq k) (rseq (k + 1) - rseq k)
            simpa [add_sub_cancel] using this
          linarith
      linarith [hpart_le k]
    have hdct := TINT_COR_00026_daniell_dct D (fun k => f (σ k)) F H
      (fun k => hf (σ k)) hH_L1
      (fun k => hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by by_contra hnot; exact hx ((hout_conv x hnot).2 k)) hN_null)
      (hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by by_contra hnot; exact hx (hout_conv x hnot).1) hN_null)
    refine ⟨F, σ, hσ_mono, hdct.1, ?_,
      hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by by_contra hnot; exact hx (hout_conv x hnot).1) hN_null⟩
    -- Convergencia en seminorma de la sucesión completa f_n hacia F vía triángulo con f(σ k)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (by linarith)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdct.2.1 (ε / 2) (by linarith)
    let k₀ := max K N₁
    have hσk₀ : N₁ ≤ σ k₀ := le_trans (le_max_right K N₁) (hσ_mono.id_le k₀)
    refine ⟨N₁, fun n hn => ?_⟩
    have hdiff_nn : 0 ≤ TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f n) F)) := by
      have hsub := (h80.2.2.1 1 (-1) (hf n) hdct.1).2.2.2.2.1
      have hsub_ae : TINT_DEF_00058_DaniellAE D (fun x =>
          TINT_DEF_00028_l1Sub (f n) F x =
          TINT_DEF_00028_l1Add (fun y => extSmul 1 (f n y)) (fun y => extSmul (-1) (F y)) x) := by
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_)
          (hnull_union (h80.2.2.1 1 0 (hf n) (hf n)).2.2.2.1 (h80.2.2.1 1 0 hdct.1 hdct.1).2.2.2.1)
        by_contra hnot; simp at hnot; obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := hnot; apply hx
        unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
        dsimp only
        rw [hr1, hr2]; show TINT_DEF_00015_ExtReal.finite (r1 + -r2) = .finite (1 * r1 + (-1) * r2); ring_nf
      have hL1 := (h80.2.2.1 1 0 (h80.2.1 hsub hsub_ae).1 (h80.2.1 hsub hsub_ae).1).2.2.1
      rw [← h0_int]
      exact (h80.2.2.1 1 0 h0_L1 hL1).2.2.2.2.2.2.2.2.1
        (hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx (by
          unfold ofRealFun extAbsE; dsimp only
          cases h_abs : extAbs (TINT_DEF_00028_l1Sub (f n) F x) with
          | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
          | finite r hr => exact hr)))
          hp68.2.2.2.2.2.2.1.1)
    have htri_int : TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f n) F)) ≤
        TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f n) (f (σ k₀)))) +
        TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f (σ k₀)) F)) := by
      have hL1_sub : ∀ {u v : X → TINT_DEF_00015_ExtReal},
          u ∈ TINT_DEF_00058_DaniellL1 D → v ∈ TINT_DEF_00058_DaniellL1 D →
          extAbsE (TINT_DEF_00028_l1Sub u v) ∈ TINT_DEF_00058_DaniellL1 D := by
        intro u v hu hv
        have hsub := (h80.2.2.1 1 (-1) hu hv).2.2.2.2.1
        have hae : TINT_DEF_00058_DaniellAE D (fun x =>
            TINT_DEF_00028_l1Sub u v x =
            TINT_DEF_00028_l1Add (fun y => extSmul 1 (u y)) (fun y => extSmul (-1) (v y)) x) := by
          refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_)
            (hnull_union (h80.2.2.1 1 0 hu hu).2.2.2.1 (h80.2.2.1 1 0 hv hv).2.2.2.1)
          by_contra hnot; simp at hnot; obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := hnot; apply hx
          unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
          dsimp only
          rw [hr1, hr2]; show TINT_DEF_00015_ExtReal.finite (r1 + -r2) = .finite (1 * r1 + (-1) * r2); ring_nf
        exact (h80.2.2.1 1 0 (h80.2.1 hsub hae).1 (h80.2.1 hsub hae).1).2.2.1
      have hA := hL1_sub (hf n) hdct.1
      have hB := hL1_sub (hf n) (hf (σ k₀))
      have hC := hL1_sub (hf (σ k₀)) hdct.1
      have hBC := h80.2.2.1 1 1 hB hC
      have hle_ae : TINT_DEF_00058_DaniellAE D (fun x =>
          extAbsE (TINT_DEF_00028_l1Sub (f n) F) x ≤
            TINT_DEF_00028_l1Add (fun y => extSmul 1 (extAbsE (TINT_DEF_00028_l1Sub (f n) (f (σ k₀))) y))
              (fun y => extSmul 1 (extAbsE (TINT_DEF_00028_l1Sub (f (σ k₀)) F) y)) x) := by
        have hN3 := hnull_union (hnull_union (h80.2.2.1 1 0 (hf n) (hf n)).2.2.2.1
          (h80.2.2.1 1 0 (hf (σ k₀)) (hf (σ k₀))).2.2.2.1)
          (h80.2.2.1 1 0 hdct.1 hdct.1).2.2.2.1
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN3
        by_contra hnot; simp at hnot
        obtain ⟨⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩, ⟨r3, hr3⟩⟩ := hnot
        apply hx
        unfold extAbsE TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add extSmul
          TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
        dsimp only
        rw [hr1, hr2, hr3]
        show |r1 + -r3| ≤ 1 * |r1 + -r2| + 1 * |r2 + -r3|
        have h1 := abs_add_le (r1 + -r2) (r2 + -r3)
        have heq : (r1 + -r2) + (r2 + -r3) = r1 + -r3 := by ring
        rw [heq] at h1; linarith
      have hm := (h80.2.2.1 1 0 hA hBC.2.2.2.2.1).2.2.2.2.2.2.2.2.1 hle_ae
      rw [hBC.2.2.2.2.2.1] at hm; linarith
    have h1 := hN₁ n hn (σ k₀) hσk₀
    have h2 := hK k₀ (le_max_left K N₁)
    have hnn2 : 0 ≤ TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (f (σ k₀)) F)) := by
      have hsub := (h80.2.2.1 1 (-1) (hf (σ k₀)) hdct.1).2.2.2.2.1
      have hae : TINT_DEF_00058_DaniellAE D (fun x =>
          TINT_DEF_00028_l1Sub (f (σ k₀)) F x =
          TINT_DEF_00028_l1Add (fun y => extSmul 1 (f (σ k₀) y)) (fun y => extSmul (-1) (F y)) x) := by
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_)
          (hnull_union (h80.2.2.1 1 0 (hf (σ k₀)) (hf (σ k₀))).2.2.2.1 (h80.2.2.1 1 0 hdct.1 hdct.1).2.2.2.1)
        by_contra hnot; simp at hnot; obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := hnot; apply hx
        unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
        dsimp only
        rw [hr1, hr2]; show TINT_DEF_00015_ExtReal.finite (r1 + -r2) = .finite (1 * r1 + (-1) * r2); ring_nf
      have hL1 := (h80.2.2.1 1 0 (h80.2.1 hsub hae).1 (h80.2.1 hsub hae).1).2.2.1
      rw [← h0_int]
      exact (h80.2.2.1 1 0 h0_L1 hL1).2.2.2.2.2.2.2.2.1
        (hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx (by
          unfold ofRealFun extAbsE; dsimp only
          cases h_abs : extAbs (TINT_DEF_00028_l1Sub (f (σ k₀)) F x) with
          | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
          | finite r hr => exact hr)))
          hp68.2.2.2.2.2.2.1.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn2] at h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn]
    linarith
  -- Paso B: Estructura de espacio normado real sobre L¹(I) := Quotient (daniellSetoid D)
  let L1Sub := { u : X → TINT_DEF_00015_ExtReal // u ∈ TINT_DEF_00058_DaniellL1 D }
  let addSub : L1Sub → L1Sub → L1Sub := fun f g =>
    ⟨TINT_DEF_00028_l1Add (fun x => extSmul 1 (f.1 x)) (fun x => extSmul 1 (g.1 x)),
      (h80.2.2.1 1 1 f.2 g.2).2.2.2.2.1⟩
  let negSub : L1Sub → L1Sub := fun f =>
    ⟨TINT_DEF_00028_l1Add (fun x => extSmul (-1) (f.1 x)) (fun x => extSmul 0 (f.1 x)),
      (h80.2.2.1 (-1) 0 f.2 f.2).2.2.2.2.1⟩
  let smulSub : ℝ → L1Sub → L1Sub := fun α f =>
    ⟨TINT_DEF_00028_l1Add (fun x => extSmul α (f.1 x)) (fun x => extSmul 0 (f.1 x)),
      (h80.2.2.1 α 0 f.2 f.2).2.2.2.2.1⟩
  let zeroSub : L1Sub := ⟨ofRealFun (fun _ => 0), h0_L1⟩
  have hadd_eval : ∀ (f g : L1Sub), TINT_DEF_00058_DaniellAE D (fun x =>
      ∃ rf rg : ℝ, f.1 x = .finite rf ∧ g.1 x = .finite rg ∧
        (addSub f g).1 x = .finite (rf + rg)) := fun f g => by
    refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_)
      (hnull_union (h80.2.2.1 1 0 f.2 f.2).2.2.2.1 (h80.2.2.1 1 0 g.2 g.2).2.2.2.1)
    by_contra hnot; simp at hnot; obtain ⟨⟨rf, hrf⟩, ⟨rg, hrg⟩⟩ := hnot; apply hx
    refine ⟨rf, rg, hrf, hrg, ?_⟩
    unfold addSub TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
    dsimp only
    rw [hrf, hrg]; show TINT_DEF_00015_ExtReal.finite (1 * rf + 1 * rg) = .finite (rf + rg); ring_nf
  have hsmul_eval : ∀ (α : ℝ) (f : L1Sub), TINT_DEF_00058_DaniellAE D (fun x =>
      ∃ rf : ℝ, f.1 x = .finite rf ∧ (smulSub α f).1 x = .finite (α * rf)) := fun α f => by
    refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) (h80.2.2.1 1 0 f.2 f.2).2.2.2.1
    by_contra hnot; simp at hnot; obtain ⟨rf, hrf⟩ := hnot; apply hx
    refine ⟨rf, hrf, ?_⟩
    unfold smulSub TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
    dsimp only
    rw [hrf]; show TINT_DEF_00015_ExtReal.finite (α * rf + 0 * rf) = .finite (α * rf); ring_nf
  have hneg_eval : ∀ (f : L1Sub), TINT_DEF_00058_DaniellAE D (fun x =>
      ∃ rf : ℝ, f.1 x = .finite rf ∧ (negSub f).1 x = .finite (-rf)) := fun f => by
    refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) (h80.2.2.1 1 0 f.2 f.2).2.2.2.1
    by_contra hnot; simp at hnot; obtain ⟨rf, hrf⟩ := hnot; apply hx
    refine ⟨rf, hrf, ?_⟩
    unfold negSub TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
    dsimp only
    rw [hrf]; show TINT_DEF_00015_ExtReal.finite ((-1) * rf + 0 * rf) = .finite (-rf); ring_nf
  -- Helper para elevar propiedades a.e. a igualdad en el cociente
  let qAdd : TINT_COR_00026_DaniellL1Quot D → TINT_COR_00026_DaniellL1Quot D → TINT_COR_00026_DaniellL1Quot D :=
    Quotient.lift₂ (fun f g => Quotient.mk (daniellSetoid D) (addSub f g)) fun f₁ g₁ f₂ g₂ hf hg => by
      apply Quotient.sound
      have hN := hnull_union (hnull_union hf hg) (hnull_union (hadd_eval f₁ g₁) (hadd_eval f₂ g₂))
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
      by_contra hnot; simp at hnot
      obtain ⟨⟨he1, he2⟩, ⟨⟨rf1, hrf1, rg1, hrg1, h1⟩, ⟨rf2, hrf2, rg2, hrg2, h2⟩⟩⟩ := hnot
      apply hx; rw [h1, h2]
      have er1 : rf1 = rf2 := by have := hrf1.symm.trans (he1.trans hrf2); injection this
      have er2 : rg1 = rg2 := by have := hrg1.symm.trans (he2.trans hrg2); injection this
      rw [er1, er2]
  let qNeg : TINT_COR_00026_DaniellL1Quot D → TINT_COR_00026_DaniellL1Quot D :=
    Quotient.lift (fun f => Quotient.mk (daniellSetoid D) (negSub f)) fun f₁ f₂ hf => by
      apply Quotient.sound
      have hN := hnull_union hf (hnull_union (hneg_eval f₁) (hneg_eval f₂))
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
      by_contra hnot; simp at hnot
      obtain ⟨he, ⟨⟨r1, hr1, hn1⟩, ⟨r2, hr2, hn2⟩⟩⟩ := hnot
      apply hx; rw [hn1, hn2]
      have er : r1 = r2 := by have := hr1.symm.trans (he.trans hr2); injection this
      rw [er]
  let qSmul : ℝ → TINT_COR_00026_DaniellL1Quot D → TINT_COR_00026_DaniellL1Quot D := fun α =>
    Quotient.lift (fun f => Quotient.mk (daniellSetoid D) (smulSub α f)) fun f₁ f₂ hf => by
      apply Quotient.sound
      have hN := hnull_union hf (hnull_union (hsmul_eval α f₁) (hsmul_eval α f₂))
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
      by_contra hnot; simp at hnot
      obtain ⟨he, ⟨⟨r1, hr1, hs1⟩, ⟨r2, hr2, hs2⟩⟩⟩ := hnot
      apply hx; rw [hs1, hs2]
      have er : r1 = r2 := by have := hr1.symm.trans (he.trans hr2); injection this
      rw [er]
  let qNorm : TINT_COR_00026_DaniellL1Quot D → ℝ :=
    Quotient.lift (fun f => TINT_DEF_00058_daniellIntegral D (extAbsE f.1)) fun f₁ f₂ hf => by
      have hae : TINT_DEF_00058_DaniellAE D (fun x => extAbsE f₂.1 x = extAbsE f₁.1 x) :=
        hp68.2.2.2.2.2.2.1.2.1 (fun x hx => by
          by_contra hnot; simp at hnot; exact hx (by unfold extAbsE; dsimp only; rw [hnot])) hf
      exact (h80.2.1 (h80.2.2.1 1 0 f₁.2 f₁.2).2.2.1 hae).2.symm
  let N : TINT_DEF_00035_RealNormedSpace (TINT_COR_00026_DaniellL1Quot D) :=
    { zero := Quotient.mk (daniellSetoid D) zeroSub
      add := qAdd
      neg := qNeg
      smul := qSmul
      add_assoc := fun u v w => Quotient.inductionOn₃ u v w fun f g h => by
        apply Quotient.sound
        have hN := hnull_union (hnull_union (hadd_eval f g) (hadd_eval (addSub f g) h))
          (hnull_union (hadd_eval g h) (hadd_eval f (addSub g h)))
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
        by_contra hnot; simp at hnot
        obtain ⟨⟨⟨rf, hrf, rg, hrg, hfg⟩, ⟨rfg, hrfg, rh, hrh, hlhs⟩⟩,
                ⟨⟨rg', hrg', rh', hrh', hgh⟩, ⟨rf', hrf', rgh, hrgh, hrhs⟩⟩⟩ := hnot
        apply hx; rw [hlhs, hrhs]
        have e1 : rf = rf' := by have := hrf.symm.trans hrf'; injection this
        have e2 : rg = rg' := by have := hrg.symm.trans hrg'; injection this
        have e3 : rh = rh' := by have := hrh.symm.trans hrh'; injection this
        have e4 : rfg = rf + rg := by have := hrfg.symm.trans hfg; injection this
        have e5 : rgh = rg' + rh' := by have := hrgh.symm.trans hgh; injection this
        rw [e4, e5, e1, e2, e3]; congr 1; ring
      add_comm := fun u v => Quotient.inductionOn₂ u v fun f g => by
        apply Quotient.sound
        have hN := hnull_union (hadd_eval f g) (hadd_eval g f)
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
        by_contra hnot; simp at hnot
        obtain ⟨⟨rf, hrf, rg, hrg, h1⟩, ⟨rg', hrg', rf', hrf', h2⟩⟩ := hnot
        apply hx; rw [h1, h2]
        have e1 : rf = rf' := by have := hrf.symm.trans hrf'; injection this
        have e2 : rg = rg' := by have := hrg.symm.trans hrg'; injection this
        rw [e1, e2]; congr 1; ring
      zero_add := fun u => Quotient.inductionOn u fun f => by
        apply Quotient.sound
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) (hadd_eval zeroSub f)
        by_contra hnot; simp at hnot
        obtain ⟨r0, hr0, rf, hrf, h1⟩ := hnot
        apply hx; rw [h1, hrf]
        have e0 : r0 = 0 := by have := hr0; change TINT_DEF_00015_ExtReal.finite 0 = .finite r0 at this; injection this with h; exact h.symm
        rw [e0, zero_add]
      neg_add_cancel := fun u => Quotient.inductionOn u fun f => by
        apply Quotient.sound
        have hN := hnull_union (hneg_eval f) (hadd_eval (negSub f) f)
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
        by_contra hnot; simp at hnot
        obtain ⟨⟨rf, hrf, hnf⟩, ⟨rnf, hrnf, rf', hrf', hsum⟩⟩ := hnot
        apply hx; rw [hsum]
        have e1 : rf = rf' := by have := hrf.symm.trans hrf'; injection this
        have e2 : rnf = -rf := by have := hrnf.symm.trans hnf; injection this
        rw [e2, ← e1]; change TINT_DEF_00015_ExtReal.finite (-rf + rf) = .finite 0; congr 1; ring
      one_smul := fun u => Quotient.inductionOn u fun f => by
        apply Quotient.sound
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) (hsmul_eval 1 f)
        by_contra hnot; simp at hnot; obtain ⟨rf, hrf, h1⟩ := hnot
        apply hx; rw [h1, hrf]
      mul_smul := fun a b u => Quotient.inductionOn u fun f => by
        apply Quotient.sound
        have hN := hnull_union (hsmul_eval (a * b) f) (hnull_union (hsmul_eval b f) (hsmul_eval a (smulSub b f)))
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
        by_contra hnot; simp at hnot
        obtain ⟨⟨rf, hrf, h1⟩, ⟨⟨rf', hrf', h2⟩, ⟨rbf, hrbf, h3⟩⟩⟩ := hnot
        apply hx; rw [h1, h3]
        have e1 : rf = rf' := by have := hrf.symm.trans hrf'; injection this
        have e2 : rbf = b * rf' := by have := hrbf.symm.trans h2; injection this
        rw [e2, ← e1]; congr 1; ring
      smul_add := fun a u v => Quotient.inductionOn₂ u v fun f g => by
        apply Quotient.sound
        have hN := hnull_union (hnull_union (hadd_eval f g) (hsmul_eval a (addSub f g)))
          (hnull_union (hnull_union (hsmul_eval a f) (hsmul_eval a g)) (hadd_eval (smulSub a f) (smulSub a g)))
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
        by_contra hnot; simp at hnot
        obtain ⟨⟨⟨rf, hrf, rg, hrg, hfg⟩, ⟨rfg, hrfg, hlhs⟩⟩,
                ⟨⟨⟨rf', hrf', haf⟩, ⟨rg', hrg', hag⟩⟩, ⟨raf, hraf, rag, hrag, hrhs⟩⟩⟩ := hnot
        apply hx; rw [hlhs, hrhs]
        have e1 : rf = rf' := by have := hrf.symm.trans hrf'; injection this
        have e2 : rg = rg' := by have := hrg.symm.trans hrg'; injection this
        have e3 : rfg = rf + rg := by have := hrfg.symm.trans hfg; injection this
        have e4 : raf = a * rf' := by have := hraf.symm.trans haf; injection this
        have e5 : rag = a * rg' := by have := hrag.symm.trans hag; injection this
        rw [e3, e4, e5, e1, e2]; congr 1; ring
      add_smul := fun a b u => Quotient.inductionOn u fun f => by
        apply Quotient.sound
        have hN := hnull_union (hsmul_eval (a + b) f)
          (hnull_union (hnull_union (hsmul_eval a f) (hsmul_eval b f)) (hadd_eval (smulSub a f) (smulSub b f)))
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
        by_contra hnot; simp at hnot
        obtain ⟨⟨rf, hrf, hlhs⟩, ⟨⟨⟨rf1, hrf1, haf⟩, ⟨rf2, hrf2, hbf⟩⟩, ⟨raf, hraf, rbf, hrbf, hrhs⟩⟩⟩ := hnot
        apply hx; rw [hlhs, hrhs]
        have e1 : rf = rf1 := by have := hrf.symm.trans hrf1; injection this
        have e2 : rf = rf2 := by have := hrf.symm.trans hrf2; injection this
        have e3 : raf = a * rf1 := by have := hraf.symm.trans haf; injection this
        have e4 : rbf = b * rf2 := by have := hrbf.symm.trans hbf; injection this
        rw [e3, e4, ← e1, ← e2]; congr 1; ring
      norm := qNorm
      norm_nonneg := fun u => Quotient.inductionOn u fun f => by
        dsimp [qNorm]
        rw [← h0_int]
        exact (h80.2.2.1 1 0 h0_L1 (h80.2.2.1 1 0 f.2 f.2).2.2.1).2.2.2.2.2.2.2.2.1
          (hp68.2.2.2.2.2.2.1.2.1 (fun x hx => False.elim (hx (by
            unfold ofRealFun extAbsE; dsimp only
            cases h_abs : extAbs (f.1 x) with
            | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
            | finite r hr => exact hr)))
            hp68.2.2.2.2.2.2.1.1)
      norm_eq_zero_iff := fun u => Quotient.inductionOn u fun f => by
        dsimp [qNorm]
        rw [hnorm_zero_iff f.2]
        exact ⟨fun hae => Quotient.sound hae, fun hq => Quotient.exact hq⟩
      norm_smul := fun a u => Quotient.inductionOn u fun f => by
        dsimp [qNorm, qSmul]
        have hfa := (h80.2.2.1 1 0 f.2 f.2).2.2.1
        have hae : TINT_DEF_00058_DaniellAE D (fun x =>
            extAbsE (smulSub a f).1 x =
              TINT_DEF_00028_l1Add (fun y => extSmul |a| (extAbsE f.1 y)) (fun y => extSmul 0 (extAbsE f.1 y)) x) := by
          refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) (hsmul_eval a f)
          by_contra hnot; simp at hnot; obtain ⟨rf, hrf, h1⟩ := hnot; apply hx
          unfold extAbsE TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
          dsimp only
          rw [h1, hrf]
          show TINT_DEF_00015_ExtReal.finite |a * rf| = .finite (|a| * |rf| + 0 * |rf|)
          rw [abs_mul, zero_mul, add_zero]
        have hlin := h80.2.2.1 |a| 0 hfa hfa
        have hres := h80.2.1 hlin.2.2.2.2.1 hae
        rw [hres.2, hlin.2.2.2.2.2.1]; ring
      norm_add_le := fun u v => Quotient.inductionOn₂ u v fun f g => by
        dsimp [qNorm, qAdd]
        have hfa := (h80.2.2.1 1 0 f.2 f.2).2.2.1
        have hga := (h80.2.2.1 1 0 g.2 g.2).2.2.1
        have hsum := h80.2.2.1 1 1 hfa hga
        have hle_ae : TINT_DEF_00058_DaniellAE D (fun x =>
            extAbsE (addSub f g).1 x ≤
              TINT_DEF_00028_l1Add (fun y => extSmul 1 (extAbsE f.1 y)) (fun y => extSmul 1 (extAbsE g.1 y)) x) := by
          refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) (hadd_eval f g)
          by_contra hnot; simp at hnot; obtain ⟨rf, hrf, rg, hrg, h1⟩ := hnot; apply hx
          unfold extAbsE TINT_DEF_00028_l1Add extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
          dsimp only
          rw [h1, hrf, hrg]
          show |rf + rg| ≤ 1 * |rf| + 1 * |rg|
          linarith [abs_add_le rf rg]
        have hm := (h80.2.2.1 1 0 (h80.2.2.1 1 0 (addSub f g).2 (addSub f g).2).2.2.1
          hsum.2.2.2.2.1).2.2.2.2.2.2.2.2.1 hle_ae
        rw [hsum.2.2.2.2.2.1] at hm; linarith }
  -- Helper: distancia en N coincide con Î(|u -_I v|)
  have hnorm_sub : ∀ (u v : L1Sub),
      N.norm (N.add (Quotient.mk (daniellSetoid D) u) (N.neg (Quotient.mk (daniellSetoid D) v))) =
        TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub u.1 v.1)) := by
    intro u v
    change TINT_DEF_00058_daniellIntegral D (extAbsE (addSub u (negSub v)).1) = _
    have hae : TINT_DEF_00058_DaniellAE D (fun x =>
        extAbsE (TINT_DEF_00028_l1Sub u.1 v.1) x = extAbsE (addSub u (negSub v)).1 x) := by
      have hN := hnull_union (hneg_eval v) (hadd_eval u (negSub v))
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hN
      by_contra hnot; simp at hnot
      obtain ⟨⟨rv, hrv, hnv⟩, ⟨ru, hru, rnv, hrnv, hsum⟩⟩ := hnot
      apply hx
      have er : rnv = -rv := by have := hrnv.symm.trans hnv; injection this
      unfold extAbsE TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add
      dsimp only
      rw [hsum, hru, hrv, er]; rfl
    exact (h80.2.1 (h80.2.2.1 1 0 (addSub u (negSub v)).2 (addSub u (negSub v)).2).2.2.1 hae).2.symm
  refine ⟨N, fun _ => rfl, ?_, ?_, hcomplete_L1⟩
  -- Completitud de Banach de N
  · intro qseq hq_cauchy
    let rep : ℕ → L1Sub := fun n => (Quotient.exists_rep (qseq n)).choose
    have hrep : ∀ n, Quotient.mk (daniellSetoid D) (rep n) = qseq n :=
      fun n => (Quotient.exists_rep (qseq n)).choose_spec
    have hcauchy_rep : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ N₀,
        TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (rep n).1 (rep m).1)) < ε := by
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hq_cauchy ε hε
      refine ⟨N₀, fun n hn m hm => ?_⟩
      rw [← hnorm_sub (rep n) (rep m), hrep n, hrep m]
      exact hN₀ n hn m hm
    obtain ⟨F, _, _, hFL1, htend, _⟩ := hcomplete_L1 (fun n => (rep n).1) (fun n => (rep n).2) hcauchy_rep
    refine ⟨Quotient.mk (daniellSetoid D) ⟨F, hFL1⟩, ?_⟩
    unfold TINT_DEF_00035_TendstoNorm
    have heq : (fun n => N.norm (N.add (qseq n) (N.neg (Quotient.mk (daniellSetoid D) ⟨F, hFL1⟩)))) =
        fun n => TINT_DEF_00058_daniellIntegral D (extAbsE (TINT_DEF_00028_l1Sub (rep n).1 F)) := by
      funext n; rw [← hrep n, hnorm_sub (rep n) ⟨F, hFL1⟩]
    rw [heq]; exact htend
  -- Densidad de [ℰ] en L¹(I)
  · intro q ε hε
    obtain ⟨f, rfl⟩ := Quotient.exists_rep q
    obtain ⟨φ, hφ, hlt⟩ := h80.2.2.2 f.2 ε hε
    have hφL1 : ofRealFun φ ∈ TINT_DEF_00058_DaniellL1 D :=
      (hp68.1 (hup.2.1 hφ).1).2 (by rw [(hup.2.1 hφ).2]; trivial) |>.1
    refine ⟨Quotient.mk (daniellSetoid D) ⟨ofRealFun φ, hφL1⟩, ⟨φ, hφ, rfl⟩, ?_⟩
    rw [hnorm_sub f ⟨ofRealFun φ, hφL1⟩]
    exact hlt

end TratadoIntegracion.Chapter15.DaniellExtension
