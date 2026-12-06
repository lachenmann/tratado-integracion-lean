import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import Mathlib.Analysis.Real.Sqrt

/-!
# Capítulo 6, Sección 6.2 — Funciones medibles y aproximación por funciones simples

Certificación en nivel `lean-structural` sobre `ℝ` de los cinco resultados de §6.2
de `TINT-C06 v1.0.0` (`choice-use: none` en todos los nodos):

- `TINT-DEF-00023` (§6.2.1): `σ`-álgebra traza `ℳ_E`, funciones `ℳ`-medibles con valores en
  `ExtReal`, `NNExtReal` y `ℝ`, y especializaciones Borel-medibles y Lebesgue-medibles.
- `TINT-PRO-00029` (§6.2.2): Equivalencia de los cuatro rayos (`>`, `≥`, `<`, `≤`),
  caracterización por conjuntos de Borel `ℬ(ℝ)` más `{+∞}` y `{-∞}`, medibilidad de funciones
  continuas en la topología `ℓ_∞` de `ℝⁿ` (y sobre intervalos de `ℝ`), y composición con
  funciones Borel-medibles o continuas.
- `TINT-PRO-00030` (§6.2.3): Estabilidad algebraica (`c·f`, `f+g` sobre su dominio `D ∈ ℳ`,
  `f·g` bajo `TINT-CNV-00002`, `|f|`, `f⁺`, `f⁻`, `max`, `min`) y bajo límites numerables
  (`sup`, `inf`, `limsup`, `liminf` y límite puntual).
- `TINT-DEF-00024` (§6.2.4): Funciones simples medibles no negativas, representación canónica
  y construcción por combinaciones lineales finitas de indicatrices medibles.
- `TINT-THM-00028` (§6.2.5): Teorema de aproximación por funciones simples diádicas explícitas
  `0 ≤ s_0 ≤ s_1 ≤ ... ≤ f` con convergencia puntual universal en `[0, +∞]` y convergencia
  uniforme sobre todo subconjunto donde `f` está acotada.

Sin importaciones de teoría de la medida, reales extendidos preconstruidos ni integración
de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter6.MeasurableFunctions

open Function
open TratadoIntegracion.Chapter3.MultipleRiemann
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure

/-! ### `TINT-DEF-00023` (§6.2.1): `σ`-álgebra traza y funciones `ℳ`-medibles -/

/-- `TINT-DEF-00023`: `σ`-álgebra traza `ℳ_E := { A ∩ E | A ∈ ℳ }` representada sobre el
subtipo `E : Set X`. -/
def TINT_DEF_00023_traceSigma {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) (E : Set X) :
    TINT_DEF_00017_SigmaAlgebra E where
  sets := { S : Set E | ∃ A ∈ M.sets, S = ((↑) : E → X) ⁻¹' A }
  univ_mem := ⟨Set.univ, M.univ_mem, rfl⟩
  compl_mem := by
    rintro S ⟨A, hA, rfl⟩
    exact ⟨Aᶜ, M.compl_mem hA, rfl⟩
  iUnion_mem := by
    intro f hf
    classical
    refine ⟨⋃ n, (hf n).choose, M.iUnion_mem _ (fun n => (hf n).choose_spec.1), ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨n, hxn⟩
      have hEq := (hf n).choose_spec.2
      exact ⟨n, by rw [hEq] at hxn; exact hxn⟩
    · rintro ⟨n, hxn⟩
      have hEq := (hf n).choose_spec.2
      exact ⟨n, by rw [hEq]; exact hxn⟩

/-- Si `E ∈ ℳ`, entonces `S ⊆ E` pertenece a `ℳ_E` si y sólo si su imagen en `X` pertenece a `ℳ`. -/
lemma traceSigma_mem_iff {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {E : Set X}
    (hE : E ∈ M.sets) (S : Set E) :
    S ∈ (TINT_DEF_00023_traceSigma M E).sets ↔ (((↑) : E → X) '' S) ∈ M.sets := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hEq : (((↑) : E → X) '' (((↑) : E → X) ⁻¹' A)) = A ∩ E := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨y, hyE⟩, hyA, rfl⟩; exact ⟨hyA, hyE⟩
      · rintro ⟨hxA, hxE⟩; exact ⟨⟨x, hxE⟩, hxA, rfl⟩
    rw [hEq]
    exact M.inter_mem hA hE
  · intro hS
    refine ⟨((↑) : E → X) '' S, hS, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hEq⟩
      have : y = x := Subtype.ext hEq
      rwa [← this]

/-- `TINT-DEF-00023`: Función `ℳ`-medible con valores en la recta real extendida `ℝ̄`. -/
def TINT_DEF_00023_ExtMeasurable {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (f : X → TINT_DEF_00015_ExtReal) : Prop :=
  ∀ a : ℝ, { x : X | TINT_DEF_00015_ExtReal.finite a < f x } ∈ M.sets

/-- `TINT-DEF-00023`: Función `ℳ`-medible no negativa con valores en `[0, +∞]`. -/
def TINT_DEF_00023_NNMeasurable {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (f : X → TINT_DEF_00015_NNExtReal) : Prop :=
  TINT_DEF_00023_ExtMeasurable M (fun x => (f x).toExtReal)

/-- `TINT-DEF-00023`: Función real `ℳ`-medible `f : X → ℝ` vista en `ℝ̄`. -/
def TINT_DEF_00023_RealMeasurable {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (f : X → ℝ) : Prop :=
  TINT_DEF_00023_ExtMeasurable M (fun x => TINT_DEF_00015_ExtReal.finite (f x))

/-- `TINT-DEF-00023`: Especializaciones Borel-medible y Lebesgue-medible en `ℝⁿ` y `ℝ`. -/
def TINT_DEF_00023_BorelMeasurable {n : ℕ} (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) : Prop :=
  TINT_DEF_00023_ExtMeasurable (TINT_DEF_00019_borelSigma n) f

def TINT_DEF_00023_BorelMeasurableR (f : ℝ → TINT_DEF_00015_ExtReal) : Prop :=
  TINT_DEF_00023_ExtMeasurable TINT_DEF_00019_borelSigmaR f

def TINT_DEF_00023_LebesgueMeasurable {n : ℕ} (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) : Prop :=
  TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma n) f

def TINT_DEF_00023_LebesgueMeasurableR (f : ℝ → TINT_DEF_00015_ExtReal) : Prop :=
  TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D f

/-- Toda función Borel-medible en `ℝ` es Lebesgue-medible en `ℝ`. -/
lemma borelMeasurableR_imp_lebesgueMeasurableR {f : ℝ → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_BorelMeasurableR f) : TINT_DEF_00023_LebesgueMeasurableR f :=
  fun a => borelR_subset_lebesgue1D (hf a)

/-! ### `TINT-PRO-00029` (§6.2.2): Rayos equivalentes, Borel, continuas y composición -/

/-- `TINT-PRO-00029` (Parte 1): Equivalencia de las cuatro condiciones de rayos en `ℝ̄`. -/
theorem TINT_PRO_00029_ray_equivalences {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (f : X → TINT_DEF_00015_ExtReal) :
    (TINT_DEF_00023_ExtMeasurable M f ↔
      ∀ a : ℝ, { x : X | TINT_DEF_00015_ExtReal.finite a ≤ f x } ∈ M.sets) ∧
    (TINT_DEF_00023_ExtMeasurable M f ↔
      ∀ a : ℝ, { x : X | f x < TINT_DEF_00015_ExtReal.finite a } ∈ M.sets) ∧
    (TINT_DEF_00023_ExtMeasurable M f ↔
      ∀ a : ℝ, { x : X | f x ≤ TINT_DEF_00015_ExtReal.finite a } ∈ M.sets) := by
  have hab : TINT_DEF_00023_ExtMeasurable M f ↔
      ∀ a : ℝ, { x : X | TINT_DEF_00015_ExtReal.finite a ≤ f x } ∈ M.sets := by
    constructor
    · intro hf a
      have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a ≤ f x } =
          ⋂ k : ℕ, { x : X | TINT_DEF_00015_ExtReal.finite (a - 1 / ((k : ℝ) + 1)) < f x } := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro hx k
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          have hlt : TINT_DEF_00015_ExtReal.finite (a - 1 / ((k : ℝ) + 1)) <
              TINT_DEF_00015_ExtReal.finite a := by
            show a - 1 / ((k : ℝ) + 1) < a
            linarith
          exact lt_of_lt_of_le hlt hx
        · intro hx
          cases hfx : f x with
          | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
          | negInf =>
            have h0 := hx 0
            rw [hfx] at h0
            exact False.elim h0
          | finite r =>
            show a ≤ r
            by_contra hlt
            push Not at hlt
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            have hkx := hx k
            rw [hfx] at hkx
            have h1 : a - 1 / ((k : ℝ) + 1) < r := hkx
            linarith
      rw [hEq]
      exact M.iInter_mem _ fun k => hf (a - 1 / ((k : ℝ) + 1))
    · intro hge a
      have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < f x } =
          ⋃ k : ℕ, { x : X | TINT_DEF_00015_ExtReal.finite (a + 1 / ((k : ℝ) + 1)) ≤ f x } := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro hx
          cases hfx : f x with
          | negInf => rw [hfx] at hx; exact False.elim hx
          | posInf => exact ⟨0, TINT_DEF_00015_ExtReal.le_posInf _⟩
          | finite r =>
            rw [hfx] at hx
            have h1 : a < r := hx
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
            refine ⟨k, ?_⟩
            show a + 1 / ((k : ℝ) + 1) ≤ r
            linarith
        · rintro ⟨k, hkx⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          have hlt : TINT_DEF_00015_ExtReal.finite a <
              TINT_DEF_00015_ExtReal.finite (a + 1 / ((k : ℝ) + 1)) := by
            show a < a + 1 / ((k : ℝ) + 1)
            linarith
          exact lt_of_lt_of_le hlt hkx
      rw [hEq]
      exact M.iUnion_mem _ fun k => hge (a + 1 / ((k : ℝ) + 1))
  have had : TINT_DEF_00023_ExtMeasurable M f ↔
      ∀ a : ℝ, { x : X | f x ≤ TINT_DEF_00015_ExtReal.finite a } ∈ M.sets := by
    constructor
    · intro hf a
      have hEq : { x : X | f x ≤ TINT_DEF_00015_ExtReal.finite a } =
          { x : X | TINT_DEF_00015_ExtReal.finite a < f x }ᶜ := by
        ext x; simp [not_lt]
      rw [hEq]; exact M.compl_mem (hf a)
    · intro hle a
      have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < f x } =
          { x : X | f x ≤ TINT_DEF_00015_ExtReal.finite a }ᶜ := by
        ext x; simp [not_le]
      rw [hEq]; exact M.compl_mem (hle a)
  have hbc : (∀ a : ℝ, { x : X | TINT_DEF_00015_ExtReal.finite a ≤ f x } ∈ M.sets) ↔
      (∀ a : ℝ, { x : X | f x < TINT_DEF_00015_ExtReal.finite a } ∈ M.sets) := by
    constructor
    · intro hge a
      have hEq : { x : X | f x < TINT_DEF_00015_ExtReal.finite a } =
          { x : X | TINT_DEF_00015_ExtReal.finite a ≤ f x }ᶜ := by
        ext x; simp [not_le]
      rw [hEq]; exact M.compl_mem (hge a)
    · intro hlt a
      have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a ≤ f x } =
          { x : X | f x < TINT_DEF_00015_ExtReal.finite a }ᶜ := by
        ext x; simp [not_lt]
      rw [hEq]; exact M.compl_mem (hlt a)
  exact ⟨hab, hab.trans hbc, had⟩

/-- Preimagen finita en `ℝ` de un conjunto `B ⊆ ℝ` por una función `f : X → ℝ̄`. -/
def finitePreimage {X : Type*} (f : X → TINT_DEF_00015_ExtReal) (B : Set ℝ) : Set X :=
  { x : X | ∃ r ∈ B, f x = TINT_DEF_00015_ExtReal.finite r }

/-- `TINT-PRO-00029` (Parte 2): Caracterización de medibilidad por preimágenes de conjuntos
de Borel `ℬ(ℝ)` (y en el caso real por preimágenes de abiertos o borelianos). -/
theorem TINT_PRO_00029_borel_characterization {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) :
    (∀ f : X → TINT_DEF_00015_ExtReal,
      TINT_DEF_00023_ExtMeasurable M f ↔
        (∀ B ∈ TINT_DEF_00019_borelSigmaR.sets, finitePreimage f B ∈ M.sets) ∧
        { x : X | f x = TINT_DEF_00015_ExtReal.posInf } ∈ M.sets ∧
        { x : X | f x = TINT_DEF_00015_ExtReal.negInf } ∈ M.sets) ∧
    (∀ f : X → ℝ,
      (TINT_DEF_00023_RealMeasurable M f ↔
        ∀ B ∈ TINT_DEF_00019_borelSigmaR.sets, f ⁻¹' B ∈ M.sets) ∧
      (TINT_DEF_00023_RealMeasurable M f ↔
        ∀ U : Set ℝ, IsOpen U → f ⁻¹' U ∈ M.sets)) := by
  have hExt : ∀ f : X → TINT_DEF_00015_ExtReal,
      TINT_DEF_00023_ExtMeasurable M f ↔
        (∀ B ∈ TINT_DEF_00019_borelSigmaR.sets, finitePreimage f B ∈ M.sets) ∧
        { x : X | f x = TINT_DEF_00015_ExtReal.posInf } ∈ M.sets ∧
        { x : X | f x = TINT_DEF_00015_ExtReal.negInf } ∈ M.sets := by
    intro f
    constructor
    · intro hf
      have hposInf : { x : X | f x = TINT_DEF_00015_ExtReal.posInf } ∈ M.sets := by
        have hEq : { x : X | f x = TINT_DEF_00015_ExtReal.posInf } =
            ⋂ k : ℕ, { x : X | TINT_DEF_00015_ExtReal.finite (k : ℝ) < f x } := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_iInter]
          constructor
          · intro hx k; rw [hx]; trivial
          · intro hx
            cases hfx : f x with
            | posInf => rfl
            | negInf => have h0 := hx 0; rw [hfx] at h0; exact False.elim h0
            | finite r =>
              obtain ⟨k, hk⟩ := exists_nat_gt r
              have hkx := hx k
              rw [hfx] at hkx
              have h1 : (k : ℝ) < r := hkx
              linarith
        rw [hEq]
        exact M.iInter_mem _ fun k => hf (k : ℝ)
      have hnegInf : { x : X | f x = TINT_DEF_00015_ExtReal.negInf } ∈ M.sets := by
        have hlt := (TINT_PRO_00029_ray_equivalences M f).2.1.mp hf
        have hEq : { x : X | f x = TINT_DEF_00015_ExtReal.negInf } =
            ⋂ k : ℕ, { x : X | f x < TINT_DEF_00015_ExtReal.finite (-(k : ℝ)) } := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_iInter]
          constructor
          · intro hx k; rw [hx]; trivial
          · intro hx
            cases hfx : f x with
            | negInf => rfl
            | posInf => have h0 := hx 0; rw [hfx] at h0; exact False.elim h0
            | finite r =>
              obtain ⟨k, hk⟩ := exists_nat_gt (-r)
              have hkx := hx k
              rw [hfx] at hkx
              have h1 : r < -(k : ℝ) := hkx
              linarith
        rw [hEq]
        exact M.iInter_mem _ fun k => hlt (-(k : ℝ))
      have huniv : finitePreimage f Set.univ ∈ M.sets := by
        have hEq : finitePreimage f Set.univ =
            ({ x : X | f x = TINT_DEF_00015_ExtReal.posInf } ∪
             { x : X | f x = TINT_DEF_00015_ExtReal.negInf })ᶜ := by
          ext x
          simp only [finitePreimage, Set.mem_setOf_eq, Set.mem_univ, true_and,
            Set.mem_compl_iff, Set.mem_union]
          cases f x with
          | negInf => simp
          | posInf => simp
          | finite r => simp
        rw [hEq]
        exact M.compl_mem (M.union_mem hposInf hnegInf)
      let ℱ : TINT_DEF_00017_SigmaAlgebra ℝ :=
        { sets := { B : Set ℝ | finitePreimage f B ∈ M.sets }
          univ_mem := huniv
          compl_mem := by
            intro B hB
            have hEq : finitePreimage f Bᶜ = finitePreimage f Set.univ \ finitePreimage f B := by
              ext x
              simp only [finitePreimage, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_sdiff,
                Set.mem_univ, true_and]
              constructor
              · rintro ⟨r, hr, hfx⟩
                refine ⟨⟨r, hfx⟩, ?_⟩
                rintro ⟨s, hs, hfs⟩
                have : r = s := TINT_DEF_00015_ExtReal.finite.inj (hfx.symm.trans hfs)
                exact hr (this ▸ hs)
              · rintro ⟨⟨r, hfx⟩, hnot⟩
                refine ⟨r, ?_, hfx⟩
                intro hr
                exact hnot ⟨r, hr, hfx⟩
            show finitePreimage f Bᶜ ∈ M.sets
            rw [hEq]
            exact M.sdiff_mem huniv hB
          iUnion_mem := by
            intro B hB
            have hEq : finitePreimage f (⋃ n, B n) = ⋃ n, finitePreimage f (B n) := by
              ext x
              simp only [finitePreimage, Set.mem_setOf_eq, Set.mem_iUnion]
              constructor
              · rintro ⟨r, ⟨n, hrn⟩, hfx⟩; exact ⟨n, r, hrn, hfx⟩
              · rintro ⟨n, r, hrn, hfx⟩; exact ⟨r, ⟨n, hrn⟩, hfx⟩
            show finitePreimage f (⋃ n, B n) ∈ M.sets
            rw [hEq]
            exact M.iUnion_mem _ hB }
      have hIoi : { E : Set ℝ | ∃ a : ℝ, E = Set.Ioi a } ⊆ ℱ.sets := by
        rintro _ ⟨a, rfl⟩
        show finitePreimage f (Set.Ioi a) ∈ M.sets
        have hEq : finitePreimage f (Set.Ioi a) =
            { x : X | TINT_DEF_00015_ExtReal.finite a < f x } \
              { x : X | f x = TINT_DEF_00015_ExtReal.posInf } := by
          ext x
          simp only [finitePreimage, Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_sdiff]
          cases f x with
          | negInf => simp [LT.lt, TINT_DEF_00015_ExtReal.lt]
          | posInf => simp [LT.lt, TINT_DEF_00015_ExtReal.lt]
          | finite r =>
            simp only [TINT_DEF_00015_ExtReal.finite.injEq, TINT_DEF_00015_ExtReal.finite_lt_finite,
              reduceCtorEq, not_false_eq_true, and_true]
            exact ⟨fun ⟨_, hr1, hEq⟩ => hEq ▸ hr1, fun h => ⟨r, h, rfl⟩⟩
        rw [hEq]
        exact M.sdiff_mem (hf a) hposInf
      have hsub : TINT_DEF_00019_borelSigmaR.sets ⊆ ℱ.sets := by
        rw [← TINT_PRO_00025_borel_generators_R.2.1]
        exact (TINT_PRO_00024_generate_minimal _ (∅ : Set _) (∅ : Set _) ℱ).2.1 hIoi
      exact ⟨fun B hB => hsub hB, hposInf, hnegInf⟩
    · rintro ⟨hBorel, hposInf, _⟩ a
      have hIoi_mem : Set.Ioi a ∈ TINT_DEF_00019_borelSigmaR.sets :=
        fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioi)
      have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < f x } =
          finitePreimage f (Set.Ioi a) ∪ { x : X | f x = TINT_DEF_00015_ExtReal.posInf } := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_union, finitePreimage, Set.mem_Ioi]
        cases f x with
        | negInf => simp [LT.lt, TINT_DEF_00015_ExtReal.lt]
        | posInf => simp [LT.lt, TINT_DEF_00015_ExtReal.lt]
        | finite r =>
          simp only [TINT_DEF_00015_ExtReal.finite_lt_finite, TINT_DEF_00015_ExtReal.finite.injEq,
            reduceCtorEq, or_false]
          exact ⟨fun h => ⟨r, h, rfl⟩, fun ⟨_, hr1, hEq⟩ => hEq ▸ hr1⟩
      rw [hEq]
      exact M.union_mem (hBorel _ hIoi_mem) hposInf
  refine ⟨hExt, fun f => ?_⟩
  have hpre : ∀ B : Set ℝ, finitePreimage (fun x => TINT_DEF_00015_ExtReal.finite (f x)) B = f ⁻¹' B := by
    intro B; ext x; simp [finitePreimage]
  have h1 : TINT_DEF_00023_RealMeasurable M f ↔
      ∀ B ∈ TINT_DEF_00019_borelSigmaR.sets, f ⁻¹' B ∈ M.sets := by
    unfold TINT_DEF_00023_RealMeasurable
    rw [hExt]
    simp only [hpre, reduceCtorEq, Set.setOf_false, M.empty_mem, and_true]
  have h2 : TINT_DEF_00023_RealMeasurable M f ↔
      ∀ U : Set ℝ, IsOpen U → f ⁻¹' U ∈ M.sets := by
    rw [h1]
    constructor
    · intro h U hU
      exact h U (fun _ hN => hN (Set.mem_setOf_eq.mpr hU))
    · intro hOpen B hB
      let ℱ : TINT_DEF_00017_SigmaAlgebra ℝ :=
        { sets := { A : Set ℝ | f ⁻¹' A ∈ M.sets }
          univ_mem := by simpa using M.univ_mem
          compl_mem := fun hA => by simpa [Set.preimage_compl] using M.compl_mem hA
          iUnion_mem := fun g hg => by simpa [Set.preimage_iUnion] using M.iUnion_mem _ hg }
      exact hB ℱ (fun U hU => hOpen U (Set.mem_setOf_eq.mp hU))
  exact ⟨h1, h2⟩

/-- Continuidad relativa a `E ⊆ ℝⁿ` en la topología `ℓ_∞` del Capítulo 5 (`TINT-DEF-00018`). -/
def IsContinuousOnInf {n : ℕ} (E : Set (Fin n → ℝ)) (f : E → ℝ) : Prop :=
  ∀ x : E, ∀ ε > 0, ∃ δ > 0, ∀ y : E,
    y.1 ∈ TINT_DEF_00008_ballInf x.1 δ → |f y - f x| < ε

/-- `TINT-PRO-00029` (Parte 3): Toda función continua en la topología `ℓ_∞` sobre `E ∈ ℬ(ℝⁿ)`
(y en particular toda función continua en `ℝⁿ` o sobre un conjunto boreliano `E ⊆ ℝ`) es
Borel-medible (prueba enteramente determinista sin elección). -/
theorem TINT_PRO_00029_continuous_borel_measurable {n : ℕ} :
    (∀ (E : Set (Fin n → ℝ)) (_hE : E ∈ (TINT_DEF_00019_borelSigma n).sets)
      (f : E → ℝ), IsContinuousOnInf E f →
      TINT_DEF_00023_RealMeasurable (TINT_DEF_00023_traceSigma (TINT_DEF_00019_borelSigma n) E) f) ∧
    (∀ (f : (Fin n → ℝ) → ℝ),
      (∀ x : Fin n → ℝ, ∀ ε > 0, ∃ δ > 0, ∀ y, y ∈ TINT_DEF_00008_ballInf x δ → |f y - f x| < ε) →
      TINT_DEF_00023_RealMeasurable (TINT_DEF_00019_borelSigma n) f) ∧
    (∀ (E : Set ℝ) (f : ℝ → ℝ), ContinuousOn f E →
      TINT_DEF_00023_RealMeasurable (TINT_DEF_00023_traceSigma TINT_DEF_00019_borelSigmaR E)
        (fun x : E => f x.1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _hE f hf a
    let Sa : Set (Fin n → ℝ) := { z : Fin n → ℝ | ∃ hz : z ∈ E, a < f ⟨z, hz⟩ }
    let 𝒰 : Set (Set (Fin n → ℝ)) :=
      { B | ∃ x ∈ Sa, ∃ r > 0, B = TINT_DEF_00008_ballInf x r ∧ B ∩ E ⊆ Sa }
    let Wa : Set (Fin n → ℝ) := ⋃₀ 𝒰
    have hWa_open : TINT_DEF_00018_IsOpenN Wa := by
      refine isOpenN_sUnion ?_
      rintro B ⟨x, _, r, _, rfl, _⟩
      exact isOpenN_ballInf x r
    refine ⟨Wa, TINT_DEF_00019_open_mem_borel hWa_open, ?_⟩
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, TINT_DEF_00015_ExtReal.finite_lt_finite]
    constructor
    · intro hfx
      have hxSa : x.1 ∈ Sa := ⟨x.2, hfx⟩
      obtain ⟨δ, hδ, hcont⟩ := hf x (f x - a) (sub_pos.mpr hfx)
      refine ⟨TINT_DEF_00008_ballInf x.1 δ, ⟨x.1, hxSa, δ, hδ, rfl, ?_⟩, ?_⟩
      · rintro y ⟨hyB, hyE⟩
        have hlt := hcont ⟨y, hyE⟩ hyB
        have h1 := (abs_lt.mp hlt).1
        exact ⟨hyE, by linarith⟩
      · intro i; simp [hδ]
    · rintro ⟨B, ⟨z, _, r, _, rfl, hsub⟩, hxB⟩
      obtain ⟨_, hlt⟩ := hsub ⟨hxB, x.2⟩
      exact hlt
  · intro f hf a
    let Sa : Set (Fin n → ℝ) := { x | a < f x }
    have hSa_open : TINT_DEF_00018_IsOpenN Sa := by
      intro x hx
      obtain ⟨δ, hδ, hcont⟩ := hf x (f x - a) (sub_pos.mpr hx)
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have h1 := (abs_lt.mp (hcont y hy)).1
      show a < f y
      linarith
    have hEq : { x : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a <
        TINT_DEF_00015_ExtReal.finite (f x) } = Sa := by
      ext x; simp [Sa]
    rw [hEq]
    exact TINT_DEF_00019_open_mem_borel hSa_open
  · intro E f hf a
    let Sa : Set ℝ := { z : ℝ | z ∈ E ∧ a < f z }
    let 𝒰 : Set (Set ℝ) :=
      { B | ∃ x ∈ Sa, ∃ r > 0, B = Metric.ball x r ∧ B ∩ E ⊆ Sa }
    let Wa : Set ℝ := ⋃₀ 𝒰
    have hWa_open : IsOpen Wa := by
      refine isOpen_sUnion ?_
      rintro B ⟨x, _, r, _, rfl, _⟩
      exact Metric.isOpen_ball
    refine ⟨Wa, fun _ hM => hM (Set.mem_setOf_eq.mpr hWa_open), ?_⟩
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, TINT_DEF_00015_ExtReal.finite_lt_finite]
    constructor
    · intro hfx
      have hxSa : x.1 ∈ Sa := ⟨x.2, hfx⟩
      have hcont := Metric.continuousWithinAt_iff.mp (hf x.1 x.2) (f x.1 - a) (sub_pos.mpr hfx)
      obtain ⟨δ, hδ, hball⟩ := hcont
      refine ⟨Metric.ball x.1 δ, ⟨x.1, hxSa, δ, hδ, rfl, ?_⟩, Metric.mem_ball_self hδ⟩
      rintro y ⟨hyB, hyE⟩
      have hlt : |f y - f x.1| < f x.1 - a := by
        simpa [Real.dist_eq] using hball hyE (by simpa [Metric.mem_ball] using hyB)
      exact ⟨hyE, by linarith [(abs_lt.mp hlt).1]⟩
    · rintro ⟨B, ⟨z, _, r, _, rfl, hsub⟩, hxB⟩
      exact (hsub ⟨hxB, x.2⟩).2

/-- `TINT-PRO-00029` (Parte 4): Composición con funciones Borel-medibles o continuas. -/
theorem TINT_PRO_00029_comp_borel_measurable {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    {f : X → ℝ} (hf : TINT_DEF_00023_RealMeasurable M f) :
    (∀ Φ : ℝ → ℝ, TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR Φ →
      TINT_DEF_00023_RealMeasurable M (Φ ∘ f)) ∧
    (∀ Φ : ℝ → ℝ, Continuous Φ → TINT_DEF_00023_RealMeasurable M (Φ ∘ f)) := by
  have hB : ∀ Φ : ℝ → ℝ, TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR Φ →
      TINT_DEF_00023_RealMeasurable M (Φ ∘ f) := by
    intro Φ hΦ a
    have hBa : Φ ⁻¹' Set.Ioi a ∈ TINT_DEF_00019_borelSigmaR.sets := by
      have h1 := hΦ a
      have hEq : Φ ⁻¹' Set.Ioi a =
          { t : ℝ | TINT_DEF_00015_ExtReal.finite a < TINT_DEF_00015_ExtReal.finite (Φ t) } := by
        ext t; simp
      rwa [hEq]
    have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a <
        TINT_DEF_00015_ExtReal.finite ((Φ ∘ f) x) } = f ⁻¹' (Φ ⁻¹' Set.Ioi a) := by
      ext x; simp
    rw [hEq]
    exact ((TINT_PRO_00029_borel_characterization M).2 f).1.mp hf _ hBa
  refine ⟨hB, fun Φ hΦ => hB Φ ?_⟩
  exact ((TINT_PRO_00029_borel_characterization TINT_DEF_00019_borelSigmaR).2 Φ).2.mpr
    (fun U hU => fun _ hN => hN (Set.mem_setOf_eq.mpr (hU.preimage hΦ)))

/-! ### `TINT-PRO-00030` (§6.2.3): Estabilidad algebraica y bajo límites numerables -/

/-- Valor absoluto en `ℝ̄` tomando valores en `[0, +∞]`. -/
def extAbs : TINT_DEF_00015_ExtReal → TINT_DEF_00015_NNExtReal
  | .negInf => .posInf
  | .finite r => .finite |r| (abs_nonneg r)
  | .posInf => .posInf

/-- Parte positiva `x⁺ := max(x, 0)` en `[0, +∞]`. -/
noncomputable def extPosPart : TINT_DEF_00015_ExtReal → TINT_DEF_00015_NNExtReal
  | .negInf => 0
  | .finite r => ofReal r
  | .posInf => .posInf

/-- Parte negativa `x⁻ := max(-x, 0)` en `[0, +∞]`. -/
noncomputable def extNegPart : TINT_DEF_00015_ExtReal → TINT_DEF_00015_NNExtReal
  | .negInf => .posInf
  | .finite r => ofReal (-r)
  | .posInf => 0

@[simp] lemma extAbs_finite (r : ℝ) : extAbs (.finite r) = .finite |r| (abs_nonneg r) := rfl
@[simp] lemma extAbs_posInf : extAbs .posInf = .posInf := rfl
@[simp] lemma extAbs_negInf : extAbs .negInf = .posInf := rfl

lemma extPosPart_eq_max (x : TINT_DEF_00015_ExtReal) :
    (extPosPart x).toExtReal = max x (.finite 0) := by
  cases x with
  | negInf =>
    have hle : TINT_DEF_00015_ExtReal.negInf ≤ .finite 0 := TINT_DEF_00015_ExtReal.negInf_le _
    rw [max_eq_right hle]; rfl
  | posInf =>
    have hle : TINT_DEF_00015_ExtReal.finite 0 ≤ .posInf := TINT_DEF_00015_ExtReal.le_posInf _
    rw [max_eq_left hle]; rfl
  | finite r =>
    simp only [extPosPart, ofReal, toExtReal]
    by_cases hr : r ≤ 0
    · rw [max_eq_right hr, max_eq_right (show TINT_DEF_00015_ExtReal.finite r ≤ .finite 0 from hr)]
    · have hle : 0 ≤ r := le_of_lt (not_le.mp hr)
      rw [max_eq_left hle, max_eq_left (show TINT_DEF_00015_ExtReal.finite 0 ≤ .finite r from hle)]

lemma extNegPart_eq_posPart_neg (x : TINT_DEF_00015_ExtReal) :
    extNegPart x = extPosPart (-x) := by
  cases x <;> rfl

lemma extPosPart_add_extNegPart (x : TINT_DEF_00015_ExtReal) :
    extPosPart x + extNegPart x = extAbs x := by
  cases x with
  | negInf => simp [extPosPart, extNegPart, extAbs]
  | posInf => simp [extPosPart, extNegPart, extAbs]
  | finite r =>
    simp only [extPosPart, extNegPart, extAbs, ofReal, finite_add_finite]
    apply ext_finite
    by_cases hr : 0 ≤ r
    · rw [max_eq_left hr, max_eq_right (by linarith), abs_of_nonneg hr, add_zero]
    · have hlt : r < 0 := not_le.mp hr
      rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith), abs_of_neg hlt, zero_add]

lemma extPosPart_sub_extNegPart (x : TINT_DEF_00015_ExtReal) :
    TINT_DEF_00015_addPartial (extPosPart x).toExtReal (-(extNegPart x).toExtReal) = some x := by
  cases x with
  | negInf => rfl
  | posInf => rfl
  | finite r =>
    simp only [extPosPart, extNegPart, ofReal, toExtReal, TINT_DEF_00015_ExtReal.neg_finite,
      TINT_DEF_00015_addPartial, Option.some.injEq, TINT_DEF_00015_ExtReal.finite.injEq]
    by_cases hr : 0 ≤ r
    · rw [max_eq_left hr, max_eq_right (by linarith)]; ring
    · have hlt : r < 0 := not_le.mp hr
      rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith)]; ring

/-- Múltiplo escalar `c · x` en `ℝ̄` bajo `TINT-CNV-00002`. -/
noncomputable def extSmul (c : ℝ) (x : TINT_DEF_00015_ExtReal) : TINT_DEF_00015_ExtReal :=
  TINT_CNV_00002_mulMeasure (.finite c) x

lemma extMeasurable_const {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (c : TINT_DEF_00015_ExtReal) : TINT_DEF_00023_ExtMeasurable M (fun _ => c) := by
  intro a
  by_cases h : TINT_DEF_00015_ExtReal.finite a < c
  · simp [h, M.univ_mem]
  · simp [h, M.empty_mem]

private lemma mulMeasure_finite_posInf_of_pos {r : ℝ} (hr : 0 < r) :
    TINT_CNV_00002_mulMeasure (.finite r) .posInf = .posInf := by
  dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  rw [if_pos hr]

private lemma mulMeasure_finite_posInf_of_neg {r : ℝ} (hr : r < 0) :
    TINT_CNV_00002_mulMeasure (.finite r) .posInf = .negInf := by
  dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  rw [if_neg (not_lt.mpr (le_of_lt hr)), if_pos hr]

private lemma mulMeasure_finite_negInf_of_pos {r : ℝ} (hr : 0 < r) :
    TINT_CNV_00002_mulMeasure (.finite r) .negInf = .negInf := by
  dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  rw [if_pos hr]

private lemma mulMeasure_finite_negInf_of_neg {r : ℝ} (hr : r < 0) :
    TINT_CNV_00002_mulMeasure (.finite r) .negInf = .posInf := by
  dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  rw [if_neg (not_lt.mpr (le_of_lt hr)), if_pos hr]

private lemma mulMeasure_posInf_finite_of_pos {r : ℝ} (hr : 0 < r) :
    TINT_CNV_00002_mulMeasure .posInf (.finite r) = .posInf := by
  dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  rw [if_pos hr]

private lemma mulMeasure_posInf_finite_of_neg {r : ℝ} (hr : r < 0) :
    TINT_CNV_00002_mulMeasure .posInf (.finite r) = .negInf := by
  dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  rw [if_neg (not_lt.mpr (le_of_lt hr)), if_pos hr]

private lemma mulMeasure_negInf_finite_of_pos {r : ℝ} (hr : 0 < r) :
    TINT_CNV_00002_mulMeasure .negInf (.finite r) = .negInf := by
  dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  rw [if_pos hr]

private lemma mulMeasure_negInf_finite_of_neg {r : ℝ} (hr : r < 0) :
    TINT_CNV_00002_mulMeasure .negInf (.finite r) = .posInf := by
  dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  rw [if_neg (not_lt.mpr (le_of_lt hr)), if_pos hr]

lemma extMeasurable_smul {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00023_ExtMeasurable M f) (c : ℝ) :
    TINT_DEF_00023_ExtMeasurable M (fun x => extSmul c (f x)) := by
  intro a
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < extSmul c (f x) } =
        { x : X | f x < TINT_DEF_00015_ExtReal.finite (a / c) } := by
      ext x
      simp only [Set.mem_setOf_eq, extSmul]
      cases f x with
      | finite r =>
        change a < c * r ↔ r < a / c
        exact (lt_div_iff_of_neg' hc).symm
      | posInf =>
        rw [mulMeasure_finite_posInf_of_neg hc]; rfl
      | negInf =>
        rw [mulMeasure_finite_negInf_of_neg hc]; rfl
    rw [hEq]
    exact (TINT_PRO_00029_ray_equivalences M f).2.1.mp hf (a / c)
  · have h0 : (fun x => extSmul 0 (f x)) = fun _ => TINT_DEF_00015_ExtReal.finite 0 := by
      ext x
      cases f x with
      | finite r => simp [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      | posInf => exact TINT_CNV_00002_zero_mul_posInf
      | negInf => exact TINT_CNV_00002_zero_mul_negInf
    rw [h0]
    exact extMeasurable_const M (.finite 0) a
  · have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < extSmul c (f x) } =
        { x : X | TINT_DEF_00015_ExtReal.finite (a / c) < f x } := by
      ext x
      simp only [Set.mem_setOf_eq, extSmul]
      cases f x with
      | finite r =>
        change a < c * r ↔ a / c < r
        exact (div_lt_iff₀' hc).symm
      | posInf =>
        rw [mulMeasure_finite_posInf_of_pos hc]; rfl
      | negInf =>
        rw [mulMeasure_finite_negInf_of_pos hc]; rfl
    rw [hEq]
    exact hf (a / c)

lemma extMeasurable_neg {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00023_ExtMeasurable M f) :
    TINT_DEF_00023_ExtMeasurable M (fun x => -(f x)) := by
  have hEq : (fun x => -(f x)) = fun x => extSmul (-1) (f x) := by
    ext x
    cases f x with
    | finite r => simp [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    | posInf => exact (mulMeasure_finite_posInf_of_neg (by norm_num : (-1 : ℝ) < 0)).symm
    | negInf => exact (mulMeasure_finite_negInf_of_neg (by norm_num : (-1 : ℝ) < 0)).symm
  rw [hEq]
  exact extMeasurable_smul hf (-1)

lemma extMeasurable_max {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable M f) (hg : TINT_DEF_00023_ExtMeasurable M g) :
    TINT_DEF_00023_ExtMeasurable M (fun x => max (f x) (g x)) := by
  intro a
  have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < max (f x) (g x) } =
      { x : X | TINT_DEF_00015_ExtReal.finite a < f x } ∪
      { x : X | TINT_DEF_00015_ExtReal.finite a < g x } := by
    ext x; simp
  rw [hEq]
  exact M.union_mem (hf a) (hg a)

lemma extMeasurable_min {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable M f) (hg : TINT_DEF_00023_ExtMeasurable M g) :
    TINT_DEF_00023_ExtMeasurable M (fun x => min (f x) (g x)) := by
  intro a
  have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < min (f x) (g x) } =
      { x : X | TINT_DEF_00015_ExtReal.finite a < f x } ∩
      { x : X | TINT_DEF_00015_ExtReal.finite a < g x } := by
    ext x; simp
  rw [hEq]
  exact M.inter_mem (hf a) (hg a)

/-- Valor de la suma parcial sobre el dominio `AddDefined`. -/
def addOnDefined {x y : TINT_DEF_00015_ExtReal} (h : TINT_DEF_00015_AddDefined x y) :
    TINT_DEF_00015_ExtReal :=
  (TINT_DEF_00015_addPartial x y).get ((TINT_DEF_00015_addPartial_isSome_iff x y).mpr h)

private lemma addOnDefined_lt_iff (u v : TINT_DEF_00015_ExtReal) (h : TINT_DEF_00015_AddDefined u v)
    (a : ℝ) :
    TINT_DEF_00015_ExtReal.finite a < addOnDefined h ↔
      ∃ q : ℚ, TINT_DEF_00015_ExtReal.finite (q : ℝ) < u ∧
        TINT_DEF_00015_ExtReal.finite (a - (q : ℝ)) < v := by
  cases u with
  | negInf =>
    cases v with
    | posInf => exact False.elim h
    | negInf =>
      constructor
      · intro hlt; exact False.elim hlt
      · rintro ⟨_, hq, _⟩; exact False.elim hq
    | finite s =>
      constructor
      · intro hlt; exact False.elim hlt
      · rintro ⟨_, hq, _⟩; exact False.elim hq
  | posInf =>
    cases v with
    | negInf => exact False.elim h
    | posInf => exact ⟨fun _ => ⟨0, trivial, trivial⟩, fun _ => trivial⟩
    | finite s =>
      constructor
      · intro _
        obtain ⟨q, hq⟩ := exists_rat_gt (a - s)
        exact ⟨q, trivial, show a - (q : ℝ) < s by linarith⟩
      · intro _; trivial
  | finite r =>
    cases v with
    | negInf =>
      constructor
      · intro hlt; exact False.elim hlt
      · rintro ⟨_, _, hq⟩; exact False.elim hq
    | posInf =>
      constructor
      · intro _
        obtain ⟨q, hq⟩ := exists_rat_lt r
        exact ⟨q, hq, trivial⟩
      · intro _; trivial
    | finite s =>
      change a < r + s ↔ ∃ q : ℚ, (q : ℝ) < r ∧ a - (q : ℝ) < s
      constructor
      · intro hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - s < r by linarith)
        exact ⟨q, hq2, by linarith⟩
      · rintro ⟨q, h1, h2⟩; linarith

lemma extMeasurable_add_on_domain {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable M f) (hg : TINT_DEF_00023_ExtMeasurable M g) :
    let D : Set X := { x : X | TINT_DEF_00015_AddDefined (f x) (g x) }
    D ∈ M.sets ∧
    TINT_DEF_00023_ExtMeasurable (TINT_DEF_00023_traceSigma M D)
      (fun x : D => addOnDefined x.2) := by
  intro D
  have hfp := ((TINT_PRO_00029_borel_characterization M).1 f).mp hf
  have hgp := ((TINT_PRO_00029_borel_characterization M).1 g).mp hg
  have hD_mem : D ∈ M.sets := by
    have hEq : D = (({ x | f x = .posInf } ∩ { x | g x = .negInf }) ∪
                    ({ x | f x = .negInf } ∩ { x | g x = .posInf }))ᶜ := by
      ext x
      simp only [D, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
      cases f x <;> cases g x <;> simp [TINT_DEF_00015_AddDefined]
    rw [hEq]
    exact M.compl_mem (M.union_mem (M.inter_mem hfp.2.1 hgp.2.2) (M.inter_mem hfp.2.2 hgp.2.1))
  refine ⟨hD_mem, fun a => ?_⟩
  let A : Set X :=
    ⋃ q : ℚ, ({ x : X | TINT_DEF_00015_ExtReal.finite (q : ℝ) < f x } ∩
              { x : X | TINT_DEF_00015_ExtReal.finite (a - (q : ℝ)) < g x })
  have hA_mem : A ∈ M.sets := by
    have hEq : A = ⋃ q ∈ (Set.univ : Set ℚ),
        ({ x : X | TINT_DEF_00015_ExtReal.finite (q : ℝ) < f x } ∩
         { x : X | TINT_DEF_00015_ExtReal.finite (a - (q : ℝ)) < g x }) := by
      ext x; simp [A]
    rw [hEq]
    exact M.biUnion_countable_mem (Set.to_countable _) _ fun q _ =>
      M.inter_mem (hf (q : ℝ)) (hg (a - (q : ℝ)))
  refine ⟨A, hA_mem, ?_⟩
  ext ⟨x, hxD⟩
  simp only [Set.mem_setOf_eq, Set.mem_preimage, A, Set.mem_iUnion, Set.mem_inter_iff]
  exact addOnDefined_lt_iff (f x) (g x) hxD a

lemma realMeasurable_add {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {f g : X → ℝ}
    (hf : TINT_DEF_00023_RealMeasurable M f) (hg : TINT_DEF_00023_RealMeasurable M g) :
    TINT_DEF_00023_RealMeasurable M (fun x => f x + g x) := by
  have h := (extMeasurable_add_on_domain hf hg).2
  intro a
  obtain ⟨A, hA, hEq⟩ := h a
  have hset : { x : X | TINT_DEF_00015_ExtReal.finite a <
      TINT_DEF_00015_ExtReal.finite (f x + g x) } = A := by
    ext x
    have hxD : TINT_DEF_00015_AddDefined (.finite (f x)) (.finite (g x)) := trivial
    have hmem : (⟨x, hxD⟩ : { y : X | TINT_DEF_00015_AddDefined (.finite (f y)) (.finite (g y)) }) ∈
        ((↑) ⁻¹' A) ↔ x ∈ A := Iff.rfl
    rw [← hEq] at hmem
    exact hmem
  rwa [hset]

lemma realMeasurable_smul {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {f : X → ℝ}
    (hf : TINT_DEF_00023_RealMeasurable M f) (c : ℝ) :
    TINT_DEF_00023_RealMeasurable M (fun x => c * f x) := by
  have h := extMeasurable_smul hf c
  intro a
  simpa [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial] using h a

lemma realMeasurable_sub {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {f g : X → ℝ}
    (hf : TINT_DEF_00023_RealMeasurable M f) (hg : TINT_DEF_00023_RealMeasurable M g) :
    TINT_DEF_00023_RealMeasurable M (fun x => f x - g x) := by
  have h : (fun x => f x - g x) = fun x => f x + (-1) * g x := by ext x; ring
  rw [h]
  exact realMeasurable_add hf (realMeasurable_smul hg (-1))

lemma realMeasurable_sq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {f : X → ℝ}
    (hf : TINT_DEF_00023_RealMeasurable M f) :
    TINT_DEF_00023_RealMeasurable M (fun x => (f x) ^ 2) := by
  intro a
  by_cases ha : a < 0
  · have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a <
        TINT_DEF_00015_ExtReal.finite ((f x) ^ 2) } = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite, Set.mem_univ, iff_true]
      linarith [sq_nonneg (f x)]
    rw [hEq]; exact M.univ_mem
  · have ha0 : 0 ≤ a := not_lt.mp ha
    have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a <
        TINT_DEF_00015_ExtReal.finite ((f x) ^ 2) } =
        { x : X | TINT_DEF_00015_ExtReal.finite (Real.sqrt a) <
            TINT_DEF_00015_ExtReal.finite (f x) } ∪
        { x : X | TINT_DEF_00015_ExtReal.finite (f x) <
            TINT_DEF_00015_ExtReal.finite (-Real.sqrt a) } := by
      ext x
      simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite, Set.mem_union]
      have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
      have hnn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
      constructor
      · intro hlt
        by_contra hnot
        push Not at hnot
        have hle : (f x) ^ 2 ≤ (Real.sqrt a) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hnn]
          exact abs_le.mpr ⟨hnot.2, hnot.1⟩)
        linarith
      · rintro (hgt | hlt)
        · nlinarith
        · nlinarith
    rw [hEq]
    exact M.union_mem (hf (Real.sqrt a))
      ((TINT_PRO_00029_ray_equivalences M _).2.1.mp hf (-Real.sqrt a))

lemma realMeasurable_mul {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {f g : X → ℝ}
    (hf : TINT_DEF_00023_RealMeasurable M f) (hg : TINT_DEF_00023_RealMeasurable M g) :
    TINT_DEF_00023_RealMeasurable M (fun x => f x * g x) := by
  have h : (fun x => f x * g x) = fun x => (1 / 4 : ℝ) * ((f x + g x) ^ 2 - (f x - g x) ^ 2) := by
    ext x; ring
  rw [h]
  exact realMeasurable_smul
    (realMeasurable_sub (realMeasurable_sq (realMeasurable_add hf hg))
      (realMeasurable_sq (realMeasurable_sub hf hg))) (1 / 4)

private lemma addOnDefined_nn (u v : TINT_DEF_00015_NNExtReal)
    (h : TINT_DEF_00015_AddDefined u.toExtReal v.toExtReal) :
    addOnDefined h = (u + v).toExtReal := by
  cases u <;> cases v <;> rfl

lemma nnMeasurable_add {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable M f) (hg : TINT_DEF_00023_NNMeasurable M g) :
    TINT_DEF_00023_NNMeasurable M (fun x => f x + g x) := by
  have h := (extMeasurable_add_on_domain hf hg).2
  intro a
  obtain ⟨A, hA, hEq⟩ := h a
  have hset : { x : X | TINT_DEF_00015_ExtReal.finite a < (f x + g x).toExtReal } = A := by
    ext x
    have hxD : TINT_DEF_00015_AddDefined (f x).toExtReal (g x).toExtReal := by
      cases f x <;> cases g x <;> trivial
    have hmem : (⟨x, hxD⟩ : { y : X | TINT_DEF_00015_AddDefined (f y).toExtReal (g y).toExtReal }) ∈
        ((↑) ⁻¹' A) ↔ x ∈ A := Iff.rfl
    rw [← hEq] at hmem
    change TINT_DEF_00015_ExtReal.finite a < addOnDefined hxD ↔ x ∈ A at hmem
    rwa [addOnDefined_nn (f x) (g x) hxD] at hmem
  rwa [hset]

private def extToR : TINT_DEF_00015_ExtReal → ℝ
  | .finite r => r
  | _ => 0

private lemma mulMeasure_lt_decomp (u v : TINT_DEF_00015_ExtReal) (a : ℝ) :
    TINT_DEF_00015_ExtReal.finite a < TINT_CNV_00002_mulMeasure u v ↔
      ((u ≠ .posInf ∧ u ≠ .negInf ∧ v ≠ .posInf ∧ v ≠ .negInf) ∧ a < extToR u * extToR v) ∨
      (a < 0 ∧ (u = .finite 0 ∨ v = .finite 0) ∧
        ¬ (u ≠ .posInf ∧ u ≠ .negInf ∧ v ≠ .posInf ∧ v ≠ .negInf)) ∨
      (((u = .posInf ∧ TINT_DEF_00015_ExtReal.finite 0 < v) ∨
        (v = .posInf ∧ TINT_DEF_00015_ExtReal.finite 0 < u) ∨
        (u = .negInf ∧ v < TINT_DEF_00015_ExtReal.finite 0) ∨
        (v = .negInf ∧ u < TINT_DEF_00015_ExtReal.finite 0)) ∧
        ¬ (u ≠ .posInf ∧ u ≠ .negInf ∧ v ≠ .posInf ∧ v ≠ .negInf)) := by
  have hfp : ∀ r : ℝ, TINT_DEF_00015_ExtReal.finite r < .posInf := fun _ => trivial
  have hfn : ∀ r : ℝ, ¬ TINT_DEF_00015_ExtReal.finite r < .negInf := fun _ => not_false
  have hnp : ∀ r : ℝ, TINT_DEF_00015_ExtReal.negInf < .finite r := fun _ => trivial
  have hpn : ∀ r : ℝ, ¬ TINT_DEF_00015_ExtReal.posInf < .finite r := fun _ => not_false
  cases u with
  | finite rf =>
    cases v with
    | finite rg =>
      simp [extToR, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    | posInf =>
      rcases lt_trichotomy rf 0 with hr | rfl | hr
      · rw [mulMeasure_finite_posInf_of_neg hr]
        simp [hfn, ne_of_lt hr, not_lt.mpr (le_of_lt hr)]
      · rw [TINT_CNV_00002_zero_mul_posInf]
        simp
      · rw [mulMeasure_finite_posInf_of_pos hr]
        simp [hfp, hr]
    | negInf =>
      rcases lt_trichotomy rf 0 with hr | rfl | hr
      · rw [mulMeasure_finite_negInf_of_neg hr]
        simp [hfp, hr]
      · rw [TINT_CNV_00002_zero_mul_negInf]
        simp
      · rw [mulMeasure_finite_negInf_of_pos hr]
        simp [hfn, ne_of_gt hr, not_lt.mpr (le_of_lt hr)]
  | posInf =>
    cases v with
    | finite rg =>
      rcases lt_trichotomy rg 0 with hr | rfl | hr
      · rw [mulMeasure_posInf_finite_of_neg hr]
        simp [hfn, ne_of_lt hr, not_lt.mpr (le_of_lt hr)]
      · rw [TINT_CNV_00002_posInf_mul_zero]
        simp
      · rw [mulMeasure_posInf_finite_of_pos hr]
        simp [hfp, hr]
    | posInf =>
      have hm : TINT_CNV_00002_mulMeasure .posInf .posInf = .posInf := rfl
      rw [hm]; simp [hfp]
    | negInf =>
      have hm : TINT_CNV_00002_mulMeasure .posInf .negInf = .negInf := rfl
      rw [hm]; simp [hfn, hpn]
  | negInf =>
    cases v with
    | finite rg =>
      rcases lt_trichotomy rg 0 with hr | rfl | hr
      · rw [mulMeasure_negInf_finite_of_neg hr]
        simp [hfp, hr]
      · rw [TINT_CNV_00002_negInf_mul_zero]
        simp
      · rw [mulMeasure_negInf_finite_of_pos hr]
        simp [hfn, ne_of_gt hr, not_lt.mpr (le_of_lt hr)]
    | posInf =>
      have hm : TINT_CNV_00002_mulMeasure .negInf .posInf = .negInf := rfl
      rw [hm]; simp [hfn, hpn]
    | negInf =>
      have hm : TINT_CNV_00002_mulMeasure .negInf .negInf = .posInf := rfl
      rw [hm]; simp [hfp, hnp]

lemma extMeasurable_mul {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable M f) (hg : TINT_DEF_00023_ExtMeasurable M g) :
    TINT_DEF_00023_ExtMeasurable M (fun x => TINT_CNV_00002_mulMeasure (f x) (g x)) := by
  have hfp := ((TINT_PRO_00029_borel_characterization M).1 f).mp hf
  have hgp := ((TINT_PRO_00029_borel_characterization M).1 g).mp hg
  have hF : { x : X | f x ≠ .posInf ∧ f x ≠ .negInf ∧ g x ≠ .posInf ∧ g x ≠ .negInf } ∈ M.sets := by
    have hEq : { x : X | f x ≠ .posInf ∧ f x ≠ .negInf ∧ g x ≠ .posInf ∧ g x ≠ .negInf } =
        ({ x | f x = .posInf } ∪ { x | f x = .negInf } ∪
         { x | g x = .posInf } ∪ { x | g x = .negInf })ᶜ := by
      ext x; simp [and_assoc]
    rw [hEq]
    exact M.compl_mem (M.union_mem (M.union_mem (M.union_mem hfp.2.1 hfp.2.2) hgp.2.1) hgp.2.2)
  set F := { x : X | f x ≠ .posInf ∧ f x ≠ .negInf ∧ g x ≠ .posInf ∧ g x ≠ .negInf }
  have hfR : TINT_DEF_00023_RealMeasurable M (fun x => if x ∈ F then extToR (f x) else 0) := by
    intro a
    by_cases ha : a < 0
    · have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a <
          TINT_DEF_00015_ExtReal.finite (if x ∈ F then extToR (f x) else 0) } =
          (F ∩ { x : X | TINT_DEF_00015_ExtReal.finite a < f x }) ∪ Fᶜ := by
        ext x
        simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite, Set.mem_union,
          Set.mem_inter_iff, Set.mem_compl_iff]
        by_cases hxF : x ∈ F
        · simp only [hxF, ↓reduceIte, true_and, not_true_eq_false, or_false]
          cases hfx : f x with
          | finite r => simp [extToR]
          | posInf => exact False.elim (hxF.1 hfx)
          | negInf => exact False.elim (hxF.2.1 hfx)
        · simp [hxF, ha]
      rw [hEq]
      exact M.union_mem (M.inter_mem hF (hf a)) (M.compl_mem hF)
    · have ha0 : ¬ a < 0 := ha
      have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a <
          TINT_DEF_00015_ExtReal.finite (if x ∈ F then extToR (f x) else 0) } =
          F ∩ { x : X | TINT_DEF_00015_ExtReal.finite a < f x } := by
        ext x
        simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite, Set.mem_inter_iff]
        by_cases hxF : x ∈ F
        · simp only [hxF, ↓reduceIte, true_and]
          cases hfx : f x with
          | finite r => simp [extToR]
          | posInf => exact False.elim (hxF.1 hfx)
          | negInf => exact False.elim (hxF.2.1 hfx)
        · simp [hxF, ha0]
      rw [hEq]
      exact M.inter_mem hF (hf a)
  have hgR : TINT_DEF_00023_RealMeasurable M (fun x => if x ∈ F then extToR (g x) else 0) := by
    intro a
    by_cases ha : a < 0
    · have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a <
          TINT_DEF_00015_ExtReal.finite (if x ∈ F then extToR (g x) else 0) } =
          (F ∩ { x : X | TINT_DEF_00015_ExtReal.finite a < g x }) ∪ Fᶜ := by
        ext x
        simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite, Set.mem_union,
          Set.mem_inter_iff, Set.mem_compl_iff]
        by_cases hxF : x ∈ F
        · simp only [hxF, ↓reduceIte, true_and, not_true_eq_false, or_false]
          cases hgx : g x with
          | finite r => simp [extToR]
          | posInf => exact False.elim (hxF.2.2.1 hgx)
          | negInf => exact False.elim (hxF.2.2.2 hgx)
        · simp [hxF, ha]
      rw [hEq]
      exact M.union_mem (M.inter_mem hF (hg a)) (M.compl_mem hF)
    · have ha0 : ¬ a < 0 := ha
      have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a <
          TINT_DEF_00015_ExtReal.finite (if x ∈ F then extToR (g x) else 0) } =
          F ∩ { x : X | TINT_DEF_00015_ExtReal.finite a < g x } := by
        ext x
        simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite, Set.mem_inter_iff]
        by_cases hxF : x ∈ F
        · simp only [hxF, ↓reduceIte, true_and]
          cases hgx : g x with
          | finite r => simp [extToR]
          | posInf => exact False.elim (hxF.2.2.1 hgx)
          | negInf => exact False.elim (hxF.2.2.2 hgx)
        · simp [hxF, ha0]
      rw [hEq]
      exact M.inter_mem hF (hg a)
  have hprodR := realMeasurable_mul hfR hgR
  have hf0 : { x : X | f x = .finite 0 } ∈ M.sets := by
    have hEq : { x : X | f x = .finite 0 } =
        { x | TINT_DEF_00015_ExtReal.finite 0 ≤ f x } ∩
        { x | f x ≤ TINT_DEF_00015_ExtReal.finite 0 } := by
      ext x; exact ⟨fun h => ⟨le_of_eq h.symm, le_of_eq h⟩, fun ⟨h1, h2⟩ => le_antisymm h2 h1⟩
    rw [hEq]
    exact M.inter_mem ((TINT_PRO_00029_ray_equivalences M f).1.mp hf 0)
      ((TINT_PRO_00029_ray_equivalences M f).2.2.mp hf 0)
  have hg0 : { x : X | g x = .finite 0 } ∈ M.sets := by
    have hEq : { x : X | g x = .finite 0 } =
        { x | TINT_DEF_00015_ExtReal.finite 0 ≤ g x } ∩
        { x | g x ≤ TINT_DEF_00015_ExtReal.finite 0 } := by
      ext x; exact ⟨fun h => ⟨le_of_eq h.symm, le_of_eq h⟩, fun ⟨h1, h2⟩ => le_antisymm h2 h1⟩
    rw [hEq]
    exact M.inter_mem ((TINT_PRO_00029_ray_equivalences M g).1.mp hg 0)
      ((TINT_PRO_00029_ray_equivalences M g).2.2.mp hg 0)
  have hZ : ({ x | f x = .finite 0 } ∪ { x | g x = .finite 0 }) \ F ∈ M.sets :=
    M.sdiff_mem (M.union_mem hf0 hg0) hF
  have hf_lt0 := (TINT_PRO_00029_ray_equivalences M f).2.1.mp hf 0
  have hg_lt0 := (TINT_PRO_00029_ray_equivalences M g).2.1.mp hg 0
  set Pplus : Set X :=
    (({ x | f x = .posInf } ∩ { x | .finite 0 < g x }) ∪
     ({ x | g x = .posInf } ∩ { x | .finite 0 < f x }) ∪
     ({ x | f x = .negInf } ∩ { x | g x < .finite 0 }) ∪
     ({ x | g x = .negInf } ∩ { x | f x < .finite 0 })) \ F
  have hPplus : Pplus ∈ M.sets :=
    M.sdiff_mem (M.union_mem (M.union_mem (M.union_mem
      (M.inter_mem hfp.2.1 (hg 0)) (M.inter_mem hgp.2.1 (hf 0)))
      (M.inter_mem hfp.2.2 hg_lt0)) (M.inter_mem hgp.2.2 hf_lt0)) hF
  intro a
  have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < TINT_CNV_00002_mulMeasure (f x) (g x) } =
      (F ∩ { x : X | TINT_DEF_00015_ExtReal.finite a <
        TINT_DEF_00015_ExtReal.finite ((if x ∈ F then extToR (f x) else 0) *
          (if x ∈ F then extToR (g x) else 0)) }) ∪
      (if a < 0 then ({ x | f x = .finite 0 } ∪ { x | g x = .finite 0 }) \ F else ∅) ∪
      Pplus := by
    ext x
    rw [Set.mem_setOf_eq, mulMeasure_lt_decomp (f x) (g x) a]
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_setOf_eq, Pplus]
    by_cases hxF : x ∈ F
    · have hF' : f x ≠ .posInf ∧ f x ≠ .negInf ∧ g x ≠ .posInf ∧ g x ≠ .negInf := hxF
      simp [hxF, hF']
    · have hF' : ¬ (f x ≠ .posInf ∧ f x ≠ .negInf ∧ g x ≠ .posInf ∧ g x ≠ .negInf) := hxF
      by_cases ha : a < 0
      · simp only [hxF, hF', ha, ↓reduceIte, not_false_eq_true, and_true, false_and, false_or,
          true_and, Set.mem_sdiff, Set.mem_union, Set.mem_setOf_eq, or_assoc]
      · simp only [hxF, hF', ha, ↓reduceIte, not_false_eq_true, and_true, false_and, false_or,
          Set.mem_empty_iff_false, or_assoc]
  rw [hEq]
  refine M.union_mem (M.union_mem (M.inter_mem hF (hprodR a)) ?_) hPplus
  split_ifs
  · exact hZ
  · exact M.empty_mem

lemma nnMeasurable_mul {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable M f) (hg : TINT_DEF_00023_NNMeasurable M g) :
    TINT_DEF_00023_NNMeasurable M (fun x => f x * g x) := by
  have h := extMeasurable_mul hf hg
  have hEq : (fun x => (f x * g x).toExtReal) =
      fun x => TINT_CNV_00002_mulMeasure (f x).toExtReal (g x).toExtReal := by
    ext x
    cases hfx : f x with
    | finite rf hrf =>
      cases hgx : g x with
      | finite rg hrg =>
        simp [toExtReal, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
      | posInf =>
        by_cases h0 : rf = 0
        · subst h0
          simp [toExtReal, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_def]
        · have hpos : rf > 0 := lt_of_le_of_ne hrf (Ne.symm h0)
          simp [toExtReal, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, h0, hpos]
    | posInf =>
      cases hgx : g x with
      | finite rg hrg =>
        by_cases h0 : rg = 0
        · subst h0
          simp [toExtReal, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, zero_def]
        · have hpos : rg > 0 := lt_of_le_of_ne hrg (Ne.symm h0)
          simp [toExtReal, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, h0, hpos]
      | posInf =>
        simp [toExtReal, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  unfold TINT_DEF_00023_NNMeasurable
  rwa [hEq]

/-- `TINT-PRO-00030` (Parte 1): Estabilidad algebraica de funciones medibles y descomposición
`f = f⁺ - f⁻`, `|f| = f⁺ + f⁻`. -/
theorem TINT_PRO_00030_algebra {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable M f) (hg : TINT_DEF_00023_ExtMeasurable M g) :
    (∀ c : ℝ, TINT_DEF_00023_ExtMeasurable M (fun x => extSmul c (f x))) ∧
    (let D : Set X := { x | TINT_DEF_00015_AddDefined (f x) (g x) }
     D ∈ M.sets ∧
     TINT_DEF_00023_ExtMeasurable (TINT_DEF_00023_traceSigma M D) (fun x : D => addOnDefined x.2)) ∧
    TINT_DEF_00023_ExtMeasurable M (fun x => TINT_CNV_00002_mulMeasure (f x) (g x)) ∧
    TINT_DEF_00023_NNMeasurable M (fun x => extAbs (f x)) ∧
    TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (f x)) ∧
    TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (f x)) ∧
    TINT_DEF_00023_ExtMeasurable M (fun x => max (f x) (g x)) ∧
    TINT_DEF_00023_ExtMeasurable M (fun x => min (f x) (g x)) ∧
    (∀ x : X,
      TINT_DEF_00015_addPartial (extPosPart (f x)).toExtReal (-(extNegPart (f x)).toExtReal) =
        some (f x) ∧
      extPosPart (f x) + extNegPart (f x) = extAbs (f x)) := by
  have hpos : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (f x)) := by
    unfold TINT_DEF_00023_NNMeasurable
    have hEq : (fun x => (extPosPart (f x)).toExtReal) = fun x => max (f x) (.finite 0) :=
      funext fun x => extPosPart_eq_max (f x)
    rw [hEq]
    exact extMeasurable_max hf (extMeasurable_const M (.finite 0))
  have hneg : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (f x)) := by
    unfold TINT_DEF_00023_NNMeasurable
    have hEq : (fun x => (extNegPart (f x)).toExtReal) = fun x => max (-(f x)) (.finite 0) :=
      funext fun x => by rw [extNegPart_eq_posPart_neg, extPosPart_eq_max]
    rw [hEq]
    exact extMeasurable_max (extMeasurable_neg hf) (extMeasurable_const M (.finite 0))
  have habs : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (f x)) := by
    have hEq : (fun x => extAbs (f x)) = fun x => extPosPart (f x) + extNegPart (f x) :=
      funext fun x => (extPosPart_add_extNegPart (f x)).symm
    rw [hEq]
    exact nnMeasurable_add hpos hneg
  exact ⟨extMeasurable_smul hf, extMeasurable_add_on_domain hf hg, extMeasurable_mul hf hg,
    habs, hpos, hneg, extMeasurable_max hf hg, extMeasurable_min hf hg,
    fun x => ⟨extPosPart_sub_extNegPart (f x), extPosPart_add_extNegPart (f x)⟩⟩

/-- Supremo, ínfimo, límite superior y límite inferior puntuales de sucesiones en `ℝ̄`. -/
noncomputable def extSeqSup {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal) (x : X) :
    TINT_DEF_00015_ExtReal :=
  TINT_PRO_00023_extSup (Set.range fun k => f k x)

noncomputable def extSeqInf {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal) (x : X) :
    TINT_DEF_00015_ExtReal :=
  TINT_PRO_00023_extInf (Set.range fun k => f k x)

noncomputable def extLimSup {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal) (x : X) :
    TINT_DEF_00015_ExtReal :=
  extSeqInf (fun m y => extSeqSup (fun k => f (m + k)) y) x

noncomputable def extLimInf {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal) (x : X) :
    TINT_DEF_00015_ExtReal :=
  extSeqSup (fun m y => extSeqInf (fun k => f (m + k)) y) x

/-- Supremo, ínfimo, límite superior y límite inferior puntuales de sucesiones en `[0, +∞]`. -/
noncomputable def nnSeqSup {X : Type*} (f : ℕ → X → TINT_DEF_00015_NNExtReal) (x : X) :
    TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnSup (Set.range fun k => f k x)

noncomputable def nnSeqInf {X : Type*} (f : ℕ → X → TINT_DEF_00015_NNExtReal) (x : X) :
    TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnInf (Set.range fun k => f k x)

noncomputable def nnLimSup (a : ℕ → TINT_DEF_00015_NNExtReal) : TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnInf (Set.range fun m => TINT_PRO_00023_nnSup (Set.range fun k => a (m + k)))

noncomputable def nnLimInf (a : ℕ → TINT_DEF_00015_NNExtReal) : TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnSup (Set.range fun m => TINT_PRO_00023_nnInf (Set.range fun k => a (m + k)))

lemma toExtReal_nnSup_range (a : ℕ → TINT_DEF_00015_NNExtReal) :
    (TINT_PRO_00023_nnSup (Set.range a)).toExtReal =
      TINT_PRO_00023_extSup (Set.range fun k => (a k).toExtReal) := by
  have h1 := isLUB_nnSup (Set.range a)
  have h2 := TINT_PRO_00023_isLUB_extSup (Set.range fun k => (a k).toExtReal)
  have hle_iff : ∀ u v : TINT_DEF_00015_NNExtReal, u.toExtReal ≤ v.toExtReal ↔ u ≤ v := by
    intro u v; cases u <;> cases v <;> rfl
  refine le_antisymm ?_ ?_
  · have hbound : ∀ y ∈ Set.range a, y.toExtReal ≤ TINT_PRO_00023_extSup (Set.range fun k => (a k).toExtReal) := by
      rintro _ ⟨k, rfl⟩; exact h2.1 ⟨k, rfl⟩
    cases hS : TINT_PRO_00023_extSup (Set.range fun k => (a k).toExtReal) with
    | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
    | negInf =>
      have h0 := hbound (a 0) ⟨0, rfl⟩
      rw [hS] at h0
      cases h0' : a 0 with
      | finite _ _ => rw [h0'] at h0; exact False.elim h0
      | posInf => rw [h0'] at h0; exact False.elim h0
    | finite r =>
      have hr0 : 0 ≤ r := by
        have h0 := hbound (a 0) ⟨0, rfl⟩
        rw [hS] at h0
        cases h : a 0 with
        | posInf => rw [h] at h0; exact False.elim h0
        | finite r0 hr0 => rw [h] at h0; exact le_trans hr0 h0
      have hnn : TINT_PRO_00023_nnSup (Set.range a) ≤ finite r hr0 := by
        refine h1.2 ?_
        rintro _ ⟨k, rfl⟩
        have hk := hbound (a k) ⟨k, rfl⟩
        rw [hS] at hk
        exact (hle_iff _ (finite r hr0)).mp hk
      exact (hle_iff _ (finite r hr0)).mpr hnn
  · refine h2.2 ?_
    rintro _ ⟨k, rfl⟩
    exact (hle_iff _ _).mpr (h1.1 ⟨k, rfl⟩)

lemma toExtReal_nnInf_range (a : ℕ → TINT_DEF_00015_NNExtReal) :
    (TINT_PRO_00023_nnInf (Set.range a)).toExtReal =
      TINT_PRO_00023_extInf (Set.range fun k => (a k).toExtReal) := by
  have h1 := isGLB_nnInf (Set.range a)
  have h2 := TINT_PRO_00023_isGLB_extInf (Set.range fun k => (a k).toExtReal)
  have hle_iff : ∀ u v : TINT_DEF_00015_NNExtReal, u.toExtReal ≤ v.toExtReal ↔ u ≤ v := by
    intro u v; cases u <;> cases v <;> rfl
  refine le_antisymm ?_ ?_
  · refine h2.2 ?_
    rintro _ ⟨k, rfl⟩
    exact (hle_iff _ _).mpr (h1.1 ⟨k, rfl⟩)
  · cases hI : TINT_PRO_00023_extInf (Set.range fun k => (a k).toExtReal) with
    | negInf => exact TINT_DEF_00015_ExtReal.negInf_le _
    | posInf =>
      have hnn : posInf ≤ TINT_PRO_00023_nnInf (Set.range a) := by
        refine h1.2 ?_
        rintro _ ⟨k, rfl⟩
        have hle : TINT_PRO_00023_extInf (Set.range fun j => (a j).toExtReal) ≤ (a k).toExtReal :=
          h2.1 ⟨k, rfl⟩
        rw [hI] at hle
        cases hk : a k with
        | posInf => exact le_refl _
        | finite r hr => rw [hk] at hle; exact False.elim hle
      exact (hle_iff posInf _).mpr hnn
    | finite r =>
      by_cases hr0 : 0 ≤ r
      · have hnn : finite r hr0 ≤ TINT_PRO_00023_nnInf (Set.range a) := by
          refine h1.2 ?_
          rintro _ ⟨k, rfl⟩
          have hle : TINT_PRO_00023_extInf (Set.range fun j => (a j).toExtReal) ≤ (a k).toExtReal :=
            h2.1 ⟨k, rfl⟩
          rw [hI] at hle
          exact (hle_iff (finite r hr0) (a k)).mp hle
        exact (hle_iff (finite r hr0) _).mpr hnn
      · have hlt : r < 0 := not_le.mp hr0
        have hle0 : TINT_DEF_00015_ExtReal.finite r ≤ (0 : TINT_DEF_00015_NNExtReal).toExtReal :=
          le_of_lt hlt
        exact le_trans hle0 ((hle_iff 0 _).mpr (zero_le _))

/-- `TINT-PRO-00030` (Parte 2): Estabilidad bajo supremos, ínfimos, límites superior/inferior
y límites puntuales numerables en `ℝ̄` (y especialización a `[0, +∞]` y `ℝ`). -/
theorem TINT_PRO_00030_countable_limits {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (f : ℕ → X → TINT_DEF_00015_ExtReal) (hf : ∀ k, TINT_DEF_00023_ExtMeasurable M (f k)) :
    TINT_DEF_00023_ExtMeasurable M (extSeqSup f) ∧
    TINT_DEF_00023_ExtMeasurable M (extSeqInf f) ∧
    TINT_DEF_00023_ExtMeasurable M (extLimSup f) ∧
    TINT_DEF_00023_ExtMeasurable M (extLimInf f) ∧
    (∀ g : X → TINT_DEF_00015_ExtReal,
      (∀ x, extLimInf f x = g x ∧ extLimSup f x = g x) →
      TINT_DEF_00023_ExtMeasurable M g) := by
  have hSup : ∀ h : ℕ → X → TINT_DEF_00015_ExtReal,
      (∀ k, TINT_DEF_00023_ExtMeasurable M (h k)) →
      TINT_DEF_00023_ExtMeasurable M (extSeqSup h) := by
    intro h hh a
    have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < extSeqSup h x } =
        ⋃ k : ℕ, { x : X | TINT_DEF_00015_ExtReal.finite a < h k x } := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, extSeqSup]
      have hlub := TINT_PRO_00023_isLUB_extSup (Set.range fun k => h k x)
      constructor
      · intro hlt
        by_contra hnot
        push Not at hnot
        have hle : TINT_PRO_00023_extSup (Set.range fun k => h k x) ≤ .finite a :=
          hlub.2 (by rintro _ ⟨k, rfl⟩; exact hnot k)
        exact not_le_of_gt hlt hle
      · rintro ⟨k, hk⟩
        exact lt_of_lt_of_le hk (hlub.1 ⟨k, rfl⟩)
    rw [hEq]
    exact M.iUnion_mem _ fun k => hh k a
  have hInf : ∀ h : ℕ → X → TINT_DEF_00015_ExtReal,
      (∀ k, TINT_DEF_00023_ExtMeasurable M (h k)) →
      TINT_DEF_00023_ExtMeasurable M (extSeqInf h) := by
    intro h hh
    have hEq : extSeqInf h = fun x => -(extSeqSup (fun k y => -(h k y)) x) := by
      ext x
      unfold extSeqInf extSeqSup TINT_PRO_00023_extInf
      congr 2
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_range]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [hk, TINT_DEF_00015_ExtReal.neg_neg]
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [← hk, TINT_DEF_00015_ExtReal.neg_neg]
    rw [hEq]
    exact extMeasurable_neg (hSup _ fun k => extMeasurable_neg (hh k))
  have hLS : TINT_DEF_00023_ExtMeasurable M (extLimSup f) :=
    hInf _ fun m => hSup _ fun k => hf (m + k)
  have hLI : TINT_DEF_00023_ExtMeasurable M (extLimInf f) :=
    hSup _ fun m => hInf _ fun k => hf (m + k)
  refine ⟨hSup f hf, hInf f hf, hLS, hLI, fun g hg => ?_⟩
  have hEq : g = extLimInf f := funext fun x => (hg x).1.symm
  rw [hEq]; exact hLI

lemma nnMeasurable_nnSeqSup {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (f : ℕ → X → TINT_DEF_00015_NNExtReal) (hf : ∀ k, TINT_DEF_00023_NNMeasurable M (f k)) :
    TINT_DEF_00023_NNMeasurable M (nnSeqSup f) := by
  unfold TINT_DEF_00023_NNMeasurable
  have hEq : (fun x => (nnSeqSup f x).toExtReal) =
      extSeqSup (fun k x => (f k x).toExtReal) :=
    funext fun x => toExtReal_nnSup_range (fun k => f k x)
  rw [hEq]
  exact (TINT_PRO_00030_countable_limits M _ hf).1

lemma nnMeasurable_nnSeqInf {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (f : ℕ → X → TINT_DEF_00015_NNExtReal) (hf : ∀ k, TINT_DEF_00023_NNMeasurable M (f k)) :
    TINT_DEF_00023_NNMeasurable M (nnSeqInf f) := by
  unfold TINT_DEF_00023_NNMeasurable
  have hEq : (fun x => (nnSeqInf f x).toExtReal) =
      extSeqInf (fun k x => (f k x).toExtReal) :=
    funext fun x => toExtReal_nnInf_range (fun k => f k x)
  rw [hEq]
  exact (TINT_PRO_00030_countable_limits M _ hf).2.1

lemma nnMeasurable_nnLimInf {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (f : ℕ → X → TINT_DEF_00015_NNExtReal) (hf : ∀ k, TINT_DEF_00023_NNMeasurable M (f k)) :
    TINT_DEF_00023_NNMeasurable M (fun x => nnLimInf (fun k => f k x)) :=
  nnMeasurable_nnSeqSup (fun m x => nnSeqInf (fun k => f (m + k)) x)
    (fun m => nnMeasurable_nnSeqInf (fun k => f (m + k)) (fun k => hf (m + k)))

lemma realMeasurable_of_tendsto {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (f : ℕ → X → ℝ) (g : X → ℝ) (hf : ∀ k, TINT_DEF_00023_RealMeasurable M (f k))
    (hlim : ∀ x, Filter.Tendsto (fun k => f k x) Filter.atTop (nhds (g x))) :
    TINT_DEF_00023_RealMeasurable M g := by
  unfold TINT_DEF_00023_RealMeasurable
  have hEq : (fun x => TINT_DEF_00015_ExtReal.finite (g x)) =
      extLimInf (fun k x => .finite (f k x)) := by
    ext x
    symm
    have hli : extLimInf (fun k y => .finite (f k y)) x = .finite (g x) := by
      refine le_antisymm ?_ ?_
      · unfold extLimInf extSeqSup
        refine (TINT_PRO_00023_isLUB_extSup _).2 ?_
        rintro _ ⟨m, rfl⟩
        dsimp only
        unfold extSeqInf
        cases hI : TINT_PRO_00023_extInf (Set.range fun k => TINT_DEF_00015_ExtReal.finite (f (m + k) x)) with
        | negInf => exact TINT_DEF_00015_ExtReal.negInf_le _
        | posInf =>
          have h0 : TINT_PRO_00023_extInf (Set.range fun k => TINT_DEF_00015_ExtReal.finite (f (m + k) x)) ≤
              TINT_DEF_00015_ExtReal.finite (f (m + 0) x) :=
            (TINT_PRO_00023_isGLB_extInf _).1 ⟨0, rfl⟩
          rw [hI] at h0; exact False.elim h0
        | finite r =>
          show r ≤ g x
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim x) ε hε
          have hle : TINT_PRO_00023_extInf (Set.range fun k => TINT_DEF_00015_ExtReal.finite (f (m + k) x)) ≤
              TINT_DEF_00015_ExtReal.finite (f (m + N) x) :=
            (TINT_PRO_00023_isGLB_extInf _).1 ⟨N, rfl⟩
          rw [hI] at hle
          have hr : r ≤ f (m + N) x := hle
          have hdist : |f (m + N) x - g x| < ε := by
            simpa [Real.dist_eq] using hN (m + N) (by omega)
          linarith [(abs_lt.mp hdist).2]
      · unfold extLimInf extSeqSup
        have hlt_all : ∀ ε : ℝ, 0 < ε →
            TINT_DEF_00015_ExtReal.finite (g x - ε) ≤
              TINT_PRO_00023_extSup (Set.range fun m =>
                extSeqInf (fun k y => .finite (f (m + k) y)) x) := by
          intro ε hε
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim x) ε hε
          refine le_trans ?_ ((TINT_PRO_00023_isLUB_extSup _).1 ⟨N, rfl⟩)
          unfold extSeqInf
          refine (TINT_PRO_00023_isGLB_extInf _).2 ?_
          rintro _ ⟨k, rfl⟩
          have hdist : |f (N + k) x - g x| < ε := by
            simpa [Real.dist_eq] using hN (N + k) (by omega)
          show g x - ε ≤ f (N + k) x
          linarith [(abs_lt.mp hdist).1]
        cases hS : TINT_PRO_00023_extSup (Set.range fun m =>
            extSeqInf (fun k y => .finite (f (m + k) y)) x) with
        | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
        | negInf =>
          have h1 := hlt_all 1 zero_lt_one
          rw [hS] at h1; exact False.elim h1
        | finite s =>
          show g x ≤ s
          refine le_of_forall_pos_le_add fun ε hε => ?_
          have h1 := hlt_all ε hε
          rw [hS] at h1
          have h2 : g x - ε ≤ s := h1
          linarith
    exact hli
  rw [hEq]
  exact (TINT_PRO_00030_countable_limits M _ hf).2.2.2.1

/-! ### `TINT-DEF-00024` (§6.2.4): Funciones simples medibles no negativas -/

open Classical in
/-- `TINT-DEF-00024`: Función indicatriz real `1_E : X → ℝ`. -/
noncomputable def TINT_DEF_00024_indicator {X : Type*} (E : Set X) (x : X) : ℝ :=
  if x ∈ E then 1 else 0

open Classical in
/-- Indicatriz no negativa `1_E : X → [0, +∞]`. -/
noncomputable def TINT_DEF_00024_nnIndicator {X : Type*} (E : Set X) (x : X) :
    TINT_DEF_00015_NNExtReal :=
  if x ∈ E then 1 else 0

lemma indicator_nonneg {X : Type*} (E : Set X) (x : X) :
    0 ≤ TINT_DEF_00024_indicator E x := by
  unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num

lemma realMeasurable_indicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {E : Set X}
    (hE : E ∈ M.sets) : TINT_DEF_00023_RealMeasurable M (TINT_DEF_00024_indicator E) := by
  intro a
  by_cases ha0 : a < 0
  · have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a <
        TINT_DEF_00015_ExtReal.finite (TINT_DEF_00024_indicator E x) } = Set.univ := by
      ext x; simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite, Set.mem_univ,
        iff_true]; linarith [indicator_nonneg E x]
    rw [hEq]; exact M.univ_mem
  · by_cases ha1 : a < 1
    · have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a <
          TINT_DEF_00015_ExtReal.finite (TINT_DEF_00024_indicator E x) } = E := by
        ext x
        simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite, TINT_DEF_00024_indicator]
        split_ifs with hx <;> simp [ha0, ha1, hx]
      rwa [hEq]
    · have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a <
          TINT_DEF_00015_ExtReal.finite (TINT_DEF_00024_indicator E x) } = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, TINT_DEF_00015_ExtReal.finite_lt_finite, TINT_DEF_00024_indicator,
          Set.mem_empty_iff_false, iff_false]
        split_ifs <;> linarith
      rw [hEq]; exact M.empty_mem

lemma nnMeasurable_nnIndicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {E : Set X}
    (hE : E ∈ M.sets) : TINT_DEF_00023_NNMeasurable M (TINT_DEF_00024_nnIndicator E) := by
  have h := realMeasurable_indicator hE
  unfold TINT_DEF_00023_NNMeasurable
  have hEq : (fun x => (TINT_DEF_00024_nnIndicator E x).toExtReal) =
      fun x => .finite (TINT_DEF_00024_indicator E x) := by
    ext x
    unfold TINT_DEF_00024_nnIndicator TINT_DEF_00024_indicator
    split_ifs <;> rfl
  rwa [hEq]

/-- `TINT-DEF-00024`: Función simple `ℳ`-medible no negativa `s : X → [0, +∞)`. -/
structure TINT_DEF_00024_SimpleNNFun {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) where
  toFun : X → ℝ
  nonneg : ∀ x, 0 ≤ toFun x
  measurable : TINT_DEF_00023_RealMeasurable M toFun
  finite_range : (Set.range toFun).Finite

instance {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} :
    CoeFun (TINT_DEF_00024_SimpleNNFun M) (fun _ => X → ℝ) where
  coe s := s.toFun

namespace TINT_DEF_00024_SimpleNNFun

variable {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}

/-- Conversión a función no negativa en `[0, +∞]`. -/
def toNNFun (s : TINT_DEF_00024_SimpleNNFun M) (x : X) : TINT_DEF_00015_NNExtReal :=
  finite (s x) (s.nonneg x)

lemma toNNFun_measurable (s : TINT_DEF_00024_SimpleNNFun M) :
    TINT_DEF_00023_NNMeasurable M s.toNNFun := s.measurable

/-- Valores distintos de `s` como `Finset ℝ`. -/
noncomputable def canonicalValues (s : TINT_DEF_00024_SimpleNNFun M) : Finset ℝ :=
  s.finite_range.toFinset

/-- Fibra `A_c := s⁻¹({c})` asociada a un valor `c ∈ ℝ`. -/
def fiber (s : TINT_DEF_00024_SimpleNNFun M) (c : ℝ) : Set X :=
  { x : X | s x = c }

lemma fiber_measurable (s : TINT_DEF_00024_SimpleNNFun M) (c : ℝ) :
    s.fiber c ∈ M.sets := by
  have hEq : s.fiber c =
      { x : X | TINT_DEF_00015_ExtReal.finite c ≤ .finite (s x) } ∩
      { x : X | TINT_DEF_00015_ExtReal.finite (s x) ≤ .finite c } := by
    ext x
    simp only [fiber, Set.mem_setOf_eq, Set.mem_inter_iff, TINT_DEF_00015_ExtReal.finite_le_finite]
    exact ⟨fun h => ⟨le_of_eq h.symm, le_of_eq h⟩, fun ⟨h1, h2⟩ => le_antisymm h2 h1⟩
  rw [hEq]
  exact M.inter_mem ((TINT_PRO_00029_ray_equivalences M _).1.mp s.measurable c)
    ((TINT_PRO_00029_ray_equivalences M _).2.2.mp s.measurable c)

lemma mem_canonicalValues_nonneg (s : TINT_DEF_00024_SimpleNNFun M) {c : ℝ}
    (hc : c ∈ s.canonicalValues) : 0 ≤ c := by
  obtain ⟨x, rfl⟩ := s.finite_range.mem_toFinset.mp hc
  exact s.nonneg x

lemma fiber_pairwise_disjoint (s : TINT_DEF_00024_SimpleNNFun M) :
    Pairwise (Disjoint on s.fiber) := by
  intro c₁ c₂ hne
  dsimp only [Function.onFun, fiber]
  rw [Set.disjoint_left]
  intro x h1 h2
  exact hne (h1.symm.trans h2)

/-- `TINT-DEF-00024`: Representación canónica `s(x) = ∑_{c ∈ s(X)} c · 1_{s⁻¹({c})}(x)`. -/
theorem canonical_repr (s : TINT_DEF_00024_SimpleNNFun M) (x : X) :
    s x = ∑ c ∈ s.canonicalValues, c * TINT_DEF_00024_indicator (s.fiber c) x := by
  classical
  have hmem : s x ∈ s.canonicalValues := s.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
  rw [Finset.sum_eq_single (s x)]
  · simp [TINT_DEF_00024_indicator, fiber]
  · intro c _ hne
    have hnot : x ∉ s.fiber c := fun h => hne h.symm
    simp [TINT_DEF_00024_indicator, hnot]
  · intro hnot; exact False.elim (hnot hmem)

/-- Función simple nula `0`. -/
def zero : TINT_DEF_00024_SimpleNNFun M where
  toFun := fun _ => 0
  nonneg := fun _ => le_refl 0
  measurable := extMeasurable_const M (.finite 0)
  finite_range := (Set.finite_singleton (0 : ℝ)).subset (by rintro _ ⟨_, rfl⟩; rfl)

/-- Escalar no negativo por función simple. -/
def smul (α : ℝ) (hα : 0 ≤ α) (s : TINT_DEF_00024_SimpleNNFun M) :
    TINT_DEF_00024_SimpleNNFun M where
  toFun := fun x => α * s x
  nonneg := fun x => mul_nonneg hα (s.nonneg x)
  measurable := realMeasurable_smul s.measurable α
  finite_range := by
    have hsub : Set.range (fun x => α * s x) ⊆ (fun r => α * r) '' Set.range s := by
      rintro _ ⟨x, rfl⟩; exact ⟨s x, ⟨x, rfl⟩, rfl⟩
    exact (s.finite_range.image _).subset hsub

/-- Suma de dos funciones simples medibles no negativas. -/
def add (s t : TINT_DEF_00024_SimpleNNFun M) : TINT_DEF_00024_SimpleNNFun M where
  toFun := fun x => s x + t x
  nonneg := fun x => add_nonneg (s.nonneg x) (t.nonneg x)
  measurable := realMeasurable_add s.measurable t.measurable
  finite_range := by
    have hsub : Set.range (fun x => s x + t x) ⊆
        (fun p : ℝ × ℝ => p.1 + p.2) '' (Set.range s ×ˢ Set.range t) := by
      rintro _ ⟨x, rfl⟩; exact ⟨(s x, t x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
    exact ((s.finite_range.prod t.finite_range).image _).subset hsub

/-- Restricción `s · 1_E` a un conjunto medible `E ∈ ℳ`. -/
noncomputable def restrict (s : TINT_DEF_00024_SimpleNNFun M) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00024_SimpleNNFun M where
  toFun := fun x => s x * TINT_DEF_00024_indicator E x
  nonneg := fun x => mul_nonneg (s.nonneg x) (indicator_nonneg E x)
  measurable := realMeasurable_mul s.measurable (realMeasurable_indicator hE)
  finite_range := by
    have hsub : Set.range (fun x => s x * TINT_DEF_00024_indicator E x) ⊆
        insert 0 (Set.range s) := by
      rintro _ ⟨x, rfl⟩
      dsimp only
      unfold TINT_DEF_00024_indicator
      split_ifs
      · right; simp [Set.mem_range]
      · left; simp
    exact (s.finite_range.insert 0).subset hsub

/-- Combinación lineal finita de indicatrices medibles `∑_{i ∈ I} a_i · 1_{E_i}`. -/
noncomputable def ofFinsetSum {ι : Type*} (I : Finset ι) (a : ι → ℝ) (E : ι → Set X)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hE : ∀ i ∈ I, E i ∈ M.sets) :
    TINT_DEF_00024_SimpleNNFun M where
  toFun := fun x => ∑ i ∈ I, a i * TINT_DEF_00024_indicator (E i) x
  nonneg := fun x => Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (indicator_nonneg (E i) x)
  measurable := by
    classical
    induction I using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact extMeasurable_const M (.finite 0)
    | insert i₀ I hi₀ ih =>
      have hEq : (fun x => ∑ i ∈ insert i₀ I, a i * TINT_DEF_00024_indicator (E i) x) =
          fun x => a i₀ * TINT_DEF_00024_indicator (E i₀) x +
            ∑ i ∈ I, a i * TINT_DEF_00024_indicator (E i) x :=
        funext fun x => Finset.sum_insert hi₀
      rw [hEq]
      exact realMeasurable_add
        (realMeasurable_smul (realMeasurable_indicator (hE i₀ (Finset.mem_insert_self i₀ I))) (a i₀))
        (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
            (fun i hi => hE i (Finset.mem_insert_of_mem hi)))
  finite_range := by
    classical
    have hsub : Set.range (fun x => ∑ i ∈ I, a i * TINT_DEF_00024_indicator (E i) x) ⊆
        (fun S : Finset ι => ∑ i ∈ S, a i) '' (I.powerset : Set (Finset ι)) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨I.filter (fun i => x ∈ E i), Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), ?_⟩
      dsimp only
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold TINT_DEF_00024_indicator
      split_ifs <;> ring
    exact (I.powerset.finite_toSet.image _).subset hsub

end TINT_DEF_00024_SimpleNNFun

/-! ### `TINT-THM-00028` (§6.2.5): Teorema de aproximación por funciones simples -/

/-- Conjuntos diádicos `E_{k, j} := { x | j / 2^k ≤ f(x) < (j + 1) / 2^k }`. -/
def TINT_THM_00028_dyadicLevel {X : Type*} (f : X → TINT_DEF_00015_NNExtReal) (k j : ℕ) :
    Set X :=
  { x : X | finite ((j : ℝ) / 2 ^ k) (by positivity) ≤ f x ∧
            f x < finite (((j + 1 : ℕ) : ℝ) / 2 ^ k) (by positivity) }

/-- Conjunto de techo `F_k := { x | k ≤ f(x) }`. -/
def TINT_THM_00028_dyadicTop {X : Type*} (f : X → TINT_DEF_00015_NNExtReal) (k : ℕ) :
    Set X :=
  { x : X | finite (k : ℝ) (Nat.cast_nonneg k) ≤ f x }

lemma dyadicLevel_measurable {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_NNExtReal} (hf : TINT_DEF_00023_NNMeasurable M f) (k j : ℕ) :
    TINT_THM_00028_dyadicLevel f k j ∈ M.sets := by
  have hEq : TINT_THM_00028_dyadicLevel f k j =
      { x : X | TINT_DEF_00015_ExtReal.finite ((j : ℝ) / 2 ^ k) ≤ (f x).toExtReal } ∩
      { x : X | (f x).toExtReal < TINT_DEF_00015_ExtReal.finite (((j + 1 : ℕ) : ℝ) / 2 ^ k) } := by
    ext x
    simp only [TINT_THM_00028_dyadicLevel, Set.mem_setOf_eq, Set.mem_inter_iff]
    cases f x <;> rfl
  rw [hEq]
  exact M.inter_mem ((TINT_PRO_00029_ray_equivalences M _).1.mp hf _)
    ((TINT_PRO_00029_ray_equivalences M _).2.1.mp hf _)

lemma dyadicTop_measurable {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_NNExtReal} (hf : TINT_DEF_00023_NNMeasurable M f) (k : ℕ) :
    TINT_THM_00028_dyadicTop f k ∈ M.sets := by
  have hEq : TINT_THM_00028_dyadicTop f k =
      { x : X | TINT_DEF_00015_ExtReal.finite (k : ℝ) ≤ (f x).toExtReal } := by
    ext x
    simp only [TINT_THM_00028_dyadicTop, Set.mem_setOf_eq]
    cases f x <;> rfl
  rw [hEq]
  exact (TINT_PRO_00029_ray_equivalences M _).1.mp hf (k : ℝ)

/-- `TINT-THM-00028`: Función simple diádica explícita `s_k` (para `k = 0`, `s_0 ≡ 0`;
para `k ≥ 1`, exactamente `∑_{j=0}^{k 2^k - 1} (j / 2^k) · 1_{E_{k,j}} + k · 1_{F_k}`). -/
noncomputable def TINT_THM_00028_dyadicApprox {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (f : X → TINT_DEF_00015_NNExtReal) (hf : TINT_DEF_00023_NNMeasurable M f) (k : ℕ) :
    TINT_DEF_00024_SimpleNNFun M :=
  (TINT_DEF_00024_SimpleNNFun.ofFinsetSum
    (Finset.range (k * 2 ^ k))
    (fun j => (j : ℝ) / 2 ^ k)
    (fun j => TINT_THM_00028_dyadicLevel f k j)
    (fun _ _ => by positivity)
    (fun j _ => dyadicLevel_measurable hf k j)).add
  (TINT_DEF_00024_SimpleNNFun.ofFinsetSum
    ({0} : Finset ℕ)
    (fun _ => (k : ℝ))
    (fun _ => TINT_THM_00028_dyadicTop f k)
    (fun _ _ => Nat.cast_nonneg k)
    (fun _ _ => dyadicTop_measurable hf k))

lemma dyadicApprox_eval_top {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_NNExtReal} (hf : TINT_DEF_00023_NNMeasurable M f) (k : ℕ)
    {x : X} (hx : x ∈ TINT_THM_00028_dyadicTop f k) :
    TINT_THM_00028_dyadicApprox f hf k x = (k : ℝ) := by
  change (∑ j ∈ Finset.range (k * 2 ^ k),
      ((j : ℝ) / 2 ^ k) * TINT_DEF_00024_indicator (TINT_THM_00028_dyadicLevel f k j) x) +
    (∑ _ ∈ ({0} : Finset ℕ), (k : ℝ) * TINT_DEF_00024_indicator (TINT_THM_00028_dyadicTop f k) x) =
    (k : ℝ)
  have hsum0 : (∑ j ∈ Finset.range (k * 2 ^ k),
      ((j : ℝ) / 2 ^ k) * TINT_DEF_00024_indicator (TINT_THM_00028_dyadicLevel f k j) x) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < k * 2 ^ k := Finset.mem_range.mp hj
    have hnot : x ∉ TINT_THM_00028_dyadicLevel f k j := by
      intro hmem
      have h1 : (((j + 1 : ℕ) : ℝ) / 2 ^ k) ≤ (k : ℝ) := by
        have h2pos : (0 : ℝ) < 2 ^ k := by positivity
        rw [div_le_iff₀ h2pos]
        have hnat : j + 1 ≤ k * 2 ^ k := hjlt
        exact_mod_cast hnat
      have hle : finite (((j + 1 : ℕ) : ℝ) / 2 ^ k) (by positivity) ≤ finite (k : ℝ) (Nat.cast_nonneg k) := h1
      exact not_lt_of_ge (le_trans hle hx) hmem.2
    simp [TINT_DEF_00024_indicator, hnot]
  rw [hsum0, zero_add, Finset.sum_singleton, TINT_DEF_00024_indicator, if_pos hx, mul_one]

lemma dyadicApprox_eval_level {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f : X → TINT_DEF_00015_NNExtReal} (hf : TINT_DEF_00023_NNMeasurable M f) (k : ℕ)
    {j : ℕ} (hj : j < k * 2 ^ k) {x : X} (hx : x ∈ TINT_THM_00028_dyadicLevel f k j) :
    TINT_THM_00028_dyadicApprox f hf k x = (j : ℝ) / 2 ^ k := by
  change (∑ i ∈ Finset.range (k * 2 ^ k),
      ((i : ℝ) / 2 ^ k) * TINT_DEF_00024_indicator (TINT_THM_00028_dyadicLevel f k i) x) +
    (∑ _ ∈ ({0} : Finset ℕ), (k : ℝ) * TINT_DEF_00024_indicator (TINT_THM_00028_dyadicTop f k) x) =
    (j : ℝ) / 2 ^ k
  have hnotTop : x ∉ TINT_THM_00028_dyadicTop f k := by
    intro htop
    have h1 : (((j + 1 : ℕ) : ℝ) / 2 ^ k) ≤ (k : ℝ) := by
      have h2pos : (0 : ℝ) < 2 ^ k := by positivity
      rw [div_le_iff₀ h2pos]
      have hnat : j + 1 ≤ k * 2 ^ k := hj
      exact_mod_cast hnat
    have hle : finite (((j + 1 : ℕ) : ℝ) / 2 ^ k) (by positivity) ≤ finite (k : ℝ) (Nat.cast_nonneg k) := h1
    exact not_lt_of_ge (le_trans hle htop) hx.2
  have htop0 : (∑ _ ∈ ({0} : Finset ℕ),
      (k : ℝ) * TINT_DEF_00024_indicator (TINT_THM_00028_dyadicTop f k) x) = 0 := by
    simp [TINT_DEF_00024_indicator, hnotTop]
  rw [htop0, add_zero, Finset.sum_eq_single j]
  · simp [TINT_DEF_00024_indicator, hx]
  · intro i _ hne
    have hnot : x ∉ TINT_THM_00028_dyadicLevel f k i := by
      intro hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (((i + 1 : ℕ) : ℝ) / 2 ^ k) ≤ (j : ℝ) / 2 ^ k := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast (show i + 1 ≤ j by omega)
        have hle' : finite (((i + 1 : ℕ) : ℝ) / 2 ^ k) (by positivity) ≤
            finite ((j : ℝ) / 2 ^ k) (by positivity) := hle
        exact not_lt_of_ge (le_trans hle' hx.1) hi.2
      · have hle : (((j + 1 : ℕ) : ℝ) / 2 ^ k) ≤ (i : ℝ) / 2 ^ k := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast (show j + 1 ≤ i by omega)
        have hle' : finite (((j + 1 : ℕ) : ℝ) / 2 ^ k) (by positivity) ≤
            finite ((i : ℝ) / 2 ^ k) (by positivity) := hle
        exact not_lt_of_ge (le_trans hle' hi.1) hx.2
    simp [TINT_DEF_00024_indicator, hnot]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))

lemma exists_dyadicLevel_of_lt {X : Type*} (f : X → TINT_DEF_00015_NNExtReal) (k : ℕ)
    {x : X} (hx : f x < finite (k : ℝ) (Nat.cast_nonneg k)) :
    ∃ j < k * 2 ^ k, x ∈ TINT_THM_00028_dyadicLevel f k j := by
  obtain ⟨r, hr, hfx⟩ := (lt_posInf_iff_exists_finite (f x)).mp (lt_trans hx (finite_lt_posInf _ _))
  rw [hfx] at hx
  have hrk : r < (k : ℝ) := hx
  let j : ℕ := Nat.floor (r * 2 ^ k)
  have hj_le : (j : ℝ) ≤ r * 2 ^ k := Nat.floor_le (by positivity)
  have hj_lt : r * 2 ^ k < (j : ℝ) + 1 := Nat.lt_floor_add_one (r * 2 ^ k)
  have h2pos : (0 : ℝ) < 2 ^ k := by positivity
  have hj_bound : j < k * 2 ^ k := by
    have h1 : (j : ℝ) < (k : ℝ) * 2 ^ k := by nlinarith
    exact_mod_cast h1
  refine ⟨j, hj_bound, ?_, ?_⟩
  · rw [hfx]; show (j : ℝ) / 2 ^ k ≤ r; exact (div_le_iff₀ h2pos).mpr hj_le
  · rw [hfx]; show r < ((j + 1 : ℕ) : ℝ) / 2 ^ k
    rw [Nat.cast_add, Nat.cast_one, lt_div_iff₀ h2pos]; exact hj_lt

/-- `TINT-THM-00028` (Partes 1–4): Aproximación monótona creciente por funciones simples
diádicas explícitas con convergencia puntual universal y convergencia uniforme sobre todo
subconjunto donde `f` está acotada. -/
theorem TINT_THM_00028_simple_approximation {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (f : X → TINT_DEF_00015_NNExtReal) (hf : TINT_DEF_00023_NNMeasurable M f) :
    let s := TINT_THM_00028_dyadicApprox f hf
    (∀ k x, 0 ≤ s k x) ∧
    (∀ k x, s k x ≤ s (k + 1) x) ∧
    (∀ k x, (s k).toNNFun x ≤ f x) ∧
    (∀ x, TINT_PRO_00023_nnSup (Set.range fun k => (s k).toNNFun x) = f x) ∧
    (∀ x r (hr : 0 ≤ r), f x = finite r hr →
      Filter.Tendsto (fun k => s k x) Filter.atTop (nhds r)) ∧
    (∀ (A : Set X) (B : ℝ) (hB : 0 ≤ B), (∀ x ∈ A, f x ≤ finite B hB) →
      ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ A, |(f x).toReal - s k x| < ε) := by
  intro s
  have hle_f : ∀ k x, (s k).toNNFun x ≤ f x := by
    intro k x
    by_cases htop : x ∈ TINT_THM_00028_dyadicTop f k
    · have hev := dyadicApprox_eval_top hf k htop
      show finite (s k x) ((s k).nonneg x) ≤ f x
      have h1 : finite (s k x) ((s k).nonneg x) = finite (k : ℝ) (Nat.cast_nonneg k) := ext_finite hev
      rw [h1]; exact htop
    · have hlt : f x < finite (k : ℝ) (Nat.cast_nonneg k) := lt_of_not_ge htop
      obtain ⟨j, hj, hxj⟩ := exists_dyadicLevel_of_lt f k hlt
      have hev := dyadicApprox_eval_level hf k hj hxj
      show finite (s k x) ((s k).nonneg x) ≤ f x
      have h1 : finite (s k x) ((s k).nonneg x) = finite ((j : ℝ) / 2 ^ k) (by positivity) := ext_finite hev
      rw [h1]; exact hxj.1
  have hmono : ∀ k x, s k x ≤ s (k + 1) x := by
    intro k x
    by_cases htop : x ∈ TINT_THM_00028_dyadicTop f k
    · rw [dyadicApprox_eval_top hf k htop]
      by_cases htop1 : x ∈ TINT_THM_00028_dyadicTop f (k + 1)
      · rw [dyadicApprox_eval_top hf (k + 1) htop1]
        exact_mod_cast Nat.le_succ k
      · have hlt1 : f x < finite ((k + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) := lt_of_not_ge htop1
        obtain ⟨r, hr, hxr⟩ := exists_dyadicLevel_of_lt f (k + 1) hlt1
        rw [dyadicApprox_eval_level hf (k + 1) hr hxr]
        have hlt_r : finite (k : ℝ) (Nat.cast_nonneg k) <
            finite (((r + 1 : ℕ) : ℝ) / 2 ^ (k + 1)) (by positivity) := lt_of_le_of_lt htop hxr.2
        have h1 : (k : ℝ) < ((r + 1 : ℕ) : ℝ) / 2 ^ (k + 1) := hlt_r
        have h2pos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
        have h2 : (k : ℝ) * 2 ^ (k + 1) < ((r + 1 : ℕ) : ℝ) := (lt_div_iff₀ h2pos).mp h1
        have hnat : k * 2 ^ (k + 1) < r + 1 := by exact_mod_cast h2
        have hnat' : k * 2 ^ (k + 1) ≤ r := by omega
        have h3 : (k : ℝ) * 2 ^ (k + 1) ≤ (r : ℝ) := by exact_mod_cast hnat'
        exact (le_div_iff₀ h2pos).mpr h3
    · have hlt : f x < finite (k : ℝ) (Nat.cast_nonneg k) := lt_of_not_ge htop
      obtain ⟨j, hj, hxj⟩ := exists_dyadicLevel_of_lt f k hlt
      rw [dyadicApprox_eval_level hf k hj hxj]
      have hlt1 : f x < finite ((k + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) :=
        lt_of_lt_of_le hlt (by show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ); exact_mod_cast Nat.le_succ k)
      obtain ⟨r, hr, hxr⟩ := exists_dyadicLevel_of_lt f (k + 1) hlt1
      rw [dyadicApprox_eval_level hf (k + 1) hr hxr]
      have hlt_r : finite ((j : ℝ) / 2 ^ k) (by positivity) <
          finite (((r + 1 : ℕ) : ℝ) / 2 ^ (k + 1)) (by positivity) := lt_of_le_of_lt hxj.1 hxr.2
      have h1 : (j : ℝ) / 2 ^ k < ((r + 1 : ℕ) : ℝ) / 2 ^ (k + 1) := hlt_r
      have h2pos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      have h2 : (2 * j : ℝ) < ((r + 1 : ℕ) : ℝ) := by
        rw [pow_succ] at h1
        have hposk : (0 : ℝ) < 2 ^ k := by positivity
        have := (div_lt_div_iff₀ hposk (by positivity : (0 : ℝ) < 2 ^ k * 2)).mp h1
        nlinarith
      have hnat : 2 * j < r + 1 := by exact_mod_cast h2
      have hnat' : 2 * j ≤ r := by omega
      have h3 : (2 * j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnat'
      rw [pow_succ]
      have hposk : (0 : ℝ) < 2 ^ k := by positivity
      rw [div_le_div_iff₀ hposk (by positivity : (0 : ℝ) < 2 ^ k * 2)]
      nlinarith
  have hgap : ∀ (k : ℕ) (x : X) (r : ℝ) (hr : 0 ≤ r), f x = finite r hr → r < (k : ℝ) →
      0 ≤ r - s k x ∧ r - s k x < 1 / 2 ^ k := by
    intro k x r hr hfx hrk
    have hlt : f x < finite (k : ℝ) (Nat.cast_nonneg k) := by rw [hfx]; exact hrk
    obtain ⟨j, hj, hxj⟩ := exists_dyadicLevel_of_lt f k hlt
    rw [dyadicApprox_eval_level hf k hj hxj]
    have h1 : (j : ℝ) / 2 ^ k ≤ r := by
      have h := hxj.1; rw [hfx] at h; exact h
    have h2 : r < ((j + 1 : ℕ) : ℝ) / 2 ^ k := by
      have h := hxj.2; rw [hfx] at h; exact h
    rw [Nat.cast_add, Nat.cast_one, add_div] at h2
    exact ⟨by linarith, by linarith⟩
  have hsup : ∀ x, TINT_PRO_00023_nnSup (Set.range fun k => (s k).toNNFun x) = f x := by
    intro x
    refine le_antisymm (nnSup_le (by rintro _ ⟨k, rfl⟩; exact hle_f k x)) ?_
    cases hfx : f x with
    | posInf =>
      by_contra hlt
      have hlt' : TINT_PRO_00023_nnSup (Set.range fun k => (s k).toNNFun x) < posInf :=
        lt_of_not_ge hlt
      obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt'
      obtain ⟨k, hk⟩ := exists_nat_gt S
      have htop : x ∈ TINT_THM_00028_dyadicTop f k := by
        unfold TINT_THM_00028_dyadicTop
        simp [hfx]
      have hev : s k x = (k : ℝ) := dyadicApprox_eval_top hf k htop
      have hle : (s k).toNNFun x ≤ finite S hS := hSeq ▸ le_nnSup ⟨k, rfl⟩
      have hle' : s k x ≤ S := hle
      linarith
    | finite r hr =>
      have hfin : TINT_PRO_00023_nnSup (Set.range fun k => (s k).toNNFun x) < posInf :=
        lt_of_le_of_lt (nnSup_le (by rintro _ ⟨k, rfl⟩; exact hfx ▸ hle_f k x)) (finite_lt_posInf _ _)
      obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
      rw [hSeq]
      show r ≤ S
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt r
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / ε)
      let k := max k₁ k₂
      have hrk : r < (k : ℝ) := lt_of_lt_of_le hk₁ (by exact_mod_cast le_max_left k₁ k₂)
      have hgapk := (hgap k x r hr hfx hrk).2
      have hpow : 1 / (2 : ℝ) ^ k < ε := by
        have hklt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
        have h1 : 1 / ε < (k : ℝ) := lt_of_lt_of_le hk₂ (by exact_mod_cast le_max_right k₁ k₂)
        have h2 : 1 / ε < (2 : ℝ) ^ k := lt_trans h1 hklt
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        rw [div_lt_iff₀ h2pos]
        have := (div_lt_iff₀ hε).mp h2
        linarith
      have hleS : s k x ≤ S := by
        have h := hSeq ▸ le_nnSup (A := Set.range fun m => (s m).toNNFun x) ⟨k, rfl⟩
        exact h
      linarith
  have htend : ∀ x r (hr : 0 ≤ r), f x = finite r hr →
      Filter.Tendsto (fun k => s k x) Filter.atTop (nhds r) := by
    intro x r hr hfx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt r
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / ε)
    refine ⟨max k₁ k₂, fun k hk => ?_⟩
    have hrk : r < (k : ℝ) := lt_of_lt_of_le hk₁ (by exact_mod_cast le_trans (le_max_left k₁ k₂) hk)
    have ⟨hg1, hg2⟩ := hgap k x r hr hfx hrk
    have hpow : 1 / (2 : ℝ) ^ k < ε := by
      have hklt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      have h1 : 1 / ε < (k : ℝ) := lt_of_lt_of_le hk₂ (by exact_mod_cast le_trans (le_max_right k₁ k₂) hk)
      have h2 : 1 / ε < (2 : ℝ) ^ k := lt_trans h1 hklt
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hε).mp h2
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hunif : ∀ (A : Set X) (B : ℝ) (hB : 0 ≤ B), (∀ x ∈ A, f x ≤ finite B hB) →
      ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ A, |(f x).toReal - s k x| < ε := by
    intro A B hB hAB ε hε
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt B
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / ε)
    refine ⟨max k₁ k₂, fun k hk x hxA => ?_⟩
    have hfin : f x < posInf := lt_of_le_of_lt (hAB x hxA) (finite_lt_posInf _ _)
    obtain ⟨r, hr, hfx⟩ := (lt_posInf_iff_exists_finite (f x)).mp hfin
    have hrB : r ≤ B := by
      have h := hAB x hxA; rw [hfx] at h; exact h
    have hrk : r < (k : ℝ) := lt_of_le_of_lt hrB
      (lt_of_lt_of_le hk₁ (by exact_mod_cast le_trans (le_max_left k₁ k₂) hk))
    have ⟨hg1, hg2⟩ := hgap k x r hr hfx hrk
    have hpow : 1 / (2 : ℝ) ^ k < ε := by
      have hklt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      have h1 : 1 / ε < (k : ℝ) := lt_of_lt_of_le hk₂ (by exact_mod_cast le_trans (le_max_right k₁ k₂) hk)
      have h2 : 1 / ε < (2 : ℝ) ^ k := lt_trans h1 hklt
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hε).mp h2
      linarith
    rw [hfx, toReal_finite, abs_of_nonneg hg1]
    exact lt_trans hg2 hpow
  exact ⟨fun k x => (s k).nonneg x, hmono, hle_f, hsup, htend, hunif⟩

end TratadoIntegracion.Chapter6.MeasurableFunctions
