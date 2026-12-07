import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter5.RegularityVitali
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter7.ExtensionCompletion

/-!
# Capítulo 7, Sección 7.3 — Espacios medibles producto, secciones y existencia y unicidad de la medida producto

Certificación en nivel `lean-structural` de los cinco resultados de §7.3 de `TINT-C07 v1.0.0`:

- `TINT-DEF-00031` (§7.3.1, `choice-use: none`): Rectángulos medibles `ℛ(ℳ, 𝒩)`,
  `σ`-álgebra producto `ℳ ⊗ 𝒩 := σ(ℛ(ℳ, 𝒩))`, y secciones de conjuntos (`E_x`, `E^y`) y de
  funciones (`f_x`, `f^y`).
- `TINT-PRO-00035` (§7.3.2, `choice-use: none`): Medibilidad de secciones de conjuntos y
  de funciones medibles en el producto.
- `TINT-THM-00036` (§7.3.3, `choice-use: none`): Existencia y unicidad de la medida producto
  `μ ⊗ ν` para espacios `σ`-finitos (vía teorema `π`-`λ` de Dynkin y Beppo Levi, sin elección).
- `TINT-PRO-00036` (§7.3.4, `choice-use: AC_omega`): Productos euclidianos
  `ℬ(ℝ^{n₁}) ⊗ ℬ(ℝ^{n₂}) = ℬ(ℝ^{n₁+n₂})`, coincidencia de `λ_{n₁}|_ℬ ⊗ λ_{n₂}|_ℬ` con
  `λ_{n₁+n₂}|_ℬ`, `ℒ(ℝⁿ)` como completación de `ℬ(ℝⁿ)`, e inclusión
  `ℒ(ℝ^{n₁}) ⊗ ℒ(ℝ^{n₂}) ⊆ ℒ(ℝ^{n₁+n₂})` con completación exacta igual a `ℒ(ℝ^{n₁+n₂})`.
- `TINT-CEX-00019` (§7.3.5, `choice-use: AC`, hoja aislada al final del archivo):
  No completitud del producto `ℒ(ℝ^{n₁}) ⊗ ℒ(ℝ^{n₂}) ⊊ ℒ(ℝ^{n₁+n₂})` mediante
  `W = {0} × (V × [0, 1]^{n₂-1})` usando el conjunto de Vitali `TINT-THM-00027`.

Sin importaciones de teoría de la medida, reales extendidos preconstruidos ni integración
de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter7.ProductMeasure

open Function
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter5.RegularityVitali
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter7.ExtensionCompletion

/-! ### `TINT-DEF-00031` (§7.3.1, `choice-use: none`): `σ`-álgebra producto y secciones -/

/-- `TINT-DEF-00031` (Parte 1a): Familia `ℛ(ℳ, 𝒩)` de rectángulos medibles `A × B`. -/
def TINT_DEF_00031_measurableRectangles {X Y : Type*}
    (M : TINT_DEF_00017_SigmaAlgebra X) (N : TINT_DEF_00017_SigmaAlgebra Y) : Set (Set (X × Y)) :=
  { R | ∃ A ∈ M.sets, ∃ B ∈ N.sets, R = A ×ˢ B }

/-- `TINT-DEF-00031` (Parte 1b): `σ`-álgebra producto `ℳ ⊗ 𝒩 := σ(ℛ(ℳ, 𝒩))`. -/
def TINT_DEF_00031_productSigma {X Y : Type*}
    (M : TINT_DEF_00017_SigmaAlgebra X) (N : TINT_DEF_00017_SigmaAlgebra Y) :
    TINT_DEF_00017_SigmaAlgebra (X × Y) :=
  TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00031_measurableRectangles M N)

/-- `TINT-DEF-00031` (Parte 2a): `x`-sección (corte vertical) `E_x := {y ∈ Y | (x, y) ∈ E}`. -/
def TINT_DEF_00031_sectionX {X Y : Type*} (E : Set (X × Y)) (x : X) : Set Y :=
  { y | (x, y) ∈ E }

/-- `TINT-DEF-00031` (Parte 2b): `y`-sección (corte horizontal) `E^y := {x ∈ X | (x, y) ∈ E}`. -/
def TINT_DEF_00031_sectionY {X Y : Type*} (E : Set (X × Y)) (y : Y) : Set X :=
  { x | (x, y) ∈ E }

/-- `TINT-DEF-00031` (Parte 3a): Función sección vertical `f_x(y) := f(x, y)`. -/
def TINT_DEF_00031_funSectionX {X Y α : Type*} (f : X × Y → α) (x : X) : Y → α :=
  fun y => f (x, y)

/-- `TINT-DEF-00031` (Parte 3b): Función sección horizontal `f^y(x) := f(x, y)`. -/
def TINT_DEF_00031_funSectionY {X Y α : Type*} (f : X × Y → α) (y : Y) : X → α :=
  fun x => f (x, y)

/-- Los rectángulos medibles forman un sistema `π`. -/
lemma measurableRectangles_isPiSystem {X Y : Type*}
    (M : TINT_DEF_00017_SigmaAlgebra X) (N : TINT_DEF_00017_SigmaAlgebra Y) :
    TINT_DEF_00029_IsPiSystem (TINT_DEF_00031_measurableRectangles M N) := by
  rintro _ _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
  refine ⟨A₁ ∩ A₂, M.inter_mem hA₁ hA₂, B₁ ∩ B₂, N.inter_mem hB₁ hB₂, ?_⟩
  ext ⟨x, y⟩; simp; tauto

lemma rect_mem_productSigma {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    {A : Set X} {B : Set Y} (hA : A ∈ M.sets) (hB : B ∈ N.sets) :
    A ×ˢ B ∈ (TINT_DEF_00031_productSigma M N).sets :=
  fun _ hsub => hsub ⟨A, hA, B, hB, rfl⟩

/-! ### `TINT-PRO-00035` (§7.3.2, `choice-use: none`): Medibilidad de secciones -/

/-- `TINT-PRO-00035` (Parte 1): Toda sección vertical `E_x` y horizontal `E^y` de un conjunto
`E ∈ ℳ ⊗ 𝒩` es medible en el factor correspondiente. -/
theorem TINT_PRO_00035_section_set_measurable {X Y : Type*}
    (M : TINT_DEF_00017_SigmaAlgebra X) (N : TINT_DEF_00017_SigmaAlgebra Y)
    {E : Set (X × Y)} (hE : E ∈ (TINT_DEF_00031_productSigma M N).sets) :
    (∀ x : X, TINT_DEF_00031_sectionX E x ∈ N.sets) ∧
    (∀ y : Y, TINT_DEF_00031_sectionY E y ∈ M.sets) := by
  constructor
  · intro x
    let Fx : TINT_DEF_00017_SigmaAlgebra (X × Y) := {
      sets := { S | TINT_DEF_00031_sectionX S x ∈ N.sets }
      univ_mem := by simpa [TINT_DEF_00031_sectionX] using N.univ_mem
      compl_mem := fun {S} hS => by
        show TINT_DEF_00031_sectionX Sᶜ x ∈ N.sets
        have hEq : TINT_DEF_00031_sectionX Sᶜ x = (TINT_DEF_00031_sectionX S x)ᶜ := rfl
        rw [hEq]; exact N.compl_mem hS
      iUnion_mem := fun f hf => by
        show TINT_DEF_00031_sectionX (⋃ n, f n) x ∈ N.sets
        have hEq : TINT_DEF_00031_sectionX (⋃ n, f n) x = ⋃ n, TINT_DEF_00031_sectionX (f n) x := by
          ext y; simp [TINT_DEF_00031_sectionX]
        rw [hEq]; exact N.iUnion_mem _ hf
    }
    exact hE Fx (by
      rintro _ ⟨A, _, B, hB, rfl⟩
      show TINT_DEF_00031_sectionX (A ×ˢ B) x ∈ N.sets
      by_cases hx : x ∈ A
      · have hEq : TINT_DEF_00031_sectionX (A ×ˢ B) x = B := by
          ext y; simp [TINT_DEF_00031_sectionX, hx]
        rw [hEq]; exact hB
      · have hEq : TINT_DEF_00031_sectionX (A ×ˢ B) x = ∅ := by
          ext y; simp [TINT_DEF_00031_sectionX, hx]
        rw [hEq]; exact N.empty_mem)
  · intro y
    let Fy : TINT_DEF_00017_SigmaAlgebra (X × Y) := {
      sets := { S | TINT_DEF_00031_sectionY S y ∈ M.sets }
      univ_mem := by simpa [TINT_DEF_00031_sectionY] using M.univ_mem
      compl_mem := fun {S} hS => by
        show TINT_DEF_00031_sectionY Sᶜ y ∈ M.sets
        have hEq : TINT_DEF_00031_sectionY Sᶜ y = (TINT_DEF_00031_sectionY S y)ᶜ := rfl
        rw [hEq]; exact M.compl_mem hS
      iUnion_mem := fun f hf => by
        show TINT_DEF_00031_sectionY (⋃ n, f n) y ∈ M.sets
        have hEq : TINT_DEF_00031_sectionY (⋃ n, f n) y = ⋃ n, TINT_DEF_00031_sectionY (f n) y := by
          ext x; simp [TINT_DEF_00031_sectionY]
        rw [hEq]; exact M.iUnion_mem _ hf
    }
    exact hE Fy (by
      rintro _ ⟨A, hA, B, _, rfl⟩
      show TINT_DEF_00031_sectionY (A ×ˢ B) y ∈ M.sets
      by_cases hy : y ∈ B
      · have hEq : TINT_DEF_00031_sectionY (A ×ˢ B) y = A := by
          ext x; simp [TINT_DEF_00031_sectionY, hy]
        rw [hEq]; exact hA
      · have hEq : TINT_DEF_00031_sectionY (A ×ˢ B) y = ∅ := by
          ext x; simp [TINT_DEF_00031_sectionY, hy]
        rw [hEq]; exact M.empty_mem)

/-- `TINT-PRO-00035` (Parte 2): Toda sección `f_x` y `f^y` de una función `(ℳ ⊗ 𝒩)`-medible
`f : X × Y → ℝ̄` es medible en el factor correspondiente. -/
theorem TINT_PRO_00035_section_fun_measurable {X Y : Type*}
    (M : TINT_DEF_00017_SigmaAlgebra X) (N : TINT_DEF_00017_SigmaAlgebra Y)
    {f : X × Y → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00031_productSigma M N) f) :
    (∀ x : X, TINT_DEF_00023_ExtMeasurable N (TINT_DEF_00031_funSectionX f x)) ∧
    (∀ y : Y, TINT_DEF_00023_ExtMeasurable M (TINT_DEF_00031_funSectionY f y)) := by
  constructor
  · intro x c
    have hEc : { p : X × Y | TINT_DEF_00015_ExtReal.finite c < f p } ∈
        (TINT_DEF_00031_productSigma M N).sets := hf c
    exact (TINT_PRO_00035_section_set_measurable M N hEc).1 x
  · intro y c
    have hEc : { p : X × Y | TINT_DEF_00015_ExtReal.finite c < f p } ∈
        (TINT_DEF_00031_productSigma M N).sets := hf c
    exact (TINT_PRO_00035_section_set_measurable M N hEc).2 y

/-- Corolario inmediato de `TINT-PRO-00035` para funciones no negativas `f : X × Y → [0, +∞]`. -/
lemma section_nnMeasurable {X Y : Type*}
    (M : TINT_DEF_00017_SigmaAlgebra X) (N : TINT_DEF_00017_SigmaAlgebra Y)
    {f : X × Y → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable (TINT_DEF_00031_productSigma M N) f) :
    (∀ x : X, TINT_DEF_00023_NNMeasurable N (TINT_DEF_00031_funSectionX f x)) ∧
    (∀ y : Y, TINT_DEF_00023_NNMeasurable M (TINT_DEF_00031_funSectionY f y)) :=
  TINT_PRO_00035_section_fun_measurable M N hf

/-! ### Auxiliares para `TINT-THM-00036`: integral de `c · 1_A` y medidas restringidas -/

/-- Integral de `c · 1_A` para `c ∈ [0, +∞]` y `A ∈ ℳ` bajo la Convención 5.2.2 (`0 · (+∞) = 0`). -/
lemma nnIntegral_const_mul_nnIndicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (c : TINT_DEF_00015_NNExtReal) {A : Set X} (hA : A ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (fun x => c * TINT_DEF_00024_nnIndicator A x) = c * μ A := by
  have hind : TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator A) = μ A := by
    let sA : TINT_DEF_00024_SimpleNNFun M := {
      toFun := TINT_DEF_00024_indicator A
      nonneg := fun x => by
        unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num
      measurable := realMeasurable_indicator hA
      finite_range := ((Set.finite_singleton (0 : ℝ)).insert 1).subset (by
        rintro _ ⟨x, rfl⟩
        unfold TINT_DEF_00024_indicator
        split_ifs
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    }
    have hsEq : sA.toNNFun = TINT_DEF_00024_nnIndicator A := by
      ext x
      unfold TINT_DEF_00024_nnIndicator
      by_cases hx : x ∈ A
      · rw [if_pos hx]; exact ext_finite (by simp [sA, TINT_DEF_00024_indicator, hx])
      · rw [if_neg hx]; exact ext_finite (by simp [sA, TINT_DEF_00024_indicator, hx])
    rw [← hsEq, TINT_PRO_00032_consistent_simple]
    have hrepr : ∀ x : X, sA x = ∑ _ ∈ ({()} : Finset Unit),
        (1 : ℝ) * TINT_DEF_00024_indicator A x := fun x => by
      simp [sA]
    rw [TINT_PRO_00031_repr_independent μ sA ({()} : Finset Unit) (fun _ => 1) (fun _ => A)
      (fun _ _ => zero_le_one) (fun _ _ => hA) hrepr]
    simp only [Finset.sum_singleton, ofReal_of_nonneg zero_le_one]
    exact one_mul (μ A)
  cases c with
  | finite r hr =>
    have hEq : (fun x => finite r hr * TINT_DEF_00024_nnIndicator A x) =
        fun x => ofReal r * TINT_DEF_00024_nnIndicator A x :=
      funext fun x => by rw [ofReal_of_nonneg hr]
    rw [hEq, (TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator A)
      (TINT_DEF_00024_nnIndicator A)).2.2.1 r hr, hind, ofReal_of_nonneg hr]
  | posInf =>
    by_cases hA0 : μ A = 0
    · rw [hA0, mul_zero]
      have hmeas : TINT_DEF_00023_NNMeasurable M
          (fun x => posInf * TINT_DEF_00024_nnIndicator A x) :=
        nnMeasurable_mul (extMeasurable_const M .posInf) (nnMeasurable_nnIndicator hA)
      exact (TINT_PRO_00032_zero_and_finite_ae μ hmeas).1.mpr
        ⟨A, hA, hA0, fun x hx => by
          dsimp only; unfold TINT_DEF_00024_nnIndicator; rw [if_neg hx, mul_zero]⟩
    · have hApos : 0 < μ A := lt_of_le_of_ne (zero_le _) (Ne.symm hA0)
      have hR : posInf * μ A = posInf := by
        cases hμA : μ A with
        | posInf => rfl
        | finite a ha =>
          rw [hμA] at hA0
          have ha0 : a ≠ 0 := fun h => hA0 (ext_finite h)
          change TINT_DEF_00015_NNExtReal.mul posInf (finite a ha) = posInf
          simp [TINT_DEF_00015_NNExtReal.mul, ha0]
      rw [hR]
      refine le_antisymm (le_posInf _) ?_
      have hge_nat : ∀ m : ℕ, ofReal (m : ℝ) * μ A ≤
          TINT_DEF_00026_nnIntegral μ (fun x => posInf * TINT_DEF_00024_nnIndicator A x) := by
        intro m
        rw [← hind, ← (TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator A)
          (TINT_DEF_00024_nnIndicator A)).2.2.1 (m : ℝ) (Nat.cast_nonneg m)]
        exact (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x =>
          mul_le_mul' (le_posInf _) (le_refl _)
      cases hval : TINT_DEF_00026_nnIntegral μ (fun x => posInf * TINT_DEF_00024_nnIndicator A x) with
      | posInf => exact le_refl _
      | finite u hu =>
        exfalso
        cases hμA : μ A with
        | posInf =>
          have h1 := hge_nat 1
          rw [hval, hμA, Nat.cast_one, ofReal_of_nonneg zero_le_one] at h1
          have h1' : finite 1 zero_le_one * posInf = posInf := one_mul posInf
          rw [h1'] at h1
          exact not_lt_of_ge h1 (finite_lt_posInf u hu)
        | finite a ha =>
          rw [hμA] at hApos
          have ha_pos : 0 < a := hApos
          obtain ⟨m, hm⟩ := exists_nat_gt (u / a)
          have h1 := hge_nat m
          rw [hval, hμA, ofReal_of_nonneg (Nat.cast_nonneg m), finite_mul_finite] at h1
          have hreal : (m : ℝ) * a ≤ u := h1
          have hgt : u < (m : ℝ) * a := (div_lt_iff₀ ha_pos).mp hm
          linarith

/-- Medida restringida `μ_A(E) := μ(E ∩ A)` para `A ∈ ℳ`. -/
noncomputable def restrictedMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A : Set X} (hA : A ∈ M.sets) :
    TINT_DEF_00020_Measure M where
  toFun E := μ (E ∩ A)
  empty := by simp [μ.empty]
  iUnion_disjoint f hf hdisj := by
    rw [Set.iUnion_inter]
    exact μ.iUnion_disjoint (fun n => f n ∩ A) (fun n => M.inter_mem (hf n) hA)
      (fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)

/-- Para toda `g ≥ 0` medible, `∫_X g dμ_A = ∫_X g · 1_A dμ`. -/
lemma nnIntegral_restrictedMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A : Set X} (hA : A ∈ M.sets)
    {g : X → TINT_DEF_00015_NNExtReal} (hg : TINT_DEF_00023_NNMeasurable M g) :
    TINT_DEF_00026_nnIntegral (restrictedMeasure μ hA) g =
      TINT_DEF_00026_nnIntegral μ (fun x => g x * TINT_DEF_00024_nnIndicator A x) := by
  have hsimple : ∀ s : TINT_DEF_00024_SimpleNNFun M,
      TINT_DEF_00026_nnIntegral (restrictedMeasure μ hA) s.toNNFun =
        TINT_DEF_00026_nnIntegral μ (fun x => s.toNNFun x * TINT_DEF_00024_nnIndicator A x) := by
    intro s
    rw [TINT_PRO_00032_consistent_simple]
    have hsA_eq : (s.restrict hA).toNNFun = fun x => s.toNNFun x * TINT_DEF_00024_nnIndicator A x := by
      ext x
      unfold TINT_DEF_00024_nnIndicator
      by_cases hx : x ∈ A
      · rw [if_pos hx, mul_one]
        exact ext_finite (by simp [TINT_DEF_00024_SimpleNNFun.restrict, TINT_DEF_00024_indicator, hx])
      · rw [if_neg hx, mul_zero]
        exact ext_finite (by simp [TINT_DEF_00024_SimpleNNFun.restrict, TINT_DEF_00024_indicator, hx])
    rw [← hsA_eq, TINT_PRO_00032_consistent_simple]
    change TINT_DEF_00025_simpleIntegral (restrictedMeasure μ hA) s =
      TINT_DEF_00025_simpleIntegralOn μ hA s
    rw [TINT_PRO_00031_simpleIntegralOn_eq]
    rfl
  let s := TINT_THM_00028_dyadicApprox g hg
  have hs := TINT_THM_00028_simple_approximation g hg
  have hMCT1 := (TINT_THM_00029_monotone_convergence (restrictedMeasure μ hA)
    (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) (fun k x => hs.2.1 k x)).2
  have hsup1 : nnSeqSup (fun k => (s k).toNNFun) = g := funext hs.2.2.2.1
  rw [hsup1] at hMCT1
  have hMCT2 := (TINT_THM_00029_monotone_convergence μ
    (fun k x => (s k).toNNFun x * TINT_DEF_00024_nnIndicator A x)
    (fun k => nnMeasurable_mul (s k).toNNFun_measurable (nnMeasurable_nnIndicator hA))
    (fun k x => mul_le_mul' (hs.2.1 k x) (le_refl _))).2
  have hsup2 : nnSeqSup (fun k x => (s k).toNNFun x * TINT_DEF_00024_nnIndicator A x) =
      fun x => g x * TINT_DEF_00024_nnIndicator A x := by
    ext x
    unfold TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ A
    · rw [if_pos hx, mul_one]
      have h1 : (fun k => (s k).toNNFun x * 1) = fun k => (s k).toNNFun x := funext fun k => mul_one _
      unfold nnSeqSup
      simp_rw [if_pos hx, mul_one]
      exact hs.2.2.2.1 x
    · rw [if_neg hx, mul_zero]
      unfold nnSeqSup
      simp_rw [if_neg hx, mul_zero]
      refine le_antisymm (nnSup_le ?_) (zero_le _)
      rintro _ ⟨_, rfl⟩; exact le_refl 0
  rw [hsup2] at hMCT2
  rw [hMCT1, hMCT2]
  congr 1; ext v
  simp [hsimple]

/-- Auxiliar: si `u ≤ v < +∞` son `NNMeasurable`, su diferencia `v - u` es `NNMeasurable`. -/
lemma nnMeasurable_sub_of_finite {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {u v d : X → TINT_DEF_00015_NNExtReal}
    (hu : TINT_DEF_00023_NNMeasurable M u) (hv : TINT_DEF_00023_NNMeasurable M v)
    (hufin : ∀ x, u x < posInf) (hvfin : ∀ x, v x < posInf)
    (hadd : ∀ x, d x + u x = v x) :
    TINT_DEF_00023_NNMeasurable M d := by
  have huR : TINT_DEF_00023_RealMeasurable M (fun x => (u x).toReal) := by
    have hEq : (fun x => extToReal (u x).toExtReal) = fun x => (u x).toReal := funext fun x => by
      obtain ⟨r, hr, hux⟩ := (lt_posInf_iff_exists_finite _).mp (hufin x)
      rw [hux]; rfl
    rw [← hEq]
    exact extToReal_measurable hu
  have hvR : TINT_DEF_00023_RealMeasurable M (fun x => (v x).toReal) := by
    have hEq : (fun x => extToReal (v x).toExtReal) = fun x => (v x).toReal := funext fun x => by
      obtain ⟨r, hr, hvx⟩ := (lt_posInf_iff_exists_finite _).mp (hvfin x)
      rw [hvx]; rfl
    rw [← hEq]
    exact extToReal_measurable hv
  have hnegR : TINT_DEF_00023_RealMeasurable M (fun x => -(u x).toReal) := by
    have hEq : (fun x => TINT_DEF_00015_ExtReal.finite (-(u x).toReal)) =
        fun x => extSmul (-1) (TINT_DEF_00015_ExtReal.finite (u x).toReal) := funext fun x => by
      unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial; simp
    show TINT_DEF_00023_ExtMeasurable M (fun x => TINT_DEF_00015_ExtReal.finite (-(u x).toReal))
    rw [hEq]
    exact extMeasurable_smul huR (-1)
  have hdiffR : TINT_DEF_00023_RealMeasurable M (fun x => (v x).toReal - (u x).toReal) := by
    have hEq : (fun x => (v x).toReal - (u x).toReal) = fun x => (v x).toReal + -(u x).toReal :=
      funext fun x => sub_eq_add_neg _ _
    rw [hEq]
    exact realMeasurable_add hvR hnegR
  have hdEq : (fun x => (d x).toExtReal) = fun x => TINT_DEF_00015_ExtReal.finite ((v x).toReal - (u x).toReal) := by
    ext x
    obtain ⟨ru, hru, hux⟩ := (lt_posInf_iff_exists_finite _).mp (hufin x)
    obtain ⟨rv, hrv, hvx⟩ := (lt_posInf_iff_exists_finite _).mp (hvfin x)
    have hle : d x ≤ v x := by
      have h0 := hadd x
      rw [← h0]
      exact le_trans (le_of_eq (add_zero _).symm) (add_le_add' (le_refl _) (zero_le _))
    have hdfin : d x < posInf := lt_of_le_of_lt hle (hvfin x)
    obtain ⟨rd, hrd, hdx⟩ := (lt_posInf_iff_exists_finite _).mp hdfin
    have hsum := hadd x
    rw [hdx, hux, hvx, finite_add_finite] at hsum
    have hreal : rd + ru = rv := congrArg TINT_DEF_00015_NNExtReal.toReal hsum
    rw [hdx, hux, hvx]
    change TINT_DEF_00015_ExtReal.finite rd = TINT_DEF_00015_ExtReal.finite (rv - ru)
    congr 1; linarith
  show TINT_DEF_00023_ExtMeasurable M (fun x => (d x).toExtReal)
  rw [hdEq]
  exact hdiffR

/-! ### `TINT-THM-00036` (§7.3.3, `choice-use: none`): Existencia y unicidad de `μ ⊗ ν` -/

/-- Paso 1 de `TINT-THM-00036`: caso de medidas finitas (vía Dynkin `π`-`λ` + Beppo Levi). -/
private lemma product_sections_finite {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (hμ : TINT_DEF_00020_IsFinite μ) (hν : TINT_DEF_00020_IsFinite ν) :
    ∀ E ∈ (TINT_DEF_00031_productSigma M N).sets,
      TINT_DEF_00023_NNMeasurable M (fun x => ν (TINT_DEF_00031_sectionX E x)) ∧
      TINT_DEF_00023_NNMeasurable N (fun y => μ (TINT_DEF_00031_sectionY E y)) ∧
      TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX E x)) =
        TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY E y)) := by
  let P := TINT_DEF_00031_measurableRectangles M N
  let ℒ : Set (Set (X × Y)) :=
    { E | E ∈ (TINT_DEF_00031_productSigma M N).sets ∧
          TINT_DEF_00023_NNMeasurable M (fun x => ν (TINT_DEF_00031_sectionX E x)) ∧
          TINT_DEF_00023_NNMeasurable N (fun y => μ (TINT_DEF_00031_sectionY E y)) ∧
          TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX E x)) =
            TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY E y)) }
  have hP_sub : P ⊆ ℒ := by
    rintro _ ⟨A, hA, B, hB, rfl⟩
    have hφ : (fun x => ν (TINT_DEF_00031_sectionX (A ×ˢ B) x)) =
        fun x => ν B * TINT_DEF_00024_nnIndicator A x := funext fun x => by
      unfold TINT_DEF_00024_nnIndicator
      by_cases hx : x ∈ A
      · rw [if_pos hx, mul_one]
        have hEq : TINT_DEF_00031_sectionX (A ×ˢ B) x = B := by ext y; simp [TINT_DEF_00031_sectionX, hx]
        rw [hEq]
      · rw [if_neg hx, mul_zero]
        have hEq : TINT_DEF_00031_sectionX (A ×ˢ B) x = ∅ := by ext y; simp [TINT_DEF_00031_sectionX, hx]
        rw [hEq, ν.empty]
    have hψ : (fun y => μ (TINT_DEF_00031_sectionY (A ×ˢ B) y)) =
        fun y => μ A * TINT_DEF_00024_nnIndicator B y := funext fun y => by
      unfold TINT_DEF_00024_nnIndicator
      by_cases hy : y ∈ B
      · rw [if_pos hy, mul_one]
        have hEq : TINT_DEF_00031_sectionY (A ×ˢ B) y = A := by ext x; simp [TINT_DEF_00031_sectionY, hy]
        rw [hEq]
      · rw [if_neg hy, mul_zero]
        have hEq : TINT_DEF_00031_sectionY (A ×ˢ B) y = ∅ := by ext x; simp [TINT_DEF_00031_sectionY, hy]
        rw [hEq, μ.empty]
    refine ⟨rect_mem_productSigma hA hB, ?_, ?_, ?_⟩
    · rw [hφ]; exact nnMeasurable_mul (extMeasurable_const M _) (nnMeasurable_nnIndicator hA)
    · rw [hψ]; exact nnMeasurable_mul (extMeasurable_const N _) (nnMeasurable_nnIndicator hB)
    · rw [hφ, hψ, nnIntegral_const_mul_nnIndicator μ (ν B) hA,
          nnIntegral_const_mul_nnIndicator ν (μ A) hB, mul_comm]
  have hℒ_lam : TINT_DEF_00029_IsLambdaSystem ℒ := by
    refine ⟨hP_sub ⟨Set.univ, M.univ_mem, Set.univ, N.univ_mem, by simp⟩, ?_, ?_⟩
    · rintro A B ⟨hAM, hφA, hψA, hEqA⟩ ⟨hBM, hφB, hψB, hEqB⟩ hAB
      have hBA_M : B \ A ∈ (TINT_DEF_00031_productSigma M N).sets :=
        (TINT_DEF_00031_productSigma M N).sdiff_mem hBM hAM
      have hφ_add : ∀ x, ν (TINT_DEF_00031_sectionX (B \ A) x) +
          ν (TINT_DEF_00031_sectionX A x) = ν (TINT_DEF_00031_sectionX B x) := fun x => by
        have h1 := (TINT_PRO_00026_mono_and_sdiff ν
          ((TINT_PRO_00035_section_set_measurable M N hAM).1 x)
          ((TINT_PRO_00035_section_set_measurable M N hBM).1 x)
          (fun y hy => hAB hy)).1
        rw [add_comm] at h1
        exact h1.symm
      have hψ_add : ∀ y, μ (TINT_DEF_00031_sectionY (B \ A) y) +
          μ (TINT_DEF_00031_sectionY A y) = μ (TINT_DEF_00031_sectionY B y) := fun y => by
        have h1 := (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_PRO_00035_section_set_measurable M N hAM).2 y)
          ((TINT_PRO_00035_section_set_measurable M N hBM).2 y)
          (fun x hx => hAB hx)).1
        rw [add_comm] at h1
        exact h1.symm
      have hφ_fin : ∀ E ∈ (TINT_DEF_00031_productSigma M N).sets, ∀ x,
          ν (TINT_DEF_00031_sectionX E x) < posInf := fun E hE x =>
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff ν
          ((TINT_PRO_00035_section_set_measurable M N hE).1 x) N.univ_mem (Set.subset_univ _)).2.1 hν
      have hψ_fin : ∀ E ∈ (TINT_DEF_00031_productSigma M N).sets, ∀ y,
          μ (TINT_DEF_00031_sectionY E y) < posInf := fun E hE y =>
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_PRO_00035_section_set_measurable M N hE).2 y) M.univ_mem (Set.subset_univ _)).2.1 hμ
      have hφBA : TINT_DEF_00023_NNMeasurable M (fun x => ν (TINT_DEF_00031_sectionX (B \ A) x)) :=
        nnMeasurable_sub_of_finite hφA hφB (hφ_fin A hAM) (hφ_fin B hBM) hφ_add
      have hψBA : TINT_DEF_00023_NNMeasurable N (fun y => μ (TINT_DEF_00031_sectionY (B \ A) y)) :=
        nnMeasurable_sub_of_finite hψA hψB (hψ_fin A hAM) (hψ_fin B hBM) hψ_add
      have hIntB_fin : TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX B x)) < posInf := by
        have hle : TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX B x)) ≤
            TINT_DEF_00026_nnIntegral μ (fun x => ν Set.univ * TINT_DEF_00024_nnIndicator Set.univ x) :=
          (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => by
            unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_univ x), mul_one]
            exact (TINT_PRO_00026_mono_and_sdiff ν
              ((TINT_PRO_00035_section_set_measurable M N hBM).1 x) N.univ_mem (Set.subset_univ _)).2.1
        rw [nnIntegral_const_mul_nnIndicator μ (ν Set.univ) M.univ_mem] at hle
        exact lt_of_le_of_lt hle (mul_lt_posInf hν hμ)
      have hInt_add1 : TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX (B \ A) x)) +
          TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX A x)) =
          TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX B x)) := by
        rw [← (TINT_COR_00007_add_and_linear μ hφBA hφA).1]
        congr 1; exact funext hφ_add
      have hInt_add2 : TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY (B \ A) y)) +
          TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY A y)) =
          TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY B y)) := by
        rw [← (TINT_COR_00007_add_and_linear ν hψBA hψA).1]
        congr 1; exact funext hψ_add
      refine ⟨hBA_M, hφBA, hψBA, ?_⟩
      have hle_a : TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX A x)) ≤
          TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX B x)) := by
        rw [← hInt_add1]
        exact le_trans (le_of_eq (zero_add _).symm) (add_le_add' (zero_le _) (le_refl _))
      have hle_1 : TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX (B \ A) x)) ≤
          TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX B x)) := by
        rw [← hInt_add1]
        exact le_trans (le_of_eq (add_zero _).symm) (add_le_add' (le_refl _) (zero_le _))
      have hle_2 : TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY (B \ A) y)) ≤
          TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY B y)) := by
        rw [← hInt_add2]
        exact le_trans (le_of_eq (add_zero _).symm) (add_le_add' (le_refl _) (zero_le _))
      have hfin_a := lt_of_le_of_lt hle_a hIntB_fin
      have hfin_1 := lt_of_le_of_lt hle_1 hIntB_fin
      have hfin_2 := lt_of_le_of_lt hle_2 (hEqB ▸ hIntB_fin)
      obtain ⟨r1, hr1, h1⟩ := (lt_posInf_iff_exists_finite _).mp hfin_1
      obtain ⟨r2, hr2, h2⟩ := (lt_posInf_iff_exists_finite _).mp hfin_2
      obtain ⟨ra, hra, ha⟩ := (lt_posInf_iff_exists_finite _).mp hfin_a
      obtain ⟨rb, hrb, hb⟩ := (lt_posInf_iff_exists_finite _).mp hIntB_fin
      rw [h1, h2]
      have hs1 : r1 + ra = rb := by
        rw [h1, ha, hb, finite_add_finite] at hInt_add1
        exact congrArg TINT_DEF_00015_NNExtReal.toReal hInt_add1
      have hs2 : r2 + ra = rb := by
        rw [h2, ← hEqA, ← hEqB, ha, hb, finite_add_finite] at hInt_add2
        exact congrArg TINT_DEF_00015_NNExtReal.toReal hInt_add2
      exact ext_finite (by linarith)
    · intro E hE hmono
      have hU_M : (⋃ k, E k) ∈ (TINT_DEF_00031_productSigma M N).sets :=
        (TINT_DEF_00031_productSigma M N).iUnion_mem E (fun k => (hE k).1)
      have hφ_sup : (fun x => ν (TINT_DEF_00031_sectionX (⋃ k, E k) x)) =
          nnSeqSup (fun k x => ν (TINT_DEF_00031_sectionX (E k) x)) := by
        ext x
        have hEq : TINT_DEF_00031_sectionX (⋃ k, E k) x = ⋃ k, TINT_DEF_00031_sectionX (E k) x := by
          ext y; simp [TINT_DEF_00031_sectionX]
        rw [hEq, TINT_PRO_00026_continuity_from_below ν _
          (fun k => (TINT_PRO_00035_section_set_measurable M N (hE k).1).1 x)
          (fun i j hij y hy => hmono hij hy)]
        rfl
      have hψ_sup : (fun y => μ (TINT_DEF_00031_sectionY (⋃ k, E k) y)) =
          nnSeqSup (fun k y => μ (TINT_DEF_00031_sectionY (E k) y)) := by
        ext y
        have hEq : TINT_DEF_00031_sectionY (⋃ k, E k) y = ⋃ k, TINT_DEF_00031_sectionY (E k) y := by
          ext x; simp [TINT_DEF_00031_sectionY]
        rw [hEq, TINT_PRO_00026_continuity_from_below μ _
          (fun k => (TINT_PRO_00035_section_set_measurable M N (hE k).1).2 y)
          (fun i j hij x hx => hmono hij hx)]
        rfl
      have hMCT_φ := TINT_THM_00029_monotone_convergence μ
        (fun k x => ν (TINT_DEF_00031_sectionX (E k) x))
        (fun k => (hE k).2.1)
        (fun k x => (TINT_PRO_00026_mono_and_sdiff ν
          ((TINT_PRO_00035_section_set_measurable M N (hE k).1).1 x)
          ((TINT_PRO_00035_section_set_measurable M N (hE (k + 1)).1).1 x)
          (fun y hy => hmono (Nat.le_succ k) hy)).2.1)
      have hMCT_ψ := TINT_THM_00029_monotone_convergence ν
        (fun k y => μ (TINT_DEF_00031_sectionY (E k) y))
        (fun k => (hE k).2.2.1)
        (fun k y => (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_PRO_00035_section_set_measurable M N (hE k).1).2 y)
          ((TINT_PRO_00035_section_set_measurable M N (hE (k + 1)).1).2 y)
          (fun x hx => hmono (Nat.le_succ k) hx)).2.1)
      refine ⟨hU_M, hφ_sup ▸ hMCT_φ.1, hψ_sup ▸ hMCT_ψ.1, ?_⟩
      rw [hφ_sup, hψ_sup, hMCT_φ.2, hMCT_ψ.2]
      congr 1; ext v
      simp only [Set.mem_range]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k, ((hE k).2.2.2).symm⟩
      · rintro ⟨k, rfl⟩; exact ⟨k, (hE k).2.2.2⟩
  intro E hE
  have hmem := TINT_THM_00034_pi_lambda (measurableRectangles_isPiSystem M N) hℒ_lam hP_sub hE
  exact ⟨hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩

/-- Auxiliar: agotamiento creciente finito para cualquier medida `σ`-finita (sin elección). -/
lemma exists_monotone_exhaustion {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ : TINT_DEF_00020_Measure M} (hμ : TINT_DEF_00020_IsSigmaFinite μ) :
    ∃ Xseq : ℕ → Set X, (∀ k, Xseq k ∈ M.sets) ∧ Monotone Xseq ∧
      (⋃ k, Xseq k) = Set.univ ∧ ∀ k, μ (Xseq k) < posInf := by
  obtain ⟨U, hUm, hUcov, hUfin⟩ := hμ
  let Xseq : ℕ → Set X := fun k => ⋃ j < k + 1, U j
  have hXm : ∀ k, Xseq k ∈ M.sets := fun k => by
    have hEq : Xseq k = ⋃ j ∈ Finset.range (k + 1), U j := by ext x; simp [Xseq]
    rw [hEq]
    exact M.biUnion_finset_mem (Finset.range (k + 1)) U fun j _ => hUm j
  have hXmono : Monotone Xseq := fun m n hmn x hx => by
    obtain ⟨j, hjm, hxj⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨j, lt_of_lt_of_le hjm (Nat.add_le_add_right hmn 1), hxj⟩
  have hXcov : (⋃ k, Xseq k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Xseq]
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hUcov.symm ▸ Set.mem_univ x)
    exact ⟨j, j, Nat.lt_succ_self j, hxj⟩
  have hXfin : ∀ k, μ (Xseq k) < posInf := by
    intro k
    induction k with
    | zero =>
      have hEq : Xseq 0 = U 0 := by ext x; simp [Xseq]
      rw [hEq]; exact hUfin 0
    | succ k ih =>
      have hEq : Xseq (k + 1) = Xseq k ∪ U (k + 1) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union, Xseq]
        constructor
        · rintro ⟨j, hj, hxj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inl ⟨j, hlt, hxj⟩
          · exact Or.inr hxj
        · rintro (⟨j, hlt, hxj⟩ | hxk)
          · exact ⟨j, Nat.lt_succ_of_lt hlt, hxj⟩
          · exact ⟨k + 1, Nat.lt_succ_self (k + 1), hxk⟩
      rw [hEq]
      have hUeq : Xseq k ∪ U (k + 1) = Xseq k ∪ (U (k + 1) \ Xseq k) := by ext x; simp
      have hle : μ (Xseq k ∪ U (k + 1)) ≤ μ (Xseq k) + μ (U (k + 1)) := by
        rw [hUeq, TINT_PRO_00026_union_disjoint μ (hXm k) (M.sdiff_mem (hUm (k + 1)) (hXm k))
          (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1)]
        exact add_le_add' (le_refl _)
          (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem (hUm (k + 1)) (hXm k)) (hUm (k + 1))
            Set.sdiff_subset).2.1
      exact lt_of_le_of_lt hle (add_lt_posInf ih (hUfin (k + 1)))
  exact ⟨Xseq, hXm, hXmono, hXcov, hXfin⟩

/-- `TINT-THM-00036` (Parte 1, `choice-use: none`): Para dos espacios de medida `σ`-finitos
y todo `E ∈ ℳ ⊗ 𝒩`, `x ↦ ν(E_x)` es `ℳ`-medible, `y ↦ μ(E^y)` es `𝒩`-medible, y
`∫_X ν(E_x) dμ(x) = ∫_Y μ(E^y) dν(y)`. -/
theorem TINT_THM_00036_section_measures_and_iterated {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν)
    {E : Set (X × Y)} (hE : E ∈ (TINT_DEF_00031_productSigma M N).sets) :
    TINT_DEF_00023_NNMeasurable M (fun x => ν (TINT_DEF_00031_sectionX E x)) ∧
    TINT_DEF_00023_NNMeasurable N (fun y => μ (TINT_DEF_00031_sectionY E y)) ∧
    TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX E x)) =
      TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY E y)) := by
  obtain ⟨Xk, hXkm, hXkmono, hXkcov, hXkfin⟩ := exists_monotone_exhaustion hμ
  obtain ⟨Yk, hYkm, hYkmono, hYkcov, hYkfin⟩ := exists_monotone_exhaustion hν
  let μk : ℕ → TINT_DEF_00020_Measure M := fun k => restrictedMeasure μ (hXkm k)
  let νk : ℕ → TINT_DEF_00020_Measure N := fun k => restrictedMeasure ν (hYkm k)
  have hstep : ∀ k,
      TINT_DEF_00023_NNMeasurable M (fun x => ν (TINT_DEF_00031_sectionX E x ∩ Yk k)) ∧
      TINT_DEF_00023_NNMeasurable N (fun y => μ (TINT_DEF_00031_sectionY E y ∩ Xk k)) ∧
      TINT_DEF_00026_nnIntegral μ
          (fun x => ν (TINT_DEF_00031_sectionX E x ∩ Yk k) * TINT_DEF_00024_nnIndicator (Xk k) x) =
        TINT_DEF_00026_nnIntegral ν
          (fun y => μ (TINT_DEF_00031_sectionY E y ∩ Xk k) * TINT_DEF_00024_nnIndicator (Yk k) y) := by
    intro k
    have hμk_fin : TINT_DEF_00020_IsFinite (μk k) := by
      show μ (Set.univ ∩ Xk k) < posInf; simpa using hXkfin k
    have hνk_fin : TINT_DEF_00020_IsFinite (νk k) := by
      show ν (Set.univ ∩ Yk k) < posInf; simpa using hYkfin k
    have hfin := product_sections_finite (μk k) (νk k) hμk_fin hνk_fin E hE
    have h1 : TINT_DEF_00023_NNMeasurable M (fun x => ν (TINT_DEF_00031_sectionX E x ∩ Yk k)) := hfin.1
    have h2 : TINT_DEF_00023_NNMeasurable N (fun y => μ (TINT_DEF_00031_sectionY E y ∩ Xk k)) := hfin.2.1
    refine ⟨h1, h2, ?_⟩
    rw [← nnIntegral_restrictedMeasure μ (hXkm k) h1,
        ← nnIntegral_restrictedMeasure ν (hYkm k) h2]
    exact hfin.2.2
  have hφ_eq : (fun x => ν (TINT_DEF_00031_sectionX E x)) =
      nnSeqSup (fun k x => ν (TINT_DEF_00031_sectionX E x ∩ Yk k)) := by
    ext x
    have hU : TINT_DEF_00031_sectionX E x = ⋃ k, (TINT_DEF_00031_sectionX E x ∩ Yk k) := by
      rw [← Set.inter_iUnion, hYkcov, Set.inter_univ]
    conv_lhs => rw [hU]
    rw [TINT_PRO_00026_continuity_from_below ν _
      (fun k => N.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).1 x) (hYkm k))
      (fun i j hij => Set.inter_subset_inter_right _ (hYkmono hij))]
    rfl
  have hψ_eq : (fun y => μ (TINT_DEF_00031_sectionY E y)) =
      nnSeqSup (fun k y => μ (TINT_DEF_00031_sectionY E y ∩ Xk k)) := by
    ext y
    have hU : TINT_DEF_00031_sectionY E y = ⋃ k, (TINT_DEF_00031_sectionY E y ∩ Xk k) := by
      rw [← Set.inter_iUnion, hXkcov, Set.inter_univ]
    conv_lhs => rw [hU]
    rw [TINT_PRO_00026_continuity_from_below μ _
      (fun k => M.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).2 y) (hXkm k))
      (fun i j hij => Set.inter_subset_inter_right _ (hXkmono hij))]
    rfl
  have hφ_meas : TINT_DEF_00023_NNMeasurable M (fun x => ν (TINT_DEF_00031_sectionX E x)) := by
    rw [hφ_eq]; exact nnMeasurable_nnSeqSup _ (fun k => (hstep k).1)
  have hψ_meas : TINT_DEF_00023_NNMeasurable N (fun y => μ (TINT_DEF_00031_sectionY E y)) := by
    rw [hψ_eq]; exact nnMeasurable_nnSeqSup _ (fun k => (hstep k).2.1)
  -- `ν(E_x ∩ Y_k) · 1_{X_k}(x) ↑ ν(E_x)`
  have hφ_ind_sup : nnSeqSup (fun k x =>
      ν (TINT_DEF_00031_sectionX E x ∩ Yk k) * TINT_DEF_00024_nnIndicator (Xk k) x) =
      fun x => ν (TINT_DEF_00031_sectionX E x) := by
    ext x
    have hxU : x ∈ ⋃ k, Xk k := hXkcov.symm ▸ Set.mem_univ x
    obtain ⟨k₀, hxk₀⟩ := Set.mem_iUnion.mp hxU
    refine le_antisymm ?_ ?_
    · refine nnSup_le ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      unfold TINT_DEF_00024_nnIndicator
      by_cases hx : x ∈ Xk k
      · rw [if_pos hx, mul_one]
        exact (TINT_PRO_00026_mono_and_sdiff ν
          (N.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).1 x) (hYkm k))
          ((TINT_PRO_00035_section_set_measurable M N hE).1 x) Set.inter_subset_left).2.1
      · rw [if_neg hx, mul_zero]; exact zero_le _
    · rw [congrFun hφ_eq x]
      refine nnSup_le ?_
      rintro _ ⟨k, rfl⟩
      let m := max k k₀
      have hxm : x ∈ Xk m := hXkmono (le_max_right k k₀) hxk₀
      have hle : ν (TINT_DEF_00031_sectionX E x ∩ Yk k) ≤
          ν (TINT_DEF_00031_sectionX E x ∩ Yk m) * TINT_DEF_00024_nnIndicator (Xk m) x := by
        unfold TINT_DEF_00024_nnIndicator; rw [if_pos hxm, mul_one]
        exact (TINT_PRO_00026_mono_and_sdiff ν
          (N.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).1 x) (hYkm k))
          (N.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).1 x) (hYkm m))
          (Set.inter_subset_inter_right _ (hYkmono (le_max_left k k₀)))).2.1
      exact le_trans hle (le_nnSup ⟨m, rfl⟩)
  have hψ_ind_sup : nnSeqSup (fun k y =>
      μ (TINT_DEF_00031_sectionY E y ∩ Xk k) * TINT_DEF_00024_nnIndicator (Yk k) y) =
      fun y => μ (TINT_DEF_00031_sectionY E y) := by
    ext y
    have hyU : y ∈ ⋃ k, Yk k := hYkcov.symm ▸ Set.mem_univ y
    obtain ⟨k₀, hyk₀⟩ := Set.mem_iUnion.mp hyU
    refine le_antisymm ?_ ?_
    · refine nnSup_le ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      unfold TINT_DEF_00024_nnIndicator
      by_cases hy : y ∈ Yk k
      · rw [if_pos hy, mul_one]
        exact (TINT_PRO_00026_mono_and_sdiff μ
          (M.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).2 y) (hXkm k))
          ((TINT_PRO_00035_section_set_measurable M N hE).2 y) Set.inter_subset_left).2.1
      · rw [if_neg hy, mul_zero]; exact zero_le _
    · rw [congrFun hψ_eq y]
      refine nnSup_le ?_
      rintro _ ⟨k, rfl⟩
      let m := max k k₀
      have hym : y ∈ Yk m := hYkmono (le_max_right k k₀) hyk₀
      have hle : μ (TINT_DEF_00031_sectionY E y ∩ Xk k) ≤
          μ (TINT_DEF_00031_sectionY E y ∩ Xk m) * TINT_DEF_00024_nnIndicator (Yk m) y := by
        unfold TINT_DEF_00024_nnIndicator; rw [if_pos hym, mul_one]
        exact (TINT_PRO_00026_mono_and_sdiff μ
          (M.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).2 y) (hXkm k))
          (M.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).2 y) (hXkm m))
          (Set.inter_subset_inter_right _ (hXkmono (le_max_left k k₀)))).2.1
      exact le_trans hle (le_nnSup ⟨m, rfl⟩)
  have hMCT1 := (TINT_THM_00029_monotone_convergence μ
    (fun k x => ν (TINT_DEF_00031_sectionX E x ∩ Yk k) * TINT_DEF_00024_nnIndicator (Xk k) x)
    (fun k => nnMeasurable_mul (hstep k).1 (nnMeasurable_nnIndicator (hXkm k)))
    (fun k x => mul_le_mul'
      (TINT_PRO_00026_mono_and_sdiff ν
        (N.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).1 x) (hYkm k))
        (N.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).1 x) (hYkm (k + 1)))
        (Set.inter_subset_inter_right _ (hYkmono (Nat.le_succ k)))).2.1
      (by
        unfold TINT_DEF_00024_nnIndicator
        by_cases hx : x ∈ Xk k
        · rw [if_pos hx, if_pos (hXkmono (Nat.le_succ k) hx)]
        · rw [if_neg hx]; exact zero_le _))).2
  have hMCT2 := (TINT_THM_00029_monotone_convergence ν
    (fun k y => μ (TINT_DEF_00031_sectionY E y ∩ Xk k) * TINT_DEF_00024_nnIndicator (Yk k) y)
    (fun k => nnMeasurable_mul (hstep k).2.1 (nnMeasurable_nnIndicator (hYkm k)))
    (fun k y => mul_le_mul'
      (TINT_PRO_00026_mono_and_sdiff μ
        (M.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).2 y) (hXkm k))
        (M.inter_mem ((TINT_PRO_00035_section_set_measurable M N hE).2 y) (hXkm (k + 1)))
        (Set.inter_subset_inter_right _ (hXkmono (Nat.le_succ k)))).2.1
      (by
        unfold TINT_DEF_00024_nnIndicator
        by_cases hy : y ∈ Yk k
        · rw [if_pos hy, if_pos (hYkmono (Nat.le_succ k) hy)]
        · rw [if_neg hy]; exact zero_le _))).2
  rw [hφ_ind_sup] at hMCT1
  rw [hψ_ind_sup] at hMCT2
  refine ⟨hφ_meas, hψ_meas, ?_⟩
  rw [hMCT1, hMCT2]
  congr 1; ext v
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, ((hstep k).2.2).symm⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, (hstep k).2.2⟩

/-- `TINT-THM-00036` (Parte 2a, `choice-use: none`): Medida producto `μ ⊗ ν` sobre
`(X × Y, ℳ ⊗ 𝒩)`. -/
noncomputable def TINT_THM_00036_productMeasure {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν) :
    TINT_DEF_00020_Measure (TINT_DEF_00031_productSigma M N) where
  toFun E := TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX E x))
  empty := by
    have hEq : (fun x : X => ν (TINT_DEF_00031_sectionX (∅ : Set (X × Y)) x)) = fun _ => 0 :=
      funext fun _ => ν.empty
    rw [hEq]
    exact (TINT_PRO_00032_zero_and_finite_ae μ
      (show TINT_DEF_00023_NNMeasurable M (fun _ => 0) from extMeasurable_const M (.finite 0))).1.mpr
      (ae_of_all μ fun _ => rfl)
  iUnion_disjoint E hE hdisj := by
    have hsec : (fun x => ν (TINT_DEF_00031_sectionX (⋃ k, E k) x)) =
        fun x => TINT_DEF_00016_extSeries (fun k => ν (TINT_DEF_00031_sectionX (E k) x)) := by
      ext x
      have hU : TINT_DEF_00031_sectionX (⋃ k, E k) x = ⋃ k, TINT_DEF_00031_sectionX (E k) x := by
        ext y; simp [TINT_DEF_00031_sectionX]
      rw [hU]
      exact ν.iUnion_disjoint (fun k => TINT_DEF_00031_sectionX (E k) x)
        (fun k => (TINT_PRO_00035_section_set_measurable M N (hE k)).1 x)
        (fun i j hij => Set.disjoint_left.mpr fun y hyi hyj =>
          Set.disjoint_left.mp (hdisj hij) hyi hyj)
    rw [hsec]
    exact (TINT_COR_00007_beppo_levi_series μ
      (fun k x => ν (TINT_DEF_00031_sectionX (E k) x))
      (fun k => (TINT_THM_00036_section_measures_and_iterated μ ν hμ hν (hE k)).1)).2

/-- `TINT-THM-00036` (Parte 2b, `choice-use: none`): Fórmula en rectángulos, igualdad con la
integral en el orden inverso, `σ`-finitud y unicidad de `μ ⊗ ν`. -/
theorem TINT_THM_00036_productMeasure_spec {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν) :
    (∀ E ∈ (TINT_DEF_00031_productSigma M N).sets,
      TINT_THM_00036_productMeasure μ ν hμ hν E =
        TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY E y))) ∧
    (∀ A ∈ M.sets, ∀ B ∈ N.sets,
      TINT_THM_00036_productMeasure μ ν hμ hν (A ×ˢ B) = μ A * ν B) ∧
    TINT_DEF_00020_IsSigmaFinite (TINT_THM_00036_productMeasure μ ν hμ hν) ∧
    (∀ ρ : TINT_DEF_00020_Measure (TINT_DEF_00031_productSigma M N),
      (∀ A ∈ M.sets, ∀ B ∈ N.sets, ρ (A ×ˢ B) = μ A * ν B) →
      ∀ E ∈ (TINT_DEF_00031_productSigma M N).sets,
        ρ E = TINT_THM_00036_productMeasure μ ν hμ hν E) := by
  have hrev : ∀ E ∈ (TINT_DEF_00031_productSigma M N).sets,
      TINT_THM_00036_productMeasure μ ν hμ hν E =
        TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY E y)) :=
    fun E hE => (TINT_THM_00036_section_measures_and_iterated μ ν hμ hν hE).2.2
  have hrect : ∀ A ∈ M.sets, ∀ B ∈ N.sets,
      TINT_THM_00036_productMeasure μ ν hμ hν (A ×ˢ B) = μ A * ν B := by
    intro A hA B hB
    change TINT_DEF_00026_nnIntegral μ (fun x => ν (TINT_DEF_00031_sectionX (A ×ˢ B) x)) = μ A * ν B
    have hφ : (fun x => ν (TINT_DEF_00031_sectionX (A ×ˢ B) x)) =
        fun x => ν B * TINT_DEF_00024_nnIndicator A x := funext fun x => by
      unfold TINT_DEF_00024_nnIndicator
      by_cases hx : x ∈ A
      · rw [if_pos hx, mul_one]
        have hEq : TINT_DEF_00031_sectionX (A ×ˢ B) x = B := by ext y; simp [TINT_DEF_00031_sectionX, hx]
        rw [hEq]
      · rw [if_neg hx, mul_zero]
        have hEq : TINT_DEF_00031_sectionX (A ×ˢ B) x = ∅ := by ext y; simp [TINT_DEF_00031_sectionX, hx]
        rw [hEq, ν.empty]
    rw [hφ, nnIntegral_const_mul_nnIndicator μ (ν B) hA, mul_comm]
  obtain ⟨Xk, hXkm, hXkmono, hXkcov, hXkfin⟩ := exists_monotone_exhaustion hμ
  obtain ⟨Yk, hYkm, hYkmono, hYkcov, hYkfin⟩ := exists_monotone_exhaustion hν
  let Rk : ℕ → Set (X × Y) := fun k => Xk k ×ˢ Yk k
  have hRk_rect : ∀ k, Rk k ∈ TINT_DEF_00031_measurableRectangles M N := fun k =>
    ⟨Xk k, hXkm k, Yk k, hYkm k, rfl⟩
  have hRk_mono : Monotone Rk := fun i j hij =>
    Set.prod_mono (hXkmono hij) (hYkmono hij)
  have hRk_cov : (⋃ k, Rk k) = Set.univ := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Rk, Set.mem_prod]
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hXkcov.symm ▸ Set.mem_univ x)
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp (hYkcov.symm ▸ Set.mem_univ y)
    exact ⟨max i j, hXkmono (le_max_left i j) hxi, hYkmono (le_max_right i j) hyj⟩
  have hRk_fin : ∀ k, TINT_THM_00036_productMeasure μ ν hμ hν (Rk k) < posInf := fun k => by
    rw [hrect (Xk k) (hXkm k) (Yk k) (hYkm k)]
    exact mul_lt_posInf (hXkfin k) (hYkfin k)
  have hsf : TINT_DEF_00020_IsSigmaFinite (TINT_THM_00036_productMeasure μ ν hμ hν) :=
    ⟨Rk, fun k => rect_mem_productSigma (hXkm k) (hYkm k), hRk_cov, hRk_fin⟩
  refine ⟨hrev, hrect, hsf, ?_⟩
  intro ρ hρ E hE
  have hagree : ∀ R ∈ TINT_DEF_00031_measurableRectangles M N,
      TINT_THM_00036_productMeasure μ ν hμ hν R = ρ R := by
    rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [hrect A hA B hB, hρ A hA B hB]
  exact (TINT_COR_00010_uniqueness_pi_system (measurableRectangles_isPiSystem M N)
    (TINT_THM_00036_productMeasure μ ν hμ hν) ρ hagree Rk hRk_rect hRk_mono hRk_cov hRk_fin E hE).symm

/-! ### `TINT-PRO-00036` (§7.3.4, `choice-use: AC_omega`): Productos euclidianos y completación -/

/-- Equivalencia canónica `ℝ^{n₁} × ℝ^{n₂} ≃ ℝ^{n₁ + n₂}`. -/
def TINT_PRO_00036_prodEquiv (n₁ n₂ : ℕ) :
    (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ≃ (Fin (n₁ + n₂) → ℝ) where
  toFun p i :=
    if h : i.val < n₁ then p.1 ⟨i.val, h⟩
    else p.2 ⟨i.val - n₁, by omega⟩
  invFun z :=
    (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨n₁ + j.val, by omega⟩)
  left_inv := fun ⟨x, y⟩ => by
    ext i
    · dsimp only; rw [dif_pos i.isLt]
    · dsimp only
      have hnot : ¬ (n₁ + i.val < n₁) := by omega
      rw [dif_neg hnot]
      congr 1; ext; dsimp; omega
  right_inv z := by
    ext i
    dsimp only
    by_cases h : i.val < n₁
    · rw [dif_pos h]
    · rw [dif_neg h]
      congr 1; ext; dsimp; omega

/-- Medida de Lebesgue restringida a los borelianos `λ_n|_{ℬ(ℝⁿ)}`. -/
noncomputable def TINT_PRO_00036_borelLebesgueMeasure (n : ℕ) :
    TINT_DEF_00020_Measure (TINT_DEF_00019_borelSigma n) where
  toFun E := TINT_DEF_00022_lebesgueMeasure n E
  empty := (TINT_DEF_00022_lebesgueMeasure n).empty
  iUnion_disjoint f hf hdisj :=
    (TINT_DEF_00022_lebesgueMeasure n).iUnion_disjoint f
      (fun k => TINT_THM_00025_borel_subset_lebesgue n (hf k)) hdisj

/-- `λ_n|_{ℬ(ℝⁿ)}` es `σ`-finita. -/
lemma borelLebesgueMeasure_isSigmaFinite (n : ℕ) :
    TINT_DEF_00020_IsSigmaFinite (TINT_PRO_00036_borelLebesgueMeasure n) := by
  let Q : ℕ → Set (Fin n → ℝ) := fun k =>
    TINT_DEF_00018_openBox (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1)
  refine ⟨Q, fun k => TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _), ?_, fun k => ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q, TINT_DEF_00018_openBox, Set.mem_setOf_eq]
    by_cases hn : n = 0
    · subst hn; exact ⟨0, fun i => Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let M := Finset.univ.sup' hne (fun i : Fin n => |x i|)
      obtain ⟨k, hk⟩ := exists_nat_gt M
      refine ⟨k, fun i => ?_⟩
      have hi : |x i| ≤ M := Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)
      exact abs_lt.mp (by linarith)
  · change TINT_PRO_00027_lebesgueOuter n (Q k) < posInf
    rw [TINT_THM_00025_box_vol.2.1 _ _ (fun _ => by linarith)]
    exact finite_lt_posInf _ _

/-- Imagen de un producto de abiertos en `ℝ^{n₁} × ℝ^{n₂}` es abierta en `ℝ^{n₁ + n₂}`. -/
lemma isOpenN_prodEquiv_image {n₁ n₂ : ℕ} {U : Set (Fin n₁ → ℝ)} {V : Set (Fin n₂ → ℝ)}
    (hU : TINT_DEF_00018_IsOpenN U) (hV : TINT_DEF_00018_IsOpenN V) :
    TINT_DEF_00018_IsOpenN (TINT_PRO_00036_prodEquiv n₁ n₂ '' (U ×ˢ V)) := by
  rintro z ⟨⟨x, y⟩, ⟨hxU, hyV⟩, rfl⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := hU x hxU
  obtain ⟨r₂, hr₂, hball₂⟩ := hV y hyV
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw => ?_⟩
  refine ⟨(TINT_PRO_00036_prodEquiv n₁ n₂).symm w, ⟨?_, ?_⟩, (TINT_PRO_00036_prodEquiv n₁ n₂).apply_symm_apply w⟩
  · refine hball₁ fun i => ?_
    have hwi := hw ⟨i.val, by omega⟩
    have heq : TINT_PRO_00036_prodEquiv n₁ n₂ (x, y) ⟨i.val, by omega⟩ = x i := by
      dsimp [TINT_PRO_00036_prodEquiv]; rw [dif_pos i.isLt]
    rw [heq] at hwi
    exact lt_of_lt_of_le hwi (min_le_left r₁ r₂)
  · refine hball₂ fun j => ?_
    have hwj := hw ⟨n₁ + j.val, by omega⟩
    have heq : TINT_PRO_00036_prodEquiv n₁ n₂ (x, y) ⟨n₁ + j.val, by omega⟩ = y j := by
      dsimp [TINT_PRO_00036_prodEquiv]
      have hnot : ¬ (n₁ + j.val < n₁) := by omega
      rw [dif_neg hnot]; congr 1; ext; dsimp; omega
    rw [heq] at hwj
    exact lt_of_lt_of_le hwj (min_le_right r₁ r₂)

/-- Preimagen por `prodEquiv` de una caja abierta en `ℝ^{n₁+n₂}` es el producto de cajas abiertas. -/
lemma prodEquiv_preimage_openBox {n₁ n₂ : ℕ} (a b : Fin (n₁ + n₂) → ℝ) :
    TINT_PRO_00036_prodEquiv n₁ n₂ ⁻¹' TINT_DEF_00018_openBox a b =
      TINT_DEF_00018_openBox (fun i : Fin n₁ => a ⟨i.val, by omega⟩)
        (fun i : Fin n₁ => b ⟨i.val, by omega⟩) ×ˢ
      TINT_DEF_00018_openBox (fun j : Fin n₂ => a ⟨n₁ + j.val, by omega⟩)
        (fun j : Fin n₂ => b ⟨n₁ + j.val, by omega⟩) := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Set.mem_prod, TINT_DEF_00018_openBox, Set.mem_setOf_eq,
    TINT_PRO_00036_prodEquiv, Equiv.coe_fn_mk]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hi := h ⟨i.val, by omega⟩
      rwa [dif_pos i.isLt] at hi
    · have hj := h ⟨n₁ + j.val, by omega⟩
      have hnot : ¬ (n₁ + j.val < n₁) := by omega
      rw [dif_neg hnot] at hj
      have hidx : (⟨n₁ + j.val - n₁, by omega⟩ : Fin n₂) = j := by ext; dsimp; omega
      rwa [hidx] at hj
  · rintro ⟨hx, hy⟩ i
    by_cases hi : i.val < n₁
    · rw [dif_pos hi]; exact hx ⟨i.val, hi⟩
    · rw [dif_neg hi]
      have hj := hy ⟨i.val - n₁, by omega⟩
      have hidx : (⟨n₁ + (i.val - n₁), by omega⟩ : Fin (n₁ + n₂)) = i := by ext; dsimp; omega
      rwa [hidx] at hj

/-- `TINT-PRO-00036` (Parte 1, en ZF sin elección): `ℬ(ℝ^{n₁}) ⊗ ℬ(ℝ^{n₂}) = ℬ(ℝ^{n₁ + n₂})`
vía la identificación canónica `prodEquiv n₁ n₂`. -/
theorem TINT_PRO_00036_borel_product (n₁ n₂ : ℕ) (E : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) :
    E ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
          (TINT_DEF_00019_borelSigma n₂)).sets ↔
      TINT_PRO_00036_prodEquiv n₁ n₂ '' E ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets := by
  let e := TINT_PRO_00036_prodEquiv n₁ n₂
  constructor
  · intro hE
    -- `σ`-álgebra en el producto cuyos conjuntos tienen imagen boreliana en `ℝ^{n₁+n₂}`
    let Mimg : TINT_DEF_00017_SigmaAlgebra ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) := {
      sets := { S | e '' S ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets }
      univ_mem := by
        show e '' Set.univ ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets
        have hEq : e '' Set.univ = Set.univ := Set.image_univ_of_surjective e.surjective
        rw [hEq]; exact (TINT_DEF_00019_borelSigma (n₁ + n₂)).univ_mem
      compl_mem := fun {S} hS => by
        show e '' Sᶜ ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets
        rw [Set.image_compl_eq e.bijective]
        exact (TINT_DEF_00019_borelSigma (n₁ + n₂)).compl_mem hS
      iUnion_mem := fun f hf => by
        show e '' (⋃ k, f k) ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets
        rw [Set.image_iUnion]
        exact (TINT_DEF_00019_borelSigma (n₁ + n₂)).iUnion_mem _ hf
    }
    -- Paso 1: para cada abierto `V ⊆ ℝ^{n₂}` y todo boreliano `A ∈ ℬ(ℝ^{n₁})`, `e '' (A × V) ∈ ℬ`
    have hA_openV : ∀ V : Set (Fin n₂ → ℝ), TINT_DEF_00018_IsOpenN V →
        ∀ A ∈ (TINT_DEF_00019_borelSigma n₁).sets,
          e '' (A ×ˢ V) ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets := by
      intro V hV A hA
      let MV : TINT_DEF_00017_SigmaAlgebra (Fin n₁ → ℝ) := {
        sets := { S | e '' (S ×ˢ V) ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets }
        univ_mem := TINT_DEF_00019_open_mem_borel (isOpenN_prodEquiv_image (isOpenN_univ n₁) hV)
        compl_mem := fun {S} hS => by
          show e '' (Sᶜ ×ˢ V) ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets
          have hEq : e '' (Sᶜ ×ˢ V) = e '' (Set.univ ×ˢ V) \ e '' (S ×ˢ V) := by
            ext z
            simp only [Set.mem_image, Set.mem_sdiff, Set.mem_prod, Set.mem_compl_iff,
              Set.mem_univ, true_and]
            constructor
            · rintro ⟨⟨x, y⟩, ⟨hxS, hyV⟩, rfl⟩
              refine ⟨⟨(x, y), hyV, rfl⟩, ?_⟩
              rintro ⟨⟨x', y'⟩, ⟨hx'S, _⟩, heq⟩
              have hp := e.injective heq
              cases hp; exact hxS hx'S
            · rintro ⟨⟨⟨x, y⟩, hyV, rfl⟩, hnot⟩
              refine ⟨(x, y), ⟨?_, hyV⟩, rfl⟩
              intro hxS; exact hnot ⟨(x, y), ⟨hxS, hyV⟩, rfl⟩
          rw [hEq]
          exact (TINT_DEF_00019_borelSigma (n₁ + n₂)).sdiff_mem
            (TINT_DEF_00019_open_mem_borel (isOpenN_prodEquiv_image (isOpenN_univ n₁) hV)) hS
        iUnion_mem := fun f hf => by
          show e '' ((⋃ k, f k) ×ˢ V) ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets
          have hEq : e '' ((⋃ k, f k) ×ˢ V) = ⋃ k, e '' (f k ×ˢ V) := by
            ext z; simp [Set.mem_iUnion]
          rw [hEq]
          exact (TINT_DEF_00019_borelSigma (n₁ + n₂)).iUnion_mem _ hf
      }
      exact hA MV (fun U hU => TINT_DEF_00019_open_mem_borel (isOpenN_prodEquiv_image hU hV))
    -- Paso 2: para todo `A ∈ ℬ(ℝ^{n₁})` y `B ∈ ℬ(ℝ^{n₂})`, `e '' (A × B) ∈ ℬ`
    have hAB : ∀ A ∈ (TINT_DEF_00019_borelSigma n₁).sets,
        ∀ B ∈ (TINT_DEF_00019_borelSigma n₂).sets,
          e '' (A ×ˢ B) ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets := by
      intro A hA B hB
      let MA : TINT_DEF_00017_SigmaAlgebra (Fin n₂ → ℝ) := {
        sets := { T | e '' (A ×ˢ T) ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets }
        univ_mem := hA_openV Set.univ (isOpenN_univ n₂) A hA
        compl_mem := fun {T} hT => by
          show e '' (A ×ˢ Tᶜ) ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets
          have hEq : e '' (A ×ˢ Tᶜ) = e '' (A ×ˢ Set.univ) \ e '' (A ×ˢ T) := by
            ext z
            simp only [Set.mem_image, Set.mem_sdiff, Set.mem_prod, Set.mem_compl_iff,
              Set.mem_univ, and_true]
            constructor
            · rintro ⟨⟨x, y⟩, ⟨hxA, hyT⟩, rfl⟩
              refine ⟨⟨(x, y), hxA, rfl⟩, ?_⟩
              rintro ⟨⟨x', y'⟩, ⟨_, hy'T⟩, heq⟩
              have hp := e.injective heq
              cases hp; exact hyT hy'T
            · rintro ⟨⟨⟨x, y⟩, hxA, rfl⟩, hnot⟩
              refine ⟨(x, y), ⟨hxA, ?_⟩, rfl⟩
              intro hyT; exact hnot ⟨(x, y), ⟨hxA, hyT⟩, rfl⟩
          rw [hEq]
          exact (TINT_DEF_00019_borelSigma (n₁ + n₂)).sdiff_mem
            (hA_openV Set.univ (isOpenN_univ n₂) A hA) hT
        iUnion_mem := fun f hf => by
          show e '' (A ×ˢ ⋃ k, f k) ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets
          have hEq : e '' (A ×ˢ ⋃ k, f k) = ⋃ k, e '' (A ×ˢ f k) := by
            ext z; simp [Set.mem_iUnion]
          rw [hEq]
          exact (TINT_DEF_00019_borelSigma (n₁ + n₂)).iUnion_mem _ hf
      }
      exact hB MA (fun V hV => hA_openV V hV A hA)
    exact hE Mimg (by rintro _ ⟨A, hA, B, hB, rfl⟩; exact hAB A hA B hB)
  · intro hImg
    -- Pullback de la `σ`-álgebra producto a `ℝ^{n₁+n₂}` contiene todas las cajas abiertas
    let Mpull : TINT_DEF_00017_SigmaAlgebra (Fin (n₁ + n₂) → ℝ) := {
      sets := { F | e ⁻¹' F ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
                      (TINT_DEF_00019_borelSigma n₂)).sets }
      univ_mem := by simpa using (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
                    (TINT_DEF_00019_borelSigma n₂)).univ_mem
      compl_mem := fun {F} hF =>
        (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
          (TINT_DEF_00019_borelSigma n₂)).compl_mem hF
      iUnion_mem := fun f hf => by
        show e ⁻¹' (⋃ k, f k) ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
          (TINT_DEF_00019_borelSigma n₂)).sets
        rw [Set.preimage_iUnion]
        exact (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
          (TINT_DEF_00019_borelSigma n₂)).iUnion_mem _ hf
    }
    have hgen := (TINT_PRO_00025_borel_generators_Rn (n₁ + n₂)).2.1
    have hImg' : e '' E ∈ (TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_openBoxes (n₁ + n₂))).sets := by
      rwa [hgen]
    have hmem : e ⁻¹' (e '' E) ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
        (TINT_DEF_00019_borelSigma n₂)).sets :=
      hImg' Mpull (by
        rintro _ ⟨a, b, _, rfl⟩
        show e ⁻¹' TINT_DEF_00018_openBox a b ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
          (TINT_DEF_00019_borelSigma n₂)).sets
        rw [prodEquiv_preimage_openBox]
        exact rect_mem_productSigma
          (TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _))
          (TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _)))
    rwa [Set.preimage_image_eq E e.injective] at hmem

/-- `TINT-PRO-00036` (Parte 2b, `choice-use: AC_omega`): Para todo `n`, `(ℝⁿ, ℒ(ℝⁿ), λ_n)` es
exactamente la completación de `(ℝⁿ, ℬ(ℝⁿ), λ_n|_{ℬ(ℝⁿ)})`. -/
theorem TINT_PRO_00036_lebesgue_eq_borel_completion (n : ℕ) :
    TINT_DEF_00022_lebesgueSigma n =
      TINT_PRO_00034_completedSigma (TINT_PRO_00036_borelLebesgueMeasure n) ∧
    ∀ A ∈ (TINT_DEF_00022_lebesgueSigma n).sets,
      TINT_DEF_00022_lebesgueMeasure n A =
        TINT_PRO_00034_completedMeasure (TINT_PRO_00036_borelLebesgueMeasure n) A := by
  refine (TINT_PRO_00034_completion_properties (TINT_PRO_00036_borelLebesgueMeasure n)).2.2.2.2.2
    (TINT_DEF_00022_lebesgueSigma n) (TINT_DEF_00022_lebesgueMeasure n)
    (TINT_THM_00025_complete_and_sigmaFinite n).1
    (TINT_THM_00025_borel_subset_lebesgue n)
    (fun _ _ => rfl) ?_
  intro A hA
  obtain ⟨G, hG, hAG, hGA0⟩ := (TINT_THM_00026_regularity_characterization A).2.1.mp hA
  obtain ⟨F, hF, hFA, hAF0⟩ := (TINT_THM_00026_regularity_characterization A).2.2.2.mp hA
  have hFM : F ∈ (TINT_DEF_00019_borelSigma n).sets := by
    obtain ⟨C, hC, rfl⟩ := hF
    exact (TINT_DEF_00019_borelSigma n).iUnion_mem C fun k => TINT_DEF_00019_closed_mem_borel (hC k)
  have hGM : G ∈ (TINT_DEF_00019_borelSigma n).sets := by
    obtain ⟨U, hU, rfl⟩ := hG
    exact (TINT_DEF_00019_borelSigma n).iInter_mem U fun k => TINT_DEF_00019_open_mem_borel (hU k)
  refine ⟨F, G, hFM, hGM, hFA, hAG, ?_⟩
  show TINT_PRO_00027_lebesgueOuter n (G \ F) = 0
  have hsub : G \ F ⊆ (G \ A) ∪ (A \ F) := by
    rintro x ⟨hxG, hxF⟩
    by_cases hxA : x ∈ A
    · exact Or.inr ⟨hxA, hxF⟩
    · exact Or.inl ⟨hxG, hxA⟩
  refine le_antisymm ?_ (zero_le _)
  have h2 := (TINT_PRO_00027_lebesgueOuter n).iUnion_le
    (fun k => if k = 0 then G \ A else if k = 1 then A \ F else ∅)
  have hU : (G \ A) ∪ (A \ F) = ⋃ k : ℕ, (if k = 0 then G \ A else if k = 1 then A \ F else ∅) := by
    ext x; simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨0, by simpa⟩
      · exact ⟨1, by simpa⟩
    · rintro ⟨k, hk⟩
      by_cases h0 : k = 0
      · left; simpa [h0] using hk
      · by_cases h1 : k = 1
        · right; simpa [h0, h1] using hk
        · simp [h0, h1] at hk
  rw [← hU] at h2
  have hser0 : TINT_DEF_00016_extSeries (fun k =>
      TINT_PRO_00027_lebesgueOuter n (if k = 0 then G \ A else if k = 1 then A \ F else ∅)) = 0 := by
    rw [extSeries_eq_finset_sum_of_vanish (m := 2) (fun k hk => by
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      simp [h0, h1, (TINT_PRO_00027_lebesgueOuter n).empty])]
    simp [Finset.sum_range_succ, hGA0, hAF0]
  rw [hser0] at h2
  exact le_trans ((TINT_PRO_00027_lebesgueOuter n).mono hsub) h2

/-- Volumen producto de cajas abiertas en `ℝ^{n₁} × ℝ^{n₂}` coincide con el volumen en `ℝ^{n₁+n₂}`. -/
private lemma prod_openBox_vol {n₁ n₂ : ℕ} (a b : Fin (n₁ + n₂) → ℝ) :
    (∏ i : Fin n₁, (b ⟨i.val, by omega⟩ - a ⟨i.val, by omega⟩)) *
    (∏ j : Fin n₂, (b ⟨n₁ + j.val, by omega⟩ - a ⟨n₁ + j.val, by omega⟩)) =
      ∏ i : Fin (n₁ + n₂), (b i - a i) := by
  let g : Fin (n₁ + n₂) → ℝ := fun i => b i - a i
  have hEq : (∏ i : Fin (n₁ + n₂), g i) =
      (∏ i : Fin n₁, g (Fin.castAdd n₂ i)) * (∏ j : Fin n₂, g (Fin.natAdd n₁ j)) :=
    Fin.prod_univ_add g
  exact hEq.symm

/-- `TINT-PRO-00036` (Parte 2a, `choice-use: AC_omega`): Sobre los borelianos,
`(λ_{n₁}|_ℬ ⊗ λ_{n₂}|_ℬ)(E) = λ_{n₁+n₂}(e '' E)`. -/
theorem TINT_PRO_00036_borel_product_measure (n₁ n₂ : ℕ)
    (E : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)))
    (hE : E ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
                 (TINT_DEF_00019_borelSigma n₂)).sets) :
    TINT_THM_00036_productMeasure
        (TINT_PRO_00036_borelLebesgueMeasure n₁)
        (TINT_PRO_00036_borelLebesgueMeasure n₂)
        (borelLebesgueMeasure_isSigmaFinite n₁)
        (borelLebesgueMeasure_isSigmaFinite n₂) E =
      TINT_DEF_00022_lebesgueMeasure (n₁ + n₂) (TINT_PRO_00036_prodEquiv n₁ n₂ '' E) := by
  let e := TINT_PRO_00036_prodEquiv n₁ n₂
  -- Empujamos `λ_{n₁}|_ℬ ⊗ λ_{n₂}|_ℬ` a `(ℝ^{n₁+n₂}, ℬ(ℝ^{n₁+n₂}))` y aplicamos unicidad en cajas abiertas
  let μ₁ := TINT_PRO_00036_borelLebesgueMeasure n₁
  let μ₂ := TINT_PRO_00036_borelLebesgueMeasure n₂
  let μp := TINT_THM_00036_productMeasure μ₁ μ₂
    (borelLebesgueMeasure_isSigmaFinite n₁) (borelLebesgueMeasure_isSigmaFinite n₂)
  -- Familia `π` generadora: cajas abiertas en `ℝ^{n₁+n₂}` junto con `∅`
  let P : Set (Set (Fin (n₁ + n₂) → ℝ)) :=
    { R | R = ∅ ∨ R ∈ TINT_DEF_00018_openBoxes (n₁ + n₂) }
  have hP_pi : TINT_DEF_00029_IsPiSystem P := by
    rintro R₁ R₂ (rfl | ⟨a₁, b₁, h₁, rfl⟩) (rfl | ⟨a₂, b₂, h₂, rfl⟩)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · by_cases hlt : ∀ i, max (a₁ i) (a₂ i) < min (b₁ i) (b₂ i)
      · right
        refine ⟨fun i => max (a₁ i) (a₂ i), fun i => min (b₁ i) (b₂ i), hlt, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, TINT_DEF_00018_openBox, Set.mem_setOf_eq, max_lt_iff, lt_min_iff]
        constructor
        · intro ⟨h1, h2⟩ i; exact ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩
        · intro h; exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩
      · left
        ext x
        simp only [Set.mem_inter_iff, TINT_DEF_00018_openBox, Set.mem_setOf_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        apply hlt; intro i
        exact max_lt (lt_min (h1 i).1 (by linarith [(h1 i).1, (h1 i).2, (h2 i).2]))
          (lt_min (by linarith [(h2 i).1, (h1 i).2]) (h2 i).1) |> fun _ => by
            exact lt_min (max_lt (h1 i).1 (h2 i).1 |> fun hx => lt_trans hx (h1 i).2)
              (max_lt (h1 i).1 (h2 i).1 |> fun hx => lt_trans hx (h2 i).2)
  have hP_gen : TINT_DEF_00017_generateSigmaAlgebra P = TINT_DEF_00019_borelSigma (n₁ + n₂) := by
    rw [← (TINT_PRO_00025_borel_generators_Rn (n₁ + n₂)).2.1]
    exact (TINT_PRO_00024_generate_minimal P P (TINT_DEF_00018_openBoxes (n₁ + n₂))
      (TINT_DEF_00019_borelSigma (n₁ + n₂))).2.2.2.2
      (by
        rintro R (rfl | hR)
        · exact (TINT_DEF_00017_generateSigmaAlgebra _).empty_mem
        · exact fun _ hM => hM hR)
      (fun R hR _ hM => hM (Or.inr hR))
  -- Medida pushforward `ρ(F) := μp(e ⁻¹' F)` sobre `σ(P) = ℬ(ℝ^{n₁+n₂})`
  let ρ₁ : TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra P) := {
    toFun := fun F => μp (e ⁻¹' F)
    empty := by simpa using μp.empty
    iUnion_disjoint := fun f hf hdisj => by
      rw [Set.preimage_iUnion]
      exact μp.iUnion_disjoint (fun k => e ⁻¹' f k)
        (fun k => (TINT_PRO_00036_borel_product n₁ n₂ (e ⁻¹' f k)).mpr (by
          rw [Set.image_preimage_eq _ e.surjective, ← hP_gen]; exact hf k))
        (fun i j hij => Set.disjoint_left.mpr fun p h1 h2 =>
          Set.disjoint_left.mp (hdisj hij) h1 h2)
  }
  let ρ₂ : TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra P) := {
    toFun := fun F => TINT_DEF_00022_lebesgueMeasure (n₁ + n₂) F
    empty := (TINT_DEF_00022_lebesgueMeasure (n₁ + n₂)).empty
    iUnion_disjoint := fun f hf hdisj =>
      (TINT_DEF_00022_lebesgueMeasure (n₁ + n₂)).iUnion_disjoint f
        (fun k => TINT_THM_00025_borel_subset_lebesgue (n₁ + n₂) (hP_gen ▸ hf k)) hdisj
  }
  have hagree : ∀ R ∈ P, ρ₁ R = ρ₂ R := by
    rintro R (rfl | ⟨a, b, hab, rfl⟩)
    · exact ρ₁.empty.trans ρ₂.empty.symm
    · change μp (e ⁻¹' TINT_DEF_00018_openBox a b) =
        TINT_DEF_00022_lebesgueMeasure (n₁ + n₂) (TINT_DEF_00018_openBox a b)
      rw [prodEquiv_preimage_openBox]
      rw [(TINT_THM_00036_productMeasure_spec μ₁ μ₂
        (borelLebesgueMeasure_isSigmaFinite n₁) (borelLebesgueMeasure_isSigmaFinite n₂)).2.1
        _ (TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _))
        _ (TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _))]
      change TINT_PRO_00027_lebesgueOuter n₁ _ * TINT_PRO_00027_lebesgueOuter n₂ _ =
        TINT_PRO_00027_lebesgueOuter (n₁ + n₂) _
      rw [TINT_THM_00025_box_vol.2.1 _ _ (fun i => hab ⟨i.val, by omega⟩),
          TINT_THM_00025_box_vol.2.1 _ _ (fun j => hab ⟨n₁ + j.val, by omega⟩),
          TINT_THM_00025_box_vol.2.1 a b hab]
      have hnn1 : 0 ≤ ∏ i : Fin n₁, (b ⟨i.val, by omega⟩ - a ⟨i.val, by omega⟩) :=
        Finset.prod_nonneg fun i _ => sub_nonneg.mpr (le_of_lt (hab ⟨i.val, by omega⟩))
      have hnn2 : 0 ≤ ∏ j : Fin n₂, (b ⟨n₁ + j.val, by omega⟩ - a ⟨n₁ + j.val, by omega⟩) :=
        Finset.prod_nonneg fun j _ => sub_nonneg.mpr (le_of_lt (hab ⟨n₁ + j.val, by omega⟩))
      have hnn12 : 0 ≤ ∏ i : Fin (n₁ + n₂), (b i - a i) :=
        Finset.prod_nonneg fun i _ => sub_nonneg.mpr (le_of_lt (hab i))
      rw [ofReal_of_nonneg hnn1, ofReal_of_nonneg hnn2, ofReal_of_nonneg hnn12, finite_mul_finite]
      exact ext_finite (prod_openBox_vol a b)
  let Q : ℕ → Set (Fin (n₁ + n₂) → ℝ) := fun k =>
    TINT_DEF_00018_openBox (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1)
  have hQmem : ∀ k, Q k ∈ P := fun k => Or.inr ⟨_, _, fun _ => by linarith, rfl⟩
  have hQmono : Monotone Q := fun i j hij x hx m => by
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact ⟨by linarith [(hx m).1], by linarith [(hx m).2]⟩
  have hQcov : (⋃ k, Q k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q, TINT_DEF_00018_openBox, Set.mem_setOf_eq]
    by_cases hn : n₁ + n₂ = 0
    · exact ⟨0, fun i => Fin.elim0 (hn ▸ i)⟩
    · have hne : (Finset.univ : Finset (Fin (n₁ + n₂))).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let M := Finset.univ.sup' hne (fun i : Fin (n₁ + n₂) => |x i|)
      obtain ⟨k, hk⟩ := exists_nat_gt M
      refine ⟨k, fun i => ?_⟩
      have hi : |x i| ≤ M := Finset.le_sup' (fun j : Fin (n₁ + n₂) => |x j|) (Finset.mem_univ i)
      exact abs_lt.mp (by linarith)
  have hQfin : ∀ k, ρ₁ (Q k) < posInf := fun k => by
    rw [hagree (Q k) (hQmem k)]
    change TINT_PRO_00027_lebesgueOuter (n₁ + n₂) (Q k) < posInf
    rw [TINT_THM_00025_box_vol.2.1 _ _ (fun _ => by linarith)]
    exact finite_lt_posInf _ _
  have hImg_mem : e '' E ∈ (TINT_DEF_00017_generateSigmaAlgebra P).sets := by
    rw [hP_gen]; exact (TINT_PRO_00036_borel_product n₁ n₂ E).mp hE
  have hEq := TINT_COR_00010_uniqueness_pi_system hP_pi ρ₁ ρ₂ hagree Q hQmem hQmono hQcov hQfin
    (e '' E) hImg_mem
  have hpre : e ⁻¹' (e '' E) = E := Set.preimage_image_eq E e.injective
  simpa [ρ₁, ρ₂, hpre] using hEq

/-- `σ`-álgebra pullback de `ℒ(ℝ^{n₁+n₂})` a `ℝ^{n₁} × ℝ^{n₂}` vía `prodEquiv`. -/
noncomputable def TINT_PRO_00036_lebesgueProdTargetSigma (n₁ n₂ : ℕ) :
    TINT_DEF_00017_SigmaAlgebra ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) where
  sets := { E | TINT_PRO_00036_prodEquiv n₁ n₂ '' E ∈ (TINT_DEF_00022_lebesgueSigma (n₁ + n₂)).sets }
  univ_mem := by
    show TINT_PRO_00036_prodEquiv n₁ n₂ '' Set.univ ∈ (TINT_DEF_00022_lebesgueSigma (n₁ + n₂)).sets
    rw [Set.image_univ_of_surjective (TINT_PRO_00036_prodEquiv n₁ n₂).surjective]
    exact (TINT_DEF_00022_lebesgueSigma (n₁ + n₂)).univ_mem
  compl_mem := fun {E} hE => by
    show TINT_PRO_00036_prodEquiv n₁ n₂ '' Eᶜ ∈ (TINT_DEF_00022_lebesgueSigma (n₁ + n₂)).sets
    rw [Set.image_compl_eq (TINT_PRO_00036_prodEquiv n₁ n₂).bijective]
    exact (TINT_DEF_00022_lebesgueSigma (n₁ + n₂)).compl_mem hE
  iUnion_mem := fun f hf => by
    show TINT_PRO_00036_prodEquiv n₁ n₂ '' (⋃ k, f k) ∈ (TINT_DEF_00022_lebesgueSigma (n₁ + n₂)).sets
    rw [Set.image_iUnion]
    exact (TINT_DEF_00022_lebesgueSigma (n₁ + n₂)).iUnion_mem _ hf

/-- Medida pullback de `λ_{n₁+n₂}` sobre `ℝ^{n₁} × ℝ^{n₂}` vía `prodEquiv`. -/
noncomputable def TINT_PRO_00036_lebesgueProdTargetMeasure (n₁ n₂ : ℕ) :
    TINT_DEF_00020_Measure (TINT_PRO_00036_lebesgueProdTargetSigma n₁ n₂) where
  toFun E := TINT_DEF_00022_lebesgueMeasure (n₁ + n₂) (TINT_PRO_00036_prodEquiv n₁ n₂ '' E)
  empty := by simp [(TINT_DEF_00022_lebesgueMeasure (n₁ + n₂)).empty]
  iUnion_disjoint f hf hdisj := by
    rw [Set.image_iUnion]
    exact (TINT_DEF_00022_lebesgueMeasure (n₁ + n₂)).iUnion_disjoint
      (fun k => TINT_PRO_00036_prodEquiv n₁ n₂ '' f k) hf
      (fun i j hij => Set.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨p₁, hp₁, rfl⟩ := h1
        obtain ⟨p₂, hp₂, heq⟩ := h2
        have := (TINT_PRO_00036_prodEquiv n₁ n₂).injective heq
        subst this
        exact Set.disjoint_left.mp (hdisj hij) hp₁ hp₂)

/-- `TINT-PRO-00036` (Parte 3, `choice-use: AC_omega`):
`ℒ(ℝ^{n₁}) ⊗ ℒ(ℝ^{n₂}) ⊆ ℒ(ℝ^{n₁+n₂})`, `λ_{n₁} ⊗ λ_{n₂}` coincide con la restricción de
`λ_{n₁+n₂}`, y la completación de `(ℒ(ℝ^{n₁}) ⊗ ℒ(ℝ^{n₂}), λ_{n₁} ⊗ λ_{n₂})` es exactamente
`(ℒ(ℝ^{n₁+n₂}), λ_{n₁+n₂})` (identificando `ℝ^{n₁} × ℝ^{n₂} ≃ ℝ^{n₁+n₂}`). -/
theorem TINT_PRO_00036_lebesgue_product_and_completion (n₁ n₂ : ℕ) :
    let μL := TINT_THM_00036_productMeasure
      (TINT_DEF_00022_lebesgueMeasure n₁)
      (TINT_DEF_00022_lebesgueMeasure n₂)
      (TINT_THM_00025_complete_and_sigmaFinite n₁).2
      (TINT_THM_00025_complete_and_sigmaFinite n₂).2
    (TINT_DEF_00031_productSigma (TINT_DEF_00022_lebesgueSigma n₁)
        (TINT_DEF_00022_lebesgueSigma n₂)).sets ⊆
      (TINT_PRO_00036_lebesgueProdTargetSigma n₁ n₂).sets ∧
    (∀ E ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00022_lebesgueSigma n₁)
              (TINT_DEF_00022_lebesgueSigma n₂)).sets,
      μL E = TINT_PRO_00036_lebesgueProdTargetMeasure n₁ n₂ E) ∧
    TINT_PRO_00036_lebesgueProdTargetSigma n₁ n₂ = TINT_PRO_00034_completedSigma μL ∧
    (∀ E ∈ (TINT_PRO_00036_lebesgueProdTargetSigma n₁ n₂).sets,
      TINT_PRO_00036_lebesgueProdTargetMeasure n₁ n₂ E =
        TINT_PRO_00034_completedMeasure μL E) := by
  intro μL
  let e := TINT_PRO_00036_prodEquiv n₁ n₂
  let Mtarget := TINT_PRO_00036_lebesgueProdTargetSigma n₁ n₂
  let μtarget := TINT_PRO_00036_lebesgueProdTargetMeasure n₁ n₂
  have hcomp_target : TINT_DEF_00020_IsComplete μtarget := by
    intro N hN hN0 A hAN
    have hSub : e '' A ⊆ e '' N := Set.image_mono hAN
    exact (TINT_THM_00025_complete_and_sigmaFinite (n₁ + n₂)).1 (e '' N) hN hN0 (e '' A) hSub
  -- Todo rectángulo Lebesgue-medible `A × B` pertenece a `Mtarget` con `μtarget(A × B) = λ_{n₁}(A) λ_{n₂}(B)`
  have hrect_target : ∀ A ∈ (TINT_DEF_00022_lebesgueSigma n₁).sets,
      ∀ B ∈ (TINT_DEF_00022_lebesgueSigma n₂).sets,
        A ×ˢ B ∈ Mtarget.sets ∧
        μtarget (A ×ˢ B) = TINT_DEF_00022_lebesgueMeasure n₁ A * TINT_DEF_00022_lebesgueMeasure n₂ B := by
    intro A hA B hB
    have hA' : A ∈ (TINT_PRO_00034_completedSigma (TINT_PRO_00036_borelLebesgueMeasure n₁)).sets := by
      rw [← (TINT_PRO_00036_lebesgue_eq_borel_completion n₁).1]; exact hA
    have hB' : B ∈ (TINT_PRO_00034_completedSigma (TINT_PRO_00036_borelLebesgueMeasure n₂)).sets := by
      rw [← (TINT_PRO_00036_lebesgue_eq_borel_completion n₂).1]; exact hB
    obtain ⟨F₁, Z₁, N₁, hF₁, hN₁, hμN₁, hZN₁, hAeq⟩ := hA'
    obtain ⟨F₂, Z₂, N₂, hF₂, hN₂, hμN₂, hZN₂, hBeq⟩ := hB'
    have hF12_B : F₁ ×ˢ F₂ ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
        (TINT_DEF_00019_borelSigma n₂)).sets := rect_mem_productSigma hF₁ hF₂
    have hN1U_B : N₁ ×ˢ Set.univ ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
        (TINT_DEF_00019_borelSigma n₂)).sets :=
      rect_mem_productSigma hN₁ (TINT_DEF_00019_borelSigma n₂).univ_mem
    have hUN2_B : Set.univ ×ˢ N₂ ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
        (TINT_DEF_00019_borelSigma n₂)).sets :=
      rect_mem_productSigma (TINT_DEF_00019_borelSigma n₁).univ_mem hN₂
    have hμN1U : μtarget (N₁ ×ˢ Set.univ) = 0 := by
      show TINT_DEF_00022_lebesgueMeasure (n₁ + n₂) (TINT_PRO_00036_prodEquiv n₁ n₂ '' (N₁ ×ˢ Set.univ)) = 0
      rw [← TINT_PRO_00036_borel_product_measure n₁ n₂ _ hN1U_B,
          (TINT_THM_00036_productMeasure_spec _ _ _ _).2.1 N₁ hN₁ Set.univ
            (TINT_DEF_00019_borelSigma n₂).univ_mem, hμN₁, zero_mul]
    have hμUN2 : μtarget (Set.univ ×ˢ N₂) = 0 := by
      show TINT_DEF_00022_lebesgueMeasure (n₁ + n₂) (TINT_PRO_00036_prodEquiv n₁ n₂ '' (Set.univ ×ˢ N₂)) = 0
      rw [← TINT_PRO_00036_borel_product_measure n₁ n₂ _ hUN2_B,
          (TINT_THM_00036_productMeasure_spec _ _ _ _).2.1 Set.univ
            (TINT_DEF_00019_borelSigma n₁).univ_mem N₂ hN₂, hμN₂, mul_zero]
    have hN1U_M : N₁ ×ˢ Set.univ ∈ Mtarget.sets :=
      TINT_THM_00025_borel_subset_lebesgue (n₁ + n₂) ((TINT_PRO_00036_borel_product n₁ n₂ _).mp hN1U_B)
    have hUN2_M : Set.univ ×ˢ N₂ ∈ Mtarget.sets :=
      TINT_THM_00025_borel_subset_lebesgue (n₁ + n₂) ((TINT_PRO_00036_borel_product n₁ n₂ _).mp hUN2_B)
    have hF12_M : F₁ ×ˢ F₂ ∈ Mtarget.sets :=
      TINT_THM_00025_borel_subset_lebesgue (n₁ + n₂) ((TINT_PRO_00036_borel_product n₁ n₂ _).mp hF12_B)
    have hU0 : μtarget ((N₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ N₂)) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      have hUeq : (N₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ N₂) =
          (N₁ ×ˢ Set.univ) ∪ ((Set.univ ×ˢ N₂) \ (N₁ ×ˢ Set.univ)) := by ext x; simp
      rw [hUeq, TINT_PRO_00026_union_disjoint μtarget hN1U_M (Mtarget.sdiff_mem hUN2_M hN1U_M)
        (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1), hμN1U, zero_add]
      exact hμUN2 ▸ (TINT_PRO_00026_mono_and_sdiff μtarget (Mtarget.sdiff_mem hUN2_M hN1U_M) hUN2_M
        Set.sdiff_subset).2.1
    have hdiff_sub : (A ×ˢ B) \ (F₁ ×ˢ F₂) ⊆ (N₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ N₂) := by
      rintro ⟨x, y⟩ ⟨⟨hxA, hyB⟩, hnotF⟩
      rw [hAeq] at hxA; rw [hBeq] at hyB
      rcases hxA with hxF | hxZ
      · rcases hyB with hyF | hyZ
        · exact False.elim (hnotF ⟨hxF, hyF⟩)
        · exact Or.inr ⟨trivial, hZN₂ hyZ⟩
      · exact Or.inl ⟨hZN₁ hxZ, trivial⟩
    have hdiff_M : (A ×ˢ B) \ (F₁ ×ˢ F₂) ∈ Mtarget.sets :=
      hcomp_target _ (Mtarget.union_mem hN1U_M hUN2_M) hU0 _ hdiff_sub
    have hdiff_0 : μtarget ((A ×ˢ B) \ (F₁ ×ˢ F₂)) = 0 :=
      le_antisymm (hU0 ▸ (TINT_PRO_00026_mono_and_sdiff μtarget hdiff_M
        (Mtarget.union_mem hN1U_M hUN2_M) hdiff_sub).2.1) (zero_le _)
    have hFsub : F₁ ×ˢ F₂ ⊆ A ×ˢ B := by
      rw [hAeq, hBeq]; exact Set.prod_mono Set.subset_union_left Set.subset_union_left
    have hAB_eq : A ×ˢ B = (F₁ ×ˢ F₂) ∪ ((A ×ˢ B) \ (F₁ ×ˢ F₂)) := (Set.union_sdiff_cancel hFsub).symm
    have hAB_M : A ×ˢ B ∈ Mtarget.sets := by rw [hAB_eq]; exact Mtarget.union_mem hF12_M hdiff_M
    have hμA : TINT_DEF_00022_lebesgueMeasure n₁ A = TINT_PRO_00036_borelLebesgueMeasure n₁ F₁ := by
      rw [(TINT_PRO_00036_lebesgue_eq_borel_completion n₁).2 A hA]
      exact completedVal_eq (TINT_PRO_00036_borelLebesgueMeasure n₁) hF₁ hN₁ hμN₁ hZN₁ hAeq
    have hμB : TINT_DEF_00022_lebesgueMeasure n₂ B = TINT_PRO_00036_borelLebesgueMeasure n₂ F₂ := by
      rw [(TINT_PRO_00036_lebesgue_eq_borel_completion n₂).2 B hB]
      exact completedVal_eq (TINT_PRO_00036_borelLebesgueMeasure n₂) hF₂ hN₂ hμN₂ hZN₂ hBeq
    refine ⟨hAB_M, ?_⟩
    rw [hAB_eq, TINT_PRO_00026_union_disjoint μtarget hF12_M hdiff_M
      (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1), hdiff_0, add_zero]
    show TINT_DEF_00022_lebesgueMeasure (n₁ + n₂) (TINT_PRO_00036_prodEquiv n₁ n₂ '' (F₁ ×ˢ F₂)) = _
    rw [← TINT_PRO_00036_borel_product_measure n₁ n₂ _ hF12_B,
        (TINT_THM_00036_productMeasure_spec _ _ _ _).2.1 F₁ hF₁ F₂ hF₂, hμA, hμB]
  have hsub : (TINT_DEF_00031_productSigma (TINT_DEF_00022_lebesgueSigma n₁)
      (TINT_DEF_00022_lebesgueSigma n₂)).sets ⊆ Mtarget.sets :=
    fun E hE => hE Mtarget (by rintro _ ⟨A, hA, B, hB, rfl⟩; exact (hrect_target A hA B hB).1)
  let μres : TINT_DEF_00020_Measure (TINT_DEF_00031_productSigma (TINT_DEF_00022_lebesgueSigma n₁)
      (TINT_DEF_00022_lebesgueSigma n₂)) := {
    toFun := μtarget.toFun
    empty := μtarget.empty
    iUnion_disjoint := fun f hf hdisj => μtarget.iUnion_disjoint f (fun k => hsub (hf k)) hdisj
  }
  have hag : ∀ E ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00022_lebesgueSigma n₁)
        (TINT_DEF_00022_lebesgueSigma n₂)).sets, μL E = μtarget E := fun E hE =>
    ((TINT_THM_00036_productMeasure_spec _ _ _ _).2.2.2 μres
      (fun A hA B hB => (hrect_target A hA B hB).2) E hE).symm
  have hB_sub_L : (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
      (TINT_DEF_00019_borelSigma n₂)).sets ⊆
      (TINT_DEF_00031_productSigma (TINT_DEF_00022_lebesgueSigma n₁)
        (TINT_DEF_00022_lebesgueSigma n₂)).sets :=
    fun E hE => hE _ (by
      rintro _ ⟨A, hA, B, hB, rfl⟩
      exact rect_mem_productSigma
        (TINT_THM_00025_borel_subset_lebesgue n₁ hA)
        (TINT_THM_00025_borel_subset_lebesgue n₂ hB))
  have hcomp_eq := (TINT_PRO_00034_completion_properties μL).2.2.2.2.2 Mtarget μtarget
    hcomp_target hsub (fun E hE => (hag E hE).symm) (by
      intro E hE
      obtain ⟨G, hG, hEG, hGE0⟩ := (TINT_THM_00026_regularity_characterization (e '' E)).2.1.mp hE
      obtain ⟨F, hF, hFE, hEF0⟩ := (TINT_THM_00026_regularity_characterization (e '' E)).2.2.2.mp hE
      have hFM : F ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets := by
        obtain ⟨C, hC, rfl⟩ := hF
        exact (TINT_DEF_00019_borelSigma (n₁ + n₂)).iUnion_mem C
          fun k => TINT_DEF_00019_closed_mem_borel (hC k)
      have hGM : G ∈ (TINT_DEF_00019_borelSigma (n₁ + n₂)).sets := by
        obtain ⟨U, hU, rfl⟩ := hG
        exact (TINT_DEF_00019_borelSigma (n₁ + n₂)).iInter_mem U
          fun k => TINT_DEF_00019_open_mem_borel (hU k)
      have hFp_B : e ⁻¹' F ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
          (TINT_DEF_00019_borelSigma n₂)).sets :=
        (TINT_PRO_00036_borel_product n₁ n₂ (e ⁻¹' F)).mpr (by rwa [Set.image_preimage_eq _ e.surjective])
      have hGp_B : e ⁻¹' G ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma n₁)
          (TINT_DEF_00019_borelSigma n₂)).sets :=
        (TINT_PRO_00036_borel_product n₁ n₂ (e ⁻¹' G)).mpr (by rwa [Set.image_preimage_eq _ e.surjective])
      refine ⟨e ⁻¹' F, e ⁻¹' G, hB_sub_L hFp_B, hB_sub_L hGp_B, ?_, ?_, ?_⟩
      · intro p hp; exact (Set.preimage_image_eq E e.injective) ▸ hFE hp
      · intro p hp; exact hEG ⟨p, hp, rfl⟩
      · rw [hag _ ((TINT_DEF_00031_productSigma _ _).sdiff_mem (hB_sub_L hGp_B) (hB_sub_L hFp_B))]
        have hIm : e '' (e ⁻¹' G \ e ⁻¹' F) = G \ F := by
          rw [Set.image_sdiff e.injective, Set.image_preimage_eq _ e.surjective,
              Set.image_preimage_eq _ e.surjective]
        change TINT_PRO_00027_lebesgueOuter (n₁ + n₂) (e '' (e ⁻¹' G \ e ⁻¹' F)) = 0
        rw [hIm]
        have hGFsub : G \ F ⊆ (G \ (e '' E)) ∪ ((e '' E) \ F) := by
          rintro z ⟨hzG, hzF⟩
          by_cases hz : z ∈ e '' E
          · exact Or.inr ⟨hz, hzF⟩
          · exact Or.inl ⟨hzG, hz⟩
        refine le_antisymm ?_ (zero_le _)
        have h2 := (TINT_PRO_00027_lebesgueOuter (n₁ + n₂)).iUnion_le
          (fun k => if k = 0 then G \ (e '' E) else if k = 1 then (e '' E) \ F else ∅)
        have hU : (G \ (e '' E)) ∪ ((e '' E) \ F) =
            ⋃ k : ℕ, (if k = 0 then G \ (e '' E) else if k = 1 then (e '' E) \ F else ∅) := by
          ext z; simp only [Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro (h | h)
            · exact ⟨0, by simp [h]⟩
            · exact ⟨1, by simp [h]⟩
          · rintro ⟨k, hk⟩
            by_cases h0 : k = 0
            · left; simpa [h0] using hk
            · by_cases h1 : k = 1
              · right; simpa [h0, h1] using hk
              · simp [h0, h1] at hk
        rw [← hU] at h2
        have hser0 : TINT_DEF_00016_extSeries (fun k =>
            TINT_PRO_00027_lebesgueOuter (n₁ + n₂)
              (if k = 0 then G \ (e '' E) else if k = 1 then (e '' E) \ F else ∅)) = 0 := by
          rw [extSeries_eq_finset_sum_of_vanish (m := 2) (fun k hk => by
            have h0 : k ≠ 0 := by omega
            have h1 : k ≠ 1 := by omega
            simp [h0, h1, (TINT_PRO_00027_lebesgueOuter (n₁ + n₂)).empty])]
          simp [Finset.sum_range_succ, hGE0, hEF0]
        rw [hser0] at h2
        exact le_trans ((TINT_PRO_00027_lebesgueOuter (n₁ + n₂)).mono hGFsub) h2)
  exact ⟨hsub, hag, hcomp_eq.1, hcomp_eq.2⟩

/-! ### `TINT-CEX-00019` (§7.3.5, `choice-use: AC` — HOJA AISLADA):
No completitud del producto de espacios de Lebesgue bajo el axioma de elección -/

/-- `TINT-CEX-00019` (`choice-use: AC` — hoja aislada):
Para todos enteros `n₁ ≥ 1`, `n₂ ≥ 1`, el conjunto `W := {0} × (V × [0, 1]^{n₂ - 1})`
pertenece a `ℒ(ℝ^{n₁+n₂})` con medida `0`, pero `W ∉ ℒ(ℝ^{n₁}) ⊗ ℒ(ℝ^{n₂})`.
Ningún resultado de §§7.4–7.6 ni `TINT-PRO-00036` invoca esta hoja. -/
theorem TINT_CEX_00019_product_lebesgue_not_complete {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let W : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
      ({(fun _ => (0 : ℝ))} : Set (Fin n₁ → ℝ)) ×ˢ
        { y : Fin n₂ → ℝ | y ⟨0, hn₂⟩ ∈ TINT_THM_00027_vitaliSet ∧
          ∀ j : Fin n₂, j.val ≠ 0 → y j ∈ Set.Icc (0 : ℝ) 1 }
    TINT_PRO_00036_prodEquiv n₁ n₂ '' W ∈ (TINT_DEF_00022_lebesgueSigma (n₁ + n₂)).sets ∧
    TINT_DEF_00022_lebesgueMeasure (n₁ + n₂) (TINT_PRO_00036_prodEquiv n₁ n₂ '' W) = 0 ∧
    W ∉ (TINT_DEF_00031_productSigma (TINT_DEF_00022_lebesgueSigma n₁)
           (TINT_DEF_00022_lebesgueSigma n₂)).sets := by
  intro W
  let e := TINT_PRO_00036_prodEquiv n₁ n₂
  -- Paso 1: `e '' W` yace dentro de la caja cerrada `{0}^{n₁} × [0, 1]^{n₂}` de volumen `0`
  let aBox : Fin (n₁ + n₂) → ℝ := fun _ => 0
  let bBox : Fin (n₁ + n₂) → ℝ := fun i => if i.val < n₁ then 0 else 1
  have habBox : ∀ i, aBox i ≤ bBox i := fun i => by dsimp [aBox, bBox]; split_ifs <;> norm_num
  have hW_sub : e '' W ⊆ TINT_DEF_00018_closedBox aBox bBox := by
    rintro _ ⟨⟨x, y⟩, ⟨hx0, hyV, hyRest⟩, rfl⟩ i
    simp only [Set.mem_singleton_iff] at hx0
    subst hx0
    dsimp [e, TINT_PRO_00036_prodEquiv, aBox, bBox]
    by_cases hi : i.val < n₁
    · rw [dif_pos hi, if_pos hi]; exact ⟨le_refl 0, le_refl 0⟩
    · rw [dif_neg hi, if_neg hi]
      by_cases h0 : i.val - n₁ = 0
      · have hidx : (⟨i.val - n₁, by omega⟩ : Fin n₂) = ⟨0, hn₂⟩ := by ext; exact h0
        rw [hidx]
        exact TINT_THM_00027_vitali_nonmeasurable.1 hyV
      · exact hyRest ⟨i.val - n₁, by omega⟩ h0
  have hBox_vol : TINT_PRO_00027_lebesgueOuter (n₁ + n₂) (TINT_DEF_00018_closedBox aBox bBox) = 0 := by
    rw [TINT_THM_00025_box_vol.1 aBox bBox habBox]
    have hprod0 : (∏ i : Fin (n₁ + n₂), (bBox i - aBox i)) = 0 := by
      refine Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _) ?_
      dsimp [aBox, bBox]; rw [if_pos (by omega : (0 : ℕ) < n₁), sub_self]
    rw [hprod0, ofReal_of_nonneg (le_refl 0)]; rfl
  have hW0 : TINT_PRO_00027_lebesgueOuter (n₁ + n₂) (e '' W) = 0 :=
    le_antisymm (hBox_vol ▸ (TINT_PRO_00027_lebesgueOuter (n₁ + n₂)).mono hW_sub) (zero_le _)
  have hW_meas : e '' W ∈ (TINT_DEF_00022_lebesgueSigma (n₁ + n₂)).sets :=
    (TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter (n₁ + n₂))).1 _ hW0
  refine ⟨hW_meas, hW0, ?_⟩
  -- Paso 2: Si `W ∈ ℒ(ℝ^{n₁}) ⊗ ℒ(ℝ^{n₂})`, su corte vertical en `0` sería Lebesgue-medible en `ℝ^{n₂}`
  intro hWprod
  have hsec_meas : TINT_DEF_00031_sectionX W (fun _ => (0 : ℝ)) ∈ (TINT_DEF_00022_lebesgueSigma n₂).sets :=
    (TINT_PRO_00035_section_set_measurable _ _ hWprod).1 (fun _ => (0 : ℝ))
  let S : Set (Fin n₂ → ℝ) := { y : Fin n₂ → ℝ | y ⟨0, hn₂⟩ ∈ TINT_THM_00027_vitaliSet ∧
    ∀ j : Fin n₂, j.val ≠ 0 → y j ∈ Set.Icc (0 : ℝ) 1 }
  have hS_eq : TINT_DEF_00031_sectionX W (fun _ => (0 : ℝ)) = S := by
    ext y; simp [TINT_DEF_00031_sectionX, W, S]
  rw [hS_eq] at hsec_meas
  -- Escribimos `n₂ = 1 + m` (con `m = n₂ - 1`)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n₂ = 1 + m := ⟨n₂ - 1, by omega⟩
  let e2 := TINT_PRO_00036_prodEquiv 1 m
  -- Encerramos `S` entre dos borelianos `F ⊆ S ⊆ G` con `λ_{1+m}(G \ F) = 0`
  obtain ⟨G, hG, hSG, hGS0⟩ := (TINT_THM_00026_regularity_characterization S).2.1.mp hsec_meas
  obtain ⟨F, hF, hFS, hSF0⟩ := (TINT_THM_00026_regularity_characterization S).2.2.2.mp hsec_meas
  have hFM : F ∈ (TINT_DEF_00019_borelSigma (1 + m)).sets := by
    obtain ⟨C, hC, rfl⟩ := hF
    exact (TINT_DEF_00019_borelSigma (1 + m)).iUnion_mem C fun k => TINT_DEF_00019_closed_mem_borel (hC k)
  have hGM : G ∈ (TINT_DEF_00019_borelSigma (1 + m)).sets := by
    obtain ⟨U, hU, rfl⟩ := hG
    exact (TINT_DEF_00019_borelSigma (1 + m)).iInter_mem U fun k => TINT_DEF_00019_open_mem_borel (hU k)
  have hGF0 : TINT_DEF_00022_lebesgueMeasure (1 + m) (G \ F) = 0 := by
    show TINT_PRO_00027_lebesgueOuter (1 + m) (G \ F) = 0
    have hsub : G \ F ⊆ (G \ S) ∪ (S \ F) := by
      rintro y ⟨hyG, hyF⟩
      by_cases hyS : y ∈ S
      · exact Or.inr ⟨hyS, hyF⟩
      · exact Or.inl ⟨hyG, hyS⟩
    refine le_antisymm ?_ (zero_le _)
    have h2 := (TINT_PRO_00027_lebesgueOuter (1 + m)).iUnion_le
      (fun k => if k = 0 then G \ S else if k = 1 then S \ F else ∅)
    have hU : (G \ S) ∪ (S \ F) =
        ⋃ k : ℕ, (if k = 0 then G \ S else if k = 1 then S \ F else ∅) := by
      ext y; simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (h | h)
        · exact ⟨0, by simpa⟩
        · exact ⟨1, by simpa⟩
      · rintro ⟨k, hk⟩
        by_cases h0 : k = 0
        · left; simpa [h0] using hk
        · by_cases h1 : k = 1
          · right; simpa [h0, h1] using hk
          · simp [h0, h1] at hk
    rw [← hU] at h2
    have hser0 : TINT_DEF_00016_extSeries (fun k =>
        TINT_PRO_00027_lebesgueOuter (1 + m)
          (if k = 0 then G \ S else if k = 1 then S \ F else ∅)) = 0 := by
      rw [extSeries_eq_finset_sum_of_vanish (m := 2) (fun k hk => by
        have h0 : k ≠ 0 := by omega
        have h1 : k ≠ 1 := by omega
        simp [h0, h1, (TINT_PRO_00027_lebesgueOuter (1 + m)).empty])]
      simp [Finset.sum_range_succ, hGS0, hSF0]
    rw [hser0] at h2
    exact le_trans ((TINT_PRO_00027_lebesgueOuter (1 + m)).mono hsub) h2
  -- Pasamos a `ℝ¹ × ℝᵐ` y buscamos `z₀ ∈ [0, 1]ᵐ` con `λ₁((e2 ⁻¹' (G \ F))^{z₀}) = 0`
  have hFp_B : e2 ⁻¹' F ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma 1)
      (TINT_DEF_00019_borelSigma m)).sets :=
    (TINT_PRO_00036_borel_product 1 m (e2 ⁻¹' F)).mpr (by rwa [Set.image_preimage_eq _ e2.surjective])
  have hGp_B : e2 ⁻¹' G ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma 1)
      (TINT_DEF_00019_borelSigma m)).sets :=
    (TINT_PRO_00036_borel_product 1 m (e2 ⁻¹' G)).mpr (by rwa [Set.image_preimage_eq _ e2.surjective])
  have hD_B : e2 ⁻¹' (G \ F) ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma 1)
      (TINT_DEF_00019_borelSigma m)).sets :=
    (TINT_PRO_00036_borel_product 1 m (e2 ⁻¹' (G \ F))).mpr (by
      rw [Set.image_preimage_eq _ e2.surjective]
      exact (TINT_DEF_00019_borelSigma (1 + m)).sdiff_mem hGM hFM)
  have hprod0 : TINT_DEF_00026_nnIntegral (TINT_PRO_00036_borelLebesgueMeasure m)
      (fun z => TINT_PRO_00036_borelLebesgueMeasure 1
        (TINT_DEF_00031_sectionY (e2 ⁻¹' (G \ F)) z)) = 0 := by
    rw [← (TINT_THM_00036_productMeasure_spec _ _
      (borelLebesgueMeasure_isSigmaFinite 1) (borelLebesgueMeasure_isSigmaFinite m)).1 _ hD_B,
      TINT_PRO_00036_borel_product_measure 1 m _ hD_B,
      Set.image_preimage_eq _ e2.surjective]
    exact hGF0
  have hψ_meas : TINT_DEF_00023_NNMeasurable (TINT_DEF_00019_borelSigma m)
      (fun z => TINT_PRO_00036_borelLebesgueMeasure 1
        (TINT_DEF_00031_sectionY (e2 ⁻¹' (G \ F)) z)) :=
    (TINT_THM_00036_section_measures_and_iterated _ _
      (borelLebesgueMeasure_isSigmaFinite 1) (borelLebesgueMeasure_isSigmaFinite m) hD_B).2.1
  have hae0 := (TINT_PRO_00032_zero_and_finite_ae (TINT_PRO_00036_borelLebesgueMeasure m) hψ_meas).1.mp hprod0
  obtain ⟨N0, hN0m, hN0z, hN0spec⟩ := hae0
  let cube : Set (Fin m → ℝ) := TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1)
  have hcube_vol : TINT_PRO_00036_borelLebesgueMeasure m cube = 1 := by
    change TINT_PRO_00027_lebesgueOuter m cube = 1
    rw [TINT_THM_00025_box_vol.1 _ _ (fun _ => zero_le_one)]
    simp; rfl
  have hex_z0 : ∃ z₀ ∈ cube, z₀ ∉ N0 := by
    by_contra hnot
    push Not at hnot
    have h1le0 : (1 : TINT_DEF_00015_NNExtReal) ≤ 0 := by
      rw [← hcube_vol, ← hN0z]
      exact (TINT_PRO_00026_mono_and_sdiff (TINT_PRO_00036_borelLebesgueMeasure m)
        (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _)) hN0m hnot).2.1
    have hcontra : (1 : ℝ) ≤ 0 := h1le0
    linarith
  obtain ⟨z₀, hz₀_cube, hz₀_notN⟩ := hex_z0
  have hsec0 : TINT_DEF_00022_lebesgueMeasure 1 (TINT_DEF_00031_sectionY (e2 ⁻¹' (G \ F)) z₀) = 0 :=
    hN0spec z₀ hz₀_notN
  -- La sección en `z₀` encierra a `embed1D '' V` entre borelianos con diferencia nula
  let F0 := TINT_DEF_00031_sectionY (e2 ⁻¹' F) z₀
  let G0 := TINT_DEF_00031_sectionY (e2 ⁻¹' G) z₀
  have hF0_B : F0 ∈ (TINT_DEF_00019_borelSigma 1).sets :=
    (TINT_PRO_00035_section_set_measurable _ _ hFp_B).2 z₀
  have hG0_B : G0 ∈ (TINT_DEF_00019_borelSigma 1).sets :=
    (TINT_PRO_00035_section_set_measurable _ _ hGp_B).2 z₀
  have hF0_sub : F0 ⊆ TINT_DEF_00022_embed1D '' TINT_THM_00027_vitaliSet := by
    intro x hx
    have hmemS : e2 (x, z₀) ∈ S := hFS hx
    refine ⟨x 0, ?_, by ext i; rw [Fin.eq_zero i]; rfl⟩
    have h0 := hmemS.1
    dsimp [e2, TINT_PRO_00036_prodEquiv] at h0
    exact h0
  have hsub_G0 : TINT_DEF_00022_embed1D '' TINT_THM_00027_vitaliSet ⊆ G0 := by
    rintro x ⟨t, htV, rfl⟩
    apply hSG
    refine ⟨?_, ?_⟩
    · dsimp [e2, TINT_PRO_00036_prodEquiv, TINT_DEF_00022_embed1D]
      exact htV
    · intro j hj
      dsimp [e2, TINT_PRO_00036_prodEquiv]
      have hnot : ¬ (j.val < 1) := by omega
      rw [dif_neg hnot]
      exact hz₀_cube ⟨j.val - 1, by omega⟩
  have hG0F0 : G0 \ F0 = TINT_DEF_00031_sectionY (e2 ⁻¹' (G \ F)) z₀ := rfl
  have hV1_meas : TINT_DEF_00022_embed1D '' TINT_THM_00027_vitaliSet ∈
      (TINT_DEF_00022_lebesgueSigma 1).sets := by
    have hdiff_sub : (TINT_DEF_00022_embed1D '' TINT_THM_00027_vitaliSet) \ F0 ⊆ G0 \ F0 :=
      Set.sdiff_subset_sdiff_left hsub_G0
    have hdiff_meas : (TINT_DEF_00022_embed1D '' TINT_THM_00027_vitaliSet) \ F0 ∈
        (TINT_DEF_00022_lebesgueSigma 1).sets :=
      (TINT_THM_00025_complete_and_sigmaFinite 1).1 (G0 \ F0)
        (TINT_THM_00025_borel_subset_lebesgue 1 ((TINT_DEF_00019_borelSigma 1).sdiff_mem hG0_B hF0_B))
        (hG0F0.symm ▸ hsec0) _ hdiff_sub
    have hU : TINT_DEF_00022_embed1D '' TINT_THM_00027_vitaliSet =
        F0 ∪ ((TINT_DEF_00022_embed1D '' TINT_THM_00027_vitaliSet) \ F0) :=
      (Set.union_sdiff_cancel hF0_sub).symm
    rw [hU]
    exact (TINT_DEF_00022_lebesgueSigma 1).union_mem
      (TINT_THM_00025_borel_subset_lebesgue 1 hF0_B) hdiff_meas
  -- Transferimos la medibilidad de `embed1D '' V ∈ ℒ(ℝ¹)` a `V ∈ ℒ(ℝ)` → contradicción con Vitali
  have hV_meas : TINT_THM_00027_vitaliSet ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    intro T
    have h1 := hV1_meas (TINT_DEF_00022_embed1D '' T)
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' T) =
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (T ∩ TINT_THM_00027_vitaliSet)) +
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (T \ TINT_THM_00027_vitaliSet))
    rw [Set.image_inter TINT_DEF_00022_embed1D.injective,
        Set.image_sdiff TINT_DEF_00022_embed1D.injective]
    exact h1
  exact TINT_THM_00027_vitali_nonmeasurable.2 hV_meas

end TratadoIntegracion.Chapter7.ProductMeasure
