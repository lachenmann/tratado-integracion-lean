import TratadoIntegracion.Chapter6.MeasurableFunctions

/-!
# Capítulo 6, Sección 6.3 — La integral de Lebesgue en las Etapas 1 y 2

Certificación en nivel `lean-structural` sobre `ℝ` de los cinco resultados de §6.3
de `TINT-C06 v1.0.0` (`choice-use: none` en todos los nodos):

- `TINT-DEF-00025` (§6.3.1): Integral de Lebesgue en Etapa 1 para funciones simples medibles
  no negativas (`simpleIntegral` y `simpleIntegralOn := simpleIntegral μ (s · 1_E)`).
- `TINT-PRO-00031` (§6.3.2): Independencia de la representación para toda combinación lineal
  finita `s = ∑ a_i · 1_{E_i}` (deduciendo expresamente `∫_E s dμ = ∑ c_j μ(A_j ∩ E)`),
  linealidad no negativa, monotonía y carácter de medida de `E ↦ ∫_E s dμ`.
- `TINT-DEF-00026` (§6.3.3): Integral de Lebesgue en Etapa 2 por supremo de funciones simples
  (`nnIntegral` y `nnIntegralOn`).
- `TINT-DEF-00027` (§6.3.4): Propiedad que se cumple `μ`-en casi todo punto (`AlmostEverywhere`,
  válida en espacios de medida no necesariamente completos, `DQA-13`).
- `TINT-PRO-00032` (§6.3.5): Consistencia con Etapa 1, monotonía, homogeneidad no negativa,
  integrales nulas sobre conjuntos nulos, desigualdad de Markov, caracterización
  `∫ f dμ = 0 ↔ f = 0` `μ`-c.t.p., finitud `μ`-c.t.p. e invariancia bajo modificaciones
  `μ`-c.t.p.

Sin importaciones de teoría de la medida, reales extendidos preconstruidos ni integración
de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter6.LebesgueIntegralNN

open Function
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter6.MeasurableFunctions

/-! ### `TINT-DEF-00025` (§6.3.1): Integral de Lebesgue de funciones simples (Etapa 1) -/

/-- `TINT-DEF-00025`: Integral de Lebesgue en Etapa 1 `∫_X s dμ := ∑ c · μ(s⁻¹({c}))`
usando la representación canónica y `TINT-CNV-00002` (`0 · (+∞) = 0`). -/
noncomputable def TINT_DEF_00025_simpleIntegral {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (s : TINT_DEF_00024_SimpleNNFun M) :
    TINT_DEF_00015_NNExtReal :=
  ∑ c ∈ s.canonicalValues, ofReal c * μ (s.fiber c)

/-- `TINT-DEF-00025`: Integral de una función simple sobre un conjunto medible `E ∈ ℳ`:
`∫_E s dμ := ∫_X (s · 1_E) dμ`. -/
noncomputable def TINT_DEF_00025_simpleIntegralOn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets)
    (s : TINT_DEF_00024_SimpleNNFun M) : TINT_DEF_00015_NNExtReal :=
  TINT_DEF_00025_simpleIntegral μ (s.restrict hE)

/-! ### `TINT-PRO-00031` (§6.3.2): Independencia de la representación y propiedades en Etapa 1 -/

/-- Auxiliar: aditividad finita sobre un `Finset ι` de conjuntos medibles disjuntos dos a dos. -/
lemma measure_biUnion_finset {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {ι : Type*} (I : Finset ι) (E : ι → Set X)
    (hE : ∀ i ∈ I, E i ∈ M.sets) (hdisj : Set.PairwiseDisjoint (I : Set ι) E) :
    μ (⋃ i ∈ I, E i) = ∑ i ∈ I, μ (E i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using μ.empty
  | insert i₀ I hi₀ ih =>
    have hU : (⋃ i ∈ insert i₀ I, E i) = E i₀ ∪ ⋃ i ∈ I, E i := by ext x; simp
    have hE0 : E i₀ ∈ M.sets := hE i₀ (Finset.mem_insert_self i₀ I)
    have hEI : (⋃ i ∈ I, E i) ∈ M.sets :=
      M.biUnion_finset_mem I E fun i hi => hE i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (E i₀) (⋃ i ∈ I, E i) := by
      rw [Set.disjoint_left]
      intro x hx0 hxI
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxI
      obtain ⟨hiI, hxi⟩ := Set.mem_iUnion.mp hi
      have hne : i₀ ≠ i := fun h => hi₀ (h ▸ hiI)
      exact Set.disjoint_left.mp
        (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self i₀ I))
               (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hiI)) hne) hx0 hxi
    rw [hU, TINT_PRO_00026_union_disjoint μ hE0 hEI hd, Finset.sum_insert hi₀,
      ih (fun i hi => hE i (Finset.mem_insert_of_mem hi))
         (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i₀ I)))]

/-- Paso 1 de `TINT-PRO-00031`(1): independencia de la representación cuando los conjuntos `E_i`
forman una partición disjunta de `X` (permitiendo valores repetidos o conjuntos vacíos). -/
private lemma simpleIntegral_eq_sum_of_partition {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (s : TINT_DEF_00024_SimpleNNFun M)
    {ι : Type*} (I : Finset ι) (a : ι → ℝ) (E : ι → Set X)
    (_ha : ∀ i ∈ I, 0 ≤ a i) (hE : ∀ i ∈ I, E i ∈ M.sets)
    (hdisj : Set.PairwiseDisjoint (I : Set ι) E)
    (hcov : (⋃ i ∈ I, E i) = Set.univ)
    (hval : ∀ i ∈ I, ∀ x ∈ E i, s x = a i) :
    TINT_DEF_00025_simpleIntegral μ s = ∑ i ∈ I, ofReal (a i) * μ (E i) := by
  classical
  let J : ℝ → Finset ι := fun c => I.filter (fun i => a i = c)
  have hfiber : ∀ c ∈ s.canonicalValues, s.fiber c = ⋃ i ∈ J c, E i := by
    intro c _
    ext x
    simp only [TINT_DEF_00024_SimpleNNFun.fiber, Set.mem_setOf_eq, Set.mem_iUnion, J,
      Finset.mem_filter]
    constructor
    · intro hsc
      have hxU : x ∈ ⋃ i ∈ I, E i := hcov.symm ▸ Set.mem_univ x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxU
      obtain ⟨hiI, hxi⟩ := Set.mem_iUnion.mp hi
      exact ⟨i, ⟨hiI, (hval i hiI x hxi).symm.trans hsc⟩, hxi⟩
    · rintro ⟨i, ⟨hiI, rfl⟩, hxi⟩
      exact hval i hiI x hxi
  have hterm : ∀ c ∈ s.canonicalValues,
      ofReal c * μ (s.fiber c) = ∑ i ∈ J c, ofReal (a i) * μ (E i) := by
    intro c hc
    rw [hfiber c hc,
      measure_biUnion_finset μ (J c) E
        (fun i hi => hE i (Finset.mem_filter.mp hi).1)
        (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  unfold TINT_DEF_00025_simpleIntegral
  rw [Finset.sum_congr rfl hterm]
  have hdisjJ : Set.PairwiseDisjoint (s.canonicalValues : Set ℝ) J := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← Finset.sum_biUnion hdisjJ]
  have hsub : s.canonicalValues.biUnion J ⊆ I := by
    intro i hi
    obtain ⟨c, _, hic⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp hic).1
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∑ i ∈ I \ s.canonicalValues.biUnion J, ofReal (a i) * μ (E i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
    have hnot : i ∉ s.canonicalValues.biUnion J := (Finset.mem_sdiff.mp hi).2
    have hempty : E i = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hxi
      have hsc : a i ∈ s.canonicalValues :=
        s.finite_range.mem_toFinset.mpr ⟨x, hval i hiI x hxi⟩
      exact hnot (Finset.mem_biUnion.mpr ⟨a i, hsc, Finset.mem_filter.mpr ⟨hiI, rfl⟩⟩)
    rw [hempty, μ.empty, mul_zero]
  rw [hzero, zero_add]

/-- `TINT-PRO-00031` (Parte 1a): Independencia de la representación para cualquier expresión
finita `s = ∑_{i ∈ I} a_i · 1_{E_i}` con `a_i ≥ 0` y `E_i ∈ ℳ` (no necesariamente disjuntos). -/
theorem TINT_PRO_00031_repr_independent {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (s : TINT_DEF_00024_SimpleNNFun M)
    {ι : Type*} (I : Finset ι) (a : ι → ℝ) (E : ι → Set X)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hE : ∀ i ∈ I, E i ∈ M.sets)
    (hrepr : ∀ x : X, s x = ∑ i ∈ I, a i * TINT_DEF_00024_indicator (E i) x) :
    TINT_DEF_00025_simpleIntegral μ s = ∑ i ∈ I, ofReal (a i) * μ (E i) := by
  classical
  let atom : Finset ι → Set X := fun S => (⋂ i ∈ S, E i) ∩ (⋂ i ∈ I \ S, (E i)ᶜ)
  let aval : Finset ι → ℝ := fun S => ∑ i ∈ S, a i
  have hatom_mem : ∀ S ∈ I.powerset, atom S ∈ M.sets := by
    intro S hS
    have hSI : S ⊆ I := Finset.mem_powerset.mp hS
    exact M.inter_mem
      (M.biInter_finset_mem S E fun i hi => hE i (hSI hi))
      (M.biInter_finset_mem (I \ S) (fun i => (E i)ᶜ) fun i hi =>
        M.compl_mem (hE i (Finset.mem_sdiff.mp hi).1))
  have hatom_disj : Set.PairwiseDisjoint (I.powerset : Set (Finset ι)) atom := by
    intro S₁ hS₁ S₂ hS₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext i
    constructor
    · intro hi₁
      by_contra hi₂
      have hiI : i ∈ I := Finset.mem_powerset.mp (Finset.mem_coe.mp hS₁) hi₁
      have hxEi : x ∈ E i := (Set.mem_iInter₂.mp hx₁.1) i hi₁
      have hxEic : x ∈ (E i)ᶜ := (Set.mem_iInter₂.mp hx₂.2) i (Finset.mem_sdiff.mpr ⟨hiI, hi₂⟩)
      exact hxEic hxEi
    · intro hi₂
      by_contra hi₁
      have hiI : i ∈ I := Finset.mem_powerset.mp (Finset.mem_coe.mp hS₂) hi₂
      have hxEi : x ∈ E i := (Set.mem_iInter₂.mp hx₂.1) i hi₂
      have hxEic : x ∈ (E i)ᶜ := (Set.mem_iInter₂.mp hx₁.2) i (Finset.mem_sdiff.mpr ⟨hiI, hi₁⟩)
      exact hxEic hxEi
  have hatom_cov : (⋃ S ∈ I.powerset, atom S) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨I.filter (fun i => x ∈ E i), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, ?_⟩
    · exact Set.mem_iInter₂.mpr fun i hi => (Finset.mem_filter.mp hi).2
    · exact Set.mem_iInter₂.mpr fun i hi => by
        have h1 := Finset.mem_sdiff.mp hi
        intro hxEi
        exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, hxEi⟩)
  have hatom_val : ∀ S ∈ I.powerset, ∀ x ∈ atom S, s x = aval S := by
    intro S hS x hx
    have hSI : S ⊆ I := Finset.mem_powerset.mp hS
    rw [hrepr x]
    dsimp only [aval]
    rw [← Finset.sum_sdiff hSI]
    have h0 : ∑ i ∈ I \ S, a i * TINT_DEF_00024_indicator (E i) x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot : x ∉ E i := (Set.mem_iInter₂.mp hx.2) i hi
      simp [TINT_DEF_00024_indicator, hnot]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmem : x ∈ E i := (Set.mem_iInter₂.mp hx.1) i hi
    simp [TINT_DEF_00024_indicator, hmem]
  have haval_nn : ∀ S ∈ I.powerset, 0 ≤ aval S := fun S hS =>
    Finset.sum_nonneg fun i hi => ha i (Finset.mem_powerset.mp hS hi)
  rw [simpleIntegral_eq_sum_of_partition μ s I.powerset aval atom haval_nn hatom_mem hatom_disj
        hatom_cov hatom_val]
  have hstep1 : (∑ S ∈ I.powerset, ofReal (aval S) * μ (atom S)) =
      ∑ S ∈ I.powerset, ∑ i ∈ S, ofReal (a i) * μ (atom S) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    dsimp only [aval]
    rw [← sum_finite S a (fun i hi => ha i (Finset.mem_powerset.mp hS hi)), Finset.sum_mul]
  rw [hstep1]
  have hstep2 : (∑ S ∈ I.powerset, ∑ i ∈ S, ofReal (a i) * μ (atom S)) =
      ∑ S ∈ I.powerset, ∑ i ∈ I, if i ∈ S then ofReal (a i) * μ (atom S) else 0 := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSI : S ⊆ I := Finset.mem_powerset.mp hS
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSI]
  rw [hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hEi : E i = ⋃ S ∈ I.powerset.filter (fun S => i ∈ S), atom S := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hxi
      let Sx := I.filter (fun j => x ∈ E j)
      refine ⟨Sx, ⟨Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩, ?_, ?_⟩
      · exact Set.mem_iInter₂.mpr fun j hj => (Finset.mem_filter.mp hj).2
      · exact Set.mem_iInter₂.mpr fun j hj => by
          have h1 := Finset.mem_sdiff.mp hj
          intro hxj
          exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, hxj⟩)
    · rintro ⟨S, ⟨_, hiS⟩, hxS⟩
      exact (Set.mem_iInter₂.mp hxS.1) i hiS
  conv_rhs => rw [hEi]
  exact (measure_biUnion_finset μ (I.powerset.filter (fun S => i ∈ S)) atom
    (fun S hS => hatom_mem S (Finset.mem_filter.mp hS).1)
    (hatom_disj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm

/-- `TINT-PRO-00031` (Parte 1b): Deducción explícita de `∫_E s dμ = ∑ c · μ(A_c ∩ E)`
como corolario directo de la independencia de la representación. -/
theorem TINT_PRO_00031_simpleIntegralOn_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets)
    (s : TINT_DEF_00024_SimpleNNFun M) :
    TINT_DEF_00025_simpleIntegralOn μ hE s =
      ∑ c ∈ s.canonicalValues, ofReal c * μ (s.fiber c ∩ E) := by
  unfold TINT_DEF_00025_simpleIntegralOn
  refine TINT_PRO_00031_repr_independent μ (s.restrict hE) s.canonicalValues id
    (fun c => s.fiber c ∩ E) (fun c hc => s.mem_canonicalValues_nonneg hc)
    (fun c _ => M.inter_mem (s.fiber_measurable c) hE) fun x => ?_
  change s x * TINT_DEF_00024_indicator E x =
    ∑ c ∈ s.canonicalValues, c * TINT_DEF_00024_indicator (s.fiber c ∩ E) x
  rw [s.canonical_repr x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold TINT_DEF_00024_indicator
  by_cases h1 : x ∈ s.fiber c <;> by_cases h2 : x ∈ E <;> simp [h1, h2]

/-- `TINT-PRO-00031` (Parte 2): Homogeneidad no negativa, aditividad y monotonía en Etapa 1. -/
theorem TINT_PRO_00031_linearity_and_mono {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (s t : TINT_DEF_00024_SimpleNNFun M) :
    (∀ (α : ℝ) (hα : 0 ≤ α),
      TINT_DEF_00025_simpleIntegral μ (s.smul α hα) =
        ofReal α * TINT_DEF_00025_simpleIntegral μ s) ∧
    (TINT_DEF_00025_simpleIntegral μ (s.add t) =
      TINT_DEF_00025_simpleIntegral μ s + TINT_DEF_00025_simpleIntegral μ t) ∧
    ((∀ x, s x ≤ t x) →
      TINT_DEF_00025_simpleIntegral μ s ≤ TINT_DEF_00025_simpleIntegral μ t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    have hrepr : ∀ x : X, (s.smul α hα) x =
        ∑ c ∈ s.canonicalValues, (α * c) * TINT_DEF_00024_indicator (s.fiber c) x := by
      intro x
      change α * s x = _
      rw [s.canonical_repr x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [TINT_PRO_00031_repr_independent μ (s.smul α hα) s.canonicalValues (fun c => α * c) s.fiber
      (fun c hc => mul_nonneg hα (s.mem_canonicalValues_nonneg hc))
      (fun c _ => s.fiber_measurable c) hrepr]
    unfold TINT_DEF_00025_simpleIntegral
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc0 := s.mem_canonicalValues_nonneg hc
    rw [ofReal_of_nonneg (mul_nonneg hα hc0), ofReal_of_nonneg hα, ofReal_of_nonneg hc0,
      ← mul_assoc, finite_mul_finite]
  · classical
    let P : Finset (ℝ × ℝ) := s.canonicalValues ×ˢ t.canonicalValues
    have hrepr : ∀ x : X, (s.add t) x =
        ∑ p ∈ P, (p.1 + p.2) * TINT_DEF_00024_indicator (s.fiber p.1 ∩ t.fiber p.2) x := by
      intro x
      change s x + t x = _
      have hs : s x ∈ s.canonicalValues := s.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
      have ht : t x ∈ t.canonicalValues := t.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
      rw [Finset.sum_eq_single (s x, t x)]
      · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_SimpleNNFun.fiber]
      · intro p _ hne
        have hnot : x ∉ s.fiber p.1 ∩ t.fiber p.2 := by
          rintro ⟨h1, h2⟩
          exact hne (Prod.ext h1.symm h2.symm)
        simp [TINT_DEF_00024_indicator, hnot]
      · intro hnot; exact False.elim (hnot (Finset.mem_product.mpr ⟨hs, ht⟩))
    have hrepr_s : ∀ x : X, s x =
        ∑ p ∈ P, p.1 * TINT_DEF_00024_indicator (s.fiber p.1 ∩ t.fiber p.2) x := by
      intro x
      have hs : s x ∈ s.canonicalValues := s.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
      have ht : t x ∈ t.canonicalValues := t.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
      rw [Finset.sum_eq_single (s x, t x)]
      · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_SimpleNNFun.fiber]
      · intro p _ hne
        have hnot : x ∉ s.fiber p.1 ∩ t.fiber p.2 := by
          rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
        simp [TINT_DEF_00024_indicator, hnot]
      · intro hnot; exact False.elim (hnot (Finset.mem_product.mpr ⟨hs, ht⟩))
    have hrepr_t : ∀ x : X, t x =
        ∑ p ∈ P, p.2 * TINT_DEF_00024_indicator (s.fiber p.1 ∩ t.fiber p.2) x := by
      intro x
      have hs : s x ∈ s.canonicalValues := s.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
      have ht : t x ∈ t.canonicalValues := t.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
      rw [Finset.sum_eq_single (s x, t x)]
      · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_SimpleNNFun.fiber]
      · intro p _ hne
        have hnot : x ∉ s.fiber p.1 ∩ t.fiber p.2 := by
          rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
        simp [TINT_DEF_00024_indicator, hnot]
      · intro hnot; exact False.elim (hnot (Finset.mem_product.mpr ⟨hs, ht⟩))
    have hmeasP : ∀ p ∈ P, s.fiber p.1 ∩ t.fiber p.2 ∈ M.sets := fun p _ =>
      M.inter_mem (s.fiber_measurable p.1) (t.fiber_measurable p.2)
    rw [TINT_PRO_00031_repr_independent μ (s.add t) P (fun p => p.1 + p.2)
          (fun p => s.fiber p.1 ∩ t.fiber p.2)
          (fun p hp => add_nonneg (s.mem_canonicalValues_nonneg (Finset.mem_product.mp hp).1)
                                  (t.mem_canonicalValues_nonneg (Finset.mem_product.mp hp).2))
          hmeasP hrepr,
        TINT_PRO_00031_repr_independent μ s P Prod.fst (fun p => s.fiber p.1 ∩ t.fiber p.2)
          (fun p hp => s.mem_canonicalValues_nonneg (Finset.mem_product.mp hp).1)
          hmeasP hrepr_s,
        TINT_PRO_00031_repr_independent μ t P Prod.snd (fun p => s.fiber p.1 ∩ t.fiber p.2)
          (fun p hp => t.mem_canonicalValues_nonneg (Finset.mem_product.mp hp).2)
          hmeasP hrepr_t,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 := s.mem_canonicalValues_nonneg (Finset.mem_product.mp hp).1
    have h2 := t.mem_canonicalValues_nonneg (Finset.mem_product.mp hp).2
    rw [ofReal_of_nonneg (add_nonneg h1 h2), ofReal_of_nonneg h1, ofReal_of_nonneg h2,
      ← finite_add_finite, add_mul]
  · intro hle
    classical
    let P : Finset (ℝ × ℝ) := s.canonicalValues ×ˢ t.canonicalValues
    have hmeasP : ∀ p ∈ P, s.fiber p.1 ∩ t.fiber p.2 ∈ M.sets := fun p _ =>
      M.inter_mem (s.fiber_measurable p.1) (t.fiber_measurable p.2)
    have hrepr_s : ∀ x : X, s x =
        ∑ p ∈ P, p.1 * TINT_DEF_00024_indicator (s.fiber p.1 ∩ t.fiber p.2) x := by
      intro x
      have hs : s x ∈ s.canonicalValues := s.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
      have ht : t x ∈ t.canonicalValues := t.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
      rw [Finset.sum_eq_single (s x, t x)]
      · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_SimpleNNFun.fiber]
      · intro p _ hne
        have hnot : x ∉ s.fiber p.1 ∩ t.fiber p.2 := by
          rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
        simp [TINT_DEF_00024_indicator, hnot]
      · intro hnot; exact False.elim (hnot (Finset.mem_product.mpr ⟨hs, ht⟩))
    have hrepr_t : ∀ x : X, t x =
        ∑ p ∈ P, p.2 * TINT_DEF_00024_indicator (s.fiber p.1 ∩ t.fiber p.2) x := by
      intro x
      have hs : s x ∈ s.canonicalValues := s.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
      have ht : t x ∈ t.canonicalValues := t.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
      rw [Finset.sum_eq_single (s x, t x)]
      · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_SimpleNNFun.fiber]
      · intro p _ hne
        have hnot : x ∉ s.fiber p.1 ∩ t.fiber p.2 := by
          rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
        simp [TINT_DEF_00024_indicator, hnot]
      · intro hnot; exact False.elim (hnot (Finset.mem_product.mpr ⟨hs, ht⟩))
    rw [TINT_PRO_00031_repr_independent μ s P Prod.fst (fun p => s.fiber p.1 ∩ t.fiber p.2)
          (fun p hp => s.mem_canonicalValues_nonneg (Finset.mem_product.mp hp).1)
          hmeasP hrepr_s,
        TINT_PRO_00031_repr_independent μ t P Prod.snd (fun p => s.fiber p.1 ∩ t.fiber p.2)
          (fun p hp => t.mem_canonicalValues_nonneg (Finset.mem_product.mp hp).2)
          hmeasP hrepr_t]
    refine sum_le_sum P fun p hp => ?_
    by_cases hne : (s.fiber p.1 ∩ t.fiber p.2).Nonempty
    · obtain ⟨x, hx1, hx2⟩ := hne
      have h12 : p.1 ≤ p.2 := by rw [← hx1, ← hx2]; exact hle x
      have h1 := s.mem_canonicalValues_nonneg (Finset.mem_product.mp hp).1
      have h2 := t.mem_canonicalValues_nonneg (Finset.mem_product.mp hp).2
      refine mul_le_mul' ?_ (le_refl _)
      rw [ofReal_of_nonneg h1, ofReal_of_nonneg h2]
      exact h12
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, μ.empty, mul_zero, mul_zero]

/-- `TINT-PRO-00031` (Parte 3): La aplicación `ν_s(E) := ∫_E s dμ` es una medida sobre `(X, ℳ)`,
y por tanto satisface continuidad desde abajo para sucesiones crecientes de conjuntos medibles. -/
noncomputable def TINT_PRO_00031_inducedMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (s : TINT_DEF_00024_SimpleNNFun M) :
    TINT_DEF_00020_Measure M where
  toFun E := ∑ c ∈ s.canonicalValues, ofReal c * μ (s.fiber c ∩ E)
  empty := by
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [μ.empty]
  iUnion_disjoint E hE hdisj := by
    have hstep1 : ∀ c ∈ s.canonicalValues,
        ofReal c * μ (s.fiber c ∩ ⋃ n, E n) =
          TINT_DEF_00016_extSeries (fun n => ofReal c * μ (s.fiber c ∩ E n)) := by
      intro c _
      rw [Set.inter_iUnion]
      have hd : Pairwise (Disjoint on fun n => s.fiber c ∩ E n) := by
        intro i j hij
        dsimp only [Function.onFun]
        exact (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
      rw [μ.iUnion_disjoint _ (fun n => M.inter_mem (s.fiber_measurable c) (hE n)) hd,
        ← TINT_THM_00022_mul_const]
    rw [Finset.sum_congr rfl hstep1, TINT_THM_00022_finset_sum_extSeries]

theorem TINT_PRO_00031_inducedMeasure_spec {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (s : TINT_DEF_00024_SimpleNNFun M) :
    (∀ (E : Set X) (hE : E ∈ M.sets),
      TINT_PRO_00031_inducedMeasure μ s E = TINT_DEF_00025_simpleIntegralOn μ hE s) ∧
    (∀ (E : ℕ → Set X) (hE : ∀ n, E n ∈ M.sets), Monotone E →
      TINT_DEF_00025_simpleIntegralOn μ (M.iUnion_mem E hE) s =
        TINT_PRO_00023_nnSup (Set.range fun n =>
          TINT_DEF_00025_simpleIntegralOn μ (hE n) s)) := by
  have heq : ∀ (E : Set X) (hE : E ∈ M.sets),
      TINT_PRO_00031_inducedMeasure μ s E = TINT_DEF_00025_simpleIntegralOn μ hE s := fun E hE =>
    (TINT_PRO_00031_simpleIntegralOn_eq μ hE s).symm
  refine ⟨heq, fun E hE hmono => ?_⟩
  rw [← heq (⋃ n, E n) (M.iUnion_mem E hE),
    TINT_PRO_00026_continuity_from_below (TINT_PRO_00031_inducedMeasure μ s) E hE hmono]
  congr 1
  ext v
  simp only [Set.mem_range]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, (heq (E n) (hE n)).symm⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, heq (E n) (hE n)⟩

/-! ### `TINT-DEF-00026` (§6.3.3) y `TINT-DEF-00027` (§6.3.4): Integral en Etapa 2 y `μ`-c.t.p. -/

/-- `TINT-DEF-00026`: Integral de Lebesgue en Etapa 2 para `f : X → [0, +∞]`:
`∫_X f dμ := sup { ∫_X s dμ | s simple medible, 0 ≤ s ≤ f }`. -/
noncomputable def TINT_DEF_00026_nnIntegral {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : X → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnSup
    { v | ∃ s : TINT_DEF_00024_SimpleNNFun M,
        (∀ x, s.toNNFun x ≤ f x) ∧ v = TINT_DEF_00025_simpleIntegral μ s }

/-- `TINT-DEF-00026`: Integral de `f : X → [0, +∞]` sobre un subconjunto `E ⊆ X`:
`∫_E f dμ := ∫_X (f · 1_E) dμ`. -/
noncomputable def TINT_DEF_00026_nnIntegralOn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (E : Set X) (f : X → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00015_NNExtReal :=
  TINT_DEF_00026_nnIntegral μ (fun x => f x * TINT_DEF_00024_nnIndicator E x)

/-- `TINT-DEF-00027`: Propiedad válida `μ`-en casi todo punto (`μ`-c.t.p.): existe una
envoltura medible `N ∈ ℳ` con `μ(N) = 0` tal que `P x` vale para todo `x ∉ N`
(válido incluso si `(X, ℳ, μ)` no es completo, `DQA-13`). -/
def TINT_DEF_00027_AlmostEverywhere {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (P : X → Prop) : Prop :=
  ∃ N ∈ M.sets, μ N = 0 ∧ ∀ x, x ∉ N → P x

lemma ae_of_all {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} (μ : TINT_DEF_00020_Measure M)
    {P : X → Prop} (h : ∀ x, P x) : TINT_DEF_00027_AlmostEverywhere μ P :=
  ⟨∅, M.empty_mem, μ.empty, fun x _ => h x⟩

lemma ae_mono {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {μ : TINT_DEF_00020_Measure M}
    {P Q : X → Prop} (hP : TINT_DEF_00027_AlmostEverywhere μ P) (hPQ : ∀ x, P x → Q x) :
    TINT_DEF_00027_AlmostEverywhere μ Q := by
  obtain ⟨N, hN, hN0, hNP⟩ := hP
  exact ⟨N, hN, hN0, fun x hx => hPQ x (hNP x hx)⟩

lemma ae_and {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {μ : TINT_DEF_00020_Measure M}
    {P Q : X → Prop} (hP : TINT_DEF_00027_AlmostEverywhere μ P)
    (hQ : TINT_DEF_00027_AlmostEverywhere μ Q) :
    TINT_DEF_00027_AlmostEverywhere μ (fun x => P x ∧ Q x) := by
  obtain ⟨N₁, hN₁, h0₁, h1⟩ := hP
  obtain ⟨N₂, hN₂, h0₂, h2⟩ := hQ
  have h0 : μ (N₁ ∪ N₂) = 0 := by
    have hsub := TINT_PRO_00026_countable_subadditivity μ
      (fun n => if n = 0 then N₁ else if n = 1 then N₂ else ∅)
      (fun n => by split_ifs <;> first | exact hN₁ | exact hN₂ | exact M.empty_mem)
    have hU : N₁ ∪ N₂ = ⋃ n : ℕ, (if n = 0 then N₁ else if n = 1 then N₂ else ∅) := by
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (hx | hx)
        · exact ⟨0, by simpa⟩
        · exact ⟨1, by simpa⟩
      · rintro ⟨n, hn⟩
        by_cases h0 : n = 0
        · left; simpa [h0] using hn
        · by_cases h1 : n = 1
          · right; simpa [h0, h1] using hn
          · simp [h0, h1] at hn
    rw [← hU] at hsub
    have hser0 : TINT_DEF_00016_extSeries
        (fun n => μ (if n = 0 then N₁ else if n = 1 then N₂ else ∅)) = 0 := by
      rw [extSeries_eq_finset_sum_of_vanish (m := 2) (fun n hn => by
        have h1 : n ≠ 0 := by omega
        have h2 : n ≠ 1 := by omega
        simp [h1, h2, μ.empty])]
      simp [Finset.sum_range_succ, h0₁, h0₂]
    rw [hser0] at hsub
    exact le_antisymm hsub (zero_le _)
  exact ⟨N₁ ∪ N₂, M.union_mem hN₁ hN₂, h0, fun x hx =>
    ⟨h1 x (fun h => hx (Or.inl h)), h2 x (fun h => hx (Or.inr h))⟩⟩

/-! ### `TINT-PRO-00032` (§6.3.5): Propiedades básicas de la Etapa 2, Markov e invariancia c.t.p. -/

/-- `TINT-PRO-00032` (Parte 1): Consistencia exacta de la Etapa 2 con la Etapa 1. -/
theorem TINT_PRO_00032_consistent_simple {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (s : TINT_DEF_00024_SimpleNNFun M) :
    TINT_DEF_00026_nnIntegral μ s.toNNFun = TINT_DEF_00025_simpleIntegral μ s := by
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_
    rintro _ ⟨t, htle, rfl⟩
    exact (TINT_PRO_00031_linearity_and_mono μ t s).2.2 fun x => htle x
  · exact le_nnSup ⟨s, fun _ => le_refl _, rfl⟩

/-- Auxiliar: `sup(c · A) = c · sup(A)` en `[0, +∞]` para `c ∈ (0, +∞)`. -/
lemma nnSup_mul_pos {A : Set TINT_DEF_00015_NNExtReal} {c : ℝ} (hc : 0 < c) :
    TINT_PRO_00023_nnSup { v | ∃ a ∈ A, v = ofReal c * a } =
      ofReal c * TINT_PRO_00023_nnSup A := by
  have hc0 : 0 ≤ c := le_of_lt hc
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact mul_le_mul' (le_refl _) (le_nnSup ha)
  · set S := TINT_PRO_00023_nnSup { v | ∃ a ∈ A, v = ofReal c * a }
    have hinv_le : TINT_PRO_00023_nnSup A ≤ ofReal c⁻¹ * S := by
      refine nnSup_le fun a ha => ?_
      have h1 : ofReal c * a ≤ S := le_nnSup ⟨a, ha, rfl⟩
      have h2 := mul_le_mul' (le_refl (ofReal c⁻¹)) h1
      have hcancel : ofReal c⁻¹ * (ofReal c * a) = a := by
        rw [← mul_assoc, ofReal_of_nonneg (le_of_lt hcinv), ofReal_of_nonneg hc0,
          finite_mul_finite]
        have hEq : finite (c⁻¹ * c) (mul_nonneg (le_of_lt hcinv) hc0) = 1 :=
          ext_finite (inv_mul_cancel₀ (ne_of_gt hc))
        rw [hEq, one_mul]
      rwa [hcancel] at h2
    calc ofReal c * TINT_PRO_00023_nnSup A
        ≤ ofReal c * (ofReal c⁻¹ * S) := mul_le_mul' (le_refl _) hinv_le
      _ = S := by
          rw [← mul_assoc, ofReal_of_nonneg hc0, ofReal_of_nonneg (le_of_lt hcinv),
            finite_mul_finite]
          have hEq : finite (c * c⁻¹) (mul_nonneg hc0 (le_of_lt hcinv)) = 1 :=
            ext_finite (mul_inv_cancel₀ (ne_of_gt hc))
          rw [hEq, one_mul]

/-- `TINT-PRO-00032` (Parte 2): Monotonía en funciones y en conjuntos, homogeneidad no negativa
y anulación sobre conjuntos de medida cero. -/
theorem TINT_PRO_00032_mono_homog_null {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f g : X → TINT_DEF_00015_NNExtReal) :
    ((∀ x, f x ≤ g x) → TINT_DEF_00026_nnIntegral μ f ≤ TINT_DEF_00026_nnIntegral μ g) ∧
    (∀ (A B : Set X), A ⊆ B →
      TINT_DEF_00026_nnIntegralOn μ A f ≤ TINT_DEF_00026_nnIntegralOn μ B f) ∧
    (∀ (c : ℝ), 0 ≤ c →
      TINT_DEF_00026_nnIntegral μ (fun x => ofReal c * f x) =
        ofReal c * TINT_DEF_00026_nnIntegral μ f) ∧
    (∀ (E : Set X), E ∈ M.sets → μ E = 0 → TINT_DEF_00026_nnIntegralOn μ E f = 0) := by
  have hmono : (∀ x, f x ≤ g x) →
      TINT_DEF_00026_nnIntegral μ f ≤ TINT_DEF_00026_nnIntegral μ g := by
    intro hle
    refine nnSup_mono ?_
    rintro v ⟨s, hsle, rfl⟩
    exact ⟨s, fun x => le_trans (hsle x) (hle x), rfl⟩
  refine ⟨hmono, ?_, ?_, ?_⟩
  · intro A B hAB
    refine nnSup_mono ?_
    rintro v ⟨s, hsle, rfl⟩
    refine ⟨s, fun x => le_trans (hsle x) (mul_le_mul' (le_refl (f x)) ?_), rfl⟩
    unfold TINT_DEF_00024_nnIndicator
    by_cases hxA : x ∈ A
    · rw [if_pos hxA, if_pos (hAB hxA)]
    · rw [if_neg hxA]; exact zero_le _
  · intro c hc
    by_cases hc0 : c = 0
    · subst hc0
      have h0 : ofReal (0 : ℝ) = 0 := ofReal_of_nonneg (le_refl 0)
      rw [h0, zero_mul]
      refine le_antisymm ?_ (zero_le _)
      refine nnSup_le ?_
      rintro _ ⟨s, hsle, rfl⟩
      have hs0 : ∀ x, s x = 0 := fun x => by
        have h1 := hsle x
        dsimp only at h1
        rw [zero_mul] at h1
        have h2 : s x ≤ 0 := h1
        exact le_antisymm h2 (s.nonneg x)
      have hEq : TINT_DEF_00025_simpleIntegral μ s = 0 := by
        unfold TINT_DEF_00025_simpleIntegral
        refine Finset.sum_eq_zero fun r hr => ?_
        obtain ⟨x, rfl⟩ := s.finite_range.mem_toFinset.mp hr
        rw [hs0 x, h0, zero_mul]
      exact le_of_eq hEq
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hcinv : 0 ≤ c⁻¹ := le_of_lt (inv_pos.mpr hcpos)
      unfold TINT_DEF_00026_nnIntegral
      rw [← nnSup_mul_pos hcpos]
      congr 1
      ext v
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨s, hsle, rfl⟩
        refine ⟨TINT_DEF_00025_simpleIntegral μ (s.smul c⁻¹ hcinv), ⟨s.smul c⁻¹ hcinv, ?_, rfl⟩, ?_⟩
        · intro x
          have h1 := mul_le_mul' (le_refl (ofReal c⁻¹)) (hsle x)
          have hL : ofReal c⁻¹ * s.toNNFun x = (s.smul c⁻¹ hcinv).toNNFun x := by
            unfold TINT_DEF_00024_SimpleNNFun.toNNFun TINT_DEF_00024_SimpleNNFun.smul
            rw [ofReal_of_nonneg hcinv, finite_mul_finite]
          have hR : ofReal c⁻¹ * (ofReal c * f x) = f x := by
            rw [← mul_assoc, ofReal_of_nonneg hcinv, ofReal_of_nonneg hc, finite_mul_finite]
            have hEq : finite (c⁻¹ * c) (mul_nonneg hcinv hc) = 1 :=
              ext_finite (inv_mul_cancel₀ hc0)
            rw [hEq, one_mul]
          rwa [hL, hR] at h1
        · have hback : TINT_DEF_00025_simpleIntegral μ s =
              ofReal c * (ofReal c⁻¹ * TINT_DEF_00025_simpleIntegral μ s) := by
            rw [← mul_assoc, ofReal_of_nonneg hc, ofReal_of_nonneg hcinv, finite_mul_finite]
            have hEq : finite (c * c⁻¹) (mul_nonneg hc hcinv) = 1 :=
              ext_finite (mul_inv_cancel₀ hc0)
            rw [hEq, one_mul]
          have hsm : TINT_DEF_00025_simpleIntegral μ (s.smul c⁻¹ hcinv) =
              ofReal c⁻¹ * TINT_DEF_00025_simpleIntegral μ s :=
            (TINT_PRO_00031_linearity_and_mono μ s s).1 c⁻¹ hcinv
          rw [hsm]
          exact hback
      · rintro ⟨_, ⟨s, hsle, rfl⟩, rfl⟩
        refine ⟨s.smul c hc, ?_, ?_⟩
        · intro x
          have h1 := mul_le_mul' (le_refl (ofReal c)) (hsle x)
          have hL : ofReal c * s.toNNFun x = (s.smul c hc).toNNFun x := by
            unfold TINT_DEF_00024_SimpleNNFun.toNNFun TINT_DEF_00024_SimpleNNFun.smul
            rw [ofReal_of_nonneg hc, finite_mul_finite]
          rwa [hL] at h1
        · exact ((TINT_PRO_00031_linearity_and_mono μ s s).1 c hc).symm
  · intro E hE hE0
    refine le_antisymm ?_ (zero_le _)
    refine nnSup_le ?_
    rintro _ ⟨s, hsle, rfl⟩
    have hzero : TINT_DEF_00025_simpleIntegral μ s = 0 := by
      unfold TINT_DEF_00025_simpleIntegral
      refine Finset.sum_eq_zero fun r hr => ?_
      by_cases hr0 : r = 0
      · subst hr0; rw [ofReal_of_nonneg (le_refl 0)]; exact zero_mul _
      · have hsub : s.fiber r ⊆ E := by
          intro x hx
          by_contra hxE
          have hle := hsle x
          dsimp only at hle
          unfold TINT_DEF_00024_nnIndicator at hle
          rw [if_neg hxE, mul_zero] at hle
          have hrle : r ≤ 0 := by
            change s x ≤ 0 at hle
            rwa [hx] at hle
          exact hr0 (le_antisymm hrle (s.mem_canonicalValues_nonneg hr))
        have hmu0 : μ (s.fiber r) = 0 :=
          le_antisymm (hE0 ▸ (TINT_PRO_00026_mono_and_sdiff μ (s.fiber_measurable r) hE hsub).2.1)
            (zero_le _)
        rw [hmu0, mul_zero]
    exact le_of_eq hzero

/-- `TINT-PRO-00032` (Parte 3): Desigualdad de Markov para toda función medible no negativa
y todo umbral `t > 0`. -/
theorem TINT_PRO_00032_markov {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable M f) {t : ℝ} (ht : 0 < t) :
    let Et : Set X := { x : X | finite t (le_of_lt ht) ≤ f x }
    Et ∈ M.sets ∧
    ofReal t * μ Et ≤ TINT_DEF_00026_nnIntegral μ f ∧
    μ Et ≤ ofReal (1 / t) * TINT_DEF_00026_nnIntegral μ f := by
  intro Et
  have hEt_meas : Et ∈ M.sets := by
    have hEq : Et = { x : X | TINT_DEF_00015_ExtReal.finite t ≤ (f x).toExtReal } := by
      ext x; simp only [Et, Set.mem_setOf_eq]; cases f x <;> rfl
    rw [hEq]
    exact (TINT_PRO_00029_ray_equivalences M _).1.mp hf t
  let s : TINT_DEF_00024_SimpleNNFun M :=
    TINT_DEF_00024_SimpleNNFun.ofFinsetSum ({0} : Finset ℕ) (fun _ => t) (fun _ => Et)
      (fun _ _ => le_of_lt ht) (fun _ _ => hEt_meas)
  have hsle : ∀ x, s.toNNFun x ≤ f x := by
    intro x
    by_cases hx : x ∈ Et
    · have hev : s x = t := by
        change (∑ _ ∈ ({0} : Finset ℕ), t * TINT_DEF_00024_indicator Et x) = t
        simp [TINT_DEF_00024_indicator, hx]
      have h1 : s.toNNFun x = finite t (le_of_lt ht) := ext_finite hev
      rw [h1]; exact hx
    · have hev : s x = 0 := by
        change (∑ _ ∈ ({0} : Finset ℕ), t * TINT_DEF_00024_indicator Et x) = 0
        simp [TINT_DEF_00024_indicator, hx]
      have h1 : s.toNNFun x = 0 := ext_finite hev
      rw [h1]; exact zero_le _
  have hs_int : TINT_DEF_00025_simpleIntegral μ s = ofReal t * μ Et := by
    have h := TINT_PRO_00031_repr_independent μ s ({0} : Finset ℕ) (fun _ => t) (fun _ => Et)
      (fun _ _ => le_of_lt ht) (fun _ _ => hEt_meas) (fun _ => rfl)
    simpa using h
  have h1 : ofReal t * μ Et ≤ TINT_DEF_00026_nnIntegral μ f := by
    rw [← hs_int]
    exact le_nnSup ⟨s, hsle, rfl⟩
  have h2 : μ Et ≤ ofReal (1 / t) * TINT_DEF_00026_nnIntegral μ f := by
    have hmul := mul_le_mul' (le_refl (ofReal (1 / t))) h1
    rw [← mul_assoc] at hmul
    have hcancel : ofReal (1 / t) * ofReal t = 1 := by
      rw [ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / t),
        ofReal_of_nonneg (le_of_lt ht), finite_mul_finite]
      exact ext_finite (by field_simp [ne_of_gt ht])
    rwa [hcancel, one_mul] at hmul
  exact ⟨hEt_meas, h1, h2⟩

/-- `TINT-PRO-00032` (Parte 4): Caracterización de integral nula y finitud `μ`-c.t.p. -/
theorem TINT_PRO_00032_zero_and_finite_ae {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable M f) :
    (TINT_DEF_00026_nnIntegral μ f = 0 ↔
      TINT_DEF_00027_AlmostEverywhere μ (fun x => f x = 0)) ∧
    (TINT_DEF_00026_nnIntegral μ f < posInf →
      TINT_DEF_00027_AlmostEverywhere μ (fun x => f x < posInf)) := by
  constructor
  · constructor
    · intro h0
      let E : ℕ → Set X := fun k =>
        { x : X | finite (1 / ((k : ℝ) + 1)) (by positivity) ≤ f x }
      have hE_meas : ∀ k, E k ∈ M.sets := fun k =>
        (TINT_PRO_00032_markov μ hf (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).1
      have hE_null : ∀ k, μ (E k) = 0 := fun k => by
        have hm := (TINT_PRO_00032_markov μ hf (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).2.2
        rw [h0, mul_zero] at hm
        exact le_antisymm hm (zero_le _)
      refine ⟨⋃ k, E k, M.iUnion_mem E hE_meas, ?_, ?_⟩
      · have hsub := TINT_PRO_00026_countable_subadditivity μ E hE_meas
        have hser : TINT_DEF_00016_extSeries (fun k => μ (E k)) = 0 := by
          simp_rw [hE_null]
          exact TINT_DEF_00016_extSeries_zero
        rw [hser] at hsub
        exact le_antisymm hsub (zero_le _)
      · intro x hx
        by_contra hne
        have hpos : (0 : TINT_DEF_00015_NNExtReal) < f x :=
          lt_of_le_of_ne (zero_le (f x)) (Ne.symm hne)
        cases hfx : f x with
        | posInf =>
          exact hx (Set.mem_iUnion.mpr ⟨0, by simp [E, hfx]⟩)
        | finite r hr =>
          rw [hfx] at hpos
          have hrpos : 0 < r := hpos
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hrpos
          refine hx (Set.mem_iUnion.mpr ⟨k, ?_⟩)
          simp only [E, Set.mem_setOf_eq, hfx]
          exact le_of_lt hk
    · rintro ⟨N, hN, hN0, hNP⟩
      have hEq : f = fun x => f x * TINT_DEF_00024_nnIndicator N x := by
        ext x
        unfold TINT_DEF_00024_nnIndicator
        by_cases hxN : x ∈ N
        · rw [if_pos hxN, mul_one]
        · rw [if_neg hxN, mul_zero, hNP x hxN]
      rw [hEq]
      exact (TINT_PRO_00032_mono_homog_null μ f f).2.2.2 N hN hN0
  · intro hfin
    let Einf : Set X := { x : X | f x = posInf }
    have hEinf_meas : Einf ∈ M.sets := by
      have hEq : Einf = { x : X | (f x).toExtReal = .posInf } := by
        ext x; simp only [Einf, Set.mem_setOf_eq]; cases f x <;> simp [toExtReal]
      rw [hEq]
      exact (((TINT_PRO_00029_borel_characterization M).1 _).mp hf).2.1
    obtain ⟨I, hI, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
    have hbound : ∀ k : ℕ, μ Einf ≤ ofReal (I / ((k : ℝ) + 1)) := by
      intro k
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hm := TINT_PRO_00032_markov μ hf hkpos
      have hsub : Einf ⊆ { x : X | finite ((k : ℝ) + 1) (le_of_lt hkpos) ≤ f x } := fun x hx => by
        simp only [Einf, Set.mem_setOf_eq] at hx
        simp [hx]
      have hle := le_trans (TINT_PRO_00026_mono_and_sdiff μ hEinf_meas hm.1 hsub).2.1 hm.2.2
      rw [hIeq, ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)),
        finite_mul_finite] at hle
      have hEq : finite (1 / ((k : ℝ) + 1) * I) (mul_nonneg (by positivity) hI) =
          ofReal (I / ((k : ℝ) + 1)) := by
        rw [ofReal_of_nonneg (div_nonneg hI (le_of_lt hkpos))]
        exact ext_finite (by ring)
      rwa [hEq] at hle
    have hmu_fin : μ Einf < posInf :=
      lt_of_le_of_lt (hbound 0) (finite_lt_posInf _ _)
    obtain ⟨r, hr, hrEq⟩ := (lt_posInf_iff_exists_finite _).mp hmu_fin
    have hr0 : r = 0 := by
      refine le_antisymm ?_ hr
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (I / ε)
      have h1 := hbound k
      rw [hrEq, ofReal_of_nonneg (div_nonneg hI (by positivity))] at h1
      have hrk : r ≤ I / ((k : ℝ) + 1) := h1
      have h2 : I / ((k : ℝ) + 1) ≤ ε := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have h3 : I < ε * (k : ℝ) := by
          have := (div_lt_iff₀ hε).mp hk; linarith
        nlinarith
      linarith
    refine ⟨Einf, hEinf_meas, ?_, fun x hx => ?_⟩
    · rw [hrEq]; exact ext_finite hr0
    · exact ne_posInf_iff_lt_posInf.mp hx

/-- `TINT-PRO-00032` (Parte 5): Invariancia y monotonía bajo modificaciones `μ`-c.t.p. -/
theorem TINT_PRO_00032_ae_invariance {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f g : X → TINT_DEF_00015_NNExtReal} :
    (TINT_DEF_00027_AlmostEverywhere μ (fun x => f x ≤ g x) →
      TINT_DEF_00026_nnIntegral μ f ≤ TINT_DEF_00026_nnIntegral μ g) ∧
    (TINT_DEF_00027_AlmostEverywhere μ (fun x => f x = g x) →
      TINT_DEF_00026_nnIntegral μ f = TINT_DEF_00026_nnIntegral μ g) := by
  have hle_ae : ∀ {u v : X → TINT_DEF_00015_NNExtReal},
      TINT_DEF_00027_AlmostEverywhere μ (fun x => u x ≤ v x) →
      TINT_DEF_00026_nnIntegral μ u ≤ TINT_DEF_00026_nnIntegral μ v := by
    intro u v
    rintro ⟨N, hN, hN0, hle⟩
    refine nnSup_le ?_
    rintro _ ⟨s, hsle, rfl⟩
    let s' := s.restrict (M.compl_mem hN)
    have hs'_le : ∀ x, s'.toNNFun x ≤ v x := by
      intro x
      by_cases hxN : x ∈ N
      · have h0 : s' x = 0 := by
          change s x * TINT_DEF_00024_indicator Nᶜ x = 0
          simp [TINT_DEF_00024_indicator, hxN]
        have h1 : s'.toNNFun x = 0 := ext_finite h0
        rw [h1]; exact zero_le _
      · have hEq : s' x = s x := by
          change s x * TINT_DEF_00024_indicator Nᶜ x = s x
          simp [TINT_DEF_00024_indicator, hxN]
        have h1 : s'.toNNFun x = s.toNNFun x := ext_finite hEq
        rw [h1]; exact le_trans (hsle x) (hle x hxN)
    have hEq_int : TINT_DEF_00025_simpleIntegral μ s = TINT_DEF_00025_simpleIntegral μ s' := by
      have h1 : TINT_DEF_00025_simpleIntegral μ s' =
          ∑ c ∈ s.canonicalValues, ofReal c * μ (s.fiber c ∩ Nᶜ) :=
        TINT_PRO_00031_simpleIntegralOn_eq μ (M.compl_mem hN) s
      rw [h1]
      unfold TINT_DEF_00025_simpleIntegral
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      have hsplit : s.fiber c = (s.fiber c ∩ Nᶜ) ∪ (s.fiber c ∩ N) := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      have hdisj : Disjoint (s.fiber c ∩ Nᶜ) (s.fiber c ∩ N) := by
        rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h1 h2
      have hnull : μ (s.fiber c ∩ N) = 0 :=
        le_antisymm (hN0 ▸ (TINT_PRO_00026_mono_and_sdiff μ
          (M.inter_mem (s.fiber_measurable c) hN) hN Set.inter_subset_right).2.1) (zero_le _)
      conv_lhs => rw [hsplit]
      rw [TINT_PRO_00026_union_disjoint μ (M.inter_mem (s.fiber_measurable c) (M.compl_mem hN))
        (M.inter_mem (s.fiber_measurable c) hN) hdisj, hnull, add_zero]
    rw [hEq_int]
    exact le_nnSup ⟨s', hs'_le, rfl⟩
  exact ⟨hle_ae, fun heq =>
    le_antisymm (hle_ae (ae_mono heq fun _ h => le_of_eq h))
                (hle_ae (ae_mono heq fun _ h => le_of_eq h.symm))⟩

end TratadoIntegracion.Chapter6.LebesgueIntegralNN
