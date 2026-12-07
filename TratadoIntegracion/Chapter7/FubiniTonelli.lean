import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter7.ExtensionCompletion
import TratadoIntegracion.Chapter7.ProductMeasure

/-!
# Capítulo 7, Sección 7.4 — Teoremas de Tonelli (1909) y Fubini (1907), versión completada y contraejemplos críticos

Certificación en nivel `lean-structural` de los cinco resultados de §7.4 de `TINT-C07 v1.0.0`:

- `TINT-THM-00037` (§7.4.1, `choice-use: none`): Teorema de Tonelli (1909) para funciones
  `(ℳ ⊗ 𝒩)`-medibles no negativas sobre el producto de espacios `σ`-finitos.
- `TINT-THM-00038` (§7.4.2, `choice-use: none`): Teorema de Fubini (1907) para funciones
  `f ∈ ℒ¹(X × Y, ℳ ⊗ 𝒩, μ ⊗ ν)` con conjuntos excepcionales medibles nulos `N_X, N_Y`.
- `TINT-COR-00011` (§7.4.3, `choice-use: AC_omega`): Aproximación `c.t.p.` por funciones
  `(ℳ ⊗ 𝒩)`-medibles (con `h := h⁺ 1_{Nᶜ} - h⁻ 1_{Nᶜ}` libre de `∞ - ∞`) y teoremas de
  Tonelli y Fubini para la medida producto completada `μ ⊗ ν̄` cuando ambos factores son
  completos y `σ`-finitos.
- `TINT-CEX-00017` (§7.4.4, `choice-use: AC_omega`): Fracaso de Tonelli y Fubini sin
  `σ`-finitud en la diagonal `Δ ⊆ [0, 1]²` bajo `λ₁ × #` (con `Δ = ⋂_k ⋃_j [j/k, (j+1)/k]²`).
- `TINT-CEX-00018` (§7.4.5, `choice-use: none`): Fracaso de Fubini sin integrabilidad absoluta
  en la banda alternada `a(m, n)` sobre `(ℕ × ℕ, 𝒫(ℕ) ⊗ 𝒫(ℕ), # ⊗ #)`.

Ningún resultado de este módulo invoca la hoja aislada `TINT-CEX-00019` (`choice-use: AC`).
Sin importaciones de teoría de la medida, reales extendidos preconstruidos ni integración
de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter7.FubiniTonelli

open Function
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter7.ExtensionCompletion
open TratadoIntegracion.Chapter7.ProductMeasure

/-! ### `TINT-THM-00037` (§7.4.1, `choice-use: none`): Teorema de Tonelli (1909) -/

/-- Peldaño 2 de Tonelli: suma finita de funciones medibles no negativas. -/
private lemma nnMeasurable_finset_sum {X ι : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (I : Finset ι) (g : ι → X → TINT_DEF_00015_NNExtReal)
    (hg : ∀ i ∈ I, TINT_DEF_00023_NNMeasurable M (g i)) :
    TINT_DEF_00023_NNMeasurable M (fun x => ∑ i ∈ I, g i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using (show TINT_DEF_00023_NNMeasurable M (fun _ : X => (0 : TINT_DEF_00015_NNExtReal))
      from extMeasurable_const M (.finite 0))
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x :=
      funext fun x => Finset.sum_insert ha
    rw [hEq]
    exact nnMeasurable_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma nnIntegral_finset_sum {X ι : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (I : Finset ι) (g : ι → X → TINT_DEF_00015_NNExtReal)
    (hg : ∀ i ∈ I, TINT_DEF_00023_NNMeasurable M (g i)) :
    TINT_DEF_00026_nnIntegral μ (fun x => ∑ i ∈ I, g i x) =
      ∑ i ∈ I, TINT_DEF_00026_nnIntegral μ (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (TINT_PRO_00032_zero_and_finite_ae μ
      (show TINT_DEF_00023_NNMeasurable M (fun _ => 0) from extMeasurable_const M (.finite 0))).1.mpr
      (ae_of_all μ fun _ => rfl)
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x :=
      funext fun x => Finset.sum_insert ha
    rw [hEq, Finset.sum_insert ha,
      (TINT_COR_00007_add_and_linear μ (hg a (Finset.mem_insert_self a s))
        (nnMeasurable_finset_sum s g fun i hi => hg i (Finset.mem_insert_of_mem hi))).1,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

/-- Peldaño 2 de Tonelli para funciones simples `(ℳ ⊗ 𝒩)`-medibles no negativas. -/
private lemma tonelli_simple {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν)
    (s : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00031_productSigma M N)) :
    TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX s.toNNFun x)) ∧
    TINT_DEF_00023_NNMeasurable N (fun y => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY s.toNNFun y)) ∧
    TINT_DEF_00026_nnIntegral (TINT_THM_00036_productMeasure μ ν hμ hν) s.toNNFun =
      TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX s.toNNFun x)) ∧
    TINT_DEF_00026_nnIntegral (TINT_THM_00036_productMeasure μ ν hμ hν) s.toNNFun =
      TINT_DEF_00026_nnIntegral ν (fun y => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY s.toNNFun y)) := by
  have hval_nonneg : ∀ c ∈ s.canonicalValues, 0 ≤ c := fun c hc => by
    obtain ⟨p, rfl⟩ := s.finite_range.mem_toFinset.mp hc
    exact s.nonneg p
  -- Para cada `x`, `s_x` es simple `𝒩`-medible con `∫_Y s_x dν = ∑ c, ofReal c * ν((s.fiber c)_x)`
  have hsecX : ∀ x : X,
      TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX s.toNNFun x) =
        ∑ c ∈ s.canonicalValues, ofReal c * ν (TINT_DEF_00031_sectionX (s.fiber c) x) := by
    intro x
    let sx : TINT_DEF_00024_SimpleNNFun N := {
      toFun := fun y => s (x, y)
      nonneg := fun y => s.nonneg (x, y)
      measurable := (TINT_PRO_00035_section_fun_measurable M N s.measurable).1 x
      finite_range := s.finite_range.subset (by rintro _ ⟨y, rfl⟩; exact ⟨(x, y), rfl⟩)
    }
    have hsx_eq : sx.toNNFun = TINT_DEF_00031_funSectionX s.toNNFun x := rfl
    rw [← hsx_eq, TINT_PRO_00032_consistent_simple]
    have hrepr : ∀ y : Y, sx y = ∑ c ∈ s.canonicalValues,
        c * TINT_DEF_00024_indicator (TINT_DEF_00031_sectionX (s.fiber c) x) y := by
      intro y
      have hmem : s (x, y) ∈ s.canonicalValues := s.finite_range.mem_toFinset.mpr ⟨(x, y), rfl⟩
      rw [Finset.sum_eq_single (s (x, y))]
      · unfold TINT_DEF_00024_indicator TINT_DEF_00031_sectionX TINT_DEF_00024_SimpleNNFun.fiber
        simp [sx]
      · intro c _ hne
        unfold TINT_DEF_00024_indicator TINT_DEF_00031_sectionX TINT_DEF_00024_SimpleNNFun.fiber
        rw [if_neg (fun h => hne h.symm), mul_zero]
      · intro hnot; exact False.elim (hnot hmem)
    exact TINT_PRO_00031_repr_independent ν sx s.canonicalValues id
      (fun c => TINT_DEF_00031_sectionX (s.fiber c) x) hval_nonneg
      (fun c _ => (TINT_PRO_00035_section_set_measurable M N (s.fiber_measurable c)).1 x) hrepr
  have hsecY : ∀ y : Y,
      TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY s.toNNFun y) =
        ∑ c ∈ s.canonicalValues, ofReal c * μ (TINT_DEF_00031_sectionY (s.fiber c) y) := by
    intro y
    let sy : TINT_DEF_00024_SimpleNNFun M := {
      toFun := fun x => s (x, y)
      nonneg := fun x => s.nonneg (x, y)
      measurable := (TINT_PRO_00035_section_fun_measurable M N s.measurable).2 y
      finite_range := s.finite_range.subset (by rintro _ ⟨x, rfl⟩; exact ⟨(x, y), rfl⟩)
    }
    have hsy_eq : sy.toNNFun = TINT_DEF_00031_funSectionY s.toNNFun y := rfl
    rw [← hsy_eq, TINT_PRO_00032_consistent_simple]
    have hrepr : ∀ x : X, sy x = ∑ c ∈ s.canonicalValues,
        c * TINT_DEF_00024_indicator (TINT_DEF_00031_sectionY (s.fiber c) y) x := by
      intro x
      have hmem : s (x, y) ∈ s.canonicalValues := s.finite_range.mem_toFinset.mpr ⟨(x, y), rfl⟩
      rw [Finset.sum_eq_single (s (x, y))]
      · unfold TINT_DEF_00024_indicator TINT_DEF_00031_sectionY TINT_DEF_00024_SimpleNNFun.fiber
        simp [sy]
      · intro c _ hne
        unfold TINT_DEF_00024_indicator TINT_DEF_00031_sectionY TINT_DEF_00024_SimpleNNFun.fiber
        rw [if_neg (fun h => hne h.symm), mul_zero]
      · intro hnot; exact False.elim (hnot hmem)
    exact TINT_PRO_00031_repr_independent μ sy s.canonicalValues id
      (fun c => TINT_DEF_00031_sectionY (s.fiber c) y) hval_nonneg
      (fun c _ => (TINT_PRO_00035_section_set_measurable M N (s.fiber_measurable c)).2 y) hrepr
  have htermX_meas : ∀ c ∈ s.canonicalValues,
      TINT_DEF_00023_NNMeasurable M (fun x => ofReal c * ν (TINT_DEF_00031_sectionX (s.fiber c) x)) :=
    fun c _ => nnMeasurable_mul (extMeasurable_const M _)
      (TINT_THM_00036_section_measures_and_iterated μ ν hμ hν (s.fiber_measurable c)).1
  have htermY_meas : ∀ c ∈ s.canonicalValues,
      TINT_DEF_00023_NNMeasurable N (fun y => ofReal c * μ (TINT_DEF_00031_sectionY (s.fiber c) y)) :=
    fun c _ => nnMeasurable_mul (extMeasurable_const N _)
      (TINT_THM_00036_section_measures_and_iterated μ ν hμ hν (s.fiber_measurable c)).2.1
  have hIX_meas : TINT_DEF_00023_NNMeasurable M
      (fun x => TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX s.toNNFun x)) := by
    have hEq : (fun x => TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX s.toNNFun x)) =
        fun x => ∑ c ∈ s.canonicalValues, ofReal c * ν (TINT_DEF_00031_sectionX (s.fiber c) x) :=
      funext hsecX
    rw [hEq]
    exact nnMeasurable_finset_sum s.canonicalValues _ htermX_meas
  have hIY_meas : TINT_DEF_00023_NNMeasurable N
      (fun y => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY s.toNNFun y)) := by
    have hEq : (fun y => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY s.toNNFun y)) =
        fun y => ∑ c ∈ s.canonicalValues, ofReal c * μ (TINT_DEF_00031_sectionY (s.fiber c) y) :=
      funext hsecY
    rw [hEq]
    exact nnMeasurable_finset_sum s.canonicalValues _ htermY_meas
  refine ⟨hIX_meas, hIY_meas, ?_, ?_⟩
  · rw [TINT_PRO_00032_consistent_simple]
    unfold TINT_DEF_00025_simpleIntegral
    have hEq : (fun x => TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX s.toNNFun x)) =
        fun x => ∑ c ∈ s.canonicalValues, ofReal c * ν (TINT_DEF_00031_sectionX (s.fiber c) x) :=
      funext hsecX
    rw [hEq, nnIntegral_finset_sum μ s.canonicalValues _ htermX_meas]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [(TINT_PRO_00032_mono_homog_null μ
      (fun x => ν (TINT_DEF_00031_sectionX (s.fiber c) x))
      (fun x => ν (TINT_DEF_00031_sectionX (s.fiber c) x))).2.2.1 c (hval_nonneg c hc)]
    rfl
  · rw [TINT_PRO_00032_consistent_simple]
    unfold TINT_DEF_00025_simpleIntegral
    have hEq : (fun y => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY s.toNNFun y)) =
        fun y => ∑ c ∈ s.canonicalValues, ofReal c * μ (TINT_DEF_00031_sectionY (s.fiber c) y) :=
      funext hsecY
    rw [hEq, nnIntegral_finset_sum ν s.canonicalValues _ htermY_meas]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [(TINT_PRO_00032_mono_homog_null ν
      (fun y => μ (TINT_DEF_00031_sectionY (s.fiber c) y))
      (fun y => μ (TINT_DEF_00031_sectionY (s.fiber c) y))).2.2.1 c (hval_nonneg c hc)]
    rw [(TINT_THM_00036_productMeasure_spec μ ν hμ hν).1 (s.fiber c) (s.fiber_measurable c)]

/-- `TINT-THM-00037` (Teorema de Tonelli 1909, `choice-use: none`):
Para espacios `σ`-finitos `(X, ℳ, μ)` e `(Y, 𝒩, ν)` y toda función `(ℳ ⊗ 𝒩)`-medible
`f : X × Y → [0, +∞]`, las integrales parciales `x ↦ ∫_Y f(x, y) dν(y)` y
`y ↦ ∫_X f(x, y) dμ(x)` son medibles y sus integrales iteradas coinciden con
`∫_{X × Y} f d(μ ⊗ ν)` en `[0, +∞]`. -/
theorem TINT_THM_00037_tonelli {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν)
    {f : X × Y → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable (TINT_DEF_00031_productSigma M N) f) :
    TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX f x)) ∧
    TINT_DEF_00023_NNMeasurable N (fun y => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY f y)) ∧
    TINT_DEF_00026_nnIntegral (TINT_THM_00036_productMeasure μ ν hμ hν) f =
      TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX f x)) ∧
    TINT_DEF_00026_nnIntegral (TINT_THM_00036_productMeasure μ ν hμ hν) f =
      TINT_DEF_00026_nnIntegral ν (fun y => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY f y)) := by
  let s := TINT_THM_00028_dyadicApprox f hf
  have hs := TINT_THM_00028_simple_approximation f hf
  have hIY_sup : (fun x => TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX f x)) =
      nnSeqSup (fun k x => TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX (s k).toNNFun x)) := by
    ext x
    have hMCTx := (TINT_THM_00029_monotone_convergence ν
      (fun k => TINT_DEF_00031_funSectionX (s k).toNNFun x)
      (fun k => (section_nnMeasurable M N (s k).toNNFun_measurable).1 x)
      (fun k y => hs.2.1 k (x, y))).2
    have hsupx : nnSeqSup (fun k => TINT_DEF_00031_funSectionX (s k).toNNFun x) =
        TINT_DEF_00031_funSectionX f x := funext fun y => hs.2.2.2.1 (x, y)
    rw [hsupx] at hMCTx
    exact hMCTx
  have hIX_sup : (fun y => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY f y)) =
      nnSeqSup (fun k y => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY (s k).toNNFun y)) := by
    ext y
    have hMCTy := (TINT_THM_00029_monotone_convergence μ
      (fun k => TINT_DEF_00031_funSectionY (s k).toNNFun y)
      (fun k => (section_nnMeasurable M N (s k).toNNFun_measurable).2 y)
      (fun k x => hs.2.1 k (x, y))).2
    have hsupy : nnSeqSup (fun k => TINT_DEF_00031_funSectionY (s k).toNNFun y) =
        TINT_DEF_00031_funSectionY f y := funext fun x => hs.2.2.2.1 (x, y)
    rw [hsupy] at hMCTy
    exact hMCTy
  have hMCT_prod := (TINT_THM_00029_monotone_convergence
    (TINT_THM_00036_productMeasure μ ν hμ hν)
    (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) (fun k p => hs.2.1 k p)).2
  have hsup_prod : nnSeqSup (fun k => (s k).toNNFun) = f := funext hs.2.2.2.1
  rw [hsup_prod] at hMCT_prod
  have hMCT_X := TINT_THM_00029_monotone_convergence μ
    (fun k x => TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX (s k).toNNFun x))
    (fun k => (tonelli_simple μ ν hμ hν (s k)).1)
    (fun k x => (TINT_PRO_00032_mono_homog_null ν _ _).1 fun y => hs.2.1 k (x, y))
  have hMCT_Y := TINT_THM_00029_monotone_convergence ν
    (fun k y => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY (s k).toNNFun y))
    (fun k => (tonelli_simple μ ν hμ hν (s k)).2.1)
    (fun k y => (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => hs.2.1 k (x, y))
  rw [← hIY_sup] at hMCT_X
  rw [← hIX_sup] at hMCT_Y
  refine ⟨hMCT_X.1, hMCT_Y.1, ?_, ?_⟩
  · rw [hMCT_prod, hMCT_X.2]
    congr 1; ext v; simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (tonelli_simple μ ν hμ hν (s k)).2.2.1.symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, (tonelli_simple μ ν hμ hν (s k)).2.2.1⟩
  · rw [hMCT_prod, hMCT_Y.2]
    congr 1; ext v; simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (tonelli_simple μ ν hμ hν (s k)).2.2.2.symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, (tonelli_simple μ ν hμ hν (s k)).2.2.2⟩

/-! ### `TINT-THM-00038` (§7.4.2, `choice-use: none`): Teorema de Fubini (1907) -/

/-- Auxiliar: para cualquier función `NNMeasurable` `g`, `{x | g x = posInf} ∈ M.sets`. -/
private lemma nnPosInfSet_measurable {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {g : X → TINT_DEF_00015_NNExtReal} (hg : TINT_DEF_00023_NNMeasurable M g) :
    { x : X | g x = posInf } ∈ M.sets := by
  have hEq : { x : X | g x = posInf } = { x : X | (g x).toExtReal = .posInf } := by
    ext x; simp only [Set.mem_setOf_eq]
    cases g x <;> simp [TINT_DEF_00015_NNExtReal.toExtReal]
  rw [hEq]
  exact (((TINT_PRO_00029_borel_characterization M).1 (fun x => (g x).toExtReal)).mp hg).2.1

/-- `TINT-THM-00038` (Teorema de Fubini 1907, `choice-use: none`):
Para espacios `σ`-finitos `(X, ℳ, μ)` e `(Y, 𝒩, ν)` y `f ∈ ℒ¹(μ ⊗ ν)`:
(1) `N_X := {x | ∫_Y |f(x, y)| dν(y) = +∞} ∈ ℳ` con `μ(N_X) = 0` y `f_x ∈ ℒ¹(ν)` fuera de `N_X`;
(2) `I_Y(x) := ∫_Y f_x dν` en `X \ N_X` y `0` en `N_X` pertenece a `ℒ¹(μ)` (e igual para cualquier
extensión `ℳ`-medible que coincida fuera de `N_X`);
(3) lo mismo simétricamente para `N_Y` e `I_X`;
(4) `∫_{X × Y} f d(μ ⊗ ν) = ∫_X I_Y dμ = ∫_Y I_X dν`. -/
theorem TINT_THM_00038_fubini {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν)
    {f : X × Y → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable (TINT_THM_00036_productMeasure μ ν hμ hν) f) :
    let NX : Set X := { x | TINT_DEF_00026_nnIntegral ν (fun y => extAbs (f (x, y))) = posInf }
    let NY : Set Y := { y | TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f (x, y))) = posInf }
    let IY : X → ℝ := fun x =>
      if x ∈ NX then 0 else TINT_DEF_00028_l1Integral ν (TINT_DEF_00031_funSectionX f x)
    let IX : Y → ℝ := fun y =>
      if y ∈ NY then 0 else TINT_DEF_00028_l1Integral μ (TINT_DEF_00031_funSectionY f y)
    (NX ∈ M.sets ∧ μ NX = 0 ∧
      ∀ x ∉ NX, TINT_DEF_00028_L1Integrable ν (TINT_DEF_00031_funSectionX f x)) ∧
    (L1IntegrableR μ IY ∧
      ∀ IY' : X → TINT_DEF_00015_ExtReal, TINT_DEF_00023_ExtMeasurable M IY' →
        (∀ x ∉ NX, IY' x = .finite (IY x)) →
        TINT_DEF_00028_L1Integrable μ IY' ∧
        TINT_DEF_00028_l1Integral μ IY' = l1IntegralR μ IY) ∧
    (NY ∈ N.sets ∧ ν NY = 0 ∧
      ∀ y ∉ NY, TINT_DEF_00028_L1Integrable μ (TINT_DEF_00031_funSectionY f y)) ∧
    (L1IntegrableR ν IX ∧
      ∀ IX' : Y → TINT_DEF_00015_ExtReal, TINT_DEF_00023_ExtMeasurable N IX' →
        (∀ y ∉ NY, IX' y = .finite (IX y)) →
        TINT_DEF_00028_L1Integrable ν IX' ∧
        TINT_DEF_00028_l1Integral ν IX' = l1IntegralR ν IX) ∧
    TINT_DEF_00028_l1Integral (TINT_THM_00036_productMeasure μ ν hμ hν) f = l1IntegralR μ IY ∧
    TINT_DEF_00028_l1Integral (TINT_THM_00036_productMeasure μ ν hμ hν) f = l1IntegralR ν IX := by
  intro NX NY IY IX
  have hfm : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00031_productSigma M N) f := hf.1
  have habs_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00031_productSigma M N) (fun p => extAbs (f p)) :=
    (TINT_PRO_00030_algebra _ hfm hfm).2.2.2.1
  have hpos_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00031_productSigma M N) (fun p => extPosPart (f p)) :=
    (TINT_PRO_00030_algebra _ hfm hfm).2.2.2.2.1
  have hneg_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00031_productSigma M N) (fun p => extNegPart (f p)) :=
    (TINT_PRO_00030_algebra _ hfm hfm).2.2.2.2.2.1
  have habs_fin : TINT_DEF_00026_nnIntegral (TINT_THM_00036_productMeasure μ ν hμ hν)
      (fun p => extAbs (f p)) < posInf :=
    ((TINT_DEF_00028_l1Integrable_iff_abs _ f).mp hf).2
  have hT_abs := TINT_THM_00037_tonelli μ ν hμ hν habs_m
  have hT_pos := TINT_THM_00037_tonelli μ ν hμ hν hpos_m
  have hT_neg := TINT_THM_00037_tonelli μ ν hμ hν hneg_m
  -- Parte X
  let gX : X → TINT_DEF_00015_NNExtReal := fun x => TINT_DEF_00026_nnIntegral ν (fun y => extAbs (f (x, y)))
  let gXp : X → TINT_DEF_00015_NNExtReal := fun x => TINT_DEF_00026_nnIntegral ν (fun y => extPosPart (f (x, y)))
  let gXn : X → TINT_DEF_00015_NNExtReal := fun x => TINT_DEF_00026_nnIntegral ν (fun y => extNegPart (f (x, y)))
  have hTp_X : TINT_DEF_00026_nnIntegral μ gXp =
      TINT_DEF_00026_nnIntegral (TINT_THM_00036_productMeasure μ ν hμ hν) (fun p => extPosPart (f p)) :=
    hT_pos.2.2.1.symm
  have hTn_X : TINT_DEF_00026_nnIntegral μ gXn =
      TINT_DEF_00026_nnIntegral (TINT_THM_00036_productMeasure μ ν hμ hν) (fun p => extNegPart (f p)) :=
    hT_neg.2.2.1.symm
  have hNX_m : NX ∈ M.sets := nnPosInfSet_measurable hT_abs.1
  have hNX_0 : μ NX = 0 := by
    have hae := (TINT_PRO_00032_zero_and_finite_ae μ hT_abs.1).2 (hT_abs.2.2.1 ▸ habs_fin)
    obtain ⟨E0, hE0m, hE0z, hE0s⟩ := hae
    have hsub : NX ⊆ E0 := fun x hx => by
      by_contra hxE
      have hlt : gX x < posInf := hE0s x hxE
      have hEq : gX x = posInf := hx
      rw [hEq] at hlt
      exact lt_irrefl _ hlt
    exact le_antisymm (hE0z ▸ (TINT_PRO_00026_mono_and_sdiff μ hNX_m hE0m hsub).2.1) (zero_le _)
  have hfx_int : ∀ x ∉ NX, TINT_DEF_00028_L1Integrable ν (TINT_DEF_00031_funSectionX f x) := fun x hx => by
    rw [TINT_DEF_00028_l1Integrable_iff_abs]
    exact ⟨(TINT_PRO_00035_section_fun_measurable M N hfm).1 x, ne_posInf_iff_lt_posInf.mp hx⟩
  -- `hXp := gXp * 1_{NXᶜ}`, `hXn := gXn * 1_{NXᶜ}`
  let AX : Set X := NXᶜ
  have hAX_m : AX ∈ M.sets := M.compl_mem hNX_m
  let hXp : X → TINT_DEF_00015_NNExtReal := fun x => gXp x * TINT_DEF_00024_nnIndicator AX x
  let hXn : X → TINT_DEF_00015_NNExtReal := fun x => gXn x * TINT_DEF_00024_nnIndicator AX x
  have hXp_m : TINT_DEF_00023_NNMeasurable M hXp := nnMeasurable_mul hT_pos.1 (nnMeasurable_nnIndicator hAX_m)
  have hXn_m : TINT_DEF_00023_NNMeasurable M hXn := nnMeasurable_mul hT_neg.1 (nnMeasurable_nnIndicator hAX_m)
  have hXp_ae : TINT_DEF_00027_AlmostEverywhere μ (fun x => hXp x = gXp x) :=
    ⟨NX, hNX_m, hNX_0, fun x hx => by
      dsimp only [hXp, AX]; unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_compl hx), mul_one]⟩
  have hXn_ae : TINT_DEF_00027_AlmostEverywhere μ (fun x => hXn x = gXn x) :=
    ⟨NX, hNX_m, hNX_0, fun x hx => by
      dsimp only [hXn, AX]; unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_compl hx), mul_one]⟩
  have hXp_int : TINT_DEF_00026_nnIntegral μ hXp = TINT_DEF_00026_nnIntegral μ gXp :=
    (TINT_PRO_00032_ae_invariance μ).2 hXp_ae
  have hXn_int : TINT_DEF_00026_nnIntegral μ hXn = TINT_DEF_00026_nnIntegral μ gXn :=
    (TINT_PRO_00032_ae_invariance μ).2 hXn_ae
  have hXp_fin : ∀ x, hXp x < posInf := fun x => by
    dsimp only [hXp, AX]; unfold TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ NX
    · rw [if_neg (Set.notMem_compl_iff.mpr hx), mul_zero]; exact finite_lt_posInf 0 (le_refl 0)
    · rw [if_pos (Set.mem_compl hx), mul_one]; exact (hfx_int x hx).2.1
  have hXn_fin : ∀ x, hXn x < posInf := fun x => by
    dsimp only [hXn, AX]; unfold TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ NX
    · rw [if_neg (Set.notMem_compl_iff.mpr hx), mul_zero]; exact finite_lt_posInf 0 (le_refl 0)
    · rw [if_pos (Set.mem_compl hx), mul_one]; exact (hfx_int x hx).2.2
  have hIY_eq : ofRealFun IY =
      TINT_DEF_00028_l1Sub (fun x => (hXp x).toExtReal) (fun x => (hXn x).toExtReal) := by
    ext x
    obtain ⟨rp, hrp, hp⟩ := (lt_posInf_iff_exists_finite _).mp (hXp_fin x)
    obtain ⟨rn, hrn, hn⟩ := (lt_posInf_iff_exists_finite _).mp (hXn_fin x)
    dsimp only [TINT_DEF_00028_l1Sub, TINT_DEF_00028_l1Add, ofRealFun]
    rw [hp, hn]
    change TINT_DEF_00015_ExtReal.finite (IY x) = .finite (rp + -rn)
    congr 1
    have hrp' : rp = (hXp x).toReal := by rw [hp]; rfl
    have hrn' : rn = (hXn x).toReal := by rw [hn]; rfl
    rw [hrp', hrn', ← sub_eq_add_neg]
    dsimp only [IY, hXp, hXn, AX, TINT_DEF_00028_l1Integral]
    unfold TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ NX
    · rw [if_pos hx, if_neg (Set.notMem_compl_iff.mpr hx), mul_zero, mul_zero]; simp
    · rw [if_neg hx, if_pos (Set.mem_compl hx), mul_one, mul_one]; rfl
  have hXp_L1 : TINT_DEF_00028_L1Integrable μ (fun x => (hXp x).toExtReal) := by
    refine ⟨hXp_m, ?_, ?_⟩
    · have hp : (fun x => extPosPart (hXp x).toExtReal) = hXp := funext fun x => by
        cases hXp x with
        | finite r hr => exact ext_finite (by simp [max_eq_left hr])
        | posInf => rfl
      rw [hp, hXp_int, hTp_X]; exact hf.2.1
    · have hn : (fun x => extNegPart (hXp x).toExtReal) = fun _ => 0 := funext fun x => by
        cases hXp x with
        | finite r hr => exact ext_finite (by simp [max_eq_right (neg_nonpos.mpr hr)])
        | posInf => rfl
      rw [hn]
      have hz : TINT_DEF_00026_nnIntegral μ (fun _ => 0) = 0 :=
        (TINT_PRO_00032_zero_and_finite_ae μ
          (show TINT_DEF_00023_NNMeasurable M (fun _ => 0) from extMeasurable_const M (.finite 0))).1.mpr
          (ae_of_all μ fun _ => rfl)
      rw [hz]; exact finite_lt_posInf 0 (le_refl 0)
  have hXn_L1 : TINT_DEF_00028_L1Integrable μ (fun x => (hXn x).toExtReal) := by
    refine ⟨hXn_m, ?_, ?_⟩
    · have hp : (fun x => extPosPart (hXn x).toExtReal) = hXn := funext fun x => by
        cases hXn x with
        | finite r hr => exact ext_finite (by simp [max_eq_left hr])
        | posInf => rfl
      rw [hp, hXn_int, hTn_X]; exact hf.2.2
    · have hn : (fun x => extNegPart (hXn x).toExtReal) = fun _ => 0 := funext fun x => by
        cases hXn x with
        | finite r hr => exact ext_finite (by simp [max_eq_right (neg_nonpos.mpr hr)])
        | posInf => rfl
      rw [hn]
      have hz : TINT_DEF_00026_nnIntegral μ (fun _ => 0) = 0 :=
        (TINT_PRO_00032_zero_and_finite_ae μ
          (show TINT_DEF_00023_NNMeasurable M (fun _ => 0) from extMeasurable_const M (.finite 0))).1.mpr
          (ae_of_all μ fun _ => rfl)
      rw [hz]; exact finite_lt_posInf 0 (le_refl 0)
  have hnegXn := l1_smul μ hXn_L1 (-1)
  have hneg_eq : (fun x => -((hXn x).toExtReal)) = fun x => extSmul (-1) (hXn x).toExtReal := funext fun x => by
    dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    cases hXn x with
    | finite r hr =>
      show TINT_DEF_00015_ExtReal.finite (-r) = .finite ((-1 : ℝ) * r)
      congr 1; ring
    | posInf =>
      dsimp only [TINT_DEF_00015_NNExtReal.toExtReal]
      rw [if_neg (by norm_num : ¬ ((-1 : ℝ) > 0)), if_pos (by norm_num : (-1 : ℝ) < 0)]; rfl
  have hIY_L1_and_eq := l1_add μ hXp_L1 (hneg_eq ▸ hnegXn.1)
  have hIY_L1 : L1IntegrableR μ IY := by
    unfold L1IntegrableR; rw [hIY_eq]; exact hIY_L1_and_eq.1
  have hIY_val : TINT_DEF_00028_l1Integral (TINT_THM_00036_productMeasure μ ν hμ hν) f =
      l1IntegralR μ IY := by
    unfold l1IntegralR
    rw [hIY_eq]
    change TINT_DEF_00028_l1Integral (TINT_THM_00036_productMeasure μ ν hμ hν) f =
      TINT_DEF_00028_l1Integral μ (TINT_DEF_00028_l1Add (fun x => (hXp x).toExtReal) (fun x => -((hXn x).toExtReal)))
    rw [hIY_L1_and_eq.2, hneg_eq, hnegXn.2, l1Integral_of_nn, l1Integral_of_nn,
      hXp_int, hXn_int, hTp_X, hTn_X]
    unfold TINT_DEF_00028_l1Integral; ring
  have hIY_ext : ∀ IY' : X → TINT_DEF_00015_ExtReal, TINT_DEF_00023_ExtMeasurable M IY' →
      (∀ x ∉ NX, IY' x = .finite (IY x)) →
      TINT_DEF_00028_L1Integrable μ IY' ∧ TINT_DEF_00028_l1Integral μ IY' = l1IntegralR μ IY :=
    fun IY' hIY'm hag =>
      TINT_PRO_00033_ae_invariance μ hIY_L1 hIY'm ⟨NX, hNX_m, hNX_0, hag⟩
  -- Parte Y (simétrica)
  let gY : Y → TINT_DEF_00015_NNExtReal := fun y => TINT_DEF_00026_nnIntegral μ (fun x => extAbs (f (x, y)))
  let gYp : Y → TINT_DEF_00015_NNExtReal := fun y => TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f (x, y)))
  let gYn : Y → TINT_DEF_00015_NNExtReal := fun y => TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f (x, y)))
  have hTp_Y : TINT_DEF_00026_nnIntegral ν gYp =
      TINT_DEF_00026_nnIntegral (TINT_THM_00036_productMeasure μ ν hμ hν) (fun p => extPosPart (f p)) :=
    hT_pos.2.2.2.symm
  have hTn_Y : TINT_DEF_00026_nnIntegral ν gYn =
      TINT_DEF_00026_nnIntegral (TINT_THM_00036_productMeasure μ ν hμ hν) (fun p => extNegPart (f p)) :=
    hT_neg.2.2.2.symm
  have hNY_m : NY ∈ N.sets := nnPosInfSet_measurable hT_abs.2.1
  have hNY_0 : ν NY = 0 := by
    have hae := (TINT_PRO_00032_zero_and_finite_ae ν hT_abs.2.1).2 (hT_abs.2.2.2 ▸ habs_fin)
    obtain ⟨E0, hE0m, hE0z, hE0s⟩ := hae
    have hsub : NY ⊆ E0 := fun y hy => by
      by_contra hyE
      have hlt : gY y < posInf := hE0s y hyE
      have hEq : gY y = posInf := hy
      rw [hEq] at hlt
      exact lt_irrefl _ hlt
    exact le_antisymm (hE0z ▸ (TINT_PRO_00026_mono_and_sdiff ν hNY_m hE0m hsub).2.1) (zero_le _)
  have hfy_int : ∀ y ∉ NY, TINT_DEF_00028_L1Integrable μ (TINT_DEF_00031_funSectionY f y) := fun y hy => by
    rw [TINT_DEF_00028_l1Integrable_iff_abs]
    exact ⟨(TINT_PRO_00035_section_fun_measurable M N hfm).2 y, ne_posInf_iff_lt_posInf.mp hy⟩
  let AY : Set Y := NYᶜ
  have hAY_m : AY ∈ N.sets := N.compl_mem hNY_m
  let hYp : Y → TINT_DEF_00015_NNExtReal := fun y => gYp y * TINT_DEF_00024_nnIndicator AY y
  let hYn : Y → TINT_DEF_00015_NNExtReal := fun y => gYn y * TINT_DEF_00024_nnIndicator AY y
  have hYp_m : TINT_DEF_00023_NNMeasurable N hYp := nnMeasurable_mul hT_pos.2.1 (nnMeasurable_nnIndicator hAY_m)
  have hYn_m : TINT_DEF_00023_NNMeasurable N hYn := nnMeasurable_mul hT_neg.2.1 (nnMeasurable_nnIndicator hAY_m)
  have hYp_int : TINT_DEF_00026_nnIntegral ν hYp = TINT_DEF_00026_nnIntegral ν gYp :=
    (TINT_PRO_00032_ae_invariance ν).2 ⟨NY, hNY_m, hNY_0, fun y hy => by
      dsimp only [hYp, AY]; unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_compl hy), mul_one]⟩
  have hYn_int : TINT_DEF_00026_nnIntegral ν hYn = TINT_DEF_00026_nnIntegral ν gYn :=
    (TINT_PRO_00032_ae_invariance ν).2 ⟨NY, hNY_m, hNY_0, fun y hy => by
      dsimp only [hYn, AY]; unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_compl hy), mul_one]⟩
  have hYp_fin : ∀ y, hYp y < posInf := fun y => by
    dsimp only [hYp, AY]; unfold TINT_DEF_00024_nnIndicator
    by_cases hy : y ∈ NY
    · rw [if_neg (Set.notMem_compl_iff.mpr hy), mul_zero]; exact finite_lt_posInf 0 (le_refl 0)
    · rw [if_pos (Set.mem_compl hy), mul_one]; exact (hfy_int y hy).2.1
  have hYn_fin : ∀ y, hYn y < posInf := fun y => by
    dsimp only [hYn, AY]; unfold TINT_DEF_00024_nnIndicator
    by_cases hy : y ∈ NY
    · rw [if_neg (Set.notMem_compl_iff.mpr hy), mul_zero]; exact finite_lt_posInf 0 (le_refl 0)
    · rw [if_pos (Set.mem_compl hy), mul_one]; exact (hfy_int y hy).2.2
  have hIX_eq : ofRealFun IX =
      TINT_DEF_00028_l1Sub (fun y => (hYp y).toExtReal) (fun y => (hYn y).toExtReal) := by
    ext y
    obtain ⟨rp, hrp, hp⟩ := (lt_posInf_iff_exists_finite _).mp (hYp_fin y)
    obtain ⟨rn, hrn, hn⟩ := (lt_posInf_iff_exists_finite _).mp (hYn_fin y)
    dsimp only [TINT_DEF_00028_l1Sub, TINT_DEF_00028_l1Add, ofRealFun]
    rw [hp, hn]
    change TINT_DEF_00015_ExtReal.finite (IX y) = .finite (rp + -rn)
    congr 1
    have hrp' : rp = (hYp y).toReal := by rw [hp]; rfl
    have hrn' : rn = (hYn y).toReal := by rw [hn]; rfl
    rw [hrp', hrn', ← sub_eq_add_neg]
    dsimp only [IX, hYp, hYn, AY, TINT_DEF_00028_l1Integral]
    unfold TINT_DEF_00024_nnIndicator
    by_cases hy : y ∈ NY
    · rw [if_pos hy, if_neg (Set.notMem_compl_iff.mpr hy), mul_zero, mul_zero]; simp
    · rw [if_neg hy, if_pos (Set.mem_compl hy), mul_one, mul_one]; rfl
  have hYp_L1 : TINT_DEF_00028_L1Integrable ν (fun y => (hYp y).toExtReal) := by
    refine ⟨hYp_m, ?_, ?_⟩
    · have hp : (fun y => extPosPart (hYp y).toExtReal) = hYp := funext fun y => by
        cases hYp y with
        | finite r hr => exact ext_finite (by simp [max_eq_left hr])
        | posInf => rfl
      rw [hp, hYp_int, hTp_Y]; exact hf.2.1
    · have hn : (fun y => extNegPart (hYp y).toExtReal) = fun _ => 0 := funext fun y => by
        cases hYp y with
        | finite r hr => exact ext_finite (by simp [max_eq_right (neg_nonpos.mpr hr)])
        | posInf => rfl
      rw [hn]
      have hz : TINT_DEF_00026_nnIntegral ν (fun _ => 0) = 0 :=
        (TINT_PRO_00032_zero_and_finite_ae ν
          (show TINT_DEF_00023_NNMeasurable N (fun _ => 0) from extMeasurable_const N (.finite 0))).1.mpr
          (ae_of_all ν fun _ => rfl)
      rw [hz]; exact finite_lt_posInf 0 (le_refl 0)
  have hYn_L1 : TINT_DEF_00028_L1Integrable ν (fun y => (hYn y).toExtReal) := by
    refine ⟨hYn_m, ?_, ?_⟩
    · have hp : (fun y => extPosPart (hYn y).toExtReal) = hYn := funext fun y => by
        cases hYn y with
        | finite r hr => exact ext_finite (by simp [max_eq_left hr])
        | posInf => rfl
      rw [hp, hYn_int, hTn_Y]; exact hf.2.2
    · have hn : (fun y => extNegPart (hYn y).toExtReal) = fun _ => 0 := funext fun y => by
        cases hYn y with
        | finite r hr => exact ext_finite (by simp [max_eq_right (neg_nonpos.mpr hr)])
        | posInf => rfl
      rw [hn]
      have hz : TINT_DEF_00026_nnIntegral ν (fun _ => 0) = 0 :=
        (TINT_PRO_00032_zero_and_finite_ae ν
          (show TINT_DEF_00023_NNMeasurable N (fun _ => 0) from extMeasurable_const N (.finite 0))).1.mpr
          (ae_of_all ν fun _ => rfl)
      rw [hz]; exact finite_lt_posInf 0 (le_refl 0)
  have hnegYn := l1_smul ν hYn_L1 (-1)
  have hnegY_eq : (fun y => -((hYn y).toExtReal)) = fun y => extSmul (-1) (hYn y).toExtReal := funext fun y => by
    dsimp only [extSmul, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    cases hYn y with
    | finite r hr =>
      show TINT_DEF_00015_ExtReal.finite (-r) = .finite ((-1 : ℝ) * r)
      congr 1; ring
    | posInf =>
      dsimp only [TINT_DEF_00015_NNExtReal.toExtReal]
      rw [if_neg (by norm_num : ¬ ((-1 : ℝ) > 0)), if_pos (by norm_num : (-1 : ℝ) < 0)]; rfl
  have hIX_L1_and_eq := l1_add ν hYp_L1 (hnegY_eq ▸ hnegYn.1)
  have hIX_L1 : L1IntegrableR ν IX := by
    unfold L1IntegrableR; rw [hIX_eq]; exact hIX_L1_and_eq.1
  have hIX_val : TINT_DEF_00028_l1Integral (TINT_THM_00036_productMeasure μ ν hμ hν) f =
      l1IntegralR ν IX := by
    unfold l1IntegralR
    rw [hIX_eq]
    change TINT_DEF_00028_l1Integral (TINT_THM_00036_productMeasure μ ν hμ hν) f =
      TINT_DEF_00028_l1Integral ν (TINT_DEF_00028_l1Add (fun y => (hYp y).toExtReal) (fun y => -((hYn y).toExtReal)))
    rw [hIX_L1_and_eq.2, hnegY_eq, hnegYn.2, l1Integral_of_nn, l1Integral_of_nn,
      hYp_int, hYn_int, hTp_Y, hTn_Y]
    unfold TINT_DEF_00028_l1Integral; ring
  have hIX_ext : ∀ IX' : Y → TINT_DEF_00015_ExtReal, TINT_DEF_00023_ExtMeasurable N IX' →
      (∀ y ∉ NY, IX' y = .finite (IX y)) →
      TINT_DEF_00028_L1Integrable ν IX' ∧ TINT_DEF_00028_l1Integral ν IX' = l1IntegralR ν IX :=
    fun IX' hIX'm hag =>
      TINT_PRO_00033_ae_invariance ν hIX_L1 hIX'm ⟨NY, hNY_m, hNY_0, hag⟩
  exact ⟨⟨hNX_m, hNX_0, hfx_int⟩, ⟨hIY_L1, hIY_ext⟩,
    ⟨hNY_m, hNY_0, hfy_int⟩, ⟨hIX_L1, hIX_ext⟩, hIY_val, hIX_val⟩

/-! ### `TINT-COR-00011` (§7.4.3, `choice-use: AC_omega`): Tonelli y Fubini completados -/

/-- Diferencia segura `a ⊖ b : ExtReal` para `a, b : NNExtReal` (devuelve `0` en `(+∞, +∞)`). -/
def nnSubSafe : TINT_DEF_00015_NNExtReal → TINT_DEF_00015_NNExtReal → TINT_DEF_00015_ExtReal
  | .finite r _, .finite s _ => .finite (r - s)
  | .posInf, .finite _ _ => .posInf
  | .finite _ _, .posInf => .negInf
  | .posInf, .posInf => .finite 0

lemma nnSubSafe_extPosPart_extNegPart (u : TINT_DEF_00015_ExtReal) :
    nnSubSafe (extPosPart u) (extNegPart u) = u := by
  cases u with
  | negInf => rfl
  | posInf => rfl
  | finite r =>
    show TINT_DEF_00015_ExtReal.finite (max r 0 - max (-r) 0) = .finite r
    congr 1
    rcases le_total r 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

lemma extMeasurable_nnSubSafe {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {u v : X → TINT_DEF_00015_NNExtReal}
    (hu : TINT_DEF_00023_NNMeasurable M u) (hv : TINT_DEF_00023_NNMeasurable M v) :
    TINT_DEF_00023_ExtMeasurable M (fun x => nnSubSafe (u x) (v x)) := by
  let Uinf : Set X := { x | u x = posInf }
  let Vinf : Set X := { x | v x = posInf }
  have hU : Uinf ∈ M.sets := nnPosInfSet_measurable hu
  have hV : Vinf ∈ M.sets := nnPosInfSet_measurable hv
  have hfinU : TINT_DEF_00023_RealMeasurable M (fun x => extToReal (u x).toExtReal) :=
    extToReal_measurable hu
  have hfinV : TINT_DEF_00023_RealMeasurable M (fun x => extToReal (v x).toExtReal) :=
    extToReal_measurable hv
  have hnegV : TINT_DEF_00023_RealMeasurable M (fun x => -extToReal (v x).toExtReal) := by
    have hEq : (fun x => TINT_DEF_00015_ExtReal.finite (-extToReal (v x).toExtReal)) =
        fun x => extSmul (-1) (TINT_DEF_00015_ExtReal.finite (extToReal (v x).toExtReal)) :=
      funext fun x => by unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial; simp
    show TINT_DEF_00023_ExtMeasurable M (fun x => TINT_DEF_00015_ExtReal.finite (-extToReal (v x).toExtReal))
    rw [hEq]; exact extMeasurable_smul hfinV (-1)
  have hdiff : TINT_DEF_00023_RealMeasurable M
      (fun x => extToReal (u x).toExtReal - extToReal (v x).toExtReal) := by
    have hEq : (fun x => extToReal (u x).toExtReal - extToReal (v x).toExtReal) =
        fun x => extToReal (u x).toExtReal + -extToReal (v x).toExtReal := funext fun x => sub_eq_add_neg _ _
    rw [hEq]; exact realMeasurable_add hfinU hnegV
  intro c
  have hEq : { x : X | TINT_DEF_00015_ExtReal.finite c < nnSubSafe (u x) (v x) } =
      (Uinf \ Vinf) ∪
      ((Uinfᶜ ∩ Vinfᶜ) ∩ { x : X | TINT_DEF_00015_ExtReal.finite c <
        .finite (extToReal (u x).toExtReal - extToReal (v x).toExtReal) }) ∪
      (if c < 0 then Uinf ∩ Vinf else ∅) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff,
      Set.mem_compl_iff, Uinf, Vinf]
    cases hu_x : u x with
    | posInf =>
      cases hv_x : v x with
      | posInf =>
        simp only [nnSubSafe, true_and, not_true_eq_false, false_and, false_or]
        split_ifs with hc
        · simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hu_x, hv_x, and_self, iff_true]
          exact hc
        · simp only [Set.mem_empty_iff_false, iff_false]
          exact hc
      | finite s hs =>
        simp only [nnSubSafe, reduceCtorEq, not_false_eq_true, and_self, true_or, iff_true]
        trivial
    | finite r hr =>
      cases hv_x : v x with
      | posInf =>
        simp only [nnSubSafe, reduceCtorEq, false_and, false_or, not_true_eq_false, and_false, or_false]
        split_ifs
        · simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hu_x, reduceCtorEq, false_and, iff_false]
          exact id
        · simp only [Set.mem_empty_iff_false, iff_false]
          exact id
      | finite s hs =>
        simp only [nnSubSafe, reduceCtorEq, false_and, false_or, not_false_eq_true, true_and,
          extToReal, TINT_DEF_00015_NNExtReal.toExtReal]
        split_ifs
        · simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hu_x, reduceCtorEq, false_and, or_false]
        · simp only [Set.mem_empty_iff_false, or_false]
  rw [hEq]
  refine M.union_mem (M.union_mem (M.sdiff_mem hU hV)
    (M.inter_mem (M.inter_mem (M.compl_mem hU) (M.compl_mem hV)) (hdiff c))) ?_
  split_ifs
  · exact M.inter_mem hU hV
  · exact M.empty_mem

/-- Si `μ` es completa, una función `g` que coincide con una medible `h` fuera de un nulo `N`
es automáticamente medible. -/
lemma extMeasurable_of_complete_ae_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ : TINT_DEF_00020_Measure M} (hcomp : TINT_DEF_00020_IsComplete μ)
    {f h : X → TINT_DEF_00015_ExtReal} (hh : TINT_DEF_00023_ExtMeasurable M h)
    {N : Set X} (hNm : N ∈ M.sets) (hN0 : μ N = 0) (hag : ∀ x ∉ N, f x = h x) :
    TINT_DEF_00023_ExtMeasurable M f := by
  intro c
  let Af := { x : X | TINT_DEF_00015_ExtReal.finite c < f x }
  let Ah := { x : X | TINT_DEF_00015_ExtReal.finite c < h x }
  have h1 : Af = (Ah \ N) ∪ (Af ∩ N) := by
    ext x
    simp only [Af, Ah, Set.mem_setOf_eq, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    by_cases hx : x ∈ N
    · simp [hx]
    · simp [hx, hag x hx]
  show Af ∈ M.sets
  rw [h1]
  exact M.union_mem (M.sdiff_mem (hh c) hNm) (hcomp N hNm hN0 (Af ∩ N) Set.inter_subset_right)

/-- Para una medida `(M, μ)` y su completación `(ℳ̄, μ̄)`, toda `h ≥ 0` `ℳ`-medible tiene la misma
integral respecto de `μ` y de `μ̄`. -/
lemma nnIntegral_completedMeasure_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {h : X → TINT_DEF_00015_NNExtReal}
    (hh : TINT_DEF_00023_NNMeasurable M h) :
    TINT_DEF_00026_nnIntegral (TINT_PRO_00034_completedMeasure μ) h =
      TINT_DEF_00026_nnIntegral μ h := by
  have hext := (TINT_PRO_00034_completion_properties μ).1
  have hsimple : ∀ s : TINT_DEF_00024_SimpleNNFun M,
      TINT_DEF_00026_nnIntegral (TINT_PRO_00034_completedMeasure μ) s.toNNFun =
        TINT_DEF_00026_nnIntegral μ s.toNNFun := by
    intro s
    let sbar : TINT_DEF_00024_SimpleNNFun (TINT_PRO_00034_completedSigma μ) := {
      toFun := s.toFun
      nonneg := s.nonneg
      measurable := fun c => hext.1 (s.measurable c)
      finite_range := s.finite_range
    }
    show TINT_DEF_00026_nnIntegral (TINT_PRO_00034_completedMeasure μ) sbar.toNNFun =
      TINT_DEF_00026_nnIntegral μ s.toNNFun
    rw [TINT_PRO_00032_consistent_simple, TINT_PRO_00032_consistent_simple]
    unfold TINT_DEF_00025_simpleIntegral
    refine Finset.sum_congr rfl fun c _ => ?_
    change ofReal c * TINT_PRO_00034_completedMeasure μ (s.fiber c) = ofReal c * μ (s.fiber c)
    rw [hext.2 _ (s.fiber_measurable c)]
  let s := TINT_THM_00028_dyadicApprox h hh
  have hs := TINT_THM_00028_simple_approximation h hh
  have hMCT1 := (TINT_THM_00029_monotone_convergence (TINT_PRO_00034_completedMeasure μ)
    (fun k => (s k).toNNFun)
    (fun k c => hext.1 ((s k).toNNFun_measurable c))
    (fun k x => hs.2.1 k x)).2
  have hMCT2 := (TINT_THM_00029_monotone_convergence μ
    (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) (fun k x => hs.2.1 k x)).2
  have hsup : nnSeqSup (fun k => (s k).toNNFun) = h := funext hs.2.2.2.1
  rw [hsup] at hMCT1 hMCT2
  rw [hMCT1, hMCT2]
  congr 1; ext v; simp [hsimple]

/-- Auxiliar (`choice-use: AC_omega`): aproximación `c.t.p.` para una función `NNMeasurable`
en la completación `(ℳ̄, μ̄)`. -/
private lemma completed_approx_nn {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable (TINT_PRO_00034_completedSigma μ) f) :
    ∃ h : X → TINT_DEF_00015_NNExtReal, TINT_DEF_00023_NNMeasurable M h ∧
      ∃ N ∈ M.sets, μ N = 0 ∧ ∀ x ∉ N, f x = h x := by
  have hsimple : ∀ s : TINT_DEF_00024_SimpleNNFun (TINT_PRO_00034_completedSigma μ),
      ∃ h : X → TINT_DEF_00015_NNExtReal, TINT_DEF_00023_NNMeasurable M h ∧
        ∃ N ∈ M.sets, μ N = 0 ∧ ∀ x ∉ N, s.toNNFun x = h x := by
    intro s
    classical
    have hfib : ∀ c : ℝ, s.fiber c ∈ (TINT_PRO_00034_completedSigma μ).sets := s.fiber_measurable
    let E : ℝ → Set X := fun c => (hfib c).choose
    let Z : ℝ → Set X := fun c => (hfib c).choose_spec.choose
    let N : ℝ → Set X := fun c => (hfib c).choose_spec.choose_spec.choose
    have hEm : ∀ c, E c ∈ M.sets := fun c => (hfib c).choose_spec.choose_spec.choose_spec.1
    have hNm : ∀ c, N c ∈ M.sets := fun c => (hfib c).choose_spec.choose_spec.choose_spec.2.1
    have hμN : ∀ c, μ (N c) = 0 := fun c => (hfib c).choose_spec.choose_spec.choose_spec.2.2.1
    have hZN : ∀ c, Z c ⊆ N c := fun c => (hfib c).choose_spec.choose_spec.choose_spec.2.2.2.1
    have hEq : ∀ c, s.fiber c = E c ∪ Z c := fun c => (hfib c).choose_spec.choose_spec.choose_spec.2.2.2.2
    let Ntot : Set X := ⋃ c ∈ s.canonicalValues, N c
    have hNtot_m : Ntot ∈ M.sets := M.biUnion_finset_mem s.canonicalValues N fun c _ => hNm c
    have hNtot_0 : μ Ntot = 0 := by
      refine le_antisymm ?_ (zero_le _)
      have hle : ∀ F : Finset ℝ, μ (⋃ c ∈ F, N c) = 0 := by
        intro F
        induction F using Finset.induction_on with
        | empty => simpa using μ.empty
        | @insert a F' _ ih =>
          have hU : (⋃ c ∈ insert a F', N c) = N a ∪ ⋃ c ∈ F', N c := by ext x; simp
          rw [hU]
          have hUm : (⋃ c ∈ F', N c) ∈ M.sets := M.biUnion_finset_mem F' N fun c _ => hNm c
          have hU2 : N a ∪ (⋃ c ∈ F', N c) = N a ∪ ((⋃ c ∈ F', N c) \ N a) := by ext x; simp
          rw [hU2, TINT_PRO_00026_union_disjoint μ (hNm a) (M.sdiff_mem hUm (hNm a))
            (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1), hμN a, zero_add]
          exact le_antisymm
            (ih ▸ (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hUm (hNm a)) hUm Set.sdiff_subset).2.1)
            (zero_le _)
      exact le_of_eq (hle s.canonicalValues)
    let h : X → TINT_DEF_00015_NNExtReal := fun x =>
      ∑ c ∈ s.canonicalValues, ofReal c * TINT_DEF_00024_nnIndicator (E c) x
    have hm : TINT_DEF_00023_NNMeasurable M h :=
      nnMeasurable_finset_sum s.canonicalValues _ fun c _ =>
        nnMeasurable_mul (extMeasurable_const M _) (nnMeasurable_nnIndicator (hEm c))
    refine ⟨h, hm, Ntot, hNtot_m, hNtot_0, fun x hxN => ?_⟩
    have hmem : s x ∈ s.canonicalValues := s.finite_range.mem_toFinset.mpr ⟨x, rfl⟩
    have hxEc : ∀ c ∈ s.canonicalValues, x ∈ E c ↔ s x = c := fun c hc => by
      have hxnotNc : x ∉ N c := fun h => hxN (Set.mem_biUnion hc h)
      have h1 : x ∈ s.fiber c ↔ s x = c := Iff.rfl
      rw [← h1, hEq c]
      exact ⟨Or.inl, fun h => h.elim id (fun hz => False.elim (hxnotNc (hZN c hz)))⟩
    dsimp only [h]
    rw [Finset.sum_eq_single (s x)]
    · unfold TINT_DEF_00024_nnIndicator
      rw [if_pos ((hxEc (s x) hmem).mpr rfl), mul_one, ofReal_of_nonneg (s.nonneg x)]
      rfl
    · intro c hc hne
      unfold TINT_DEF_00024_nnIndicator
      rw [if_neg (fun hxE => hne ((hxEc c hc).mp hxE).symm), mul_zero]
    · intro hnot; exact False.elim (hnot hmem)
  -- Aproximación diádica `s_k ↑ f` y `AC_omega`
  let s := TINT_THM_00028_dyadicApprox f hf
  have hs := TINT_THM_00028_simple_approximation f hf
  classical
  let hk : ℕ → X → TINT_DEF_00015_NNExtReal := fun k => (hsimple (s k)).choose
  have hkm : ∀ k, TINT_DEF_00023_NNMeasurable M (hk k) := fun k => (hsimple (s k)).choose_spec.1
  let Nk : ℕ → Set X := fun k => (hsimple (s k)).choose_spec.2.choose
  have hNkm : ∀ k, Nk k ∈ M.sets := fun k => (hsimple (s k)).choose_spec.2.choose_spec.1
  have hNk0 : ∀ k, μ (Nk k) = 0 := fun k => (hsimple (s k)).choose_spec.2.choose_spec.2.1
  have hNkag : ∀ k, ∀ x ∉ Nk k, (s k).toNNFun x = hk k x := fun k =>
    (hsimple (s k)).choose_spec.2.choose_spec.2.2
  let Ntot : Set X := ⋃ k, Nk k
  have hNtot_m : Ntot ∈ M.sets := M.iUnion_mem Nk hNkm
  have hNtot_0 : μ Ntot = 0 := by
    refine le_antisymm ?_ (zero_le _)
    calc μ (⋃ k, Nk k)
        ≤ TINT_DEF_00016_extSeries (fun k => μ (Nk k)) :=
          TINT_PRO_00026_countable_subadditivity μ Nk hNkm
      _ = 0 := by simp [hNk0, TINT_DEF_00016_extSeries_zero]
  let h : X → TINT_DEF_00015_NNExtReal := nnSeqSup (fun k x => hk k x * TINT_DEF_00024_nnIndicator Ntotᶜ x)
  have hm : TINT_DEF_00023_NNMeasurable M h :=
    nnMeasurable_nnSeqSup _ fun k => nnMeasurable_mul (hkm k) (nnMeasurable_nnIndicator (M.compl_mem hNtot_m))
  refine ⟨h, hm, Ntot, hNtot_m, hNtot_0, fun x hxN => ?_⟩
  have hEq : (fun k => hk k x * TINT_DEF_00024_nnIndicator Ntotᶜ x) = fun k => (s k).toNNFun x := funext fun k => by
    unfold TINT_DEF_00024_nnIndicator
    rw [if_pos (Set.mem_compl hxN), mul_one]
    exact (hNkag k x fun h => hxN (Set.mem_iUnion.mpr ⟨k, h⟩)).symm
  show f x = TINT_PRO_00023_nnSup (Set.range fun k => hk k x * TINT_DEF_00024_nnIndicator Ntotᶜ x)
  rw [hEq]
  exact (hs.2.2.2.1 x).symm

/-- `TINT-COR-00011` (Parte 1, `choice-use: AC_omega`): Toda función `(ℳ ⊗ 𝒩)̄`-medible
`f : X × Y → ℝ̄` coincide fuera de un conjunto `N ∈ ℳ ⊗ 𝒩` de medida `(μ ⊗ ν)(N) = 0` con una
función `(ℳ ⊗ 𝒩)`-medible `h`, definida mediante `h⁺ 1_{Nᶜ} - h⁻ 1_{Nᶜ}` sin forma `∞ - ∞`. -/
theorem TINT_COR_00011_completed_approx {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν)
    {f : X × Y → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable
      (TINT_PRO_00034_completedSigma (TINT_THM_00036_productMeasure μ ν hμ hν)) f) :
    ∃ h : X × Y → TINT_DEF_00015_ExtReal,
      TINT_DEF_00023_ExtMeasurable (TINT_DEF_00031_productSigma M N) h ∧
      ∃ E0 ∈ (TINT_DEF_00031_productSigma M N).sets,
        TINT_THM_00036_productMeasure μ ν hμ hν E0 = 0 ∧
        ∀ p ∉ E0, f p = h p := by
  let μp := TINT_THM_00036_productMeasure μ ν hμ hν
  have hfp_m : TINT_DEF_00023_NNMeasurable (TINT_PRO_00034_completedSigma μp) (fun p => extPosPart (f p)) :=
    (TINT_PRO_00030_algebra _ hf hf).2.2.2.2.1
  have hfn_m : TINT_DEF_00023_NNMeasurable (TINT_PRO_00034_completedSigma μp) (fun p => extNegPart (f p)) :=
    (TINT_PRO_00030_algebra _ hf hf).2.2.2.2.2.1
  obtain ⟨hp, hpm, Np, hNpm, hNp0, hNpag⟩ := completed_approx_nn μp hfp_m
  obtain ⟨hn, hnm, Nn, hNnm, hNn0, hNnag⟩ := completed_approx_nn μp hfn_m
  let E0 : Set (X × Y) := Np ∪ Nn
  have hE0m : E0 ∈ (TINT_DEF_00031_productSigma M N).sets :=
    (TINT_DEF_00031_productSigma M N).union_mem hNpm hNnm
  have hE00 : μp E0 = 0 := by
    refine le_antisymm ?_ (zero_le _)
    have hU : Np ∪ Nn = Np ∪ (Nn \ Np) := by ext p; simp
    show μp (Np ∪ Nn) ≤ 0
    rw [hU, TINT_PRO_00026_union_disjoint μp hNpm
      ((TINT_DEF_00031_productSigma M N).sdiff_mem hNnm hNpm)
      (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1), hNp0, zero_add]
    exact hNn0 ▸ (TINT_PRO_00026_mono_and_sdiff μp
      ((TINT_DEF_00031_productSigma M N).sdiff_mem hNnm hNpm) hNnm Set.sdiff_subset).2.1
  let h : X × Y → TINT_DEF_00015_ExtReal := fun p =>
    nnSubSafe (hp p * TINT_DEF_00024_nnIndicator E0ᶜ p) (hn p * TINT_DEF_00024_nnIndicator E0ᶜ p)
  have hm : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00031_productSigma M N) h :=
    extMeasurable_nnSubSafe
      (nnMeasurable_mul hpm (nnMeasurable_nnIndicator ((TINT_DEF_00031_productSigma M N).compl_mem hE0m)))
      (nnMeasurable_mul hnm (nnMeasurable_nnIndicator ((TINT_DEF_00031_productSigma M N).compl_mem hE0m)))
  refine ⟨h, hm, E0, hE0m, hE00, fun p hpE => ?_⟩
  dsimp only [h]
  unfold TINT_DEF_00024_nnIndicator
  rw [if_pos (Set.mem_compl hpE), mul_one, mul_one,
      ← hNpag p (fun h1 => hpE (Or.inl h1)),
      ← hNnag p (fun h2 => hpE (Or.inr h2)),
      nnSubSafe_extPosPart_extNegPart]

/-- `TINT-COR-00011` (Parte 2, `choice-use: AC_omega`): Teorema de Tonelli completado para
espacios factores completos y `σ`-finitos. -/
theorem TINT_COR_00011_completed_tonelli {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (hμc : TINT_DEF_00020_IsComplete μ) (hνc : TINT_DEF_00020_IsComplete ν)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν)
    {f : X × Y → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable
      (TINT_PRO_00034_completedSigma (TINT_THM_00036_productMeasure μ ν hμ hν)) f) :
    (∃ E0 ∈ M.sets, μ E0 = 0 ∧
      (∀ x ∉ E0, TINT_DEF_00023_NNMeasurable N (TINT_DEF_00031_funSectionX f x)) ∧
      ∀ Φ : X → TINT_DEF_00015_NNExtReal,
        (∀ x ∉ E0, Φ x = TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX f x)) →
        TINT_DEF_00023_NNMeasurable M Φ ∧
        TINT_DEF_00026_nnIntegral
            (TINT_PRO_00034_completedMeasure (TINT_THM_00036_productMeasure μ ν hμ hν)) f =
          TINT_DEF_00026_nnIntegral μ Φ) ∧
    (∃ F0 ∈ N.sets, ν F0 = 0 ∧
      (∀ y ∉ F0, TINT_DEF_00023_NNMeasurable M (TINT_DEF_00031_funSectionY f y)) ∧
      ∀ Ψ : Y → TINT_DEF_00015_NNExtReal,
        (∀ y ∉ F0, Ψ y = TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY f y)) →
        TINT_DEF_00023_NNMeasurable N Ψ ∧
        TINT_DEF_00026_nnIntegral
            (TINT_PRO_00034_completedMeasure (TINT_THM_00036_productMeasure μ ν hμ hν)) f =
          TINT_DEF_00026_nnIntegral ν Ψ) := by
  let μp := TINT_THM_00036_productMeasure μ ν hμ hν
  let μbar := TINT_PRO_00034_completedMeasure μp
  obtain ⟨h, hm, N0, hN0m, hN00, hN0ag⟩ := completed_approx_nn μp hf
  have hbar_eq : TINT_DEF_00026_nnIntegral μbar f = TINT_DEF_00026_nnIntegral μp h := by
    have hae : TINT_DEF_00027_AlmostEverywhere μbar (fun p => f p = h p) :=
      ⟨N0, (TINT_PRO_00034_completion_properties μp).1.1 hN0m,
        ((TINT_PRO_00034_completion_properties μp).1.2 N0 hN0m).trans hN00, hN0ag⟩
    rw [(TINT_PRO_00032_ae_invariance μbar).2 hae, nnIntegral_completedMeasure_eq μp hm]
  have hTon := TINT_THM_00037_tonelli μ ν hμ hν hm
  have hSec := TINT_THM_00036_section_measures_and_iterated μ ν hμ hν hN0m
  constructor
  · have haeX : TINT_DEF_00027_AlmostEverywhere μ (fun x => ν (TINT_DEF_00031_sectionX N0 x) = 0) :=
      (TINT_PRO_00032_zero_and_finite_ae μ hSec.1).1.mp hN00
    obtain ⟨E0, hE0m, hE00, hE0spec⟩ := haeX
    refine ⟨E0, hE0m, hE00, ?_, ?_⟩
    · intro x hxE
      exact extMeasurable_of_complete_ae_eq hνc ((section_nnMeasurable M N hm).1 x)
        ((TINT_PRO_00035_section_set_measurable M N hN0m).1 x) (hE0spec x hxE)
        (fun y hy => congrArg TINT_DEF_00015_NNExtReal.toExtReal (hN0ag (x, y) hy))
    · intro Φ hΦ
      have hΦ_ag : ∀ x ∉ E0, Φ x = TINT_DEF_00026_nnIntegral ν (TINT_DEF_00031_funSectionX h x) := by
        intro x hxE
        rw [hΦ x hxE]
        exact (TINT_PRO_00032_ae_invariance ν).2
          ⟨TINT_DEF_00031_sectionX N0 x, (TINT_PRO_00035_section_set_measurable M N hN0m).1 x,
            hE0spec x hxE, fun y hy => hN0ag (x, y) hy⟩
      have hΦm : TINT_DEF_00023_NNMeasurable M Φ :=
        extMeasurable_of_complete_ae_eq hμc hTon.1 hE0m hE00
          (fun x hx => congrArg TINT_DEF_00015_NNExtReal.toExtReal (hΦ_ag x hx))
      refine ⟨hΦm, ?_⟩
      rw [hbar_eq, hTon.2.2.1,
        (TINT_PRO_00032_ae_invariance μ).2 ⟨E0, hE0m, hE00, fun x hx => (hΦ_ag x hx).symm⟩]
  · have hN00' : TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY N0 y)) = 0 :=
      (TINT_THM_00036_productMeasure_spec μ ν hμ hν).1 N0 hN0m ▸ hN00
    have haeY : TINT_DEF_00027_AlmostEverywhere ν (fun y => μ (TINT_DEF_00031_sectionY N0 y) = 0) :=
      (TINT_PRO_00032_zero_and_finite_ae ν hSec.2.1).1.mp hN00'
    obtain ⟨F0, hF0m, hF00, hF0spec⟩ := haeY
    refine ⟨F0, hF0m, hF00, ?_, ?_⟩
    · intro y hyF
      exact extMeasurable_of_complete_ae_eq hμc ((section_nnMeasurable M N hm).2 y)
        ((TINT_PRO_00035_section_set_measurable M N hN0m).2 y) (hF0spec y hyF)
        (fun x hx => congrArg TINT_DEF_00015_NNExtReal.toExtReal (hN0ag (x, y) hx))
    · intro Ψ hΨ
      have hΨ_ag : ∀ y ∉ F0, Ψ y = TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY h y) := by
        intro y hyF
        rw [hΨ y hyF]
        exact (TINT_PRO_00032_ae_invariance μ).2
          ⟨TINT_DEF_00031_sectionY N0 y, (TINT_PRO_00035_section_set_measurable M N hN0m).2 y,
            hF0spec y hyF, fun x hx => hN0ag (x, y) hx⟩
      have hΨm : TINT_DEF_00023_NNMeasurable N Ψ :=
        extMeasurable_of_complete_ae_eq hνc hTon.2.1 hF0m hF00
          (fun y hy => congrArg TINT_DEF_00015_NNExtReal.toExtReal (hΨ_ag y hy))
      refine ⟨hΨm, ?_⟩
      rw [hbar_eq, hTon.2.2.2,
        (TINT_PRO_00032_ae_invariance ν).2 ⟨F0, hF0m, hF00, fun y hy => (hΨ_ag y hy).symm⟩]

/-- `TINT-COR-00011` (Parte 3, `choice-use: AC_omega`): Teorema de Fubini completado para
espacios factores completos y `σ`-finitos. -/
theorem TINT_COR_00011_completed_fubini {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (hμc : TINT_DEF_00020_IsComplete μ) (hνc : TINT_DEF_00020_IsComplete ν)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) (hν : TINT_DEF_00020_IsSigmaFinite ν)
    {f : X × Y → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable
      (TINT_PRO_00034_completedMeasure (TINT_THM_00036_productMeasure μ ν hμ hν)) f) :
    (∃ E0 ∈ M.sets, μ E0 = 0 ∧
      (∀ x ∉ E0, TINT_DEF_00028_L1Integrable ν (TINT_DEF_00031_funSectionX f x)) ∧
      ∀ Φ : X → TINT_DEF_00015_ExtReal,
        (∀ x ∉ E0, Φ x = .finite (TINT_DEF_00028_l1Integral ν (TINT_DEF_00031_funSectionX f x))) →
        TINT_DEF_00028_L1Integrable μ Φ ∧
        TINT_DEF_00028_l1Integral
            (TINT_PRO_00034_completedMeasure (TINT_THM_00036_productMeasure μ ν hμ hν)) f =
          TINT_DEF_00028_l1Integral μ Φ) ∧
    (∃ F0 ∈ N.sets, ν F0 = 0 ∧
      (∀ y ∉ F0, TINT_DEF_00028_L1Integrable μ (TINT_DEF_00031_funSectionY f y)) ∧
      ∀ Ψ : Y → TINT_DEF_00015_ExtReal,
        (∀ y ∉ F0, Ψ y = .finite (TINT_DEF_00028_l1Integral μ (TINT_DEF_00031_funSectionY f y))) →
        TINT_DEF_00028_L1Integrable ν Ψ ∧
        TINT_DEF_00028_l1Integral
            (TINT_PRO_00034_completedMeasure (TINT_THM_00036_productMeasure μ ν hμ hν)) f =
          TINT_DEF_00028_l1Integral ν Ψ) := by
  let μp := TINT_THM_00036_productMeasure μ ν hμ hν
  let μbar := TINT_PRO_00034_completedMeasure μp
  obtain ⟨h, hm, N0, hN0m, hN00, hN0ag⟩ := TINT_COR_00011_completed_approx μ ν hμ hν hf.1
  have hae : TINT_DEF_00027_AlmostEverywhere μbar (fun p => f p = h p) :=
    ⟨N0, (TINT_PRO_00034_completion_properties μp).1.1 hN0m,
      ((TINT_PRO_00034_completion_properties μp).1.2 N0 hN0m).trans hN00, hN0ag⟩
  have hpos_eq : TINT_DEF_00026_nnIntegral μbar (fun p => extPosPart (f p)) =
      TINT_DEF_00026_nnIntegral μp (fun p => extPosPart (h p)) := by
    rw [(TINT_PRO_00032_ae_invariance μbar).2 (ae_mono hae fun _ hp => by rw [hp]),
      nnIntegral_completedMeasure_eq μp (TINT_PRO_00030_algebra _ hm hm).2.2.2.2.1]
  have hneg_eq : TINT_DEF_00026_nnIntegral μbar (fun p => extNegPart (f p)) =
      TINT_DEF_00026_nnIntegral μp (fun p => extNegPart (h p)) := by
    rw [(TINT_PRO_00032_ae_invariance μbar).2 (ae_mono hae fun _ hp => by rw [hp]),
      nnIntegral_completedMeasure_eq μp (TINT_PRO_00030_algebra _ hm hm).2.2.2.2.2.1]
  have hhL1 : TINT_DEF_00028_L1Integrable μp h := ⟨hm, hpos_eq ▸ hf.2.1, hneg_eq ▸ hf.2.2⟩
  have hbar_int : TINT_DEF_00028_l1Integral μbar f = TINT_DEF_00028_l1Integral μp h := by
    unfold TINT_DEF_00028_l1Integral; rw [hpos_eq, hneg_eq]
  have hFub := TINT_THM_00038_fubini μ ν hμ hν hhL1
  have hSec := TINT_THM_00036_section_measures_and_iterated μ ν hμ hν hN0m
  constructor
  · obtain ⟨E1, hE1m, hE10, hE1s⟩ := (TINT_PRO_00032_zero_and_finite_ae μ hSec.1).1.mp hN00
    let NX : Set X := { x | TINT_DEF_00026_nnIntegral ν (fun y => extAbs (h (x, y))) = posInf }
    have hNXm : NX ∈ M.sets := hFub.1.1
    have hNX0 : μ NX = 0 := hFub.1.2.1
    let E0 : Set X := E1 ∪ NX
    have hE0m : E0 ∈ M.sets := M.union_mem hE1m hNXm
    have hE00 : μ E0 = 0 := by
      refine le_antisymm ?_ (zero_le _)
      have hU : E1 ∪ NX = E1 ∪ (NX \ E1) := by ext x; simp
      show μ (E1 ∪ NX) ≤ 0
      rw [hU, TINT_PRO_00026_union_disjoint μ hE1m (M.sdiff_mem hNXm hE1m)
        (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1), hE10, zero_add]
      exact hNX0 ▸ (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hNXm hE1m) hNXm Set.sdiff_subset).2.1
    have hfx_ae : ∀ x ∉ E0, TINT_DEF_00028_L1Integrable ν (TINT_DEF_00031_funSectionX f x) ∧
        TINT_DEF_00028_l1Integral ν (TINT_DEF_00031_funSectionX f x) =
          TINT_DEF_00028_l1Integral ν (TINT_DEF_00031_funSectionX h x) := by
      intro x hxE
      have hxE1 : x ∉ E1 := fun h1 => hxE (Or.inl h1)
      have hxNX : x ∉ NX := fun h2 => hxE (Or.inr h2)
      have hfx_m : TINT_DEF_00023_ExtMeasurable N (TINT_DEF_00031_funSectionX f x) :=
        extMeasurable_of_complete_ae_eq hνc ((TINT_PRO_00035_section_fun_measurable M N hm).1 x)
          ((TINT_PRO_00035_section_set_measurable M N hN0m).1 x) (hE1s x hxE1)
          (fun y hy => hN0ag (x, y) hy)
      exact TINT_PRO_00033_ae_invariance ν (hFub.1.2.2 x hxNX) hfx_m
        ⟨TINT_DEF_00031_sectionX N0 x, (TINT_PRO_00035_section_set_measurable M N hN0m).1 x,
          hE1s x hxE1, fun y hy => hN0ag (x, y) hy⟩
    refine ⟨E0, hE0m, hE00, fun x hx => (hfx_ae x hx).1, fun Φ hΦ => ?_⟩
    let IYh : X → ℝ := fun x =>
      if x ∈ NX then 0 else TINT_DEF_00028_l1Integral ν (TINT_DEF_00031_funSectionX h x)
    have hΦ_ag : ∀ x ∉ E0, Φ x = ofRealFun IYh x := fun x hx => by
      have hxNX : x ∉ NX := fun h2 => hx (Or.inr h2)
      rw [hΦ x hx, (hfx_ae x hx).2]
      simp [ofRealFun, IYh, hxNX]
    have hΦm : TINT_DEF_00023_ExtMeasurable M Φ :=
      extMeasurable_of_complete_ae_eq hμc hFub.2.1.1.1 hE0m hE00 hΦ_ag
    have hres := TINT_PRO_00033_ae_invariance μ hFub.2.1.1 hΦm ⟨E0, hE0m, hE00, hΦ_ag⟩
    refine ⟨hres.1, ?_⟩
    rw [hbar_int, hFub.2.2.2.2.1, hres.2]; rfl
  · have hN00' : TINT_DEF_00026_nnIntegral ν (fun y => μ (TINT_DEF_00031_sectionY N0 y)) = 0 :=
      (TINT_THM_00036_productMeasure_spec μ ν hμ hν).1 N0 hN0m ▸ hN00
    obtain ⟨F1, hF1m, hF10, hF1s⟩ := (TINT_PRO_00032_zero_and_finite_ae ν hSec.2.1).1.mp hN00'
    let NY : Set Y := { y | TINT_DEF_00026_nnIntegral μ (fun x => extAbs (h (x, y))) = posInf }
    have hNYm : NY ∈ N.sets := hFub.2.2.1.1
    have hNY0 : ν NY = 0 := hFub.2.2.1.2.1
    let F0 : Set Y := F1 ∪ NY
    have hF0m : F0 ∈ N.sets := N.union_mem hF1m hNYm
    have hF00 : ν F0 = 0 := by
      refine le_antisymm ?_ (zero_le _)
      have hU : F1 ∪ NY = F1 ∪ (NY \ F1) := by ext y; simp
      show ν (F1 ∪ NY) ≤ 0
      rw [hU, TINT_PRO_00026_union_disjoint ν hF1m (N.sdiff_mem hNYm hF1m)
        (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1), hF10, zero_add]
      exact hNY0 ▸ (TINT_PRO_00026_mono_and_sdiff ν (N.sdiff_mem hNYm hF1m) hNYm Set.sdiff_subset).2.1
    have hfy_ae : ∀ y ∉ F0, TINT_DEF_00028_L1Integrable μ (TINT_DEF_00031_funSectionY f y) ∧
        TINT_DEF_00028_l1Integral μ (TINT_DEF_00031_funSectionY f y) =
          TINT_DEF_00028_l1Integral μ (TINT_DEF_00031_funSectionY h y) := by
      intro y hyF
      have hyF1 : y ∉ F1 := fun h1 => hyF (Or.inl h1)
      have hyNY : y ∉ NY := fun h2 => hyF (Or.inr h2)
      have hfy_m : TINT_DEF_00023_ExtMeasurable M (TINT_DEF_00031_funSectionY f y) :=
        extMeasurable_of_complete_ae_eq hμc ((TINT_PRO_00035_section_fun_measurable M N hm).2 y)
          ((TINT_PRO_00035_section_set_measurable M N hN0m).2 y) (hF1s y hyF1)
          (fun x hx => hN0ag (x, y) hx)
      exact TINT_PRO_00033_ae_invariance μ (hFub.2.2.1.2.2 y hyNY) hfy_m
        ⟨TINT_DEF_00031_sectionY N0 y, (TINT_PRO_00035_section_set_measurable M N hN0m).2 y,
          hF1s y hyF1, fun x hx => hN0ag (x, y) hx⟩
    refine ⟨F0, hF0m, hF00, fun y hy => (hfy_ae y hy).1, fun Ψ hΨ => ?_⟩
    let IXh : Y → ℝ := fun y =>
      if y ∈ NY then 0 else TINT_DEF_00028_l1Integral μ (TINT_DEF_00031_funSectionY h y)
    have hΨ_ag : ∀ y ∉ F0, Ψ y = ofRealFun IXh y := fun y hy => by
      have hyNY : y ∉ NY := fun h2 => hy (Or.inr h2)
      rw [hΨ y hy, (hfy_ae y hy).2]
      simp [ofRealFun, IXh, hyNY]
    have hΨm : TINT_DEF_00023_ExtMeasurable N Ψ :=
      extMeasurable_of_complete_ae_eq hνc hFub.2.2.2.1.1.1 hF0m hF00 hΨ_ag
    have hres := TINT_PRO_00033_ae_invariance ν hFub.2.2.2.1.1 hΨm ⟨F0, hF0m, hF00, hΨ_ag⟩
    refine ⟨hres.1, ?_⟩
    rw [hbar_int, hFub.2.2.2.2.2, hres.2]; rfl

/-! ### `TINT-CEX-00017` (§7.4.4, `choice-use: AC_omega`): Diagonal en `[0, 1]²` bajo `λ₁ × #` -/

/-- Medida de conteo general `#` sobre un tipo arbitrario `α` y cualquier `σ`-álgebra `M`. -/
noncomputable def countingValGen {α : Type*} (E : Set α) : TINT_DEF_00015_NNExtReal := by
  classical
  exact if h : E.Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf

noncomputable def countingMeasureGen {α : Type*} (M : TINT_DEF_00017_SigmaAlgebra α) :
    TINT_DEF_00020_Measure M where
  toFun := countingValGen
  empty := by
    unfold countingValGen
    rw [dif_pos Set.finite_empty]
    simp [zero_def]
  iUnion_disjoint f _ hdisj := by
    classical
    by_cases hfin : (⋃ n, f n).Finite
    · have hf_fin : ∀ n, (f n).Finite := fun n => hfin.subset (Set.subset_iUnion f n)
      let posIdx : Set ℕ := { n | (f n).Nonempty }
      have hpos_fin : posIdx.Finite := by
        let g : posIdx → hfin.toFinset := fun n =>
          ⟨n.2.choose, hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨n.1, n.2.choose_spec⟩)⟩
        have hg_inj : Function.Injective g := by
          intro n₁ n₂ hEq
          have hv : n₁.2.choose = n₂.2.choose := congrArg Subtype.val hEq
          by_contra hne
          have hne_val : n₁.1 ≠ n₂.1 := fun h => hne (Subtype.ext h)
          exact Set.disjoint_left.mp (hdisj hne_val) n₁.2.choose_spec (hv ▸ n₂.2.choose_spec)
        have hfin_sub : Finite posIdx := Finite.of_injective g hg_inj
        exact Set.toFinite posIdx
      let m : ℕ := if hne : hpos_fin.toFinset.Nonempty then hpos_fin.toFinset.max' hne + 1 else 0
      have hvanish : ∀ n, m ≤ n → countingValGen (f n) = 0 := by
        intro n hn
        have hempty : f n = ∅ := by
          by_contra hne
          have hmem : n ∈ hpos_fin.toFinset :=
            hpos_fin.mem_toFinset.mpr (Set.nonempty_iff_ne_empty.mpr hne)
          have hne_fin : hpos_fin.toFinset.Nonempty := ⟨n, hmem⟩
          have hle := Finset.le_max' hpos_fin.toFinset n hmem
          dsimp only [m] at hn; rw [dif_pos hne_fin] at hn; omega
        rw [hempty]; unfold countingValGen; rw [dif_pos Set.finite_empty]; simp [zero_def]
      rw [extSeries_eq_finset_sum_of_vanish hvanish]
      unfold countingValGen; rw [dif_pos hfin]
      have hcard_eq : hfin.toFinset = (Finset.range m).biUnion (fun n => (hf_fin n).toFinset) := by
        ext k
        simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨n, hkn⟩
          have hmem : n ∈ hpos_fin.toFinset := hpos_fin.mem_toFinset.mpr ⟨k, hkn⟩
          have hne_fin : hpos_fin.toFinset.Nonempty := ⟨n, hmem⟩
          have hlt : n < m := by
            dsimp only [m]; rw [dif_pos hne_fin]
            exact Nat.lt_succ_of_le (Finset.le_max' hpos_fin.toFinset n hmem)
          exact ⟨n, hlt, hkn⟩
        · rintro ⟨n, _, hkn⟩; exact ⟨n, hkn⟩
      have hdisj_fin : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun n => (hf_fin n).toFinset) := by
        intro i _ j _ hij
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro k hki hkj
        exact Set.disjoint_left.mp (hdisj hij)
          ((hf_fin i).mem_toFinset.mp hki) ((hf_fin j).mem_toFinset.mp hkj)
      have hcard : hfin.toFinset.card = ∑ n ∈ Finset.range m, (hf_fin n).toFinset.card := by
        rw [hcard_eq, Finset.card_biUnion hdisj_fin]
      have hsum_cast : (∑ n ∈ Finset.range m,
          if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) =
          finite ((∑ n ∈ Finset.range m, (hf_fin n).toFinset.card : ℕ) : ℝ) (Nat.cast_nonneg _) := by
        have h1 : ∀ n ∈ Finset.range m,
            (if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) =
            ofReal ((hf_fin n).toFinset.card : ℝ) := fun n _ => by
          rw [dif_pos (hf_fin n), ofReal_of_nonneg (Nat.cast_nonneg _)]
        rw [Finset.sum_congr rfl h1, sum_finite _ _ (fun n _ => Nat.cast_nonneg _),
            ofReal_of_nonneg (Finset.sum_nonneg fun n _ => Nat.cast_nonneg _)]
        exact ext_finite (by push_cast; rfl)
      rw [hsum_cast, ← hcard]
    · unfold countingValGen; rw [dif_neg hfin]
      refine le_antisymm ?_ (le_posInf _)
      by_cases hex_inf : ∃ n, ¬ (f n).Finite
      · obtain ⟨n₀, hn₀⟩ := hex_inf
        have h1 := TINT_DEF_00016_term_le_extSeries
          (fun n => if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) n₀
        rw [dif_neg hn₀] at h1; exact h1
      · push Not at hex_inf
        by_contra hlt
        have hlt' : TINT_DEF_00016_extSeries
            (fun n => if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) <
            posInf := lt_of_not_ge hlt
        obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt'
        have hmany : ∀ k : ℕ, ∃ F : Finset ℕ, F.card = k ∧ ∀ n ∈ F, (f n).Nonempty := by
          intro k
          induction k with
          | zero => exact ⟨∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
          | succ k ih =>
            obtain ⟨F, hFcard, hFne⟩ := ih
            have hU_F_fin : (⋃ n ∈ F, f n).Finite := F.finite_toSet.biUnion fun n _ => hex_inf n
            have hnot_sub : ¬ (⋃ n, f n) ⊆ (⋃ n ∈ F, f n) := fun hsub => hfin (hU_F_fin.subset hsub)
            rw [Set.not_subset] at hnot_sub
            obtain ⟨x, hxU, hxnot⟩ := hnot_sub
            obtain ⟨n₀, hxn₀⟩ := Set.mem_iUnion.mp hxU
            have hn₀_not : n₀ ∉ F := fun hmem =>
              hxnot (Set.mem_iUnion.mpr ⟨n₀, Set.mem_iUnion.mpr ⟨hmem, hxn₀⟩⟩)
            refine ⟨insert n₀ F, by rw [Finset.card_insert_of_notMem hn₀_not, hFcard], fun n hn => ?_⟩
            rcases Finset.mem_insert.mp hn with rfl | hmem
            · exact ⟨x, hxn₀⟩
            · exact hFne n hmem
        obtain ⟨k, hk⟩ := exists_nat_gt S
        obtain ⟨F, hFcard, hFne⟩ := hmany k
        have hleF : (∑ n ∈ F,
            if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) ≤
            finite S hS := hSeq ▸ finset_sum_le_extSeries _ F
        have hge : finite (k : ℝ) (Nat.cast_nonneg k) ≤
            ∑ n ∈ F, if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf := by
          have h1 : ∀ n ∈ F,
              finite (1 : ℝ) zero_le_one ≤
                (if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) := by
            intro n hn
            rw [dif_pos (hex_inf n)]
            obtain ⟨x, hx⟩ := hFne n hn
            have hpos : 1 ≤ (hex_inf n).toFinset.card :=
              Finset.card_pos.mpr ⟨x, (hex_inf n).mem_toFinset.mpr hx⟩
            show (1 : ℝ) ≤ ((hex_inf n).toFinset.card : ℝ)
            exact_mod_cast hpos
          have hind : ∀ G : Finset ℕ,
              (∀ n ∈ G, finite (1 : ℝ) zero_le_one ≤
                (if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf)) →
              finite (G.card : ℝ) (Nat.cast_nonneg _) ≤
                ∑ n ∈ G, if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf := by
            intro G
            induction G using Finset.induction_on with
            | empty => intro _; simp; exact le_refl _
            | @insert a G' ha ih =>
              intro hG
              rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
              have hEq : finite (((G'.card + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) =
                  finite (1 : ℝ) zero_le_one + finite (G'.card : ℝ) (Nat.cast_nonneg _) := by
                rw [finite_add_finite]; exact ext_finite (by push_cast; ring)
              rw [hEq]
              exact add_le_add' (hG a (Finset.mem_insert_self a G'))
                (ih fun n hn => hG n (Finset.mem_insert_of_mem hn))
          simpa [hFcard] using hind F h1
        have hreal : (k : ℝ) ≤ S := finite_le_finite.mp (le_trans hge hleF)
        linarith

/-- Subtipo unidad `[0, 1]`. -/
abbrev UnitInterval := { x : ℝ // x ∈ Set.Icc (0 : ℝ) 1 }

/-- `σ`-álgebra de Borel sobre `[0, 1]` como traza de `ℬ(ℝ)`. -/
def TINT_CEX_00017_borelUnit : TINT_DEF_00017_SigmaAlgebra UnitInterval where
  sets := { E | ∃ B ∈ TINT_DEF_00019_borelSigmaR.sets, E = Subtype.val ⁻¹' B }
  univ_mem := ⟨Set.univ, TINT_DEF_00019_borelSigmaR.univ_mem, rfl⟩
  compl_mem := by
    rintro E ⟨B, hB, rfl⟩
    exact ⟨Bᶜ, TINT_DEF_00019_borelSigmaR.compl_mem hB, rfl⟩
  iUnion_mem := fun f hf => by
    classical
    refine ⟨⋃ k, (hf k).choose, TINT_DEF_00019_borelSigmaR.iUnion_mem _ fun k => (hf k).choose_spec.1, ?_⟩
    rw [Set.preimage_iUnion]
    congr 1; funext k; exact (hf k).choose_spec.2

/-- Medida de Lebesgue restringida a `([0, 1], ℬ([0, 1]))`. -/
noncomputable def TINT_CEX_00017_lebesgueUnit : TINT_DEF_00020_Measure TINT_CEX_00017_borelUnit where
  toFun E := TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' E)
  empty := by simp [TINT_DEF_00022_lebesgueMeasure1D.empty]
  iUnion_disjoint f hf hdisj := by
    rw [Set.image_iUnion]
    have hmeas : ∀ k, Subtype.val '' f k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => by
      obtain ⟨B, hB, hEq⟩ := hf k
      have hIm : Subtype.val '' f k = B ∩ Set.Icc (0 : ℝ) 1 := by
        rw [hEq]; ext x
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨hxI, hxB⟩ => ⟨hxB, hxI⟩, fun ⟨hxB, hxI⟩ => ⟨hxI, hxB⟩⟩
      rw [hIm]
      have hB1 : TINT_DEF_00022_embed1D '' B ∈ (TINT_DEF_00019_borelSigma 1).sets := by
        let M1 : TINT_DEF_00017_SigmaAlgebra ℝ := {
          sets := { S | TINT_DEF_00022_embed1D '' S ∈ (TINT_DEF_00019_borelSigma 1).sets }
          univ_mem := by
            show TINT_DEF_00022_embed1D '' Set.univ ∈ (TINT_DEF_00019_borelSigma 1).sets
            rw [Set.image_univ_of_surjective TINT_DEF_00022_embed1D.surjective]
            exact (TINT_DEF_00019_borelSigma 1).univ_mem
          compl_mem := fun {S} hS => by
            show TINT_DEF_00022_embed1D '' Sᶜ ∈ (TINT_DEF_00019_borelSigma 1).sets
            rw [Set.image_compl_eq TINT_DEF_00022_embed1D.bijective]
            exact (TINT_DEF_00019_borelSigma 1).compl_mem hS
          iUnion_mem := fun g hg => by
            show TINT_DEF_00022_embed1D '' (⋃ j, g j) ∈ (TINT_DEF_00019_borelSigma 1).sets
            rw [Set.image_iUnion]
            exact (TINT_DEF_00019_borelSigma 1).iUnion_mem _ hg
        }
        exact hB M1 fun U hU => by
          show TINT_DEF_00022_embed1D '' U ∈ (TINT_DEF_00019_borelSigma 1).sets
          refine TINT_DEF_00019_open_mem_borel ((isOpenN_one_iff_isOpen _).mpr ?_)
          have hEqU : { t : ℝ | (fun _ : Fin 1 => t) ∈ TINT_DEF_00022_embed1D '' U } = U := by
            ext t; simp only [Set.mem_setOf_eq, Set.mem_image]
            constructor
            · rintro ⟨s, hs, heq⟩
              have : s = t := congrFun heq 0
              exact this ▸ hs
            · intro ht; exact ⟨t, ht, rfl⟩
          rw [hEqU]
          exact hU
      have hB_L1 : B ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
        intro T
        change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' T) =
          TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (T ∩ B)) +
          TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (T \ B))
        rw [Set.image_inter TINT_DEF_00022_embed1D.injective,
            Set.image_sdiff TINT_DEF_00022_embed1D.injective]
        exact TINT_THM_00025_borel_subset_lebesgue 1 hB1 (TINT_DEF_00022_embed1D '' T)
      exact TINT_DEF_00022_lebesgueSigma1D.inter_mem hB_L1
        (by
          -- `[0, 1]` es Lebesgue-medible en `ℝ`
          have hI1 : TINT_DEF_00022_embed1D '' Set.Icc (0 : ℝ) 1 =
              TINT_DEF_00018_closedBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => 1) := by
            ext v
            simp only [Set.mem_image, Set.mem_Icc, TINT_DEF_00018_closedBox, Set.mem_setOf_eq]
            constructor
            · rintro ⟨t, ht, rfl⟩ i; exact ht
            · intro hv; exact ⟨v 0, hv 0, by ext i; rw [Fin.eq_zero i]; rfl⟩
          intro T
          change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' T) =
            TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (T ∩ Set.Icc 0 1)) +
            TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (T \ Set.Icc 0 1))
          rw [Set.image_inter TINT_DEF_00022_embed1D.injective,
              Set.image_sdiff TINT_DEF_00022_embed1D.injective, hI1]
          exact TINT_THM_00025_borel_subset_lebesgue 1
            (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _)) (TINT_DEF_00022_embed1D '' T))
    -- Nota: `TINT_DEF_00022_lebesgueSigma1D` es Carathéodory sobre `lebesgueOuter1D`
    exact TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint
      (fun k => Subtype.val '' f k) hmeas
      (fun i j hij => Set.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨u₁, hu₁, rfl⟩ := h1
        obtain ⟨u₂, hu₂, hEq⟩ := h2
        have := Subtype.ext hEq; subst this
        exact Set.disjoint_left.mp (hdisj hij) hu₁ hu₂)

/-- Medida de conteo `#` sobre `([0, 1], ℬ([0, 1]))`. -/
noncomputable def TINT_CEX_00017_countingUnit : TINT_DEF_00020_Measure TINT_CEX_00017_borelUnit :=
  countingMeasureGen TINT_CEX_00017_borelUnit

/-- Diagonal `Δ := {(x, x) | x ∈ [0, 1]} ⊆ [0, 1] × [0, 1]`. -/
def TINT_CEX_00017_diagonal : Set (UnitInterval × UnitInterval) :=
  { p | p.1 = p.2 }

/-- `TINT-CEX-00017` (§7.4.4, `choice-use: AC_omega`):
(1) La medida de conteo sobre `[0, 1]` NO es `σ`-finita;
(2) `Δ ∈ ℬ([0, 1]) ⊗ ℬ([0, 1])` (vía `Δ = ⋂_{k ≥ 1} ⋃_{j=0}^{k-1} [j/k, (j+1)/k]²`);
(3) `∫_{[0,1]} (∫_{[0,1]} 1_Δ(x, y) d#(y)) dλ₁(x) = 1 ≠ 0 = ∫_{[0,1]} (∫_{[0,1]} 1_Δ(x, y) dλ₁(x)) d#(y)`. -/
theorem TINT_CEX_00017_diagonal_non_sigma_finite :
    ¬ TINT_DEF_00020_IsSigmaFinite TINT_CEX_00017_countingUnit ∧
    TINT_CEX_00017_diagonal ∈
      (TINT_DEF_00031_productSigma TINT_CEX_00017_borelUnit TINT_CEX_00017_borelUnit).sets ∧
    TINT_DEF_00026_nnIntegral TINT_CEX_00017_lebesgueUnit
        (fun x => TINT_DEF_00026_nnIntegral TINT_CEX_00017_countingUnit
          (fun y => TINT_DEF_00024_nnIndicator TINT_CEX_00017_diagonal (x, y))) = 1 ∧
    TINT_DEF_00026_nnIntegral TINT_CEX_00017_countingUnit
        (fun y => TINT_DEF_00026_nnIntegral TINT_CEX_00017_lebesgueUnit
          (fun x => TINT_DEF_00024_nnIndicator TINT_CEX_00017_diagonal (x, y))) = 0 := by
  have hIcc_borel : ∀ a b : ℝ, Set.Icc a b ∈ TINT_DEF_00019_borelSigmaR.sets := fun a b => by
    have hcl : IsClosed (Set.Icc a b) := isClosed_Icc
    have hco : (Set.Icc a b)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr hcl.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco
  have hsing_meas : ∀ x : UnitInterval, ({x} : Set UnitInterval) ∈ TINT_CEX_00017_borelUnit.sets := fun x => by
    refine ⟨Set.Icc x.1 x.1, hIcc_borel x.1 x.1, ?_⟩
    ext y; simp [le_antisymm_iff]
  have hsing_leb0 : ∀ x : UnitInterval, TINT_CEX_00017_lebesgueUnit ({x} : Set UnitInterval) = 0 := fun x => by
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (Subtype.val '' ({x} : Set UnitInterval))) = 0
    have hEq : TINT_DEF_00022_embed1D '' (Subtype.val '' ({x} : Set UnitInterval)) =
        TINT_DEF_00018_closedBox (fun _ : Fin 1 => x.1) (fun _ : Fin 1 => x.1) := by
      ext v; simp only [Set.image_singleton, Set.mem_singleton_iff, TINT_DEF_00018_closedBox,
        Set.mem_setOf_eq]
      constructor
      · rintro rfl i; exact ⟨le_refl _, le_refl _⟩
      · intro hv; ext i; rw [Fin.eq_zero i]; exact le_antisymm (hv 0).2 (hv 0).1
    rw [hEq, TINT_THM_00025_box_vol.1 _ _ (fun _ => le_refl _)]
    simp; rfl
  have huniv_leb1 : TINT_CEX_00017_lebesgueUnit (Set.univ : Set UnitInterval) = 1 := by
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (Subtype.val '' (Set.univ : Set UnitInterval))) = 1
    have hEq : TINT_DEF_00022_embed1D '' (Subtype.val '' (Set.univ : Set UnitInterval)) =
        TINT_DEF_00018_closedBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => 1) := by
      ext v; simp only [Set.mem_image, Set.mem_univ, true_and, TINT_DEF_00018_closedBox, Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, ⟨⟨t, ht⟩, rfl⟩, rfl⟩ i; exact ht
      · intro hv; exact ⟨v 0, ⟨⟨v 0, hv 0⟩, rfl⟩, by ext i; rw [Fin.eq_zero i]; rfl⟩
    rw [hEq, TINT_THM_00025_box_vol.1 _ _ (fun _ => zero_le_one)]
    simp; rfl
  -- (1) `#` no es `σ`-finita sobre `[0, 1]`
  have hnot_sf : ¬ TINT_DEF_00020_IsSigmaFinite TINT_CEX_00017_countingUnit := by
    rintro ⟨W, hWm, hWcov, hWfin⟩
    have hW_finite : ∀ k, (W k).Finite := fun k => by
      by_contra hinf
      have hval : TINT_CEX_00017_countingUnit (W k) = posInf := by
        change countingValGen (W k) = posInf
        unfold countingValGen; rw [dif_neg hinf]
      exact lt_irrefl posInf (hval ▸ hWfin k)
    have hW0 : ∀ k, TINT_CEX_00017_lebesgueUnit (W k) = 0 := fun k => by
      have hfin := hW_finite k
      have hEq : W k = ⋃ x ∈ hfin.toFinset, ({x} : Set UnitInterval) := by ext y; simp
      rw [hEq]
      have hle : ∀ F : Finset UnitInterval,
          TINT_CEX_00017_lebesgueUnit (⋃ x ∈ F, ({x} : Set UnitInterval)) = 0 := by
        intro F
        induction F using Finset.induction_on with
        | empty => simpa using TINT_CEX_00017_lebesgueUnit.empty
        | @insert a F' ha ih =>
          have hU : (⋃ x ∈ insert a F', ({x} : Set UnitInterval)) =
              ({a} : Set UnitInterval) ∪ ⋃ x ∈ F', ({x} : Set UnitInterval) := by ext y; simp
          rw [hU]
          have hF'm : (⋃ x ∈ F', ({x} : Set UnitInterval)) ∈ TINT_CEX_00017_borelUnit.sets :=
            TINT_CEX_00017_borelUnit.biUnion_finset_mem F' _ fun x _ => hsing_meas x
          have hdisj : Disjoint ({a} : Set UnitInterval) (⋃ x ∈ F', ({x} : Set UnitInterval)) :=
            Set.disjoint_left.mpr fun y hy1 hy2 => by
              simp only [Set.mem_singleton_iff] at hy1; subst hy1
              simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hy2
              obtain ⟨x, hxF', rfl⟩ := hy2; exact ha hxF'
          rw [TINT_PRO_00026_union_disjoint TINT_CEX_00017_lebesgueUnit (hsing_meas a) hF'm hdisj,
              hsing_leb0 a, ih, add_zero]
      exact hle hfin.toFinset
    have h1le0 : (1 : TINT_DEF_00015_NNExtReal) ≤ 0 := by
      rw [← huniv_leb1, ← hWcov]
      calc TINT_CEX_00017_lebesgueUnit (⋃ k, W k)
          ≤ TINT_DEF_00016_extSeries (fun k => TINT_CEX_00017_lebesgueUnit (W k)) :=
            TINT_PRO_00026_countable_subadditivity TINT_CEX_00017_lebesgueUnit W hWm
        _ = 0 := by simp [hW0, TINT_DEF_00016_extSeries_zero]
    have hcontra : (1 : ℝ) ≤ 0 := h1le0
    linarith
  -- (2) `Δ = ⋂_k ⋃_{j < k+1} [j/(k+1), (j+1)/(k+1)]² ∈ ℬ([0, 1]) ⊗ ℬ([0, 1])`
  have hdiag_meas : TINT_CEX_00017_diagonal ∈
      (TINT_DEF_00031_productSigma TINT_CEX_00017_borelUnit TINT_CEX_00017_borelUnit).sets := by
    let Icell : ℕ → ℕ → Set UnitInterval := fun k j =>
      Subtype.val ⁻¹' Set.Icc ((j : ℝ) / ((k : ℝ) + 1)) (((j : ℝ) + 1) / ((k : ℝ) + 1))
    have hEq : TINT_CEX_00017_diagonal =
        ⋂ k : ℕ, ⋃ j ∈ Finset.range (k + 1), (Icell k j ×ˢ Icell k j) := by
      ext ⟨x, y⟩
      simp only [TINT_CEX_00017_diagonal, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion,
        Finset.mem_range, Set.mem_prod, Icell, Set.mem_preimage, Set.mem_Icc]
      constructor
      · rintro rfl k
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        let j : ℕ := min k (Nat.floor (x.1 * ((k : ℝ) + 1)))
        have hjlt : j < k + 1 := Nat.lt_succ_of_le (min_le_left _ _)
        refine ⟨j, hjlt, ?_, ?_⟩
        · by_cases hle : Nat.floor (x.1 * ((k : ℝ) + 1)) ≤ k
          · have hj : j = Nat.floor (x.1 * ((k : ℝ) + 1)) := min_eq_right hle
            rw [hj]
            have h1 : (Nat.floor (x.1 * ((k : ℝ) + 1)) : ℝ) ≤ x.1 * ((k : ℝ) + 1) :=
              Nat.floor_le (mul_nonneg x.2.1 (le_of_lt hkpos))
            have h2 : x.1 * ((k : ℝ) + 1) < (Nat.floor (x.1 * ((k : ℝ) + 1)) : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            exact ⟨(div_le_iff₀ hkpos).mpr h1, (le_div_iff₀ hkpos).mpr (le_of_lt h2)⟩
          · have hj : j = k := min_eq_left (le_of_not_ge hle)
            rw [hj]
            have hgt : k < Nat.floor (x.1 * ((k : ℝ) + 1)) := not_le.mp hle
            have h1 : (k : ℝ) ≤ x.1 * ((k : ℝ) + 1) := by
              have hfl : (Nat.floor (x.1 * ((k : ℝ) + 1)) : ℝ) ≤ x.1 * ((k : ℝ) + 1) :=
                Nat.floor_le (mul_nonneg x.2.1 (le_of_lt hkpos))
              have hcast : (k : ℝ) ≤ (Nat.floor (x.1 * ((k : ℝ) + 1)) : ℝ) := by exact_mod_cast (le_of_lt hgt)
              linarith
            have h2 : x.1 * ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by nlinarith [x.2.2]
            exact ⟨(div_le_iff₀ hkpos).mpr h1, (le_div_iff₀ hkpos).mpr h2⟩
        · by_cases hle : Nat.floor (x.1 * ((k : ℝ) + 1)) ≤ k
          · have hj : j = Nat.floor (x.1 * ((k : ℝ) + 1)) := min_eq_right hle
            rw [hj]
            have h1 : (Nat.floor (x.1 * ((k : ℝ) + 1)) : ℝ) ≤ x.1 * ((k : ℝ) + 1) :=
              Nat.floor_le (mul_nonneg x.2.1 (le_of_lt hkpos))
            have h2 : x.1 * ((k : ℝ) + 1) < (Nat.floor (x.1 * ((k : ℝ) + 1)) : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            exact ⟨(div_le_iff₀ hkpos).mpr h1, (le_div_iff₀ hkpos).mpr (le_of_lt h2)⟩
          · have hj : j = k := min_eq_left (le_of_not_ge hle)
            rw [hj]
            have hgt : k < Nat.floor (x.1 * ((k : ℝ) + 1)) := not_le.mp hle
            have h1 : (k : ℝ) ≤ x.1 * ((k : ℝ) + 1) := by
              have hfl : (Nat.floor (x.1 * ((k : ℝ) + 1)) : ℝ) ≤ x.1 * ((k : ℝ) + 1) :=
                Nat.floor_le (mul_nonneg x.2.1 (le_of_lt hkpos))
              have hcast : (k : ℝ) ≤ (Nat.floor (x.1 * ((k : ℝ) + 1)) : ℝ) := by exact_mod_cast (le_of_lt hgt)
              linarith
            have h2 : x.1 * ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by nlinarith [x.2.2]
            exact ⟨(div_le_iff₀ hkpos).mpr h1, (le_div_iff₀ hkpos).mpr h2⟩
      · intro hall
        ext
        by_contra hne
        have hpos : 0 < |x.1 - y.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        obtain ⟨j, _, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hall k
        have hdiff : ((j : ℝ) + 1) / ((k : ℝ) + 1) - (j : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
          rw [← sub_div]; ring
        have habs : |x.1 - y.1| ≤ 1 / ((k : ℝ) + 1) := by
          rw [abs_le]; constructor <;> linarith
        linarith
    rw [hEq]
    refine (TINT_DEF_00031_productSigma TINT_CEX_00017_borelUnit TINT_CEX_00017_borelUnit).iInter_mem _ fun k => ?_
    refine (TINT_DEF_00031_productSigma TINT_CEX_00017_borelUnit TINT_CEX_00017_borelUnit).biUnion_finset_mem
      (Finset.range (k + 1)) _ fun j _ => ?_
    exact rect_mem_productSigma ⟨_, hIcc_borel _ _, rfl⟩ ⟨_, hIcc_borel _ _, rfl⟩
  -- (3a) `∫_{[0,1]} (∫_{[0,1]} 1_Δ(x, y) d#(y)) dλ₁(x) = 1`
  have hIter1 : TINT_DEF_00026_nnIntegral TINT_CEX_00017_lebesgueUnit
      (fun x => TINT_DEF_00026_nnIntegral TINT_CEX_00017_countingUnit
        (fun y => TINT_DEF_00024_nnIndicator TINT_CEX_00017_diagonal (x, y))) = 1 := by
    have hinner : ∀ x : UnitInterval,
        TINT_DEF_00026_nnIntegral TINT_CEX_00017_countingUnit
          (fun y => TINT_DEF_00024_nnIndicator TINT_CEX_00017_diagonal (x, y)) = 1 := by
      intro x
      have hEq : (fun y => TINT_DEF_00024_nnIndicator TINT_CEX_00017_diagonal (x, y)) =
          fun y => 1 * TINT_DEF_00024_nnIndicator ({x} : Set UnitInterval) y := funext fun y => by
        rw [one_mul]; unfold TINT_DEF_00024_nnIndicator TINT_CEX_00017_diagonal
        by_cases h : y = x
        · subst h; simp
        · simp [Ne.symm h, h]
      rw [hEq, nnIntegral_const_mul_nnIndicator TINT_CEX_00017_countingUnit 1 (hsing_meas x), one_mul]
      change countingValGen ({x} : Set UnitInterval) = 1
      unfold countingValGen
      rw [dif_pos (Set.finite_singleton x)]
      simp; rfl
    simp_rw [hinner]
    have hEq1 : (fun _ : UnitInterval => (1 : TINT_DEF_00015_NNExtReal)) =
        fun x => 1 * TINT_DEF_00024_nnIndicator (Set.univ : Set UnitInterval) x := funext fun x => by
      unfold TINT_DEF_00024_nnIndicator; simp
    rw [hEq1, nnIntegral_const_mul_nnIndicator TINT_CEX_00017_lebesgueUnit 1
      TINT_CEX_00017_borelUnit.univ_mem, one_mul, huniv_leb1]
  -- (3b) `∫_{[0,1]} (∫_{[0,1]} 1_Δ(x, y) dλ₁(x)) d#(y) = 0`
  have hIter2 : TINT_DEF_00026_nnIntegral TINT_CEX_00017_countingUnit
      (fun y => TINT_DEF_00026_nnIntegral TINT_CEX_00017_lebesgueUnit
        (fun x => TINT_DEF_00024_nnIndicator TINT_CEX_00017_diagonal (x, y))) = 0 := by
    have hinner : ∀ y : UnitInterval,
        TINT_DEF_00026_nnIntegral TINT_CEX_00017_lebesgueUnit
          (fun x => TINT_DEF_00024_nnIndicator TINT_CEX_00017_diagonal (x, y)) = 0 := by
      intro y
      have hEq : (fun x => TINT_DEF_00024_nnIndicator TINT_CEX_00017_diagonal (x, y)) =
          fun x => 1 * TINT_DEF_00024_nnIndicator ({y} : Set UnitInterval) x := funext fun x => by
        rw [one_mul]; unfold TINT_DEF_00024_nnIndicator TINT_CEX_00017_diagonal
        by_cases h : x = y
        · subst h; simp
        · simp [h]
      rw [hEq, nnIntegral_const_mul_nnIndicator TINT_CEX_00017_lebesgueUnit 1 (hsing_meas y),
          one_mul, hsing_leb0 y]
    simp_rw [hinner]
    exact (TINT_PRO_00032_zero_and_finite_ae TINT_CEX_00017_countingUnit
      (show TINT_DEF_00023_NNMeasurable TINT_CEX_00017_borelUnit (fun _ => 0)
        from extMeasurable_const _ (.finite 0))).1.mpr (ae_of_all _ fun _ => rfl)
  exact ⟨hnot_sf, hdiag_meas, hIter1, hIter2⟩

/-! ### `TINT-CEX-00018` (§7.4.5, `choice-use: none`): Banda alternada en `ℕ × ℕ` bajo `# ⊗ #` -/

/-- Banda alternada `a(m, n) = 1` si `m = n`, `-1` si `n = m + 1`, y `0` en otro caso. -/
def TINT_CEX_00018_band (p : ℕ × ℕ) : ℝ :=
  if p.1 = p.2 then 1 else if p.2 = p.1 + 1 then -1 else 0

/-- La medida de conteo `#` sobre `(ℕ, 𝒫(ℕ))` es `σ`-finita (sin elección). -/
lemma countingMeasure_nat_isSigmaFinite :
    TINT_DEF_00020_IsSigmaFinite TINT_CEX_00013_countingMeasure := by
  let W : ℕ → Set ℕ := fun k => { n | n ≤ k }
  refine ⟨W, fun _ => trivial, ?_, fun k => ?_⟩
  · ext n; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, W, Set.mem_setOf_eq]; exact ⟨n, le_refl n⟩
  · change TINT_CEX_00013_countingVal (W k) < posInf
    unfold TINT_CEX_00013_countingVal
    have hfin : (W k).Finite := Set.finite_le_nat k
    rw [dif_pos hfin]
    exact finite_lt_posInf _ _

/-- `𝒫(ℕ) ⊗ 𝒫(ℕ) = 𝒫(ℕ × ℕ)` explícitamente sin elección (vía emparejamiento de Cantor). -/
lemma productSigma_powerset_nat :
    TINT_DEF_00031_productSigma (TINT_DEF_00020_powersetSigma ℕ) (TINT_DEF_00020_powersetSigma ℕ) =
      TINT_DEF_00020_powersetSigma (ℕ × ℕ) := by
  ext E
  simp only [TINT_DEF_00020_powersetSigma, Set.mem_univ, iff_true]
  let φ : ℕ ≃ ℕ × ℕ := TINT_THM_00022_cantorEquiv.symm
  classical
  let Ek : ℕ → Set (ℕ × ℕ) := fun k =>
    if φ k ∈ E then ({(φ k).1} : Set ℕ) ×ˢ ({(φ k).2} : Set ℕ) else ∅
  have hEkm : ∀ k, Ek k ∈
      (TINT_DEF_00031_productSigma (TINT_DEF_00020_powersetSigma ℕ)
        (TINT_DEF_00020_powersetSigma ℕ)).sets := fun k => by
    dsimp only [Ek]
    split_ifs
    · exact rect_mem_productSigma trivial trivial
    · exact (TINT_DEF_00031_productSigma _ _).empty_mem
  have hEq : E = ⋃ k, Ek k := by
    ext ⟨m, n⟩
    simp only [Set.mem_iUnion, Ek]
    constructor
    · intro hmn
      refine ⟨φ.symm (m, n), ?_⟩
      rw [Equiv.apply_symm_apply, if_pos hmn]; simp
    · rintro ⟨k, hk⟩
      by_cases hmem : φ k ∈ E
      · rw [if_pos hmem] at hk
        simp only [Set.mem_prod, Set.mem_singleton_iff] at hk
        have hp : (m, n) = φ k := Prod.ext hk.1 hk.2
        rwa [hp]
      · rw [if_neg hmem] at hk; exact False.elim hk
  rw [hEq]
  exact (TINT_DEF_00031_productSigma _ _).iUnion_mem Ek hEkm

/-- Auxiliar: para cualquier `g : ℕ → [0, +∞]`, `∫_ℕ g d# = ∑_{k=0}^∞ g(k)`. -/
lemma nnIntegral_countingMeasure_nat (g : ℕ → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00026_nnIntegral TINT_CEX_00013_countingMeasure g = TINT_DEF_00016_extSeries g := by
  have hEq : g = fun n => TINT_DEF_00016_extSeries
      (fun k => g k * TINT_DEF_00024_nnIndicator ({k} : Set ℕ) n) := by
    ext n
    have hvan : ∀ k, k ≠ n → g k * TINT_DEF_00024_nnIndicator ({k} : Set ℕ) n = 0 := fun k hne => by
      unfold TINT_DEF_00024_nnIndicator; rw [if_neg (fun h => hne h.symm), mul_zero]
    rw [extSeries_eq_finset_sum_of_vanish (m := n + 1) (fun k hk => hvan k (by omega))]
    rw [Finset.sum_eq_single n]
    · unfold TINT_DEF_00024_nnIndicator; simp
    · intro k _ hne; exact hvan k hne
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  conv_lhs => rw [hEq]
  rw [(TINT_COR_00007_beppo_levi_series TINT_CEX_00013_countingMeasure
    (fun k n => g k * TINT_DEF_00024_nnIndicator ({k} : Set ℕ) n)
    (fun k _ => trivial)).2]
  congr 1; funext k
  rw [nnIntegral_const_mul_nnIndicator TINT_CEX_00013_countingMeasure (g k) trivial]
  have h1 : TINT_CEX_00013_countingMeasure ({k} : Set ℕ) = 1 := by
    change TINT_CEX_00013_countingVal ({k} : Set ℕ) = 1
    unfold TINT_CEX_00013_countingVal
    rw [dif_pos (Set.finite_singleton k)]
    simp; rfl
  rw [h1, mul_one]

/-- `TINT-CEX-00018` (§7.4.5, `choice-use: none`):
Sobre `(ℕ × ℕ, 𝒫(ℕ) ⊗ 𝒫(ℕ), # ⊗ #)` (con `#` `σ`-finita):
(1) `a` es medible pero `∫_{ℕ×ℕ} |a| d(# ⊗ #) = +∞` (luego `a ∉ ℒ¹(# ⊗ #)`);
(2) todas las secciones filas y columnas son integrables y ambas integrales iteradas existen en
`ℒ¹(ℕ, #)` con valores distintos: `∑_m (∑_n a(m, n)) = 0 ≠ 1 = ∑_n (∑_m a(m, n))`. -/
theorem TINT_CEX_00018_alternating_band_no_fubini :
    let μ := TINT_CEX_00013_countingMeasure
    let hμ := countingMeasure_nat_isSigmaFinite
    let μp := TINT_THM_00036_productMeasure μ μ hμ hμ
    TINT_DEF_00023_ExtMeasurable
        (TINT_DEF_00031_productSigma (TINT_DEF_00020_powersetSigma ℕ)
          (TINT_DEF_00020_powersetSigma ℕ)) (ofRealFun TINT_CEX_00018_band) ∧
    TINT_DEF_00026_nnIntegral μp (fun p => extAbs (ofRealFun TINT_CEX_00018_band p)) = posInf ∧
    ¬ TINT_DEF_00028_L1Integrable μp (ofRealFun TINT_CEX_00018_band) ∧
    (∀ m : ℕ, L1IntegrableR μ (fun n => TINT_CEX_00018_band (m, n)) ∧
      l1IntegralR μ (fun n => TINT_CEX_00018_band (m, n)) = 0) ∧
    (∀ n : ℕ, L1IntegrableR μ (fun m => TINT_CEX_00018_band (m, n)) ∧
      l1IntegralR μ (fun m => TINT_CEX_00018_band (m, n)) = if n = 0 then 1 else 0) ∧
    L1IntegrableR μ (fun m => l1IntegralR μ (fun n => TINT_CEX_00018_band (m, n))) ∧
    l1IntegralR μ (fun m => l1IntegralR μ (fun n => TINT_CEX_00018_band (m, n))) = 0 ∧
    L1IntegrableR μ (fun n => l1IntegralR μ (fun m => TINT_CEX_00018_band (m, n))) ∧
    l1IntegralR μ (fun n => l1IntegralR μ (fun m => TINT_CEX_00018_band (m, n))) = 1 := by
  intro μ hμ μp
  have hmeas : TINT_DEF_00023_ExtMeasurable
      (TINT_DEF_00031_productSigma (TINT_DEF_00020_powersetSigma ℕ)
        (TINT_DEF_00020_powersetSigma ℕ)) (ofRealFun TINT_CEX_00018_band) := by
    rw [productSigma_powerset_nat]; intro _; trivial
  -- `∫ |a| d(# ⊗ #) = +∞` por Tonelli
  have habs_inf : TINT_DEF_00026_nnIntegral μp (fun p => extAbs (ofRealFun TINT_CEX_00018_band p)) = posInf := by
    have habs_m : TINT_DEF_00023_NNMeasurable
        (TINT_DEF_00031_productSigma (TINT_DEF_00020_powersetSigma ℕ)
          (TINT_DEF_00020_powersetSigma ℕ)) (fun p => extAbs (ofRealFun TINT_CEX_00018_band p)) := by
      rw [productSigma_powerset_nat]; intro _; trivial
    rw [(TINT_THM_00037_tonelli μ μ hμ hμ habs_m).2.2.1]
    have hrow : ∀ m : ℕ,
        TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionX
          (fun p => extAbs (ofRealFun TINT_CEX_00018_band p)) m) = ofReal 2 := by
      intro m
      rw [nnIntegral_countingMeasure_nat]
      have hvan : ∀ n, m + 2 ≤ n →
          TINT_DEF_00031_funSectionX (fun p => extAbs (ofRealFun TINT_CEX_00018_band p)) m n = 0 := fun n hn => by
        dsimp only [TINT_DEF_00031_funSectionX, ofRealFun, TINT_CEX_00018_band]
        rw [if_neg (by omega), if_neg (by omega), Chapter6.DominatedConvergence.extAbs_finite, abs_zero,
          ofReal_of_nonneg (le_refl 0)]
        rfl
      rw [extSeries_eq_finset_sum_of_vanish hvan]
      have hsplit : ∑ n ∈ Finset.range (m + 2),
          TINT_DEF_00031_funSectionX (fun p => extAbs (ofRealFun TINT_CEX_00018_band p)) m n =
          extAbs (ofRealFun TINT_CEX_00018_band (m, m)) +
          extAbs (ofRealFun TINT_CEX_00018_band (m, m + 1)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hprev : ∑ n ∈ Finset.range m,
            TINT_DEF_00031_funSectionX (fun p => extAbs (ofRealFun TINT_CEX_00018_band p)) m n = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hlt := Finset.mem_range.mp hn
          dsimp only [TINT_DEF_00031_funSectionX, ofRealFun, TINT_CEX_00018_band]
          rw [if_neg (by omega), if_neg (by omega), Chapter6.DominatedConvergence.extAbs_finite, abs_zero,
            ofReal_of_nonneg (le_refl 0)]
          rfl
        rw [hprev, zero_add]; rfl
      rw [hsplit]
      have h1 : extAbs (ofRealFun TINT_CEX_00018_band (m, m)) = 1 := by
        unfold ofRealFun TINT_CEX_00018_band; rw [if_pos rfl, Chapter6.DominatedConvergence.extAbs_finite, abs_one,
          ofReal_of_nonneg zero_le_one]; rfl
      have h2 : extAbs (ofRealFun TINT_CEX_00018_band (m, m + 1)) = 1 := by
        unfold ofRealFun TINT_CEX_00018_band; rw [if_neg (by omega), if_pos rfl, Chapter6.DominatedConvergence.extAbs_finite,
          abs_neg, abs_one, ofReal_of_nonneg zero_le_one]; rfl
      rw [h1, h2, ofReal_of_nonneg (by norm_num)]
      exact ext_finite (by norm_num)
    simp_rw [hrow]
    rw [nnIntegral_countingMeasure_nat]
    refine le_antisymm (le_posInf _) ?_
    by_contra hlt
    have hlt' : TINT_DEF_00016_extSeries (fun _ : ℕ => ofReal 2) < posInf := lt_of_not_ge hlt
    obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt'
    obtain ⟨N, hN⟩ := exists_nat_gt (S / 2)
    have hps := TINT_DEF_00016_partialSum_le_extSeries (fun _ : ℕ => ofReal 2) N
    rw [hSeq] at hps
    unfold TINT_DEF_00016_partialSum at hps
    rw [sum_finite (Finset.range (N + 1)) (fun _ => (2 : ℝ)) (fun _ _ => by norm_num)] at hps
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hps
    rw [ofReal_of_nonneg (by positivity)] at hps
    have hreal : ((N + 1 : ℕ) : ℝ) * 2 ≤ S := finite_le_finite.mp hps
    push_cast at hreal
    linarith
  have hnotL1 : ¬ TINT_DEF_00028_L1Integrable μp (ofRealFun TINT_CEX_00018_band) := by
    intro hL1
    have hfin := ((TINT_DEF_00028_l1Integrable_iff_abs μp _).mp hL1).2
    rw [habs_inf] at hfin
    exact lt_irrefl _ hfin
  -- Secciones por filas (`m` fijo): `f⁺ = 1_{m}`, `f⁻ = 1_{m+1}` → integral `1 - 1 = 0`
  have hrows : ∀ m : ℕ, L1IntegrableR μ (fun n => TINT_CEX_00018_band (m, n)) ∧
      l1IntegralR μ (fun n => TINT_CEX_00018_band (m, n)) = 0 := by
    intro m
    have hp_val : TINT_DEF_00026_nnIntegral μ (fun n => extPosPart (ofRealFun TINT_CEX_00018_band (m, n))) = 1 := by
      rw [nnIntegral_countingMeasure_nat]
      have hvan : ∀ n, m + 1 ≤ n → extPosPart (ofRealFun TINT_CEX_00018_band (m, n)) = 0 := fun n hn => by
        unfold ofRealFun TINT_CEX_00018_band
        rw [if_neg (by omega)]
        split_ifs
        · rw [extPosPart_finite]; exact ext_finite (by norm_num)
        · rw [extPosPart_finite]; exact ext_finite (by norm_num)
      rw [extSeries_eq_finset_sum_of_vanish hvan, Finset.sum_eq_single m]
      · unfold ofRealFun TINT_CEX_00018_band; rw [if_pos rfl, extPosPart_finite]
        exact ext_finite (by norm_num)
      · intro n _ hne
        unfold ofRealFun TINT_CEX_00018_band; rw [if_neg (Ne.symm hne)]
        split_ifs <;> (rw [extPosPart_finite]; exact ext_finite (by norm_num))
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self m)))
    have hn_val : TINT_DEF_00026_nnIntegral μ (fun n => extNegPart (ofRealFun TINT_CEX_00018_band (m, n))) = 1 := by
      rw [nnIntegral_countingMeasure_nat]
      have hvan : ∀ n, m + 2 ≤ n → extNegPart (ofRealFun TINT_CEX_00018_band (m, n)) = 0 := fun n hn => by
        unfold ofRealFun TINT_CEX_00018_band
        rw [if_neg (by omega), if_neg (by omega), extNegPart_finite]
        exact ext_finite (by norm_num)
      rw [extSeries_eq_finset_sum_of_vanish hvan, Finset.sum_eq_single (m + 1)]
      · unfold ofRealFun TINT_CEX_00018_band; rw [if_neg (by omega), if_pos rfl, extNegPart_finite]
        exact ext_finite (by norm_num)
      · intro n _ hne
        unfold ofRealFun TINT_CEX_00018_band
        by_cases h1 : m = n
        · rw [if_pos h1, extNegPart_finite]; exact ext_finite (by norm_num)
        · rw [if_neg h1, if_neg hne, extNegPart_finite]; exact ext_finite (by norm_num)
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1))))
    refine ⟨⟨fun _ => trivial, hp_val ▸ finite_lt_posInf 1 zero_le_one,
      hn_val ▸ finite_lt_posInf 1 zero_le_one⟩, ?_⟩
    unfold l1IntegralR TINT_DEF_00028_l1Integral
    change (TINT_DEF_00026_nnIntegral μ (fun n => extPosPart (ofRealFun TINT_CEX_00018_band (m, n)))).toReal -
      (TINT_DEF_00026_nnIntegral μ (fun n => extNegPart (ofRealFun TINT_CEX_00018_band (m, n)))).toReal = 0
    rw [hp_val, hn_val]; simp
  -- Secciones por columnas (`n` fijo): `n = 0 ↦ 1`, `n ≥ 1 ↦ 0`
  have hcols : ∀ n : ℕ, L1IntegrableR μ (fun m => TINT_CEX_00018_band (m, n)) ∧
      l1IntegralR μ (fun m => TINT_CEX_00018_band (m, n)) = if n = 0 then 1 else 0 := by
    intro n
    have hp_val : TINT_DEF_00026_nnIntegral μ (fun m => extPosPart (ofRealFun TINT_CEX_00018_band (m, n))) = 1 := by
      rw [nnIntegral_countingMeasure_nat]
      have hvan : ∀ m, n + 1 ≤ m → extPosPart (ofRealFun TINT_CEX_00018_band (m, n)) = 0 := fun m hm => by
        unfold ofRealFun TINT_CEX_00018_band; rw [if_neg (by omega), if_neg (by omega), extPosPart_finite]
        exact ext_finite (by norm_num)
      rw [extSeries_eq_finset_sum_of_vanish hvan, Finset.sum_eq_single n]
      · unfold ofRealFun TINT_CEX_00018_band; rw [if_pos rfl, extPosPart_finite]
        exact ext_finite (by norm_num)
      · intro m _ hne
        unfold ofRealFun TINT_CEX_00018_band; rw [if_neg hne]
        split_ifs <;> (rw [extPosPart_finite]; exact ext_finite (by norm_num))
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    have hn_val : TINT_DEF_00026_nnIntegral μ (fun m => extNegPart (ofRealFun TINT_CEX_00018_band (m, n))) =
        if n = 0 then 0 else 1 := by
      rw [nnIntegral_countingMeasure_nat]
      cases n with
      | zero =>
        rw [if_pos rfl]
        have hz : (fun m : ℕ => extNegPart (ofRealFun TINT_CEX_00018_band (m, 0))) = fun _ => 0 :=
          funext fun m => by
            unfold ofRealFun TINT_CEX_00018_band
            by_cases h0 : m = 0
            · rw [if_pos h0, extNegPart_finite]; exact ext_finite (by norm_num)
            · rw [if_neg h0, if_neg (by omega), extNegPart_finite]; exact ext_finite (by norm_num)
        rw [hz, TINT_DEF_00016_extSeries_zero]
      | succ k =>
        rw [if_neg (Nat.succ_ne_zero k)]
        have hvan : ∀ m, k + 1 ≤ m → extNegPart (ofRealFun TINT_CEX_00018_band (m, k + 1)) = 0 :=
          fun m hm => by
            unfold ofRealFun TINT_CEX_00018_band
            by_cases h1 : m = k + 1
            · rw [if_pos h1, extNegPart_finite]; exact ext_finite (by norm_num)
            · rw [if_neg h1, if_neg (by omega), extNegPart_finite]; exact ext_finite (by norm_num)
        rw [extSeries_eq_finset_sum_of_vanish hvan, Finset.sum_eq_single k]
        · unfold ofRealFun TINT_CEX_00018_band; rw [if_neg (by omega), if_pos rfl, extNegPart_finite]
          exact ext_finite (by norm_num)
        · intro m _ hne
          unfold ofRealFun TINT_CEX_00018_band
          by_cases h1 : m = k + 1
          · rw [if_pos h1, extNegPart_finite]; exact ext_finite (by norm_num)
          · rw [if_neg h1, if_neg (by omega), extNegPart_finite]; exact ext_finite (by norm_num)
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    have hn_fin : TINT_DEF_00026_nnIntegral μ (fun m => extNegPart (ofRealFun TINT_CEX_00018_band (m, n))) < posInf := by
      rw [hn_val]; split_ifs
      · exact finite_lt_posInf 0 (le_refl 0)
      · exact finite_lt_posInf 1 zero_le_one
    refine ⟨⟨fun _ => trivial, hp_val ▸ finite_lt_posInf 1 zero_le_one, hn_fin⟩, ?_⟩
    unfold l1IntegralR TINT_DEF_00028_l1Integral
    change (TINT_DEF_00026_nnIntegral μ (fun m => extPosPart (ofRealFun TINT_CEX_00018_band (m, n)))).toReal -
      (TINT_DEF_00026_nnIntegral μ (fun m => extNegPart (ofRealFun TINT_CEX_00018_band (m, n)))).toReal = _
    rw [hp_val, hn_val]
    split_ifs
    · change (1 : ℝ) - 0 = 1; norm_num
    · change (1 : ℝ) - 1 = 0; norm_num
  -- Integral iterada 1 (filas primero): `∫_ℕ 0 d# = 0`
  have hIter1_eq : (fun m => l1IntegralR μ (fun n => TINT_CEX_00018_band (m, n))) = fun _ => (0 : ℝ) :=
    funext fun m => (hrows m).2
  have hIter1_L1 : L1IntegrableR μ (fun m => l1IntegralR μ (fun n => TINT_CEX_00018_band (m, n))) := by
    rw [hIter1_eq]
    have h0 : ∀ g : ℕ → TINT_DEF_00015_NNExtReal, (∀ m, g m = 0) → TINT_DEF_00026_nnIntegral μ g = 0 :=
      fun g hg => by
        have hg0 : g = fun _ => 0 := funext hg
        rw [nnIntegral_countingMeasure_nat, hg0, TINT_DEF_00016_extSeries_zero]
    refine ⟨fun _ => trivial, ?_, ?_⟩
    · have hp0 : ∀ m : ℕ, extPosPart (ofRealFun (fun _ : ℕ => (0 : ℝ)) m) = 0 := fun _ => by
        dsimp only [ofRealFun]; rw [extPosPart_finite]; exact ext_finite (by norm_num)
      rw [h0 _ hp0]; exact finite_lt_posInf 0 (le_refl 0)
    · have hn0 : ∀ m : ℕ, extNegPart (ofRealFun (fun _ : ℕ => (0 : ℝ)) m) = 0 := fun _ => by
        dsimp only [ofRealFun]; rw [extNegPart_finite]; exact ext_finite (by norm_num)
      rw [h0 _ hn0]; exact finite_lt_posInf 0 (le_refl 0)
  have hIter1_val : l1IntegralR μ (fun m => l1IntegralR μ (fun n => TINT_CEX_00018_band (m, n))) = 0 := by
    rw [hIter1_eq, l1IntegralR_of_nonneg μ (fun _ => le_refl 0), nnIntegral_countingMeasure_nat]
    have h0 : (fun _ : ℕ => ofReal (0 : ℝ)) = fun _ => 0 := funext fun _ => ofReal_of_nonneg (le_refl 0)
    rw [h0, TINT_DEF_00016_extSeries_zero]; rfl
  -- Integral iterada 2 (columnas primero): `∫_ℕ 1_{0} d# = 1`
  have hIter2_eq : (fun n => l1IntegralR μ (fun m => TINT_CEX_00018_band (m, n))) =
      fun n => if n = 0 then (1 : ℝ) else 0 := funext fun n => (hcols n).2
  have hIter2_nn : TINT_DEF_00026_nnIntegral μ (fun n => ofReal (if n = 0 then (1 : ℝ) else 0)) = 1 := by
    rw [nnIntegral_countingMeasure_nat]
    rw [extSeries_eq_finset_sum_of_vanish (m := 1) (fun n hn => by
      rw [if_neg (by omega), ofReal_of_nonneg (le_refl 0)]; rfl)]
    simp; rfl
  have hIter2_L1 : L1IntegrableR μ (fun n => l1IntegralR μ (fun m => TINT_CEX_00018_band (m, n))) := by
    rw [hIter2_eq]
    refine ⟨fun _ => trivial, ?_, ?_⟩
    · have hp : (fun n : ℕ => extPosPart (ofRealFun (fun k => if k = 0 then (1 : ℝ) else 0) n)) =
          fun n => ofReal (if n = 0 then (1 : ℝ) else 0) := funext fun n => by
        dsimp only [ofRealFun]; rw [extPosPart_finite]
        by_cases h0 : n = 0
        · rw [if_pos h0, max_eq_left zero_le_one]
        · rw [if_neg h0, max_self]
      rw [hp, hIter2_nn]; exact finite_lt_posInf 1 zero_le_one
    · have hn : (fun n : ℕ => extNegPart (ofRealFun (fun k => if k = 0 then (1 : ℝ) else 0) n)) =
          fun _ => 0 := funext fun n => by
        dsimp only [ofRealFun]; rw [extNegPart_finite]
        by_cases h0 : n = 0
        · rw [if_pos h0]; exact ext_finite (by norm_num)
        · rw [if_neg h0]; exact ext_finite (by norm_num)
      rw [hn, nnIntegral_countingMeasure_nat, TINT_DEF_00016_extSeries_zero]
      exact finite_lt_posInf 0 (le_refl 0)
  have hIter2_val : l1IntegralR μ (fun n => l1IntegralR μ (fun m => TINT_CEX_00018_band (m, n))) = 1 := by
    rw [hIter2_eq, l1IntegralR_of_nonneg μ (fun n => by split_ifs <;> norm_num), hIter2_nn]; rfl
  exact ⟨hmeas, habs_inf, hnotL1, hrows, hcols, hIter1_L1, hIter1_val, hIter2_L1, hIter2_val⟩

end TratadoIntegracion.Chapter7.FubiniTonelli
