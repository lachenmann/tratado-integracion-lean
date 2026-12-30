import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter16.LCHTopologyUrysohn
import TratadoIntegracion.Chapter16.RadonMeasures
import TratadoIntegracion.Chapter16.RieszMarkovKakutani
import TratadoIntegracion.Chapter17.TopologicalGroupsHaarDef

/-!
# Capítulo 17, Secciones 17.5 y 17.6.1–17.6.2 — Fubini continuo sobre compactos, unicidad esencial
  de la medida de Haar, caracterización de `λ_n`, función modular `Δ_G` y grupos unimodulares

Certificación en nivel `lean-structural` sobre `ℝ` de los cinco resultados de §§17.5–17.6.2 de
`TINT-C17 v1.0.0` (todos en `choice-use: DC`; cero `BPI` y cero `AC` pleno; cero imports directos
ni transitivos de módulos con elección plena ni de existencia vía filtros maximales):

- `TINT-LEM-00027` (`DC`, §17.5.1): Teorema de Fubini continuo para medidas de Radon positivas sobre
  compactos `F ∈ C_c(X × Y)` sin `σ`-finitud global ni segunda numerabilidad.
- `TINT-THM-00092` (`DC`, §17.5.2): Unicidad esencial de la medida de Haar izquierda (y derecha)
  en todo grupo LCH arbitrario.
- `TINT-COR-00028` (`DC`, §17.5.3): Caracterización de la medida de Lebesgue `λ_n|_{ℬ(ℝⁿ)}` en
  `(ℝⁿ, +)` como única medida de Radon invariante por traslaciones con `μ([0, 1]ⁿ) = 1`.
- `TINT-THM-00093` (`DC`, §17.6.1): Función modular `Δ_G`, homomorfismo continuo, fórmula de
  traslación derecha en `C_c(G)` y `ℒ¹(μ)`, medida reflejada `μ̃(E) = μ(E⁻¹)` y fórmula de inversión.
- `TINT-PRO-00078` (`DC`, §17.6.2): Grupos unimodulares y criterios abelianos, discretos (medida de
  conteo `#`) y compactos (unicidad de la probabilidad de Haar bi-invariante).
-/

namespace TratadoIntegracion.Chapter17.HaarUniquenessModular

open TratadoIntegracion.Chapter3.MultipleRiemann
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter16.LCHTopologyUrysohn
open TratadoIntegracion.Chapter16.RadonMeasures
open TratadoIntegracion.Chapter16.RieszMarkovKakutani
open TratadoIntegracion.Chapter17.TopologicalGroupsHaarDef

/-! ### Auxiliares sobre `C_c(X)`, integrales en `ℒ¹` y escalamiento de medidas -/

lemma cc_zero_mod {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00060_IsCc T (fun _ : X => (0 : ℝ)) := by
  refine ⟨isContinuousReal_const T 0, ?_⟩
  have hEq : TINT_DEF_00060_supp T (fun _ : X => (0 : ℝ)) = ∅ := by
    unfold TINT_DEF_00060_supp
    simpa using closure_eq_of_isClosed T (isClosed_empty T)
  rw [hEq]; exact isCompact_empty T

lemma cc_linear_mod {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) (α β : ℝ) :
    TINT_DEF_00060_IsCc T (fun x => α * f x + β * g x) := by
  refine ⟨isContinuousReal_add T (isContinuousReal_smul T hf.1 α)
    (isContinuousReal_smul T hg.1 β), ?_⟩
  have hsub : TINT_DEF_00060_supp T (fun x => α * f x + β * g x) ⊆
      TINT_DEF_00060_supp T f ∪ TINT_DEF_00060_supp T g := by
    refine closure_minimal T (fun x hx => ?_)
      (isClosed_union T (isClosed_closure T _) (isClosed_closure T _))
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hfx : f x = 0 := by by_contra hne; exact hnot.1 (subset_closure T _ hne)
    have hgx : g x = 0 := by by_contra hne; exact hnot.2 (subset_closure T _ hne)
    apply hx; simp [hfx, hgx]
  exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1
    (isCompact_union T hf.2 hg.2) (isClosed_closure T _) hsub

lemma cc_add_mod {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    TINT_DEF_00060_IsCc T (fun x => f x + g x) := by
  simpa using cc_linear_mod T hf hg 1 1

lemma cc_sub_mod {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    TINT_DEF_00060_IsCc T (fun x => f x - g x) := by
  have h := cc_linear_mod T hf hg 1 (-1)
  simpa [sub_eq_add_neg] using h

lemma cc_smul_mod {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (α : ℝ) :
    TINT_DEF_00060_IsCc T (fun x => α * f x) := by
  simpa using cc_linear_mod T hf (cc_zero_mod T) α 0

lemma cc_mul_cont_mod {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsContinuousReal T g) :
    TINT_DEF_00060_IsCc T (fun x => f x * g x) := by
  refine ⟨isContinuousReal_mul T hf.1 hg, ?_⟩
  have hsub : TINT_DEF_00060_supp T (fun x => f x * g x) ⊆ TINT_DEF_00060_supp T f := by
    refine closure_mono T fun x hx => ?_
    intro hfx; apply hx; simp [hfx]
  exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hf.2 (isClosed_closure T _) hsub

lemma cc_abs_mod {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) :
    TINT_DEF_00060_IsCc T (fun x => |f x|) := by
  refine ⟨isContinuousReal_abs T hf.1, ?_⟩
  have hEq : TINT_DEF_00060_supp T (fun x => |f x|) = TINT_DEF_00060_supp T f := by
    unfold TINT_DEF_00060_supp; congr 1; ext x; simp
  rw [hEq]; exact hf.2

lemma isContinuousReal_inv_pos {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {h : X → ℝ} (hh : TINT_DEF_00060_IsContinuousReal T h) (hpos : ∀ x, 0 < h x) :
    TINT_DEF_00060_IsContinuousReal T (fun x => (h x)⁻¹) := by
  rw [isContinuousReal_iff_nhds]
  intro x ε hε
  have hx : 0 < h x := hpos x
  let d : ℝ := h x / 2
  have hd : 0 < d := by dsimp only [d]; linarith
  let ρ : ℝ := min d (ε * d * h x)
  have hρ : 0 < ρ := lt_min hd (by positivity)
  obtain ⟨W, hWo, hxW, hW⟩ := (isContinuousReal_iff_nhds T h).mp hh x ρ hρ
  refine ⟨W, hWo, hxW, fun y hyW => ?_⟩
  have hdiff := hW y hyW
  have hy_ge : d < h y := by
    have := (abs_lt.mp hdiff).1
    have : ρ ≤ d := min_le_left _ _
    dsimp only [d] at *; linarith
  have hy_pos : 0 < h y := lt_trans hd hy_ge
  have hsub : (h y)⁻¹ - (h x)⁻¹ = (h x - h y) / (h y * h x) := by
    field_simp [ne_of_gt hy_pos, ne_of_gt hx]
  rw [hsub, abs_div, abs_of_pos (mul_pos hy_pos hx), abs_sub_comm]
  rw [div_lt_iff₀ (mul_pos hy_pos hx)]
  have h1 : |h y - h x| < ε * d * h x := lt_of_lt_of_le hdiff (min_le_right _ _)
  have h2 : ε * d * h x < ε * (h y * h x) := by
    have := mul_lt_mul_of_pos_right hy_ge hx
    have := mul_lt_mul_of_pos_left this hε
    linarith
  exact lt_trans h1 h2

lemma l1IntegralR_linear_cc {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) (α β : ℝ) :
    l1IntegralR μ (fun x => α * f x + β * g x) = α * l1IntegralR μ f + β * l1IntegralR μ g := by
  have hfl := cc_l1IntegrableR_of_radon T hLCH μ hR hf
  have hgl := cc_l1IntegrableR_of_radon T hLCH μ hR hg
  have hlin := (TINT_PRO_00033_linearity μ hfl hgl α β).2
  have hfun : TINT_DEF_00028_l1Add (fun x => extSmul α (ofRealFun f x))
      (fun x => extSmul β (ofRealFun g x)) = ofRealFun (fun x => α * f x + β * g x) := rfl
  rw [hfun] at hlin
  exact hlin

lemma l1IntegralR_smul_cc {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (α : ℝ) :
    l1IntegralR μ (fun x => α * f x) = α * l1IntegralR μ f := by
  have h := l1IntegralR_linear_cc T hLCH μ hR hf (cc_zero_mod T) α 0
  simpa using h

lemma l1IntegralR_add_cc {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    l1IntegralR μ (fun x => f x + g x) = l1IntegralR μ f + l1IntegralR μ g := by
  have h := l1IntegralR_linear_cc T hLCH μ hR hf hg 1 1
  simpa using h

lemma l1IntegralR_sub_cc {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    l1IntegralR μ (fun x => f x - g x) = l1IntegralR μ f - l1IntegralR μ g := by
  have h := l1IntegralR_linear_cc T hLCH μ hR hf hg 1 (-1)
  simpa [sub_eq_add_neg] using h

lemma l1IntegralR_finset_sum_cc {X ι : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    (s : Finset ι) (F : ι → X → ℝ) (hF : ∀ i ∈ s, TINT_DEF_00060_IsCc T (F i)) :
    TINT_DEF_00060_IsCc T (fun x => ∑ i ∈ s, F i x) ∧
    l1IntegralR μ (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, l1IntegralR μ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using cc_zero_mod T, ?_⟩
    have h0 : l1IntegralR μ (fun _ => (0 : ℝ)) = 0 := by
      have h := l1IntegralR_smul_cc T hLCH μ hR (cc_zero_mod T) 0
      simpa using h
    simpa using h0
  | @insert a t ha ih =>
    have hFa := hF a (Finset.mem_insert_self a t)
    have hFt := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hEq : (fun x => ∑ i ∈ insert a t, F i x) = fun x => F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [hEq, Finset.sum_insert ha]
    exact ⟨cc_add_mod T hFa hFt.1, by rw [l1IntegralR_add_cc T hLCH μ hR hFa hFt.1, hFt.2]⟩

lemma l1IntegralR_abs_le_compact_bound {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f)
    {K : Set X} (hKc : TINT_DEF_00060_IsCompact T K)
    {C : ℝ} (hC : 0 ≤ C)
    (hvan : ∀ x, x ∉ K → f x = 0)
    (hbd : ∀ x ∈ K, |f x| ≤ C) :
    |l1IntegralR μ f| ≤ C * (μ K).toReal := by
  have hfl := cc_l1IntegrableR_of_radon T hLCH μ hR hf
  have htri := (TINT_PRO_00033_mono_and_triangle μ hfl hfl).2
  have hKmem := isCompact_mem_borelSigmaTop T hLCH.1 hKc
  have hKfin : μ K < posInf := hR.1 K hKc
  have hdom : ∀ x, extAbs (ofRealFun f x) ≤ ofReal C * TINT_DEF_00024_nnIndicator K x := by
    intro x
    dsimp only [ofRealFun]
    rw [Chapter6.DominatedConvergence.extAbs_finite]
    by_cases hxK : x ∈ K
    · simp only [TINT_DEF_00024_nnIndicator, if_pos hxK, mul_one]
      rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hC]
      exact hbd x hxK
    · rw [hvan x hxK, abs_zero, ofReal_of_nonneg le_rfl, ← zero_def]
      exact zero_le _
  have hle_nn : TINT_DEF_00026_nnIntegral μ (fun x => extAbs (ofRealFun f x)) ≤
      TINT_DEF_00026_nnIntegral μ (fun x => ofReal C * TINT_DEF_00024_nnIndicator K x) :=
    (TINT_PRO_00032_mono_homog_null μ _ _).1 hdom
  have hKind : TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator K) = μ K := by
    let sK : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop T) := {
      toFun := TINT_DEF_00024_indicator K
      nonneg := indicator_nonneg K
      measurable := realMeasurable_indicator hKmem
      finite_range := by
        refine Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) ?_
        rintro _ ⟨x, rfl⟩; dsimp only [TINT_DEF_00024_indicator]; split_ifs <;> simp
    }
    have hEqs : TINT_DEF_00024_nnIndicator K = sK.toNNFun := by
      funext x; dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_SimpleNNFun.toNNFun, sK,
        TINT_DEF_00024_indicator]; split_ifs <;> rfl
    rw [hEqs, TINT_PRO_00032_consistent_simple μ sK]
    rw [TINT_PRO_00031_repr_independent μ sK ({0} : Finset ℕ) (fun _ => 1) (fun _ => K)
      (fun _ _ => zero_le_one) (fun _ _ => hKmem) (fun x => by simp [sK])]
    rw [Finset.sum_singleton, ofReal_of_nonneg zero_le_one]
    change (1 : TINT_DEF_00015_NNExtReal) * μ K = μ K
    exact one_mul _
  have hCind : TINT_DEF_00026_nnIntegral μ (fun x => ofReal C * TINT_DEF_00024_nnIndicator K x) =
      ofReal C * μ K := by
    have h := (TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator K)
      (TINT_DEF_00024_nnIndicator K)).2.2.1 C hC
    rw [h, hKind]
  rw [hCind] at hle_nn
  have hfin_rhs : ofReal C * μ K < posInf := mul_lt_posInf (ofReal_lt_posInf C) hKfin
  have hle_real := toReal_le_toReal hfin_rhs hle_nn
  rw [toReal_mul (ofReal_lt_posInf C) hKfin, toReal_ofReal_of_nonneg hC] at hle_real
  exact htri.trans hle_real

lemma l1IntegralR_abs_le_l1IntegralR_abs {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) :
    |l1IntegralR μ f| ≤ l1IntegralR μ (fun x => |f x|) := by
  have hfl := cc_l1IntegrableR_of_radon T hLCH μ hR hf
  have htri := (TINT_PRO_00033_mono_and_triangle μ hfl hfl).2
  have hEq : (fun x => extAbs (ofRealFun f x)) = fun x => ofReal |f x| := by
    ext x; dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite]
  rw [hEq, ← l1IntegralR_of_nonneg μ (fun x => abs_nonneg (f x))] at htri
  exact htri

lemma l1IntegralR_mono_cc {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g)
    (hle : ∀ x, f x ≤ g x) :
    l1IntegralR μ f ≤ l1IntegralR μ g := by
  have hfl := cc_l1IntegrableR_of_radon T hLCH μ hR hf
  have hgl := cc_l1IntegrableR_of_radon T hLCH μ hR hg
  exact (TINT_PRO_00033_mono_and_triangle μ hfl hgl).1 (ae_of_all μ fun x => hle x)

/-- Medida reescalada `c · μ` para `c > 0`. -/
noncomputable def scaleMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (c : ℝ) (hc : 0 < c) (μ : TINT_DEF_00020_Measure M) :
    TINT_DEF_00020_Measure M where
  toFun E := ofReal c * μ E
  empty := by rw [μ.empty, mul_zero]
  iUnion_disjoint E hE hdisj := by
    rw [μ.iUnion_disjoint E hE hdisj]
    have hmul_sum : ∀ (N : ℕ) (a : ℕ → TINT_DEF_00015_NNExtReal),
        ofReal c * (∑ n ∈ Finset.range (N + 1), a n) =
          ∑ n ∈ Finset.range (N + 1), ofReal c * a n := by
      intro N a
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1), mul_add, ih]
    unfold TINT_DEF_00016_extSeries
    rw [← nnSup_mul_pos hc]
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨_, ⟨N, rfl⟩, rfl⟩
      exact ⟨N, (hmul_sum N (fun n => μ (E n))).symm⟩
    · rintro ⟨N, rfl⟩
      exact ⟨TINT_DEF_00016_partialSum (fun n => μ (E n)) N, ⟨N, rfl⟩,
        (hmul_sum N (fun n => μ (E n))).symm⟩

lemma scaleMeasure_isRadon {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (c : ℝ) (hc : 0 < c)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ) :
    TINT_DEF_00061_IsRadonMeasure T (scaleMeasure c hc μ) := by
  have hpos : (0 : TINT_DEF_00015_NNExtReal) < ofReal c := by
    rw [ofReal_of_nonneg (le_of_lt hc)]; exact hc
  have hfin : ofReal c < posInf := ofReal_lt_posInf c
  have hinv_mul : ofReal c⁻¹ * ofReal c = 1 := by
    rw [ofReal_of_nonneg (le_of_lt (inv_pos.mpr hc)), ofReal_of_nonneg (le_of_lt hc),
      finite_mul_finite]
    exact ext_finite (inv_mul_cancel₀ (ne_of_gt hc))
  have hmul_inv : ofReal c * ofReal c⁻¹ = 1 := by rw [mul_comm, hinv_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    exact mul_lt_posInf hfin (hR.1 K hK)
  · intro E hE
    unfold TINT_DEF_00061_IsOuterRegular
    change ofReal c * μ E = _
    refine le_antisymm ?_ ?_
    · refine le_nnInf ?_
      rintro _ ⟨U, hUo, hEU, rfl⟩
      change ofReal c * μ E ≤ ofReal c * μ U
      have hle := (TINT_PRO_00026_mono_and_sdiff μ hE (isOpen_mem_borelSigmaTop T hUo) hEU).2.1
      exact mul_le_mul' le_rfl hle
    · have hstep : TINT_PRO_00023_nnInf
          { s | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = ofReal c * μ U } ≤ ofReal c * μ E := by
        rw [hR.2.1 E hE]
        have h1 : ofReal c⁻¹ * TINT_PRO_00023_nnInf
            { s | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = ofReal c * μ U } ≤
            TINT_PRO_00023_nnInf { s | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = μ U } := by
          refine le_nnInf ?_
          rintro _ ⟨U, hUo, hEU, rfl⟩
          have hmem : ofReal c * μ U ∈
              { s | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = ofReal c * μ U } := ⟨U, hUo, hEU, rfl⟩
          have hle := nnInf_le hmem
          have hm := mul_le_mul' (le_refl (ofReal c⁻¹)) hle
          rwa [← mul_assoc, hinv_mul, one_mul] at hm
        have h2 := mul_le_mul' (le_refl (ofReal c)) h1
        rwa [← mul_assoc, hmul_inv, one_mul] at h2
      exact hstep
  · intro U hUo
    unfold TINT_DEF_00061_IsInnerRegular
    change ofReal c * μ U = _
    refine le_antisymm ?_ ?_
    · rw [hR.2.2 U hUo]
      have h1 : TINT_PRO_00023_nnSup { s | ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ U ∧ s = μ K } ≤
          ofReal c⁻¹ * TINT_PRO_00023_nnSup
            { s | ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ U ∧ s = ofReal c * μ K } := by
        refine nnSup_le ?_
        rintro _ ⟨K, hKc, hKU, rfl⟩
        have hle := le_nnSup (A := { s | ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ U ∧
          s = ofReal c * μ K }) ⟨K, hKc, hKU, rfl⟩
        have hm := mul_le_mul' (le_refl (ofReal c⁻¹)) hle
        rwa [← mul_assoc, hinv_mul, one_mul] at hm
      have h2 := mul_le_mul' (le_refl (ofReal c)) h1
      rwa [← mul_assoc, hmul_inv, one_mul] at h2
    · refine nnSup_le ?_
      rintro _ ⟨K, hKc, hKU, rfl⟩
      -- Monotonía de `μ` sobre `K ⊆ U` vía regularidad interior de `μ`:
      have hle : μ K ≤ μ U := by
        rw [hR.2.2 U hUo]
        exact le_nnSup ⟨K, hKc, hKU, rfl⟩
      exact mul_le_mul' le_rfl hle

lemma nnIntegral_scaleMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (c : ℝ) (hc : 0 < c) (μ : TINT_DEF_00020_Measure M)
    (g : X → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00026_nnIntegral (scaleMeasure c hc μ) g =
      ofReal c * TINT_DEF_00026_nnIntegral μ g := by
  have hinv_mul : ofReal c⁻¹ * ofReal c = 1 := by
    rw [ofReal_of_nonneg (le_of_lt (inv_pos.mpr hc)), ofReal_of_nonneg (le_of_lt hc),
      finite_mul_finite]
    exact ext_finite (inv_mul_cancel₀ (ne_of_gt hc))
  have hmul_inv : ofReal c * ofReal c⁻¹ = 1 := by rw [mul_comm, hinv_mul]
  have hsimple : ∀ s : TINT_DEF_00024_SimpleNNFun M,
      TINT_DEF_00025_simpleIntegral (scaleMeasure c hc μ) s =
        ofReal c * TINT_DEF_00025_simpleIntegral μ s := by
    intro s
    unfold TINT_DEF_00025_simpleIntegral
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change ofReal r * (ofReal c * μ (s.fiber r)) = ofReal c * (ofReal r * μ (s.fiber r))
    rw [← mul_assoc, mul_comm (ofReal r) (ofReal c), mul_assoc]
  unfold TINT_DEF_00026_nnIntegral
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_
    rintro _ ⟨s, hle, rfl⟩
    rw [hsimple s]
    exact mul_le_mul' le_rfl (le_nnSup (A := { t | ∃ s : TINT_DEF_00024_SimpleNNFun M,
      (∀ x, s.toNNFun x ≤ g x) ∧ t = TINT_DEF_00025_simpleIntegral μ s }) ⟨s, hle, rfl⟩)
  · have h1 : TINT_PRO_00023_nnSup
        { t | ∃ s : TINT_DEF_00024_SimpleNNFun M, (∀ x, s.toNNFun x ≤ g x) ∧
          t = TINT_DEF_00025_simpleIntegral μ s } ≤
        ofReal c⁻¹ * TINT_PRO_00023_nnSup
          { t | ∃ s : TINT_DEF_00024_SimpleNNFun M, (∀ x, s.toNNFun x ≤ g x) ∧
            t = TINT_DEF_00025_simpleIntegral (scaleMeasure c hc μ) s } := by
      refine nnSup_le ?_
      rintro _ ⟨s, hle, rfl⟩
      have hle' := le_nnSup (A := { t | ∃ s : TINT_DEF_00024_SimpleNNFun M,
        (∀ x, s.toNNFun x ≤ g x) ∧ t = TINT_DEF_00025_simpleIntegral (scaleMeasure c hc μ) s })
        ⟨s, hle, rfl⟩
      rw [hsimple s] at hle'
      have hm := mul_le_mul' (le_refl (ofReal c⁻¹)) hle'
      rwa [← mul_assoc, hinv_mul, one_mul] at hm
    have h2 := mul_le_mul' (le_refl (ofReal c)) h1
    rwa [← mul_assoc, hmul_inv, one_mul] at h2

lemma l1IntegralR_scaleMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (c : ℝ) (hc : 0 < c) (μ : TINT_DEF_00020_Measure M)
    {f : X → ℝ} (hf : L1IntegrableR μ f) :
    L1IntegrableR (scaleMeasure c hc μ) f ∧
    l1IntegralR (scaleMeasure c hc μ) f = c * l1IntegralR μ f := by
  have hcfin : ofReal c < posInf := ofReal_lt_posInf c
  have hp_fin : TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (ofRealFun f x)) < posInf := hf.2.1
  have hn_fin : TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (ofRealFun f x)) < posInf := hf.2.2
  refine ⟨⟨hf.1, ?_, ?_⟩, ?_⟩
  · rw [nnIntegral_scaleMeasure]; exact mul_lt_posInf hcfin hp_fin
  · rw [nnIntegral_scaleMeasure]; exact mul_lt_posInf hcfin hn_fin
  · unfold l1IntegralR TINT_DEF_00028_l1Integral
    rw [nnIntegral_scaleMeasure, nnIntegral_scaleMeasure,
      toReal_mul hcfin hp_fin, toReal_mul hcfin hn_fin, toReal_ofReal_of_nonneg (le_of_lt hc)]
    ring

lemma l1IntegralR_congr_measure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ ν : TINT_DEF_00020_Measure M} (hEq : ∀ E ∈ M.sets, μ E = ν E)
    (f : X → ℝ) : l1IntegralR μ f = l1IntegralR ν f := by
  have hnn : ∀ g : X → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00026_nnIntegral μ g = TINT_DEF_00026_nnIntegral ν g := by
    intro g
    unfold TINT_DEF_00026_nnIntegral
    congr 1; ext t; constructor
    · rintro ⟨s, hle, rfl⟩
      refine ⟨s, hle, ?_⟩
      unfold TINT_DEF_00025_simpleIntegral
      exact Finset.sum_congr rfl fun r _ => by rw [hEq _ (s.fiber_measurable r)]
    · rintro ⟨s, hle, rfl⟩
      refine ⟨s, hle, ?_⟩
      unfold TINT_DEF_00025_simpleIntegral
      exact Finset.sum_congr rfl fun r _ => by rw [hEq _ (s.fiber_measurable r)]
  unfold l1IntegralR TINT_DEF_00028_l1Integral
  rw [hnn, hnn]

/-! ### `TINT-LEM-00027` (§17.5.1, `DC`): Teorema de Fubini continuo para medidas de Radon -/

/-- `TINT-LEM-00027` (`DC`, §17.5.1): Teorema de Fubini continuo para medidas de Radon positivas
sobre espacios LCH arbitrarios (sin `σ`-finitud global ni segunda numerabilidad). -/
theorem TINT_LEM_00027_continuous_fubini_radon {X Y : Type*}
    (TX : TINT_DEF_00060_TopSpace X) (TY : TINT_DEF_00060_TopSpace Y)
    (hX : TINT_DEF_00060_IsLCH TX) (hY : TINT_DEF_00060_IsLCH TY)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TX))
    (ν : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TY))
    (hμ : TINT_DEF_00061_IsRadonMeasure TX μ)
    (hν : TINT_DEF_00061_IsRadonMeasure TY ν)
    {F : X × Y → ℝ}
    (hF : TINT_DEF_00060_IsCc (TINT_DEF_00063_prodTop TX TY) F) :
    ((∀ x : X, TINT_DEF_00060_IsCc TY (fun y => F (x, y))) ∧
      TINT_DEF_00060_IsCc TX (fun x => l1IntegralR ν (fun y => F (x, y)))) ∧
    ((∀ y : Y, TINT_DEF_00060_IsCc TX (fun x => F (x, y))) ∧
      TINT_DEF_00060_IsCc TY (fun y => l1IntegralR μ (fun x => F (x, y)))) ∧
    l1IntegralR μ (fun x => l1IntegralR ν (fun y => F (x, y))) =
      l1IntegralR ν (fun y => l1IntegralR μ (fun x => F (x, y))) := by
  classical
  let TP := TINT_DEF_00063_prodTop TX TY
  -- Continuidad de proyecciones e inclusiones de secciones
  have hfst : TINT_DEF_00063_IsContinuousMap TP TX Prod.fst := fun U hUo p hp =>
    ⟨U, Set.univ, hUo, TY.isOpen_univ, hp, trivial, fun q hq => hq.1⟩
  have hsnd : TINT_DEF_00063_IsContinuousMap TP TY Prod.snd := fun V hVo p hp =>
    ⟨Set.univ, V, TX.isOpen_univ, hVo, trivial, hp, fun q hq => hq.2⟩
  let K := TINT_DEF_00060_supp TP F
  let K₁ : Set X := Prod.fst '' K
  let K₂ : Set Y := Prod.snd '' K
  have hK₁c : TINT_DEF_00060_IsCompact TX K₁ := isCompact_image_of_continuous hfst hF.2
  have hK₂c : TINT_DEF_00060_IsCompact TY K₂ := isCompact_image_of_continuous hsnd hF.2
  have hF_van : ∀ p : X × Y, p ∉ K₁ ×ˢ K₂ → F p = 0 := fun p hp => by
    by_contra hne
    have hpK : p ∈ K := subset_closure TP _ hne
    exact hp ⟨⟨p, hpK, rfl⟩, ⟨p, hpK, rfl⟩⟩
  -- Parte (1): secciones en `Y` y marginal `Φ(x) := ∫ F(x, y) dν(y)`
  have hsecY : ∀ x : X, TINT_DEF_00060_IsCc TY (fun y => F (x, y)) := by
    intro x
    have hmap : TINT_DEF_00063_IsContinuousMap TY TP (fun y => (x, y)) := by
      intro W hW
      refine isOpen_of_forall_mem TY fun y hy => ?_
      obtain ⟨U, V, _, hVo, hxU, hyV, hsub⟩ := hW (x, y) hy
      exact ⟨V, hVo, hyV, fun z hz => hsub (show (x, z) ∈ U ×ˢ V from ⟨hxU, hz⟩)⟩
    refine ⟨isContinuousReal_comp_map hF.1 hmap, ?_⟩
    have hsub : TINT_DEF_00060_supp TY (fun y => F (x, y)) ⊆ K₂ := by
      refine closure_minimal TY (fun y hy => ?_)
        ((TINT_PRO_00070_compact_closed_and_extrema TY).1 hY.1 hK₂c)
      exact ⟨(x, y), subset_closure TP _ hy, rfl⟩
    exact (TINT_PRO_00070_compact_closed_and_extrema TY).2.1 hK₂c (isClosed_closure TY _) hsub
  have hsecX : ∀ y : Y, TINT_DEF_00060_IsCc TX (fun x => F (x, y)) := by
    intro y
    have hmap : TINT_DEF_00063_IsContinuousMap TX TP (fun x => (x, y)) := by
      intro W hW
      refine isOpen_of_forall_mem TX fun x hx => ?_
      obtain ⟨U, V, hUo, _, hxU, hyV, hsub⟩ := hW (x, y) hx
      exact ⟨U, hUo, hxU, fun z hz => hsub (show (z, y) ∈ U ×ˢ V from ⟨hz, hyV⟩)⟩
    refine ⟨isContinuousReal_comp_map hF.1 hmap, ?_⟩
    have hsub : TINT_DEF_00060_supp TX (fun x => F (x, y)) ⊆ K₁ := by
      refine closure_minimal TX (fun x hx => ?_)
        ((TINT_PRO_00070_compact_closed_and_extrema TX).1 hX.1 hK₁c)
      exact ⟨(x, y), subset_closure TP _ hx, rfl⟩
    exact (TINT_PRO_00070_compact_closed_and_extrema TX).2.1 hK₁c (isClosed_closure TX _) hsub
  let Φ : X → ℝ := fun x => l1IntegralR ν (fun y => F (x, y))
  let Ψ : Y → ℝ := fun y => l1IntegralR μ (fun x => F (x, y))
  have hΦ_cc : TINT_DEF_00060_IsCc TX Φ := by
    have hcont : TINT_DEF_00060_IsContinuousReal TX Φ := by
      rw [isContinuousReal_iff_nhds]
      intro x₀ ε hε
      by_cases hK₂ne : K₂.Nonempty
      · let η₀ : ℝ := ε / (2 * ((ν K₂).toReal + 1))
        have hη₀ : 0 < η₀ := by
          have := TINT_DEF_00015_NNExtReal.toReal_nonneg (ν K₂)
          dsimp only [η₀]; positivity
        let 𝒱 : Set (Set Y) :=
          { V : Set Y | TY.IsOpen V ∧ ∃ y ∈ K₂, ∃ U : Set X,
              TX.IsOpen U ∧ x₀ ∈ U ∧ ∀ p ∈ U ×ˢ V, |F p - F (x₀, y)| < η₀ }
        have h𝒱cov : K₂ ⊆ ⋃₀ 𝒱 := by
          intro y hyK₂
          obtain ⟨W, hWo, hxyW, hW⟩ := (isContinuousReal_iff_nhds TP F).mp hF.1 (x₀, y) η₀ hη₀
          obtain ⟨U, V, hUo, hVo, hx₀U, hyV, hUV⟩ := hWo (x₀, y) hxyW
          exact ⟨V, ⟨hVo, y, hyK₂, U, hUo, hx₀U, fun p hp => hW p (hUV hp)⟩, hyV⟩
        obtain ⟨ℱV, hℱVsub, hK₂fin⟩ := hK₂c 𝒱 (fun _ h => h.1) h𝒱cov
        let pickU : Set Y → Set X := fun V =>
          if h : ∃ y ∈ K₂, ∃ U : Set X, TX.IsOpen U ∧ x₀ ∈ U ∧
              ∀ p ∈ U ×ˢ V, |F p - F (x₀, y)| < η₀
          then h.choose_spec.2.choose else Set.univ
        have hUopen : ∀ V ∈ ℱV, TX.IsOpen (pickU V) := fun V hV => by
          have h := (hℱVsub V hV).2
          dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.2.choose_spec.1
        have hx₀U : ∀ V ∈ ℱV, x₀ ∈ pickU V := fun V hV => by
          have h := (hℱVsub V hV).2
          dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.2.choose_spec.2.1
        let U : Set X := ⋂ V ∈ ℱV, pickU V
        refine ⟨U, isOpen_finset_biInter TX ℱV hUopen, Set.mem_iInter₂.mpr hx₀U, fun x hxU => ?_⟩
        have hdiff_eq : Φ x - Φ x₀ = l1IntegralR ν (fun z => F (x, z) - F (x₀, z)) :=
          (l1IntegralR_sub_cc TY hY ν hν (hsecY x) (hsecY x₀)).symm
        rw [hdiff_eq]
        have hvan_diff : ∀ z, z ∉ K₂ → F (x, z) - F (x₀, z) = 0 := fun z hz => by
          have h1 : F (x, z) = 0 := hF_van (x, z) (fun h => hz h.2)
          have h2 : F (x₀, z) = 0 := hF_van (x₀, z) (fun h => hz h.2)
          rw [h1, h2, sub_self]
        have hbd_diff : ∀ z ∈ K₂, |F (x, z) - F (x₀, z)| ≤ 2 * η₀ := fun z hzK₂ => by
          obtain ⟨V, hVℱ, hzV⟩ := Set.mem_iUnion₂.mp (hK₂fin hzK₂)
          have h := (hℱVsub V hVℱ).2
          let y := h.choose
          let Uv := h.choose_spec.2.choose
          have hUv_eq : pickU V = Uv := by dsimp only [pickU]; rw [dif_pos h]
          have hosc := h.choose_spec.2.choose_spec.2.2
          have hxUv : x ∈ Uv := hUv_eq ▸ Set.mem_iInter₂.mp hxU V hVℱ
          have hx₀Uv : x₀ ∈ Uv := h.choose_spec.2.choose_spec.2.1
          have h1 : |F (x, z) - F (x₀, y)| < η₀ := hosc (x, z) ⟨hxUv, hzV⟩
          have h2 : |F (x₀, z) - F (x₀, y)| < η₀ := hosc (x₀, z) ⟨hx₀Uv, hzV⟩
          have htri : |F (x, z) - F (x₀, z)| ≤ |F (x, z) - F (x₀, y)| + |F (x₀, z) - F (x₀, y)| := by
            have : F (x, z) - F (x₀, z) = (F (x, z) - F (x₀, y)) - (F (x₀, z) - F (x₀, y)) := by ring
            rw [this]; exact abs_sub _ _
          linarith
        have hle := l1IntegralR_abs_le_compact_bound TY hY ν hν
          (cc_sub_mod TY (hsecY x) (hsecY x₀)) hK₂c (by linarith) hvan_diff hbd_diff
        have hlt : 2 * η₀ * (ν K₂).toReal < ε := by
          dsimp only [η₀]
          have hνnn := TINT_DEF_00015_NNExtReal.toReal_nonneg (ν K₂)
          have hd : 0 < (ν K₂).toReal + 1 := by linarith
          calc 2 * (ε / (2 * ((ν K₂).toReal + 1))) * (ν K₂).toReal
              = ε * ((ν K₂).toReal / ((ν K₂).toReal + 1)) := by field_simp
            _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hd).mpr (by linarith)) hε
            _ = ε := mul_one _
        exact lt_of_le_of_lt hle hlt
      · -- `K₂ = ∅`, luego `F ≡ 0` y `Φ ≡ 0`
        refine ⟨Set.univ, TX.isOpen_univ, trivial, fun x _ => ?_⟩
        have h0 : ∀ z : X, Φ z = 0 := fun z => by
          have hFz : (fun y => F (z, y)) = fun _ => 0 :=
            funext fun y => hF_van (z, y) (fun h => hK₂ne ⟨y, h.2⟩)
          dsimp only [Φ]; rw [hFz]
          have h := l1IntegralR_smul_cc TY hY ν hν (cc_zero_mod TY) 0
          simpa using h
        rw [h0 x, h0 x₀, sub_self, abs_zero]; exact hε
    refine ⟨hcont, ?_⟩
    have hsub : TINT_DEF_00060_supp TX Φ ⊆ K₁ := by
      refine closure_minimal TX (fun x hx => ?_)
        ((TINT_PRO_00070_compact_closed_and_extrema TX).1 hX.1 hK₁c)
      by_contra hxK₁
      apply hx
      have hFx : (fun y => F (x, y)) = fun _ => 0 :=
        funext fun y => hF_van (x, y) (fun h => hxK₁ h.1)
      dsimp only [Φ]; rw [hFx]
      have h := l1IntegralR_smul_cc TY hY ν hν (cc_zero_mod TY) 0
      simpa using h
    exact (TINT_PRO_00070_compact_closed_and_extrema TX).2.1 hK₁c (isClosed_closure TX _) hsub
  have hΨ_cc : TINT_DEF_00060_IsCc TY Ψ := by
    have hcont : TINT_DEF_00060_IsContinuousReal TY Ψ := by
      rw [isContinuousReal_iff_nhds]
      intro y₀ ε hε
      by_cases hK₁ne : K₁.Nonempty
      · let η₀ : ℝ := ε / (2 * ((μ K₁).toReal + 1))
        have hη₀ : 0 < η₀ := by
          have := TINT_DEF_00015_NNExtReal.toReal_nonneg (μ K₁)
          dsimp only [η₀]; positivity
        let 𝒰 : Set (Set X) :=
          { U : Set X | TX.IsOpen U ∧ ∃ x ∈ K₁, ∃ V : Set Y,
              TY.IsOpen V ∧ y₀ ∈ V ∧ ∀ p ∈ U ×ˢ V, |F p - F (x, y₀)| < η₀ }
        have h𝒰cov : K₁ ⊆ ⋃₀ 𝒰 := by
          intro x hxK₁
          obtain ⟨W, hWo, hxyW, hW⟩ := (isContinuousReal_iff_nhds TP F).mp hF.1 (x, y₀) η₀ hη₀
          obtain ⟨U, V, hUo, hVo, hxU, hy₀V, hUV⟩ := hWo (x, y₀) hxyW
          exact ⟨U, ⟨hUo, x, hxK₁, V, hVo, hy₀V, fun p hp => hW p (hUV hp)⟩, hxU⟩
        obtain ⟨ℱU, hℱUsub, hK₁fin⟩ := hK₁c 𝒰 (fun _ h => h.1) h𝒰cov
        let pickV : Set X → Set Y := fun U =>
          if h : ∃ x ∈ K₁, ∃ V : Set Y, TY.IsOpen V ∧ y₀ ∈ V ∧
              ∀ p ∈ U ×ˢ V, |F p - F (x, y₀)| < η₀
          then h.choose_spec.2.choose else Set.univ
        have hVopen : ∀ U ∈ ℱU, TY.IsOpen (pickV U) := fun U hU => by
          have h := (hℱUsub U hU).2
          dsimp only [pickV]; rw [dif_pos h]; exact h.choose_spec.2.choose_spec.1
        have hy₀V : ∀ U ∈ ℱU, y₀ ∈ pickV U := fun U hU => by
          have h := (hℱUsub U hU).2
          dsimp only [pickV]; rw [dif_pos h]; exact h.choose_spec.2.choose_spec.2.1
        let V : Set Y := ⋂ U ∈ ℱU, pickV U
        refine ⟨V, isOpen_finset_biInter TY ℱU hVopen, Set.mem_iInter₂.mpr hy₀V, fun y hyV => ?_⟩
        have hdiff_eq : Ψ y - Ψ y₀ = l1IntegralR μ (fun z => F (z, y) - F (z, y₀)) :=
          (l1IntegralR_sub_cc TX hX μ hμ (hsecX y) (hsecX y₀)).symm
        rw [hdiff_eq]
        have hvan_diff : ∀ z, z ∉ K₁ → F (z, y) - F (z, y₀) = 0 := fun z hz => by
          have h1 : F (z, y) = 0 := hF_van (z, y) (fun h => hz h.1)
          have h2 : F (z, y₀) = 0 := hF_van (z, y₀) (fun h => hz h.1)
          rw [h1, h2, sub_self]
        have hbd_diff : ∀ z ∈ K₁, |F (z, y) - F (z, y₀)| ≤ 2 * η₀ := fun z hzK₁ => by
          obtain ⟨U, hUℱ, hzU⟩ := Set.mem_iUnion₂.mp (hK₁fin hzK₁)
          have h := (hℱUsub U hUℱ).2
          let x := h.choose
          let Vu := h.choose_spec.2.choose
          have hVu_eq : pickV U = Vu := by dsimp only [pickV]; rw [dif_pos h]
          have hosc := h.choose_spec.2.choose_spec.2.2
          have hyVu : y ∈ Vu := hVu_eq ▸ Set.mem_iInter₂.mp hyV U hUℱ
          have hy₀Vu : y₀ ∈ Vu := h.choose_spec.2.choose_spec.2.1
          have h1 : |F (z, y) - F (x, y₀)| < η₀ := hosc (z, y) ⟨hzU, hyVu⟩
          have h2 : |F (z, y₀) - F (x, y₀)| < η₀ := hosc (z, y₀) ⟨hzU, hy₀Vu⟩
          have htri : |F (z, y) - F (z, y₀)| ≤ |F (z, y) - F (x, y₀)| + |F (z, y₀) - F (x, y₀)| := by
            have : F (z, y) - F (z, y₀) = (F (z, y) - F (x, y₀)) - (F (z, y₀) - F (x, y₀)) := by ring
            rw [this]; exact abs_sub _ _
          linarith
        have hle := l1IntegralR_abs_le_compact_bound TX hX μ hμ
          (cc_sub_mod TX (hsecX y) (hsecX y₀)) hK₁c (by linarith) hvan_diff hbd_diff
        have hlt : 2 * η₀ * (μ K₁).toReal < ε := by
          dsimp only [η₀]
          have hμnn := TINT_DEF_00015_NNExtReal.toReal_nonneg (μ K₁)
          have hd : 0 < (μ K₁).toReal + 1 := by linarith
          calc 2 * (ε / (2 * ((μ K₁).toReal + 1))) * (μ K₁).toReal
              = ε * ((μ K₁).toReal / ((μ K₁).toReal + 1)) := by field_simp
            _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hd).mpr (by linarith)) hε
            _ = ε := mul_one _
        exact lt_of_le_of_lt hle hlt
      · refine ⟨Set.univ, TY.isOpen_univ, trivial, fun y _ => ?_⟩
        have h0 : ∀ z : Y, Ψ z = 0 := fun z => by
          have hFz : (fun x => F (x, z)) = fun _ => 0 :=
            funext fun x => hF_van (x, z) (fun h => hK₁ne ⟨x, h.1⟩)
          dsimp only [Ψ]; rw [hFz]
          have h := l1IntegralR_smul_cc TX hX μ hμ (cc_zero_mod TX) 0
          simpa using h
        rw [h0 y, h0 y₀, sub_self, abs_zero]; exact hε
    refine ⟨hcont, ?_⟩
    have hsub : TINT_DEF_00060_supp TY Ψ ⊆ K₂ := by
      refine closure_minimal TY (fun y hy => ?_)
        ((TINT_PRO_00070_compact_closed_and_extrema TY).1 hY.1 hK₂c)
      by_contra hyK₂
      apply hy
      have hFy : (fun x => F (x, y)) = fun _ => 0 :=
        funext fun x => hF_van (x, y) (fun h => hyK₂ h.2)
      dsimp only [Ψ]; rw [hFy]
      have h := l1IntegralR_smul_cc TX hX μ hμ (cc_zero_mod TX) 0
      simpa using h
    exact (TINT_PRO_00070_compact_closed_and_extrema TY).2.1 hK₂c (isClosed_closure TY _) hsub
  -- Parte (3): Igualdad de integrales iteradas por aproximación separable vía particiones de la unidad
  refine ⟨⟨hsecY, hΦ_cc⟩, ⟨hsecX, hΨ_cc⟩, ?_⟩
  have hdiff0 : |l1IntegralR μ Φ - l1IntegralR ν Ψ| = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
    by_cases hKne : K₁.Nonempty ∧ K₂.Nonempty
    · obtain ⟨W₁, hW₁pre, hK₁W₁, _⟩ :=
        TINT_PRO_00070_precompact_between TX hX hK₁c TX.isOpen_univ (Set.subset_univ K₁)
      obtain ⟨W₂, hW₂pre, hK₂W₂, _⟩ :=
        TINT_PRO_00070_precompact_between TY hY hK₂c TY.isOpen_univ (Set.subset_univ K₂)
      let clW₁ := TINT_DEF_00060_closure TX W₁
      let clW₂ := TINT_DEF_00060_closure TY W₂
      let M₁ : ℝ := (μ clW₁).toReal
      let M₂ : ℝ := (ν clW₂).toReal
      have hM₁nn : 0 ≤ M₁ := TINT_DEF_00015_NNExtReal.toReal_nonneg _
      have hM₂nn : 0 ≤ M₂ := TINT_DEF_00015_NNExtReal.toReal_nonneg _
      let η : ℝ := ε / (2 * (M₁ + 1) * (M₂ + 1))
      have hη : 0 < η := by dsimp only [η]; positivity
      -- Para cada `x ∈ K₁`, existe abierto `A ∋ x` (`A ⊆ W₁`) y finitos `(y_l, V_l)` cubriendo `K₂`
      have hslice : ∀ x ∈ K₁, ∃ A : Set X, TX.IsOpen A ∧ x ∈ A ∧ A ⊆ W₁ ∧
          ∃ (r : ℕ) (ys : Fin r → Y) (Vs : Fin r → Set Y),
            (∀ l, TY.IsOpen (Vs l) ∧ Vs l ⊆ W₂) ∧
            K₂ ⊆ (⋃ l : Fin r, Vs l) ∧
            ∀ l : Fin r, ∀ p ∈ A ×ˢ Vs l, |F p - F (x, ys l)| < η / 2 := by
        intro x hxK₁
        let 𝒱x : Set (Set Y) :=
          { V : Set Y | TY.IsOpen V ∧ V ⊆ W₂ ∧ ∃ y ∈ K₂, ∃ U : Set X,
              TX.IsOpen U ∧ x ∈ U ∧ U ⊆ W₁ ∧ ∀ p ∈ U ×ˢ V, |F p - F (x, y)| < η / 2 }
        have h𝒱xcov : K₂ ⊆ ⋃₀ 𝒱x := by
          intro y hyK₂
          obtain ⟨W, hWo, hxyW, hW⟩ := (isContinuousReal_iff_nhds TP F).mp hF.1 (x, y) (η / 2) (by linarith)
          obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := hWo (x, y) hxyW
          refine ⟨V ∩ W₂, ⟨TY.isOpen_inter hVo hW₂pre.1, Set.inter_subset_right,
            y, hyK₂, U ∩ W₁, TX.isOpen_inter hUo hW₁pre.1, ⟨hxU, hK₁W₁ hxK₁⟩,
            Set.inter_subset_right, fun p hp => hW p (hUV ⟨hp.1.1, hp.2.1⟩)⟩, ⟨hyV, hK₂W₂ hyK₂⟩⟩
        obtain ⟨ℱV, hℱVsub, hK₂fin⟩ := hK₂c 𝒱x (fun _ h => h.1) h𝒱xcov
        let pickY : Set Y → Y := fun V =>
          if h : ∃ y ∈ K₂, ∃ U : Set X, TX.IsOpen U ∧ x ∈ U ∧ U ⊆ W₁ ∧
              ∀ p ∈ U ×ˢ V, |F p - F (x, y)| < η / 2
          then h.choose else hKne.2.some
        let pickU : Set Y → Set X := fun V =>
          if h : ∃ y ∈ K₂, ∃ U : Set X, TX.IsOpen U ∧ x ∈ U ∧ U ⊆ W₁ ∧
              ∀ p ∈ U ×ˢ V, |F p - F (x, y)| < η / 2
          then h.choose_spec.2.choose else W₁
        let A : Set X := W₁ ∩ ⋂ V ∈ ℱV, pickU V
        have hAo : TX.IsOpen A := TX.isOpen_inter hW₁pre.1 (isOpen_finset_biInter TX ℱV fun V hV => by
          have h := (hℱVsub V hV).2.2; dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.2.choose_spec.1)
        have hxA : x ∈ A := ⟨hK₁W₁ hxK₁, Set.mem_iInter₂.mpr fun V hV => by
          have h := (hℱVsub V hV).2.2; dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.2.choose_spec.2.1⟩
        let e := ℱV.equivFin
        refine ⟨A, hAo, hxA, Set.inter_subset_left, ℱV.card, fun l => pickY (e.symm l).1,
          fun l => (e.symm l).1, fun l => ⟨(hℱVsub _ (e.symm l).2).1, (hℱVsub _ (e.symm l).2).2.1⟩,
          fun z hzK₂ => ?_, fun l p hp => ?_⟩
        · obtain ⟨V, hVℱ, hzV⟩ := Set.mem_iUnion₂.mp (hK₂fin hzK₂)
          exact Set.mem_iUnion.mpr ⟨e ⟨V, hVℱ⟩, by simpa using hzV⟩
        · let V := (e.symm l).1
          have hVℱ : V ∈ ℱV := (e.symm l).2
          have h := (hℱVsub V hVℱ).2.2
          have hYeq : pickY V = h.choose := by dsimp only [pickY]; rw [dif_pos h]
          have hUeq : pickU V = h.choose_spec.2.choose := by dsimp only [pickU]; rw [dif_pos h]
          dsimp only
          rw [hYeq]
          have hpU : p.1 ∈ h.choose_spec.2.choose := hUeq ▸ Set.mem_iInter₂.mp hp.1.2 V hVℱ
          exact h.choose_spec.2.choose_spec.2.2.2 p ⟨hpU, hp.2⟩
      -- Subcubrimiento finito de `K₁`
      let idxA : K₁ → Set X := fun x => (hslice x.1 x.2).choose
      have hcov₁ : K₁ ⊆ ⋃ x : K₁, idxA x := fun x hx =>
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hslice x hx).choose_spec.2.1⟩
      obtain ⟨ℱ₁, hK₁fin⟩ := isCompact_indexed_cover TX hK₁c idxA
        (fun x => (hslice x.1 x.2).choose_spec.1) hcov₁
      let e₁ := ℱ₁.equivFin
      let p : ℕ := ℱ₁.card
      let As : Fin p → Set X := fun i => idxA (e₁.symm i).1
      let xs : Fin p → X := fun i => (e₁.symm i).1.1
      have hAs_o : ∀ i, TX.IsOpen (As i) := fun i => (hslice _ (e₁.symm i).1.2).choose_spec.1
      have hAs_sub : ∀ i, As i ⊆ W₁ := fun i => (hslice _ (e₁.symm i).1.2).choose_spec.2.2.1
      have hK₁_As : K₁ ⊆ ⋃ i : Fin p, As i := fun x hx => by
        obtain ⟨z, hzℱ, hxz⟩ := Set.mem_iUnion₂.mp (hK₁fin hx)
        exact Set.mem_iUnion.mpr ⟨e₁ ⟨z, hzℱ⟩, by simpa [As] using hxz⟩
      obtain ⟨u, hu_prec, hu_sum_le, hu_sum_eq⟩ :=
        TINT_PRO_00071_partition_of_unity TX hX hK₁c As hAs_o hK₁_As
      -- Para cada `i : Fin p`, partición de la unidad sobre `K₂` subordinada a `Vs i`
      let ri : Fin p → ℕ := fun i => (hslice _ (e₁.symm i).1.2).choose_spec.2.2.2.choose
      let yil : (i : Fin p) → Fin (ri i) → Y := fun i =>
        (hslice _ (e₁.symm i).1.2).choose_spec.2.2.2.choose_spec.choose
      let Vil : (i : Fin p) → Fin (ri i) → Set Y := fun i =>
        (hslice _ (e₁.symm i).1.2).choose_spec.2.2.2.choose_spec.choose_spec.choose
      have hVil_spec : ∀ i, (∀ l, TY.IsOpen (Vil i l) ∧ Vil i l ⊆ W₂) ∧
          K₂ ⊆ (⋃ l : Fin (ri i), Vil i l) ∧
          ∀ l, ∀ q ∈ As i ×ˢ Vil i l, |F q - F (xs i, yil i l)| < η / 2 :=
        fun i => (hslice _ (e₁.symm i).1.2).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec
      have hv_ex : ∀ i : Fin p, ∃ v : Fin (ri i) → Y → ℝ,
          (∀ l, TINT_DEF_00060_PrecOpen TY (v l) (Vil i l)) ∧
          (∀ y, (∑ l : Fin (ri i), v l y) ≤ 1) ∧
          (∀ y ∈ K₂, (∑ l : Fin (ri i), v l y) = 1) := fun i =>
        TINT_PRO_00071_partition_of_unity TY hY hK₂c (Vil i) (fun l => (hVil_spec i).1 l |>.1)
          (hVil_spec i).2.1
      let vil : (i : Fin p) → Fin (ri i) → Y → ℝ := fun i => (hv_ex i).choose
      have hvil_prec : ∀ i l, TINT_DEF_00060_PrecOpen TY (vil i l) (Vil i l) :=
        fun i l => (hv_ex i).choose_spec.1 l
      have hvil_le : ∀ i y, (∑ l : Fin (ri i), vil i l y) ≤ 1 :=
        fun i y => (hv_ex i).choose_spec.2.1 y
      have hvil_eq : ∀ i, ∀ y ∈ K₂, (∑ l : Fin (ri i), vil i l y) = 1 :=
        fun i y hy => (hv_ex i).choose_spec.2.2 y hy
      -- Aproximación separable `G(x, y) := ∑_i ∑_l F(x_i, y_{i,l}) u_i(x) v_{i,l}(y)`
      let G : X × Y → ℝ := fun q =>
        ∑ i : Fin p, ∑ l : Fin (ri i), F (xs i, yil i l) * u i q.1 * vil i l q.2
      -- Control puntual: `|F(x, y) - G(x, y)| ≤ η` y soporte en `clW₁ × clW₂`
      have hG_van : ∀ q : X × Y, q ∉ W₁ ×ˢ W₂ → G q = 0 := by
        intro q hq
        dsimp only [G]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
        by_cases h1 : q.1 ∈ W₁
        · have h2 : q.2 ∉ W₂ := fun h2 => hq ⟨h1, h2⟩
          have hv0 : vil i l q.2 = 0 := by
            by_contra hne
            exact h2 ((hVil_spec i).1 l |>.2 ((hvil_prec i l).2.2 (subset_closure TY _ hne)))
          rw [hv0, mul_zero]
        · have hu0 : u i q.1 = 0 := by
            by_contra hne
            exact h1 (hAs_sub i ((hu_prec i).2.2 (subset_closure TX _ hne)))
          rw [hu0, mul_zero, zero_mul]
      have hFG_bound : ∀ q : X × Y, |F q - G q| ≤ η := by
        intro ⟨x, y⟩
        have hsum_le1 : ∑ i : Fin p, ∑ l : Fin (ri i), u i x * vil i l y ≤ 1 := by
          calc ∑ i : Fin p, ∑ l : Fin (ri i), u i x * vil i l y
              = ∑ i : Fin p, u i x * ∑ l : Fin (ri i), vil i l y :=
                Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ i : Fin p, u i x * 1 := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hvil_le i y) ((hu_prec i).2.1 x).1
            _ = ∑ i : Fin p, u i x := by simp
            _ ≤ 1 := hu_sum_le x
        have hterm_osc : ∀ (i : Fin p) (l : Fin (ri i)),
            u i x * vil i l y ≠ 0 → |F (x, y) - F (xs i, yil i l)| < η := by
          intro i l hne
          have hu_ne : u i x ≠ 0 := left_ne_zero_of_mul hne
          have hv_ne : vil i l y ≠ 0 := right_ne_zero_of_mul hne
          have hxAi : x ∈ As i := (hu_prec i).2.2 (subset_closure TX _ hu_ne)
          have hyVil : y ∈ Vil i l := (hvil_prec i l).2.2 (subset_closure TY _ hv_ne)
          exact lt_trans ((hVil_spec i).2.2 l (x, y) ⟨hxAi, hyVil⟩) (by linarith)
        by_cases hxyK : (x, y) ∈ K₁ ×ˢ K₂
        · have hsum_eq1 : ∑ i : Fin p, ∑ l : Fin (ri i), u i x * vil i l y = 1 := by
            calc ∑ i : Fin p, ∑ l : Fin (ri i), u i x * vil i l y
                = ∑ i : Fin p, u i x * ∑ l : Fin (ri i), vil i l y :=
                  Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
              _ = ∑ i : Fin p, u i x * 1 :=
                  Finset.sum_congr rfl fun i _ => by rw [hvil_eq i y hxyK.2]
              _ = ∑ i : Fin p, u i x := by simp
              _ = 1 := hu_sum_eq x hxyK.1
          have hdiff : F (x, y) - G (x, y) =
              ∑ i : Fin p, ∑ l : Fin (ri i), (F (x, y) - F (xs i, yil i l)) * (u i x * vil i l y) := by
            have h1 : F (x, y) = ∑ i : Fin p, ∑ l : Fin (ri i), F (x, y) * (u i x * vil i l y) := by
              have : ∑ i : Fin p, ∑ l : Fin (ri i), F (x, y) * (u i x * vil i l y) =
                  F (x, y) * ∑ i : Fin p, ∑ l : Fin (ri i), u i x * vil i l y := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
              rw [this, hsum_eq1, mul_one]
            conv_lhs => rw [h1]
            dsimp only [G]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hdiff]
          calc |∑ i : Fin p, ∑ l : Fin (ri i),
                  (F (x, y) - F (xs i, yil i l)) * (u i x * vil i l y)|
              ≤ ∑ i : Fin p, |∑ l : Fin (ri i),
                  (F (x, y) - F (xs i, yil i l)) * (u i x * vil i l y)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin p, ∑ l : Fin (ri i),
                  |(F (x, y) - F (xs i, yil i l)) * (u i x * vil i l y)| :=
                Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin p, ∑ l : Fin (ri i), η * (u i x * vil i l y) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
                have hnn : 0 ≤ u i x * vil i l y :=
                  mul_nonneg ((hu_prec i).2.1 x).1 ((hvil_prec i l).2.1 y).1
                by_cases h0 : u i x * vil i l y = 0
                · rw [h0, mul_zero, abs_zero, mul_zero]
                · rw [abs_mul, abs_of_nonneg hnn]
                  exact mul_le_mul_of_nonneg_right (le_of_lt (hterm_osc i l h0)) hnn
            _ = η * ∑ i : Fin p, ∑ l : Fin (ri i), u i x * vil i l y := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = η := by rw [hsum_eq1, mul_one]
        · -- `(x, y) ∉ K₁ ×ˢ K₂`: `F(x, y) = 0` y cada término activo cumple `|F(xs i, yil i l)| < η`
          have hF0 : F (x, y) = 0 := hF_van (x, y) hxyK
          rw [hF0, zero_sub, abs_neg]
          dsimp only [G]
          calc |∑ i : Fin p, ∑ l : Fin (ri i), F (xs i, yil i l) * u i x * vil i l y|
              ≤ ∑ i : Fin p, |∑ l : Fin (ri i), F (xs i, yil i l) * u i x * vil i l y| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin p, ∑ l : Fin (ri i), |F (xs i, yil i l) * u i x * vil i l y| :=
                Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin p, ∑ l : Fin (ri i), η * (u i x * vil i l y) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
                have hnn : 0 ≤ u i x * vil i l y :=
                  mul_nonneg ((hu_prec i).2.1 x).1 ((hvil_prec i l).2.1 y).1
                rw [mul_assoc]
                by_cases h0 : u i x * vil i l y = 0
                · rw [h0, mul_zero, abs_zero, mul_zero]
                · rw [abs_mul, abs_of_nonneg hnn]
                  have hosc := hterm_osc i l h0
                  rw [hF0, zero_sub, abs_neg] at hosc
                  exact mul_le_mul_of_nonneg_right (le_of_lt hosc) hnn
            _ = η * ∑ i : Fin p, ∑ l : Fin (ri i), u i x * vil i l y := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ ≤ η * 1 := mul_le_mul_of_nonneg_left hsum_le1 (le_of_lt hη)
            _ = η := mul_one _
      -- Integrales iteradas de `G` coinciden por linealidad finita
      let ΦG : X → ℝ := fun x => l1IntegralR ν (fun y => G (x, y))
      let ΨG : Y → ℝ := fun y => l1IntegralR μ (fun x => G (x, y))
      have hG_secY : ∀ x, TINT_DEF_00060_IsCc TY (fun y => G (x, y)) ∧
          ΦG x = ∑ i : Fin p, ∑ l : Fin (ri i),
            (F (xs i, yil i l) * u i x) * l1IntegralR ν (vil i l) := by
        intro x
        have h1 := l1IntegralR_finset_sum_cc TY hY ν hν (Finset.univ : Finset (Fin p))
          (fun i y => ∑ l : Fin (ri i), F (xs i, yil i l) * u i x * vil i l y)
          (fun i _ => (l1IntegralR_finset_sum_cc TY hY ν hν Finset.univ
            (fun l y => (F (xs i, yil i l) * u i x) * vil i l y)
            (fun l _ => cc_smul_mod TY (hvil_prec i l).1 _)).1)
        refine ⟨h1.1, ?_⟩
        dsimp only [ΦG, G]
        rw [h1.2]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 := (l1IntegralR_finset_sum_cc TY hY ν hν (Finset.univ : Finset (Fin (ri i)))
          (fun l y => (F (xs i, yil i l) * u i x) * vil i l y)
          (fun l _ => cc_smul_mod TY (hvil_prec i l).1 _)).2
        rw [h2]
        refine Finset.sum_congr rfl fun l _ => l1IntegralR_smul_cc TY hY ν hν (hvil_prec i l).1 _
      have hG_secX : ∀ y, TINT_DEF_00060_IsCc TX (fun x => G (x, y)) ∧
          ΨG y = ∑ i : Fin p, ∑ l : Fin (ri i),
            (F (xs i, yil i l) * vil i l y) * l1IntegralR μ (u i) := by
        intro y
        have h1 := l1IntegralR_finset_sum_cc TX hX μ hμ (Finset.univ : Finset (Fin p))
          (fun i x => ∑ l : Fin (ri i), F (xs i, yil i l) * u i x * vil i l y)
          (fun i _ => (l1IntegralR_finset_sum_cc TX hX μ hμ Finset.univ
            (fun l x => (F (xs i, yil i l) * vil i l y) * u i x)
            (fun l _ => cc_smul_mod TX (hu_prec i).1 _)).1 |> fun h => by
              have hEq : (fun x => ∑ l : Fin (ri i), (F (xs i, yil i l) * vil i l y) * u i x) =
                  fun x => ∑ l : Fin (ri i), F (xs i, yil i l) * u i x * vil i l y :=
                funext fun x => Finset.sum_congr rfl fun l _ => by ring
              rwa [← hEq])
        refine ⟨h1.1, ?_⟩
        dsimp only [ΨG, G]
        rw [h1.2]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hEq : (fun x => ∑ l : Fin (ri i), F (xs i, yil i l) * u i x * vil i l y) =
            fun x => ∑ l : Fin (ri i), (F (xs i, yil i l) * vil i l y) * u i x :=
          funext fun x => Finset.sum_congr rfl fun l _ => by ring
        rw [hEq]
        have h2 := (l1IntegralR_finset_sum_cc TX hX μ hμ (Finset.univ : Finset (Fin (ri i)))
          (fun l x => (F (xs i, yil i l) * vil i l y) * u i x)
          (fun l _ => cc_smul_mod TX (hu_prec i).1 _)).2
        rw [h2]
        refine Finset.sum_congr rfl fun l _ => l1IntegralR_smul_cc TX hX μ hμ (hu_prec i).1 _
      have hΦG_cc : TINT_DEF_00060_IsCc TX ΦG ∧
          l1IntegralR μ ΦG = ∑ i : Fin p, ∑ l : Fin (ri i),
            F (xs i, yil i l) * l1IntegralR μ (u i) * l1IntegralR ν (vil i l) := by
        have hEq : ΦG = fun x => ∑ i : Fin p, ∑ l : Fin (ri i),
            (F (xs i, yil i l) * l1IntegralR ν (vil i l)) * u i x :=
          funext fun x => (hG_secY x).2.trans (Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun l _ => by ring)
        rw [hEq]
        have h1 := l1IntegralR_finset_sum_cc TX hX μ hμ (Finset.univ : Finset (Fin p))
          (fun i x => ∑ l : Fin (ri i), (F (xs i, yil i l) * l1IntegralR ν (vil i l)) * u i x)
          (fun i _ => (l1IntegralR_finset_sum_cc TX hX μ hμ Finset.univ
            (fun l x => (F (xs i, yil i l) * l1IntegralR ν (vil i l)) * u i x)
            (fun l _ => cc_smul_mod TX (hu_prec i).1 _)).1)
        refine ⟨h1.1, ?_⟩
        rw [h1.2]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 := (l1IntegralR_finset_sum_cc TX hX μ hμ (Finset.univ : Finset (Fin (ri i)))
          (fun l x => (F (xs i, yil i l) * l1IntegralR ν (vil i l)) * u i x)
          (fun l _ => cc_smul_mod TX (hu_prec i).1 _)).2
        rw [h2]
        refine Finset.sum_congr rfl fun l _ => by
          rw [l1IntegralR_smul_cc TX hX μ hμ (hu_prec i).1 _]; ring
      have hΨG_cc : TINT_DEF_00060_IsCc TY ΨG ∧
          l1IntegralR ν ΨG = ∑ i : Fin p, ∑ l : Fin (ri i),
            F (xs i, yil i l) * l1IntegralR μ (u i) * l1IntegralR ν (vil i l) := by
        have hEq : ΨG = fun y => ∑ i : Fin p, ∑ l : Fin (ri i),
            (F (xs i, yil i l) * l1IntegralR μ (u i)) * vil i l y :=
          funext fun y => (hG_secX y).2.trans (Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun l _ => by ring)
        rw [hEq]
        have h1 := l1IntegralR_finset_sum_cc TY hY ν hν (Finset.univ : Finset (Fin p))
          (fun i y => ∑ l : Fin (ri i), (F (xs i, yil i l) * l1IntegralR μ (u i)) * vil i l y)
          (fun i _ => (l1IntegralR_finset_sum_cc TY hY ν hν Finset.univ
            (fun l y => (F (xs i, yil i l) * l1IntegralR μ (u i)) * vil i l y)
            (fun l _ => cc_smul_mod TY (hvil_prec i l).1 _)).1)
        refine ⟨h1.1, ?_⟩
        rw [h1.2]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 := (l1IntegralR_finset_sum_cc TY hY ν hν (Finset.univ : Finset (Fin (ri i)))
          (fun l y => (F (xs i, yil i l) * l1IntegralR μ (u i)) * vil i l y)
          (fun l _ => cc_smul_mod TY (hvil_prec i l).1 _)).2
        rw [h2]
        refine Finset.sum_congr rfl fun l _ =>
          l1IntegralR_smul_cc TY hY ν hν (hvil_prec i l).1 _
      -- Cotas `|∫ Φ dμ - ∫ ΦG dμ| < ε / 2` y `|∫ Ψ dν - ∫ ΨG dν| < ε / 2`
      have hbd1 : |l1IntegralR μ Φ - l1IntegralR μ ΦG| ≤ η * M₂ * M₁ := by
        rw [← l1IntegralR_sub_cc TX hX μ hμ hΦ_cc hΦG_cc.1]
        refine l1IntegralR_abs_le_compact_bound TX hX μ hμ
          (cc_sub_mod TX hΦ_cc hΦG_cc.1) hW₁pre.2 (mul_nonneg (le_of_lt hη) hM₂nn) ?_ ?_
        · intro x hx
          have hxW₁ : x ∉ W₁ := fun h => hx (subset_closure TX _ h)
          have h0 : (fun y => F (x, y) - G (x, y)) = fun _ => 0 := funext fun y => by
            have h1 : F (x, y) = 0 := hF_van (x, y) (fun h => hxW₁ (hK₁W₁ h.1))
            have h2 : G (x, y) = 0 := hG_van (x, y) (fun h => hxW₁ h.1)
            rw [h1, h2, sub_self]
          dsimp only [Φ, ΦG]
          rw [← l1IntegralR_sub_cc TY hY ν hν (hsecY x) (hG_secY x).1, h0]
          have h := l1IntegralR_smul_cc TY hY ν hν (cc_zero_mod TY) 0
          simpa using h
        · intro x _
          dsimp only [Φ, ΦG]
          rw [← l1IntegralR_sub_cc TY hY ν hν (hsecY x) (hG_secY x).1]
          refine l1IntegralR_abs_le_compact_bound TY hY ν hν
            (cc_sub_mod TY (hsecY x) (hG_secY x).1) hW₂pre.2 (le_of_lt hη) ?_ (fun y _ => hFG_bound (x, y))
          intro y hy
          have hyW₂ : y ∉ W₂ := fun h => hy (subset_closure TY _ h)
          have h1 : F (x, y) = 0 := hF_van (x, y) (fun h => hyW₂ (hK₂W₂ h.2))
          have h2 : G (x, y) = 0 := hG_van (x, y) (fun h => hyW₂ h.2)
          rw [h1, h2, sub_self]
      have hbd2 : |l1IntegralR ν Ψ - l1IntegralR ν ΨG| ≤ η * M₁ * M₂ := by
        rw [← l1IntegralR_sub_cc TY hY ν hν hΨ_cc hΨG_cc.1]
        refine l1IntegralR_abs_le_compact_bound TY hY ν hν
          (cc_sub_mod TY hΨ_cc hΨG_cc.1) hW₂pre.2 (mul_nonneg (le_of_lt hη) hM₁nn) ?_ ?_
        · intro y hy
          have hyW₂ : y ∉ W₂ := fun h => hy (subset_closure TY _ h)
          have h0 : (fun x => F (x, y) - G (x, y)) = fun _ => 0 := funext fun x => by
            have h1 : F (x, y) = 0 := hF_van (x, y) (fun h => hyW₂ (hK₂W₂ h.2))
            have h2 : G (x, y) = 0 := hG_van (x, y) (fun h => hyW₂ h.2)
            rw [h1, h2, sub_self]
          dsimp only [Ψ, ΨG]
          rw [← l1IntegralR_sub_cc TX hX μ hμ (hsecX y) (hG_secX y).1, h0]
          have h := l1IntegralR_smul_cc TX hX μ hμ (cc_zero_mod TX) 0
          simpa using h
        · intro y _
          dsimp only [Ψ, ΨG]
          rw [← l1IntegralR_sub_cc TX hX μ hμ (hsecX y) (hG_secX y).1]
          refine l1IntegralR_abs_le_compact_bound TX hX μ hμ
            (cc_sub_mod TX (hsecX y) (hG_secX y).1) hW₁pre.2 (le_of_lt hη) ?_ (fun x _ => hFG_bound (x, y))
          intro x hx
          have hxW₁ : x ∉ W₁ := fun h => hx (subset_closure TX _ h)
          have h1 : F (x, y) = 0 := hF_van (x, y) (fun h => hxW₁ (hK₁W₁ h.1))
          have h2 : G (x, y) = 0 := hG_van (x, y) (fun h => hxW₁ h.1)
          rw [h1, h2, sub_self]
      have hηM : η * M₁ * M₂ < ε / 2 := by
        dsimp only [η]
        have hd : 0 < (M₁ + 1) * (M₂ + 1) := by positivity
        have hlt1 : M₁ * M₂ / ((M₁ + 1) * (M₂ + 1)) < 1 := by
          rw [div_lt_one hd]; nlinarith
        calc ε / (2 * (M₁ + 1) * (M₂ + 1)) * M₁ * M₂
            = (ε / 2) * (M₁ * M₂ / ((M₁ + 1) * (M₂ + 1))) := by field_simp
          _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt1 (by linarith)
          _ = ε / 2 := mul_one _
      have hGeq : l1IntegralR μ ΦG = l1IntegralR ν ΨG := hΦG_cc.2.trans hΨG_cc.2.symm
      have htri : l1IntegralR μ Φ - l1IntegralR ν Ψ =
          (l1IntegralR μ Φ - l1IntegralR μ ΦG) - (l1IntegralR ν Ψ - l1IntegralR ν ΨG) := by
        rw [hGeq]; ring
      rw [htri]
      have habs := abs_sub (l1IntegralR μ Φ - l1IntegralR μ ΦG) (l1IntegralR ν Ψ - l1IntegralR ν ΨG)
      linarith
    · -- `K₁ = ∅ ∨ K₂ = ∅`, luego `F ≡ 0` y ambas integrales iteradas valen `0`
      have hF0 : ∀ q : X × Y, F q = 0 := fun q => hF_van q fun h => hKne ⟨⟨q.1, h.1⟩, ⟨q.2, h.2⟩⟩
      have hΦ0 : Φ = fun _ => 0 := funext fun x => by
        dsimp only [Φ]; simp_rw [hF0]
        have h := l1IntegralR_smul_cc TY hY ν hν (cc_zero_mod TY) 0
        simpa using h
      have hΨ0 : Ψ = fun _ => 0 := funext fun y => by
        dsimp only [Ψ]; simp_rw [hF0]
        have h := l1IntegralR_smul_cc TX hX μ hμ (cc_zero_mod TX) 0
        simpa using h
      rw [hΦ0, hΨ0]
      have h1 : l1IntegralR μ (fun _ => (0 : ℝ)) = 0 := by
        have h := l1IntegralR_smul_cc TX hX μ hμ (cc_zero_mod TX) 0; simpa using h
      have h2 : l1IntegralR ν (fun _ => (0 : ℝ)) = 0 := by
        have h := l1IntegralR_smul_cc TY hY ν hν (cc_zero_mod TY) 0; simpa using h
      rw [h1, h2, sub_self, abs_zero]; linarith
  linarith [abs_eq_zero.mp hdiff0]

/-! ### Auxiliar de continuidad de `x ↦ ∫ R_x g dν` para `g ∈ C_c(G)` -/

lemma isContinuousReal_rightTranslate_integral {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    (ν : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
    (hν : TINT_DEF_00061_IsRadonMeasure TG.top ν)
    {g : G → ℝ} (hg : TINT_DEF_00060_IsCc TG.top g) :
    TINT_DEF_00060_IsContinuousReal TG.top (fun x => l1IntegralR ν (TINT_DEF_00063_rightTranslate x g)) := by
  rw [isContinuousReal_iff_nhds]
  intro x₀ ε hε
  obtain ⟨U₀, hx₀U₀, hU₀o, hK₀c⟩ := hLCH.2 x₀
  let K₀ := TINT_DEF_00060_closure TG.top U₀
  let K₁ := TINT_DEF_00063_setMul (TINT_DEF_00060_supp TG.top g) (TINT_DEF_00063_setInv K₀)
  have hK₀i_c : TINT_DEF_00060_IsCompact TG.top (TINT_DEF_00063_setInv K₀) := by
    have hEq : (fun x : G => x⁻¹) '' K₀ = TINT_DEF_00063_setInv K₀ := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_setInv] using hy
      · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
    rw [← hEq]; exact isCompact_image_of_continuous TG.inv_continuous hK₀c
  have hK₁c : TINT_DEF_00060_IsCompact TG.top K₁ := by
    have hEq : (fun p : G × G => p.1 * p.2) '' (TINT_DEF_00060_supp TG.top g ×ˢ TINT_DEF_00063_setInv K₀) = K₁ := by
      ext z; constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    rw [← hEq]
    exact isCompact_image_of_continuous TG.mul_continuous (isCompact_prod hg.2 hK₀i_c)
  have hνK₁nn := TINT_DEF_00015_NNExtReal.toReal_nonneg (ν K₁)
  let η : ℝ := ε / ((ν K₁).toReal + 1)
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨V, hVo, h1V, _, hVunif, _⟩ := TINT_PRO_00076_cc_uniform_continuity TG hg hη
  let W : Set G := U₀ ∩ TINT_DEF_00063_leftMulSet x₀ V
  have hWo : TG.top.IsOpen W := TG.top.isOpen_inter hU₀o (isOpen_leftMulSet TG x₀ hVo)
  have hx₀W : x₀ ∈ W := ⟨hx₀U₀, ⟨1, h1V, mul_one x₀⟩⟩
  refine ⟨W, hWo, hx₀W, fun x hxW => ?_⟩
  have hxK₀ : x ∈ K₀ := subset_closure TG.top _ hxW.1
  have hx₀K₀ : x₀ ∈ K₀ := subset_closure TG.top _ hx₀U₀
  obtain ⟨v, hvV, hxv⟩ := hxW.2
  have hdiff_eq : l1IntegralR ν (TINT_DEF_00063_rightTranslate x g) -
      l1IntegralR ν (TINT_DEF_00063_rightTranslate x₀ g) =
      l1IntegralR ν (fun t => TINT_DEF_00063_rightTranslate x g t - TINT_DEF_00063_rightTranslate x₀ g t) :=
    (l1IntegralR_sub_cc TG.top hLCH ν hν
      (((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 g x hg).2.1.1)
      (((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 g x₀ hg).2.1.1)).symm
  rw [hdiff_eq]
  have hvan : ∀ t, t ∉ K₁ →
      TINT_DEF_00063_rightTranslate x g t - TINT_DEF_00063_rightTranslate x₀ g t = 0 := by
    intro t ht
    have h1 : g (t * x) = 0 := by
      by_contra hne
      apply ht
      exact ⟨t * x, subset_closure TG.top _ hne, x⁻¹, by simpa [TINT_DEF_00063_setInv] using hxK₀, by group⟩
    have h2 : g (t * x₀) = 0 := by
      by_contra hne
      apply ht
      exact ⟨t * x₀, subset_closure TG.top _ hne, x₀⁻¹, by simpa [TINT_DEF_00063_setInv] using hx₀K₀, by group⟩
    dsimp only [TINT_DEF_00063_rightTranslate]; rw [h1, h2, sub_self]
  have hbd : ∀ t ∈ K₁,
      |TINT_DEF_00063_rightTranslate x g t - TINT_DEF_00063_rightTranslate x₀ g t| ≤ η := by
    intro t _
    have hmem : (t * x₀)⁻¹ * (t * x) ∈ V := by
      have : (t * x₀)⁻¹ * (t * x) = v := by
        have hx_eq : x = x₀ * v := hxv.symm
        rw [hx_eq]; group
      rwa [this]
    exact le_of_lt (hVunif (t * x) (t * x₀) hmem)
  have hle := l1IntegralR_abs_le_compact_bound TG.top hLCH ν hν
    (cc_sub_mod TG.top (((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 g x hg).2.1.1)
      (((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 g x₀ hg).2.1.1))
    hK₁c (le_of_lt hη) hvan hbd
  have hlt : η * (ν K₁).toReal < ε := by
    dsimp only [η]
    have hd : 0 < (ν K₁).toReal + 1 := by linarith
    calc ε / ((ν K₁).toReal + 1) * (ν K₁).toReal
        = ε * ((ν K₁).toReal / ((ν K₁).toReal + 1)) := by field_simp
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hd).mpr (by linarith)) hε
      _ = ε := mul_one _
  exact lt_of_le_of_lt hle hlt

/-! ### `TINT-THM-00092` (§17.5.2, `DC`): Unicidad esencial de la medida de Haar -/

/-- `TINT-THM-00092` (`DC`, §17.5.2): Cualesquiera dos medidas de Haar izquierdas (resp. derechas)
sobre un grupo LCH arbitrario difieren en una única constante real estrictamente positiva. -/
theorem TINT_THM_00092_haar_uniqueness {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG) :
    (∀ μ ν : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top),
      TINT_DEF_00064_IsLeftHaarMeasure TG μ → TINT_DEF_00064_IsLeftHaarMeasure TG ν →
      ∃! c : ℝ, 0 < c ∧
        ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, ν E = ofReal c * μ E) ∧
    (∀ μ ν : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top),
      TINT_DEF_00064_IsRightHaarMeasure TG μ → TINT_DEF_00064_IsRightHaarMeasure TG ν →
      ∃! c : ℝ, 0 < c ∧
        ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, ν E = ofReal c * μ E) := by
  classical
  have hleft : ∀ μ ν : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top),
      TINT_DEF_00064_IsLeftHaarMeasure TG μ → TINT_DEF_00064_IsLeftHaarMeasure TG ν →
      ∃! c : ℝ, 0 < c ∧
        ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, ν E = ofReal c * μ E := by
    intro μ ν hμ hν
    obtain ⟨g, hgprec, _⟩ := TINT_LEM_00023_lch_urysohn TG.top hLCH
      (isCompact_singleton TG.top 1) TG.top.isOpen_univ (Set.subset_univ _)
    have hg : TINT_DEF_00060_IsCc TG.top g := hgprec.1
    have hgnn : ∀ x, 0 ≤ g x := fun x => (hgprec.2.1 x).1
    have hgne : ∃ x, 0 < g x := ⟨1, by rw [hgprec.2.2 1 rfl]; exact zero_lt_one⟩
    have hμg_pos : 0 < l1IntegralR μ g :=
      (TINT_PRO_00077_haar_positivity_and_compact_iff TG hLCH μ hμ).2.1 g hg hgnn hgne
    have hνg_pos : 0 < l1IntegralR ν g :=
      (TINT_PRO_00077_haar_positivity_and_compact_iff TG hLCH ν hν).2.1 g hg hgnn hgne
    let h : G → ℝ := fun x => l1IntegralR ν (TINT_DEF_00063_rightTranslate x g)
    have hh_pos : ∀ x : G, 0 < h x := fun x => by
      have hRx := ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 g x hg).2.1.1
      exact (TINT_PRO_00077_haar_positivity_and_compact_iff TG hLCH ν hν).2.1 _ hRx
        (fun t => hgnn (t * x)) ⟨x⁻¹, by dsimp only [TINT_DEF_00063_rightTranslate]; rw [inv_mul_cancel, hgprec.2.2 1 rfl]; exact zero_lt_one⟩
    have hh_cont : TINT_DEF_00060_IsContinuousReal TG.top h :=
      isContinuousReal_rightTranslate_integral TG hLCH ν hν.1 hg
    -- Fórmula universal `∫ f dμ / ∫ g dμ = ∫ (f(y⁻¹) / h(y⁻¹)) dν(y)` para toda `μ` de Haar izquierda
    have huniv : ∀ (μ' : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top)),
        TINT_DEF_00064_IsLeftHaarMeasure TG μ' →
        ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
        l1IntegralR μ' f =
          l1IntegralR μ' g * l1IntegralR ν (fun y => f y⁻¹ / h y⁻¹) := by
      intro μ' hμ' f hf
      let TP := TINT_DEF_00063_prodTop TG.top TG.top
      have hfst : TINT_DEF_00063_IsContinuousMap TP TG.top Prod.fst := fun U hUo p hp =>
        ⟨U, Set.univ, hUo, TG.top.isOpen_univ, hp, trivial, fun q hq => hq.1⟩
      have hsnd : TINT_DEF_00063_IsContinuousMap TP TG.top Prod.snd := fun V hVo p hp =>
        ⟨Set.univ, V, TG.top.isOpen_univ, hVo, trivial, hp, fun q hq => hq.2⟩
      have hswap : TINT_DEF_00063_IsContinuousMap TP TP (fun p : G × G => (p.2, p.1)) := by
        intro W hW p hp
        obtain ⟨U, V, hUo, hVo, hp2, hp1, hsub⟩ := hW (p.2, p.1) hp
        exact ⟨V, U, hVo, hUo, hp1, hp2, fun q hq => hsub ⟨hq.2, hq.1⟩⟩
      have hprod_yx : TINT_DEF_00063_IsContinuousMap TP TG.top (fun p : G × G => p.2 * p.1) :=
        isContinuousMap_comp (ψ := fun p : G × G => p.1 * p.2) TG.mul_continuous hswap
      have hprod_yinvx : TINT_DEF_00063_IsContinuousMap TP TG.top (fun p : G × G => p.2⁻¹ * p.1) := by
        have hpair : TINT_DEF_00063_IsContinuousMap TP TP (fun p : G × G => (p.2⁻¹, p.1)) := by
          intro W hW p hp
          obtain ⟨U, V, hUo, hVo, hp2i, hp1, hsub⟩ := hW (p.2⁻¹, p.1) hp
          exact ⟨V, (fun x : G => x⁻¹) ⁻¹' U, hVo, TG.inv_continuous U hUo, hp1, hp2i,
            fun q hq => hsub ⟨hq.2, hq.1⟩⟩
        exact isContinuousMap_comp (ψ := fun p : G × G => p.1 * p.2) TG.mul_continuous hpair
      let Kf := TINT_DEF_00060_supp TG.top f
      let Kg := TINT_DEF_00060_supp TG.top g
      let Kinv := TINT_DEF_00063_setMul Kg (TINT_DEF_00063_setInv Kf)
      have hKinv_c : TINT_DEF_00060_IsCompact TG.top Kinv := by
        have hKfi : TINT_DEF_00060_IsCompact TG.top (TINT_DEF_00063_setInv Kf) := by
          have hEq : (fun x : G => x⁻¹) '' Kf = TINT_DEF_00063_setInv Kf := by
            ext x; constructor
            · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_setInv] using hy
            · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
          rw [← hEq]; exact isCompact_image_of_continuous TG.inv_continuous hf.2
        have hEq : (fun p : G × G => p.1 * p.2) '' (Kg ×ˢ TINT_DEF_00063_setInv Kf) = Kinv := by
          ext z; constructor
          · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
          · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
        rw [← hEq]
        exact isCompact_image_of_continuous TG.mul_continuous (isCompact_prod hg.2 hKfi)
      have hTP_LCH : TINT_DEF_00060_IsLCH TP := isLCH_prod hLCH hLCH
      let F : G × G → ℝ := fun p => f p.1 * g (p.2 * p.1) * (h p.1)⁻¹
      have hF_cc : TINT_DEF_00060_IsCc TP F := by
        have hcont : TINT_DEF_00060_IsContinuousReal TP F :=
          isContinuousReal_mul TP
            (isContinuousReal_mul TP (isContinuousReal_comp_map hf.1 hfst)
              (isContinuousReal_comp_map hg.1 hprod_yx))
            (isContinuousReal_comp_map (f := fun x => (h x)⁻¹)
              (isContinuousReal_inv_pos TG.top hh_cont hh_pos) hfst)
        refine ⟨hcont, ?_⟩
        have hKprod_c : TINT_DEF_00060_IsCompact TP (Kf ×ˢ Kinv) := isCompact_prod hf.2 hKinv_c
        have hsub : TINT_DEF_00060_supp TP F ⊆ Kf ×ˢ Kinv := by
          refine closure_minimal TP (fun p hp => ?_)
            ((TINT_PRO_00070_compact_closed_and_extrema TP).1 hTP_LCH.1 hKprod_c)
          have hf1 : f p.1 ≠ 0 := fun h0 => hp (by simp [F, h0])
          have hg2 : g (p.2 * p.1) ≠ 0 := fun h0 => hp (by simp [F, h0])
          refine ⟨Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hf1, p.2 * p.1,
            Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hg2,
            p.1⁻¹, by simpa [TINT_DEF_00063_setInv, Kf, TINT_DEF_00060_supp] using
              Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hf1, by group⟩
        exact (TINT_PRO_00070_compact_closed_and_extrema TP).2.1 hKprod_c (isClosed_closure TP _) hsub
      let H : G × G → ℝ := fun p => f (p.2⁻¹ * p.1) * g p.1 * (h (p.2⁻¹ * p.1))⁻¹
      have hH_cc : TINT_DEF_00060_IsCc TP H := by
        have hcont : TINT_DEF_00060_IsContinuousReal TP H :=
          isContinuousReal_mul TP
            (isContinuousReal_mul TP (isContinuousReal_comp_map hf.1 hprod_yinvx)
              (isContinuousReal_comp_map hg.1 hfst))
            (isContinuousReal_comp_map (f := fun x => (h x)⁻¹)
              (isContinuousReal_inv_pos TG.top hh_cont hh_pos) hprod_yinvx)
        refine ⟨hcont, ?_⟩
        have hKprod_c : TINT_DEF_00060_IsCompact TP (Kg ×ˢ Kinv) := isCompact_prod hg.2 hKinv_c
        have hsub : TINT_DEF_00060_supp TP H ⊆ Kg ×ˢ Kinv := by
          refine closure_minimal TP (fun p hp => ?_)
            ((TINT_PRO_00070_compact_closed_and_extrema TP).1 hTP_LCH.1 hKprod_c)
          have hf1 : f (p.2⁻¹ * p.1) ≠ 0 := fun h0 => hp (by simp [H, h0])
          have hg2 : g p.1 ≠ 0 := fun h0 => hp (by simp [H, h0])
          refine ⟨Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hg2, p.1,
            Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hg2,
            (p.2⁻¹ * p.1)⁻¹, by simpa [TINT_DEF_00063_setInv, Kf, TINT_DEF_00060_supp] using
              Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hf1, by group⟩
        exact (TINT_PRO_00070_compact_closed_and_extrema TP).2.1 hKprod_c (isClosed_closure TP _) hsub
      -- Paso 1: `∫_x ∫_y F(x, y) dν(y) dμ'(x) = ∫_x f(x) dμ'(x)`
      have hstep1 : l1IntegralR μ' (fun x => l1IntegralR ν (fun y => F (x, y))) = l1IntegralR μ' f := by
        congr 1; funext x
        have hEq : (fun y => F (x, y)) = fun y => (f x * (h x)⁻¹) * TINT_DEF_00063_rightTranslate x g y :=
          funext fun y => by dsimp only [F, TINT_DEF_00063_rightTranslate]; ring
        rw [hEq, l1IntegralR_smul_cc TG.top hLCH ν hν.1
          (((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 g x hg).2.1.1)]
        change f x * (h x)⁻¹ * h x = f x
        rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt (hh_pos x)), mul_one]
      -- Paso 2: Fubini sobre `F` + invariancia izquierda de `μ'` en `x ↦ y⁻¹ x`
      have hFub1 := (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ' ν hμ'.1 hν.1 hF_cc).2.2
      have hinvμ' := (TINT_PRO_00077_haar_equiv_integral TG hLCH μ' hμ'.1).1.mp hμ'.2.2
      have hstep2 : l1IntegralR ν (fun y => l1IntegralR μ' (fun x => F (x, y))) =
          l1IntegralR ν (fun y => l1IntegralR μ' (fun x => H (x, y))) := by
        congr 1; funext y
        have hFy_cc : TINT_DEF_00060_IsCc TG.top (fun x => F (x, y)) :=
          (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ' ν hμ'.1 hν.1 hF_cc).2.1.1 y
        have hShift := (hinvμ' y (fun x => F (x, y)) hFy_cc).symm
        have hEq : TINT_DEF_00063_leftTranslate y (fun x => F (x, y)) = fun x => H (x, y) := by
          funext x; dsimp only [TINT_DEF_00063_leftTranslate, F, H]
          rw [mul_inv_cancel_left]
        rwa [hEq] at hShift
      -- Paso 3: Fubini sobre `H` + invariancia izquierda de `ν` en `y ↦ x y`
      have hFub2 := (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ' ν hμ'.1 hν.1 hH_cc).2.2
      have hinvν := (TINT_PRO_00077_haar_equiv_integral TG hLCH ν hν.1).1.mp hν.2.2
      have hstep3 : l1IntegralR μ' (fun x => l1IntegralR ν (fun y => H (x, y))) =
          l1IntegralR μ' g * l1IntegralR ν (fun y => f y⁻¹ / h y⁻¹) := by
        have hEq : (fun x => l1IntegralR ν (fun y => H (x, y))) =
            fun x => l1IntegralR ν (fun y => f y⁻¹ / h y⁻¹) * g x := by
          funext x
          let ψx : G → ℝ := fun y => f (y⁻¹ * x) * (h (y⁻¹ * x))⁻¹
          have hψ_cc : TINT_DEF_00060_IsCc TG.top ψx := by
            have h1 := ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 f x hf).2.1.1
            have h2 := ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 _ 1 h1).2.2.1
            have hmap : TINT_DEF_00063_IsContinuousMap TG.top TG.top (fun y : G => y⁻¹ * x) :=
              isContinuousMap_comp ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 x).2.1
                TG.inv_continuous
            have hinv_cont : TINT_DEF_00060_IsContinuousReal TG.top (fun y => (h (y⁻¹ * x))⁻¹) :=
              isContinuousReal_comp_map (f := fun z => (h z)⁻¹)
                (isContinuousReal_inv_pos TG.top hh_cont hh_pos) hmap
            exact cc_mul_cont_mod TG.top h2 hinv_cont
          have hHx_eq : (fun y => H (x, y)) = fun y => g x * ψx y := funext fun y => by
            dsimp only [H, ψx]; ring
          rw [hHx_eq, l1IntegralR_smul_cc TG.top hLCH ν hν.1 hψ_cc (g x)]
          have hShift := (hinvν x⁻¹ ψx hψ_cc).symm
          have hL_eq : TINT_DEF_00063_leftTranslate x⁻¹ ψx = fun y => f y⁻¹ / h y⁻¹ := by
            funext y
            dsimp only [TINT_DEF_00063_leftTranslate, ψx]
            rw [inv_inv, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, div_eq_mul_inv]
          rw [hL_eq] at hShift
          rw [hShift, mul_comm]
        rw [hEq, l1IntegralR_smul_cc TG.top hLCH μ' hμ'.1 hg, mul_comm]
      calc l1IntegralR μ' f
          = l1IntegralR μ' (fun x => l1IntegralR ν (fun y => F (x, y))) := hstep1.symm
        _ = l1IntegralR ν (fun y => l1IntegralR μ' (fun x => F (x, y))) := hFub1
        _ = l1IntegralR ν (fun y => l1IntegralR μ' (fun x => H (x, y))) := hstep2
        _ = l1IntegralR μ' (fun x => l1IntegralR ν (fun y => H (x, y))) := hFub2.symm
        _ = l1IntegralR μ' g * l1IntegralR ν (fun y => f y⁻¹ / h y⁻¹) := hstep3
    -- Deducción de `c := ∫ g dν / ∫ g dμ` y unicidad vía RMK
    let c : ℝ := l1IntegralR ν g / l1IntegralR μ g
    have hc : 0 < c := div_pos hνg_pos hμg_pos
    have hΛ : TINT_THM_00086_IsPositiveCcFunctional TG.top (fun f => l1IntegralR ν f) := by
      refine ⟨fun f₁ f₂ hf₁ hf₂ α β => l1IntegralR_linear_cc TG.top hLCH ν hν.1 hf₁ hf₂ α β,
        fun f _ hfnn => by dsimp only; rw [l1IntegralR_of_nonneg ν hfnn]; exact TINT_DEF_00015_NNExtReal.toReal_nonneg _⟩
    have hrmk := TINT_THM_00086_rmk_positive_representation TG.top hLCH (fun f => l1IntegralR ν f) hΛ
    have hEq_cc : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
        l1IntegralR (scaleMeasure c hc μ) f = l1IntegralR ν f := by
      intro f hf
      rw [(l1IntegralR_scaleMeasure c hc μ (cc_l1IntegrableR_of_radon TG.top hLCH μ hμ.1 hf)).2,
        huniv μ hμ f hf, huniv ν hν f hf]
      dsimp only [c]; field_simp [ne_of_gt hμg_pos]
    have hEq_meas : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, ν E = ofReal c * μ E := by
      intro E hE
      have h1 := hrmk.2.2.2.1 ν hν.1
        (fun f hf => ⟨cc_l1IntegrableR_of_radon TG.top hLCH ν hν.1 hf, rfl⟩) E hE
      have h2 := hrmk.2.2.2.1 (scaleMeasure c hc μ) (scaleMeasure_isRadon TG.top c hc μ hμ.1)
        (fun f hf => ⟨cc_l1IntegrableR_of_radon TG.top hLCH _ (scaleMeasure_isRadon TG.top c hc μ hμ.1) hf,
          hEq_cc f hf⟩) E hE
      exact h1.trans h2.symm
    refine ⟨c, ⟨hc, hEq_meas⟩, fun c' ⟨hc', hEq'⟩ => ?_⟩
    have hInt : l1IntegralR ν g = c' * l1IntegralR μ g := by
      rw [← (l1IntegralR_scaleMeasure c' hc' μ (cc_l1IntegrableR_of_radon TG.top hLCH μ hμ.1 hg)).2]
      exact l1IntegralR_congr_measure hEq' g
    have hInt2 : l1IntegralR ν g = c * l1IntegralR μ g := by
      dsimp only [c]; field_simp [ne_of_gt hμg_pos]
    have : c' * l1IntegralR μ g = c * l1IntegralR μ g := hInt.symm.trans hInt2
    exact mul_right_cancel₀ (ne_of_gt hμg_pos) this
  refine ⟨hleft, fun μ ν hμ hν => ?_⟩
  -- Caso derecho por reflexión `μ̃(E) := μ(E⁻¹)`
  have him_inv : ∀ E : Set G, (fun x : G => x⁻¹) '' E = TINT_DEF_00063_setInv E := by
    intro E; ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_setInv] using hy
    · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
  have hrefl_left : ∀ (ρ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top)),
      TINT_DEF_00064_IsRightHaarMeasure TG ρ →
      TINT_DEF_00064_IsLeftHaarMeasure TG
        (homeoPullbackMeasure (fun x : G => x⁻¹) (fun x : G => x⁻¹) TG.inv_continuous inv_inv inv_inv ρ) := by
    intro ρ hρ
    refine ⟨homeoPullbackMeasure_isRadon _ _ TG.inv_continuous TG.inv_continuous inv_inv inv_inv ρ hρ.1, ?_, ?_⟩
    · obtain ⟨E, hEm, hEne⟩ := hρ.2.1
      refine ⟨TINT_DEF_00063_setInv E, by
        rw [← him_inv]; exact image_mem_borelSigmaTop_homeo _ _ TG.inv_continuous inv_inv inv_inv hEm, ?_⟩
      change ρ ((fun x : G => x⁻¹) '' TINT_DEF_00063_setInv E) ≠ 0
      rw [him_inv]
      have hinv2 : TINT_DEF_00063_setInv (TINT_DEF_00063_setInv E) = E := by ext x; simp [TINT_DEF_00063_setInv]
      rwa [hinv2]
    · intro a E hEm
      change ρ ((fun x : G => x⁻¹) '' TINT_DEF_00063_leftMulSet a E) = ρ ((fun x : G => x⁻¹) '' E)
      rw [him_inv, him_inv]
      have hEq : TINT_DEF_00063_setInv (TINT_DEF_00063_leftMulSet a E) =
          TINT_DEF_00063_rightMulSet (TINT_DEF_00063_setInv E) a⁻¹ := by
        ext z; constructor
        · rintro ⟨x, hxE, hax⟩
          refine ⟨x⁻¹, by simpa [TINT_DEF_00063_setInv] using hxE, ?_⟩
          have := congrArg (·⁻¹) hax; simpa [mul_inv_rev] using this
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y⁻¹, hy, by simp [mul_inv_rev]⟩
      rw [hEq]
      have hEm' : TINT_DEF_00063_setInv E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets := by
        rw [← him_inv]; exact image_mem_borelSigmaTop_homeo _ _ TG.inv_continuous inv_inv inv_inv hEm
      exact hρ.2.2 a⁻¹ (TINT_DEF_00063_setInv E) hEm'
  let μt := homeoPullbackMeasure (fun x : G => x⁻¹) (fun x : G => x⁻¹) TG.inv_continuous inv_inv inv_inv μ
  let νt := homeoPullbackMeasure (fun x : G => x⁻¹) (fun x : G => x⁻¹) TG.inv_continuous inv_inv inv_inv ν
  obtain ⟨c, ⟨hc, hEq⟩, huniq⟩ := hleft μt νt (hrefl_left μ hμ) (hrefl_left ν hν)
  have hinv_inv : ∀ E : Set G, TINT_DEF_00063_setInv (TINT_DEF_00063_setInv E) = E := fun E => by
    ext x; simp [TINT_DEF_00063_setInv]
  refine ⟨c, ⟨hc, fun E hE => ?_⟩, fun c' ⟨hc', hEq'⟩ => huniq c' ⟨hc', fun E hE => ?_⟩⟩
  · have hE' : TINT_DEF_00063_setInv E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets := by
      rw [← him_inv]; exact image_mem_borelSigmaTop_homeo _ _ TG.inv_continuous inv_inv inv_inv hE
    have h1 := hEq (TINT_DEF_00063_setInv E) hE'
    change ν ((fun x : G => x⁻¹) '' TINT_DEF_00063_setInv E) =
      ofReal c * μ ((fun x : G => x⁻¹) '' TINT_DEF_00063_setInv E) at h1
    rwa [him_inv, hinv_inv] at h1
  · have hE' : (fun x : G => x⁻¹) '' E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
      image_mem_borelSigmaTop_homeo _ _ TG.inv_continuous inv_inv inv_inv hE
    exact hEq' _ hE'

/-! ### `TINT-COR-00028` (§17.5.3, `DC`): Caracterización de `λ_n` en `(ℝⁿ, +)` como medida de Haar -/

/-- `TINT-COR-00028`: Topología euclidiana `ℓ_∞` sobre `ℝⁿ` (`Fin n → ℝ`) como `TopSpace`. -/
def TINT_COR_00028_euclidTop (n : ℕ) : TINT_DEF_00060_TopSpace (Fin n → ℝ) where
  IsOpen := TINT_DEF_00018_IsOpenN
  isOpen_empty := isOpenN_empty n
  isOpen_univ := isOpenN_univ n
  isOpen_inter := fun hU hV => isOpenN_inter hU hV
  isOpen_sUnion := fun {_} h𝒰 => isOpenN_sUnion h𝒰

lemma euclidTop_isLCH (n : ℕ) : TINT_DEF_00060_IsLCH (TINT_COR_00028_euclidTop n) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    let r : ℝ := |x i - y i| / 2
    have hr : 0 < r := half_pos (abs_pos.mpr (sub_ne_zero.mpr hi))
    refine ⟨TINT_DEF_00008_ballInf x r, TINT_DEF_00008_ballInf y r,
      isOpenN_ballInf x r, isOpenN_ballInf y r,
      fun j => by simpa [r] using hr, fun j => by simpa [r] using hr, ?_⟩
    rw [Set.disjoint_left]
    intro z hzx hzy
    have h1 := hzx i
    have h2 := hzy i
    have htri : |x i - y i| ≤ |z i - x i| + |z i - y i| := by
      have : x i - y i = (z i - y i) - (z i - x i) := by ring
      rw [this]; linarith [abs_sub (z i - y i) (z i - x i)]
    dsimp only [r] at h1 h2; linarith
  · intro x
    let U : Set (Fin n → ℝ) := TINT_DEF_00008_ballInf x 1
    let Q : Set (Fin n → ℝ) := TINT_DEF_00018_closedBox (fun i => x i - 1) (fun i => x i + 1)
    have hUo : (TINT_COR_00028_euclidTop n).IsOpen U := isOpenN_ballInf x 1
    have hxU : x ∈ U := fun i => by simp
    have hQc : TINT_DEF_00060_IsCompact (TINT_COR_00028_euclidTop n) Q := by
      have hhb := (TINT_THM_00023_heine_borel Q).mpr ⟨isClosedN_closedBox _ _,
        ⟨(∑ i : Fin n, |x i|) + 2, by
          have := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) fun i _ => abs_nonneg (x i)
          linarith,
          fun y hy i => by
            have hyi := hy i
            have hle : |x i| ≤ ∑ j : Fin n, |x j| :=
              Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
            rw [abs_le]
            constructor <;> linarith [neg_abs_le (x i), le_abs_self (x i)]⟩⟩
      exact hhb
    have hUsubQ : U ⊆ Q := fun y hy i => by
      have := abs_lt.mp (hy i); constructor <;> linarith
    have hclQ : TINT_DEF_00060_closure (TINT_COR_00028_euclidTop n) U ⊆ Q :=
      closure_minimal (TINT_COR_00028_euclidTop n) hUsubQ (isClosedN_closedBox _ _)
    have hcl_comp : TINT_DEF_00060_IsCompact (TINT_COR_00028_euclidTop n)
        (TINT_DEF_00060_closure (TINT_COR_00028_euclidTop n) U) :=
      (TINT_PRO_00070_compact_closed_and_extrema (TINT_COR_00028_euclidTop n)).2.1
        hQc (isClosed_closure (TINT_COR_00028_euclidTop n) _) hclQ
    exact ⟨U, hxU, hUo, hcl_comp⟩

lemma euclidTop_isSecondCountable (n : ℕ) :
    TINT_DEF_00060_IsSecondCountable (TINT_COR_00028_euclidTop n) := by
  classical
  haveI : Nonempty ((Fin n → ℚ) × ℕ) := ⟨(fun _ => 0, 0)⟩
  obtain ⟨f, hsurj⟩ := exists_surjective_nat ((Fin n → ℚ) × ℕ)
  refine ⟨fun k => TINT_DEF_00008_ballInf (fun i => ((f k).1 i : ℝ)) (1 / ((f k).2 + 1 : ℝ)),
    fun k => isOpenN_ballInf _ _, ?_⟩
  intro U hUo x hxU
  obtain ⟨r, hr, hsub⟩ := hUo x hxU
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / r)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hrad_lt : 1 / ((m : ℝ) + 1) < r / 2 := by
    rw [div_lt_div_iff₀ hm1 zero_lt_two, one_mul]
    have h2 : 2 < (m : ℝ) * r := (div_lt_iff₀ hr).mp hm
    linarith
  have hq : ∀ i : Fin n, ∃ q : ℚ, |x i - (q : ℝ)| < 1 / ((m : ℝ) + 1) := fun i => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x i - 1 / ((m : ℝ) + 1) < x i + 1 / ((m : ℝ) + 1) by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let qv : Fin n → ℚ := fun i => (hq i).choose
  obtain ⟨k, hk⟩ := hsurj (qv, m)
  refine ⟨k, ?_, ?_⟩
  · intro i
    rw [hk]
    exact (hq i).choose_spec
  · intro y hy
    apply hsub
    intro i
    have h1 : |y i - (qv i : ℝ)| < 1 / ((m : ℝ) + 1) := by
      have := hy i; rwa [hk] at this
    have h2 : |x i - (qv i : ℝ)| < 1 / ((m : ℝ) + 1) := (hq i).choose_spec
    have htri : |y i - x i| ≤ |y i - (qv i : ℝ)| + |x i - (qv i : ℝ)| := by
      have : y i - x i = (y i - (qv i : ℝ)) - (x i - (qv i : ℝ)) := by ring
      rw [this]; exact abs_sub _ _
    linarith

/-- Auxiliar: la medida exterior `λ_n*` es invariante por traslaciones `x ↦ x + v` sin importar
módulos externos con elección plena. -/
lemma lebesgueOuterVal_translate {n : ℕ} (v : Fin n → ℝ) (E : Set (Fin n → ℝ)) :
    TINT_DEF_00022_lebesgueOuterVal ((fun x => x + v) '' E) = TINT_DEF_00022_lebesgueOuterVal E := by
  have hshift : ∀ (w : Fin n → ℝ) (A : Set (Fin n → ℝ)),
      TINT_DEF_00022_lebesgueOuterVal ((fun x => x + w) '' A) ≤ TINT_DEF_00022_lebesgueOuterVal A := by
    intro w A
    refine le_nnInf ?_
    rintro _ ⟨U, hcov, rfl⟩
    let shiftOpt : Option (TINT_DEF_00008_Rect n) → Option (TINT_DEF_00008_Rect n)
      | none => none
      | some R => some {
          lower := fun i => R.lower i + w i
          upper := fun i => R.upper i + w i
          lt := fun i => by linarith [R.lt i]
        }
    have hvol : ∀ k, TINT_DEF_00022_boxVol (shiftOpt (U k)) = TINT_DEF_00022_boxVol (U k) := fun k => by
      cases hU : U k with
      | none => rfl
      | some R =>
        dsimp only [shiftOpt, TINT_DEF_00022_boxVol, TINT_DEF_00008_Rect.vol]
        congr 1; refine Finset.prod_congr rfl fun i _ => by ring
    have hcov' : (fun x => x + w) '' A ⊆ ⋃ k, TINT_DEF_00022_boxSet (shiftOpt (U k)) := by
      rintro _ ⟨x, hxA, rfl⟩
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hxA)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      cases hU : U k with
      | none => rw [hU] at hxk; exact False.elim hxk
      | some R =>
        rw [hU] at hxk
        intro i
        have hi := hxk i
        show R.lower i + w i < x i + w i ∧ x i + w i < R.upper i + w i
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hser : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (shiftOpt (U k))) =
        TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) := by
      simp_rw [hvol]
    rw [← hser]
    exact nnInf_le ⟨fun k => shiftOpt (U k), hcov', rfl⟩
  refine le_antisymm (hshift v E) ?_
  have hback : (fun x => x + (-v)) '' ((fun x => x + v) '' E) = E := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
    · intro hx; exact ⟨x + v, ⟨x, hx, rfl⟩, by simp⟩
  conv_lhs => rw [← hback]
  exact hshift (-v) _

/-- `TINT-COR-00028`: Restricción boreliana `λ_n|_{ℬ(ℝⁿ)}` de la medida de Lebesgue. -/
noncomputable def TINT_COR_00028_lebesgueBorelMeasure (n : ℕ) :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop n)) where
  toFun E := TINT_DEF_00022_lebesgueMeasure n E
  empty := (TINT_DEF_00022_lebesgueMeasure n).empty
  iUnion_disjoint E hE hdisj :=
    (TINT_DEF_00022_lebesgueMeasure n).iUnion_disjoint E
      (fun k => TINT_THM_00025_borel_subset_lebesgue n (hE k)) hdisj

lemma lebesgueBorelMeasure_isRadon (n : ℕ) :
    TINT_DEF_00061_IsRadonMeasure (TINT_COR_00028_euclidTop n)
      (TINT_COR_00028_lebesgueBorelMeasure n) := by
  haveI : Nonempty (Fin n → ℝ) := ⟨fun _ => 0⟩
  have hauto := TINT_THM_00085_secondCountable_auto_radon (TINT_COR_00028_euclidTop n)
    (euclidTop_isLCH n) (euclidTop_isSecondCountable n)
    (TINT_COR_00028_lebesgueBorelMeasure n) ?_
  · exact hauto.2.1
  · intro K hKc
    obtain ⟨_, M, hM, hMb⟩ := (TINT_THM_00023_heine_borel K).mp hKc
    have hsub : K ⊆ TINT_DEF_00018_closedBox (fun _ => -M) (fun _ => M) := fun x hx i => by
      have := abs_le.mp (hMb x hx i); exact this
    have hle : (TINT_PRO_00027_lebesgueOuter n) K ≤
        (TINT_PRO_00027_lebesgueOuter n) (TINT_DEF_00018_closedBox (fun _ => -M) (fun _ => M)) :=
      (TINT_PRO_00027_lebesgueOuter n).mono hsub
    rw [TINT_THM_00025_box_vol.1 (fun _ => -M) (fun _ => M) (fun _ => by linarith)] at hle
    exact lt_of_le_of_lt hle (ofReal_lt_posInf _)

/-- `TINT-COR-00028`: Estructura de grupo topológico LCH de `(ℝⁿ, +)` en notación multiplicativa
`Multiplicative (Fin n → ℝ)`. -/
def TINT_COR_00028_euclidAddTopGroup (n : ℕ) :
    TINT_DEF_00063_TopGroup (Multiplicative (Fin n → ℝ)) where
  top := {
    IsOpen := fun U => TINT_DEF_00018_IsOpenN (Multiplicative.toAdd '' U)
    isOpen_empty := by simpa using isOpenN_empty n
    isOpen_univ := by
      have h : Multiplicative.toAdd '' (Set.univ : Set (Multiplicative (Fin n → ℝ))) = Set.univ := by
        ext x; exact ⟨fun _ => trivial, fun _ => ⟨Multiplicative.ofAdd x, trivial, rfl⟩⟩
      rw [h]; exact isOpenN_univ n
    isOpen_inter := fun {U V} hU hV => by
      have h : Multiplicative.toAdd '' (U ∩ V) =
          (Multiplicative.toAdd '' U) ∩ (Multiplicative.toAdd '' V) :=
        Set.image_inter Multiplicative.toAdd.injective
      rw [h]; exact isOpenN_inter hU hV
    isOpen_sUnion := fun {𝒰} h𝒰 => by
      rw [Set.image_sUnion]
      exact isOpenN_sUnion fun W hW => by
        obtain ⟨U, hU, rfl⟩ := hW; exact h𝒰 U hU
  }
  mul_continuous := by
    intro W hW p hp
    have hp' : Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2 ∈ Multiplicative.toAdd '' W :=
      ⟨p.1 * p.2, hp, toAdd_mul p.1 p.2⟩
    obtain ⟨r, hr, hsub⟩ := hW _ hp'
    let U : Set (Multiplicative (Fin n → ℝ)) :=
      Multiplicative.ofAdd '' TINT_DEF_00008_ballInf (Multiplicative.toAdd p.1) (r / 2)
    let V : Set (Multiplicative (Fin n → ℝ)) :=
      Multiplicative.ofAdd '' TINT_DEF_00008_ballInf (Multiplicative.toAdd p.2) (r / 2)
    have him : ∀ S : Set (Fin n → ℝ), Multiplicative.toAdd '' (Multiplicative.ofAdd '' S) = S :=
      fun S => by ext x; simp
    refine ⟨U, V, by dsimp only [U]; rw [him]; exact isOpenN_ballInf _ _,
      by dsimp only [V]; rw [him]; exact isOpenN_ballInf _ _,
      ⟨Multiplicative.toAdd p.1, fun i => by simpa using half_pos hr, rfl⟩,
      ⟨Multiplicative.toAdd p.2, fun i => by simpa using half_pos hr, rfl⟩, ?_⟩
    rintro ⟨q1, q2⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    have hmem : a + b ∈ Multiplicative.toAdd '' W := by
      apply hsub
      intro i
      have h1 := ha i
      have h2 := hb i
      have : (a + b) i - (Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2) i =
          (a i - Multiplicative.toAdd p.1 i) + (b i - Multiplicative.toAdd p.2 i) := by
        simp only [Pi.add_apply]; ring
      rw [this]
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    obtain ⟨w, hwW, hwa⟩ := hmem
    have hEq : Multiplicative.ofAdd a * Multiplicative.ofAdd b = w := by
      apply Multiplicative.toAdd.injective
      simpa [toAdd_mul] using hwa.symm
    show Multiplicative.ofAdd a * Multiplicative.ofAdd b ∈ W
    rwa [hEq]
  inv_continuous := by
    intro W hW x hx
    obtain ⟨w, hwW, hwx⟩ := hx
    have hinv : -x ∈ Multiplicative.toAdd '' W := by
      refine ⟨w⁻¹, hwW, ?_⟩
      simpa [toAdd_inv] using congrArg Neg.neg hwx
    obtain ⟨r, hr, hsub⟩ := hW (-x) hinv
    refine ⟨r, hr, fun y hy => ?_⟩
    have hy' : -y ∈ Multiplicative.toAdd '' W := by
      apply hsub
      intro i
      have := hy i
      have hEq : (-y) i - (-x) i = -(y i - x i) := by simp only [Pi.neg_apply]; ring
      rwa [hEq, abs_neg]
    obtain ⟨z, hzW, hzy⟩ := hy'
    refine ⟨z⁻¹, ?_, ?_⟩
    · change (z⁻¹)⁻¹ ∈ W; rwa [inv_inv]
    · have : Multiplicative.toAdd z⁻¹ = -Multiplicative.toAdd z := toAdd_inv z
      rw [this, hzy, neg_neg]

lemma euclidAddLCHGroup (n : ℕ) :
    TINT_DEF_00063_LCHGroup (TINT_COR_00028_euclidAddTopGroup n) := by
  have hof : TINT_DEF_00063_IsContinuousMap (TINT_COR_00028_euclidTop n)
      (TINT_COR_00028_euclidAddTopGroup n).top Multiplicative.ofAdd := by
    intro U hUo
    have hEq : Multiplicative.ofAdd ⁻¹' U = Multiplicative.toAdd '' U := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx => ⟨Multiplicative.ofAdd x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => by simpa [← hxy] using hy⟩
    rwa [hEq]
  have hto : TINT_DEF_00063_IsContinuousMap (TINT_COR_00028_euclidAddTopGroup n).top
      (TINT_COR_00028_euclidTop n) Multiplicative.toAdd := by
    intro U hUo
    have hEq : Multiplicative.toAdd '' (Multiplicative.toAdd ⁻¹' U) = U :=
      Set.image_preimage_eq U Multiplicative.toAdd.surjective
    change TINT_DEF_00018_IsOpenN _; rwa [hEq]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hne : Multiplicative.toAdd x ≠ Multiplicative.toAdd y := fun h => hxy (Multiplicative.toAdd.injective h)
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := (euclidTop_isLCH n).1 _ _ hne
    refine ⟨Multiplicative.toAdd ⁻¹' U, Multiplicative.toAdd ⁻¹' V, hto U hUo, hto V hVo, hxU, hyV, ?_⟩
    exact Set.disjoint_left.mpr fun z hzU hzV => Set.disjoint_left.mp hdisj hzU hzV
  · intro x
    obtain ⟨U, hxU, hUo, hKc⟩ := (euclidTop_isLCH n).2 (Multiplicative.toAdd x)
    let U' : Set (Multiplicative (Fin n → ℝ)) := Multiplicative.toAdd ⁻¹' U
    refine ⟨U', hxU, hto U hUo, ?_⟩
    have hcl_sub : TINT_DEF_00060_closure (TINT_COR_00028_euclidAddTopGroup n).top U' ⊆
        Multiplicative.ofAdd '' TINT_DEF_00060_closure (TINT_COR_00028_euclidTop n) U := by
      refine closure_minimal _ (fun z hz => ⟨Multiplicative.toAdd z, subset_closure _ _ hz, rfl⟩) ?_
      have hEq : (Multiplicative.ofAdd '' TINT_DEF_00060_closure (TINT_COR_00028_euclidTop n) U)ᶜ =
          Multiplicative.toAdd ⁻¹' (TINT_DEF_00060_closure (TINT_COR_00028_euclidTop n) U)ᶜ := by
        ext z; simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_preimage]
        constructor
        · intro h hc; exact h ⟨Multiplicative.toAdd z, hc, rfl⟩
        · rintro h ⟨a, ha, rfl⟩; exact h ha
      change (TINT_COR_00028_euclidAddTopGroup n).top.IsOpen _
      rw [hEq]
      exact hto _ (isClosed_closure (TINT_COR_00028_euclidTop n) U)
    exact (TINT_PRO_00070_compact_closed_and_extrema _).2.1
      (isCompact_image_of_continuous hof hKc) (isClosed_closure _ _) hcl_sub

/-- `TINT-COR-00028` (`DC`, §17.5.3): Caracterización de la medida de Lebesgue `λ_n` en `(ℝⁿ, +)`
como única medida de Radon invariante por traslaciones con `λ_n([0, 1]ⁿ) = 1`. -/
theorem TINT_COR_00028_lebesgue_haar_char (n : ℕ) :
    let T := TINT_COR_00028_euclidTop n
    let lamN := TINT_COR_00028_lebesgueBorelMeasure n
    let I01 : Set (Fin n → ℝ) := TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1)
    TINT_DEF_00061_IsRadonMeasure T lamN ∧
    (∀ v : Fin n → ℝ, ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets,
      lamN ((fun x => x + v) '' E) = lamN E) ∧
    lamN I01 = 1 ∧
    (∀ μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T),
      TINT_DEF_00061_IsRadonMeasure T μ →
      (∃ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, μ E ≠ 0) →
      (∀ v : Fin n → ℝ, ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets,
        μ ((fun x => x + v) '' E) = μ E) →
      ∃! c : ℝ, 0 < c ∧
        (∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, μ E = ofReal c * lamN E) ∧
        c = (μ I01).toReal) := by
  intro T lamN I01
  have hlamR : TINT_DEF_00061_IsRadonMeasure T lamN := lebesgueBorelMeasure_isRadon n
  have hlaminv : ∀ v : Fin n → ℝ, ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets,
      lamN ((fun x => x + v) '' E) = lamN E := fun v E _ => lebesgueOuterVal_translate v E
  have hI01_eq : lamN I01 = 1 := by
    change (TINT_PRO_00027_lebesgueOuter n) I01 = 1
    rw [TINT_THM_00025_box_vol.1 (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one)]
    simp; rfl
  have hI01_mem : I01 ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
    TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _)
  refine ⟨hlamR, hlaminv, hI01_eq, fun μ hμR hμne hμinv => ?_⟩
  -- Transportar `lamN` y `μ` al grupo multiplicativo `Multiplicative (Fin n → ℝ)`
  let TG := TINT_COR_00028_euclidAddTopGroup n
  have hLCH := euclidAddLCHGroup n
  have hof : TINT_DEF_00063_IsContinuousMap T TG.top Multiplicative.ofAdd := by
    intro U hUo
    have hEq : Multiplicative.ofAdd ⁻¹' U = Multiplicative.toAdd '' U := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx => ⟨Multiplicative.ofAdd x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => by simpa [← hxy] using hy⟩
    rwa [hEq]
  have hto : TINT_DEF_00063_IsContinuousMap TG.top T Multiplicative.toAdd := by
    intro U hUo
    have hEq : Multiplicative.toAdd '' (Multiplicative.toAdd ⁻¹' U) = U :=
      Set.image_preimage_eq U Multiplicative.toAdd.surjective
    change TINT_DEF_00018_IsOpenN _; rwa [hEq]
  let lamG := homeoPullbackMeasure Multiplicative.toAdd Multiplicative.ofAdd hof
    (fun _ => rfl) (fun _ => rfl) lamN
  let μG := homeoPullbackMeasure Multiplicative.toAdd Multiplicative.ofAdd hof
    (fun _ => rfl) (fun _ => rfl) μ
  have hto_left : ∀ (a : Multiplicative (Fin n → ℝ)) (E : Set (Multiplicative (Fin n → ℝ))),
      Multiplicative.toAdd '' TINT_DEF_00063_leftMulSet a E =
        (fun x => x + Multiplicative.toAdd a) '' (Multiplicative.toAdd '' E) := by
    intro a E; ext x; constructor
    · rintro ⟨_, ⟨y, hyE, rfl⟩, rfl⟩
      exact ⟨Multiplicative.toAdd y, ⟨y, hyE, rfl⟩, by rw [toAdd_mul, add_comm]⟩
    · rintro ⟨_, ⟨y, hyE, rfl⟩, rfl⟩
      exact ⟨a * y, ⟨y, hyE, rfl⟩, by rw [toAdd_mul, add_comm]⟩
  have hlamG_haar : TINT_DEF_00064_IsLeftHaarMeasure TG lamG := by
    refine ⟨homeoPullbackMeasure_isRadon _ _ hto hof (fun _ => rfl) (fun _ => rfl) lamN hlamR, ?_, ?_⟩
    · refine ⟨Multiplicative.ofAdd '' I01,
        image_mem_borelSigmaTop_homeo _ _ hto (fun _ => rfl) (fun _ => rfl) hI01_mem, ?_⟩
      change lamN (Multiplicative.toAdd '' (Multiplicative.ofAdd '' I01)) ≠ 0
      have him : Multiplicative.toAdd '' (Multiplicative.ofAdd '' I01) = I01 := by ext x; simp
      rw [him, hI01_eq]; intro h0; have := finite.inj h0; norm_num at this
    · intro a E hE
      change lamN (Multiplicative.toAdd '' TINT_DEF_00063_leftMulSet a E) = lamN (Multiplicative.toAdd '' E)
      rw [hto_left]
      exact hlaminv (Multiplicative.toAdd a) _ (image_mem_borelSigmaTop_homeo _ _ hof (fun _ => rfl) (fun _ => rfl) hE)
  have hμG_haar : TINT_DEF_00064_IsLeftHaarMeasure TG μG := by
    refine ⟨homeoPullbackMeasure_isRadon _ _ hto hof (fun _ => rfl) (fun _ => rfl) μ hμR, ?_, ?_⟩
    · obtain ⟨E, hEm, hEne⟩ := hμne
      refine ⟨Multiplicative.ofAdd '' E,
        image_mem_borelSigmaTop_homeo _ _ hto (fun _ => rfl) (fun _ => rfl) hEm, ?_⟩
      change μ (Multiplicative.toAdd '' (Multiplicative.ofAdd '' E)) ≠ 0
      have him : Multiplicative.toAdd '' (Multiplicative.ofAdd '' E) = E := by ext x; simp
      rwa [him]
    · intro a E hE
      change μ (Multiplicative.toAdd '' TINT_DEF_00063_leftMulSet a E) = μ (Multiplicative.toAdd '' E)
      rw [hto_left]
      exact hμinv (Multiplicative.toAdd a) _ (image_mem_borelSigmaTop_homeo _ _ hof (fun _ => rfl) (fun _ => rfl) hE)
  obtain ⟨c, ⟨hc, hEqG⟩, huniqG⟩ := (TINT_THM_00092_haar_uniqueness TG hLCH).1 lamG μG hlamG_haar hμG_haar
  have hEq : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, μ E = ofReal c * lamN E := by
    intro E hE
    have hEG := image_mem_borelSigmaTop_homeo _ _ hto (fun _ => rfl) (fun _ => rfl) hE
    have h1 := hEqG (Multiplicative.ofAdd '' E) hEG
    have him : Multiplicative.toAdd '' (Multiplicative.ofAdd '' E) = E := by ext x; simp
    change μ (Multiplicative.toAdd '' (Multiplicative.ofAdd '' E)) =
      ofReal c * lamN (Multiplicative.toAdd '' (Multiplicative.ofAdd '' E)) at h1
    rwa [him] at h1
  have hc_eq : c = (μ I01).toReal := by
    rw [hEq I01 hI01_mem, hI01_eq, mul_one, toReal_ofReal_of_nonneg (le_of_lt hc)]
  refine ⟨c, ⟨hc, hEq, hc_eq⟩, fun c' ⟨hc', hEq', _⟩ => ?_⟩
  refine huniqG c' ⟨hc', fun E hE => ?_⟩
  exact hEq' (Multiplicative.toAdd '' E)
    (image_mem_borelSigmaTop_homeo _ _ hof (fun _ => rfl) (fun _ => rfl) hE)

/-! ### `TINT-THM-00093` (§17.6.1, `DC`): Función modular `Δ_G` y fórmula de inversión -/

/-- Medida trasladada a la derecha `μ_a(E) := μ(E · a)`. -/
noncomputable def rightShiftMeasure {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (a : G)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top)) :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top) :=
  homeoPullbackMeasure (fun x => x * a) (fun x => x * a⁻¹)
    ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a⁻¹).2.1
    (fun x => by group) (fun x => by group) μ

lemma rightShiftMeasure_isLeftHaar {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
    (hμ : TINT_DEF_00064_IsLeftHaarMeasure TG μ) (a : G) :
    TINT_DEF_00064_IsLeftHaarMeasure TG (rightShiftMeasure TG a μ) := by
  refine ⟨homeoPullbackMeasure_isRadon _ _
    ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a).2.1
    ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a⁻¹).2.1
    (fun x => by group) (fun x => by group) μ hμ.1, ?_, ?_⟩
  · obtain ⟨E, hEm, hEne⟩ := hμ.2.1
    refine ⟨(fun x => x * a⁻¹) '' E,
      image_mem_borelSigmaTop_homeo _ _
        ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a).2.1
        (fun x => by group) (fun x => by group) hEm, ?_⟩
    change μ ((fun x => x * a) '' ((fun x => x * a⁻¹) '' E)) ≠ 0
    have him : (fun x => x * a) '' ((fun x => x * a⁻¹) '' E) = E := by
      ext x; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
      · intro hx; exact ⟨x * a⁻¹, ⟨x, hx, rfl⟩, by group⟩
    rwa [him]
  · intro b E hEm
    change μ ((fun x => x * a) '' TINT_DEF_00063_leftMulSet b E) = μ ((fun x => x * a) '' E)
    have hEq : (fun x => x * a) '' TINT_DEF_00063_leftMulSet b E =
        TINT_DEF_00063_leftMulSet b ((fun x => x * a) '' E) := by
      ext z; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x * a, ⟨x, hx, rfl⟩, by group⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨b * x, ⟨x, hx, rfl⟩, by group⟩
    rw [hEq]
    exact hμ.2.2 b _ (image_mem_borelSigmaTop_homeo _ _
      ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a⁻¹).2.1
      (fun x => by group) (fun x => by group) hEm)

/-- `TINT-THM-00093`: Función modular `Δ_G : G → ℝ` definida por `μ(E · a) = Δ_G(a) μ(E)`. -/
noncomputable def TINT_THM_00093_modularFunc {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
    (hμ : TINT_DEF_00064_IsLeftHaarMeasure TG μ) (a : G) : ℝ :=
  ((TINT_THM_00092_haar_uniqueness TG hLCH).1 μ (rightShiftMeasure TG a μ) hμ
    (rightShiftMeasure_isLeftHaar TG μ hμ a)).choose

/-- `TINT-THM-00093`: Medida reflejada `μ̃(E) := μ(E⁻¹)` asociada a una medida de Haar izquierda `μ`. -/
noncomputable def TINT_THM_00093_reflectedMeasure {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top)) :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top) :=
  homeoPullbackMeasure (fun x : G => x⁻¹) (fun x : G => x⁻¹)
    TG.inv_continuous inv_inv inv_inv μ

/-- `TINT-THM-00093` (`DC`, §17.6.1): Propiedades completas de la función modular `Δ_G`,
fórmula de traslación derecha en `C_c(G)` y `ℒ¹(μ)`, medida reflejada `μ̃` y fórmula de inversión. -/
theorem TINT_THM_00093_modular_props_and_inversion {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
    (hμ : TINT_DEF_00064_IsLeftHaarMeasure TG μ) :
    let Δ := TINT_THM_00093_modularFunc TG hLCH μ hμ
    let μt := TINT_THM_00093_reflectedMeasure TG μ
    -- (1) Positividad, identidad definitoria e independencia de la medida de Haar izquierda
    ((∀ a : G, 0 < Δ a) ∧
     (∀ a : G, ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets,
       μ (TINT_DEF_00063_rightMulSet E a) = ofReal (Δ a) * μ E) ∧
     (∀ (ν : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
       (hν : TINT_DEF_00064_IsLeftHaarMeasure TG ν) (a : G),
       TINT_THM_00093_modularFunc TG hLCH ν hν a = Δ a)) ∧
    -- (2) Homomorfismo continuo `(G, ·) → ((0, +∞), ·)`
    (Δ 1 = 1 ∧ (∀ a b : G, Δ (a * b) = Δ a * Δ b) ∧ (∀ a : G, Δ a⁻¹ = (Δ a)⁻¹) ∧
     TINT_DEF_00060_IsContinuousReal TG.top Δ) ∧
    -- (3) Traslación derecha en `C_c(G)` y en todo `ℒ¹(μ)`
    ((∀ a : G, ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
       l1IntegralR μ (TINT_DEF_00063_rightTranslate a f) = (Δ a)⁻¹ * l1IntegralR μ f) ∧
     (∀ a : G, ∀ g : G → TINT_DEF_00015_NNExtReal,
       TINT_DEF_00026_nnIntegral μ (fun x => g (x * a)) =
         ofReal (Δ a)⁻¹ * TINT_DEF_00026_nnIntegral μ g) ∧
     (∀ a : G, ∀ f : G → ℝ, L1IntegrableR μ f →
       L1IntegrableR μ (TINT_DEF_00063_rightTranslate a f) ∧
       l1IntegralR μ (TINT_DEF_00063_rightTranslate a f) = (Δ a)⁻¹ * l1IntegralR μ f)) ∧
    -- (4) Medida reflejada `μ̃` es de Haar derecha y fórmula de inversión en `C_c(G)`
    (TINT_DEF_00064_IsRightHaarMeasure TG μt ∧
     (∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
       l1IntegralR μt f = l1IntegralR μ (TINT_DEF_00063_reflectFun f)) ∧
     (∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
       l1IntegralR μ (TINT_DEF_00063_reflectFun f) = l1IntegralR μ (fun x => f x * Δ x⁻¹))) := by
  classical
  intro Δ μt
  have hspec : ∀ a : G, 0 < Δ a ∧
      ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets,
        μ (TINT_DEF_00063_rightMulSet E a) = ofReal (Δ a) * μ E := fun a => by
    have hs := ((TINT_THM_00092_haar_uniqueness TG hLCH).1 μ (rightShiftMeasure TG a μ) hμ
      (rightShiftMeasure_isLeftHaar TG μ hμ a)).choose_spec.1
    exact ⟨hs.1, fun E hE => hs.2 E hE⟩
  have hΔpos : ∀ a : G, 0 < Δ a := fun a => (hspec a).1
  have hΔdef : ∀ a : G, ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets,
      μ (TINT_DEF_00063_rightMulSet E a) = ofReal (Δ a) * μ E := fun a => (hspec a).2
  have huniq : ∀ (a : G) (c : ℝ), 0 < c →
      (∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets,
        μ (TINT_DEF_00063_rightMulSet E a) = ofReal c * μ E) → c = Δ a := by
    intro a c hc hEq
    exact ((TINT_THM_00092_haar_uniqueness TG hLCH).1 μ (rightShiftMeasure TG a μ) hμ
      (rightShiftMeasure_isLeftHaar TG μ hμ a)).choose_spec.2 c ⟨hc, hEq⟩
  -- Independencia respecto de `ν`
  have hindep : ∀ (ν : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
      (hν : TINT_DEF_00064_IsLeftHaarMeasure TG ν) (a : G),
      TINT_THM_00093_modularFunc TG hLCH ν hν a = Δ a := by
    intro ν hν a
    obtain ⟨c, ⟨hc, hνEq⟩, _⟩ := (TINT_THM_00092_haar_uniqueness TG hLCH).1 μ ν hμ hν
    have hνspec := ((TINT_THM_00092_haar_uniqueness TG hLCH).1 ν (rightShiftMeasure TG a ν) hν
      (rightShiftMeasure_isLeftHaar TG ν hν a)).choose_spec.2
    refine (hνspec (Δ a) ⟨hΔpos a, fun E hE => ?_⟩).symm
    change ν (TINT_DEF_00063_rightMulSet E a) = ofReal (Δ a) * ν E
    have hEa : TINT_DEF_00063_rightMulSet E a ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
      image_mem_borelSigmaTop_homeo _ _
        ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a⁻¹).2.1
        (fun x => by group) (fun x => by group) hE
    rw [hνEq _ hEa, hνEq _ hE, hΔdef a E hE]
    rw [← mul_assoc, mul_comm (ofReal c) (ofReal (Δ a)), mul_assoc]
  -- Propiedades algebraicas de `Δ`
  have hΔ1 : Δ 1 = 1 := by
    symm; refine huniq 1 1 zero_lt_one fun E _ => ?_
    have hEq : TINT_DEF_00063_rightMulSet E 1 = E := by ext x; simp [TINT_DEF_00063_rightMulSet]
    rw [hEq, ofReal_of_nonneg zero_le_one]
    change μ E = (1 : TINT_DEF_00015_NNExtReal) * μ E
    exact (one_mul _).symm
  have hΔmul : ∀ a b : G, Δ (a * b) = Δ a * Δ b := by
    intro a b
    symm; refine huniq (a * b) (Δ a * Δ b) (mul_pos (hΔpos a) (hΔpos b)) fun E hE => ?_
    have hEq : TINT_DEF_00063_rightMulSet E (a * b) =
        TINT_DEF_00063_rightMulSet (TINT_DEF_00063_rightMulSet E a) b := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x * a, ⟨x, hx, rfl⟩, mul_assoc x a b⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (mul_assoc x a b).symm⟩
    have hEa : TINT_DEF_00063_rightMulSet E a ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
      image_mem_borelSigmaTop_homeo _ _
        ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a⁻¹).2.1
        (fun x => by group) (fun x => by group) hE
    rw [hEq, hΔdef b _ hEa, hΔdef a E hE, ← mul_assoc]
    rw [ofReal_of_nonneg (le_of_lt (hΔpos b)), ofReal_of_nonneg (le_of_lt (hΔpos a)),
      ofReal_of_nonneg (le_of_lt (mul_pos (hΔpos a) (hΔpos b))), finite_mul_finite]
    congr 1; exact ext_finite (mul_comm (Δ b) (Δ a))
  have hΔinv : ∀ a : G, Δ a⁻¹ = (Δ a)⁻¹ := by
    intro a
    have h := hΔmul a a⁻¹
    rw [mul_inv_cancel, hΔ1] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  -- Parte (3): fórmula de traslación derecha para `nnIntegral`, `ℒ¹(μ)` y `C_c(G)`
  have hnn_right : ∀ a : G, ∀ g : G → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00026_nnIntegral μ (fun x => g (x * a)) =
        ofReal (Δ a)⁻¹ * TINT_DEF_00026_nnIntegral μ g := by
    intro a g
    have hpb := nnIntegral_homeoPullbackMeasure (fun x : G => x * a⁻¹) (fun x : G => x * a)
      ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a⁻¹).2.1
      ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a).2.1
      (fun x => by group) (fun x => by group) μ g
    have hEq_m : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets,
        (homeoPullbackMeasure (fun x : G => x * a⁻¹) (fun x : G => x * a)
          ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a).2.1
          (fun x => by group) (fun x => by group) μ) E =
        (scaleMeasure (Δ a)⁻¹ (inv_pos.mpr (hΔpos a)) μ) E := by
      intro E hE
      change μ (TINT_DEF_00063_rightMulSet E a⁻¹) = ofReal (Δ a)⁻¹ * μ E
      rw [hΔdef a⁻¹ E hE, hΔinv a]
    have hnn_congr : TINT_DEF_00026_nnIntegral
        (homeoPullbackMeasure (fun x : G => x * a⁻¹) (fun x : G => x * a)
          ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a).2.1
          (fun x => by group) (fun x => by group) μ) g =
        TINT_DEF_00026_nnIntegral (scaleMeasure (Δ a)⁻¹ (inv_pos.mpr (hΔpos a)) μ) g := by
      unfold TINT_DEF_00026_nnIntegral
      congr 1; ext t; constructor
      · rintro ⟨s, hle, rfl⟩
        refine ⟨s, hle, Finset.sum_congr rfl fun r _ => by rw [hEq_m _ (s.fiber_measurable r)]⟩
      · rintro ⟨s, hle, rfl⟩
        refine ⟨s, hle, Finset.sum_congr rfl fun r _ => by rw [hEq_m _ (s.fiber_measurable r)]⟩
    rw [← hpb, hnn_congr, nnIntegral_scaleMeasure]
  have hl1_right : ∀ a : G, ∀ f : G → ℝ, L1IntegrableR μ f →
      L1IntegrableR μ (TINT_DEF_00063_rightTranslate a f) ∧
      l1IntegralR μ (TINT_DEF_00063_rightTranslate a f) = (Δ a)⁻¹ * l1IntegralR μ f := by
    intro a f hf
    have hmeas : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00061_borelSigmaTop TG.top)
        (ofRealFun (TINT_DEF_00063_rightTranslate a f)) := by
      intro c
      have hpre : { x : G | ofRealFun (TINT_DEF_00063_rightTranslate a f) x >
          TINT_DEF_00015_ExtReal.finite c } =
          (fun x : G => x * a⁻¹) '' { y : G | ofRealFun f y > TINT_DEF_00015_ExtReal.finite c } := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_image]
        exact ⟨fun hx => ⟨x * a, hx, by group⟩, fun ⟨y, hy, hEq⟩ => by
          have : y = x * a := by
            have := congrArg (· * a) hEq; simpa [mul_assoc] using this
          change ofRealFun f (x * a) > TINT_DEF_00015_ExtReal.finite c
          rwa [← this]⟩
      rw [hpre]
      exact image_mem_borelSigmaTop_homeo _ _
        ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a).2.1
        (fun x => by group) (fun x => by group) (hf.1 c)
    have hpos_int : TINT_DEF_00026_nnIntegral μ
        (fun x => extPosPart (ofRealFun (TINT_DEF_00063_rightTranslate a f) x)) =
        ofReal (Δ a)⁻¹ * TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (ofRealFun f x)) :=
      hnn_right a (fun x => extPosPart (ofRealFun f x))
    have hneg_int : TINT_DEF_00026_nnIntegral μ
        (fun x => extNegPart (ofRealFun (TINT_DEF_00063_rightTranslate a f) x)) =
        ofReal (Δ a)⁻¹ * TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (ofRealFun f x)) :=
      hnn_right a (fun x => extNegPart (ofRealFun f x))
    have hcfin : ofReal (Δ a)⁻¹ < posInf := ofReal_lt_posInf _
    refine ⟨⟨hmeas, hpos_int ▸ mul_lt_posInf hcfin hf.2.1, hneg_int ▸ mul_lt_posInf hcfin hf.2.2⟩, ?_⟩
    unfold l1IntegralR TINT_DEF_00028_l1Integral
    rw [hpos_int, hneg_int, toReal_mul hcfin hf.2.1, toReal_mul hcfin hf.2.2,
      toReal_ofReal_of_nonneg (le_of_lt (inv_pos.mpr (hΔpos a)))]
    ring
  have hcc_right : ∀ a : G, ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
      l1IntegralR μ (TINT_DEF_00063_rightTranslate a f) = (Δ a)⁻¹ * l1IntegralR μ f :=
    fun a f hf => (hl1_right a f (cc_l1IntegrableR_of_radon TG.top hLCH μ hμ.1 hf)).2
  -- Continuidad de `Δ` vía `Δ(a) = (∫ g dμ)⁻¹ * ∫ R_{a⁻¹} g dμ`
  have hΔcont : TINT_DEF_00060_IsContinuousReal TG.top Δ := by
    obtain ⟨g, hgprec, _⟩ := TINT_LEM_00023_lch_urysohn TG.top hLCH
      (isCompact_singleton TG.top 1) TG.top.isOpen_univ (Set.subset_univ _)
    have hg : TINT_DEF_00060_IsCc TG.top g := hgprec.1
    have hμg_pos : 0 < l1IntegralR μ g :=
      (TINT_PRO_00077_haar_positivity_and_compact_iff TG hLCH μ hμ).2.1 g hg
        (fun x => (hgprec.2.1 x).1) ⟨1, by rw [hgprec.2.2 1 rfl]; exact zero_lt_one⟩
    have hEq : Δ = fun a => (l1IntegralR μ g)⁻¹ * l1IntegralR μ (TINT_DEF_00063_rightTranslate a⁻¹ g) := by
      funext a
      rw [hcc_right a⁻¹ g hg, hΔinv a, inv_inv]
      field_simp [ne_of_gt hμg_pos]
    rw [hEq]
    exact isContinuousReal_smul TG.top
      (isContinuousReal_comp_map (isContinuousReal_rightTranslate_integral TG hLCH μ hμ.1 hg)
        TG.inv_continuous) _
  -- Parte (4): medida reflejada `μ̃` es de Haar derecha y fórmula de inversión
  have him_inv : ∀ E : Set G, (fun x : G => x⁻¹) '' E = TINT_DEF_00063_setInv E := fun E => by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_setInv] using hy
    · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
  have hμt_right : TINT_DEF_00064_IsRightHaarMeasure TG μt := by
    refine ⟨homeoPullbackMeasure_isRadon _ _ TG.inv_continuous TG.inv_continuous inv_inv inv_inv μ hμ.1, ?_, ?_⟩
    · obtain ⟨E, hEm, hEne⟩ := hμ.2.1
      refine ⟨TINT_DEF_00063_setInv E, by
        rw [← him_inv]; exact image_mem_borelSigmaTop_homeo _ _ TG.inv_continuous inv_inv inv_inv hEm, ?_⟩
      change μ ((fun x : G => x⁻¹) '' TINT_DEF_00063_setInv E) ≠ 0
      rw [him_inv]
      have h2 : TINT_DEF_00063_setInv (TINT_DEF_00063_setInv E) = E := by ext x; simp [TINT_DEF_00063_setInv]
      rwa [h2]
    · intro a E hEm
      change μ ((fun x : G => x⁻¹) '' TINT_DEF_00063_rightMulSet E a) = μ ((fun x : G => x⁻¹) '' E)
      rw [him_inv, him_inv]
      have hEq : TINT_DEF_00063_setInv (TINT_DEF_00063_rightMulSet E a) =
          TINT_DEF_00063_leftMulSet a⁻¹ (TINT_DEF_00063_setInv E) := by
        ext z; constructor
        · rintro ⟨x, hx, hxa⟩
          refine ⟨x⁻¹, by simpa [TINT_DEF_00063_setInv] using hx, ?_⟩
          have := congrArg (·⁻¹) hxa; simpa [mul_inv_rev] using this
        · rintro ⟨y, hy, rfl⟩; exact ⟨y⁻¹, hy, by simp [mul_inv_rev]⟩
      rw [hEq]
      have hEm' : TINT_DEF_00063_setInv E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets := by
        rw [← him_inv]; exact image_mem_borelSigmaTop_homeo _ _ TG.inv_continuous inv_inv inv_inv hEm
      exact hμ.2.2 a⁻¹ _ hEm'
  have hμt_int : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
      l1IntegralR μt f = l1IntegralR μ (TINT_DEF_00063_reflectFun f) := by
    intro f _
    have hp := nnIntegral_homeoPullbackMeasure (fun x : G => x⁻¹) (fun x : G => x⁻¹)
      TG.inv_continuous TG.inv_continuous inv_inv inv_inv μ (fun x => extPosPart (ofRealFun f x))
    have hn := nnIntegral_homeoPullbackMeasure (fun x : G => x⁻¹) (fun x : G => x⁻¹)
      TG.inv_continuous TG.inv_continuous inv_inv inv_inv μ (fun x => extNegPart (ofRealFun f x))
    unfold l1IntegralR TINT_DEF_00028_l1Integral
    dsimp only [μt, TINT_THM_00093_reflectedMeasure]
    rw [hp, hn]; rfl
  -- Fórmula de inversión: `Λ(f) := ∫ f(x) Δ(x⁻¹) dμ(x)` define una medida de Haar derecha `ρ = c μ̃`, con `c = 1`
  have hinv_formula : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
      l1IntegralR μ (TINT_DEF_00063_reflectFun f) = l1IntegralR μ (fun x => f x * Δ x⁻¹) := by
    let Λ : (G → ℝ) → ℝ := fun f => l1IntegralR μ (fun x => f x * Δ x⁻¹)
    have hΔinv_cont : TINT_DEF_00060_IsContinuousReal TG.top (fun x => Δ x⁻¹) :=
      isContinuousReal_comp_map hΔcont TG.inv_continuous
    have hΛ_pos : TINT_THM_00086_IsPositiveCcFunctional TG.top Λ := by
      refine ⟨fun f₁ f₂ hf₁ hf₂ α β => ?_, fun f _ hfnn => ?_⟩
      · have hEq : (fun x => (α * f₁ x + β * f₂ x) * Δ x⁻¹) =
            fun x => α * (f₁ x * Δ x⁻¹) + β * (f₂ x * Δ x⁻¹) := funext fun x => by ring
        dsimp only [Λ]; rw [hEq]
        exact l1IntegralR_linear_cc TG.top hLCH μ hμ.1
          (cc_mul_cont_mod TG.top hf₁ hΔinv_cont) (cc_mul_cont_mod TG.top hf₂ hΔinv_cont) α β
      · dsimp only [Λ]
        rw [l1IntegralR_of_nonneg μ (fun x => mul_nonneg (hfnn x) (le_of_lt (hΔpos x⁻¹)))]
        exact TINT_DEF_00015_NNExtReal.toReal_nonneg _
    let ρ := TINT_THM_00086_rmkBorelMeasure TG.top hLCH Λ hΛ_pos
    have hrmkρ := TINT_THM_00086_rmk_positive_representation TG.top hLCH Λ hΛ_pos
    have hρR : TINT_DEF_00061_IsRadonMeasure TG.top ρ := hrmkρ.2.1
    have hρrep : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f → L1IntegrableR ρ f ∧ l1IntegralR ρ f = Λ f :=
      hrmkρ.2.2.1
    have hρ_right : TINT_DEF_00064_IsRightHaarMeasure TG ρ := by
      refine ⟨hρR, ?_, ?_⟩
      · obtain ⟨g, hgprec, _⟩ := TINT_LEM_00023_lch_urysohn TG.top hLCH
          (isCompact_singleton TG.top 1) TG.top.isOpen_univ (Set.subset_univ _)
        have hΛg_pos : 0 < Λ g :=
          (TINT_PRO_00077_haar_positivity_and_compact_iff TG hLCH μ hμ).2.1
            (fun x => g x * Δ x⁻¹) (cc_mul_cont_mod TG.top hgprec.1 hΔinv_cont)
            (fun x => mul_nonneg (hgprec.2.1 x).1 (le_of_lt (hΔpos x⁻¹)))
            ⟨1, by rw [hgprec.2.2 1 rfl, one_mul]; exact hΔpos _⟩
        refine ⟨TINT_DEF_00060_supp TG.top g, isCompact_mem_borelSigmaTop TG.top hLCH.1 hgprec.1.2, ?_⟩
        intro h0
        have hle := l1IntegralR_abs_le_compact_bound TG.top hLCH ρ hρR hgprec.1 hgprec.1.2
          zero_le_one (fun x hx => by by_contra hne; exact hx (subset_closure TG.top _ hne))
          (fun x _ => by rw [abs_of_nonneg (hgprec.2.1 x).1]; exact (hgprec.2.1 x).2)
        have h0real : (0 : TINT_DEF_00015_NNExtReal).toReal = 0 := rfl
        rw [h0, h0real, mul_zero, (hρrep g hgprec.1).2] at hle
        linarith [abs_of_pos hΛg_pos]
      · rw [(TINT_PRO_00077_haar_equiv_integral TG hLCH ρ hρR).2]
        intro a f hf
        have hRf := ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 f a hf).2.1.1
        rw [(hρrep _ hRf).2, (hρrep f hf).2]
        dsimp only [Λ]
        have h1 : (fun x => TINT_DEF_00063_rightTranslate a f x * Δ x⁻¹) =
            TINT_DEF_00063_rightTranslate a (fun x => f x * Δ (a * x⁻¹)) := by
          funext x; dsimp only [TINT_DEF_00063_rightTranslate]
          rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
        have h2 : (fun x => f x * Δ (a * x⁻¹)) = fun x => Δ a * (f x * Δ x⁻¹) := by
          funext x; rw [hΔmul a x⁻¹]; ring
        have hcc2 : TINT_DEF_00060_IsCc TG.top (fun x => f x * Δ (a * x⁻¹)) := by
          rw [h2]; exact cc_smul_mod TG.top (cc_mul_cont_mod TG.top hf hΔinv_cont) (Δ a)
        rw [h1, hcc_right a _ hcc2, h2,
          l1IntegralR_smul_cc TG.top hLCH μ hμ.1 (cc_mul_cont_mod TG.top hf hΔinv_cont) (Δ a)]
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hΔpos a)), one_mul]
    obtain ⟨c, ⟨hc, hρEq⟩, _⟩ := (TINT_THM_00092_haar_uniqueness TG hLCH).2 μt ρ hμt_right hρ_right
    have hΛ_eq_c : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
        Λ f = c * l1IntegralR μ (TINT_DEF_00063_reflectFun f) := by
      intro f hf
      rw [← (hρrep f hf).2, l1IntegralR_congr_measure (ν := scaleMeasure c hc μt) hρEq f,
        (l1IntegralR_scaleMeasure c hc μt (cc_l1IntegrableR_of_radon TG.top hLCH μt hμt_right.1 hf)).2,
        hμt_int f hf]
    -- Probar `c = 1` tomando `h` simétrica soportada en entorno de `1` donde `|Δ(x⁻¹) - 1| < ε`
    have hc1 : c = 1 := by
      have habs : |c - 1| = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
        obtain ⟨U, hUo, h1U, hU⟩ := (isContinuousReal_iff_nhds TG.top (fun x => Δ x⁻¹)).mp hΔinv_cont 1 ε hε
        let V : Set G := U ∩ TINT_DEF_00063_setInv U
        have hVo : TG.top.IsOpen V := TG.top.isOpen_inter hUo (TG.inv_continuous U hUo)
        have h1V : (1 : G) ∈ V := ⟨h1U, by simpa [TINT_DEF_00063_setInv] using h1U⟩
        obtain ⟨f₀, hf₀prec, hf₀open⟩ := TINT_LEM_00023_lch_urysohn TG.top hLCH
          (isCompact_singleton TG.top 1) hVo (Set.singleton_subset_iff.mpr h1V)
        let hsym : G → ℝ := fun x => f₀ x + TINT_DEF_00063_reflectFun f₀ x
        have hsym_cc : TINT_DEF_00060_IsCc TG.top hsym :=
          cc_add_mod TG.top hf₀prec.1
            (((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 f₀ 1 hf₀prec.1).2.2.1)
        have hsym_refl : TINT_DEF_00063_reflectFun hsym = hsym := by
          funext x; dsimp only [hsym, TINT_DEF_00063_reflectFun]; rw [inv_inv, add_comm]
        have hsym_nn : ∀ x, 0 ≤ hsym x := fun x => add_nonneg (hf₀prec.2.1 x).1 (hf₀prec.2.1 x⁻¹).1
        have hsym_int_pos : 0 < l1IntegralR μ hsym :=
          (TINT_PRO_00077_haar_positivity_and_compact_iff TG hLCH μ hμ).2.1 hsym hsym_cc hsym_nn
            ⟨1, by dsimp only [hsym, TINT_DEF_00063_reflectFun]; rw [inv_one, hf₀prec.2.2 1 rfl]; norm_num⟩
        have hsym_supp : ∀ x, x ∉ V → hsym x = 0 := fun x hxV => by
          have h1 : f₀ x = 0 := by
            by_contra hne; exact hxV (hf₀open.2.2 (subset_closure TG.top _ hne))
          have h2 : f₀ x⁻¹ = 0 := by
            by_contra hne
            have hxinvV : x⁻¹ ∈ V := hf₀open.2.2 (subset_closure TG.top _ hne)
            have hxV' : x ∈ V := ⟨by simpa [TINT_DEF_00063_setInv] using hxinvV.2,
              by simpa [TINT_DEF_00063_setInv] using hxinvV.1⟩
            exact hxV hxV'
          dsimp only [hsym, TINT_DEF_00063_reflectFun]; rw [h1, h2, add_zero]
        have hdiff : (c - 1) * l1IntegralR μ hsym = l1IntegralR μ (fun x => hsym x * (Δ x⁻¹ - 1)) := by
          have h1 := hΛ_eq_c hsym hsym_cc
          rw [hsym_refl] at h1
          have hsub : (fun x => hsym x * (Δ x⁻¹ - 1)) = fun x => hsym x * Δ x⁻¹ - hsym x :=
            funext fun x => by ring
          rw [hsub, l1IntegralR_sub_cc TG.top hLCH μ hμ.1 (cc_mul_cont_mod TG.top hsym_cc hΔinv_cont) hsym_cc]
          change (c - 1) * l1IntegralR μ hsym = Λ hsym - l1IntegralR μ hsym
          rw [h1]; ring
        have hpt : ∀ x, |hsym x * (Δ x⁻¹ - 1)| ≤ ε * hsym x := fun x => by
          by_cases hxV : x ∈ V
          · have hlt := hU x hxV.1
            rw [inv_one, hΔ1] at hlt
            rw [abs_mul, abs_of_nonneg (hsym_nn x), mul_comm]
            exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (hsym_nn x)
          · rw [hsym_supp x hxV, zero_mul, abs_zero, mul_zero]
        have hbd : |(c - 1) * l1IntegralR μ hsym| ≤ ε * l1IntegralR μ hsym := by
          rw [hdiff]
          have hcc_prod : TINT_DEF_00060_IsCc TG.top (fun x => hsym x * (Δ x⁻¹ - 1)) :=
            cc_mul_cont_mod TG.top hsym_cc
              (isContinuousReal_sub TG.top hΔinv_cont (isContinuousReal_const TG.top 1))
          calc |l1IntegralR μ (fun x => hsym x * (Δ x⁻¹ - 1))|
              ≤ l1IntegralR μ (fun x => |hsym x * (Δ x⁻¹ - 1)|) :=
                l1IntegralR_abs_le_l1IntegralR_abs TG.top hLCH μ hμ.1 hcc_prod
            _ ≤ l1IntegralR μ (fun x => ε * hsym x) :=
                l1IntegralR_mono_cc TG.top hLCH μ hμ.1 (cc_abs_mod TG.top hcc_prod)
                  (cc_smul_mod TG.top hsym_cc ε) hpt
            _ = ε * l1IntegralR μ hsym := l1IntegralR_smul_cc TG.top hLCH μ hμ.1 hsym_cc ε
        rw [abs_mul, abs_of_pos hsym_int_pos] at hbd
        have hle_eps : |c - 1| ≤ ε := le_of_mul_le_mul_right hbd hsym_int_pos
        linarith
      linarith [abs_eq_zero.mp habs]
    intro f hf
    have h := hΛ_eq_c f hf
    rw [hc1, one_mul] at h
    exact h.symm
  exact ⟨⟨hΔpos, hΔdef, hindep⟩, ⟨hΔ1, hΔmul, hΔinv, hΔcont⟩, ⟨hcc_right, hnn_right, hl1_right⟩,
    ⟨hμt_right, hμt_int, hinv_formula⟩⟩

/-! ### `TINT-PRO-00078` (§17.6.2, `DC`): Grupos unimodulares y criterios clásicos -/

/-- `TINT-PRO-00078`: Un grupo LCH con medida de Haar izquierda `μ` es unimodular si `Δ_G ≡ 1`. -/
def TINT_PRO_00078_IsUnimodular {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
    (hμ : TINT_DEF_00064_IsLeftHaarMeasure TG μ) : Prop :=
  ∀ a : G, TINT_THM_00093_modularFunc TG hLCH μ hμ a = 1

/-- Topología discreta sobre un tipo arbitrario `G`. -/
def TINT_PRO_00078_discreteTop (G : Type*) : TINT_DEF_00060_TopSpace G where
  IsOpen _ := True
  isOpen_empty := trivial
  isOpen_univ := trivial
  isOpen_inter _ _ := trivial
  isOpen_sUnion _ _ := trivial

/-- Grupo topológico discreto asociado a `[Group G]`. -/
def TINT_PRO_00078_discreteTopGroup (G : Type*) [Group G] :
    TINT_DEF_00063_TopGroup G where
  top := TINT_PRO_00078_discreteTop G
  mul_continuous := fun W _ p hp =>
    ⟨{p.1}, {p.2}, trivial, trivial, rfl, rfl, fun q hq => by
      have h1 : q.1 = p.1 := hq.1
      have h2 : q.2 = p.2 := hq.2
      show q.1 * q.2 ∈ W
      rwa [h1, h2]⟩
  inv_continuous := fun _ _ => trivial

/-- Medida de conteo `#` sobre la `σ`-álgebra de Borel (= `𝒫(G)`) de la topología discreta. -/
noncomputable def TINT_PRO_00078_countingMeasure (G : Type*) :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop (TINT_PRO_00078_discreteTop G)) where
  toFun E := by
    classical
    exact if h : E.Finite then ofReal (h.toFinset.card : ℝ) else posInf
  empty := by
    classical
    simp [Set.finite_empty]; rfl
  iUnion_disjoint E _ hdisj := by
    classical
    have hcard_sum : ∀ (N : ℕ) (hEn : ∀ n < N, (E n).Finite),
        let Ufin : Finset G := (Finset.range N).biUnion fun n =>
          if h : (E n).Finite then h.toFinset else ∅
        (Ufin.card : ℝ) = ∑ n ∈ Finset.range N,
          if h : (E n).Finite then (h.toFinset.card : ℝ) else 0 := by
      intro N hEn Ufin
      have hpw : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun n => if h : (E n).Finite then h.toFinset else ∅) := by
        intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hxi hxj
        by_cases hi : (E i).Finite <;> by_cases hj : (E j).Finite
        · simp only [dif_pos hi, Set.Finite.mem_toFinset] at hxi
          simp only [dif_pos hj, Set.Finite.mem_toFinset] at hxj
          exact Set.disjoint_left.mp (hdisj hij) hxi hxj
        · simp only [dif_neg hj, Finset.notMem_empty] at hxj
        · simp only [dif_neg hi, Finset.notMem_empty] at hxi
        · simp only [dif_neg hi, Finset.notMem_empty] at hxi
      have hc := Finset.card_biUnion hpw
      change ((Finset.range N).biUnion (fun n => if h : (E n).Finite then h.toFinset else ∅)).card = _ at hc
      rw [hc, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hfn : (E n).Finite := hEn n (Finset.mem_range.mp hn)
      simp only [dif_pos hfn]
    have hsum_ofReal_all : (∀ n, (E n).Finite) → ∀ k : ℕ,
        (∑ n ∈ Finset.range k,
          if h : (E n).Finite then ofReal (h.toFinset.card : ℝ) else posInf) =
        ofReal (∑ n ∈ Finset.range k,
          if h : (E n).Finite then ((h.toFinset.card : ℕ) : ℝ) else 0) := by
      intro hall k
      induction k with
      | zero => simp; rfl
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, dif_pos (hall k), dif_pos (hall k)]
        have hnn1 : 0 ≤ ∑ n ∈ Finset.range k,
            if h : (E n).Finite then ((h.toFinset.card : ℕ) : ℝ) else 0 :=
          Finset.sum_nonneg fun n _ => by split_ifs <;> positivity
        rw [ofReal_of_nonneg hnn1, ofReal_of_nonneg (Nat.cast_nonneg _),
          ofReal_of_nonneg (add_nonneg hnn1 (Nat.cast_nonneg _)), finite_add_finite]
    by_cases hfin : (⋃ n, E n).Finite
    · rw [dif_pos hfin]
      have hEn_fin : ∀ n, (E n).Finite := fun n => hfin.subset (Set.subset_iUnion E n)
      let idx : ∀ x : G, x ∈ hfin.toFinset → ℕ := fun x hx =>
        (Set.mem_iUnion.mp (hfin.mem_toFinset.mp hx)).choose
      have hidx_mem : ∀ (x : G) (hx : x ∈ hfin.toFinset), x ∈ E (idx x hx) := fun x hx =>
        (Set.mem_iUnion.mp (hfin.mem_toFinset.mp hx)).choose_spec
      let N : ℕ := (hfin.toFinset.attach.image fun x => idx x.1 x.2).sup id + 1
      have hzero_after : ∀ n ≥ N, E n = ∅ := by
        intro n hn
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hxn
        have hxU : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨n, hxn⟩)
        have hEq_n : n = idx x hxU := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) hxn (hidx_mem x hxU)
        have hle : idx x hxU ≤ (hfin.toFinset.attach.image fun y => idx y.1 y.2).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨⟨x, hxU⟩, Finset.mem_attach _ _, rfl⟩)
        omega
      have hUeq : hfin.toFinset = (Finset.range N).biUnion
          (fun n => if h : (E n).Finite then h.toFinset else ∅) := by
        ext x; simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨n, hxn⟩
          have hnN : n < N := by
            by_contra hge; push Not at hge
            rw [hzero_after n hge] at hxn; exact hxn
          refine ⟨n, hnN, ?_⟩
          rw [dif_pos (hEn_fin n), Set.Finite.mem_toFinset]; exact hxn
        · rintro ⟨n, _, hxn⟩
          rw [dif_pos (hEn_fin n), Set.Finite.mem_toFinset] at hxn
          exact ⟨n, hxn⟩
      have hpartial_const : ∀ m ≥ N,
          TINT_DEF_00016_partialSum (fun n => if h : (E n).Finite then ofReal (h.toFinset.card : ℝ) else posInf) m =
          ofReal (hfin.toFinset.card : ℝ) := by
        intro m hm
        unfold TINT_DEF_00016_partialSum
        have hsplit : (∑ n ∈ Finset.range (m + 1),
            if h : (E n).Finite then ofReal (h.toFinset.card : ℝ) else posInf) =
            ∑ n ∈ Finset.range N,
              if h : (E n).Finite then ofReal (h.toFinset.card : ℝ) else posInf := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnN => ?_
          have hge : n ≥ N := Nat.not_lt.mp (by simpa [Finset.mem_range] using hnN)
          rw [dif_pos (hEn_fin n)]
          have hcard0 : (hEn_fin n).toFinset.card = 0 := by
            rw [Finset.card_eq_zero, Set.Finite.toFinset_eq_empty]
            exact hzero_after n hge
          rw [hcard0, Nat.cast_zero, ofReal_of_nonneg le_rfl]; rfl
        rw [hsplit, hsum_ofReal_all hEn_fin N, ← hcard_sum N (fun n _ => hEn_fin n), ← hUeq]
      symm
      unfold TINT_DEF_00016_extSeries
      refine le_antisymm ?_ ?_
      · refine nnSup_le ?_
        rintro _ ⟨m, rfl⟩
        by_cases hm : m ≤ N
        · exact (TINT_DEF_00016_partialSum_mono _ hm).trans (le_of_eq (hpartial_const N le_rfl))
        · exact le_of_eq (hpartial_const m (le_of_lt (Nat.lt_of_not_ge hm)))
      · rw [← hpartial_const N le_rfl]
        exact le_nnSup ⟨N, rfl⟩
    · rw [dif_neg hfin]
      by_cases hall : ∀ n, (E n).Finite
      · symm; refine le_antisymm (le_posInf _) ?_
        by_contra hlt
        have hlt_inf : TINT_DEF_00016_extSeries
            (fun n => if h : (E n).Finite then ofReal (h.toFinset.card : ℝ) else posInf) < posInf :=
          lt_of_not_ge hlt
        obtain ⟨R, hR, hReq⟩ := (lt_posInf_iff_exists_finite _).mp hlt_inf
        obtain ⟨M, hMR⟩ := exists_nat_gt R
        have hinf : (⋃ n, E n).Infinite := hfin
        obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq M
        let idx : ∀ x : G, x ∈ F → ℕ := fun x hx =>
          (Set.mem_iUnion.mp (hFsub hx)).choose
        let N : ℕ := (F.attach.image fun x => idx x.1 x.2).sup id + 1
        have hF_in_U : F ⊆ (Finset.range (N + 1)).biUnion
            (fun n => if h : (E n).Finite then h.toFinset else ∅) := by
          intro x hxF
          refine Finset.mem_biUnion.mpr ⟨idx x hxF, Finset.mem_range.mpr ?_, ?_⟩
          · have hle : idx x hxF ≤ (F.attach.image fun y => idx y.1 y.2).sup id :=
              Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, rfl⟩)
            omega
          · rw [dif_pos (hall _), Set.Finite.mem_toFinset]
            exact (Set.mem_iUnion.mp (hFsub hxF)).choose_spec
        have hcard_ge : (M : ℝ) ≤
            (((Finset.range (N + 1)).biUnion
              (fun n => if h : (E n).Finite then h.toFinset else ∅)).card : ℝ) := by
          exact_mod_cast (hFcard ▸ Finset.card_le_card hF_in_U)
        have hle_ser : TINT_DEF_00016_partialSum
            (fun n => if h : (E n).Finite then ofReal (h.toFinset.card : ℝ) else posInf) N ≤
            TINT_DEF_00016_extSeries
            (fun n => if h : (E n).Finite then ofReal (h.toFinset.card : ℝ) else posInf) :=
          le_nnSup ⟨N, rfl⟩
        unfold TINT_DEF_00016_partialSum at hle_ser
        rw [hsum_ofReal_all hall (N + 1), ← hcard_sum (N + 1) (fun n _ => hall n), hReq,
          ofReal_of_nonneg (Nat.cast_nonneg _)] at hle_ser
        have hle_real : (((Finset.range (N + 1)).biUnion
            (fun n => if h : (E n).Finite then h.toFinset else ∅)).card : ℝ) ≤ R := hle_ser
        linarith
      · push Not at hall
        obtain ⟨n₀, hn₀⟩ := hall
        have hle := TINT_DEF_00016_term_le_extSeries
          (fun n => if h : (E n).Finite then ofReal (h.toFinset.card : ℝ) else posInf) n₀
        rw [dif_neg hn₀] at hle
        exact (le_antisymm (le_posInf _) hle).symm

private lemma unimodular_iff_rightHaar_and_inv {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
    (hμ : TINT_DEF_00064_IsLeftHaarMeasure TG μ) :
    (TINT_PRO_00078_IsUnimodular TG hLCH μ hμ ↔ TINT_DEF_00064_IsRightHaarMeasure TG μ) ∧
    (TINT_PRO_00078_IsUnimodular TG hLCH μ hμ ↔
      ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μ (TINT_DEF_00063_setInv E) = μ E) := by
  have hmod := TINT_THM_00093_modular_props_and_inversion TG hLCH μ hμ
  have hiff1 : TINT_PRO_00078_IsUnimodular TG hLCH μ hμ ↔ TINT_DEF_00064_IsRightHaarMeasure TG μ := by
    constructor
    · intro huni
      refine ⟨hμ.1, hμ.2.1, fun a E hE => ?_⟩
      rw [hmod.1.2.1 a E hE, huni a, ofReal_of_nonneg zero_le_one]
      change (1 : TINT_DEF_00015_NNExtReal) * μ E = μ E
      exact one_mul _
    · intro hR a
      have huniq := ((TINT_THM_00092_haar_uniqueness TG hLCH).1 μ (rightShiftMeasure TG a μ) hμ
        (rightShiftMeasure_isLeftHaar TG μ hμ a)).choose_spec.2
      symm
      refine huniq 1 ⟨zero_lt_one, fun E hE => ?_⟩
      change μ (TINT_DEF_00063_rightMulSet E a) = ofReal 1 * μ E
      rw [hR.2.2 a E hE, ofReal_of_nonneg zero_le_one]
      change μ E = (1 : TINT_DEF_00015_NNExtReal) * μ E
      exact (one_mul _).symm
  have hiff2 : TINT_PRO_00078_IsUnimodular TG hLCH μ hμ ↔
      ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μ (TINT_DEF_00063_setInv E) = μ E := by
    constructor
    · intro huni
      have hΛ : TINT_THM_00086_IsPositiveCcFunctional TG.top (fun f => l1IntegralR μ f) :=
        ⟨fun f₁ f₂ hf₁ hf₂ α β => l1IntegralR_linear_cc TG.top hLCH μ hμ.1 hf₁ hf₂ α β,
         fun f _ hfnn => by dsimp only; rw [l1IntegralR_of_nonneg μ hfnn]; exact TINT_DEF_00015_NNExtReal.toReal_nonneg _⟩
      have hrmk := TINT_THM_00086_rmk_positive_representation TG.top hLCH (fun f => l1IntegralR μ f) hΛ
      have hμt_rep : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
          L1IntegrableR (TINT_THM_00093_reflectedMeasure TG μ) f ∧
          l1IntegralR (TINT_THM_00093_reflectedMeasure TG μ) f = l1IntegralR μ f := by
        intro f hf
        refine ⟨cc_l1IntegrableR_of_radon TG.top hLCH _ hmod.2.2.2.1.1 hf, ?_⟩
        rw [hmod.2.2.2.2.1 f hf, hmod.2.2.2.2.2 f hf]
        have hEq : (fun x => f x * TINT_THM_00093_modularFunc TG hLCH μ hμ x⁻¹) = f :=
          funext fun x => by rw [huni x⁻¹, mul_one]
        rw [hEq]
      intro E hE
      have h1 := hrmk.2.2.2.1 _ hmod.2.2.2.1.1 hμt_rep E hE
      have h2 := hrmk.2.2.2.1 μ hμ.1 (fun f hf => ⟨cc_l1IntegrableR_of_radon TG.top hLCH μ hμ.1 hf, rfl⟩) E hE
      have hEq := h1.trans h2.symm
      have him : (fun x : G => x⁻¹) '' E = TINT_DEF_00063_setInv E := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_setInv] using hy
        · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
      change μ ((fun x : G => x⁻¹) '' E) = μ E at hEq
      rwa [him] at hEq
    · intro hinv
      rw [hiff1]
      refine ⟨hμ.1, hμ.2.1, fun a E hE => ?_⟩
      have him : ∀ S : Set G, (fun x : G => x⁻¹) '' S = TINT_DEF_00063_setInv S := fun S => by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_setInv] using hy
        · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
      have hEa : TINT_DEF_00063_rightMulSet E a ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
        image_mem_borelSigmaTop_homeo _ _
          ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a⁻¹).2.1
          (fun x => by group) (fun x => by group) hE
      have hEi : TINT_DEF_00063_setInv E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets := by
        rw [← him]; exact image_mem_borelSigmaTop_homeo _ _ TG.inv_continuous inv_inv inv_inv hE
      have hEq : TINT_DEF_00063_setInv (TINT_DEF_00063_rightMulSet E a) =
          TINT_DEF_00063_leftMulSet a⁻¹ (TINT_DEF_00063_setInv E) := by
        ext z; constructor
        · rintro ⟨x, hx, hxa⟩
          refine ⟨x⁻¹, by simpa [TINT_DEF_00063_setInv] using hx, ?_⟩
          have := congrArg (·⁻¹) hxa; simpa [mul_inv_rev] using this
        · rintro ⟨y, hy, rfl⟩; exact ⟨y⁻¹, hy, by simp [mul_inv_rev]⟩
      rw [← hinv _ hEa, hEq, hμ.2.2 a⁻¹ _ hEi, hinv E hE]
  exact ⟨hiff1, hiff2⟩

/-- `TINT-PRO-00078` (`DC`, §17.6.2): Equivalencia de unimodularidad y criterios para grupos
abelianos, discretos (medida de conteo `#`) y compactos (probabilidad de Haar bi-invariante). -/
theorem TINT_PRO_00078_unimodular_criteria :
    -- (1) Equivalencias de unimodularidad
    (∀ {G : Type*} [Group G] (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
      (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
      (hμ : TINT_DEF_00064_IsLeftHaarMeasure TG μ),
      (TINT_PRO_00078_IsUnimodular TG hLCH μ hμ ↔ TINT_DEF_00064_IsRightHaarMeasure TG μ) ∧
      (TINT_PRO_00078_IsUnimodular TG hLCH μ hμ ↔
        ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μ (TINT_DEF_00063_setInv E) = μ E)) ∧
    -- (2) Todo grupo LCH abeliano es unimodular
    (∀ {G : Type*} [CommGroup G] (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
      (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
      (hμ : TINT_DEF_00064_IsLeftHaarMeasure TG μ),
      TINT_PRO_00078_IsUnimodular TG hLCH μ hμ) ∧
    -- (3) Todo grupo discreto es LCH, su medida de conteo `#` es Haar bi-invariante y es unimodular
    (∀ (G : Type*) [Group G],
      ∃ hLCH : TINT_DEF_00063_LCHGroup (TINT_PRO_00078_discreteTopGroup G),
        ∃ hL : TINT_DEF_00064_IsLeftHaarMeasure (TINT_PRO_00078_discreteTopGroup G)
          (TINT_PRO_00078_countingMeasure G),
          TINT_DEF_00064_IsRightHaarMeasure (TINT_PRO_00078_discreteTopGroup G)
            (TINT_PRO_00078_countingMeasure G) ∧
          TINT_PRO_00078_IsUnimodular (TINT_PRO_00078_discreteTopGroup G) hLCH
            (TINT_PRO_00078_countingMeasure G) hL) ∧
    -- (4) Todo grupo compacto es unimodular y posee única probabilidad de Haar bi-invariante
    (∀ {G : Type*} [Group G] (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG),
      TINT_DEF_00060_IsCompact TG.top Set.univ →
      ∀ (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
        (hμ : TINT_DEF_00064_IsLeftHaarMeasure TG μ),
      TINT_PRO_00078_IsUnimodular TG hLCH μ hμ ∧
      ∃ μ₁ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top),
        TINT_DEF_00064_IsLeftHaarMeasure TG μ₁ ∧
        TINT_DEF_00064_IsRightHaarMeasure TG μ₁ ∧
        μ₁ Set.univ = 1 ∧
        (∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μ₁ (TINT_DEF_00063_setInv E) = μ₁ E) ∧
        (∀ ν : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top),
          TINT_DEF_00064_IsLeftHaarMeasure TG ν → ν Set.univ = 1 →
          ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, ν E = μ₁ E)) := by
  classical
  refine ⟨fun TG hLCH μ hμ => unimodular_iff_rightHaar_and_inv TG hLCH μ hμ, ?_, ?_, ?_⟩
  · -- Parte (2): abelianos
    intro G _ TG hLCH μ hμ
    rw [(unimodular_iff_rightHaar_and_inv TG hLCH μ hμ).1]
    refine ⟨hμ.1, hμ.2.1, fun a E hE => ?_⟩
    have hEq : TINT_DEF_00063_rightMulSet E a = TINT_DEF_00063_leftMulSet a E := by
      ext z; simp [TINT_DEF_00063_rightMulSet, TINT_DEF_00063_leftMulSet, mul_comm]
    rw [hEq]; exact hμ.2.2 a E hE
  · -- Parte (3): discretos
    intro G _
    let TG := TINT_PRO_00078_discreteTopGroup G
    let μ := TINT_PRO_00078_countingMeasure G
    have hcomp_iff : ∀ K : Set G, TINT_DEF_00060_IsCompact TG.top K ↔ K.Finite := by
      intro K; constructor
      · intro hKc
        obtain ⟨ℱ, hℱsub, hKsub⟩ := hKc { U | ∃ x ∈ K, U = {x} } (fun _ _ => trivial)
          (fun x hx => ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩)
        refine Set.Finite.subset (ℱ.finite_toSet.biUnion fun U hU => ?_) hKsub
        obtain ⟨x, _, rfl⟩ := hℱsub U hU; exact Set.finite_singleton x
      · intro hKf 𝒰 _ hcov
        let pick : ∀ x : G, x ∈ hKf.toFinset → Set G := fun x hx =>
          (Set.mem_sUnion.mp (hcov (hKf.mem_toFinset.mp hx))).choose
        refine ⟨hKf.toFinset.attach.image fun x => pick x.1 x.2, ?_, ?_⟩
        · rintro _ hU
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
          exact (Set.mem_sUnion.mp (hcov (hKf.mem_toFinset.mp x.2))).choose_spec.1
        · intro x hx
          have hxF : x ∈ hKf.toFinset := hKf.mem_toFinset.mpr hx
          exact Set.mem_iUnion₂.mpr ⟨pick x hxF,
            Finset.mem_image.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, rfl⟩,
            (Set.mem_sUnion.mp (hcov hx)).choose_spec.2⟩
    have hLCH : TINT_DEF_00063_LCHGroup TG := by
      refine ⟨fun x y hxy => ⟨{x}, {y}, trivial, trivial, rfl, rfl, Set.disjoint_singleton.mpr hxy⟩,
        fun x => ⟨{x}, rfl, trivial, ?_⟩⟩
      have hcl : TINT_DEF_00060_closure TG.top ({x} : Set G) = {x} :=
        closure_eq_of_isClosed TG.top trivial
      rw [hcl]; exact (hcomp_iff _).mpr (Set.finite_singleton x)
    have hRad : TINT_DEF_00061_IsRadonMeasure TG.top μ := by
      refine ⟨fun K hKc => ?_, fun E _ => ?_, fun U _ => ?_⟩
      · have hKf : K.Finite := (hcomp_iff K).mp hKc
        change (if h : K.Finite then ofReal (h.toFinset.card : ℝ) else posInf) < posInf
        rw [dif_pos hKf]; exact ofReal_lt_posInf _
      · unfold TINT_DEF_00061_IsOuterRegular
        refine le_antisymm (le_nnInf ?_) (nnInf_le ⟨E, trivial, Set.Subset.rfl, rfl⟩)
        rintro _ ⟨U, _, hEU, rfl⟩
        exact (TINT_PRO_00026_mono_and_sdiff μ (isOpen_mem_borelSigmaTop TG.top trivial)
          (isOpen_mem_borelSigmaTop TG.top trivial) hEU).2.1
      · unfold TINT_DEF_00061_IsInnerRegular
        refine le_antisymm ?_ (nnSup_le ?_)
        · by_cases hUf : U.Finite
          · exact le_nnSup ⟨U, (hcomp_iff U).mpr hUf, Set.Subset.rfl, rfl⟩
          · change (if h : U.Finite then ofReal (h.toFinset.card : ℝ) else posInf) ≤ _
            rw [dif_neg hUf]
            by_contra hlt
            have hlt_inf := lt_of_not_ge hlt
            obtain ⟨R, _, hReq⟩ := (lt_posInf_iff_exists_finite _).mp hlt_inf
            obtain ⟨M, hMR⟩ := exists_nat_gt R
            have hinf : U.Infinite := hUf
            obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq M
            have hle : μ (F : Set G) ≤
                TINT_PRO_00023_nnSup { s | ∃ K : Set G, TINT_DEF_00060_IsCompact TG.top K ∧ K ⊆ U ∧ s = μ K } :=
              le_nnSup ⟨(F : Set G), (hcomp_iff _).mpr F.finite_toSet, hFsub, rfl⟩
            change (if h : (F : Set G).Finite then ofReal (h.toFinset.card : ℝ) else posInf) ≤ _ at hle
            rw [dif_pos F.finite_toSet, hReq, ofReal_of_nonneg (Nat.cast_nonneg _)] at hle
            have hEqc : F.finite_toSet.toFinset.card = M := by simpa using hFcard
            rw [hEqc] at hle
            have hleR : (M : ℝ) ≤ R := hle
            linarith
        · rintro _ ⟨K, _, hKU, rfl⟩
          exact (TINT_PRO_00026_mono_and_sdiff μ (isOpen_mem_borelSigmaTop TG.top trivial)
            (isOpen_mem_borelSigmaTop TG.top trivial) hKU).2.1
    have hcard_bij : ∀ (f : G → G) (hf : Function.Bijective f) (E : Set G), μ (f '' E) = μ E := by
      intro f hf E
      change (if h : (f '' E).Finite then ofReal (h.toFinset.card : ℝ) else posInf) =
        (if h : E.Finite then ofReal (h.toFinset.card : ℝ) else posInf)
      by_cases hEf : E.Finite
      · have hfEf : (f '' E).Finite := hEf.image f
        rw [dif_pos hfEf, dif_pos hEf]
        have hEqf : hfEf.toFinset = hEf.toFinset.image f := by
          ext y; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_image]
        rw [hEqf, Finset.card_image_of_injective _ hf.1]
      · have hfEf : ¬ (f '' E).Finite := fun h => hEf (h.of_finite_image hf.1.injOn)
        rw [dif_neg hfEf, dif_neg hEf]
    have hne : ∃ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μ E ≠ 0 := by
      refine ⟨{(1 : G)}, isOpen_mem_borelSigmaTop TG.top trivial, ?_⟩
      change (if h : ({(1 : G)} : Set G).Finite then ofReal (h.toFinset.card : ℝ) else posInf) ≠ 0
      rw [dif_pos (Set.finite_singleton 1)]
      have hc : (Set.finite_singleton (1 : G)).toFinset.card = 1 := by simp
      rw [hc, Nat.cast_one, ofReal_of_nonneg zero_le_one]
      intro h0; have := finite.inj h0; norm_num at this
    have hL : TINT_DEF_00064_IsLeftHaarMeasure TG μ :=
      ⟨hRad, hne, fun a E _ =>
        hcard_bij (fun x => a * x) ⟨fun _ _ h => mul_left_cancel h, fun y => ⟨a⁻¹ * y, by group⟩⟩ E⟩
    have hR : TINT_DEF_00064_IsRightHaarMeasure TG μ :=
      ⟨hRad, hne, fun a E _ =>
        hcard_bij (fun x => x * a) ⟨fun _ _ h => mul_right_cancel h, fun y => ⟨y * a⁻¹, by group⟩⟩ E⟩
    exact ⟨hLCH, hL, hR, (unimodular_iff_rightHaar_and_inv TG hLCH μ hL).1.mpr hR⟩
  · -- Parte (4): compactos
    intro G _ TG hLCH hcomp μ hμ
    have hfin : μ Set.univ < posInf := hμ.1.1 Set.univ hcomp
    have hpos_m : 0 < μ Set.univ :=
      (TINT_PRO_00077_haar_positivity_and_compact_iff TG hLCH μ hμ).1 Set.univ TG.top.isOpen_univ ⟨1, trivial⟩
    obtain ⟨M, hMnn, hMeq⟩ := (lt_posInf_iff_exists_finite (μ Set.univ)).mp hfin
    have hMpos : 0 < M := by rw [hMeq, zero_def] at hpos_m; exact hpos_m
    have hmod := TINT_THM_00093_modular_props_and_inversion TG hLCH μ hμ
    have huni : TINT_PRO_00078_IsUnimodular TG hLCH μ hμ := by
      intro a
      have hEqU : TINT_DEF_00063_rightMulSet (Set.univ : Set G) a = Set.univ := by
        ext x; simp only [TINT_DEF_00063_rightMulSet, Set.mem_image, Set.mem_univ, true_and, iff_true]
        exact ⟨x * a⁻¹, by group⟩
      have h1 := hmod.1.2.1 a Set.univ (TINT_DEF_00061_borelSigmaTop TG.top).univ_mem
      rw [hEqU, hMeq, ofReal_of_nonneg (le_of_lt (hmod.1.1 a)), finite_mul_finite] at h1
      have hreal : M = TINT_THM_00093_modularFunc TG hLCH μ hμ a * M := finite.inj h1
      have hmul : TINT_THM_00093_modularFunc TG hLCH μ hμ a * M = 1 * M := by linarith
      exact mul_right_cancel₀ (ne_of_gt hMpos) hmul
    let μ₁ := scaleMeasure M⁻¹ (inv_pos.mpr hMpos) μ
    have hμ₁_univ : μ₁ Set.univ = 1 := by
      change ofReal M⁻¹ * μ Set.univ = 1
      rw [hMeq, ofReal_of_nonneg (le_of_lt (inv_pos.mpr hMpos)), finite_mul_finite]
      exact ext_finite (inv_mul_cancel₀ (ne_of_gt hMpos))
    have hμ₁_L : TINT_DEF_00064_IsLeftHaarMeasure TG μ₁ := by
      refine ⟨scaleMeasure_isRadon TG.top M⁻¹ (inv_pos.mpr hMpos) μ hμ.1, ?_, ?_⟩
      · refine ⟨Set.univ, (TINT_DEF_00061_borelSigmaTop TG.top).univ_mem, ?_⟩
        rw [hμ₁_univ]; intro h0; have := finite.inj h0; norm_num at this
      · intro a E hE
        change ofReal M⁻¹ * μ (TINT_DEF_00063_leftMulSet a E) = ofReal M⁻¹ * μ E
        rw [hμ.2.2 a E hE]
    have hμ₁_uni : TINT_PRO_00078_IsUnimodular TG hLCH μ₁ hμ₁_L := fun a => by
      rw [hmod.1.2.2 μ₁ hμ₁_L a]; exact huni a
    refine ⟨huni, μ₁, hμ₁_L, (unimodular_iff_rightHaar_and_inv TG hLCH μ₁ hμ₁_L).1.mp hμ₁_uni, hμ₁_univ,
      (unimodular_iff_rightHaar_and_inv TG hLCH μ₁ hμ₁_L).2.mp hμ₁_uni, fun ν hν hν1 E hE => ?_⟩
    obtain ⟨c, ⟨hc, hEq⟩, _⟩ := (TINT_THM_00092_haar_uniqueness TG hLCH).1 μ₁ ν hμ₁_L hν
    have h1 := hEq Set.univ (TINT_DEF_00061_borelSigmaTop TG.top).univ_mem
    rw [hν1, hμ₁_univ, mul_one, ofReal_of_nonneg (le_of_lt hc)] at h1
    have hc1 : c = 1 := (finite.inj h1).symm
    rw [hEq E hE, hc1, ofReal_of_nonneg zero_le_one]
    change (1 : TINT_DEF_00015_NNExtReal) * μ₁ E = μ₁ E
    exact one_mul _

end TratadoIntegracion.Chapter17.HaarUniquenessModular
