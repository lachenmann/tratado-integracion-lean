import Mathlib.Order.Zorn
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter16.LCHTopologyUrysohn
import TratadoIntegracion.Chapter16.RadonMeasures
import TratadoIntegracion.Chapter16.RieszMarkovKakutani
import TratadoIntegracion.Chapter17.TopologicalGroupsHaarDef

/-!
# Capítulo 17, Sección 17.4 — Existencia de la medida de Haar (razón de Haar, Cartan–Weil,
  Tychonoff en intervalos compactos vía `BPI` y auditoría fundacional)

Certificación en nivel `lean-structural` sobre `ℝ` de los seis resultados de §17.4 de
`TINT-C17 v1.0.0` (cero `AC` pleno en el tratado; separación quirúrgica `none` / `DC` / `BPI`;
cero imports directos ni transitivos de módulos con elección plena):

- `TINT-DEF-00065` (`none`, §17.4.1): Índice de cubrimiento `(f : φ)` y razón normalizada `I_φ(f)`.
- `TINT-LEM-00024` (`none`, §17.4.2): Finitud, positividad, invariancia izquierda, homogeneidad,
  monotonía, subaditividad, submultiplicatividad y cotas uniformes `(f₀ : f)⁻¹ ≤ I_φ(f) ≤ (f : f₀)`.
- `TINT-LEM-00025` (`DC`, §17.4.3): Lema de casi-aditividad de Cartan–Weil.
- `TINT-THM-00090` (`DC`, §17.4.4): Existencia de la medida de Haar izquierda en grupos LCH
  segundo-numerables sin Tychonoff ni filtros maximales (bisección determinista + diagonal de
  Cantor sobre un subconjunto numerable denso `𝒟 ⊆ C_c(G)⁺`).
- `TINT-LEM-00026` (`BPI`, §17.4.5): Teorema de Tychonoff para productos arbitrarios de intervalos
  reales cerrados y acotados vía filtros propios maximales (cuya extensión en `ZF` es `BPI`,
  separada en la auditoría de los meta-axiomas del núcleo Lean).
- `TINT-THM-00091` (`BPI`, §17.4.6): Existencia de medida de Haar izquierda `μ` y derecha
  `μ̃(E) = μ(E⁻¹)` en todo grupo LCH arbitrario.
-/

namespace TratadoIntegracion.Chapter17.HaarExistence

open Filter Topology
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter16.LCHTopologyUrysohn
open TratadoIntegracion.Chapter16.RadonMeasures
open TratadoIntegracion.Chapter16.RieszMarkovKakutani
open TratadoIntegracion.Chapter17.TopologicalGroupsHaarDef

/-! ### Auxiliares locales sobre `C_c(G)` -/

private lemma cc_zero' {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00060_IsCc T (fun _ : X => (0 : ℝ)) := by
  refine ⟨isContinuousReal_const T 0, ?_⟩
  have hEq : TINT_DEF_00060_supp T (fun _ : X => (0 : ℝ)) = ∅ := by
    unfold TINT_DEF_00060_supp
    simpa using closure_eq_of_isClosed T (isClosed_empty T)
  rw [hEq]; exact isCompact_empty T

private lemma cc_linear' {X : Type*} (T : TINT_DEF_00060_TopSpace X)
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

private lemma cc_add' {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    TINT_DEF_00060_IsCc T (fun x => f x + g x) := by
  simpa using cc_linear' T hf hg 1 1

private lemma cc_smul' {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (α : ℝ) :
    TINT_DEF_00060_IsCc T (fun x => α * f x) := by
  simpa using cc_linear' T hf (cc_zero' T) α 0

private lemma cc_posPart' {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) :
    TINT_DEF_00060_IsCc T (fun x => max (f x) 0) := by
  refine ⟨isContinuousReal_max T hf.1 (isContinuousReal_const T 0), ?_⟩
  have hsub : TINT_DEF_00060_supp T (fun x => max (f x) 0) ⊆ TINT_DEF_00060_supp T f := by
    refine closure_mono T fun x hx => ?_
    intro hfx; apply hx; simp [hfx]
  exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hf.2 (isClosed_closure T _) hsub

private lemma cc_negPart' {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) :
    TINT_DEF_00060_IsCc T (fun x => max (-f x) 0) := by
  have hneg : TINT_DEF_00060_IsCc T (fun x => -f x) := by
    simpa using cc_smul' T hf (-1)
  exact cc_posPart' T hneg

private lemma cc_finset_sum' {X ι : Type*} (T : TINT_DEF_00060_TopSpace X) (s : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i ∈ s, TINT_DEF_00060_IsCc T (F i)) :
    TINT_DEF_00060_IsCc T (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cc_zero' T
  | @insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, F i x) = fun x => F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact cc_add' T (hF a (Finset.mem_insert_self a t))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma cc_max_attained {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hfnn : ∀ x, 0 ≤ f x) (hfne : ∃ x, 0 < f x) :
    ∃ x₀ : X, 0 < f x₀ ∧ ∀ y : X, f y ≤ f x₀ := by
  obtain ⟨z₀, hz₀⟩ := hfne
  have hKne : (TINT_DEF_00060_supp T f).Nonempty :=
    ⟨z₀, subset_closure T _ (ne_of_gt hz₀)⟩
  obtain ⟨_, ⟨x₀, hx₀K, hx₀max⟩⟩ :=
    (TINT_PRO_00070_compact_closed_and_extrema T).2.2 hf.2 hKne hf.1
  have hz₀K : z₀ ∈ TINT_DEF_00060_supp T f := subset_closure T _ (ne_of_gt hz₀)
  refine ⟨x₀, lt_of_lt_of_le hz₀ (hx₀max z₀ hz₀K), fun y => ?_⟩
  by_cases hyK : y ∈ TINT_DEF_00060_supp T f
  · exact hx₀max y hyK
  · have hfy : f y = 0 := by by_contra hne; exact hyK (subset_closure T _ hne)
    rw [hfy]; exact hfnn x₀

/-! ### `TINT-DEF-00065` (§17.4.1, `none`): Razón de Haar `(f : φ)` y funcional normalizado `I_φ` -/

/-- `TINT-DEF-00065` (Parte 1): Conjunto de sumas de pesos positivos de coberturas finitas de `f`
por traslaciones izquierdas de `φ`. -/
def TINT_DEF_00065_HaarCoverSet {G : Type*} [Group G] (f φ : G → ℝ) : Set ℝ :=
  { S : ℝ | ∃ (m : ℕ) (c : Fin m → ℝ) (x : Fin m → G),
      0 < m ∧ (∀ j, 0 < c j) ∧
      (∀ y, f y ≤ ∑ j : Fin m, c j * TINT_DEF_00063_leftTranslate (x j) φ y) ∧
      S = ∑ j : Fin m, c j }

open Classical in
/-- `TINT-DEF-00065` (Parte 2): Índice de cubrimiento o razón de Haar `(f : φ)` con convenio
`(0 : φ) := 0`. -/
noncomputable def TINT_DEF_00065_haarRatio {G : Type*} [Group G] (f φ : G → ℝ) : ℝ :=
  if ∀ y, f y = 0 then 0 else sInf (TINT_DEF_00065_HaarCoverSet f φ)

/-- `TINT-DEF-00065` (Parte 3): Razón normalizada `I_φ(f) := (f : φ) / (f₀ : φ)`. -/
noncomputable def TINT_DEF_00065_normHaarRatio {G : Type*} [Group G] (f₀ φ f : G → ℝ) : ℝ :=
  TINT_DEF_00065_haarRatio f φ / TINT_DEF_00065_haarRatio f₀ φ

/-! ### Auxiliares para `TINT-LEM-00024` -/

private lemma haarCoverSet_bddBelow {G : Type*} [Group G] (f φ : G → ℝ) :
    BddBelow (TINT_DEF_00065_HaarCoverSet f φ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, c, _, _, hcpos, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => le_of_lt (hcpos j)

private lemma haarCoverSet_nonempty {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G)
    {f φ : G → ℝ} (hf : TINT_DEF_00060_IsCc TG.top f) (hfnn : ∀ x, 0 ≤ f x)
    (hφ : TINT_DEF_00060_IsCc TG.top φ) (hφnn : ∀ x, 0 ≤ φ x) (hφne : ∃ x, 0 < φ x) :
    (TINT_DEF_00065_HaarCoverSet f φ).Nonempty := by
  classical
  by_cases hf0 : ∀ y, f y = 0
  · refine ⟨1, 1, fun _ => 1, fun _ => 1, Nat.zero_lt_one, fun _ => zero_lt_one, fun y => ?_, by simp⟩
    rw [hf0 y, Fin.sum_univ_one, one_mul]
    exact hφnn _
  · push Not at hf0
    obtain ⟨z₀, hz₀⟩ := hf0
    have hfpos : ∃ x, 0 < f x := ⟨z₀, lt_of_le_of_ne (hfnn z₀) (Ne.symm hz₀)⟩
    obtain ⟨x_f, hMfpos, hMfmax⟩ := cc_max_attained TG.top hf hfnn hfpos
    obtain ⟨y₀, hMφpos, _⟩ := cc_max_attained TG.top hφ hφnn hφne
    let Mf := f x_f
    let Mφ := φ y₀
    let U : Set G := φ ⁻¹' { r : ℝ | Mφ / 2 < r }
    have hUo : TG.top.IsOpen U := hφ.1 _ (isRealOpen_Ioi (Mφ / 2))
    have hy₀U : y₀ ∈ U := by show Mφ / 2 < φ y₀; dsimp only [Mφ]; linarith
    have hcov : TINT_DEF_00060_supp TG.top f ⊆
        ⋃ z : G, TINT_DEF_00063_leftMulSet (z * y₀⁻¹) U := by
      intro z _
      exact Set.mem_iUnion.mpr ⟨z, ⟨y₀, hy₀U, by simp⟩⟩
    obtain ⟨F, hFcov⟩ := isCompact_indexed_cover TG.top hf.2
      (fun z : G => TINT_DEF_00063_leftMulSet (z * y₀⁻¹) U)
      (fun z => isOpen_leftMulSet TG (z * y₀⁻¹) hUo) hcov
    have hFne : F.Nonempty := by
      by_contra hFe
      rw [Finset.not_nonempty_iff_eq_empty] at hFe
      have hz₀K : z₀ ∈ TINT_DEF_00060_supp TG.top f := subset_closure TG.top _ hz₀
      have := hFcov hz₀K
      simp [hFe] at this
    let e := F.equivFin
    let m := F.card
    have hmpos : 0 < m := Finset.card_pos.mpr hFne
    let xvec : Fin m → G := fun j => (e.symm j).1 * y₀⁻¹
    let cvec : Fin m → ℝ := fun _ => 2 * Mf / Mφ
    have hcpos : ∀ j, 0 < cvec j := fun _ => by dsimp only [cvec]; positivity
    refine ⟨∑ j : Fin m, cvec j, m, cvec, xvec, hmpos, hcpos, fun y => ?_, rfl⟩
    by_cases hyK : y ∈ TINT_DEF_00060_supp TG.top f
    · obtain ⟨z, hzF, hyz⟩ := Set.mem_iUnion₂.mp (hFcov hyK)
      let j₀ : Fin m := e ⟨z, hzF⟩
      have hxj₀ : xvec j₀ = z * y₀⁻¹ := by dsimp only [xvec, j₀]; simp
      obtain ⟨u, huU, huy⟩ := hyz
      have htr : TINT_DEF_00063_leftTranslate (xvec j₀) φ y = φ u := by
        unfold TINT_DEF_00063_leftTranslate
        rw [hxj₀, ← huy, inv_mul_cancel_left]
      have hterm : Mf ≤ cvec j₀ * TINT_DEF_00063_leftTranslate (xvec j₀) φ y := by
        rw [htr]
        have hu' : Mφ / 2 < φ u := huU
        dsimp only [cvec]
        have hmul : (2 * Mf / Mφ) * (Mφ / 2) = Mf := by
          field_simp [ne_of_gt hMφpos]
          exact mul_div_cancel_right₀ Mf (ne_of_gt hMφpos)
        nlinarith [div_pos (mul_pos (two_pos) hMfpos) hMφpos]
      have hle_sum : cvec j₀ * TINT_DEF_00063_leftTranslate (xvec j₀) φ y ≤
          ∑ j : Fin m, cvec j * TINT_DEF_00063_leftTranslate (xvec j) φ y :=
        Finset.single_le_sum
          (f := fun j => cvec j * TINT_DEF_00063_leftTranslate (xvec j) φ y)
          (fun j _ => mul_nonneg (le_of_lt (hcpos j)) (hφnn _))
          (Finset.mem_univ j₀)
      exact (hMfmax y).trans (hterm.trans hle_sum)
    · have hfy : f y = 0 := by by_contra hne; exact hyK (subset_closure TG.top _ hne)
      rw [hfy]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hcpos j)) (hφnn _)

private lemma haarRatio_le_of_cover {G : Type*} [Group G] {f φ : G → ℝ}
    {m : ℕ} {c : Fin m → ℝ} {x : Fin m → G}
    (hm : 0 < m) (hc : ∀ j, 0 < c j)
    (hcov : ∀ y, f y ≤ ∑ j : Fin m, c j * TINT_DEF_00063_leftTranslate (x j) φ y) :
    TINT_DEF_00065_haarRatio f φ ≤ ∑ j : Fin m, c j := by
  unfold TINT_DEF_00065_haarRatio
  split_ifs
  · exact Finset.sum_nonneg fun j _ => le_of_lt (hc j)
  · exact csInf_le (haarCoverSet_bddBelow f φ) ⟨m, c, x, hm, hc, hcov, rfl⟩

/-! ### `TINT-LEM-00024` (§17.4.2, `none`): Propiedades elementales y cotas uniformes -/

/-- `TINT-LEM-00024` (`none`, §17.4.2): Finitud, positividad, invariancia izquierda, homogeneidad
positiva, monotonía, subaditividad, submultiplicatividad y cotas uniformes de la razón de Haar. -/
theorem TINT_LEM_00024_haarRatio_props {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G)
    {f₀ : G → ℝ} (hf₀ : TINT_DEF_00060_IsCc TG.top f₀)
    (hf₀nn : ∀ x, 0 ≤ f₀ x) (hf₀ne : ∃ x, 0 < f₀ x) :
    -- (1) Finitud y positividad
    (∀ {f φ : G → ℝ}, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      TINT_DEF_00060_IsCc TG.top φ → (∀ x, 0 ≤ φ x) → (∃ x, 0 < φ x) →
      (TINT_DEF_00065_HaarCoverSet f φ).Nonempty ∧
      0 ≤ TINT_DEF_00065_haarRatio f φ ∧
      ((∃ x, 0 < f x) →
        ∃ xf xφ : G, (∀ y, f y ≤ f xf) ∧ (∀ y, φ y ≤ φ xφ) ∧ 0 < φ xφ ∧
          f xf / φ xφ ≤ TINT_DEF_00065_haarRatio f φ ∧ 0 < TINT_DEF_00065_haarRatio f φ) ∧
      0 < TINT_DEF_00065_haarRatio f₀ φ) ∧
    -- (2) Invariancia, homogeneidad, monotonía, subaditividad y normalización
    (∀ {f g φ : G → ℝ}, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      TINT_DEF_00060_IsCc TG.top g → (∀ x, 0 ≤ g x) →
      TINT_DEF_00060_IsCc TG.top φ → (∀ x, 0 ≤ φ x) → (∃ x, 0 < φ x) →
      (∀ a : G, TINT_DEF_00065_haarRatio (TINT_DEF_00063_leftTranslate a f) φ =
          TINT_DEF_00065_haarRatio f φ ∧
        TINT_DEF_00065_normHaarRatio f₀ φ (TINT_DEF_00063_leftTranslate a f) =
          TINT_DEF_00065_normHaarRatio f₀ φ f) ∧
      (∀ lam : ℝ, 0 < lam →
        TINT_DEF_00065_haarRatio (fun x => lam * f x) φ = lam * TINT_DEF_00065_haarRatio f φ ∧
        TINT_DEF_00065_normHaarRatio f₀ φ (fun x => lam * f x) =
          lam * TINT_DEF_00065_normHaarRatio f₀ φ f) ∧
      ((∀ x, f x ≤ g x) →
        TINT_DEF_00065_haarRatio f φ ≤ TINT_DEF_00065_haarRatio g φ ∧
        TINT_DEF_00065_normHaarRatio f₀ φ f ≤ TINT_DEF_00065_normHaarRatio f₀ φ g) ∧
      (TINT_DEF_00065_haarRatio (fun x => f x + g x) φ ≤
          TINT_DEF_00065_haarRatio f φ + TINT_DEF_00065_haarRatio g φ ∧
        TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f x + g x) ≤
          TINT_DEF_00065_normHaarRatio f₀ φ f + TINT_DEF_00065_normHaarRatio f₀ φ g) ∧
      TINT_DEF_00065_normHaarRatio f₀ φ (fun _ => 0) = 0 ∧
      TINT_DEF_00065_normHaarRatio f₀ φ f₀ = 1) ∧
    -- (3) Submultiplicatividad y cotas uniformes
    (∀ {f g φ : G → ℝ}, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      TINT_DEF_00060_IsCc TG.top g → (∀ x, 0 ≤ g x) → (∃ x, 0 < g x) →
      TINT_DEF_00060_IsCc TG.top φ → (∀ x, 0 ≤ φ x) → (∃ x, 0 < φ x) →
      TINT_DEF_00065_haarRatio f φ ≤ TINT_DEF_00065_haarRatio f g * TINT_DEF_00065_haarRatio g φ ∧
      0 ≤ TINT_DEF_00065_normHaarRatio f₀ φ f ∧
      TINT_DEF_00065_normHaarRatio f₀ φ f ≤ TINT_DEF_00065_haarRatio f f₀ ∧
      ((∃ x, 0 < f x) →
        (TINT_DEF_00065_haarRatio f₀ f)⁻¹ ≤ TINT_DEF_00065_normHaarRatio f₀ φ f)) := by
  classical
  have hlower : ∀ {f φ : G → ℝ}, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      (∃ x, 0 < f x) → TINT_DEF_00060_IsCc TG.top φ → (∀ x, 0 ≤ φ x) → (∃ x, 0 < φ x) →
      ∃ xf xφ : G, (∀ y, f y ≤ f xf) ∧ (∀ y, φ y ≤ φ xφ) ∧ 0 < φ xφ ∧
        f xf / φ xφ ≤ TINT_DEF_00065_haarRatio f φ ∧ 0 < TINT_DEF_00065_haarRatio f φ := by
    intro f φ hf hfnn hfne hφ hφnn hφne
    obtain ⟨xf, hfpos, hfmax⟩ := cc_max_attained TG.top hf hfnn hfne
    obtain ⟨xφ, hφpos, hφmax⟩ := cc_max_attained TG.top hφ hφnn hφne
    have hnot0 : ¬ (∀ y, f y = 0) := fun h => ne_of_gt hfpos (h xf)
    have hne := haarCoverSet_nonempty TG hf hfnn hφ hφnn hφne
    have hle : f xf / φ xφ ≤ TINT_DEF_00065_haarRatio f φ := by
      unfold TINT_DEF_00065_haarRatio
      rw [if_neg hnot0]
      refine le_csInf hne ?_
      rintro _ ⟨m, c, x, _, hcpos, hcov, rfl⟩
      have h1 : f xf ≤ ∑ j : Fin m, c j * TINT_DEF_00063_leftTranslate (x j) φ xf := hcov xf
      have h2 : ∑ j : Fin m, c j * TINT_DEF_00063_leftTranslate (x j) φ xf ≤
          (∑ j : Fin m, c j) * φ xφ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hφmax _) (le_of_lt (hcpos j))
      exact (div_le_iff₀ hφpos).mpr (h1.trans h2)
    exact ⟨xf, xφ, hfmax, hφmax, hφpos, hle, lt_of_lt_of_le (div_pos hfpos hφpos) hle⟩
  have hnn : ∀ {f φ : G → ℝ}, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      TINT_DEF_00060_IsCc TG.top φ → (∀ x, 0 ≤ φ x) → (∃ x, 0 < φ x) →
      0 ≤ TINT_DEF_00065_haarRatio f φ := by
    intro f φ hf hfnn hφ hφnn hφne
    unfold TINT_DEF_00065_haarRatio
    split_ifs
    · exact le_rfl
    · refine le_csInf (haarCoverSet_nonempty TG hf hfnn hφ hφnn hφne) ?_
      rintro _ ⟨m, c, _, _, hcpos, _, rfl⟩
      exact Finset.sum_nonneg fun j _ => le_of_lt (hcpos j)
  have hf₀_pos : ∀ {φ : G → ℝ}, TINT_DEF_00060_IsCc TG.top φ → (∀ x, 0 ≤ φ x) → (∃ x, 0 < φ x) →
      0 < TINT_DEF_00065_haarRatio f₀ φ := fun hφ hφnn hφne =>
    let ⟨_, _, _, _, _, _, hpos⟩ := hlower hf₀ hf₀nn hf₀ne hφ hφnn hφne
    hpos
  have hsubmul : ∀ {f g φ : G → ℝ}, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      TINT_DEF_00060_IsCc TG.top g → (∀ x, 0 ≤ g x) → (∃ x, 0 < g x) →
      TINT_DEF_00060_IsCc TG.top φ → (∀ x, 0 ≤ φ x) → (∃ x, 0 < φ x) →
      TINT_DEF_00065_haarRatio f φ ≤
        TINT_DEF_00065_haarRatio f g * TINT_DEF_00065_haarRatio g φ := by
    intro f g φ hf hfnn hg hgnn hgne hφ hφnn hφne
    by_cases hf0 : ∀ y, f y = 0
    · have h0 : TINT_DEF_00065_haarRatio f φ = 0 := by
        unfold TINT_DEF_00065_haarRatio; rw [if_pos hf0]
      rw [h0]
      exact mul_nonneg (hnn hf hfnn hg hgnn hgne) (hnn hg hgnn hφ hφnn hφne)
    · have hnotg0 : ¬ (∀ y, g y = 0) := by
        obtain ⟨z, hz⟩ := hgne; exact fun h => ne_of_gt hz (h z)
      have hcov_mul : ∀ S₁ ∈ TINT_DEF_00065_HaarCoverSet f g,
          ∀ S₂ ∈ TINT_DEF_00065_HaarCoverSet g φ,
          TINT_DEF_00065_haarRatio f φ ≤ S₁ * S₂ := by
        rintro S₁ ⟨m, c, x, hm, hc, hcov1, rfl⟩ S₂ ⟨p, d, y, hp, hd, hcov2, rfl⟩
        let e := finProdFinEquiv (m := m) (n := p)
        let C : Fin (m * p) → ℝ := fun idx => c (e.symm idx).1 * d (e.symm idx).2
        let Z : Fin (m * p) → G := fun idx => x (e.symm idx).1 * y (e.symm idx).2
        have hmp : 0 < m * p := Nat.mul_pos hm hp
        have hCpos : ∀ idx, 0 < C idx := fun idx => mul_pos (hc _) (hd _)
        have hsum_eq : ∑ idx : Fin (m * p), C idx = (∑ j : Fin m, c j) * (∑ k : Fin p, d k) := by
          dsimp only [C]
          rw [e.symm.sum_comp (fun q : Fin m × Fin p => c q.1 * d q.2)]
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
        have hcov3 : ∀ z, f z ≤ ∑ idx : Fin (m * p), C idx * TINT_DEF_00063_leftTranslate (Z idx) φ z := by
          intro z
          calc f z ≤ ∑ j : Fin m, c j * g ((x j)⁻¹ * z) := hcov1 z
            _ ≤ ∑ j : Fin m, c j * (∑ k : Fin p, d k * φ ((y k)⁻¹ * ((x j)⁻¹ * z))) :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcov2 _) (le_of_lt (hc j))
            _ = ∑ j : Fin m, ∑ k : Fin p,
                  (c j * d k) * TINT_DEF_00063_leftTranslate (x j * y k) φ z := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                unfold TINT_DEF_00063_leftTranslate
                rw [mul_inv_rev, mul_assoc, mul_assoc]
            _ = ∑ idx : Fin (m * p), C idx * TINT_DEF_00063_leftTranslate (Z idx) φ z := by
                have h := (e.symm.sum_comp (fun q : Fin m × Fin p =>
                  (c q.1 * d q.2) * TINT_DEF_00063_leftTranslate (x q.1 * y q.2) φ z)).symm
                rw [Fintype.sum_prod_type] at h
                exact h
        rw [← hsum_eq]
        exact haarRatio_le_of_cover hmp hCpos hcov3
      have hstep1 : ∀ S₁ ∈ TINT_DEF_00065_HaarCoverSet f g,
          TINT_DEF_00065_haarRatio f φ ≤ S₁ * TINT_DEF_00065_haarRatio g φ := by
        intro S₁ hS₁
        obtain ⟨m, c, _, hm, hc, _, rfl⟩ := hS₁
        have hS₁pos : 0 < ∑ j : Fin m, c j :=
          Finset.sum_pos (fun j _ => hc j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        have hdiv : TINT_DEF_00065_haarRatio f φ / (∑ j : Fin m, c j) ≤
            TINT_DEF_00065_haarRatio g φ := by
          unfold TINT_DEF_00065_haarRatio
          rw [if_neg hnotg0]
          refine le_csInf (haarCoverSet_nonempty TG hg hgnn hφ hφnn hφne) fun S₂ hS₂ => ?_
          exact (div_le_iff₀ hS₁pos).mpr (by
            rw [mul_comm]
            exact hcov_mul _ ⟨m, c, _, hm, hc, by assumption, rfl⟩ S₂ hS₂)
        exact (div_le_iff₀ hS₁pos).mp hdiv |>.trans_eq (mul_comm _ _)
      have hgφ_pos : 0 < TINT_DEF_00065_haarRatio g φ :=
        (hlower hg hgnn hgne hφ hφnn hφne).choose_spec.choose_spec.2.2.2.2
      have hdiv2 : TINT_DEF_00065_haarRatio f φ / TINT_DEF_00065_haarRatio g φ ≤
          TINT_DEF_00065_haarRatio f g := by
        conv_rhs => unfold TINT_DEF_00065_haarRatio; rw [if_neg hf0]
        refine le_csInf (haarCoverSet_nonempty TG hf hfnn hg hgnn hgne) fun S₁ hS₁ => ?_
        exact (div_le_iff₀ hgφ_pos).mpr (hstep1 S₁ hS₁)
      exact (div_le_iff₀ hgφ_pos).mp hdiv2
  refine ⟨?_, ?_, ?_⟩
  · intro f φ hf hfnn hφ hφnn hφne
    exact ⟨haarCoverSet_nonempty TG hf hfnn hφ hφnn hφne,
      hnn hf hfnn hφ hφnn hφne,
      fun hfne => hlower hf hfnn hfne hφ hφnn hφne,
      hf₀_pos hφ hφnn hφne⟩
  · intro f g φ hf hfnn hg hgnn hφ hφnn hφne
    have hf₀p := hf₀_pos hφ hφnn hφne
    have hinv : ∀ a : G, TINT_DEF_00065_haarRatio (TINT_DEF_00063_leftTranslate a f) φ =
        TINT_DEF_00065_haarRatio f φ := by
      intro a
      have hset : TINT_DEF_00065_HaarCoverSet (TINT_DEF_00063_leftTranslate a f) φ =
          TINT_DEF_00065_HaarCoverSet f φ := by
        ext S; constructor
        · rintro ⟨m, c, x, hm, hc, hcov, rfl⟩
          refine ⟨m, c, fun j => a⁻¹ * x j, hm, hc, fun y => ?_, rfl⟩
          have h1 := hcov (a * y)
          unfold TINT_DEF_00063_leftTranslate at h1 ⊢
          simpa [inv_mul_cancel_left, mul_inv_rev, mul_assoc] using h1
        · rintro ⟨m, c, x, hm, hc, hcov, rfl⟩
          refine ⟨m, c, fun j => a * x j, hm, hc, fun y => ?_, rfl⟩
          have h1 := hcov (a⁻¹ * y)
          unfold TINT_DEF_00063_leftTranslate at h1 ⊢
          simpa [mul_inv_rev, mul_assoc] using h1
      have h0iff : (∀ y, TINT_DEF_00063_leftTranslate a f y = 0) ↔ (∀ y, f y = 0) := by
        constructor
        · intro h y; simpa [TINT_DEF_00063_leftTranslate] using h (a * y)
        · intro h y; exact h (a⁻¹ * y)
      unfold TINT_DEF_00065_haarRatio
      simp only [h0iff, hset]
    have hhom : ∀ lam : ℝ, 0 < lam →
        TINT_DEF_00065_haarRatio (fun x => lam * f x) φ = lam * TINT_DEF_00065_haarRatio f φ := by
      intro lam hlam
      have h0iff : (∀ y, lam * f y = 0) ↔ (∀ y, f y = 0) := by
        constructor
        · intro h y; exact (mul_eq_zero.mp (h y)).resolve_left (ne_of_gt hlam)
        · intro h y; rw [h y, mul_zero]
      unfold TINT_DEF_00065_haarRatio
      by_cases hf0 : ∀ y, f y = 0
      · rw [if_pos (h0iff.mpr hf0), if_pos hf0, mul_zero]
      · rw [if_neg (mt h0iff.mp hf0), if_neg hf0]
        have hne1 := haarCoverSet_nonempty TG (cc_smul' TG.top hf lam)
          (fun x => mul_nonneg (le_of_lt hlam) (hfnn x)) hφ hφnn hφne
        have hne2 := haarCoverSet_nonempty TG hf hfnn hφ hφnn hφne
        refine le_antisymm ?_ ?_
        · rw [← div_le_iff₀' hlam]
          refine le_csInf hne2 ?_
          rintro S ⟨m, c, x, hm, hc, hcov, rfl⟩
          rw [div_le_iff₀' hlam]
          have hmem : lam * ∑ j : Fin m, c j ∈
              TINT_DEF_00065_HaarCoverSet (fun y => lam * f y) φ := by
            refine ⟨m, fun j => lam * c j, x, hm, fun j => mul_pos hlam (hc j), fun y => ?_,
              Finset.mul_sum _ _ _⟩
            calc lam * f y ≤ lam * ∑ j : Fin m, c j * TINT_DEF_00063_leftTranslate (x j) φ y :=
                  mul_le_mul_of_nonneg_left (hcov y) (le_of_lt hlam)
              _ = ∑ j : Fin m, (lam * c j) * TINT_DEF_00063_leftTranslate (x j) φ y := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          exact csInf_le (haarCoverSet_bddBelow _ _) hmem
        · refine le_csInf hne1 ?_
          rintro S ⟨m, c, x, hm, hc, hcov, rfl⟩
          have hmem : lam⁻¹ * ∑ j : Fin m, c j ∈ TINT_DEF_00065_HaarCoverSet f φ := by
            refine ⟨m, fun j => lam⁻¹ * c j, x, hm, fun j => mul_pos (inv_pos.mpr hlam) (hc j),
              fun y => ?_, Finset.mul_sum _ _ _⟩
            have h1 := mul_le_mul_of_nonneg_left (hcov y) (le_of_lt (inv_pos.mpr hlam))
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam), one_mul, Finset.mul_sum] at h1
            simpa [mul_assoc] using h1
          have hle := csInf_le (haarCoverSet_bddBelow f φ) hmem
          have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hlam)
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam), one_mul] at hmul
    have hmono : (∀ x, f x ≤ g x) →
        TINT_DEF_00065_haarRatio f φ ≤ TINT_DEF_00065_haarRatio g φ := by
      intro hfg
      by_cases hf0 : ∀ y, f y = 0
      · have h0 : TINT_DEF_00065_haarRatio f φ = 0 := by
          unfold TINT_DEF_00065_haarRatio; rw [if_pos hf0]
        rw [h0]; exact hnn hg hgnn hφ hφnn hφne
      · have hg0 : ¬ (∀ y, g y = 0) := by
          intro hg0; apply hf0; intro y
          exact le_antisymm ((hfg y).trans_eq (hg0 y)) (hfnn y)
        unfold TINT_DEF_00065_haarRatio
        rw [if_neg hf0, if_neg hg0]
        refine csInf_le_csInf (haarCoverSet_bddBelow f φ)
          (haarCoverSet_nonempty TG hg hgnn hφ hφnn hφne) ?_
        rintro S ⟨m, c, x, hm, hc, hcov, rfl⟩
        exact ⟨m, c, x, hm, hc, fun y => (hfg y).trans (hcov y), rfl⟩
    have hsubadd : TINT_DEF_00065_haarRatio (fun x => f x + g x) φ ≤
        TINT_DEF_00065_haarRatio f φ + TINT_DEF_00065_haarRatio g φ := by
      by_cases hf0 : ∀ y, f y = 0
      · have hEq : (fun x => f x + g x) = g := funext fun y => by rw [hf0 y, zero_add]
        have h0 : TINT_DEF_00065_haarRatio f φ = 0 := by
          unfold TINT_DEF_00065_haarRatio; rw [if_pos hf0]
        rw [hEq, h0, zero_add]
      · by_cases hg0 : ∀ y, g y = 0
        · have hEq : (fun x => f x + g x) = f := funext fun y => by rw [hg0 y, add_zero]
          have h0 : TINT_DEF_00065_haarRatio g φ = 0 := by
            unfold TINT_DEF_00065_haarRatio; rw [if_pos hg0]
          rw [hEq, h0, add_zero]
        · have hcov_sum : ∀ S₁ ∈ TINT_DEF_00065_HaarCoverSet f φ,
              ∀ S₂ ∈ TINT_DEF_00065_HaarCoverSet g φ,
              TINT_DEF_00065_haarRatio (fun x => f x + g x) φ ≤ S₁ + S₂ := by
            rintro S₁ ⟨m, c, x, hm, hc, hcov1, rfl⟩ S₂ ⟨p, d, y, hp, hd, hcov2, rfl⟩
            let C : Fin (m + p) → ℝ := Fin.append c d
            let Z : Fin (m + p) → G := Fin.append x y
            have hmp : 0 < m + p := Nat.add_pos_left hm p
            have hCpos : ∀ idx, 0 < C idx := fun idx =>
              Fin.addCases (fun i => by simpa [C] using hc i)
                (fun j => by simpa [C] using hd j) idx
            have hsum_eq : ∑ idx : Fin (m + p), C idx =
                (∑ i : Fin m, c i) + (∑ j : Fin p, d j) := by
              rw [Fin.sum_univ_add]
              congr 1 <;> (refine Finset.sum_congr rfl fun k _ => ?_; simp [C])
            have hcov3 : ∀ z, f z + g z ≤
                ∑ idx : Fin (m + p), C idx * TINT_DEF_00063_leftTranslate (Z idx) φ z := by
              intro z
              rw [Fin.sum_univ_add]
              have h1 : ∑ i : Fin m, C (Fin.castAdd p i) *
                  TINT_DEF_00063_leftTranslate (Z (Fin.castAdd p i)) φ z =
                  ∑ i : Fin m, c i * TINT_DEF_00063_leftTranslate (x i) φ z :=
                Finset.sum_congr rfl fun i _ => by simp [C, Z]
              have h2 : ∑ j : Fin p, C (Fin.natAdd m j) *
                  TINT_DEF_00063_leftTranslate (Z (Fin.natAdd m j)) φ z =
                  ∑ j : Fin p, d j * TINT_DEF_00063_leftTranslate (y j) φ z :=
                Finset.sum_congr rfl fun j _ => by simp [C, Z]
              rw [h1, h2]
              exact add_le_add (hcov1 z) (hcov2 z)
            rw [← hsum_eq]
            exact haarRatio_le_of_cover hmp hCpos hcov3
          have hstep1 : ∀ S₁ ∈ TINT_DEF_00065_HaarCoverSet f φ,
              TINT_DEF_00065_haarRatio (fun x => f x + g x) φ - S₁ ≤
                TINT_DEF_00065_haarRatio g φ := by
            intro S₁ hS₁
            conv_rhs => unfold TINT_DEF_00065_haarRatio; rw [if_neg hg0]
            refine le_csInf (haarCoverSet_nonempty TG hg hgnn hφ hφnn hφne) fun S₂ hS₂ => ?_
            linarith [hcov_sum S₁ hS₁ S₂ hS₂]
          have hstep2 : TINT_DEF_00065_haarRatio (fun x => f x + g x) φ -
              TINT_DEF_00065_haarRatio g φ ≤ TINT_DEF_00065_haarRatio f φ := by
            conv_rhs => unfold TINT_DEF_00065_haarRatio; rw [if_neg hf0]
            refine le_csInf (haarCoverSet_nonempty TG hf hfnn hφ hφnn hφne) fun S₁ hS₁ => ?_
            linarith [hstep1 S₁ hS₁]
          linarith
    refine ⟨fun a => ⟨hinv a, by unfold TINT_DEF_00065_normHaarRatio; rw [hinv a]⟩,
      fun lam hlam => ⟨hhom lam hlam, by unfold TINT_DEF_00065_normHaarRatio; rw [hhom lam hlam, mul_div_assoc]⟩,
      fun hfg => ⟨hmono hfg, div_le_div_of_nonneg_right (hmono hfg) (le_of_lt hf₀p)⟩,
      ⟨hsubadd, by
        unfold TINT_DEF_00065_normHaarRatio
        rw [← add_div]
        exact div_le_div_of_nonneg_right hsubadd (le_of_lt hf₀p)⟩,
      by unfold TINT_DEF_00065_normHaarRatio TINT_DEF_00065_haarRatio; simp,
      by unfold TINT_DEF_00065_normHaarRatio; exact div_self (ne_of_gt hf₀p)⟩
  · intro f g φ hf hfnn hg hgnn hgne hφ hφnn hφne
    have hf₀p := hf₀_pos hφ hφnn hφne
    refine ⟨hsubmul hf hfnn hg hgnn hgne hφ hφnn hφne,
      div_nonneg (hnn hf hfnn hφ hφnn hφne) (le_of_lt hf₀p), ?_, ?_⟩
    · unfold TINT_DEF_00065_normHaarRatio
      rw [div_le_iff₀ hf₀p]
      exact hsubmul hf hfnn hf₀ hf₀nn hf₀ne hφ hφnn hφne
    · intro hfne
      have hf₀f_pos : 0 < TINT_DEF_00065_haarRatio f₀ f :=
        (hlower hf₀ hf₀nn hf₀ne hf hfnn hfne).choose_spec.choose_spec.2.2.2.2
      have h1 := hsubmul hf₀ hf₀nn hf hfnn hfne hφ hφnn hφne
      unfold TINT_DEF_00065_normHaarRatio
      rw [le_div_iff₀ hf₀p, inv_mul_le_iff₀ hf₀f_pos]
      exact h1

/-! ### `TINT-LEM-00025` (§17.4.3, `DC`): Lema de casi-aditividad de Cartan–Weil -/

/-- `TINT-LEM-00025` (`DC`, §17.4.3): Lema de casi-aditividad de Cartan–Weil. -/
theorem TINT_LEM_00025_cartan_weil_quasi_additivity {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    {f₀ f₁ f₂ : G → ℝ}
    (hf₀ : TINT_DEF_00060_IsCc TG.top f₀) (hf₀nn : ∀ x, 0 ≤ f₀ x) (hf₀ne : ∃ x, 0 < f₀ x)
    (hf₁ : TINT_DEF_00060_IsCc TG.top f₁) (hf₁nn : ∀ x, 0 ≤ f₁ x)
    (hf₂ : TINT_DEF_00060_IsCc TG.top f₂) (hf₂nn : ∀ x, 0 ≤ f₂ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set G, TG.top.IsOpen V ∧ (1 : G) ∈ V ∧ TINT_DEF_00063_IsSymmetric V ∧
      ∀ φ : G → ℝ, TINT_DEF_00060_IsCc TG.top φ → (∀ x, 0 ≤ φ x) → (∃ x, 0 < φ x) →
        TINT_DEF_00060_supp TG.top φ ⊆ V →
        TINT_DEF_00065_normHaarRatio f₀ φ f₁ + TINT_DEF_00065_normHaarRatio f₀ φ f₂ ≤
          TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f₁ x + f₂ x) + ε := by
  classical
  have hprops := TINT_LEM_00024_haarRatio_props TG hf₀ hf₀nn hf₀ne
  let K : Set G := TINT_DEF_00060_supp TG.top f₁ ∪ TINT_DEF_00060_supp TG.top f₂
  have hKc : TINT_DEF_00060_IsCompact TG.top K := isCompact_union TG.top hf₁.2 hf₂.2
  obtain ⟨ψ, hKψ, _⟩ :=
    TINT_LEM_00023_lch_urysohn TG.top hLCH hKc TG.top.isOpen_univ (Set.subset_univ K)
  have hψcc : TINT_DEF_00060_IsCc TG.top ψ := hKψ.1
  have hψnn : ∀ x, 0 ≤ ψ x := fun x => (hKψ.2.1 x).1
  have hf12cc : TINT_DEF_00060_IsCc TG.top (fun x => f₁ x + f₂ x) := cc_add' TG.top hf₁ hf₂
  have hf12nn : ∀ x, 0 ≤ f₁ x + f₂ x := fun x => add_nonneg (hf₁nn x) (hf₂nn x)
  have hr12_nn : 0 ≤ TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀ :=
    (hprops.1 hf12cc hf12nn hf₀ hf₀nn hf₀ne).2.1
  have hrψ_nn : 0 ≤ TINT_DEF_00065_haarRatio ψ f₀ :=
    (hprops.1 hψcc hψnn hf₀ hf₀nn hf₀ne).2.1
  let η : ℝ := ε / (4 * (TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀ + 1))
  have hηpos : 0 < η := by dsimp only [η]; positivity
  let δ : ℝ := ε / (2 * (1 + 2 * η) * (TINT_DEF_00065_haarRatio ψ f₀ + 1))
  have hδpos : 0 < δ := by dsimp only [δ]; positivity
  let Fδ : G → ℝ := fun x => f₁ x + f₂ x + δ * ψ x
  have hFδcc : TINT_DEF_00060_IsCc TG.top Fδ :=
    cc_add' TG.top hf12cc (cc_smul' TG.top hψcc δ)
  have hFδnn : ∀ x, 0 ≤ Fδ x := fun x =>
    add_nonneg (hf12nn x) (mul_nonneg (le_of_lt hδpos) (hψnn x))
  let h₁ : G → ℝ := fun x => if 0 < Fδ x then f₁ x / Fδ x else 0
  let h₂ : G → ℝ := fun x => if 0 < Fδ x then f₂ x / Fδ x else 0
  have hdiv_cc : ∀ {f : G → ℝ} (hf : TINT_DEF_00060_IsCc TG.top f)
      (hsubK : TINT_DEF_00060_supp TG.top f ⊆ K),
      TINT_DEF_00060_IsCc TG.top (fun x => if 0 < Fδ x then f x / Fδ x else 0) := by
    intro f hf hsubK
    let g : G → ℝ := fun x => if 0 < Fδ x then f x / Fδ x else 0
    have hcont : TINT_DEF_00060_IsContinuousReal TG.top g := by
      rw [isContinuousReal_iff_nhds]
      intro x γ hγ
      by_cases hxU1 : 0 < Fδ x
      · -- Continuidad de `f / Fδ` en un entorno de `x` dentro de `{Fδ > 0}`
        have hU1o : TG.top.IsOpen (Fδ ⁻¹' { r : ℝ | 0 < r }) := hFδcc.1 _ (isRealOpen_Ioi 0)
        have hFhalf : TG.top.IsOpen (Fδ ⁻¹' { r : ℝ | Fδ x / 2 < r }) :=
          hFδcc.1 _ (isRealOpen_Ioi (Fδ x / 2))
        have hxFhalf : x ∈ Fδ ⁻¹' { r : ℝ | Fδ x / 2 < r } := by
          show Fδ x / 2 < Fδ x; linarith
        let M_f : ℝ := |f x| + 1
        let d0 : ℝ := Fδ x / 2
        have hd0 : 0 < d0 := by dsimp only [d0]; linarith
        let ρ : ℝ := min (γ * d0 * Fδ x / (2 * (Fδ x + M_f))) (d0 / 2)
        have hρ : 0 < ρ := by
          dsimp only [ρ, M_f, d0]
          exact lt_min (by positivity) (by linarith)
        obtain ⟨W₁, hW₁o, hxW₁, hW₁f⟩ := (isContinuousReal_iff_nhds TG.top f).mp hf.1 x ρ hρ
        obtain ⟨W₂, hW₂o, hxW₂, hW₂F⟩ := (isContinuousReal_iff_nhds TG.top Fδ).mp hFδcc.1 x ρ hρ
        let W : Set G := W₁ ∩ W₂ ∩ (Fδ ⁻¹' { r : ℝ | Fδ x / 2 < r })
        refine ⟨W, TG.top.isOpen_inter (TG.top.isOpen_inter hW₁o hW₂o) hFhalf,
          ⟨⟨hxW₁, hxW₂⟩, hxFhalf⟩, fun y hy => ?_⟩
        have hyFpos : 0 < Fδ y := lt_trans hd0 hy.2
        have hgy : g y = f y / Fδ y := if_pos hyFpos
        have hgx : g x = f x / Fδ x := if_pos hxU1
        rw [hgy, hgx]
        have hdiff : f y / Fδ y - f x / Fδ x =
            ((f y - f x) * Fδ x + f x * (Fδ x - Fδ y)) / (Fδ y * Fδ x) := by
          field_simp [ne_of_gt hyFpos, ne_of_gt hxU1]; ring
        rw [hdiff, abs_div, abs_of_pos (mul_pos hyFpos hxU1)]
        have hnum : |(f y - f x) * Fδ x + f x * (Fδ x - Fδ y)| ≤
            ρ * (Fδ x + M_f) := by
          have h1 : |f y - f x| < ρ := hW₁f y hy.1.1
          have h2 : |Fδ x - Fδ y| < ρ := by rw [abs_sub_comm]; exact hW₂F y hy.1.2
          calc |(f y - f x) * Fδ x + f x * (Fδ x - Fδ y)|
              ≤ |(f y - f x) * Fδ x| + |f x * (Fδ x - Fδ y)| := abs_add_le _ _
            _ = |f y - f x| * Fδ x + |f x| * |Fδ x - Fδ y| := by
                rw [abs_mul, abs_mul, abs_of_pos hxU1]
            _ ≤ ρ * Fδ x + M_f * ρ := by
                have ha := mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt hxU1)
                have hb : |f x| * |Fδ x - Fδ y| ≤ M_f * ρ := by
                  have hle1 : |f x| ≤ M_f := by dsimp only [M_f]; linarith
                  exact mul_le_mul hle1 (le_of_lt h2) (abs_nonneg _) (by dsimp only [M_f]; positivity)
                linarith
            _ = ρ * (Fδ x + M_f) := by ring
        have hden : d0 * Fδ x < Fδ y * Fδ x := mul_lt_mul_of_pos_right hy.2 hxU1
        have hρle : ρ ≤ γ * d0 * Fδ x / (2 * (Fδ x + M_f)) := min_le_left _ _
        have hstep : ρ * (Fδ x + M_f) ≤ γ * d0 * Fδ x / 2 := by
          have hposS : 0 < Fδ x + M_f := by dsimp only [M_f]; positivity
          have := mul_le_mul_of_nonneg_right hρle (le_of_lt hposS)
          calc ρ * (Fδ x + M_f)
              ≤ (γ * d0 * Fδ x / (2 * (Fδ x + M_f))) * (Fδ x + M_f) := this
            _ = γ * d0 * Fδ x / 2 := by field_simp
        rw [div_lt_iff₀ (mul_pos hyFpos hxU1)]
        have hgamma : γ * (d0 * Fδ x) < γ * (Fδ y * Fδ x) := mul_lt_mul_of_pos_left hden hγ
        nlinarith [mul_pos hγ (mul_pos hd0 hxU1)]
      · -- `x ∉ K`, luego `x ∈ Kᶜ` abierto donde `f ≡ 0` y `g ≡ 0`
        have hxnotK : x ∉ K := fun hxK => by
          have hψ1 : ψ x = 1 := hKψ.2.2 x hxK
          have hpos : 0 < Fδ x := by
            dsimp only [Fδ]; rw [hψ1, mul_one]; linarith [hf12nn x]
          exact hxU1 hpos
        have hKco : TG.top.IsOpen Kᶜ :=
          (TINT_PRO_00070_compact_closed_and_extrema TG.top).1 hLCH.1 hKc
        refine ⟨Kᶜ, hKco, hxnotK, fun y hy => ?_⟩
        have hfy : f y = 0 := by
          by_contra hne; exact hy (hsubK (subset_closure TG.top _ hne))
        have hfx : f x = 0 := by
          by_contra hne; exact hxnotK (hsubK (subset_closure TG.top _ hne))
        have hgy : g y = 0 := by dsimp only [g]; rw [hfy, zero_div]; simp
        have hgx : g x = 0 := by dsimp only [g]; rw [hfx, zero_div]; simp
        simpa [hgy, hgx] using hγ
    refine ⟨hcont, ?_⟩
    have hsuppsub : TINT_DEF_00060_supp TG.top g ⊆ K := by
      refine closure_minimal TG.top (fun x hx => ?_)
        ((TINT_PRO_00070_compact_closed_and_extrema TG.top).1 hLCH.1 hKc)
      by_contra hxK
      have hfx : f x = 0 := by
        by_contra hne; exact hxK (hsubK (subset_closure TG.top _ hne))
      apply hx; dsimp only [g]; rw [hfx, zero_div]; simp
    exact (TINT_PRO_00070_compact_closed_and_extrema TG.top).2.1 hKc (isClosed_closure TG.top _) hsuppsub
  have hh₁cc : TINT_DEF_00060_IsCc TG.top h₁ := hdiv_cc hf₁ Set.subset_union_left
  have hh₂cc : TINT_DEF_00060_IsCc TG.top h₂ := hdiv_cc hf₂ Set.subset_union_right
  have hf₁_eq : ∀ x, f₁ x = h₁ x * Fδ x := fun x => by
    dsimp only [h₁]
    by_cases hpos : 0 < Fδ x
    · rw [if_pos hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]
    · rw [if_neg hpos, zero_mul]
      have hF0 : Fδ x = 0 := le_antisymm (le_of_not_gt hpos) (hFδnn x)
      have hsum0 : f₁ x + f₂ x + δ * ψ x = 0 := hF0
      linarith [hf₁nn x, hf₂nn x, mul_nonneg (le_of_lt hδpos) (hψnn x)]
  have hf₂_eq : ∀ x, f₂ x = h₂ x * Fδ x := fun x => by
    dsimp only [h₂]
    by_cases hpos : 0 < Fδ x
    · rw [if_pos hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]
    · rw [if_neg hpos, zero_mul]
      have hF0 : Fδ x = 0 := le_antisymm (le_of_not_gt hpos) (hFδnn x)
      have hsum0 : f₁ x + f₂ x + δ * ψ x = 0 := hF0
      linarith [hf₁nn x, hf₂nn x, mul_nonneg (le_of_lt hδpos) (hψnn x)]
  have hh12_le1 : ∀ x, h₁ x + h₂ x ≤ 1 := fun x => by
    dsimp only [h₁, h₂]
    by_cases hpos : 0 < Fδ x
    · rw [if_pos hpos, if_pos hpos, ← add_div, div_le_one hpos]
      dsimp only [Fδ]; linarith [mul_nonneg (le_of_lt hδpos) (hψnn x)]
    · rw [if_neg hpos, if_neg hpos]; norm_num
  have hh₁nn : ∀ x, 0 ≤ h₁ x := fun x => by
    dsimp only [h₁]; split_ifs with hpos
    · exact div_nonneg (hf₁nn x) (le_of_lt hpos)
    · exact le_rfl
  have hh₂nn : ∀ x, 0 ≤ h₂ x := fun x => by
    dsimp only [h₂]; split_ifs with hpos
    · exact div_nonneg (hf₂nn x) (le_of_lt hpos)
    · exact le_rfl
  obtain ⟨V₁, hV₁o, h1V₁, hV₁s, hV₁R, _⟩ := TINT_PRO_00076_cc_uniform_continuity TG hh₁cc hηpos
  obtain ⟨V₂, hV₂o, h1V₂, hV₂s, hV₂R, _⟩ := TINT_PRO_00076_cc_uniform_continuity TG hh₂cc hηpos
  let V : Set G := V₁ ∩ V₂
  have hVo : TG.top.IsOpen V := TG.top.isOpen_inter hV₁o hV₂o
  have h1V : (1 : G) ∈ V := ⟨h1V₁, h1V₂⟩
  have hVs : TINT_DEF_00063_IsSymmetric V := by
    ext x
    have s1 := Set.ext_iff.mp hV₁s x
    have s2 := Set.ext_iff.mp hV₂s x
    simp only [V, TINT_DEF_00063_setInv, Set.mem_inter_iff, Set.mem_setOf_eq] at s1 s2 ⊢
    tauto
  refine ⟨V, hVo, h1V, hVs, fun φ hφ hφnn hφne hsuppV => ?_⟩
  have hratio_le : TINT_DEF_00065_haarRatio f₁ φ + TINT_DEF_00065_haarRatio f₂ φ ≤
      (1 + 2 * η) * TINT_DEF_00065_haarRatio Fδ φ := by
    by_cases hF0 : ∀ y, Fδ y = 0
    · have hf10 : ∀ y, f₁ y = 0 := fun y => by
        have := hF0 y; dsimp only [Fδ] at this
        linarith [hf₁nn y, hf₂nn y, mul_nonneg (le_of_lt hδpos) (hψnn y)]
      have hf20 : ∀ y, f₂ y = 0 := fun y => by
        have := hF0 y; dsimp only [Fδ] at this
        linarith [hf₁nn y, hf₂nn y, mul_nonneg (le_of_lt hδpos) (hψnn y)]
      unfold TINT_DEF_00065_haarRatio
      rw [if_pos hf10, if_pos hf20, if_pos hF0]; norm_num
    · have h12η : 0 < 1 + 2 * η := by linarith
      rw [← div_le_iff₀' h12η]
      unfold TINT_DEF_00065_haarRatio
      rw [if_neg hF0]
      refine le_csInf (haarCoverSet_nonempty TG hFδcc hFδnn hφ hφnn hφne) ?_
      rintro S ⟨m, c, x, hm, hc, hcov, rfl⟩
      rw [div_le_iff₀' h12η]
      have hcov_h1 : ∀ y, f₁ y ≤ ∑ i : Fin m,
          (c i * (h₁ (x i) + η)) * TINT_DEF_00063_leftTranslate (x i) φ y := fun y => by
        calc f₁ y = h₁ y * Fδ y := hf₁_eq y
          _ ≤ h₁ y * ∑ i : Fin m, c i * TINT_DEF_00063_leftTranslate (x i) φ y :=
              mul_le_mul_of_nonneg_left (hcov y) (hh₁nn y)
          _ = ∑ i : Fin m, c i * h₁ y * TINT_DEF_00063_leftTranslate (x i) φ y := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i : Fin m, (c i * (h₁ (x i) + η)) * TINT_DEF_00063_leftTranslate (x i) φ y := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hφi : TINT_DEF_00063_leftTranslate (x i) φ y = 0
              · rw [hφi, mul_zero, mul_zero]
              · have hmemV : (x i)⁻¹ * y ∈ V :=
                  hsuppV (subset_closure TG.top _ hφi)
                have hosc := hV₁R y (x i) hmemV.1
                have hle : h₁ y ≤ h₁ (x i) + η := by linarith [(abs_lt.mp hosc).2]
                have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt (hc i))
                exact mul_le_mul_of_nonneg_right h1 (hφnn _)
      have hcov_h2 : ∀ y, f₂ y ≤ ∑ i : Fin m,
          (c i * (h₂ (x i) + η)) * TINT_DEF_00063_leftTranslate (x i) φ y := fun y => by
        calc f₂ y = h₂ y * Fδ y := hf₂_eq y
          _ ≤ h₂ y * ∑ i : Fin m, c i * TINT_DEF_00063_leftTranslate (x i) φ y :=
              mul_le_mul_of_nonneg_left (hcov y) (hh₂nn y)
          _ = ∑ i : Fin m, c i * h₂ y * TINT_DEF_00063_leftTranslate (x i) φ y := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i : Fin m, (c i * (h₂ (x i) + η)) * TINT_DEF_00063_leftTranslate (x i) φ y := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hφi : TINT_DEF_00063_leftTranslate (x i) φ y = 0
              · rw [hφi, mul_zero, mul_zero]
              · have hmemV : (x i)⁻¹ * y ∈ V :=
                  hsuppV (subset_closure TG.top _ hφi)
                have hosc := hV₂R y (x i) hmemV.2
                have hle : h₂ y ≤ h₂ (x i) + η := by linarith [(abs_lt.mp hosc).2]
                have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt (hc i))
                exact mul_le_mul_of_nonneg_right h1 (hφnn _)
      have hr1 := haarRatio_le_of_cover hm (fun i => mul_pos (hc i) (by linarith [hh₁nn (x i)])) hcov_h1
      have hr2 := haarRatio_le_of_cover hm (fun i => mul_pos (hc i) (by linarith [hh₂nn (x i)])) hcov_h2
      have hsum : (∑ i : Fin m, c i * (h₁ (x i) + η)) + (∑ i : Fin m, c i * (h₂ (x i) + η)) ≤
          (1 + 2 * η) * ∑ i : Fin m, c i := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have := hh12_le1 (x i)
        nlinarith [hc i]
      exact (add_le_add hr1 hr2).trans hsum
  have hf₀p : 0 < TINT_DEF_00065_haarRatio f₀ φ :=
    (hprops.1 hf₀ hf₀nn hφ hφnn hφne).2.2.2
  have hI_le : TINT_DEF_00065_normHaarRatio f₀ φ f₁ + TINT_DEF_00065_normHaarRatio f₀ φ f₂ ≤
      (1 + 2 * η) * TINT_DEF_00065_normHaarRatio f₀ φ Fδ := by
    unfold TINT_DEF_00065_normHaarRatio
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hratio_le (le_of_lt hf₀p)
  have hsub := (hprops.2.1 hf12cc hf12nn (cc_smul' TG.top hψcc δ)
    (fun x => mul_nonneg (le_of_lt hδpos) (hψnn x)) hφ hφnn hφne).2.2.2.1.2
  have hhom := (hprops.2.1 hψcc hψnn hψcc hψnn hφ hφnn hφne).2.1 δ hδpos
  have hub12 := (hprops.2.2 hf12cc hf12nn hf₀ hf₀nn hf₀ne hφ hφnn hφne).2.2.1
  have hubψ := (hprops.2.2 hψcc hψnn hf₀ hf₀nn hf₀ne hφ hφnn hφne).2.2.1
  have hterm1 : 2 * η * TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f₁ x + f₂ x) ≤ ε / 2 := by
    have h1 : 2 * η * TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f₁ x + f₂ x) ≤
        2 * η * TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀ :=
      mul_le_mul_of_nonneg_left hub12 (by positivity)
    have h2 : 2 * η * TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀ ≤ ε / 2 := by
      dsimp only [η]
      have hd : 0 < TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀ + 1 := by linarith
      have hfrac : TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀ /
          (TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀ + 1) ≤ 1 := by
        rw [div_le_one hd]; linarith
      calc 2 * (ε / (4 * (TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀ + 1))) *
              TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀
          = (ε / 2) * (TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀ /
              (TINT_DEF_00065_haarRatio (fun x => f₁ x + f₂ x) f₀ + 1)) := by
              field_simp; ring
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hfrac (by linarith)
        _ = ε / 2 := mul_one _
    exact h1.trans h2
  have hterm2 : (1 + 2 * η) * δ * TINT_DEF_00065_normHaarRatio f₀ φ ψ ≤ ε / 2 := by
    have h1 : (1 + 2 * η) * δ * TINT_DEF_00065_normHaarRatio f₀ φ ψ ≤
        (1 + 2 * η) * δ * TINT_DEF_00065_haarRatio ψ f₀ :=
      mul_le_mul_of_nonneg_left hubψ (by positivity)
    have h2 : (1 + 2 * η) * δ * TINT_DEF_00065_haarRatio ψ f₀ ≤ ε / 2 := by
      dsimp only [δ]
      have hd : 0 < TINT_DEF_00065_haarRatio ψ f₀ + 1 := by linarith
      have h12η : (1 + 2 * η) ≠ 0 := by linarith
      have hfrac : TINT_DEF_00065_haarRatio ψ f₀ / (TINT_DEF_00065_haarRatio ψ f₀ + 1) ≤ 1 := by
        rw [div_le_one hd]; linarith
      calc (1 + 2 * η) * (ε / (2 * (1 + 2 * η) * (TINT_DEF_00065_haarRatio ψ f₀ + 1))) *
              TINT_DEF_00065_haarRatio ψ f₀
          = (ε / 2) * (TINT_DEF_00065_haarRatio ψ f₀ / (TINT_DEF_00065_haarRatio ψ f₀ + 1)) := by
              field_simp
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hfrac (by linarith)
        _ = ε / 2 := mul_one _
    exact h1.trans h2
  have hFδ_step : TINT_DEF_00065_normHaarRatio f₀ φ Fδ ≤
      TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f₁ x + f₂ x) +
        δ * TINT_DEF_00065_normHaarRatio f₀ φ ψ := by
    calc TINT_DEF_00065_normHaarRatio f₀ φ Fδ
        ≤ TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f₁ x + f₂ x) +
            TINT_DEF_00065_normHaarRatio f₀ φ (fun x => δ * ψ x) := hsub
      _ = TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f₁ x + f₂ x) +
            δ * TINT_DEF_00065_normHaarRatio f₀ φ ψ := by rw [hhom.2]
  have hI_exp : (1 + 2 * η) * TINT_DEF_00065_normHaarRatio f₀ φ Fδ ≤
      TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f₁ x + f₂ x) +
        2 * η * TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f₁ x + f₂ x) +
        (1 + 2 * η) * δ * TINT_DEF_00065_normHaarRatio f₀ φ ψ := by
    have := mul_le_mul_of_nonneg_left hFδ_step (show 0 ≤ 1 + 2 * η by linarith)
    linarith
  linarith

/-! ### Auxiliares para `TINT-THM-00090` (bisección determinista + extensión lineal) -/

/-- Extensión lineal de un funcional aditivo, homogéneo positivo e invariante sobre `C_c(G)⁺` a
una medida de Haar izquierda sobre `(G, ℬ(G))`. -/
private lemma leftHaar_of_positive_cone_functional {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    (I : (G → ℝ) → ℝ)
    {f₀ : G → ℝ} (hf₀ : TINT_DEF_00060_IsCc TG.top f₀) (hf₀nn : ∀ x, 0 ≤ f₀ x)
    (hI_nn : ∀ f, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) → 0 ≤ I f)
    (hI_zero : I (fun _ => 0) = 0)
    (hI_f₀ : I f₀ = 1)
    (hI_add : ∀ f g, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      TINT_DEF_00060_IsCc TG.top g → (∀ x, 0 ≤ g x) →
      I (fun x => f x + g x) = I f + I g)
    (hI_smul : ∀ f, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      ∀ lam : ℝ, 0 < lam → I (fun x => lam * f x) = lam * I f)
    (hI_inv : ∀ a f, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      I (TINT_DEF_00063_leftTranslate a f) = I f) :
    ∃ μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top),
      TINT_DEF_00064_IsLeftHaarMeasure TG μ := by
  let Λ : (G → ℝ) → ℝ := fun f => I (fun x => max (f x) 0) - I (fun x => max (-f x) 0)
  have hΛ_sub : ∀ {g₁ g₂ : G → ℝ}, TINT_DEF_00060_IsCc TG.top g₁ → (∀ x, 0 ≤ g₁ x) →
      TINT_DEF_00060_IsCc TG.top g₂ → (∀ x, 0 ≤ g₂ x) →
      Λ (fun x => g₁ x - g₂ x) = I g₁ - I g₂ := by
    intro g₁ g₂ hg₁ hg₁nn hg₂ hg₂nn
    let f : G → ℝ := fun x => g₁ x - g₂ x
    have hf : TINT_DEF_00060_IsCc TG.top f := by
      have := cc_linear' TG.top hg₁ hg₂ 1 (-1)
      simpa [f, sub_eq_add_neg] using this
    have hbal : (fun x => max (f x) 0 + g₂ x) = fun x => max (-f x) 0 + g₁ x := by
      ext x; dsimp only [f]
      rcases le_total (g₂ x) (g₁ x) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have h1 := hI_add (fun x => max (f x) 0) g₂ (cc_posPart' TG.top hf) (fun _ => le_max_right _ _)
      hg₂ hg₂nn
    have h2 := hI_add (fun x => max (-f x) 0) g₁ (cc_negPart' TG.top hf) (fun _ => le_max_right _ _)
      hg₁ hg₁nn
    rw [hbal] at h1
    dsimp only [Λ, f]; linarith
  have hΛ_on_pos : ∀ {f : G → ℝ}, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      Λ f = I f := by
    intro f hf hfnn
    have hp : (fun x => max (f x) 0) = f := funext fun x => max_eq_left (hfnn x)
    have hn : (fun x => max (-f x) 0) = fun _ => 0 :=
      funext fun x => max_eq_right (by linarith [hfnn x])
    dsimp only [Λ]; rw [hp, hn, hI_zero, sub_zero]
  have hΛ_add : ∀ {f g : G → ℝ}, TINT_DEF_00060_IsCc TG.top f → TINT_DEF_00060_IsCc TG.top g →
      Λ (fun x => f x + g x) = Λ f + Λ g := by
    intro f g hf hg
    have hfg : (fun x => f x + g x) =
        fun x => (max (f x) 0 + max (g x) 0) - (max (-f x) 0 + max (-g x) 0) := by
      ext x
      have h1 : max (f x) 0 - max (-f x) 0 = f x := by
        rcases le_total (f x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      have h2 : max (g x) 0 - max (-g x) 0 = g x := by
        rcases le_total (g x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      linarith
    rw [hfg, hΛ_sub (cc_add' TG.top (cc_posPart' TG.top hf) (cc_posPart' TG.top hg))
      (fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _))
      (cc_add' TG.top (cc_negPart' TG.top hf) (cc_negPart' TG.top hg))
      (fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _)),
      hI_add _ _ (cc_posPart' TG.top hf) (fun _ => le_max_right _ _)
        (cc_posPart' TG.top hg) (fun _ => le_max_right _ _),
      hI_add _ _ (cc_negPart' TG.top hf) (fun _ => le_max_right _ _)
        (cc_negPart' TG.top hg) (fun _ => le_max_right _ _)]
    dsimp only [Λ]; ring
  have hΛ_smul : ∀ {f : G → ℝ}, TINT_DEF_00060_IsCc TG.top f → ∀ α : ℝ,
      Λ (fun x => α * f x) = α * Λ f := by
    intro f hf α
    rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · have hp : 0 < -α := neg_pos.mpr hneg
      have hp_eq : (fun x => max (α * f x) 0) = fun x => (-α) * max (-f x) 0 := by
        ext x
        rcases le_total (f x) 0 with h | h
        · rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hneg) h),
            max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) h),
            max_eq_right (neg_nonpos.mpr h), mul_zero]
      have hn_eq : (fun x => max (-(α * f x)) 0) = fun x => (-α) * max (f x) 0 := by
        ext x
        rcases le_total (f x) 0 with h | h
        · rw [max_eq_right (by nlinarith), max_eq_right h, mul_zero]
        · rw [max_eq_left (by nlinarith), max_eq_left h]; ring
      dsimp only [Λ]
      rw [hp_eq, hn_eq,
        hI_smul _ (cc_negPart' TG.top hf) (fun _ => le_max_right _ _) (-α) hp,
        hI_smul _ (cc_posPart' TG.top hf) (fun _ => le_max_right _ _) (-α) hp]
      ring
    · simp only [zero_mul]
      rw [hΛ_on_pos (cc_zero' TG.top) (fun _ => le_rfl), hI_zero]
    · have hp_eq : (fun x => max (α * f x) 0) = fun x => α * max (f x) 0 := by
        ext x
        rcases le_total (f x) 0 with h | h
        · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) h),
            max_eq_right h, mul_zero]
        · rw [max_eq_left (mul_nonneg (le_of_lt hpos) h), max_eq_left h]
      have hn_eq : (fun x => max (-(α * f x)) 0) = fun x => α * max (-f x) 0 := by
        ext x
        rcases le_total (f x) 0 with h | h
        · rw [max_eq_left (by nlinarith), max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_right (by nlinarith), max_eq_right (neg_nonpos.mpr h), mul_zero]
      dsimp only [Λ]
      rw [hp_eq, hn_eq,
        hI_smul _ (cc_posPart' TG.top hf) (fun _ => le_max_right _ _) α hpos,
        hI_smul _ (cc_negPart' TG.top hf) (fun _ => le_max_right _ _) α hpos]
      ring
  have hΛ_pos : TINT_THM_00086_IsPositiveCcFunctional TG.top Λ := by
    refine ⟨fun f g hf hg α β => ?_, fun f hf hfnn => ?_⟩
    · rw [hΛ_add (cc_smul' TG.top hf α) (cc_smul' TG.top hg β), hΛ_smul hf α, hΛ_smul hg β]
    · rw [hΛ_on_pos hf hfnn]; exact hI_nn f hf hfnn
  have hrmk := TINT_THM_00086_rmk_positive_representation TG.top hLCH Λ hΛ_pos
  let μ := TINT_THM_00086_rmkBorelMeasure TG.top hLCH Λ hΛ_pos
  have hR : TINT_DEF_00061_IsRadonMeasure TG.top μ := hrmk.2.1
  have hrep : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
      L1IntegrableR μ f ∧ l1IntegralR μ f = Λ f := hrmk.2.2.1
  have hnonnull : ∃ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μ E ≠ 0 := by
    refine ⟨Set.univ, (TINT_DEF_00061_borelSigmaTop TG.top).univ_mem, fun hμ0 => ?_⟩
    have hf₀_int : l1IntegralR μ f₀ = 1 := (hrep f₀ hf₀).2.trans ((hΛ_on_pos hf₀ hf₀nn).trans hI_f₀)
    have hnn0 : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (f₀ x)) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      refine nnSup_le ?_
      rintro _ ⟨s, _, rfl⟩
      unfold TINT_DEF_00025_simpleIntegral
      have hsum0 : ∑ c ∈ s.canonicalValues, ofReal c * μ (s.fiber c) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        have hle : μ (s.fiber c) ≤ μ Set.univ :=
          (TINT_PRO_00026_mono_and_sdiff μ (s.fiber_measurable c)
            (TINT_DEF_00061_borelSigmaTop TG.top).univ_mem (Set.subset_univ _)).2.1
        rw [hμ0] at hle
        rw [le_antisymm hle (zero_le _), mul_zero]
      rw [hsum0]
    rw [l1IntegralR_of_nonneg μ hf₀nn, hnn0] at hf₀_int
    norm_num [TINT_DEF_00015_NNExtReal.toReal] at hf₀_int
  have hleft_int : ∀ (a : G) (f : G → ℝ), TINT_DEF_00060_IsCc TG.top f →
      l1IntegralR μ (TINT_DEF_00063_leftTranslate a f) = l1IntegralR μ f := by
    intro a f hf
    have hLa : TINT_DEF_00060_IsCc TG.top (TINT_DEF_00063_leftTranslate a f) :=
      ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 f a hf).1.1
    rw [(hrep _ hLa).2, (hrep f hf).2]
    dsimp only [Λ]
    have hp : (fun x => max (TINT_DEF_00063_leftTranslate a f x) 0) =
        TINT_DEF_00063_leftTranslate a (fun x => max (f x) 0) := rfl
    have hn : (fun x => max (-TINT_DEF_00063_leftTranslate a f x) 0) =
        TINT_DEF_00063_leftTranslate a (fun x => max (-f x) 0) := rfl
    rw [hp, hn, hI_inv a _ (cc_posPart' TG.top hf) (fun _ => le_max_right _ _),
      hI_inv a _ (cc_negPart' TG.top hf) (fun _ => le_max_right _ _)]
  have hleft_set := (TINT_PRO_00077_haar_equiv_integral TG hLCH μ hR).1.mpr hleft_int
  exact ⟨μ, hR, hnonnull, hleft_set⟩

/-- Bisección determinista sobre `[0, M]`: toda sucesión en `[0, M]` posee una subsucesión
estrictamente creciente convergente en `[0, M]`. -/
private lemma bisection_subseq {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n, 0 ≤ a n ∧ a n ≤ M) :
    ∃ (τ : ℕ → ℕ) (L : ℝ), StrictMono τ ∧ 0 ≤ L ∧ L ≤ M ∧
      Tendsto (fun n => a (τ n)) atTop (𝓝 L) := by
  classical
  -- Estado de bisección: `(u, v)` con `0 ≤ u ≤ v ≤ M`, `v - u = M / 2^k` e infinitos `n` con `a n ∈ [u, v]`
  let Inv (k : ℕ) (p : ℝ × ℝ) : Prop :=
    0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ M ∧ p.2 - p.1 = M / (2 : ℝ) ^ k ∧
    ∀ N : ℕ, ∃ n ≥ N, p.1 ≤ a n ∧ a n ≤ p.2
  have hInv0 : Inv 0 (0, M) := ⟨le_rfl, hM, le_rfl, by simp, fun N => ⟨N, le_rfl, hbound N⟩⟩
  let step : (k : ℕ) → { p : ℝ × ℝ // Inv k p } → { p : ℝ × ℝ // Inv (k + 1) p } :=
    fun k ⟨⟨u, v⟩, hu, huv, hv, hlen, hinf⟩ =>
      let m := (u + v) / 2
      if hL : ∀ N : ℕ, ∃ n ≥ N, u ≤ a n ∧ a n ≤ m then
        ⟨(u, m), hu, by dsimp only [m]; linarith, by dsimp only [m]; linarith,
          by dsimp only [m]; rw [pow_succ, ← div_div, ← hlen]; ring, hL⟩
      else
        ⟨(m, v), by dsimp only [m]; linarith, by dsimp only [m]; linarith, hv,
          by dsimp only [m]; rw [pow_succ, ← div_div, ← hlen]; ring, fun N => by
            push Not at hL
            obtain ⟨N₀, hN₀⟩ := hL
            obtain ⟨n, hn, hna1, hna2⟩ := hinf (max N N₀)
            refine ⟨n, le_trans (le_max_left _ _) hn, ?_, hna2⟩
            by_contra hlt
            push Not at hlt
            exact absurd (le_of_lt hlt) (not_le.mpr (hN₀ n (le_trans (le_max_right _ _) hn) hna1))⟩
  let seq : (k : ℕ) → { p : ℝ × ℝ // Inv k p } :=
    Nat.rec ⟨(0, M), hInv0⟩ step
  let u : ℕ → ℝ := fun k => (seq k).1.1
  let v : ℕ → ℝ := fun k => (seq k).1.2
  have hu_mono : Monotone u := by
    refine monotone_nat_of_le_succ fun k => ?_
    change (seq k).1.1 ≤ (step k (seq k)).1.1
    rcases seq k with ⟨⟨u₀, v₀⟩, _, huv₀, _, _, _⟩
    dsimp only [step]
    split_ifs
    · exact le_rfl
    · linarith
  have hv_anti : Antitone v := by
    refine antitone_nat_of_succ_le fun k => ?_
    change (step k (seq k)).1.2 ≤ (seq k).1.2
    rcases seq k with ⟨⟨u₀, v₀⟩, _, huv₀, _, _, _⟩
    dsimp only [step]
    split_ifs
    · linarith
    · exact le_rfl
  have huv_le : ∀ k, u k ≤ v k := fun k => (seq k).2.2.1
  have hu_bdd : BddAbove (Set.range u) := ⟨M, by rintro _ ⟨k, rfl⟩; exact (huv_le k).trans (seq k).2.2.2.1⟩
  let L : ℝ := sSup (Set.range u)
  have hu_le_L : ∀ k, u k ≤ L := fun k => le_csSup hu_bdd ⟨k, rfl⟩
  have hL_le_v : ∀ k, L ≤ v k := fun k => by
    refine csSup_le ⟨u 0, 0, rfl⟩ ?_
    rintro _ ⟨j, rfl⟩
    exact (hu_mono (le_max_left j k)).trans ((huv_le (max j k)).trans (hv_anti (le_max_right j k)))
  have hL0 : 0 ≤ L := (seq 0).2.1.trans (hu_le_L 0)
  have hLM : L ≤ M := (hL_le_v 0).trans (seq 0).2.2.2.1
  -- Elección del primer índice `τ k` en `[u k, v k]` estrictamente creciente
  have hex : ∀ (k N : ℕ), ∃ n ≥ N, u k ≤ a n ∧ a n ≤ v k := fun k N => (seq k).2.2.2.2.2 N
  let τ : ℕ → ℕ := Nat.rec (Nat.find (hex 0 0)) fun k prev => Nat.find (hex (k + 1) (prev + 1))
  have hτ_strict : StrictMono τ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hspec := Nat.find_spec (hex (k + 1) (τ k + 1))
    change τ k < Nat.find (hex (k + 1) (τ k + 1))
    omega
  have hτ_in : ∀ k, u k ≤ a (τ k) ∧ a (τ k) ≤ v k := by
    intro k
    cases k with
    | zero => exact (Nat.find_spec (hex 0 0)).2
    | succ k => exact (Nat.find_spec (hex (k + 1) (τ k + 1))).2
  refine ⟨τ, L, hτ_strict, hL0, hLM, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (M / ε)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have hlen : v k - u k = M / (2 : ℝ) ^ k := (seq k).2.2.2.2.1
  have hpow : (K : ℝ) < (2 : ℝ) ^ k := by
    have h1 : K < 2 ^ K := Nat.lt_two_pow_self
    have h2 : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hlen_lt : v k - u k < ε := by
    rw [hlen, div_lt_iff₀ (by positivity)]
    have hMe : M < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    nlinarith
  have ha1 := (hτ_in k).1
  have ha2 := (hτ_in k).2
  have hL1 := hu_le_L k
  have hL2 := hL_le_v k
  rw [abs_lt]; constructor <;> linarith

/-! ### `TINT-THM-00090` (§17.4.4, `DC`): Existencia de Haar en grupos LCH segundo-numerables -/

/-- `TINT-THM-00090` (`DC`, §17.4.4): Todo grupo LCH segundo-numerable posee al menos una medida
de Haar izquierda (sin Tychonoff ni filtros maximales). -/
theorem TINT_THM_00090_haar_existence_secondCountable {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    (h2nd : TINT_DEF_00060_IsSecondCountable TG.top) :
    ∃ μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top),
      TINT_DEF_00064_IsLeftHaarMeasure TG μ := by
  classical
  haveI : Nonempty G := ⟨1⟩
  obtain ⟨B, hBo, hBbase⟩ := h2nd
  -- Paso 1: Exhaución compacta y base decreciente de entornos de `1`
  obtain ⟨⟨W, hWpre, hWinc, hWuniv⟩, _, _⟩ :=
    TINT_THM_00085_secondCountable_exhaustion TG.top hLCH ⟨B, hBo, hBbase⟩
  obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp (hWuniv.symm ▸ Set.mem_univ (1 : G))
  let W' : ℕ → Set G := fun n => W (n₀ + n)
  let K' : ℕ → Set G := fun n => TINT_DEF_00060_closure TG.top (W' n)
  have hK'c : ∀ n, TINT_DEF_00060_IsCompact TG.top (K' n) := fun n => (hWpre (n₀ + n)).2
  have hW'o : ∀ n, TG.top.IsOpen (W' n) := fun n => (hWpre (n₀ + n)).1
  have hK'sub : ∀ n, K' n ⊆ W' (n + 1) := fun n => by
    simpa [K', W', Nat.add_assoc] using hWinc (n₀ + n)
  have hW'mono : Monotone W' := by
    refine monotone_nat_of_le_succ fun n =>
      (subset_closure TG.top (W' n)).trans (hK'sub n)
  have hW'univ : (⋃ n, W' n) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hWuniv.symm ▸ Set.mem_univ x)
    exact ⟨m, by
      have hle : m ≤ n₀ + m := Nat.le_add_left m n₀
      have hWm : Monotone W := monotone_nat_of_le_succ fun k =>
        (subset_closure TG.top (W k)).trans (hWinc k)
      exact hWm hle hm⟩
  have h1K'0 : (1 : G) ∈ K' 0 := subset_closure TG.top _ (by simpa [W'] using hn₀)
  -- Funciones meseta `ψ n` con `K' n ≺ ψ n`
  have hψ_ex : ∀ n : ℕ, ∃ ψ : G → ℝ, TINT_DEF_00060_CompactPrec TG.top (K' n) ψ := fun n => by
    obtain ⟨ψ, h1, _⟩ := TINT_LEM_00023_lch_urysohn TG.top hLCH
      (hK'c n) TG.top.isOpen_univ (Set.subset_univ _)
    exact ⟨ψ, h1⟩
  let ψ : ℕ → G → ℝ := fun n => (hψ_ex n).choose
  have hψ_spec : ∀ n, TINT_DEF_00060_CompactPrec TG.top (K' n) (ψ n) := fun n => (hψ_ex n).choose_spec
  let f₀ : G → ℝ := ψ 0
  have hf₀ : TINT_DEF_00060_IsCc TG.top f₀ := (hψ_spec 0).1
  have hf₀nn : ∀ x, 0 ≤ f₀ x := fun x => ((hψ_spec 0).2.1 x).1
  have hf₀ne : ∃ x, 0 < f₀ x := ⟨1, by dsimp only [f₀]; rw [(hψ_spec 0).2.2 1 h1K'0]; exact zero_lt_one⟩
  -- Base decreciente `V n` y sondas `φ n` con `{1} ≺ φ n ≺ V n`
  let V : ℕ → Set G := fun n =>
    ⋂ k ∈ (Finset.range (n + 1)).filter (fun k => (1 : G) ∈ B k), B k
  have hVo : ∀ n, TG.top.IsOpen (V n) := fun n =>
    isOpen_finset_biInter TG.top _ fun k _ => hBo k
  have h1V : ∀ n, (1 : G) ∈ V n := fun n =>
    Set.mem_iInter₂.mpr fun k hk => (Finset.mem_filter.mp hk).2
  have hVbase : ∀ U : Set G, TG.top.IsOpen U → (1 : G) ∈ U → ∃ N : ℕ, ∀ n ≥ N, V n ⊆ U := by
    intro U hUo h1U
    obtain ⟨k, h1Bk, hBkU⟩ := hBbase U hUo 1 h1U
    refine ⟨k, fun n hn x hxV => hBkU ?_⟩
    exact Set.mem_iInter₂.mp hxV k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1Bk⟩)
  have hφ_ex : ∀ n : ℕ, ∃ φ : G → ℝ,
      TINT_DEF_00060_CompactPrec TG.top ({1} : Set G) φ ∧ TINT_DEF_00060_PrecOpen TG.top φ (V n) :=
    fun n => TINT_LEM_00023_lch_urysohn TG.top hLCH (isCompact_singleton TG.top 1)
      (hVo n) (Set.singleton_subset_iff.mpr (h1V n))
  let φ : ℕ → G → ℝ := fun n => (hφ_ex n).choose
  have hφ_cc : ∀ n, TINT_DEF_00060_IsCc TG.top (φ n) := fun n => (hφ_ex n).choose_spec.1.1
  have hφ_nn : ∀ n x, 0 ≤ φ n x := fun n x => ((hφ_ex n).choose_spec.1.2.1 x).1
  have hφ_ne : ∀ n, ∃ x, 0 < φ n x := fun n =>
    ⟨1, by dsimp only [φ]; rw [(hφ_ex n).choose_spec.1.2.2 1 rfl]; exact zero_lt_one⟩
  have hφ_supp : ∀ n, TINT_DEF_00060_supp TG.top (φ n) ⊆ V n := fun n =>
    (hφ_ex n).choose_spec.2.2.2
  -- Paso 2: Subconjunto numerable denso `𝒟 ⊆ C_c(G)⁺`
  let GoodPair (p : ℕ × ℕ) : Prop :=
    TINT_DEF_00060_IsCompact TG.top (TINT_DEF_00060_closure TG.top (B p.1)) ∧
      TINT_DEF_00060_closure TG.top (B p.1) ⊆ B p.2
  let u : ℕ × ℕ → G → ℝ := fun p =>
    if h : GoodPair p then
      (TINT_LEM_00023_lch_urysohn TG.top hLCH h.1 (hBo p.2) h.2).choose
    else fun _ => 0
  have hu_cc : ∀ p, TINT_DEF_00060_IsCc TG.top (u p) := fun p => by
    dsimp only [u]; split_ifs with h
    · exact (TINT_LEM_00023_lch_urysohn TG.top hLCH h.1 (hBo p.2) h.2).choose_spec.1.1
    · exact cc_zero' TG.top
  have hu_range : ∀ p x, 0 ≤ u p x ∧ u p x ≤ 1 := fun p x => by
    dsimp only [u]; split_ifs with h
    · exact (TINT_LEM_00023_lch_urysohn TG.top hLCH h.1 (hBo p.2) h.2).choose_spec.1.2.1 x
    · exact ⟨le_rfl, zero_le_one⟩
  have hu_eq1 : ∀ {p}, GoodPair p → ∀ x ∈ TINT_DEF_00060_closure TG.top (B p.1), u p x = 1 :=
    fun {p} h x hx => by
      dsimp only [u]; rw [dif_pos h]
      exact (TINT_LEM_00023_lch_urysohn TG.top hLCH h.1 (hBo p.2) h.2).choose_spec.1.2.2 x hx
  have hu_supp : ∀ {p}, GoodPair p → TINT_DEF_00060_supp TG.top (u p) ⊆ B p.2 :=
    fun {p} h => by
      dsimp only [u]; rw [dif_pos h]
      exact (TINT_LEM_00023_lch_urysohn TG.top hLCH h.1 (hBo p.2) h.2).choose_spec.2.2.2
  -- Dado `L : List ((ℕ × ℕ) × (ℕ × ℕ))`, definimos la combinación racional de la partición asociada
  let partFun (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (r : Fin L.length) (x : G) : ℝ :=
    u (L.get r).1 x * ∏ s ∈ (Finset.univ : Finset (Fin L.length)).filter (fun s => s.val < r.val),
      (1 - u (L.get s).1 x)
  let evalList (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (x : G) : ℝ :=
    ∑ r : Fin L.length, (((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1)) * partFun L r x
  have hpart_nn : ∀ L r x, 0 ≤ partFun L r x := fun L r x =>
    mul_nonneg (hu_range (L.get r).1 x).1
      (Finset.prod_nonneg fun s _ => by linarith [(hu_range (L.get s).1 x).2])
  have hpart_sum : ∀ (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (x : G),
      ∑ r : Fin L.length, partFun L r x =
        1 - ∏ r : Fin L.length, (1 - u (L.get r).1 x) := by
    intro L x
    have haux : ∀ (n : ℕ) (a : Fin n → ℝ),
        ∑ r : Fin n, a r * ∏ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s => s.val < r.val),
          (1 - a s) = 1 - ∏ r : Fin n, (1 - a r) := by
      intro n
      induction n with
      | zero => intro a; simp
      | succ k ih =>
        intro a
        rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
        have hhead : ∑ r : Fin k, a r.castSucc *
            ∏ s ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun s => s.val < r.castSucc.val),
              (1 - a s) =
            ∑ r : Fin k, a r.castSucc *
              ∏ s ∈ (Finset.univ : Finset (Fin k)).filter (fun s => s.val < r.val),
                (1 - a s.castSucc) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          refine Finset.prod_bij (fun (s : Fin (k + 1)) hs =>
            ⟨s.val, lt_trans (Finset.mem_filter.mp hs).2 r.isLt⟩) ?_ ?_ ?_ ?_
          · intro s hs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
          · intro s₁ _ s₂ _ hEq; exact Fin.ext (Fin.mk.inj hEq)
          · intro s hs
            refine ⟨s.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩,
              Fin.ext rfl⟩
          · intro s _; rfl
        have hlast : ∏ s ∈ (Finset.univ : Finset (Fin (k + 1))).filter
              (fun s => s.val < (Fin.last k).val), (1 - a s) =
            ∏ s : Fin k, (1 - a s.castSucc) := by
          refine Finset.prod_bij (fun (s : Fin (k + 1)) hs =>
            ⟨s.val, (Finset.mem_filter.mp hs).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro s₁ _ s₂ _ hEq; exact Fin.ext (Fin.mk.inj hEq)
          · intro s _
            refine ⟨s.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hhead, ih (fun r => a r.castSucc), hlast]
        ring
    exact haux L.length (fun r => u (L.get r).1 x)
  have hpart_cc : ∀ L r, TINT_DEF_00060_IsCc TG.top (partFun L r) := by
    intro L r
    have hprod_cont : ∀ S₀ : Finset (Fin L.length),
        TINT_DEF_00060_IsContinuousReal TG.top (fun x => ∏ s ∈ S₀, (1 - u (L.get s).1 x)) := by
      intro S₀
      induction S₀ using Finset.induction_on with
      | empty => simpa using isContinuousReal_const TG.top 1
      | @insert a t ha ih =>
        have h1 : (fun x => ∏ s ∈ insert a t, (1 - u (L.get s).1 x)) =
            fun x => (1 - u (L.get a).1 x) * ∏ s ∈ t, (1 - u (L.get s).1 x) := by
          ext x; exact Finset.prod_insert ha
        rw [h1]
        exact isContinuousReal_mul TG.top
          (isContinuousReal_sub TG.top (isContinuousReal_const TG.top 1) (hu_cc _).1) ih
    have hcont : TINT_DEF_00060_IsContinuousReal TG.top (partFun L r) :=
      isContinuousReal_mul TG.top (hu_cc _).1 (hprod_cont _)
    refine ⟨hcont, ?_⟩
    have hsub : TINT_DEF_00060_supp TG.top (partFun L r) ⊆
        TINT_DEF_00060_supp TG.top (u (L.get r).1) := by
      refine closure_mono TG.top fun x hx => ?_
      intro hu0; apply hx; dsimp only [partFun]; rw [hu0, zero_mul]
    exact (TINT_PRO_00070_compact_closed_and_extrema TG.top).2.1
      (hu_cc _).2 (isClosed_closure TG.top _) hsub
  have heval_cc : ∀ L, TINT_DEF_00060_IsCc TG.top (evalList L) := fun L =>
    cc_finset_sum' TG.top Finset.univ _ fun r _ => cc_smul' TG.top (hpart_cc L r) _
  have heval_nn : ∀ L x, 0 ≤ evalList L x := fun L x =>
    Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (hpart_nn L r x)
  -- Enumeración numerable de `𝒟` vía `Countable (List ((ℕ × ℕ) × (ℕ × ℕ)))`
  obtain ⟨enumL, henumL⟩ := exists_surjective_nat (List ((ℕ × ℕ) × (ℕ × ℕ)))
  let d : ℕ → G → ℝ := fun k => evalList (enumL k)
  have hd_cc : ∀ k, TINT_DEF_00060_IsCc TG.top (d k) := fun k => heval_cc (enumL k)
  have hd_nn : ∀ k x, 0 ≤ d k x := fun k x => heval_nn (enumL k) x
  -- Propiedad de aproximación de `𝒟` con control por `ψ N`
  have happrox : ∀ (f : G → ℝ), TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      ∀ (N : ℕ), TINT_DEF_00060_supp TG.top f ⊆ W' N → ∀ η : ℝ, 0 < η →
      ∃ k : ℕ, ∀ y : G, |f y - d k y| ≤ η * ψ N y := by
    intro f hf hfnn N hsuppW η hη
    let K := TINT_DEF_00060_supp TG.top f
    by_cases hKne : K.Nonempty
    · have hpoint : ∀ x ∈ K, ∃ i j : ℕ, x ∈ B i ∧ GoodPair (i, j) ∧ B j ⊆ W' N ∧
          ∀ y ∈ B j, |f y - f x| < η / 2 := by
        intro x hxK
        let Of : Set G := W' N ∩ f ⁻¹' { r : ℝ | f x - η / 2 < r ∧ r < f x + η / 2 }
        have hOfo : TG.top.IsOpen Of :=
          TG.top.isOpen_inter (hW'o N) (hf.1 _ (isRealOpen_Ioo _ _))
        have hxOf : x ∈ Of := ⟨hsuppW hxK, by constructor <;> linarith⟩
        obtain ⟨j, hxBj, hBjOf⟩ := hBbase Of hOfo x hxOf
        obtain ⟨U, hUpre, hxU, hclUBj⟩ :=
          TINT_PRO_00070_precompact_between TG.top hLCH
            (isCompact_singleton TG.top x) (hBo j) (Set.singleton_subset_iff.mpr hxBj)
        obtain ⟨i, hxBi, hBiU⟩ := hBbase U hUpre.1 x (hxU rfl)
        have hclBi_sub : TINT_DEF_00060_closure TG.top (B i) ⊆ TINT_DEF_00060_closure TG.top U :=
          closure_mono TG.top hBiU
        have hclBi_c : TINT_DEF_00060_IsCompact TG.top (TINT_DEF_00060_closure TG.top (B i)) :=
          (TINT_PRO_00070_compact_closed_and_extrema TG.top).2.1 hUpre.2
            (isClosed_closure TG.top _) hclBi_sub
        refine ⟨i, j, hxBi, ⟨hclBi_c, hclBi_sub.trans hclUBj⟩,
          hBjOf.trans Set.inter_subset_left, fun y hyBj => ?_⟩
        have hyI := (hBjOf hyBj).2
        exact abs_lt.mpr ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
      let idxI : K → ℕ := fun x => (hpoint x.1 x.2).choose
      let idxJ : K → ℕ := fun x => (hpoint x.1 x.2).choose_spec.choose
      have hcovK : K ⊆ ⋃ x : K, B (idxI x) := fun y hy =>
        Set.mem_iUnion.mpr ⟨⟨y, hy⟩, (hpoint y hy).choose_spec.choose_spec.1⟩
      obtain ⟨F, hFcov⟩ := isCompact_indexed_cover TG.top hf.2 (fun x : K => B (idxI x))
        (fun x => hBo (idxI x)) hcovK
      -- Aproximación racional no negativa `a / (b + 1)` de `f x` a distancia `< η / 2`
      have hrat : ∀ r : ℝ, 0 ≤ r → ∃ a b : ℕ, |r - (a : ℝ) / ((b : ℝ) + 1)| < η / 2 := by
        intro r hr
        obtain ⟨b, hb⟩ := exists_nat_gt (2 / η)
        have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
        let a : ℕ := Nat.floor (r * ((b : ℝ) + 1))
        refine ⟨a, b, ?_⟩
        have h1 : (a : ℝ) ≤ r * ((b : ℝ) + 1) := Nat.floor_le (mul_nonneg hr (le_of_lt hb1))
        have h2 : r * ((b : ℝ) + 1) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
        have hinv : 1 / ((b : ℝ) + 1) < η / 2 := by
          rw [div_lt_iff₀ hb1]
          have h2e : 2 < (b : ℝ) * η := (div_lt_iff₀ hη).mp hb
          linarith
        have hdiff_nn : 0 ≤ r - (a : ℝ) / ((b : ℝ) + 1) := by
          rw [sub_nonneg, div_le_iff₀ hb1]; exact h1
        have hdiff_lt : r - (a : ℝ) / ((b : ℝ) + 1) < 1 / ((b : ℝ) + 1) := by
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hb1]; linarith
        rw [abs_of_nonneg hdiff_nn]
        exact lt_trans hdiff_lt hinv
      let flist : List K := F.toList
      let L : List ((ℕ × ℕ) × (ℕ × ℕ)) := flist.map fun x =>
        ((idxI x, idxJ x), ((hrat (f x.1) (hfnn x.1)).choose,
          (hrat (f x.1) (hfnn x.1)).choose_spec.choose))
      obtain ⟨k, hk⟩ := henumL L
      refine ⟨k, fun y => ?_⟩
      change |f y - evalList (enumL k) y| ≤ η * ψ N y
      rw [hk]
      have hLlen : L.length = flist.length := List.length_map _
      have hget : ∀ r : Fin L.length,
          let x := flist.get (r.cast hLlen)
          (L.get r).1 = (idxI x, idxJ x) ∧
          |f x.1 - ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1)| < η / 2 := by
        intro r
        dsimp only [L]
        simp only [List.get_eq_getElem, List.getElem_map]
        exact ⟨rfl, (hrat (f (flist[r.val]).1) (hfnn (flist[r.val]).1)).choose_spec.choose_spec⟩
      have hpart_le1 : ∑ r : Fin L.length, partFun L r y ≤ 1 := by
        rw [hpart_sum L y]
        have hprod_nn : 0 ≤ ∏ r : Fin L.length, (1 - u (L.get r).1 y) :=
          Finset.prod_nonneg fun r _ => by linarith [(hu_range (L.get r).1 y).2]
        linarith
      have hpart_supp : ∀ r : Fin L.length, partFun L r y ≠ 0 →
          y ∈ B (idxJ (flist.get (r.cast hLlen))) := by
        intro r hne
        have hu_ne : u (L.get r).1 y ≠ 0 := fun h0 => hne (by dsimp only [partFun]; rw [h0, zero_mul])
        let x := flist.get (r.cast hLlen)
        have hgp : GoodPair (idxI x, idxJ x) := (hpoint x.1 x.2).choose_spec.choose_spec.2.1
        have h1 : (L.get r).1 = (idxI x, idxJ x) := (hget r).1
        rw [h1] at hu_ne
        exact hu_supp hgp (subset_closure TG.top _ hu_ne)
      by_cases hyW : y ∈ W' N
      · have hψ1 : ψ N y = 1 := (hψ_spec N).2.2 y (subset_closure TG.top _ hyW)
        rw [hψ1, mul_one]
        by_cases hyK : y ∈ K
        · -- `y ∈ K`: `∑ partFun L r y = 1`
          have hsum1 : ∑ r : Fin L.length, partFun L r y = 1 := by
            rw [hpart_sum L y]
            obtain ⟨x, hxF, hyBi⟩ := Set.mem_iUnion₂.mp (hFcov hyK)
            have hxlist : x ∈ flist := Finset.mem_toList.mpr hxF
            obtain ⟨idx, hidx_lt, hx_eq⟩ := List.getElem_of_mem hxlist
            let r₀ : Fin L.length := ⟨idx, hLlen.symm ▸ hidx_lt⟩
            have h1 : (L.get r₀).1 = (idxI x, idxJ x) := by
              have := (hget r₀).1
              have hfl : flist.get (r₀.cast hLlen) = x := by
                simpa [r₀, List.get_eq_getElem] using hx_eq
              rwa [hfl] at this
            have hgp : GoodPair (idxI x, idxJ x) := (hpoint x.1 x.2).choose_spec.choose_spec.2.1
            have hu1 : u (L.get r₀).1 y = 1 := by
              rw [h1]; exact hu_eq1 hgp y (subset_closure TG.top _ hyBi)
            have hprod0 : ∏ r : Fin L.length, (1 - u (L.get r).1 y) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [hu1, sub_self])
            rw [hprod0, sub_zero]
          have hdiff : f y - evalList L y =
              ∑ r : Fin L.length,
                (f y - ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1)) * partFun L r y := by
            unfold evalList
            have hfy : f y = ∑ r : Fin L.length, f y * partFun L r y := by
              rw [← Finset.mul_sum, hsum1, mul_one]
            conv_lhs => rw [hfy]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hdiff]
          calc |∑ r : Fin L.length,
                  (f y - ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1)) * partFun L r y|
              ≤ ∑ r : Fin L.length,
                  |(f y - ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1)) * partFun L r y| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r : Fin L.length, η * partFun L r y := by
                refine Finset.sum_le_sum fun r _ => ?_
                by_cases hp0 : partFun L r y = 0
                · rw [hp0, mul_zero, abs_zero, mul_zero]
                · rw [abs_mul, abs_of_nonneg (hpart_nn L r y)]
                  have hyBj := hpart_supp r hp0
                  let x := flist.get (r.cast hLlen)
                  have hosc : |f y - f x.1| < η / 2 :=
                    (hpoint x.1 x.2).choose_spec.choose_spec.2.2.2 y hyBj
                  have hqr : |f x.1 - ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1)| < η / 2 :=
                    (hget r).2
                  have htri : |f y - ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1)| < η := by
                    have : f y - ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1) =
                        (f y - f x.1) + (f x.1 - ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1)) := by
                      ring
                    rw [this]; linarith [abs_add_le (f y - f x.1)
                      (f x.1 - ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1))]
                  exact mul_le_mul_of_nonneg_right (le_of_lt htri) (hpart_nn L r y)
            _ = η * ∑ r : Fin L.length, partFun L r y := (Finset.mul_sum _ _ _).symm
            _ = η := by rw [hsum1, mul_one]
        · -- `y ∈ W' N \ K`: `f y = 0` y cada coeficiente activo satisface `q_r < η`
          have hfy0 : f y = 0 := by by_contra hne; exact hyK (subset_closure TG.top _ hne)
          rw [hfy0, zero_sub, abs_neg, abs_of_nonneg (heval_nn L y)]
          unfold evalList
          calc ∑ r : Fin L.length,
                  (((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1)) * partFun L r y
              ≤ ∑ r : Fin L.length, η * partFun L r y := by
                refine Finset.sum_le_sum fun r _ => ?_
                by_cases hp0 : partFun L r y = 0
                · rw [hp0, mul_zero, mul_zero]
                · have hyBj := hpart_supp r hp0
                  let x := flist.get (r.cast hLlen)
                  have hosc : |f y - f x.1| < η / 2 :=
                    (hpoint x.1 x.2).choose_spec.choose_spec.2.2.2 y hyBj
                  rw [hfy0, zero_sub, abs_neg, abs_of_nonneg (hfnn x.1)] at hosc
                  have hqr : |f x.1 - ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1)| < η / 2 :=
                    (hget r).2
                  have hqle : ((L.get r).2.1 : ℝ) / (((L.get r).2.2 : ℝ) + 1) ≤ η := by
                    linarith [(abs_lt.mp hqr).1, hosc]
                  exact mul_le_mul_of_nonneg_right hqle (hpart_nn L r y)
            _ = η * ∑ r : Fin L.length, partFun L r y := (Finset.mul_sum _ _ _).symm
            _ ≤ η * 1 := mul_le_mul_of_nonneg_left hpart_le1 (le_of_lt hη)
            _ = η := mul_one _
      · -- `y ∉ W' N`: `f y = 0` y `evalList L y = 0`
        have hfy0 : f y = 0 := by
          by_contra hne; exact hyW (hsuppW (subset_closure TG.top _ hne))
        have hev0 : evalList L y = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hp0 : partFun L r y = 0
          · rw [hp0, mul_zero]
          · exfalso
            have hyBj := hpart_supp r hp0
            let x := flist.get (r.cast hLlen)
            exact hyW ((hpoint x.1 x.2).choose_spec.choose_spec.2.2.1 hyBj)
        rw [hfy0, hev0, sub_self, abs_zero]
        exact mul_nonneg (le_of_lt hη) ((hψ_spec N).2.1 y).1
    · -- Caso degenerado `K = ∅`, i.e., `f ≡ 0`: tomamos `L = []`
      obtain ⟨k, hk⟩ := henumL []
      refine ⟨k, fun y => ?_⟩
      have hfy0 : f y = 0 := by
        by_contra hne; exact hKne ⟨y, subset_closure TG.top _ hne⟩
      have hd0 : d k y = 0 := by dsimp only [d]; rw [hk]; simp [evalList]
      rw [hfy0, hd0, sub_self, abs_zero]
      exact mul_nonneg (le_of_lt hη) ((hψ_spec N).2.1 y).1
  -- Paso 3: Extracción diagonal de Cantor sobre `d : ℕ → G → ℝ`
  have hprops := TINT_LEM_00024_haarRatio_props TG hf₀ hf₀nn hf₀ne
  let bound (k : ℕ) : ℝ := TINT_DEF_00065_haarRatio (d k) f₀
  have hbound_nn : ∀ k, 0 ≤ bound k := fun k => (hprops.1 (hd_cc k) (hd_nn k) hf₀ hf₀nn hf₀ne).2.1
  have hI_in_bound : ∀ k n,
      0 ≤ TINT_DEF_00065_normHaarRatio f₀ (φ n) (d k) ∧
      TINT_DEF_00065_normHaarRatio f₀ (φ n) (d k) ≤ bound k := fun k n =>
    let h := hprops.2.2 (hd_cc k) (hd_nn k) hf₀ hf₀nn hf₀ne (hφ_cc n) (hφ_nn n) (hφ_ne n)
    ⟨h.2.1, h.2.2.1⟩
  let SubseqStep (k : ℕ) (σ : { s : ℕ → ℕ // StrictMono s }) :
      { s : ℕ → ℕ // StrictMono s } :=
    let hex := bisection_subseq (a := fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (σ.1 m)) (d k))
      (hbound_nn k) (fun m => hI_in_bound k (σ.1 m))
    ⟨fun m => σ.1 (hex.choose m), σ.2.comp hex.choose_spec.choose_spec.1⟩
  let σ : (k : ℕ) → { s : ℕ → ℕ // StrictMono s } :=
    Nat.rec ⟨id, strictMono_id⟩ SubseqStep
  have hσ_conv : ∀ k : ℕ, ∃ L : ℝ,
      Tendsto (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ ((σ (k + 1)).1 m)) (d k)) atTop (𝓝 L) := by
    intro k
    have hex := bisection_subseq
      (a := fun m => TINT_DEF_00065_normHaarRatio f₀ (φ ((σ k).1 m)) (d k))
      (hbound_nn k) (fun m => hI_in_bound k ((σ k).1 m))
    exact ⟨hex.choose_spec.choose, hex.choose_spec.choose_spec.2.2.2⟩
  -- Relación de subsucesión: `(σ (k + 1)).1` es composición de `(σ k).1` con estrictamente creciente
  have hσ_sub : ∀ (k j : ℕ), k ≤ j →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ m, (σ j).1 m = (σ k).1 (τ m) := by
    intro k j hkj
    induction hkj with
    | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | @step d₀ hkd ih =>
      obtain ⟨τ₁, hτ₁, hEq₁⟩ := ih
      let hex := bisection_subseq
        (a := fun m => TINT_DEF_00065_normHaarRatio f₀ (φ ((σ d₀).1 m)) (d d₀))
        (hbound_nn d₀) (fun m => hI_in_bound d₀ ((σ d₀).1 m))
      refine ⟨τ₁ ∘ hex.choose, hτ₁.comp hex.choose_spec.choose_spec.1, fun m => ?_⟩
      change (σ d₀).1 (hex.choose m) = (σ k).1 (τ₁ (hex.choose m))
      exact hEq₁ (hex.choose m)
  -- Subsucesión diagonal `diag m := (σ (m + 1)).1 m`
  let diag : ℕ → ℕ := fun m => (σ (m + 1)).1 m
  have hdiag_strict : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    obtain ⟨τ, hτ, hEq⟩ := hσ_sub (m + 1) (m + 2) (Nat.le_succ _)
    have h1 : diag (m + 1) = (σ (m + 1)).1 (τ (m + 1)) := hEq (m + 1)
    rw [h1]
    exact (σ (m + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self m) (hτ.id_le (m + 1)))
  have hdiag_conv_d : ∀ k : ℕ, ∃ L : ℝ,
      Tendsto (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k)) atTop (𝓝 L) := by
    intro k
    obtain ⟨L, hL⟩ := hσ_conv k
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := hL ε hε
    refine ⟨max k M₀, fun m hm => ?_⟩
    have hkm : k + 1 ≤ m + 1 := Nat.succ_le_succ (le_trans (le_max_left _ _) hm)
    obtain ⟨τ, hτ, hEq⟩ := hσ_sub (k + 1) (m + 1) hkm
    have hdiag_eq : diag m = (σ (k + 1)).1 (τ m) := hEq m
    rw [hdiag_eq]
    exact hM₀ (τ m) (le_trans (le_trans (le_max_right _ _) hm) (hτ.id_le m))
  -- Paso 4: Extensión por criterio de Cauchy a todo `C_c(G)⁺`
  have hdiag_conv_all : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      ∃ L : ℝ, Tendsto (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f) atTop (𝓝 L) := by
    intro f hf hfnn
    have hcov : TINT_DEF_00060_supp TG.top f ⊆ ⋃ n : ℕ, W' n := by
      rw [hW'univ]; exact Set.subset_univ _
    obtain ⟨F, hFcov⟩ := isCompact_indexed_cover TG.top hf.2 W' hW'o hcov
    let N : ℕ := if hFne : F.Nonempty then F.max' hFne else 0
    have hsuppW : TINT_DEF_00060_supp TG.top f ⊆ W' N := fun x hx => by
      obtain ⟨n, hnF, hxn⟩ := Set.mem_iUnion₂.mp (hFcov hx)
      have hnN : n ≤ N := by
        have hFne : F.Nonempty := ⟨n, hnF⟩
        dsimp only [N]; rw [dif_pos hFne]; exact Finset.le_max' F n hnF
      exact hW'mono hnN hxn
    have hCauchy : CauchySeq (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hψN_nn : ∀ x, 0 ≤ ψ N x := fun x => ((hψ_spec N).2.1 x).1
      have hrψ_nn : 0 ≤ TINT_DEF_00065_haarRatio (ψ N) f₀ :=
        (hprops.1 (hψ_spec N).1 hψN_nn hf₀ hf₀nn hf₀ne).2.1
      let η : ℝ := ε / (4 * (TINT_DEF_00065_haarRatio (ψ N) f₀ + 1))
      have hηpos : 0 < η := by dsimp only [η]; positivity
      obtain ⟨k, hk⟩ := happrox f hf hfnn N hsuppW η hηpos
      have hdiff_m : ∀ m : ℕ,
          |TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f -
            TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k)| < ε / 4 := by
        intro m
        have hle1 : ∀ y, f y ≤ d k y + η * ψ N y := fun y => by linarith [(abs_le.mp (hk y)).2]
        have hle2 : ∀ y, d k y ≤ f y + η * ψ N y := fun y => by linarith [(abs_le.mp (hk y)).1]
        have hηψ_cc := cc_smul' TG.top (hψ_spec N).1 η
        have hηψ_nn : ∀ y, 0 ≤ η * ψ N y := fun y => mul_nonneg (le_of_lt hηpos) (hψN_nn y)
        have h1 : TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f ≤
            TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k) +
              η * TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (ψ N) := by
          have hm1 := (hprops.2.1 hf hfnn (cc_add' TG.top (hd_cc k) hηψ_cc)
            (fun y => add_nonneg (hd_nn k y) (hηψ_nn y))
            (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.2.1 hle1
          have hs1 := (hprops.2.1 (hd_cc k) (hd_nn k) hηψ_cc hηψ_nn
            (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.2.2.1.2
          have hh1 := (hprops.2.1 (hψ_spec N).1 hψN_nn (hψ_spec N).1 hψN_nn
            (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.1 η hηpos
          linarith [hm1.2, hs1, hh1.2]
        have h2 : TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k) ≤
            TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f +
              η * TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (ψ N) := by
          have hm2 := (hprops.2.1 (hd_cc k) (hd_nn k) (cc_add' TG.top hf hηψ_cc)
            (fun y => add_nonneg (hfnn y) (hηψ_nn y))
            (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.2.1 hle2
          have hs2 := (hprops.2.1 hf hfnn hηψ_cc hηψ_nn
            (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.2.2.1.2
          have hh2 := (hprops.2.1 (hψ_spec N).1 hψN_nn (hψ_spec N).1 hψN_nn
            (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.1 η hηpos
          linarith [hm2.2, hs2, hh2.2]
        have hub := (hprops.2.2 (hψ_spec N).1 hψN_nn hf₀ hf₀nn hf₀ne
          (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.2.1
        have hη_bound : η * TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (ψ N) < ε / 4 := by
          have ha := mul_le_mul_of_nonneg_left hub (le_of_lt hηpos)
          have hb : η * TINT_DEF_00065_haarRatio (ψ N) f₀ < ε / 4 := by
            dsimp only [η]
            have hd : 0 < TINT_DEF_00065_haarRatio (ψ N) f₀ + 1 := by linarith
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          exact lt_of_le_of_lt ha hb
        rw [abs_lt]; constructor <;> linarith
      obtain ⟨Ld, hLd⟩ := hdiag_conv_d k
      have hCd : CauchySeq (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k)) :=
        hLd.cauchySeq
      obtain ⟨M₀, hM₀⟩ := Metric.cauchySeq_iff.mp hCd (ε / 2) (by linarith)
      refine ⟨M₀, fun m hm p hp => ?_⟩
      rw [Real.dist_eq]
      have h1 := hdiff_m m
      have h2 := hdiff_m p
      have h3 : |TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k) -
          TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) (d k)| < ε / 2 := by
        simpa [Real.dist_eq] using hM₀ m hm p hp
      have htri : TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f -
          TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) f =
          (TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f -
            TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k)) +
          ((TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k) -
            TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) (d k)) +
          (TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) (d k) -
            TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) f)) := by ring
      rw [htri]
      have hle := abs_add_le
        (TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f -
          TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k))
        ((TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k) -
          TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) (d k)) +
        (TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) (d k) -
          TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) f))
      have hle2 := abs_add_le
        (TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (d k) -
          TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) (d k))
        (TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) (d k) -
          TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) f)
      rw [abs_sub_comm (TINT_DEF_00065_normHaarRatio f₀ (φ (diag p)) (d k))] at hle2
      linarith
    exact cauchySeq_tendsto_of_complete hCauchy
  -- Paso 5: Funcional límite `I` sobre `C_c(G)⁺` y paso a medida de Haar vía RMK
  let I : (G → ℝ) → ℝ := fun f =>
    if h : TINT_DEF_00060_IsCc TG.top f ∧ ∀ x, 0 ≤ f x then
      (hdiag_conv_all f h.1 h.2).choose
    else 0
  have hI_lim : ∀ {f : G → ℝ} (hf : TINT_DEF_00060_IsCc TG.top f) (hfnn : ∀ x, 0 ≤ f x),
      Tendsto (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f) atTop (𝓝 (I f)) := by
    intro f hf hfnn
    dsimp only [I]; rw [dif_pos ⟨hf, hfnn⟩]
    exact (hdiag_conv_all f hf hfnn).choose_spec
  refine leftHaar_of_positive_cone_functional TG hLCH I hf₀ hf₀nn ?_ ?_ ?_ ?_ ?_ ?_
  · intro f hf hfnn
    exact ge_of_tendsto' (hI_lim hf hfnn) fun m =>
      (hprops.2.2 hf hfnn hf₀ hf₀nn hf₀ne (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.1
  · have h0 := hI_lim (cc_zero' TG.top) (fun _ => le_rfl)
    have hconst : (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (fun _ => 0)) =
        fun _ => 0 := funext fun m =>
      (hprops.2.1 hf₀ hf₀nn hf₀ hf₀nn (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.2.2.2.1
    rw [hconst] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  · have h1 := hI_lim hf₀ hf₀nn
    have hconst : (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f₀) = fun _ => 1 :=
      funext fun m =>
        (hprops.2.1 hf₀ hf₀nn hf₀ hf₀nn (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.2.2.2.2
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · intro f g hf hfnn hg hgnn
    have hfg_cc := cc_add' TG.top hf hg
    have hfg_nn : ∀ x, 0 ≤ f x + g x := fun x => add_nonneg (hfnn x) (hgnn x)
    have hsub : I (fun x => f x + g x) ≤ I f + I g :=
      le_of_tendsto_of_tendsto' (hI_lim hfg_cc hfg_nn)
        ((hI_lim hf hfnn).add (hI_lim hg hgnn)) fun m =>
        (hprops.2.1 hf hfnn hg hgnn (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.2.2.1.2
    have hsup : I f + I g ≤ I (fun x => f x + g x) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨U, hUo, h1U, _, hCW⟩ :=
        TINT_LEM_00025_cartan_weil_quasi_additivity TG hLCH hf₀ hf₀nn hf₀ne hf hfnn hg hgnn hε
      obtain ⟨N, hN⟩ := hVbase U hUo h1U
      have hev : ∀ᶠ m in atTop,
          TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f +
            TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) g ≤
          TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (fun x => f x + g x) + ε := by
        rw [Filter.eventually_atTop]
        refine ⟨N, fun m hm => hCW (φ (diag m)) (hφ_cc (diag m)) (hφ_nn (diag m))
          (hφ_ne (diag m)) ((hφ_supp (diag m)).trans (hN (diag m) (le_trans hm (hdiag_strict.id_le m))))⟩
      exact le_of_tendsto_of_tendsto ((hI_lim hf hfnn).add (hI_lim hg hgnn))
        ((hI_lim hfg_cc hfg_nn).add tendsto_const_nhds) hev
    exact le_antisymm hsub hsup
  · intro f hf hfnn lam hlam
    have hlf_cc := cc_smul' TG.top hf lam
    have hlf_nn : ∀ x, 0 ≤ lam * f x := fun x => mul_nonneg (le_of_lt hlam) (hfnn x)
    have h1 := hI_lim hlf_cc hlf_nn
    have h2 : Tendsto (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (fun x => lam * f x))
        atTop (𝓝 (lam * I f)) := by
      have hEq : (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) (fun x => lam * f x)) =
          fun m => lam * TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f :=
        funext fun m =>
          ((hprops.2.1 hf hfnn hf hfnn (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).2.1
            lam hlam).2
      rw [hEq]
      exact (hI_lim hf hfnn).const_mul lam
    exact tendsto_nhds_unique h1 h2
  · intro a f hf hfnn
    have hLaf_cc := ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 f a hf).1.1
    have hLaf_nn : ∀ x, 0 ≤ TINT_DEF_00063_leftTranslate a f x := fun x => hfnn _
    have h1 := hI_lim hLaf_cc hLaf_nn
    have hEq : (fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m))
        (TINT_DEF_00063_leftTranslate a f)) =
        fun m => TINT_DEF_00065_normHaarRatio f₀ (φ (diag m)) f :=
      funext fun m =>
        ((hprops.2.1 hf hfnn hf hfnn (hφ_cc (diag m)) (hφ_nn (diag m)) (hφ_ne (diag m))).1 a).2
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 (hI_lim hf hfnn)

/-! ### `TINT-LEM-00026` (§17.4.5, `BPI`): Teorema de Tychonoff en productos de intervalos reales -/

/-- `TINT-LEM-00026` (Parte 1a): Producto cartesiano `∏_{s ∈ S} [a_s, b_s]`. -/
def TINT_LEM_00026_PiIcc {S : Type*} (a b : S → ℝ) : Type _ :=
  { x : S → ℝ // ∀ s : S, a s ≤ x s ∧ x s ≤ b s }

/-- `TINT-LEM-00026` (Parte 1b): Topología producto autocontenida sobre `∏_{s ∈ S} [a_s, b_s]`,
generada por cajas finitas de cilindros `⋂_{s ∈ F} π_s⁻¹((x_s - ε, x_s + ε) ∩ [a_s, b_s])`. -/
def TINT_LEM_00026_piIccTop {S : Type*} (a b : S → ℝ) :
    TINT_DEF_00060_TopSpace (TINT_LEM_00026_PiIcc a b) where
  IsOpen W := ∀ x ∈ W, ∃ (F : Finset S) (ε : ℝ), 0 < ε ∧
    ∀ y : TINT_LEM_00026_PiIcc a b, (∀ s ∈ F, |y.1 s - x.1 s| < ε) → y ∈ W
  isOpen_empty := fun _ hx => False.elim hx
  isOpen_univ := fun _ _ => ⟨∅, 1, zero_lt_one, fun _ _ => trivial⟩
  isOpen_inter := fun hW₁ hW₂ x hx => by
    classical
    obtain ⟨F₁, ε₁, hε₁, hsub₁⟩ := hW₁ x hx.1
    obtain ⟨F₂, ε₂, hε₂, hsub₂⟩ := hW₂ x hx.2
    refine ⟨F₁ ∪ F₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy => ⟨?_, ?_⟩⟩
    · exact hsub₁ y fun s hs => lt_of_lt_of_le (hy s (Finset.mem_union_left F₂ hs)) (min_le_left _ _)
    · exact hsub₂ y fun s hs => lt_of_lt_of_le (hy s (Finset.mem_union_right F₁ hs)) (min_le_right _ _)
  isOpen_sUnion := fun 𝒮 h𝒮 x hx => by
    obtain ⟨W, hW𝒮, hxW⟩ := hx
    obtain ⟨F, ε, hε, hsub⟩ := h𝒮 W hW𝒮 x hxW
    exact ⟨F, ε, hε, fun y hy => ⟨W, hW𝒮, hsub y hy⟩⟩

/-- `TINT-LEM-00026` (Parte 1c): Propiedad de intersección finita (PIF) para una familia de
subconjuntos. -/
def TINT_LEM_00026_HasFIP {X : Type*} (ℱ : Set (Set X)) : Prop :=
  ℱ.Nonempty ∧ ∀ G : Finset (Set X), (∀ F ∈ G, F ∈ ℱ) → (⋂ F ∈ G, F).Nonempty

/-- `TINT-LEM-00026` (Parte 1d): Filtro propio autocontenido sobre un conjunto `X`. -/
def TINT_LEM_00026_ProperFilter {X : Type*} (𝒢 : Set (Set X)) : Prop :=
  (∅ : Set X) ∉ 𝒢 ∧
  Set.univ ∈ 𝒢 ∧
  (∀ A B : Set X, A ∈ 𝒢 → B ∈ 𝒢 → A ∩ B ∈ 𝒢) ∧
  (∀ A B : Set X, A ∈ 𝒢 → A ⊆ B → B ∈ 𝒢)

/-- `TINT-LEM-00026` (Parte 1e): Filtro propio maximal (decide todo `A ⊆ X`: `A ∈ 𝒰 ∨ Aᶜ ∈ 𝒰`). -/
def TINT_LEM_00026_IsMaxProperFilter {X : Type*} (𝒰 : Set (Set X)) : Prop :=
  TINT_LEM_00026_ProperFilter 𝒰 ∧ ∀ A : Set X, A ∈ 𝒰 ∨ Aᶜ ∈ 𝒰

/-- Todo cilindro abierto `π_s⁻¹(U)` es abierto en `TINT_LEM_00026_piIccTop`. -/
lemma piIccTop_isOpen_cylinder {S : Type*} (a b : S → ℝ) (s : S)
    {U : Set ℝ} (hUo : IsOpen U) :
    (TINT_LEM_00026_piIccTop a b).IsOpen { x : TINT_LEM_00026_PiIcc a b | x.1 s ∈ U } := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo (x.1 s) hx
  refine ⟨{s}, ε, hε, fun y hy => ?_⟩
  apply hball
  rw [Metric.mem_ball, Real.dist_eq]
  exact hy s (Finset.mem_singleton_self s)

/-- Principio del ideal primo booleano (`BPI`): todo filtro propio se extiende a un filtro propio
maximal (en `ZF` esta afirmación es exactamente `BPI`; en Lean 4 se certifica mediante
`zorn_subset_nonempty`). -/
private lemma extend_properFilter_to_max {X : Type*} {𝒢 : Set (Set X)}
    (h𝒢 : TINT_LEM_00026_ProperFilter 𝒢) :
    ∃ 𝒰 : Set (Set X), 𝒢 ⊆ 𝒰 ∧ TINT_LEM_00026_IsMaxProperFilter 𝒰 := by
  let 𝒮 : Set (Set (Set X)) := { ℱ | TINT_LEM_00026_ProperFilter ℱ ∧ 𝒢 ⊆ ℱ }
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ 𝒮, ∀ ℱ ∈ c, ℱ ⊆ ub := by
    intro c hcS hcChain hcne
    refine ⟨⋃₀ c, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, fun ℱ hℱ => Set.subset_sUnion_of_mem hℱ⟩
    · rintro ⟨ℱ, hℱc, hEmpty⟩
      exact (hcS hℱc).1.1 hEmpty
    · obtain ⟨ℱ₀, hℱ₀c⟩ := hcne
      exact ⟨ℱ₀, hℱ₀c, (hcS hℱ₀c).1.2.1⟩
    · rintro A B ⟨ℱ₁, hℱ₁c, hA⟩ ⟨ℱ₂, hℱ₂c, hB⟩
      rcases hcChain.total hℱ₁c hℱ₂c with h12 | h21
      · exact ⟨ℱ₂, hℱ₂c, (hcS hℱ₂c).1.2.2.1 A B (h12 hA) hB⟩
      · exact ⟨ℱ₁, hℱ₁c, (hcS hℱ₁c).1.2.2.1 A B hA (h21 hB)⟩
    · rintro A B ⟨ℱ, hℱc, hA⟩ hAB
      exact ⟨ℱ, hℱc, (hcS hℱc).1.2.2.2 A B hA hAB⟩
    · obtain ⟨ℱ₀, hℱ₀c⟩ := hcne
      exact (hcS hℱ₀c).2.trans (Set.subset_sUnion_of_mem hℱ₀c)
  obtain ⟨𝒰, h𝒢𝒰, h𝒰max⟩ := zorn_subset_nonempty 𝒮 hchain 𝒢 ⟨h𝒢, Set.Subset.rfl⟩
  refine ⟨𝒰, h𝒢𝒰, h𝒰max.prop.1, fun A => ?_⟩
  by_contra hneither
  rw [not_or] at hneither
  have hmeet : ∀ B ∈ 𝒰, (A ∩ B).Nonempty := by
    intro B hB
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : B ⊆ Aᶜ := fun x hxB hxA => Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hxA, hxB⟩
    exact hneither.2 (h𝒰max.prop.1.2.2.2 B Aᶜ hB hsub)
  let 𝒰' : Set (Set X) := { C : Set X | ∃ B ∈ 𝒰, A ∩ B ⊆ C }
  have h𝒰'S : 𝒰' ∈ 𝒮 := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨B, hB, hsub⟩
      obtain ⟨x, hx⟩ := hmeet B hB
      exact hsub hx
    · exact ⟨Set.univ, h𝒰max.prop.1.2.1, Set.subset_univ _⟩
    · rintro C₁ C₂ ⟨B₁, hB₁, h1⟩ ⟨B₂, hB₂, h2⟩
      refine ⟨B₁ ∩ B₂, h𝒰max.prop.1.2.2.1 B₁ B₂ hB₁ hB₂, fun x hx =>
        ⟨h1 ⟨hx.1, hx.2.1⟩, h2 ⟨hx.1, hx.2.2⟩⟩⟩
    · rintro C₁ C₂ ⟨B, hB, h1⟩ h12
      exact ⟨B, hB, h1.trans h12⟩
    · intro B hB
      exact ⟨B, h𝒢𝒰 hB, Set.inter_subset_right⟩
  have hsub : 𝒰 ⊆ 𝒰' := fun B hB => ⟨B, hB, Set.inter_subset_right⟩
  have hEq : 𝒰' ⊆ 𝒰 := h𝒰max.le_of_ge h𝒰'S hsub
  have hA_in : A ∈ 𝒰' := ⟨Set.univ, h𝒰max.prop.1.2.1, Set.inter_subset_left⟩
  exact hneither.1 (hEq hA_in)

/-- `TINT-LEM-00026` (`BPI`, §17.4.5): Teorema de Tychonoff para productos arbitrarios de
intervalos reales cerrados y acotados (compacidad y caracterización por PIF en cerrados). -/
theorem TINT_LEM_00026_tychonoff_Icc_pi {S : Type*} (a b : S → ℝ) (hab : ∀ s, a s ≤ b s) :
    (∀ ℱ : Set (Set (TINT_LEM_00026_PiIcc a b)),
      (∀ F ∈ ℱ, TINT_DEF_00060_IsClosed (TINT_LEM_00026_piIccTop a b) F) →
      TINT_LEM_00026_HasFIP ℱ → (⋂₀ ℱ).Nonempty) ∧
    TINT_DEF_00060_IsCompact (TINT_LEM_00026_piIccTop a b) Set.univ := by
  classical
  let P := TINT_LEM_00026_PiIcc a b
  let TP := TINT_LEM_00026_piIccTop a b
  have hFIP : ∀ ℱ : Set (Set P),
      (∀ F ∈ ℱ, TINT_DEF_00060_IsClosed TP F) →
      TINT_LEM_00026_HasFIP ℱ → (⋂₀ ℱ).Nonempty := by
    intro ℱ hℱclosed hℱfip
    let 𝒢 : Set (Set P) :=
      { A : Set P | ∃ G : Finset (Set P), (∀ F ∈ G, F ∈ ℱ) ∧ (⋂ F ∈ G, F) ⊆ A }
    have h𝒢prop : TINT_LEM_00026_ProperFilter 𝒢 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨G, hGℱ, hsub⟩
        obtain ⟨x, hx⟩ := hℱfip.2 G hGℱ
        exact hsub hx
      · exact ⟨∅, fun _ h => False.elim (Finset.notMem_empty _ h), Set.subset_univ _⟩
      · rintro A B ⟨G₁, hG₁, h1⟩ ⟨G₂, hG₂, h2⟩
        refine ⟨G₁ ∪ G₂, fun F hF => by
          rcases Finset.mem_union.mp hF with h | h
          · exact hG₁ F h
          · exact hG₂ F h, fun x hx => ⟨h1 ?_, h2 ?_⟩⟩
        · exact Set.mem_iInter₂.mpr fun F hF => Set.mem_iInter₂.mp hx F (Finset.mem_union_left G₂ hF)
        · exact Set.mem_iInter₂.mpr fun F hF => Set.mem_iInter₂.mp hx F (Finset.mem_union_right G₁ hF)
      · rintro A B ⟨G, hG, h1⟩ hAB
        exact ⟨G, hG, h1.trans hAB⟩
    obtain ⟨𝒰, h𝒢𝒰, h𝒰max⟩ := extend_properFilter_to_max h𝒢prop
    have hℱ𝒰 : ℱ ⊆ 𝒰 := fun F hF => h𝒢𝒰 ⟨{F}, fun F' hF' => by
      rw [Finset.mem_singleton.mp hF']; exact hF, fun x hx =>
      Set.mem_iInter₂.mp hx F (Finset.mem_singleton_self F)⟩
    have hmax_union : ∀ A B : Set P, A ∪ B ∈ 𝒰 → A ∈ 𝒰 ∨ B ∈ 𝒰 := by
      intro A B hAB
      by_contra hnot
      rw [not_or] at hnot
      have hAc : Aᶜ ∈ 𝒰 := (h𝒰max.2 A).resolve_left hnot.1
      have hBc : Bᶜ ∈ 𝒰 := (h𝒰max.2 B).resolve_left hnot.2
      have hI : (A ∪ B) ∩ (Aᶜ ∩ Bᶜ) ∈ 𝒰 :=
        h𝒰max.1.2.2.1 _ _ hAB (h𝒰max.1.2.2.1 _ _ hAc hBc)
      have hEq : (A ∪ B) ∩ (Aᶜ ∩ Bᶜ) = ∅ := by ext x; simp; tauto
      rw [hEq] at hI
      exact h𝒰max.1.1 hI
    -- Coordenada determinista `x_s := sSup { t ∈ [a_s, b_s] | { y | t ≤ y_s } ∈ 𝒰 }`
    let Ts (s : S) : Set ℝ := { t : ℝ | a s ≤ t ∧ t ≤ b s ∧ { y : P | t ≤ y.1 s } ∈ 𝒰 }
    have hTs_ne : ∀ s, (Ts s).Nonempty := fun s => by
      refine ⟨a s, le_rfl, hab s, ?_⟩
      have hEq : { y : P | a s ≤ y.1 s } = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun y => (y.2 s).1
      rw [hEq]; exact h𝒰max.1.2.1
    have hTs_bdd : ∀ s, BddAbove (Ts s) := fun s => ⟨b s, fun _ ht => ht.2.1⟩
    let xval : S → ℝ := fun s => sSup (Ts s)
    have hx_bounds : ∀ s, a s ≤ xval s ∧ xval s ≤ b s := fun s =>
      ⟨le_csSup (hTs_bdd s) ⟨le_rfl, hab s, by
        have hEq : { y : P | a s ≤ y.1 s } = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun y => (y.2 s).1
        rw [hEq]; exact h𝒰max.1.2.1⟩,
       csSup_le (hTs_ne s) fun _ ht => ht.2.1⟩
    let x : P := ⟨xval, hx_bounds⟩
    have hcoord_in : ∀ (s : S) (ε : ℝ), 0 < ε → { y : P | |y.1 s - x.1 s| < ε } ∈ 𝒰 := by
      intro s ε hε
      let A₁ : Set P := { y : P | y.1 s ≤ x.1 s - ε }
      let A₂ : Set P := { y : P | |y.1 s - x.1 s| < ε }
      let A₃ : Set P := { y : P | x.1 s + ε ≤ y.1 s }
      have hcov : (A₁ ∪ A₂) ∪ A₃ = Set.univ := by
        ext y
        simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, A₁, A₂, A₃, abs_lt]
        rcases le_or_gt (y.1 s) (x.1 s - ε) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt (x.1 s + ε) (y.1 s) with h3 | h3
          · exact Or.inr h3
          · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      have huniv : (A₁ ∪ A₂) ∪ A₃ ∈ 𝒰 := hcov.symm ▸ h𝒰max.1.2.1
      have hnotA₃ : A₃ ∉ 𝒰 := by
        intro hA₃
        by_cases hle : x.1 s + ε ≤ b s
        · have hmem : x.1 s + ε ∈ Ts s :=
            ⟨by linarith [(hx_bounds s).1], hle, hA₃⟩
          have := le_csSup (hTs_bdd s) hmem
          linarith
        · have hempty : A₃ = ∅ := by
            ext y; simp only [A₃, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            linarith [(y.2 s).2]
          rw [hempty] at hA₃
          exact h𝒰max.1.1 hA₃
      have hnotA₁ : A₁ ∉ 𝒰 := by
        intro hA₁
        have hlt : x.1 s - ε < xval s := by dsimp only [x]; linarith
        obtain ⟨t, htTs, htl⟩ := exists_lt_of_lt_csSup (hTs_ne s) hlt
        have hI : A₁ ∩ { y : P | t ≤ y.1 s } ∈ 𝒰 := h𝒰max.1.2.2.1 _ _ hA₁ htTs.2.2
        have hempty : A₁ ∩ { y : P | t ≤ y.1 s } = ∅ := by
          ext y; simp only [A₁, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro h1 h2; linarith
        rw [hempty] at hI
        exact h𝒰max.1.1 hI
      rcases hmax_union (A₁ ∪ A₂) A₃ huniv with h12 | h3
      · exact (hmax_union A₁ A₂ h12).resolve_left hnotA₁
      · exact absurd h3 hnotA₃
    refine ⟨x, fun F hF => ?_⟩
    by_contra hxnotF
    have hFc_open : TP.IsOpen Fᶜ := hℱclosed F hF
    obtain ⟨G, ε, hε, hbox⟩ := hFc_open x hxnotF
    have hbox_mem : { y : P | ∀ s ∈ G, |y.1 s - x.1 s| < ε } ∈ 𝒰 := by
      have hEq : { y : P | ∀ s ∈ G, |y.1 s - x.1 s| < ε } =
          ⋂ s ∈ G, { y : P | |y.1 s - x.1 s| < ε } := by
        ext y; simp
      rw [hEq]
      have hgen : ∀ G₀ : Finset S, (⋂ s ∈ G₀, { y : P | |y.1 s - x.1 s| < ε }) ∈ 𝒰 := by
        intro G₀
        induction G₀ using Finset.induction_on with
        | empty => simpa using h𝒰max.1.2.1
        | @insert s₀ G' _ ih =>
          have h1 : (⋂ s ∈ insert s₀ G', { y : P | |y.1 s - x.1 s| < ε }) =
              { y : P | |y.1 s₀ - x.1 s₀| < ε } ∩
                ⋂ s ∈ G', { y : P | |y.1 s - x.1 s| < ε } := by ext y; simp
          rw [h1]
          exact h𝒰max.1.2.2.1 _ _ (hcoord_in s₀ ε hε) ih
      exact hgen G
    have hFc_in : Fᶜ ∈ 𝒰 := h𝒰max.1.2.2.2 _ _ hbox_mem hbox
    have hF_in : F ∈ 𝒰 := hℱ𝒰 hF
    have hI := h𝒰max.1.2.2.1 F Fᶜ hF_in hFc_in
    rw [Set.inter_compl_self] at hI
    exact h𝒰max.1.1 hI
  refine ⟨hFIP, ?_⟩
  -- Deducción de compacidad desde PIF en cerrados por complementación
  intro 𝒰 h𝒰o h𝒰cov
  by_contra hnofin
  let ℱ : Set (Set P) := { F : Set P | ∃ U ∈ 𝒰, F = Uᶜ }
  have hℱclosed : ∀ F ∈ ℱ, TINT_DEF_00060_IsClosed TP F := by
    rintro _ ⟨U, hU, rfl⟩
    exact isClosed_compl_of_isOpen TP (h𝒰o U hU)
  have hℱne : ℱ.Nonempty := by
    have hx : (⟨a, fun s => ⟨le_rfl, hab s⟩⟩ : P) ∈ ⋃₀ 𝒰 := h𝒰cov trivial
    obtain ⟨U, hU, _⟩ := hx
    exact ⟨Uᶜ, U, hU, rfl⟩
  have hℱfip : TINT_LEM_00026_HasFIP ℱ := by
    refine ⟨hℱne, fun G hGℱ => ?_⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    let pickU : Set P → Set P := fun F => if h : ∃ U ∈ 𝒰, F = Uᶜ then h.choose else ∅
    let G' : Finset (Set P) := G.image pickU
    apply hnofin
    refine ⟨G', fun U hU => ?_, fun y _ => ?_⟩
    · obtain ⟨F, hFG, rfl⟩ := Finset.mem_image.mp hU
      have h : ∃ U ∈ 𝒰, F = Uᶜ := hGℱ F hFG
      dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.1
    · by_contra hnot
      have hyin : y ∈ ⋂ F ∈ G, F := Set.mem_iInter₂.mpr fun F hFG => by
        have h : ∃ U ∈ 𝒰, F = Uᶜ := hGℱ F hFG
        have hFeq : F = (pickU F)ᶜ := by
          dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.2
        rw [hFeq]
        intro hyU
        exact hnot (Set.mem_iUnion₂.mpr ⟨pickU F, Finset.mem_image_of_mem pickU hFG, hyU⟩)
      rw [hempty] at hyin
      exact hyin
  obtain ⟨x, hx⟩ := hFIP ℱ hℱclosed hℱfip
  obtain ⟨U, hU, hxU⟩ := h𝒰cov (Set.mem_univ x)
  exact (hx Uᶜ ⟨U, hU, rfl⟩) hxU

/-! ### `TINT-THM-00091` (§17.4.6, `BPI`): Existencia general de la medida de Haar en todo grupo LCH -/

/-- `TINT-THM-00091` (`BPI`, §17.4.6): Todo grupo LCH arbitrario posee al menos una medida de Haar
izquierda `μL` y al menos una medida de Haar derecha `μR(E) = μL(E⁻¹)`. -/
theorem TINT_THM_00091_haar_existence_general {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG) :
    ∃ μL μR : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top),
      TINT_DEF_00064_IsLeftHaarMeasure TG μL ∧
      TINT_DEF_00064_IsRightHaarMeasure TG μR ∧
      ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets,
        μR E = μL (TINT_DEF_00063_setInv E) := by
  classical
  -- Función de referencia `f₀ ∈ C_c(G)⁺ \ {0}`
  obtain ⟨f₀, hf₀prec, _⟩ := TINT_LEM_00023_lch_urysohn TG.top hLCH
    (isCompact_singleton TG.top 1) TG.top.isOpen_univ (Set.subset_univ _)
  have hf₀ : TINT_DEF_00060_IsCc TG.top f₀ := hf₀prec.1
  have hf₀nn : ∀ x, 0 ≤ f₀ x := fun x => (hf₀prec.2.1 x).1
  have hf₀ne : ∃ x, 0 < f₀ x := ⟨1, by rw [hf₀prec.2.2 1 rfl]; exact zero_lt_one⟩
  have hprops := TINT_LEM_00024_haarRatio_props TG hf₀ hf₀nn hf₀ne
  -- Espacio producto compacto `P := ∏_{f ∈ C_c(G)⁺} [0, (f : f₀)]`
  let S := { f : G → ℝ // TINT_DEF_00060_IsCc TG.top f ∧ ∀ x, 0 ≤ f x }
  let a : S → ℝ := fun _ => 0
  let b : S → ℝ := fun f => TINT_DEF_00065_haarRatio f.1 f₀
  have hab : ∀ s : S, a s ≤ b s := fun s => (hprops.1 s.2.1 s.2.2 hf₀ hf₀nn hf₀ne).2.1
  let P := TINT_LEM_00026_PiIcc a b
  let TP := TINT_LEM_00026_piIccTop a b
  let mkPt (φ : G → ℝ) (hφ : TINT_DEF_00060_IsCc TG.top φ)
      (hφnn : ∀ x, 0 ≤ φ x) (hφne : ∃ x, 0 < φ x) : P :=
    ⟨fun s => TINT_DEF_00065_normHaarRatio f₀ φ s.1, fun s =>
      let h := hprops.2.2 s.2.1 s.2.2 hf₀ hf₀nn hf₀ne hφ hφnn hφne
      ⟨h.2.1, h.2.2.1⟩⟩
  let SV (V : Set G) : Set P :=
    { J : P | ∃ (φ : G → ℝ) (hφ : TINT_DEF_00060_IsCc TG.top φ)
        (hφnn : ∀ x, 0 ≤ φ x) (hφne : ∃ x, 0 < φ x),
        TINT_DEF_00060_supp TG.top φ ⊆ V ∧ J = mkPt φ hφ hφnn hφne }
  let KV (V : Set G) : Set P := TINT_DEF_00060_closure TP (SV V)
  let ℱ : Set (Set P) := { K : Set P | ∃ V : Set G, TG.top.IsOpen V ∧ (1 : G) ∈ V ∧ K = KV V }
  have hSV_ne : ∀ V : Set G, TG.top.IsOpen V → (1 : G) ∈ V → (SV V).Nonempty := by
    intro V hVo h1V
    obtain ⟨φ, hφ1, hφ2⟩ := TINT_LEM_00023_lch_urysohn TG.top hLCH
      (isCompact_singleton TG.top 1) hVo (Set.singleton_subset_iff.mpr h1V)
    exact ⟨mkPt φ hφ1.1 (fun x => (hφ1.2.1 x).1) ⟨1, by rw [hφ1.2.2 1 rfl]; exact zero_lt_one⟩,
      φ, hφ1.1, fun x => (hφ1.2.1 x).1, ⟨1, by rw [hφ1.2.2 1 rfl]; exact zero_lt_one⟩, hφ2.2.2, rfl⟩
  have hℱclosed : ∀ K ∈ ℱ, TINT_DEF_00060_IsClosed TP K := by
    rintro _ ⟨V, _, _, rfl⟩; exact isClosed_closure TP _
  have hℱfip : TINT_LEM_00026_HasFIP ℱ := by
    refine ⟨⟨KV Set.univ, Set.univ, TG.top.isOpen_univ, trivial, rfl⟩, fun Gfin hG => ?_⟩
    let pickV : Set P → Set G := fun K =>
      if h : ∃ V : Set G, TG.top.IsOpen V ∧ (1 : G) ∈ V ∧ K = KV V then h.choose else Set.univ
    let Vint : Set G := ⋂ K ∈ Gfin, pickV K
    have hVinto : TG.top.IsOpen Vint := isOpen_finset_biInter TG.top Gfin fun K hK => by
      have h : ∃ V : Set G, TG.top.IsOpen V ∧ (1 : G) ∈ V ∧ K = KV V := hG K hK
      dsimp only [pickV]; rw [dif_pos h]; exact h.choose_spec.1
    have h1Vint : (1 : G) ∈ Vint := Set.mem_iInter₂.mpr fun K hK => by
      have h : ∃ V : Set G, TG.top.IsOpen V ∧ (1 : G) ∈ V ∧ K = KV V := hG K hK
      dsimp only [pickV]; rw [dif_pos h]; exact h.choose_spec.2.1
    obtain ⟨J, hJV⟩ := hSV_ne Vint hVinto h1Vint
    refine ⟨J, Set.mem_iInter₂.mpr fun K hK => ?_⟩
    have h : ∃ V : Set G, TG.top.IsOpen V ∧ (1 : G) ∈ V ∧ K = KV V := hG K hK
    have hKeq : K = KV (pickV K) := by
      dsimp only [pickV]; rw [dif_pos h]; exact h.choose_spec.2.2
    rw [hKeq]
    obtain ⟨φ, hφ, hφnn, hφne, hsupp, rfl⟩ := hJV
    refine subset_closure TP _ ⟨φ, hφ, hφnn, hφne, ?_, rfl⟩
    exact hsupp.trans (Set.biInter_subset_of_mem hK)
  obtain ⟨Ipt, hIpt⟩ := (TINT_LEM_00026_tychonoff_Icc_pi a b hab).1 ℱ hℱclosed hℱfip
  -- Propiedad de aproximación finita en entornos abiertos `V ∋ 1`
  have happrox : ∀ (V : Set G), TG.top.IsOpen V → (1 : G) ∈ V →
      ∀ (Ffin : Finset S) (η : ℝ), 0 < η →
      ∃ (φ : G → ℝ) (hφ : TINT_DEF_00060_IsCc TG.top φ)
        (hφnn : ∀ x, 0 ≤ φ x) (hφne : ∃ x, 0 < φ x),
        TINT_DEF_00060_supp TG.top φ ⊆ V ∧
        ∀ s ∈ Ffin, |TINT_DEF_00065_normHaarRatio f₀ φ s.1 - Ipt.1 s| < η := by
    intro V hVo h1V Ffin η hη
    have hIin : Ipt ∈ KV V := hIpt (KV V) ⟨V, hVo, h1V, rfl⟩
    let W : Set P := { J : P | ∀ s ∈ Ffin, |J.1 s - Ipt.1 s| < η }
    have hWo : TP.IsOpen W := by
      intro J hJ
      by_cases hFne : Ffin.Nonempty
      · let gaps : Finset ℝ := Ffin.image fun s => η - |J.1 s - Ipt.1 s|
        have hgap_ne : gaps.Nonempty := hFne.image _
        let δ := gaps.min' hgap_ne
        have hδ : 0 < δ := by
          obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgap_ne)
          dsimp only [δ]; rw [← hEq]; linarith [hJ s hs]
        refine ⟨Ffin, δ, hδ, fun J' hJ' s hs => ?_⟩
        have h1 : δ ≤ η - |J.1 s - Ipt.1 s| := Finset.min'_le gaps _ (Finset.mem_image_of_mem _ hs)
        have h2 := hJ' s hs
        have htri : |J'.1 s - Ipt.1 s| ≤ |J'.1 s - J.1 s| + |J.1 s - Ipt.1 s| := by
          have : J'.1 s - Ipt.1 s = (J'.1 s - J.1 s) + (J.1 s - Ipt.1 s) := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hFne
        exact ⟨∅, 1, zero_lt_one, fun J' _ s hs => False.elim (by simp [hFne] at hs)⟩
    have hIinW : Ipt ∈ W := fun s _ => by simpa using hη
    obtain ⟨J, hJW, hJSV⟩ := (mem_closure_iff TP).mp hIin W hWo hIinW
    obtain ⟨φ, hφ, hφnn, hφne, hsupp, rfl⟩ := hJSV
    exact ⟨φ, hφ, hφnn, hφne, hsupp, fun s hs => hJW s hs⟩
  -- Definición de `I : (G → ℝ) → ℝ` sobre `C_c(G)⁺`
  let I : (G → ℝ) → ℝ := fun f =>
    if h : TINT_DEF_00060_IsCc TG.top f ∧ ∀ x, 0 ≤ f x then Ipt.1 ⟨f, h⟩ else 0
  have hI_eq : ∀ {f : G → ℝ} (hf : TINT_DEF_00060_IsCc TG.top f) (hfnn : ∀ x, 0 ≤ f x),
      I f = Ipt.1 ⟨f, hf, hfnn⟩ := fun hf hfnn => by dsimp only [I]; rw [dif_pos ⟨hf, hfnn⟩]
  -- Existencia de `μL` vía `leftHaar_of_positive_cone_functional`
  have hμL_ex : ∃ μL : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top),
      TINT_DEF_00064_IsLeftHaarMeasure TG μL := by
    refine leftHaar_of_positive_cone_functional TG hLCH I hf₀ hf₀nn ?_ ?_ ?_ ?_ ?_ ?_
    · intro f hf hfnn
      rw [hI_eq hf hfnn]; exact (Ipt.2 ⟨f, hf, hfnn⟩).1
    · let s0 : S := ⟨fun _ => 0, cc_zero' TG.top, fun _ => le_rfl⟩
      rw [hI_eq s0.2.1 s0.2.2]
      refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (abs_nonneg _))
      obtain ⟨φ, hφ, hφnn, hφne, _, hnear⟩ :=
        happrox Set.univ TG.top.isOpen_univ trivial {s0} η hη
      have h1 := hnear s0 (Finset.mem_singleton_self s0)
      have h0 : TINT_DEF_00065_normHaarRatio f₀ φ (fun _ => 0) = 0 :=
        (hprops.2.1 hf₀ hf₀nn hf₀ hf₀nn hφ hφnn hφne).2.2.2.2.1
      rw [h0, zero_sub, abs_neg] at h1
      linarith
    · let sf₀ : S := ⟨f₀, hf₀, hf₀nn⟩
      rw [hI_eq sf₀.2.1 sf₀.2.2]
      have hdiff0 : |Ipt.1 sf₀ - 1| = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (abs_nonneg _)
        obtain ⟨φ, hφ, hφnn, hφne, _, hnear⟩ :=
          happrox Set.univ TG.top.isOpen_univ trivial {sf₀} η hη
        have h1 := hnear sf₀ (Finset.mem_singleton_self sf₀)
        have h1v : TINT_DEF_00065_normHaarRatio f₀ φ f₀ = 1 :=
          (hprops.2.1 hf₀ hf₀nn hf₀ hf₀nn hφ hφnn hφne).2.2.2.2.2
        rw [h1v, abs_sub_comm] at h1
        linarith
      linarith [abs_eq_zero.mp hdiff0]
    · intro f g hf hfnn hg hgnn
      let sf : S := ⟨f, hf, hfnn⟩
      let sg : S := ⟨g, hg, hgnn⟩
      let sfg : S := ⟨fun x => f x + g x, cc_add' TG.top hf hg, fun x => add_nonneg (hfnn x) (hgnn x)⟩
      rw [hI_eq sfg.2.1 sfg.2.2, hI_eq sf.2.1 sf.2.2, hI_eq sg.2.1 sg.2.2]
      have hdiff0 : |Ipt.1 sf + Ipt.1 sg - Ipt.1 sfg| = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
        have hε4 : 0 < ε / 4 := by linarith
        obtain ⟨V, hVo, h1V, _, hCW⟩ :=
          TINT_LEM_00025_cartan_weil_quasi_additivity TG hLCH hf₀ hf₀nn hf₀ne hf hfnn hg hgnn hε4
        obtain ⟨φ, hφ, hφnn, hφne, hsupp, hnear⟩ :=
          happrox V hVo h1V ({sf, sg, sfg} : Finset S) (ε / 4) hε4
        have h1 := hnear sf (by simp)
        have h2 := hnear sg (by simp)
        have h3 := hnear sfg (by simp)
        have hsub := (hprops.2.1 hf hfnn hg hgnn hφ hφnn hφne).2.2.2.1.2
        have hsup := hCW φ hφ hφnn hφne hsupp
        have hJdiff : |TINT_DEF_00065_normHaarRatio f₀ φ f + TINT_DEF_00065_normHaarRatio f₀ φ g -
            TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f x + g x)| ≤ ε / 4 := by
          rw [abs_le]; constructor <;> linarith
        rw [abs_sub_comm] at h1 h2
        have htri : Ipt.1 sf + Ipt.1 sg - Ipt.1 sfg =
            (Ipt.1 sf - TINT_DEF_00065_normHaarRatio f₀ φ f) +
            ((Ipt.1 sg - TINT_DEF_00065_normHaarRatio f₀ φ g) +
            ((TINT_DEF_00065_normHaarRatio f₀ φ f + TINT_DEF_00065_normHaarRatio f₀ φ g -
              TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f x + g x)) +
            (TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f x + g x) - Ipt.1 sfg))) := by ring
        rw [htri]
        have t1 := abs_add_le (Ipt.1 sf - TINT_DEF_00065_normHaarRatio f₀ φ f)
          ((Ipt.1 sg - TINT_DEF_00065_normHaarRatio f₀ φ g) +
            ((TINT_DEF_00065_normHaarRatio f₀ φ f + TINT_DEF_00065_normHaarRatio f₀ φ g -
              TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f x + g x)) +
            (TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f x + g x) - Ipt.1 sfg)))
        have t2 := abs_add_le (Ipt.1 sg - TINT_DEF_00065_normHaarRatio f₀ φ g)
          ((TINT_DEF_00065_normHaarRatio f₀ φ f + TINT_DEF_00065_normHaarRatio f₀ φ g -
              TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f x + g x)) +
            (TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f x + g x) - Ipt.1 sfg))
        have t3 := abs_add_le (TINT_DEF_00065_normHaarRatio f₀ φ f +
          TINT_DEF_00065_normHaarRatio f₀ φ g -
          TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f x + g x))
          (TINT_DEF_00065_normHaarRatio f₀ φ (fun x => f x + g x) - Ipt.1 sfg)
        linarith
      linarith [abs_eq_zero.mp hdiff0]
    · intro f hf hfnn lam hlam
      let sf : S := ⟨f, hf, hfnn⟩
      let slf : S := ⟨fun x => lam * f x, cc_smul' TG.top hf lam,
        fun x => mul_nonneg (le_of_lt hlam) (hfnn x)⟩
      rw [hI_eq slf.2.1 slf.2.2, hI_eq sf.2.1 sf.2.2]
      have hdiff0 : |Ipt.1 slf - lam * Ipt.1 sf| = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
        have hη : 0 < ε / (1 + lam) := by positivity
        obtain ⟨φ, hφ, hφnn, hφne, _, hnear⟩ :=
          happrox Set.univ TG.top.isOpen_univ trivial ({sf, slf} : Finset S) (ε / (1 + lam)) hη
        have h1 := hnear sf (by simp)
        have h2 := hnear slf (by simp)
        have hhom := ((hprops.2.1 hf hfnn hf hfnn hφ hφnn hφne).2.1 lam hlam).2
        have hEq : Ipt.1 slf - lam * Ipt.1 sf =
            (Ipt.1 slf - TINT_DEF_00065_normHaarRatio f₀ φ slf.1) +
              lam * (TINT_DEF_00065_normHaarRatio f₀ φ sf.1 - Ipt.1 sf) := by
          dsimp only [sf, slf]; rw [hhom]; ring
        rw [hEq]
        have t1 := abs_add_le (Ipt.1 slf - TINT_DEF_00065_normHaarRatio f₀ φ slf.1)
          (lam * (TINT_DEF_00065_normHaarRatio f₀ φ sf.1 - Ipt.1 sf))
        rw [abs_mul, abs_of_pos hlam, abs_sub_comm (Ipt.1 slf)] at t1
        have hsum : ε / (1 + lam) + lam * (ε / (1 + lam)) = ε := by
          have : 1 + lam ≠ 0 := by linarith
          field_simp
        have hm := mul_lt_mul_of_pos_left h1 hlam
        linarith
      linarith [abs_eq_zero.mp hdiff0]
    · intro a f hf hfnn
      let sf : S := ⟨f, hf, hfnn⟩
      let sLf : S := ⟨TINT_DEF_00063_leftTranslate a f,
        ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 f a hf).1.1, fun _ => hfnn _⟩
      rw [hI_eq sLf.2.1 sLf.2.2, hI_eq sf.2.1 sf.2.2]
      have hdiff0 : |Ipt.1 sLf - Ipt.1 sf| = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
        obtain ⟨φ, hφ, hφnn, hφne, _, hnear⟩ :=
          happrox Set.univ TG.top.isOpen_univ trivial ({sf, sLf} : Finset S) (ε / 2) (by linarith)
        have h1 := hnear sf (by simp)
        have h2 := hnear sLf (by simp)
        have hinv := ((hprops.2.1 hf hfnn hf hfnn hφ hφnn hφne).1 a).2
        have hEq : Ipt.1 sLf - Ipt.1 sf =
            (Ipt.1 sLf - TINT_DEF_00065_normHaarRatio f₀ φ sLf.1) +
              (TINT_DEF_00065_normHaarRatio f₀ φ sf.1 - Ipt.1 sf) := by
          dsimp only [sf, sLf]; rw [hinv]; ring
        rw [hEq]
        have t1 := abs_add_le (Ipt.1 sLf - TINT_DEF_00065_normHaarRatio f₀ φ sLf.1)
          (TINT_DEF_00065_normHaarRatio f₀ φ sf.1 - Ipt.1 sf)
        rw [abs_sub_comm (Ipt.1 sLf)] at t1
        linarith
      linarith [abs_eq_zero.mp hdiff0]
  obtain ⟨μL, hμL⟩ := hμL_ex
  -- Construcción de la medida de Haar derecha `μR(E) := μL(E⁻¹)` vía `homeoPullbackMeasure`
  let μR := homeoPullbackMeasure (fun x : G => x⁻¹) (fun x : G => x⁻¹)
    TG.inv_continuous inv_inv inv_inv μL
  have him_inv : ∀ E : Set G, (fun x : G => x⁻¹) '' E = TINT_DEF_00063_setInv E := by
    intro E; ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_setInv] using hy
    · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
  have hμR_eq : ∀ E : Set G, μR E = μL (TINT_DEF_00063_setInv E) := fun E => by
    change μL ((fun x : G => x⁻¹) '' E) = _; rw [him_inv]
  have hμR_radon : TINT_DEF_00061_IsRadonMeasure TG.top μR :=
    homeoPullbackMeasure_isRadon (fun x : G => x⁻¹) (fun x : G => x⁻¹)
      TG.inv_continuous TG.inv_continuous inv_inv inv_inv μL hμL.1
  have hμR_nonnull : ∃ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μR E ≠ 0 := by
    obtain ⟨E, hEm, hEne⟩ := hμL.2.1
    refine ⟨TINT_DEF_00063_setInv E, ?_, ?_⟩
    · rw [← him_inv]
      exact image_mem_borelSigmaTop_homeo (fun x : G => x⁻¹) (fun x : G => x⁻¹)
        TG.inv_continuous inv_inv inv_inv hEm
    · rw [hμR_eq]
      have hinv2 : TINT_DEF_00063_setInv (TINT_DEF_00063_setInv E) = E := by
        ext x; simp [TINT_DEF_00063_setInv]
      rwa [hinv2]
  have hμR_inv : ∀ (a : G) (E : Set G), E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets →
      μR (TINT_DEF_00063_rightMulSet E a) = μR E := by
    intro a E hEm
    rw [hμR_eq, hμR_eq]
    have hEq : TINT_DEF_00063_setInv (TINT_DEF_00063_rightMulSet E a) =
        TINT_DEF_00063_leftMulSet a⁻¹ (TINT_DEF_00063_setInv E) := by
      ext z; constructor
      · rintro ⟨x, hxE, hxa⟩
        refine ⟨x⁻¹, by simpa [TINT_DEF_00063_setInv] using hxE, ?_⟩
        have := congrArg (·⁻¹) hxa
        simpa [mul_inv_rev] using this
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y⁻¹, hy, ?_⟩
        simp [mul_inv_rev]
    rw [hEq]
    have hEm' : TINT_DEF_00063_setInv E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets := by
      rw [← him_inv]
      exact image_mem_borelSigmaTop_homeo (fun x : G => x⁻¹) (fun x : G => x⁻¹)
        TG.inv_continuous inv_inv inv_inv hEm
    exact hμL.2.2 a⁻¹ (TINT_DEF_00063_setInv E) hEm'
  exact ⟨μL, μR, hμL, ⟨hμR_radon, hμR_nonnull, hμR_inv⟩, fun E _ => hμR_eq E⟩

end TratadoIntegracion.Chapter17.HaarExistence
