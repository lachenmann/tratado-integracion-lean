import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter15.DaniellElementary
import TratadoIntegracion.Chapter15.DaniellExtension
import TratadoIntegracion.Chapter15.DaniellStoneRepresentation
import TratadoIntegracion.Chapter16.LCHTopologyUrysohn
import TratadoIntegracion.Chapter16.RadonMeasures

/-!
# Capítulo 16, Secciones 16.4 y 16.5 — Teorema de representación de Riesz–Markov–Kakutani,
  puente con Daniell–Stone, densidad de `C_c(X)` en `L^p(μ)` y teorema de Lusin en LCH

Certificación en nivel `lean-structural` sobre `ℝ` de los cuatro resultados de §§16.4–16.5 de
`TINT-C16 v1.0.0` (todos en `choice-use: DC`; cero `AC` pleno; cero imports directos ni
transitivos de módulos con elección plena):

- `TINT-THM-00086` (`DC`, §16.4.1): Teorema de representación de Riesz–Markov–Kakutani positivo
  para funcionales lineales positivos `Λ : C_c(X) → ℝ`, con medida exterior `μ*`, espacio de
  medida completo de Carathéodory `(ℳ_Λ, μ̄)`, restricción de Radon única `μ = μ̄|_{ℬ(X)}` y
  las cuatro fórmulas variacionales exactas (abiertos, regularidad exterior, compactos y
  regularidad interior en abiertos y conjuntos de medida finita).
- `TINT-PRO-00073` (`DC`, §16.4.2): Puente exacto entre Riesz–Markov–Kakutani y Daniell–Stone:
  cota local `|Λ(f)| ≤ C_K sup_K |f|` y carácter automático de sistema elemental de Daniell con
  condición de Stone, acoplamiento `ℒ¹(Λ) ⊆ ℒ¹(X, ℳ_Λ, μ̄)` con igualdad de integrales
  (blindando la aritmética extendida mediante el nulo boreliano `N_0`), coincidencia en
  `σ(C_c(X))` bajo `σ`-compacidad, e identidad plena en espacios LCH segundo-numerables.
- `TINT-THM-00087` (`DC`, §16.5.1): Densidad de `C_c(X)` en `L^p(X, ℬ(X), μ)` para toda medida
  de Radon positiva `μ` y `1 ≤ p < ∞`.
- `TINT-THM-00088` (`DC`, §16.5.2): Teorema de Lusin en espacios LCH para medidas de Radon
  positivas, con extensión global `g ∈ C_c(X)` construida mediante serie telescópica truncada
  preservando cotas uniformes `|g| ≤ M`.
-/

namespace TratadoIntegracion.Chapter16.RieszMarkovKakutani

open Filter Topology
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter15.DaniellElementary
open TratadoIntegracion.Chapter15.DaniellExtension
open TratadoIntegracion.Chapter15.DaniellStoneRepresentation
open TratadoIntegracion.Chapter16.LCHTopologyUrysohn
open TratadoIntegracion.Chapter16.RadonMeasures

/-! ### Auxiliares sobre `C_c(X)`, `NNExtReal` e integrales elementales -/

private lemma cc_zero {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00060_IsCc T (fun _ : X => (0 : ℝ)) := by
  refine ⟨isContinuousReal_const T 0, ?_⟩
  have hEq : TINT_DEF_00060_supp T (fun _ : X => (0 : ℝ)) = ∅ := by
    unfold TINT_DEF_00060_supp
    simpa using closure_eq_of_isClosed T (isClosed_empty T)
  rw [hEq]; exact isCompact_empty T

private lemma cc_linear {X : Type*} (T : TINT_DEF_00060_TopSpace X)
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

private lemma cc_add {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    TINT_DEF_00060_IsCc T (fun x => f x + g x) := by
  simpa using cc_linear T hf hg 1 1

private lemma cc_sub {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    TINT_DEF_00060_IsCc T (fun x => f x - g x) := by
  have h := cc_linear T hf hg 1 (-1)
  simpa [sub_eq_add_neg] using h

private lemma cc_smul {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (α : ℝ) :
    TINT_DEF_00060_IsCc T (fun x => α * f x) := by
  simpa using cc_linear T hf (cc_zero T) α 0

private lemma cc_mul {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    TINT_DEF_00060_IsCc T (fun x => f x * g x) := by
  refine ⟨isContinuousReal_mul T hf.1 hg.1, ?_⟩
  have hsub : TINT_DEF_00060_supp T (fun x => f x * g x) ⊆ TINT_DEF_00060_supp T g := by
    refine closure_mono T fun x hx => ?_
    intro hgx; apply hx; simp [hgx]
  exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hg.2 (isClosed_closure T _) hsub

private lemma cc_max {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    TINT_DEF_00060_IsCc T (fun x => max (f x) (g x)) := by
  refine ⟨isContinuousReal_max T hf.1 hg.1, ?_⟩
  have hsub : TINT_DEF_00060_supp T (fun x => max (f x) (g x)) ⊆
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

private lemma cc_min {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    TINT_DEF_00060_IsCc T (fun x => min (f x) (g x)) := by
  refine ⟨isContinuousReal_min T hf.1 hg.1, ?_⟩
  have hsub : TINT_DEF_00060_supp T (fun x => min (f x) (g x)) ⊆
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

private lemma cc_posPart {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) :
    TINT_DEF_00060_IsCc T (fun x => max (f x) 0) :=
  cc_max T hf (cc_zero T)

private lemma cc_negPart {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) :
    TINT_DEF_00060_IsCc T (fun x => max (-f x) 0) :=
  cc_max T (by simpa using cc_smul T hf (-1)) (cc_zero T)

private lemma cc_finset_sum {X α : Type*} (T : TINT_DEF_00060_TopSpace X)
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ i ∈ s, TINT_DEF_00060_IsCc T (f i)) :
    TINT_DEF_00060_IsCc T (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cc_zero T
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hEq]
    exact cc_add T (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma nnIntegral_nnIndicator_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A : Set X} (hA : A ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator A) = μ A := by
  let sA : TINT_DEF_00024_SimpleNNFun M :=
    { toFun := TINT_DEF_00024_indicator A
      nonneg := fun x => by unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num
      finite_range := by
        refine Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) ?_
        rintro _ ⟨x, rfl⟩; unfold TINT_DEF_00024_indicator; split_ifs <;> simp
      measurable := realMeasurable_indicator hA }
  have hEqs : TINT_DEF_00024_nnIndicator A = sA.toNNFun := by
    funext x
    dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_SimpleNNFun.toNNFun, sA,
      TINT_DEF_00024_indicator]
    split_ifs <;> rfl
  rw [hEqs, TINT_PRO_00032_consistent_simple μ sA]
  rw [TINT_PRO_00031_repr_independent μ sA ({0} : Finset ℕ) (fun _ => 1) (fun _ => A)
    (fun _ _ => zero_le_one) (fun _ _ => hA)
    (fun x => by simp [sA, TINT_DEF_00024_indicator])]
  rw [Finset.sum_singleton, ofReal_of_nonneg zero_le_one]
  change (1 : TINT_DEF_00015_NNExtReal) * μ A = μ A
  exact one_mul _

private lemma l1IntegralR_eq_nnIntegral_toReal_of_nonneg {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → ℝ} (hf : L1IntegrableR μ f) (hnn : ∀ x, 0 ≤ f x) :
    ofReal (l1IntegralR μ f) = TINT_DEF_00026_nnIntegral μ (fun x => ofReal (f x)) := by
  have hfin : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (f x)) < posInf := by
    have h1 := ((TINT_DEF_00028_l1Integrable_iff_abs μ (ofRealFun f)).mp hf).2
    have hEq : (fun x => extAbs (ofRealFun f x)) = fun x => ofReal (f x) := by
      funext x; dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite, abs_of_nonneg (hnn x)]
    rwa [hEq] at h1
  obtain ⟨r, hr, hEqr⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  have hl1 : l1IntegralR μ f = r := by
    rw [l1IntegralR_of_nonneg μ hnn, hEqr]; rfl
  rw [hl1, hEqr, ofReal_of_nonneg hr]

private lemma ofReal_of_nonpos' {a : ℝ} (ha : a ≤ 0) : ofReal a = 0 := by
  unfold ofReal; simp [max_eq_right ha, zero_def]

private lemma outer_union_le {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X) (A B : Set X) :
    μstar (A ∪ B) ≤ μstar A + μstar B := by
  let E : ℕ → Set X := fun n => match n with | 0 => A | 1 => B | _ + 2 => ∅
  have hcov : A ∪ B ⊆ ⋃ n, E n := by
    rintro x (hxA | hxB)
    · exact Set.mem_iUnion.mpr ⟨0, hxA⟩
    · exact Set.mem_iUnion.mpr ⟨1, hxB⟩
  refine (μstar.mono hcov).trans ((μstar.iUnion_le E).trans ?_)
  refine nnSup_le ?_
  rintro _ ⟨N, rfl⟩
  unfold TINT_DEF_00016_partialSum
  cases N with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, E]
    exact le_add_right _ _
  | succ N =>
    have hsplit : (∑ n ∈ Finset.range (N + 2), μstar (E n)) =
        μstar A + μstar B + ∑ k ∈ Finset.range N, μstar (E (k + 2)) := by
      induction N with
      | zero => simp [E, Finset.sum_range_succ]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
    rw [hsplit]
    have h0 : ∑ k ∈ Finset.range N, μstar (E (k + 2)) = 0 :=
      Finset.sum_eq_zero fun k _ => μstar.empty
    rw [h0, add_zero]

private lemma le_extSup' {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal} (hx : x ∈ A) :
    x ≤ TINT_PRO_00023_extSup A :=
  (TINT_PRO_00023_isLUB_extSup A).1 hx

private lemma extSup_le' {A : Set TINT_DEF_00015_ExtReal} {u : TINT_DEF_00015_ExtReal}
    (hu : ∀ x ∈ A, x ≤ u) : TINT_PRO_00023_extSup A ≤ u :=
  (TINT_PRO_00023_isLUB_extSup A).2 hu

private lemma extInf_le' {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal} (hx : x ∈ A) :
    TINT_PRO_00023_extInf A ≤ x :=
  (TINT_PRO_00023_isGLB_extInf A).1 hx

private lemma le_extInf' {A : Set TINT_DEF_00015_ExtReal} {l : TINT_DEF_00015_ExtReal}
    (hl : ∀ x ∈ A, l ≤ x) : l ≤ TINT_PRO_00023_extInf A :=
  (TINT_PRO_00023_isGLB_extInf A).2 hl

private lemma exists_lt_of_lt_extSup' {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal}
    (hx : x < TINT_PRO_00023_extSup A) : ∃ y ∈ A, x < y := by
  by_contra hnot
  push Not at hnot
  exact not_le_of_gt hx (extSup_le' hnot)

private lemma exists_lt_of_extInf_lt'' {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal}
    (hx : TINT_PRO_00023_extInf A < x) : ∃ y ∈ A, y < x := by
  by_contra hnot
  push Not at hnot
  exact not_le_of_gt hx (le_extInf' hnot)

private lemma extNeg_invol (x : TINT_DEF_00015_ExtReal) : -(-x) = x := by
  cases x with
  | negInf => rfl
  | posInf => rfl
  | finite r => change TINT_DEF_00015_ExtReal.finite (-(-r)) = .finite r; rw [neg_neg]

private lemma nnMeasurable_ofReal_of_extMeasurable {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {h : X → ℝ} (hm : TINT_DEF_00023_ExtMeasurable M (ofRealFun h)) (hnn : ∀ x, 0 ≤ h x) :
    TINT_DEF_00023_NNMeasurable M (fun x => ofReal (h x)) := by
  intro a
  have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < ((fun y => ofReal (h y)) x).toExtReal } =
      { x : X | TINT_DEF_00015_ExtReal.finite a < ofRealFun h x } := by
    ext x; simp only [Set.mem_setOf_eq, ofRealFun, ofReal_of_nonneg (hnn x),
      TINT_DEF_00015_NNExtReal.toExtReal]
  rw [hEq]; exact hm a

private lemma extSmul_one' (x : TINT_DEF_00015_ExtReal) : extSmul 1 x = x := by
  cases x with
  | posInf =>
    unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
    simp [show (0 : ℝ) < 1 by norm_num]
  | negInf =>
    unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
    simp [show (0 : ℝ) < 1 by norm_num]
  | finite r =>
    unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
    simp

private lemma extSmul_zero' (x : TINT_DEF_00015_ExtReal) : extSmul 0 x = .finite 0 := by
  cases x with
  | posInf => unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial; simp
  | negInf => unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial; simp
  | finite r => unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial; simp

private lemma extSmul_neg_one' (x : TINT_DEF_00015_ExtReal) : extSmul (-1) x = -x := by
  cases x with
  | posInf =>
    unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
    simp [show ¬((0 : ℝ) < -1) by norm_num, show (-1 : ℝ) < 0 by norm_num]
  | negInf =>
    unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
    simp [show ¬((0 : ℝ) < -1) by norm_num, show (-1 : ℝ) < 0 by norm_num]
  | finite r =>
    unfold extSmul TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
    simp

private lemma l1_add' {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f g : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable μ f) (hg : TINT_DEF_00028_L1Integrable μ g) :
    TINT_DEF_00028_L1Integrable μ (TINT_DEF_00028_l1Add f g) ∧
    TINT_DEF_00028_l1Integral μ (TINT_DEF_00028_l1Add f g) =
      TINT_DEF_00028_l1Integral μ f + TINT_DEF_00028_l1Integral μ g := by
  have h := TINT_PRO_00033_linearity μ hf hg 1 1
  have hEq : TINT_DEF_00028_l1Add (fun x => extSmul 1 (f x)) (fun x => extSmul 1 (g x)) =
      TINT_DEF_00028_l1Add f g := by funext x; simp [extSmul_one']
  rw [hEq, one_mul, one_mul] at h; exact h

private lemma l1_neg' {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable μ f) :
    TINT_DEF_00028_L1Integrable μ (fun x => -f x) ∧
    TINT_DEF_00028_l1Integral μ (fun x => -f x) = -TINT_DEF_00028_l1Integral μ f := by
  have hmeas : TINT_DEF_00023_ExtMeasurable M (fun x => -f x) := fun a => by
    have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < -f x } =
        ⋃ n : ℕ, { x : X | TINT_DEF_00015_ExtReal.finite (-a - 1 / ((n : ℝ) + 1)) < f x }ᶜ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_compl_iff]
      cases hfx : f x with
      | posInf =>
        constructor
        · intro h; exact False.elim h
        · rintro ⟨n, hn⟩; exact False.elim (hn trivial)
      | negInf =>
        constructor
        · intro _; exact ⟨0, fun h => h⟩
        · intro _; trivial
      | finite r =>
        change a < -r ↔ ∃ n : ℕ, ¬(-a - 1 / ((n : ℝ) + 1) < r)
        constructor
        · intro h
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -a - r by linarith)
          exact ⟨n, by linarith⟩
        · rintro ⟨n, hn⟩
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith [not_lt.mp hn]
    rw [hEq]
    exact M.iUnion_mem _ fun n => M.compl_mem (hf.1 _)
  have hpos : (fun x => extPosPart (-f x)) = fun x => extNegPart (f x) := by
    funext x; cases f x with
    | posInf => rfl
    | negInf => rfl
    | finite r =>
      change extPosPart (.finite (-r)) = extNegPart (.finite r)
      rw [extPosPart_finite, extNegPart_finite]
  have hneg : (fun x => extNegPart (-f x)) = fun x => extPosPart (f x) := by
    funext x; cases f x with
    | posInf => rfl
    | negInf => rfl
    | finite r =>
      change extNegPart (.finite (-r)) = extPosPart (.finite r)
      rw [extPosPart_finite, extNegPart_finite, neg_neg]
  refine ⟨⟨hmeas, by rw [hpos]; exact hf.2.2, by rw [hneg]; exact hf.2.1⟩, ?_⟩
  unfold TINT_DEF_00028_l1Integral
  rw [hpos, hneg]; ring

private lemma extIndicator_nonneg' {X : Type*} (A : Set X) (x : X) :
    TINT_DEF_00015_ExtReal.finite 0 ≤ extIndicator A x := by
  unfold extIndicator TINT_DEF_00024_indicator
  split_ifs <;> show (0 : ℝ) ≤ _ <;> norm_num

private lemma rpow_nonneg' (x p : ℝ) : 0 ≤ TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow; split_ifs
  · exact le_of_lt (TINT_LEM_00011_exp_pos _)
  · exact le_rfl

private lemma rpow_zero' (p : ℝ) : TINT_LEM_00011_rpow 0 p = 0 := by
  unfold TINT_LEM_00011_rpow; simp

private lemma rpow_one_right' {x : ℝ} (hx : 0 ≤ x) : TINT_LEM_00011_rpow x 1 = x := by
  simpa using TINT_LEM_00011_rpow_properties.1 x 1 hx zero_lt_one

private lemma rpow_one_left' {p : ℝ} (hp : 0 < p) : TINT_LEM_00011_rpow 1 p = 1 := by
  have h1 := TINT_LEM_00011_rpow_properties.2.2.1 1 1 p zero_le_one zero_le_one hp
  simp only [mul_one] at h1
  have hpos : 0 < TINT_LEM_00011_rpow 1 p := by
    unfold TINT_LEM_00011_rpow; rw [if_pos zero_lt_one]; exact TINT_LEM_00011_exp_pos _
  nlinarith

private lemma rpow_mono' {a b p : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hp : 0 < p) :
    TINT_LEM_00011_rpow a p ≤ TINT_LEM_00011_rpow b p :=
  (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 p hp).monotoneOn ha (ha.trans hab) hab

private lemma rpow_strictMono' {a b p : ℝ} (ha : 0 ≤ a) (hab : a < b) (hp : 0 < p) :
    TINT_LEM_00011_rpow a p < TINT_LEM_00011_rpow b p :=
  TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 p hp ha (ha.trans (le_of_lt hab)) hab

private lemma rpow_rpow' {a p q : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hq : 0 < q) :
    TINT_LEM_00011_rpow (TINT_LEM_00011_rpow a p) q = TINT_LEM_00011_rpow a (p * q) :=
  TINT_LEM_00011_rpow_properties.2.2.2.2.1 a p q ha hp hq

private lemma realMeasurable_const' {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) (c : ℝ) :
    TINT_DEF_00023_RealMeasurable M (fun _ => c) := fun a => by
  by_cases h : a < c
  · have hEq : { _x : X | TINT_DEF_00015_ExtReal.finite a < ofRealFun (fun _ => c) _x } = Set.univ := by
      ext _; simp [ofRealFun]; exact h
    exact hEq.symm ▸ M.univ_mem
  · have hEq : { _x : X | TINT_DEF_00015_ExtReal.finite a < ofRealFun (fun _ => c) _x } = ∅ := by
      ext _; simp [ofRealFun]; exact not_lt.mp h
    exact hEq.symm ▸ M.empty_mem

private lemma realMeasurable_max' {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {f g : X → ℝ}
    (hf : TINT_DEF_00023_RealMeasurable M f) (hg : TINT_DEF_00023_RealMeasurable M g) :
    TINT_DEF_00023_RealMeasurable M (fun x => max (f x) (g x)) := fun a => by
  have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < ofRealFun (fun y => max (f y) (g y)) x } =
      { x : X | TINT_DEF_00015_ExtReal.finite a < ofRealFun f x } ∪
      { x : X | TINT_DEF_00015_ExtReal.finite a < ofRealFun g x } := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union, ofRealFun]
    change a < max (f x) (g x) ↔ a < f x ∨ a < g x
    exact lt_max_iff
  exact hEq.symm ▸ M.union_mem (hf a) (hg a)

private lemma realMeasurable_abs' {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} {f : X → ℝ}
    (hf : TINT_DEF_00023_RealMeasurable M f) :
    TINT_DEF_00023_RealMeasurable M (fun x => |f x|) := by
  have hEq : (fun x => |f x|) = fun x => max (f x) (-f x) := funext fun _ => abs_eq_max_neg
  rw [hEq]
  exact realMeasurable_max' hf (by simpa using realMeasurable_smul hf (-1))

private lemma extSeries_half_pow {ε : ℝ} (hε : 0 < ε) :
    TINT_DEF_00016_extSeries (fun n => ofReal (ε * (1 / 2 : ℝ) ^ (n + 1))) = ofReal ε := by
  have hhas : HasSum (fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 1)) ε := by
    have h0 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
      have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      norm_num at this; exact this
    have h1 := h0.mul_left (ε / 2)
    have hEq : (fun n : ℕ => ε / 2 * (1 / 2 : ℝ) ^ n) =
        fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 1) := by
      funext n; rw [pow_succ]; ring
    rw [hEq] at h1
    have hval : ε / 2 * 2 = ε := by ring
    rwa [hval] at h1
  rw [extSeries_ofReal_eq_tsum (fun n => by positivity) hhas.summable, hhas.tsum_eq]

private lemma nnFinset_sum_le_sum {α : Type*} (F : Finset α)
    (f g : α → TINT_DEF_00015_NNExtReal) (h : ∀ a ∈ F, f a ≤ g a) :
    (∑ a ∈ F, f a) ≤ ∑ a ∈ F, g a := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add' (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma l1IntegralR_indicator_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A : Set X} (hA : A ∈ M.sets)
    {f : X → ℝ} (hf : L1IntegrableR μ f) (hnn : ∀ x, 0 ≤ f x) (hge : ∀ x ∈ A, 1 ≤ f x) :
    μ A ≤ ofReal (l1IntegralR μ f) := by
  rw [l1IntegralR_eq_nnIntegral_toReal_of_nonneg μ hf hnn, ← nnIntegral_nnIndicator_eq μ hA]
  refine (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => ?_
  unfold TINT_DEF_00024_nnIndicator
  split_ifs with hxA
  · rw [ofReal_of_nonneg (hnn x)]; exact hge x hxA
  · exact zero_le _

private lemma l1IntegralR_le_measure_of_le_indicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A : Set X} (hA : A ∈ M.sets)
    {f : X → ℝ} (hf : L1IntegrableR μ f) (hnn : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ 1) (hzero : ∀ x, x ∉ A → f x = 0) :
    ofReal (l1IntegralR μ f) ≤ μ A := by
  rw [l1IntegralR_eq_nnIntegral_toReal_of_nonneg μ hf hnn, ← nnIntegral_nnIndicator_eq μ hA]
  refine (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => ?_
  unfold TINT_DEF_00024_nnIndicator
  split_ifs with hxA
  · rw [ofReal_of_nonneg (hnn x)]; exact hle x
  · rw [hzero x hxA, ofReal_of_nonneg le_rfl, ← zero_def]

/-! ### `TINT-THM-00086` (§16.4.1, `DC`): Teorema de representación de Riesz–Markov–Kakutani positivo -/

/-- Funcional lineal positivo `Λ : C_c(X) → ℝ`. -/
def TINT_THM_00086_IsPositiveCcFunctional {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (Λ : (X → ℝ) → ℝ) : Prop :=
  (∀ f g : X → ℝ, TINT_DEF_00060_IsCc T f → TINT_DEF_00060_IsCc T g →
    ∀ α β : ℝ, Λ (fun x => α * f x + β * g x) = α * Λ f + β * Λ g) ∧
  (∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → (∀ x, 0 ≤ f x) → 0 ≤ Λ f)

private lemma posCc_zero {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    Λ (fun _ => 0) = 0 := by
  have h := hΛ.1 (fun _ => 0) (fun _ => 0) (cc_zero T) (cc_zero T) 0 0
  simpa using h

private lemma posCc_add {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    Λ (fun x => f x + g x) = Λ f + Λ g := by
  simpa using hΛ.1 f g hf hg 1 1

private lemma posCc_sub {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g) :
    Λ (fun x => f x - g x) = Λ f - Λ g := by
  have h := hΛ.1 f g hf hg 1 (-1)
  simpa [sub_eq_add_neg] using h

private lemma posCc_smul {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (α : ℝ) :
    Λ (fun x => α * f x) = α * Λ f := by
  have h := hΛ.1 f (fun _ => 0) hf (cc_zero T) α 0
  simpa [posCc_zero hΛ] using h

private lemma posCc_mono {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ)
    {f g : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) (hg : TINT_DEF_00060_IsCc T g)
    (hle : ∀ x, f x ≤ g x) : Λ f ≤ Λ g := by
  have hnn := hΛ.2 (fun x => g x - f x) (cc_sub T hg hf) (fun x => sub_nonneg.mpr (hle x))
  rw [posCc_sub hΛ hg hf] at hnn
  linarith

private lemma posCc_finset_sum {X α : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) (s : Finset α) (f : α → X → ℝ)
    (hf : ∀ i ∈ s, TINT_DEF_00060_IsCc T (f i)) :
    Λ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, Λ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using posCc_zero hΛ
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hEq, posCc_add hΛ (hf a (Finset.mem_insert_self a s))
      (cc_finset_sum T s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- `TINT-THM-00086` (Paso 1): Valor en abiertos `μ₀(U) := sup { Λ(f) : f ∈ C_c(X), f ≺ U }`. -/
noncomputable def TINT_THM_00086_rmkOpenVal {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (Λ : (X → ℝ) → ℝ) (U : Set X) : TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnSup
    { s : TINT_DEF_00015_NNExtReal | ∃ f : X → ℝ, TINT_DEF_00060_PrecOpen T f U ∧ s = ofReal (Λ f) }

private lemma rmkOpenVal_empty {X : Type*} (T : TINT_DEF_00060_TopSpace X) {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    TINT_THM_00086_rmkOpenVal T Λ ∅ = 0 := by
  refine le_antisymm ?_ (zero_le _)
  refine nnSup_le ?_
  rintro _ ⟨f, hf, rfl⟩
  have hf0 : f = fun _ => 0 := by
    funext x; by_contra hne
    exact hf.2.2 (subset_closure T _ hne)
  rw [hf0, posCc_zero hΛ, ofReal_of_nonneg le_rfl, ← zero_def]

private lemma rmkOpenVal_mono {X : Type*} (T : TINT_DEF_00060_TopSpace X) (Λ : (X → ℝ) → ℝ)
    {U V : Set X} (hUV : U ⊆ V) :
    TINT_THM_00086_rmkOpenVal T Λ U ≤ TINT_THM_00086_rmkOpenVal T Λ V := by
  refine nnSup_mono ?_
  rintro s ⟨f, hf, rfl⟩
  exact ⟨f, ⟨hf.1, hf.2.1, hf.2.2.trans hUV⟩, rfl⟩

private lemma rmkOpenVal_countable_subadd {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ)
    (U : ℕ → Set X) (hUo : ∀ n, T.IsOpen (U n)) :
    TINT_THM_00086_rmkOpenVal T Λ (⋃ n, U n) ≤
      TINT_DEF_00016_extSeries (fun n => TINT_THM_00086_rmkOpenVal T Λ (U n)) := by
  refine nnSup_le ?_
  rintro _ ⟨f, hf, rfl⟩
  have hKc : TINT_DEF_00060_IsCompact T (TINT_DEF_00060_supp T f) := hf.1.2
  obtain ⟨F, hFcov⟩ := isCompact_indexed_cover T hKc U hUo hf.2.2
  let m : ℕ := if hne : F.Nonempty then F.max' hne + 1 else 0
  have hcov_fin : TINT_DEF_00060_supp T f ⊆ ⋃ j : Fin m, U j.val := by
    intro x hx
    obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.mp (hFcov hx)
    have hne : F.Nonempty := ⟨k, hkF⟩
    have hkm : k < m := by
      dsimp only [m]; rw [dif_pos hne]
      exact Nat.lt_succ_of_le (Finset.le_max' F k hkF)
    exact Set.mem_iUnion.mpr ⟨⟨k, hkm⟩, hxk⟩
  obtain ⟨h, hh_prec, _, hh_sum_one⟩ :=
    TINT_PRO_00071_partition_of_unity T hLCH hKc (fun j : Fin m => U j.val)
      (fun j => hUo j.val) hcov_fin
  have hf_eq : f = fun x => ∑ j : Fin m, f x * h j x := by
    funext x
    rw [← Finset.mul_sum]
    by_cases hxK : x ∈ TINT_DEF_00060_supp T f
    · rw [hh_sum_one x hxK, mul_one]
    · have hfx0 : f x = 0 := by by_contra hne; exact hxK (subset_closure T _ hne)
      simp [hfx0]
  have hfh_prec : ∀ j : Fin m, TINT_DEF_00060_PrecOpen T (fun x => f x * h j x) (U j.val) := by
    intro j
    refine ⟨cc_mul T hf.1 (hh_prec j).1, fun x => ?_, ?_⟩
    · refine ⟨mul_nonneg (hf.2.1 x).1 ((hh_prec j).2.1 x).1, ?_⟩
      calc f x * h j x ≤ 1 * 1 := mul_le_mul (hf.2.1 x).2 ((hh_prec j).2.1 x).2
            ((hh_prec j).2.1 x).1 zero_le_one
        _ = 1 := one_mul 1
    · refine (closure_mono T (fun x hx => ?_)).trans (hh_prec j).2.2
      intro hhj; apply hx; simp [hhj]
  have hΛ_eq : Λ f = ∑ j : Fin m, Λ (fun x => f x * h j x) := by
    conv_lhs => rw [hf_eq]
    exact posCc_finset_sum hΛ Finset.univ (fun j x => f x * h j x)
      (fun j _ => (hfh_prec j).1)
  have hΛ_nn : ∀ j : Fin m, 0 ≤ Λ (fun x => f x * h j x) :=
    fun j => hΛ.2 _ (hfh_prec j).1 (fun x => ((hfh_prec j).2.1 x).1)
  have h1 : ofReal (Λ f) = ∑ j : Fin m, ofReal (Λ (fun x => f x * h j x)) := by
    rw [hΛ_eq]
    have hEq := sum_finite (Finset.univ : Finset (Fin m))
      (fun j => Λ (fun x => f x * h j x)) (fun j _ => hΛ_nn j)
    exact hEq.symm
  rw [h1]
  have h2 : (∑ j : Fin m, ofReal (Λ (fun x => f x * h j x))) ≤
      ∑ j : Fin m, TINT_THM_00086_rmkOpenVal T Λ (U j.val) :=
    nnFinset_sum_le_sum Finset.univ _ _ fun j _ =>
      le_nnSup ⟨fun x => f x * h j x, hfh_prec j, rfl⟩
  refine h2.trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun n => TINT_THM_00086_rmkOpenVal T Λ (U n)) m]
  exact finset_sum_le_extSeries (fun n => TINT_THM_00086_rmkOpenVal T Λ (U n)) (Finset.range m)

/-- `TINT-THM-00086` (Paso 1): Medida exterior de Riesz–Markov–Kakutani `μ*(E) := inf { μ₀(U) : E ⊆ U }`. -/
noncomputable def TINT_THM_00086_rmkOuter {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) (Λ : (X → ℝ) → ℝ)
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) : TINT_DEF_00021_OuterMeasure X where
  toFun E := TINT_PRO_00023_nnInf
    { s : TINT_DEF_00015_NNExtReal | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = TINT_THM_00086_rmkOpenVal T Λ U }
  empty := by
    refine le_antisymm ?_ (zero_le _)
    rw [← rmkOpenVal_empty T hΛ]
    exact nnInf_le ⟨∅, T.isOpen_empty, Set.Subset.rfl, rfl⟩
  mono {A B} hAB := by
    refine nnInf_mono ?_
    rintro s ⟨U, hUo, hBU, rfl⟩
    exact ⟨U, hUo, hAB.trans hBU, rfl⟩
  iUnion_le E := by
    by_cases hinf : TINT_DEF_00016_extSeries (fun n =>
        TINT_PRO_00023_nnInf { s | ∃ U, T.IsOpen U ∧ E n ⊆ U ∧ s = TINT_THM_00086_rmkOpenVal T Λ U }) = posInf
    · rw [hinf]; exact le_posInf _
    · obtain ⟨rS, hrS, hEqS⟩ := (lt_posInf_iff_exists_finite _).mp (ne_posInf_iff_lt_posInf.mp hinf)
      have hterm_fin : ∀ n, TINT_PRO_00023_nnInf
          { s | ∃ U, T.IsOpen U ∧ E n ⊆ U ∧ s = TINT_THM_00086_rmkOpenVal T Λ U } < posInf := fun n =>
        lt_of_le_of_lt (TINT_DEF_00016_term_le_extSeries (fun k =>
          TINT_PRO_00023_nnInf { s | ∃ U, T.IsOpen U ∧ E k ⊆ U ∧ s = TINT_THM_00086_rmkOpenVal T Λ U }) n)
          (ne_posInf_iff_lt_posInf.mp hinf)
      suffices hforall : ∀ ε : ℝ, 0 < ε →
          TINT_PRO_00023_nnInf { s | ∃ U, T.IsOpen U ∧ (⋃ n, E n) ⊆ U ∧ s = TINT_THM_00086_rmkOpenVal T Λ U } ≤
            finite rS hrS + ofReal ε by
        rw [hEqS]
        cases hLHS : TINT_PRO_00023_nnInf
            { s | ∃ U, T.IsOpen U ∧ (⋃ n, E n) ⊆ U ∧ s = TINT_THM_00086_rmkOpenVal T Λ U } with
        | posInf =>
          have h1 := hforall 1 zero_lt_one
          rw [hLHS, ofReal_of_nonneg zero_le_one, finite_add_finite] at h1
          exact False.elim h1
        | finite rL hrL =>
          show rL ≤ rS
          refine le_of_forall_pos_le_add fun ε hε => ?_
          have h1 := hforall ε hε
          rw [hLHS, ofReal_of_nonneg (le_of_lt hε), finite_add_finite] at h1
          exact h1
      intro ε hε
      have hexU : ∀ n : ℕ, ∃ U : Set X, T.IsOpen U ∧ E n ⊆ U ∧
          TINT_THM_00086_rmkOpenVal T Λ U <
            TINT_PRO_00023_nnInf { s | ∃ V, T.IsOpen V ∧ E n ⊆ V ∧ s = TINT_THM_00086_rmkOpenVal T Λ V } +
              ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := fun n => by
        obtain ⟨rn, hrn, hEqn⟩ := (lt_posInf_iff_exists_finite _).mp (hterm_fin n)
        have hlt : TINT_PRO_00023_nnInf
            { s | ∃ V, T.IsOpen V ∧ E n ⊆ V ∧ s = TINT_THM_00086_rmkOpenVal T Λ V } <
            finite rn hrn + ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := by
          rw [hEqn, ofReal_of_nonneg (by positivity), finite_add_finite]
          show rn < rn + ε * (1 / 2 : ℝ) ^ (n + 1); linarith [show 0 < ε * (1 / 2 : ℝ) ^ (n + 1) by positivity]
        obtain ⟨_, ⟨U, hUo, hEU, rfl⟩, hUlt⟩ := exists_lt_of_nnInf_lt hlt
        exact ⟨U, hUo, hEU, by rwa [← hEqn] at hUlt⟩
      let Un : ℕ → Set X := fun n => (hexU n).choose
      have hUno : ∀ n, T.IsOpen (Un n) := fun n => (hexU n).choose_spec.1
      have hEUn : ∀ n, E n ⊆ Un n := fun n => (hexU n).choose_spec.2.1
      have hUn_lt : ∀ n, TINT_THM_00086_rmkOpenVal T Λ (Un n) <
          TINT_PRO_00023_nnInf { s | ∃ V, T.IsOpen V ∧ E n ⊆ V ∧ s = TINT_THM_00086_rmkOpenVal T Λ V } +
            ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := fun n => (hexU n).choose_spec.2.2
      have h1 : TINT_PRO_00023_nnInf
          { s | ∃ U, T.IsOpen U ∧ (⋃ n, E n) ⊆ U ∧ s = TINT_THM_00086_rmkOpenVal T Λ U } ≤
          TINT_THM_00086_rmkOpenVal T Λ (⋃ n, Un n) :=
        nnInf_le ⟨⋃ n, Un n, isOpen_iUnion T hUno, Set.iUnion_mono hEUn, rfl⟩
      have h2 := rmkOpenVal_countable_subadd T hLCH hΛ Un hUno
      have h3 : TINT_DEF_00016_extSeries (fun n => TINT_THM_00086_rmkOpenVal T Λ (Un n)) ≤
          TINT_DEF_00016_extSeries (fun n =>
            TINT_PRO_00023_nnInf { s | ∃ V, T.IsOpen V ∧ E n ⊆ V ∧ s = TINT_THM_00086_rmkOpenVal T Λ V } +
              ofReal (ε * (1 / 2 : ℝ) ^ (n + 1))) :=
        TINT_THM_00022_mono fun n => le_of_lt (hUn_lt n)
      rw [TINT_THM_00022_add, hEqS, extSeries_half_pow hε] at h3
      exact h1.trans (h2.trans h3)

private lemma rmkOuter_open_eq {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) (Λ : (X → ℝ) → ℝ)
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) {U : Set X} (hUo : T.IsOpen U) :
    TINT_THM_00086_rmkOuter T hLCH Λ hΛ U = TINT_THM_00086_rmkOpenVal T Λ U := by
  refine le_antisymm ?_ ?_
  · exact nnInf_le ⟨U, hUo, Set.Subset.rfl, rfl⟩
  · refine le_nnInf ?_
    rintro _ ⟨V, _, hUV, rfl⟩
    exact rmkOpenVal_mono T Λ hUV

/-- `TINT-THM-00086`: `σ`-álgebra completa de Carathéodory `ℳ_Λ` asociada a `Λ`. -/
noncomputable def TINT_THM_00086_rmkCompleteSigma {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) (Λ : (X → ℝ) → ℝ)
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) : TINT_DEF_00017_SigmaAlgebra X :=
  TINT_THM_00024_caratheodorySigma (TINT_THM_00086_rmkOuter T hLCH Λ hΛ)

/-- `TINT-THM-00086`: Medida completa de Carathéodory `μ̄` sobre `(X, ℳ_Λ)`. -/
noncomputable def TINT_THM_00086_rmkCompleteMeasure {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) (Λ : (X → ℝ) → ℝ)
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    TINT_DEF_00020_Measure (TINT_THM_00086_rmkCompleteSigma T hLCH Λ hΛ) :=
  TINT_THM_00024_caratheodoryMeasure (TINT_THM_00086_rmkOuter T hLCH Λ hΛ)

private lemma rmk_borel_subset_complete {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) (Λ : (X → ℝ) → ℝ)
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    (TINT_DEF_00061_borelSigmaTop T).sets ⊆
      (TINT_THM_00086_rmkCompleteSigma T hLCH Λ hΛ).sets := by
  let μstar := TINT_THM_00086_rmkOuter T hLCH Λ hΛ
  refine fun E hE => hE (TINT_THM_00086_rmkCompleteSigma T hLCH Λ hΛ) fun U hUo => ?_
  -- Verificamos la condición de Carathéodory `μ*(A) ≥ μ*(A ∩ U) + μ*(A \ U)`
  intro A
  refine le_antisymm ?_ ?_
  · have hcov : A ⊆ (A ∩ U) ∪ (A \ U) := fun x hx => by
      by_cases hxU : x ∈ U
      · exact Or.inl ⟨hx, hxU⟩
      · exact Or.inr ⟨hx, hxU⟩
    exact (μstar.mono hcov).trans (outer_union_le μstar (A ∩ U) (A \ U))
  · by_cases hAinf : μstar A = posInf
    · rw [hAinf]; exact le_posInf _
    · have hAfin : μstar A < posInf := ne_posInf_iff_lt_posInf.mp hAinf
      -- Paso 2a: para todo abierto `W` con `μ*(W) < +∞`
      have hopen_split : ∀ W : Set X, T.IsOpen W → μstar W < posInf →
          μstar (W ∩ U) + μstar (W \ U) ≤ μstar W := by
        intro W hWo hWfin
        have hWU_o : T.IsOpen (W ∩ U) := T.isOpen_inter hWo hUo
        have hWU_fin : μstar (W ∩ U) < posInf :=
          lt_of_le_of_lt (μstar.mono Set.inter_subset_left) hWfin
        have hWdU_fin : μstar (W \ U) < posInf :=
          lt_of_le_of_lt (μstar.mono Set.sdiff_subset) hWfin
        obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp hWU_fin
        obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp hWdU_fin
        obtain ⟨rW, hrW, hEqW⟩ := (lt_posInf_iff_exists_finite _).mp hWfin
        rw [hEq1, hEq2, hEqW, finite_add_finite]
        show r1 + r2 ≤ rW
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have h1_ex : ∃ f : X → ℝ, TINT_DEF_00060_PrecOpen T f (W ∩ U) ∧ r1 - ε / 2 < Λ f := by
          by_cases h0 : r1 < ε / 2
          · exact ⟨fun _ => 0, ⟨cc_zero T, fun _ => ⟨le_rfl, zero_le_one⟩, by
              have hE : TINT_DEF_00060_supp T (fun _ : X => (0 : ℝ)) = ∅ := by
                unfold TINT_DEF_00060_supp; simpa using closure_eq_of_isClosed T (isClosed_empty T)
              rw [hE]; exact Set.empty_subset _⟩, by rw [posCc_zero hΛ]; linarith⟩
          · push Not at h0
            have hlt : finite (r1 - ε / 2) (by linarith) < TINT_THM_00086_rmkOpenVal T Λ (W ∩ U) := by
              rw [← rmkOuter_open_eq T hLCH Λ hΛ hWU_o, hEq1]; show r1 - ε / 2 < r1; linarith
            obtain ⟨_, ⟨f, hf, rfl⟩, hgt⟩ := exists_lt_of_lt_nnSup hlt
            have hnn : 0 ≤ Λ f := hΛ.2 f hf.1 (fun x => (hf.2.1 x).1)
            rw [ofReal_of_nonneg hnn] at hgt
            exact ⟨f, hf, hgt⟩
        obtain ⟨f, hf, hf_gt⟩ := h1_ex
        let W' : Set X := W \ TINT_DEF_00060_supp T f
        have hW'o : T.IsOpen W' := T.isOpen_inter hWo (isClosed_closure T _)
        have hWdU_sub : W \ U ⊆ W' := fun x ⟨hxW, hxnotU⟩ =>
          ⟨hxW, fun hxs => hxnotU (hf.2.2 hxs).2⟩
        have h2_ex : ∃ g : X → ℝ, TINT_DEF_00060_PrecOpen T g W' ∧ r2 - ε / 2 < Λ g := by
          by_cases h0 : r2 < ε / 2
          · exact ⟨fun _ => 0, ⟨cc_zero T, fun _ => ⟨le_rfl, zero_le_one⟩, by
              have hE : TINT_DEF_00060_supp T (fun _ : X => (0 : ℝ)) = ∅ := by
                unfold TINT_DEF_00060_supp; simpa using closure_eq_of_isClosed T (isClosed_empty T)
              rw [hE]; exact Set.empty_subset _⟩, by rw [posCc_zero hΛ]; linarith⟩
          · push Not at h0
            have hle : finite r2 hr2 ≤ TINT_THM_00086_rmkOpenVal T Λ W' := by
              rw [← hEq2, ← rmkOuter_open_eq T hLCH Λ hΛ hW'o]
              exact μstar.mono hWdU_sub
            have hlt : finite (r2 - ε / 2) (by linarith) < TINT_THM_00086_rmkOpenVal T Λ W' :=
              lt_of_lt_of_le (show finite (r2 - ε / 2) (by linarith) < finite r2 hr2 by
                show r2 - ε / 2 < r2; linarith) hle
            obtain ⟨_, ⟨g, hg, rfl⟩, hgt⟩ := exists_lt_of_lt_nnSup hlt
            have hnn : 0 ≤ Λ g := hΛ.2 g hg.1 (fun x => (hg.2.1 x).1)
            rw [ofReal_of_nonneg hnn] at hgt
            exact ⟨g, hg, hgt⟩
        obtain ⟨g, hg, hg_gt⟩ := h2_ex
        have hfg_prec : TINT_DEF_00060_PrecOpen T (fun x => f x + g x) W := by
          refine ⟨cc_add T hf.1 hg.1, fun x => ⟨add_nonneg (hf.2.1 x).1 (hg.2.1 x).1, ?_⟩, ?_⟩
          · by_cases hxs : x ∈ TINT_DEF_00060_supp T f
            · have hgx0 : g x = 0 := by
                by_contra hne
                exact (hg.2.2 (subset_closure T _ hne)).2 hxs
              dsimp only; rw [hgx0, add_zero]; exact (hf.2.1 x).2
            · have hfx0 : f x = 0 := by by_contra hne; exact hxs (subset_closure T _ hne)
              dsimp only; rw [hfx0, zero_add]; exact (hg.2.1 x).2
          · refine (closure_minimal T (fun x hx => ?_)
              (isClosed_union T (isClosed_closure T { x : X | f x ≠ 0 })
                (isClosed_closure T { x : X | g x ≠ 0 }))).trans ?_
            · by_contra hnot
              rw [Set.mem_union, not_or] at hnot
              have hfx : f x = 0 := by by_contra hne; exact hnot.1 (subset_closure T _ hne)
              have hgx : g x = 0 := by by_contra hne; exact hnot.2 (subset_closure T _ hne)
              apply hx; simp [hfx, hgx]
            · exact Set.union_subset (hf.2.2.trans Set.inter_subset_left)
                (hg.2.2.trans Set.sdiff_subset)
        have hfg_le : ofReal (Λ (fun x => f x + g x)) ≤ finite rW hrW := by
          rw [← hEqW, rmkOuter_open_eq T hLCH Λ hΛ hWo]
          exact le_nnSup ⟨fun x => f x + g x, hfg_prec, rfl⟩
        have hfg_nn : 0 ≤ Λ (fun x => f x + g x) :=
          hΛ.2 _ hfg_prec.1 (fun x => (hfg_prec.2.1 x).1)
        rw [ofReal_of_nonneg hfg_nn] at hfg_le
        have hleR : Λ f + Λ g ≤ rW := by rw [← posCc_add hΛ hf.1 hg.1]; exact hfg_le
        linarith
      -- Paso 2b: conjunto arbitrario `A` con `μ*(A) < +∞`
      obtain ⟨rA, hrA, hEqA⟩ := (lt_posInf_iff_exists_finite _).mp hAfin
      have h1fin : μstar (A ∩ U) < posInf := lt_of_le_of_lt (μstar.mono Set.inter_subset_left) hAfin
      have h2fin : μstar (A \ U) < posInf := lt_of_le_of_lt (μstar.mono Set.sdiff_subset) hAfin
      obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp h1fin
      obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp h2fin
      rw [hEq1, hEq2, hEqA, finite_add_finite]
      show r1 + r2 ≤ rA
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlt : μstar A < finite (rA + ε) (by linarith) := by
        rw [hEqA]; show rA < rA + ε; linarith
      obtain ⟨_, ⟨W, hWo, hAW, rfl⟩, hWlt⟩ := exists_lt_of_nnInf_lt hlt
      rw [← rmkOuter_open_eq T hLCH Λ hΛ hWo] at hWlt
      have hWfin : μstar W < posInf := lt_trans hWlt (finite_lt_posInf _ _)
      have hsplit := hopen_split W hWo hWfin
      have hmono : μstar (A ∩ U) + μstar (A \ U) ≤ μstar (W ∩ U) + μstar (W \ U) :=
        add_le_add' (μstar.mono (Set.inter_subset_inter_left U hAW))
          (μstar.mono (Set.sdiff_subset_sdiff_left hAW))
      have htot : finite (r1 + r2) (add_nonneg hr1 hr2) ≤ finite (rA + ε) (by linarith) := by
        have hadd : finite r1 hr1 + finite r2 hr2 = finite (r1 + r2) (add_nonneg hr1 hr2) :=
          finite_add_finite r1 r2 hr1 hr2
        rw [← hadd, ← hEq1, ← hEq2]
        exact hmono.trans (hsplit.trans (le_of_lt hWlt))
      exact htot

/-- `TINT-THM-00086`: Restricción boreliana `μ := μ̄|_{ℬ(X)}` (medida de Radon representante). -/
noncomputable def TINT_THM_00086_rmkBorelMeasure {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) (Λ : (X → ℝ) → ℝ)
    (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T) where
  toFun := TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ
  empty := (TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ).empty
  iUnion_disjoint f hf hdisj :=
    (TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ).iUnion_disjoint f
      (fun n => rmk_borel_subset_complete T hLCH Λ hΛ (hf n)) hdisj

/-- `TINT-THM-00086` (`DC`, §16.4.1): Teorema de representación de Riesz–Markov–Kakutani para
funcionales lineales positivos sobre `C_c(X)` (existencia, unicidad, extensión completa de
Carathéodory y las cuatro fórmulas variacionales). -/
theorem TINT_THM_00086_rmk_positive_representation {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (Λ : (X → ℝ) → ℝ) (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    let MΛ := TINT_THM_00086_rmkCompleteSigma T hLCH Λ hΛ
    let μbar := TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ
    let μ := TINT_THM_00086_rmkBorelMeasure T hLCH Λ hΛ
    ((TINT_DEF_00061_borelSigmaTop T).sets ⊆ MΛ.sets ∧
      (∀ N E : Set X, N ∈ MΛ.sets → μbar N = 0 → E ⊆ N → E ∈ MΛ.sets)) ∧
    TINT_DEF_00061_IsRadonMeasure T μ ∧
    (∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → L1IntegrableR μ f ∧ l1IntegralR μ f = Λ f) ∧
    (∀ μ' : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T),
      TINT_DEF_00061_IsRadonMeasure T μ' →
      (∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → L1IntegrableR μ' f ∧ l1IntegralR μ' f = Λ f) →
      ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, μ' E = μ E) ∧
    -- Fórmulas variacionales (1)–(4)
    ((∀ U : Set X, T.IsOpen U →
        μ U = TINT_PRO_00023_nnSup
          { s | ∃ f : X → ℝ, TINT_DEF_00060_PrecOpen T f U ∧ s = ofReal (Λ f) }) ∧
     (∀ E ∈ MΛ.sets,
        μbar E = TINT_PRO_00023_nnInf { s | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = μ U }) ∧
     (∀ K : Set X, TINT_DEF_00060_IsCompact T K →
        μ K = TINT_PRO_00023_nnInf
          { s | ∃ f : X → ℝ, TINT_DEF_00060_CompactPrec T K f ∧ s = ofReal (Λ f) } ∧
        μ K = TINT_PRO_00023_nnInf
          { s | ∃ f : X → ℝ, TINT_DEF_00060_IsCc T f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∈ K, 1 ≤ f x) ∧
            s = ofReal (Λ f) }) ∧
     (∀ E ∈ MΛ.sets, (T.IsOpen E ∨ μbar E < posInf) →
        μbar E = TINT_PRO_00023_nnSup
          { s | ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ E ∧ s = μ K })) := by
  dsimp only
  let μstar := TINT_THM_00086_rmkOuter T hLCH Λ hΛ
  let MΛ := TINT_THM_00086_rmkCompleteSigma T hLCH Λ hΛ
  let μbar := TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ
  let μ := TINT_THM_00086_rmkBorelMeasure T hLCH Λ hΛ
  have hB_sub : (TINT_DEF_00061_borelSigmaTop T).sets ⊆ MΛ.sets :=
    rmk_borel_subset_complete T hLCH Λ hΛ
  have hcomp : ∀ N E : Set X, N ∈ MΛ.sets → μbar N = 0 → E ⊆ N → E ∈ MΛ.sets := fun N E _ hN0 hEN =>
    (TINT_THM_00024_caratheodory μstar).1 E (le_antisymm ((μstar.mono hEN).trans_eq hN0) (zero_le _))
  -- Fórmula (1): abiertos
  have hvar1 : ∀ U : Set X, T.IsOpen U →
      μ U = TINT_PRO_00023_nnSup
        { s | ∃ f : X → ℝ, TINT_DEF_00060_PrecOpen T f U ∧ s = ofReal (Λ f) } := fun U hUo =>
    rmkOuter_open_eq T hLCH Λ hΛ hUo
  -- Fórmula (2): regularidad exterior en todo `E ∈ ℳ_Λ`
  have hvar2 : ∀ E ∈ MΛ.sets,
      μbar E = TINT_PRO_00023_nnInf { s | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = μ U } := by
    intro E _
    change (TINT_THM_00086_rmkOuter T hLCH Λ hΛ).toFun E = _
    unfold TINT_THM_00086_rmkOuter; dsimp only
    congr 1; ext s
    constructor
    · rintro ⟨U, hUo, hEU, rfl⟩
      exact ⟨U, hUo, hEU, (rmkOuter_open_eq T hLCH Λ hΛ hUo).symm⟩
    · rintro ⟨U, hUo, hEU, rfl⟩
      exact ⟨U, hUo, hEU, rmkOuter_open_eq T hLCH Λ hΛ hUo⟩
  have hR2 : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, TINT_DEF_00061_IsOuterRegular T μ E :=
    fun E hE => hvar2 E (hB_sub hE)
  -- Fórmula (3) y `(R1)`: compactos
  have hK_le_Λ : ∀ K : Set X, TINT_DEF_00060_IsCompact T K →
      ∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → (∀ x, 0 ≤ f x) → (∀ x ∈ K, 1 ≤ f x) →
        μ K ≤ ofReal (Λ f) := by
    intro K _ f hf hfnn hfge
    have hΛnn : 0 ≤ Λ f := hΛ.2 f hf hfnn
    have hα : ∀ α : ℝ, 0 < α → α < 1 → μ K ≤ ofReal (α⁻¹ * Λ f) := by
      intro α hα0 hα1
      let Uα : Set X := { x : X | α < f x }
      have hUαo : T.IsOpen Uα := hf.1 _ (isRealOpen_Ioi α)
      have hKUα : K ⊆ Uα := fun x hx => lt_of_lt_of_le hα1 (hfge x hx)
      have h1 : μ K ≤ μ Uα := μstar.mono hKUα
      refine h1.trans ?_
      rw [hvar1 Uα hUαo]
      refine nnSup_le ?_
      rintro _ ⟨g, hg, rfl⟩
      have hle_pt : ∀ x, g x ≤ α⁻¹ * f x := fun x => by
        by_cases hxU : x ∈ Uα
        · have h1 : (1 : ℝ) < α⁻¹ * f x := by
            rw [inv_mul_eq_div, one_lt_div hα0]; exact hxU
          exact le_trans (hg.2.1 x).2 (le_of_lt h1)
        · have hgx0 : g x = 0 := by by_contra hne; exact hxU (hg.2.2 (subset_closure T _ hne))
          rw [hgx0]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hα0)) (hfnn x)
      have hΛle : Λ g ≤ α⁻¹ * Λ f := by
        rw [← posCc_smul hΛ hf α⁻¹]
        exact posCc_mono hΛ hg.1 (cc_smul T hf α⁻¹) hle_pt
      rw [ofReal_of_nonneg (hΛ.2 g hg.1 (fun x => (hg.2.1 x).1)),
        ofReal_of_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hα0)) hΛnn)]
      exact hΛle
    cases hμK : μ K with
    | posInf =>
      have h1 := hα (1 / 2) (by norm_num) (by norm_num)
      rw [hμK, ofReal_of_nonneg (mul_nonneg (by norm_num) hΛnn)] at h1
      exact False.elim h1
    | finite rK hrK =>
      rw [ofReal_of_nonneg hΛnn]
      show rK ≤ Λ f
      by_contra hnot
      push Not at hnot
      have hrKpos : 0 < rK := lt_of_le_of_lt hΛnn hnot
      let α : ℝ := (rK + Λ f) / (2 * rK)
      have hα0 : 0 < α := div_pos (by linarith) (by linarith)
      have hα1 : α < 1 := by
        dsimp only [α]; rw [div_lt_one (by linarith)]; linarith
      have h1 := hα α hα0 hα1
      rw [hμK, ofReal_of_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hα0)) hΛnn)] at h1
      have h1R : rK ≤ α⁻¹ * Λ f := h1
      have h2 : α * rK ≤ Λ f := by
        have hmul := mul_le_mul_of_nonneg_left h1R (le_of_lt hα0)
        have hcancel : α * (α⁻¹ * Λ f) = Λ f := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hα0), one_mul]
        linarith
      have h3 : α * rK = (rK + Λ f) / 2 := by
        dsimp only [α]; field_simp
      linarith
  have hR1 : ∀ K : Set X, TINT_DEF_00060_IsCompact T K → μ K < posInf := by
    intro K hKc
    obtain ⟨f₀, hf₀⟩ := TINT_LEM_00023_lch_urysohn T hLCH hKc T.isOpen_univ (Set.subset_univ K)
    have hle := hK_le_Λ K hKc f₀ hf₀.1.1 (fun x => (hf₀.1.2.1 x).1) (fun x hx => le_of_eq (hf₀.1.2.2 x hx).symm)
    exact lt_of_le_of_lt hle (by rw [ofReal_of_nonneg (hΛ.2 f₀ hf₀.1.1 (fun x => (hf₀.1.2.1 x).1))]; exact finite_lt_posInf _ _)
  have hvar3 : ∀ K : Set X, TINT_DEF_00060_IsCompact T K →
      μ K = TINT_PRO_00023_nnInf
        { s | ∃ f : X → ℝ, TINT_DEF_00060_CompactPrec T K f ∧ s = ofReal (Λ f) } ∧
      μ K = TINT_PRO_00023_nnInf
        { s | ∃ f : X → ℝ, TINT_DEF_00060_IsCc T f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∈ K, 1 ≤ f x) ∧
          s = ofReal (Λ f) } := by
    intro K hKc
    have hle1 : μ K ≤ TINT_PRO_00023_nnInf
        { s | ∃ f : X → ℝ, TINT_DEF_00060_IsCc T f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∈ K, 1 ≤ f x) ∧
          s = ofReal (Λ f) } := by
      refine le_nnInf ?_
      rintro _ ⟨f, hf, hfnn, hfge, rfl⟩
      exact hK_le_Λ K hKc f hf hfnn hfge
    have hle2 : TINT_PRO_00023_nnInf
        { s | ∃ f : X → ℝ, TINT_DEF_00060_IsCc T f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∈ K, 1 ≤ f x) ∧
          s = ofReal (Λ f) } ≤
        TINT_PRO_00023_nnInf
          { s | ∃ f : X → ℝ, TINT_DEF_00060_CompactPrec T K f ∧ s = ofReal (Λ f) } := by
      refine nnInf_mono ?_
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hf.1, fun x => (hf.2.1 x).1, fun x hx => le_of_eq (hf.2.2 x hx).symm, rfl⟩
    have hle3 : TINT_PRO_00023_nnInf
        { s | ∃ f : X → ℝ, TINT_DEF_00060_CompactPrec T K f ∧ s = ofReal (Λ f) } ≤ μ K := by
      obtain ⟨rK, hrK, hEqK⟩ := (lt_posInf_iff_exists_finite (μ K)).mp (hR1 K hKc)
      have hforall : ∀ ε : ℝ, (hε : 0 < ε) → TINT_PRO_00023_nnInf
          { s | ∃ f : X → ℝ, TINT_DEF_00060_CompactPrec T K f ∧ s = ofReal (Λ f) } ≤
          finite (rK + ε) (by linarith) := by
        intro ε hε
        have hlt : μ K < finite (rK + ε) (by linarith) := by rw [hEqK]; show rK < rK + ε; linarith
        rw [hR2 K (isCompact_mem_borelSigmaTop T hLCH.1 hKc)] at hlt
        obtain ⟨_, ⟨U, hUo, hKU, rfl⟩, hUlt⟩ := exists_lt_of_nnInf_lt hlt
        obtain ⟨f, hfK, hfU⟩ := TINT_LEM_00023_lch_urysohn T hLCH hKc hUo hKU
        have hΛle : ofReal (Λ f) ≤ μ U := by rw [hvar1 U hUo]; exact le_nnSup ⟨f, hfU, rfl⟩
        have hmemInf : ofReal (Λ f) ∈ { s | ∃ f : X → ℝ, TINT_DEF_00060_CompactPrec T K f ∧ s = ofReal (Λ f) } :=
          ⟨f, hfK, rfl⟩
        exact (nnInf_le hmemInf).trans (hΛle.trans (le_of_lt hUlt))
      rw [hEqK]
      cases hInf : TINT_PRO_00023_nnInf
          { s | ∃ f : X → ℝ, TINT_DEF_00060_CompactPrec T K f ∧ s = ofReal (Λ f) } with
      | posInf =>
        have h1 := hforall 1 zero_lt_one; rw [hInf] at h1; exact False.elim h1
      | finite rI hrI =>
        show rI ≤ rK
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have h1 := hforall ε hε; rw [hInf] at h1; exact h1
    exact ⟨le_antisymm (hle1.trans hle2) hle3, le_antisymm hle1 (hle2.trans hle3)⟩
  -- `(R3)`: regularidad interior en abiertos
  have hR3 : ∀ U : Set X, T.IsOpen U → TINT_DEF_00061_IsInnerRegular T μ U := by
    intro U hUo
    refine isInnerRegular_of_forall_lt T hLCH.1 μ (isOpen_mem_borelSigmaTop T hUo) fun s hs => ?_
    rw [hvar1 U hUo] at hs
    obtain ⟨_, ⟨f, hf, rfl⟩, hgt⟩ := exists_lt_of_lt_nnSup hs
    let K := TINT_DEF_00060_supp T f
    have hKc : TINT_DEF_00060_IsCompact T K := hf.1.2
    have hΛleK : ofReal (Λ f) ≤ μ K := by
      rw [hR2 K (isCompact_mem_borelSigmaTop T hLCH.1 hKc)]
      refine le_nnInf ?_
      rintro _ ⟨W, hWo, hKW, rfl⟩
      rw [hvar1 W hWo]
      exact le_nnSup ⟨f, ⟨hf.1, hf.2.1, hKW⟩, rfl⟩
    exact ⟨K, hKc, hf.2.2, lt_of_lt_of_le hgt hΛleK⟩
  have hRadon : TINT_DEF_00061_IsRadonMeasure T μ := ⟨hR1, hR2, hR3⟩
  -- Fórmula (4): regularidad interior en `E ∈ ℳ_Λ` abiertos o de medida finita
  have hvar4 : ∀ E ∈ MΛ.sets, (T.IsOpen E ∨ μbar E < posInf) →
      μbar E = TINT_PRO_00023_nnSup
        { s | ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ E ∧ s = μ K } := by
    intro E hE hcase
    rcases hcase with hEo | hEfin
    · exact hR3 E hEo
    · refine le_antisymm ?_ ?_
      · by_contra hnot
        have hlt : TINT_PRO_00023_nnSup
            { s | ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ E ∧ s = μ K } < μbar E :=
          lt_of_not_ge hnot
        obtain ⟨rE, hrE, hEqE⟩ := (lt_posInf_iff_exists_finite (μbar E)).mp hEfin
        obtain ⟨rS, hrS, hEqS⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt hEfin)
        have hgap : 0 < rE - rS := by rw [hEqS, hEqE] at hlt; exact sub_pos.mpr hlt
        let ε := rE - rS
        -- Sándwich `K ⊆ E ⊆ U` en `ℳ_Λ` con `μbar(U \ K) < ε`
        have hltU : μbar E < finite (rE + ε / 4) (by linarith) := by
          rw [hEqE]; show rE < rE + ε / 4; linarith
        rw [hvar2 E hE] at hltU
        obtain ⟨_, ⟨U, hUo, hEU, rfl⟩, hUlt⟩ := exists_lt_of_nnInf_lt hltU
        have hU_mem : U ∈ MΛ.sets := hB_sub (isOpen_mem_borelSigmaTop T hUo)
        have hU_fin : μbar U < posInf := lt_trans hUlt (finite_lt_posInf _ _)
        obtain ⟨rU, hrU, hEqU⟩ := (lt_posInf_iff_exists_finite (μbar U)).mp hU_fin
        have hspEU := (TINT_PRO_00026_mono_and_sdiff μbar hE hU_mem hEU).1
        have hUE_fin : μbar (U \ E) < posInf :=
          lt_of_le_of_lt (by rw [hspEU]; exact le_add_left _ _) hU_fin
        obtain ⟨rUE, hrUE, hEqUE⟩ := (lt_posInf_iff_exists_finite (μbar (U \ E))).mp hUE_fin
        have hrUE_lt : rUE < ε / 4 := by
          have hsum : rU = rE + rUE := by
            rw [hEqU, hEqE, hEqUE, finite_add_finite] at hspEU; exact finite.inj hspEU
          have hrU_lt : rU < rE + ε / 4 := by
            change μbar U < finite (rE + ε / 4) _ at hUlt
            rw [hEqU] at hUlt; exact hUlt
          linarith
        have hltV : μbar (U \ E) < finite (rUE + ε / 4) (by linarith) := by
          rw [hEqUE]; show rUE < rUE + ε / 4; linarith
        rw [hvar2 (U \ E) (MΛ.sdiff_mem hU_mem hE)] at hltV
        obtain ⟨_, ⟨V, hVo, hUEV, rfl⟩, hVlt⟩ := exists_lt_of_nnInf_lt hltV
        have hV_mem : V ∈ MΛ.sets := hB_sub (isOpen_mem_borelSigmaTop T hVo)
        obtain ⟨rV, hrV, hEqV⟩ := (lt_posInf_iff_exists_finite (μbar V)).mp (lt_trans hVlt (finite_lt_posInf _ _))
        have hrV_lt : rV < ε / 2 := by
          have h1 : rV < rUE + ε / 4 := by
            change μbar V < finite (rUE + ε / 4) _ at hVlt
            rw [hEqV] at hVlt; exact hVlt
          linarith
        have hK₀_ex : ∃ K₀ : Set X, TINT_DEF_00060_IsCompact T K₀ ∧ K₀ ⊆ U ∧
            μbar (U \ K₀) < finite (ε / 4) (by linarith) := by
          by_cases hrU0 : rU < ε / 4
          · refine ⟨∅, isCompact_empty T, Set.empty_subset U, ?_⟩
            rw [Set.sdiff_empty, hEqU]; exact hrU0
          · push Not at hrU0
            have hltK : finite (rU - ε / 4) (by linarith) <
                TINT_PRO_00023_nnSup { s | ∃ K, TINT_DEF_00060_IsCompact T K ∧ K ⊆ U ∧ s = μ K } := by
              rw [← hR3 U hUo]; change finite (rU - ε / 4) _ < μbar U
              rw [hEqU]; show rU - ε / 4 < rU; linarith
            obtain ⟨_, ⟨K₀, hK₀c, hK₀U, rfl⟩, hK₀gt⟩ := exists_lt_of_lt_nnSup hltK
            have hK₀_mem : K₀ ∈ MΛ.sets := hB_sub (isCompact_mem_borelSigmaTop T hLCH.1 hK₀c)
            obtain ⟨rK₀, hrK₀, hEqK₀⟩ := (lt_posInf_iff_exists_finite (μbar K₀)).mp (hR1 K₀ hK₀c)
            have hsp := (TINT_PRO_00026_mono_and_sdiff μbar hK₀_mem hU_mem hK₀U).1
            obtain ⟨rD, hrD, hEqD⟩ := (lt_posInf_iff_exists_finite (μbar (U \ K₀))).mp
              (lt_of_le_of_lt (by rw [hsp]; exact le_add_left _ _) hU_fin)
            have hsum : rU = rK₀ + rD := by
              rw [hEqU, hEqK₀, hEqD, finite_add_finite] at hsp; exact finite.inj hsp
            have hrK₀_gt : rU - ε / 4 < rK₀ := by
              change _ < μbar K₀ at hK₀gt; rw [hEqK₀] at hK₀gt; exact hK₀gt
            refine ⟨K₀, hK₀c, hK₀U, ?_⟩
            rw [hEqD]; show rD < ε / 4; linarith
        obtain ⟨K₀, hK₀c, hK₀U, hUK₀_lt⟩ := hK₀_ex
        let K := K₀ \ V
        have hKc : TINT_DEF_00060_IsCompact T K :=
          (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hK₀c
            (isClosed_inter T ((TINT_PRO_00070_compact_closed_and_extrema T).1 hLCH.1 hK₀c)
              (isClosed_compl_of_isOpen T hVo)) Set.sdiff_subset
        have hKE : K ⊆ E := fun x ⟨hxK₀, hxnotV⟩ => by
          by_contra hxnotE; exact hxnotV (hUEV ⟨hK₀U hxK₀, hxnotE⟩)
        have hK_mem : K ∈ MΛ.sets := hB_sub (isCompact_mem_borelSigmaTop T hLCH.1 hKc)
        have hK₀_mem : K₀ ∈ MΛ.sets := hB_sub (isCompact_mem_borelSigmaTop T hLCH.1 hK₀c)
        have hEK_sub : E \ K ⊆ (U \ K₀) ∪ V := fun x ⟨hxE, hxnotK⟩ => by
          by_cases hxV : x ∈ V
          · exact Or.inr hxV
          · exact Or.inl ⟨hEU hxE, fun hxK₀ => hxnotK ⟨hxK₀, hxV⟩⟩
        have hEK_le : μbar (E \ K) ≤ μbar (U \ K₀) + μbar V :=
          ((TINT_PRO_00026_mono_and_sdiff μbar (MΛ.sdiff_mem hE hK_mem)
            (MΛ.union_mem (MΛ.sdiff_mem hU_mem hK₀_mem) hV_mem) hEK_sub).2.1).trans
            (RadonMeasures.measure_union_le μbar (MΛ.sdiff_mem hU_mem hK₀_mem) hV_mem)
        obtain ⟨rUK₀, hrUK₀, hEqUK₀⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hUK₀_lt (finite_lt_posInf _ _))
        have hrUK₀_lt : rUK₀ < ε / 4 := by rw [hEqUK₀] at hUK₀_lt; exact hUK₀_lt
        have hEK_lt : μbar (E \ K) < finite ε (le_of_lt hgap) := by
          refine lt_of_le_of_lt hEK_le ?_
          rw [hEqUK₀, hEqV, finite_add_finite]; show rUK₀ + rV < ε; linarith
        obtain ⟨rEK, hrEK, hEqEK⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hEK_lt (finite_lt_posInf _ _))
        obtain ⟨rK, hrK, hEqK⟩ := (lt_posInf_iff_exists_finite (μbar K)).mp (hR1 K hKc)
        have hspEK := (TINT_PRO_00026_mono_and_sdiff μbar hK_mem hE hKE).1
        have hsum : rE = rK + rEK := by
          rw [hEqE, hEqK, hEqEK, finite_add_finite] at hspEK; exact finite.inj hspEK
        have hrEK_lt : rEK < ε := by rw [hEqEK] at hEK_lt; exact hEK_lt
        have hK_le_sup : μbar K ≤ finite rS hrS := by
          rw [← hEqS]; exact le_nnSup ⟨K, hKc, hKE, rfl⟩
        rw [hEqK] at hK_le_sup
        have hrK_le : rK ≤ rS := hK_le_sup
        dsimp only [ε] at hrEK_lt
        linarith
      · refine nnSup_le ?_
        rintro _ ⟨K, hKc, hKE, rfl⟩
        exact μstar.mono hKE
  -- Paso 4: Identidad de representación `Λ(f) = ∫_X f dμ`
  have hL1_all : ∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → L1IntegrableR μ f :=
    ((TINT_PRO_00072_cc_daniell_stone_bridge T hLCH).2 μ hR1).1
  have hrep_nn : ∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → (∀ x, 0 ≤ f x) →
      l1IntegralR μ f = Λ f := by
    intro f hf hfnn
    by_cases hf0 : ∀ x, f x = 0
    · have hEq : f = fun _ => 0 := funext hf0
      rw [hEq, posCc_zero hΛ]
      have h0 : l1IntegralR μ (fun _ => 0) = 0 := by
        have h1 := l1IntegralR_eq_nnIntegral_toReal_of_nonneg μ (hL1_all _ (cc_zero T)) (fun _ => le_rfl)
        have h2 : TINT_DEF_00026_nnIntegral μ (fun _ => ofReal (0 : ℝ)) = 0 := by
          have hsm := (TINT_PRO_00032_mono_homog_null μ (fun _ => 0) (fun _ => 0)).2.2.1 0 le_rfl
          have hEq0 : (fun _ : X => ofReal (0 : ℝ)) = fun _ => ofReal 0 * (0 : TINT_DEF_00015_NNExtReal) := by
            funext _; rw [ofReal_of_nonneg le_rfl, ← zero_def, zero_mul]
          rw [hEq0, hsm, ofReal_of_nonneg le_rfl, ← zero_def, zero_mul]
        rw [h2] at h1
        have hnn0 : 0 ≤ l1IntegralR μ (fun _ => 0) := by
          rw [l1IntegralR_of_nonneg μ (fun _ => le_rfl)]
          exact Chapter6.DominatedConvergence.toReal_nonneg _
        rw [ofReal_of_nonneg hnn0, zero_def] at h1
        exact finite.inj h1
      exact h0
    · push Not at hf0
      obtain ⟨x₀, hx₀⟩ := hf0
      let K := TINT_DEF_00060_supp T f
      have hKne : K.Nonempty := ⟨x₀, subset_closure T _ hx₀⟩
      obtain ⟨_, ⟨x_max, hxmK, hxmax⟩⟩ :=
        (TINT_PRO_00070_compact_closed_and_extrema T).2.2 hf.2 hKne hf.1
      let M : ℝ := f x_max
      have hMpos : 0 < M := lt_of_lt_of_le (lt_of_le_of_ne (hfnn x₀) (Ne.symm hx₀))
        (hxmax x₀ (subset_closure T _ hx₀))
      have hfleM : ∀ x, f x ≤ M := fun x => by
        by_cases hxK : x ∈ K
        · exact hxmax x hxK
        · have hfx0 : f x = 0 := by by_contra hne; exact hxK (subset_closure T _ hne)
          rw [hfx0]; exact le_of_lt hMpos
      obtain ⟨rK, hrK, hEqK⟩ := (lt_posInf_iff_exists_finite (μ K)).mp (hR1 K hf.2)
      -- Para todo entero `N ≥ 1`, rebanado vertical telescópico da `|Λ f - ∫ f dμ| ≤ (M / N) * rK`
      have hbound_N : ∀ N : ℕ, 0 < N → |Λ f - l1IntegralR μ f| ≤ (M / (N : ℝ)) * rK := by
        intro N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        let step : ℝ := M / (N : ℝ)
        have hstep_pos : 0 < step := div_pos hMpos hNpos
        let y : ℕ → ℝ := fun k => (k : ℝ) * step
        let Kk : ℕ → Set X := fun k => if k = 0 then K else { x ∈ K | y k ≤ f x }
        have hKk_comp : ∀ k, TINT_DEF_00060_IsCompact T (Kk k) := fun k => by
          dsimp only [Kk]
          split_ifs with hk
          · exact hf.2
          · refine (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hf.2 ?_ Set.inter_subset_left
            have hcl : TINT_DEF_00060_IsClosed T { x : X | y k ≤ f x } := by
              have hEq : ({ x : X | y k ≤ f x })ᶜ = f ⁻¹' { z : ℝ | z < y k } := by
                ext x; simp [not_le]
              show T.IsOpen ({ x : X | y k ≤ f x })ᶜ
              rw [hEq]; exact hf.1 _ (isRealOpen_Iio (y k))
            exact isClosed_inter T ((TINT_PRO_00070_compact_closed_and_extrema T).1 hLCH.1 hf.2) hcl
        let gk : ℕ → X → ℝ := fun k x => min 1 (max 0 ((f x - y k) / step))
        have hgk_cc : ∀ k : ℕ, TINT_DEF_00060_IsCc T (gk k) := fun k => by
          have hcont : TINT_DEF_00060_IsContinuousReal T (gk k) :=
            isContinuousReal_min T (isContinuousReal_const T 1)
              (isContinuousReal_max T (isContinuousReal_const T 0)
                (by simpa [div_eq_mul_inv, mul_comm] using
                  isContinuousReal_smul T (isContinuousReal_sub T hf.1 (isContinuousReal_const T (y k))) step⁻¹))
          refine ⟨hcont, ?_⟩
          have hsub : TINT_DEF_00060_supp T (gk k) ⊆ Kk k := by
            refine closure_minimal T (fun x hx => ?_)
              ((TINT_PRO_00070_compact_closed_and_extrema T).1 hLCH.1 (hKk_comp k))
            have hpos : 0 < (f x - y k) / step := by
              by_contra hle; push Not at hle
              apply hx; dsimp only [gk]; rw [max_eq_left hle, min_eq_right zero_le_one]
            have hfgt : y k < f x := by rwa [div_pos_iff_of_pos_right hstep_pos, sub_pos] at hpos
            have hfpos : 0 < f x := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (le_of_lt hstep_pos)) hfgt
            have hxK : x ∈ K := subset_closure T _ (ne_of_gt hfpos)
            dsimp only [Kk]; split_ifs with hk
            · exact hxK
            · exact ⟨hxK, le_of_lt hfgt⟩
          exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 (hKk_comp k) (isClosed_closure T _) hsub
        have hgk_supp : ∀ k : ℕ, TINT_DEF_00060_supp T (gk k) ⊆ Kk k := fun k => by
          refine closure_minimal T (fun x hx => ?_)
            ((TINT_PRO_00070_compact_closed_and_extrema T).1 hLCH.1 (hKk_comp k))
          have hpos : 0 < (f x - y k) / step := by
            by_contra hle; push Not at hle
            apply hx; dsimp only [gk]; rw [max_eq_left hle, min_eq_right zero_le_one]
          have hfgt : y k < f x := by rwa [div_pos_iff_of_pos_right hstep_pos, sub_pos] at hpos
          have hfpos : 0 < f x := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (le_of_lt hstep_pos)) hfgt
          have hxK : x ∈ K := subset_closure T _ (ne_of_gt hfpos)
          dsimp only [Kk]; split_ifs with hk
          · exact hxK
          · exact ⟨hxK, le_of_lt hfgt⟩
        have hgk_01 : ∀ k x, 0 ≤ gk k x ∧ gk k x ≤ 1 := fun k x =>
          ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
        have hgk_one : ∀ k x, x ∈ Kk (k + 1) → 1 ≤ gk k x := fun k x hx => by
          have hge : y (k + 1) ≤ f x := by dsimp only [Kk] at hx; rw [if_neg (Nat.succ_ne_zero k)] at hx; exact hx.2
          have hdiff : step ≤ f x - y k := by
            have hy : y (k + 1) = y k + step := by dsimp only [y]; push_cast; ring
            linarith
          have hdiv : 1 ≤ (f x - y k) / step := (one_le_div hstep_pos).mpr hdiff
          dsimp only [gk]
          rw [max_eq_right (le_trans zero_le_one hdiv), min_eq_left hdiv]
        have hgk_zero_out : ∀ k x, x ∉ Kk k → gk k x = 0 := fun k x hx => by
          by_contra hne; exact hx (hgk_supp k (subset_closure T _ hne))
        -- Identidad telescópica puntual: `∑_{k < N} step * gk k x = f x`
        have htele : ∀ x, (∑ k ∈ Finset.range N, step * gk k x) = f x := by
          intro x
          have hstep_gk : ∀ k, step * gk k x = min (f x) (y (k + 1)) - min (f x) (y k) := by
            intro k
            have hy : y (k + 1) = y k + step := by dsimp only [y]; push_cast; ring
            dsimp only [gk]
            by_cases h1 : f x ≤ y k
            · have h2 : f x ≤ y (k + 1) := by linarith
              rw [min_eq_left h2, min_eq_left h1, sub_self]
              have hle0 : (f x - y k) / step ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hstep_pos)
              rw [max_eq_left hle0, min_eq_right zero_le_one, mul_zero]
            · push Not at h1
              by_cases h2 : f x ≤ y (k + 1)
              · rw [min_eq_left h2, min_eq_right (le_of_lt h1)]
                have hge0 : 0 ≤ (f x - y k) / step := div_nonneg (by linarith) (le_of_lt hstep_pos)
                have hle1 : (f x - y k) / step ≤ 1 := (div_le_one hstep_pos).mpr (by linarith)
                rw [max_eq_right hge0, min_eq_right hle1, mul_div_cancel₀ _ (ne_of_gt hstep_pos)]
              · push Not at h2
                rw [min_eq_right (le_of_lt h2), min_eq_right (le_of_lt h1)]
                have hge1 : 1 ≤ (f x - y k) / step := (one_le_div hstep_pos).mpr (by linarith)
                rw [max_eq_right (le_trans zero_le_one hge1), min_eq_left hge1, mul_one]; linarith
          simp_rw [hstep_gk]
          rw [Finset.sum_range_sub (fun k => min (f x) (y k)) N]
          have hy0 : y 0 = 0 := by simp [y]
          have hyN : y N = M := by dsimp only [y, step]; field_simp
          rw [hy0, hyN, min_eq_left (hfleM x), min_eq_right (hfnn x), sub_zero]
        -- Cotas simultáneas para `Λ (gk k)` y `∫ gk k dμ` entre `μ(K_{k+1})` y `μ(K_k)`
        have hΛ_bounds : ∀ k, (μ (Kk (k + 1))).toReal ≤ Λ (gk k) ∧ Λ (gk k) ≤ (μ (Kk k)).toReal := by
          intro k
          have h1 : μ (Kk (k + 1)) ≤ ofReal (Λ (gk k)) :=
            hK_le_Λ (Kk (k + 1)) (hKk_comp (k + 1)) (gk k) (hgk_cc k)
              (fun x => (hgk_01 k x).1) (hgk_one k)
          have h2 : ofReal (Λ (gk k)) ≤ μ (Kk k) := by
            rw [hR2 (Kk k) (isCompact_mem_borelSigmaTop T hLCH.1 (hKk_comp k))]
            refine le_nnInf ?_
            rintro _ ⟨W, hWo, hKW, rfl⟩
            rw [hvar1 W hWo]
            exact le_nnSup ⟨gk k, ⟨hgk_cc k, hgk_01 k, (hgk_supp k).trans hKW⟩, rfl⟩
          obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp (hR1 _ (hKk_comp (k + 1)))
          obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp (hR1 _ (hKk_comp k))
          have hΛnn := hΛ.2 (gk k) (hgk_cc k) (fun x => (hgk_01 k x).1)
          rw [hEq1, ofReal_of_nonneg hΛnn] at h1
          rw [hEq2, ofReal_of_nonneg hΛnn] at h2
          rw [hEq1, hEq2]; exact ⟨h1, h2⟩
        have hint_bounds : ∀ k, (μ (Kk (k + 1))).toReal ≤ l1IntegralR μ (gk k) ∧
            l1IntegralR μ (gk k) ≤ (μ (Kk k)).toReal := by
          intro k
          have h1 := l1IntegralR_indicator_le μ (isCompact_mem_borelSigmaTop T hLCH.1 (hKk_comp (k + 1)))
            (hL1_all _ (hgk_cc k)) (fun x => (hgk_01 k x).1) (hgk_one k)
          have h2 := l1IntegralR_le_measure_of_le_indicator μ (isCompact_mem_borelSigmaTop T hLCH.1 (hKk_comp k))
            (hL1_all _ (hgk_cc k)) (fun x => (hgk_01 k x).1) (fun x => (hgk_01 k x).2) (hgk_zero_out k)
          obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp (hR1 _ (hKk_comp (k + 1)))
          obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp (hR1 _ (hKk_comp k))
          have hinn : 0 ≤ l1IntegralR μ (gk k) := by
            rw [l1IntegralR_of_nonneg μ (fun x => (hgk_01 k x).1)]
            exact Chapter6.DominatedConvergence.toReal_nonneg _
          rw [hEq1, ofReal_of_nonneg hinn] at h1
          rw [hEq2, ofReal_of_nonneg hinn] at h2
          rw [hEq1, hEq2]; exact ⟨h1, h2⟩
        have hΛ_sum : Λ f = ∑ k ∈ Finset.range N, step * Λ (gk k) := by
          have hfEq : f = fun x => ∑ k ∈ Finset.range N, step * gk k x := funext (fun x => (htele x).symm)
          conv_lhs => rw [hfEq]
          rw [posCc_finset_sum hΛ (Finset.range N) (fun k x => step * gk k x)
            (fun k _ => cc_smul T (hgk_cc k) step)]
          refine Finset.sum_congr rfl fun k _ => posCc_smul hΛ (hgk_cc k) step
        have hint_sum : l1IntegralR μ f = ∑ k ∈ Finset.range N, step * l1IntegralR μ (gk k) := by
          obtain ⟨D_L1, hD_car, hD_int⟩ := TINT_EXA_00008_lebesgue_model μ
          have hfEq : f = fun x => ∑ k ∈ Finset.range N, step * gk k x := funext (fun x => (htele x).symm)
          conv_lhs => rw [hfEq]
          have hfin : ∀ s : Finset ℕ, l1IntegralR μ (fun x => ∑ k ∈ s, step * gk k x) =
              ∑ k ∈ s, step * l1IntegralR μ (gk k) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              have hz : (fun _ : X => (0 : ℝ)) ∈ D_L1.lattice.carrier := by rw [hD_car]; exact hL1_all _ (cc_zero T)
              have h0 := D_L1.d1_linear hz hz 0 0
              simp only [Finset.sum_empty]
              simpa [hD_int] using h0
            | @insert a s ha ih =>
              have hEq1 : (fun x => ∑ k ∈ insert a s, step * gk k x) =
                  fun x => step * gk a x + 1 * (∑ k ∈ s, step * gk k x) := by
                funext x; rw [Finset.sum_insert ha, one_mul]
              rw [hEq1, Finset.sum_insert ha, ← ih]
              have ha_mem : gk a ∈ D_L1.lattice.carrier := by rw [hD_car]; exact hL1_all _ (hgk_cc a)
              have hs_mem : (fun x => ∑ k ∈ s, step * gk k x) ∈ D_L1.lattice.carrier := by
                rw [hD_car]; exact hL1_all _ (cc_finset_sum T s (fun k x => step * gk k x)
                  (fun k _ => cc_smul T (hgk_cc k) step))
              have hlin := D_L1.d1_linear ha_mem hs_mem step 1
              simpa [hD_int] using hlin
          exact hfin (Finset.range N)
        let L := ∑ k ∈ Finset.range N, step * (μ (Kk (k + 1))).toReal
        let U := ∑ k ∈ Finset.range N, step * (μ (Kk k)).toReal
        have hΛ_in : L ≤ Λ f ∧ Λ f ≤ U := by
          rw [hΛ_sum]
          exact ⟨Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hΛ_bounds k).1 (le_of_lt hstep_pos),
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hΛ_bounds k).2 (le_of_lt hstep_pos)⟩
        have hint_in : L ≤ l1IntegralR μ f ∧ l1IntegralR μ f ≤ U := by
          rw [hint_sum]
          exact ⟨Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hint_bounds k).1 (le_of_lt hstep_pos),
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hint_bounds k).2 (le_of_lt hstep_pos)⟩
        have hUL : U - L = step * ((μ (Kk 0)).toReal - (μ (Kk N)).toReal) := by
          dsimp only [U, L]
          rw [← Finset.sum_sub_distrib]
          have hEq : (∑ k ∈ Finset.range N, (step * (μ (Kk k)).toReal - step * (μ (Kk (k + 1))).toReal)) =
              step * ∑ k ∈ Finset.range N, ((μ (Kk k)).toReal - (μ (Kk (k + 1))).toReal) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hEq, Finset.sum_range_sub' (fun k => (μ (Kk k)).toReal) N]
        have hK0 : (μ (Kk 0)).toReal = rK := by simp [Kk, hEqK]
        have hKN : 0 ≤ (μ (Kk N)).toReal := Chapter6.DominatedConvergence.toReal_nonneg _
        have habs : |Λ f - l1IntegralR μ f| ≤ U - L := abs_le.mpr ⟨by linarith, by linarith⟩
        refine habs.trans ?_
        rw [hUL, hK0]
        nlinarith
      -- Como `N ≥ 1` es arbitrario, `Λ f = l1IntegralR μ f`
      by_contra hne
      have hpos : 0 < |Λ f - l1IntegralR μ f| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
      obtain ⟨N, hN⟩ := exists_nat_gt (M * rK / |Λ f - l1IntegralR μ f|)
      have hN1 : 0 < N + 1 := Nat.succ_pos N
      have hbd := hbound_N (N + 1) hN1
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN1
      have hgt : M * rK / |Λ f - l1IntegralR μ f| < ((N + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      rw [div_lt_iff₀ hpos] at hgt
      have hbd2 : |Λ f - l1IntegralR μ f| * ((N + 1 : ℕ) : ℝ) ≤ M * rK := by
        have := mul_le_mul_of_nonneg_right hbd (le_of_lt hN1pos)
        have hEq : M / ((N + 1 : ℕ) : ℝ) * rK * ((N + 1 : ℕ) : ℝ) = M * rK := by
          field_simp
        linarith
      linarith
  have hrep : ∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → L1IntegrableR μ f ∧ l1IntegralR μ f = Λ f := by
    intro f hf
    refine ⟨hL1_all f hf, ?_⟩
    let fp : X → ℝ := fun x => max (f x) 0
    let fm : X → ℝ := fun x => max (-f x) 0
    have hfp := cc_posPart T hf
    have hfm := cc_negPart T hf
    have hfeq : f = fun x => fp x - fm x := by
      funext x; dsimp only [fp, fm]
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    obtain ⟨D_L1, hD_car, hD_int⟩ := TINT_EXA_00008_lebesgue_model μ
    have hlin_int : l1IntegralR μ (fun x => fp x - fm x) = l1IntegralR μ fp - l1IntegralR μ fm := by
      have hfp_m : fp ∈ D_L1.lattice.carrier := by rw [hD_car]; exact hL1_all fp hfp
      have hfm_m : fm ∈ D_L1.lattice.carrier := by rw [hD_car]; exact hL1_all fm hfm
      have h := D_L1.d1_linear hfp_m hfm_m 1 (-1)
      simpa [hD_int, sub_eq_add_neg] using h
    rw [hfeq, hlin_int, posCc_sub hΛ hfp hfm,
      hrep_nn fp hfp (fun x => le_max_right _ _),
      hrep_nn fm hfm (fun x => le_max_right _ _)]
  -- Paso 5: Unicidad de la medida de Radon representante
  have huniq : ∀ μ' : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T),
      TINT_DEF_00061_IsRadonMeasure T μ' →
      (∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → L1IntegrableR μ' f ∧ l1IntegralR μ' f = Λ f) →
      ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, μ' E = μ E := by
    intro μ' hR' hrep'
    have hK_le : ∀ (ν₁ ν₂ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T)),
        TINT_DEF_00061_IsRadonMeasure T ν₁ → TINT_DEF_00061_IsRadonMeasure T ν₂ →
        (∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → L1IntegrableR ν₁ f ∧ l1IntegralR ν₁ f = Λ f) →
        (∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → L1IntegrableR ν₂ f ∧ l1IntegralR ν₂ f = Λ f) →
        ∀ K : Set X, TINT_DEF_00060_IsCompact T K → ν₁ K ≤ ν₂ K := by
      intro ν₁ ν₂ hR₁ hR₂ hrep₁ hrep₂ K hKc
      obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite (ν₁ K)).mp (hR₁.1 K hKc)
      obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite (ν₂ K)).mp (hR₂.1 K hKc)
      rw [hEq1, hEq2]; show r1 ≤ r2
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlt : ν₂ K < finite (r2 + ε) (by linarith) := by rw [hEq2]; show r2 < r2 + ε; linarith
      rw [hR₂.2.1 K (isCompact_mem_borelSigmaTop T hLCH.1 hKc)] at hlt
      obtain ⟨_, ⟨U, hUo, hKU, rfl⟩, hUlt⟩ := exists_lt_of_nnInf_lt hlt
      obtain ⟨f, hfK, hfU⟩ := TINT_LEM_00023_lch_urysohn T hLCH hKc hUo hKU
      have h1 := l1IntegralR_indicator_le ν₁ (isCompact_mem_borelSigmaTop T hLCH.1 hKc)
        (hrep₁ f hfK.1).1 (fun x => (hfK.2.1 x).1) (fun x hx => le_of_eq (hfK.2.2 x hx).symm)
      have h2 := l1IntegralR_le_measure_of_le_indicator ν₂ (isOpen_mem_borelSigmaTop T hUo)
        (hrep₂ f hfK.1).1 (fun x => (hfK.2.1 x).1) (fun x => (hfK.2.1 x).2)
        (fun x hx => by by_contra hne; exact hx (hfU.2.2 (subset_closure T _ hne)))
      rw [(hrep₁ f hfK.1).2] at h1
      rw [(hrep₂ f hfK.1).2] at h2
      have htot := h1.trans (h2.trans (le_of_lt hUlt))
      rw [hEq1] at htot; exact htot
    have hK_eq : ∀ K : Set X, TINT_DEF_00060_IsCompact T K → μ' K = μ K := fun K hKc =>
      le_antisymm (hK_le μ' μ hR' hRadon hrep' hrep K hKc)
        (hK_le μ μ' hRadon hR' hrep hrep' K hKc)
    have hU_eq : ∀ U : Set X, T.IsOpen U → μ' U = μ U := fun U hUo => by
      rw [hR'.2.2 U hUo, hRadon.2.2 U hUo]
      congr 1; ext s
      constructor <;> (rintro ⟨K, hKc, hKU, rfl⟩; exact ⟨K, hKc, hKU, by rw [hK_eq K hKc]⟩)
    intro E hE
    rw [hR'.2.1 E hE, hRadon.2.1 E hE]
    congr 1; ext s
    constructor <;> (rintro ⟨U, hUo, hEU, rfl⟩; exact ⟨U, hUo, hEU, by rw [hU_eq U hUo]⟩)
  exact ⟨⟨hB_sub, hcomp⟩, hRadon, hrep, huniq, ⟨hvar1, hvar2, hvar3, hvar4⟩⟩

/-! ### `TINT-PRO-00073` (§16.4.2, `DC`): Puente exacto entre Riesz–Markov–Kakutani y Daniell–Stone -/

/-- `TINT-PRO-00073`: Retículo vectorial elemental `C_c(X)` (sin dependencia de `Λ`). -/
def TINT_PRO_00073_ccLattice {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00056_ElementaryLattice X where
  carrier := { f : X → ℝ | TINT_DEF_00060_IsCc T f }
  nonempty := ⟨fun _ => 0, cc_zero T⟩
  linear_mem := fun hf hg α β => cc_linear T hf hg α β
  sup_mem := fun hf hg => cc_max T hf hg
  inf_mem := fun hf hg => cc_min T hf hg

private lemma ccLattice_satisfiesStone {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00059_SatisfiesStone (TINT_PRO_00073_ccLattice T) := by
  intro f hf
  refine ⟨isContinuousReal_min T hf.1 (isContinuousReal_const T 1), ?_⟩
  have hsub : TINT_DEF_00060_supp T (fun x => min (f x) 1) ⊆ TINT_DEF_00060_supp T f := by
    refine closure_mono T fun x hx => ?_
    intro hfx; apply hx; simp [hfx]
  exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hf.2 (isClosed_closure T _) hsub

/-- `TINT-PRO-00073` (Parte 1, `DC`): Cota local `|Λ(f)| ≤ C_K · M` para `supp(f) ⊆ K`,
y sistema elemental de Daniell `(C_c(X), Λ)` con condición de Stone. -/
theorem TINT_PRO_00073_local_bound_and_daniell {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (Λ : (X → ℝ) → ℝ) (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    (∀ K : Set X, TINT_DEF_00060_IsCompact T K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, TINT_DEF_00060_IsCc T f →
        TINT_DEF_00060_supp T f ⊆ K → ∀ M : ℝ, 0 ≤ M → (∀ x ∈ K, |f x| ≤ M) → |Λ f| ≤ C * M) ∧
    (∃ D : TINT_DEF_00056_DaniellSystem X,
      D.lattice = TINT_PRO_00073_ccLattice T ∧
      D.integral = Λ ∧
      TINT_DEF_00059_SatisfiesStone D.lattice) := by
  have hbound : ∀ K : Set X, TINT_DEF_00060_IsCompact T K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, TINT_DEF_00060_IsCc T f →
        TINT_DEF_00060_supp T f ⊆ K → ∀ M : ℝ, 0 ≤ M → (∀ x ∈ K, |f x| ≤ M) → |Λ f| ≤ C * M := by
    intro K hKc
    obtain ⟨ψ, hψK, _⟩ := TINT_LEM_00023_lch_urysohn T hLCH hKc T.isOpen_univ (Set.subset_univ K)
    refine ⟨Λ ψ, hΛ.2 ψ hψK.1 (fun x => (hψK.2.1 x).1), fun f hf hsupp M hM hfleM => ?_⟩
    have hupper : ∀ x, f x ≤ M * ψ x := fun x => by
      by_cases hxK : x ∈ K
      · rw [hψK.2.2 x hxK, mul_one]; exact (abs_le.mp (hfleM x hxK)).2
      · have hfx0 : f x = 0 := by by_contra hne; exact hxK (hsupp (subset_closure T _ hne))
        rw [hfx0]; exact mul_nonneg hM (hψK.2.1 x).1
    have hlower : ∀ x, (-M) * ψ x ≤ f x := fun x => by
      by_cases hxK : x ∈ K
      · rw [hψK.2.2 x hxK, mul_one]; exact (abs_le.mp (hfleM x hxK)).1
      · have hfx0 : f x = 0 := by by_contra hne; exact hxK (hsupp (subset_closure T _ hne))
        rw [hfx0]; nlinarith [(hψK.2.1 x).1]
    have h1 := posCc_mono hΛ hf (cc_smul T hψK.1 M) hupper
    have h2 := posCc_mono hΛ (cc_smul T hψK.1 (-M)) hf hlower
    rw [posCc_smul hΛ hψK.1 M] at h1
    rw [posCc_smul hΛ hψK.1 (-M)] at h2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hbound, ?_⟩
  refine ⟨{
    lattice := TINT_PRO_00073_ccLattice T
    integral := Λ
    d1_linear := fun hf hg α β => hΛ.1 _ _ hf hg α β
    d2_pos := fun hf hnn => hΛ.2 _ hf hnn
    d3_mono_zero := fun fseq hfseq hdec hnn hlim => by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K := TINT_DEF_00060_supp T (fseq 0)
      obtain ⟨C, hCnn, hCbound⟩ := hbound K (hfseq 0).2
      have hanti : ∀ x, Antitone (fun n => fseq n x) := fun x =>
        antitone_nat_of_succ_le (fun n => hdec n x)
      have hsupp_sub : ∀ n, TINT_DEF_00060_supp T (fseq n) ⊆ K := fun n =>
        closure_mono T fun x hne => by
          intro h0
          have hle : fseq n x ≤ fseq 0 x := hanti x (Nat.zero_le n)
          rw [h0] at hle
          exact hne (le_antisymm hle (hnn n x))
      obtain ⟨N, hN⟩ := TINT_PRO_00072_topological_dini T (hfseq 0).2 fseq
        (fun n => (hfseq n).1) (fun n x _ => hdec n x) (fun n x _ => hnn n x)
        (fun x _ => hlim x) (ε / (C + 1)) (div_pos hε (by linarith))
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have habs : ∀ x ∈ K, |fseq n x| ≤ ε / (C + 1) := fun x hxK => by
        rw [abs_of_nonneg (hnn n x)]; exact le_of_lt (hN n hn x hxK)
      have hbd := hCbound (fseq n) (hfseq n) (hsupp_sub n) (ε / (C + 1)) (by positivity) habs
      have hlt : C * (ε / (C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      exact lt_of_le_of_lt hbd hlt
  }, rfl, rfl, ccLattice_satisfiesStone T⟩

/-- Sistema elemental de Daniell canónico `(C_c(X), Λ)` asociado a un funcional positivo `Λ`. -/
noncomputable def TINT_PRO_00073_daniellSystemOfPosCc {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (Λ : (X → ℝ) → ℝ) (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    TINT_DEF_00056_DaniellSystem X :=
  (TINT_PRO_00073_local_bound_and_daniell T hLCH Λ hΛ).2.choose

private lemma daniellSystemOfPosCc_spec {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (Λ : (X → ℝ) → ℝ) (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    (TINT_PRO_00073_daniellSystemOfPosCc T hLCH Λ hΛ).lattice = TINT_PRO_00073_ccLattice T ∧
    (TINT_PRO_00073_daniellSystemOfPosCc T hLCH Λ hΛ).integral = Λ ∧
    TINT_DEF_00059_SatisfiesStone (TINT_PRO_00073_daniellSystemOfPosCc T hLCH Λ hΛ).lattice :=
  (TINT_PRO_00073_local_bound_and_daniell T hLCH Λ hΛ).2.choose_spec

/-- Auxiliar: integral de `u ∈ C_c(X)_↑` respecto de `μ̄` coincide con `Λ_↑(u)`. -/
private lemma upCone_rmk_integral {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (Λ : (X → ℝ) → ℝ) (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ)
    {u : X → TINT_DEF_00015_ExtReal}
    (hu : u ∈ TINT_DEF_00057_UpCone (TINT_PRO_00073_daniellSystemOfPosCc T hLCH Λ hΛ)) :
    let D := TINT_PRO_00073_daniellSystemOfPosCc T hLCH Λ hΛ
    let μbar := TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ
    TINT_DEF_00023_ExtMeasurable (TINT_DEF_00061_borelSigmaTop T) u ∧
    (TINT_DEF_00057_upIntegral D u < TINT_DEF_00015_ExtReal.posInf →
      TINT_DEF_00028_L1Integrable μbar u ∧
      TINT_DEF_00015_ExtReal.finite (TINT_DEF_00028_l1Integral μbar u) = TINT_DEF_00057_upIntegral D u) := by
  dsimp only
  let D := TINT_PRO_00073_daniellSystemOfPosCc T hLCH Λ hΛ
  let MΛ := TINT_THM_00086_rmkCompleteSigma T hLCH Λ hΛ
  let μbar := TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ
  let μ := TINT_THM_00086_rmkBorelMeasure T hLCH Λ hΛ
  have hDspec := daniellSystemOfPosCc_spec T hLCH Λ hΛ
  have hRMK := TINT_THM_00086_rmk_positive_representation T hLCH Λ hΛ
  obtain ⟨f, hfE, hfmono, hflim⟩ := hu
  have hfcc : ∀ n, TINT_DEF_00060_IsCc T (f n) := fun n => by
    have h := hfE n; rw [hDspec.1] at h; exact h
  have hfmeas : ∀ n, TINT_DEF_00023_ExtMeasurable (TINT_DEF_00061_borelSigmaTop T) (ofRealFun (f n)) :=
    fun n => (hRMK.2.2.1 (f n) (hfcc n)).1.1
  -- `u` es el supremo de `ofRealFun (f n)`
  have hu_eq : ∀ x, u x = TINT_PRO_00023_extSup (Set.range fun n => ofRealFun (f n) x) := hflim
  have hu_meas : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00061_borelSigmaTop T) u := by
    have hEq : u = extSeqSup (fun n => ofRealFun (f n)) := funext hu_eq
    rw [hEq]
    exact (TINT_PRO_00030_countable_limits (TINT_DEF_00061_borelSigmaTop T)
      (fun n => ofRealFun (f n)) hfmeas).1
  refine ⟨hu_meas, fun hfin => ?_⟩
  -- `w_n := ofReal (f n - f 0) ↑ w := extPosPart (u - f 0)` en `NNExtReal`
  let gn : ℕ → X → TINT_DEF_00015_NNExtReal := fun n x => ofReal (f n x - f 0 x)
  have hfmono_le : ∀ {a b : ℕ}, a ≤ b → ∀ x, f a x ≤ f b x := fun hab x =>
    monotone_nat_of_le_succ (fun k => hfmono k x) hab
  have hgn_nn : ∀ n x, 0 ≤ f n x - f 0 x := fun n x => sub_nonneg.mpr (hfmono_le (Nat.zero_le n) x)
  have hgn_mono : ∀ n x, gn n x ≤ gn (n + 1) x := fun n x => by
    dsimp only [gn]; rw [ofReal_of_nonneg (hgn_nn n x), ofReal_of_nonneg (hgn_nn (n + 1) x)]
    exact sub_le_sub_right (hfmono n x) (f 0 x)
  have hgn_meas : ∀ n, TINT_DEF_00023_NNMeasurable MΛ (gn n) := fun n =>
    nnMeasurable_ofReal_of_extMeasurable
      (fun a => hRMK.1.1 ((hRMK.2.2.1 _ (cc_sub T (hfcc n) (hfcc 0))).1.1 a)) (hgn_nn n)
  let g : X → TINT_DEF_00015_NNExtReal := nnSeqSup gn
  have hmct := TINT_THM_00029_monotone_convergence μbar gn hgn_meas hgn_mono
  -- Relacionamos `nnIntegral μbar (gn n)` con `Λ (f n) - Λ (f 0)`
  have hgn_int : ∀ n, TINT_DEF_00026_nnIntegral μbar (gn n) = ofReal (Λ (f n) - Λ (f 0)) := by
    intro n
    have hsub_cc := cc_sub T (hfcc n) (hfcc 0)
    have hsub_L1_μ := (hRMK.2.2.1 _ hsub_cc).1
    have hsub_int_μ := (hRMK.2.2.1 _ hsub_cc).2
    -- `nnIntegral μbar` coincide con `nnIntegral μ` para funciones borelianas
    have heq_nn : TINT_DEF_00026_nnIntegral μbar (gn n) = TINT_DEF_00026_nnIntegral μ (gn n) := by
      refine le_antisymm ?_ ?_
      · have hgn_bm : TINT_DEF_00023_NNMeasurable (TINT_DEF_00061_borelSigmaTop T) (gn n) :=
          nnMeasurable_ofReal_of_extMeasurable (hRMK.2.2.1 _ hsub_cc).1.1 (hgn_nn n)
        have happrox := TINT_THM_00028_simple_approximation (gn n) hgn_bm
        let sn := TINT_THM_00028_dyadicApprox (gn n) hgn_bm
        have hsn_mono : ∀ k x, (sn k).toNNFun x ≤ (sn (k + 1)).toNNFun x := fun k x =>
          happrox.2.1 k x
        have hsn_lim := happrox.2.2.2.1
        let sn_M : ℕ → TINT_DEF_00024_SimpleNNFun MΛ := fun k =>
          { toFun := (sn k).toFun
            nonneg := (sn k).nonneg
            finite_range := (sn k).finite_range
            measurable := fun a => hRMK.1.1 ((sn k).measurable a) }
        have hm1 := TINT_THM_00029_monotone_convergence μbar (fun k => (sn_M k).toNNFun)
          (fun k => (sn_M k).toNNFun_measurable) hsn_mono
        have hm2 := TINT_THM_00029_monotone_convergence μ (fun k => (sn k).toNNFun)
          (fun k => (sn k).toNNFun_measurable) hsn_mono
        have hEqf : nnSeqSup (fun k => (sn k).toNNFun) = gn n := funext hsn_lim
        have hEqfM : nnSeqSup (fun k => (sn_M k).toNNFun) = gn n := hEqf
        conv_lhs => rw [← hEqfM]
        conv_rhs => rw [← hEqf]
        rw [hm1.2, hm2.2]
        exact le_of_eq (by
          congr 1; ext v
          constructor
          · rintro ⟨k, rfl⟩
            refine ⟨k, ?_⟩; dsimp only
            rw [TINT_PRO_00032_consistent_simple μbar (sn_M k), TINT_PRO_00032_consistent_simple μ (sn k)]
            rfl
          · rintro ⟨k, rfl⟩
            refine ⟨k, ?_⟩; dsimp only
            rw [TINT_PRO_00032_consistent_simple μbar (sn_M k), TINT_PRO_00032_consistent_simple μ (sn k)]
            rfl)
      · refine nnSup_le ?_
        rintro _ ⟨s, hsle, rfl⟩
        let sM : TINT_DEF_00024_SimpleNNFun MΛ :=
          { toFun := s.toFun
            nonneg := s.nonneg
            finite_range := s.finite_range
            measurable := fun a => hRMK.1.1 (s.measurable a) }
        have h1 : TINT_DEF_00025_simpleIntegral μ s = TINT_DEF_00025_simpleIntegral μbar sM := rfl
        rw [h1, ← TINT_PRO_00032_consistent_simple μbar sM]
        exact (TINT_PRO_00032_mono_homog_null μbar _ _).1 hsle
    rw [heq_nn, ← l1IntegralR_eq_nnIntegral_toReal_of_nonneg μ hsub_L1_μ (hgn_nn n),
      hsub_int_μ, posCc_sub hΛ (hfcc n) (hfcc 0)]
  -- `upIntegral D u = finite (Λ (f 0)) + nnSup { ofReal (Λ (f n) - Λ (f 0)) }`
  have hup_eq : TINT_DEF_00057_upIntegral D u =
      TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (Λ (f n))) := by
    have h1 := (TINT_PRO_00067_upCone_props D).1 hfE hfmono hflim
    rw [h1]
    have hInt : D.integral = Λ := hDspec.2.1
    rw [hInt]
  have hg_int_eq : TINT_DEF_00026_nnIntegral μbar g =
      TINT_PRO_00023_nnSup (Set.range fun n => ofReal (Λ (f n) - Λ (f 0))) := by
    dsimp only [g]; rw [hmct.2]; simp_rw [hgn_int]
  -- Como `upIntegral D u < +∞`, obtenemos `rU : ℝ` con `upIntegral D u = finite rU`
  have hup_not_neg : TINT_DEF_00057_upIntegral D u ≠ TINT_DEF_00015_ExtReal.negInf := by
    have hle : TINT_DEF_00015_ExtReal.finite (Λ (f 0)) ≤ TINT_DEF_00057_upIntegral D u := by
      rw [hup_eq]; exact le_extSup' ⟨0, rfl⟩
    intro hneg; rw [hneg] at hle; exact hle
  obtain ⟨rU, hEqU⟩ : ∃ rU : ℝ, TINT_DEF_00057_upIntegral D u = TINT_DEF_00015_ExtReal.finite rU := by
    cases h : TINT_DEF_00057_upIntegral D u with
    | negInf => exact False.elim (hup_not_neg h)
    | posInf => rw [h] at hfin; exact False.elim hfin
    | finite r => exact ⟨r, rfl⟩
  have hle_rU : ∀ n, Λ (f n) ≤ rU := fun n => by
    have h1 : TINT_DEF_00015_ExtReal.finite (Λ (f n)) ≤ TINT_DEF_00015_ExtReal.finite rU := by
      rw [← hEqU, hup_eq]; exact le_extSup' ⟨n, rfl⟩
    exact h1
  have hrU_ge : Λ (f 0) ≤ rU := hle_rU 0
  have hg_int_val : TINT_DEF_00026_nnIntegral μbar g = finite (rU - Λ (f 0)) (sub_nonneg.mpr hrU_ge) := by
    rw [hg_int_eq]
    refine le_antisymm ?_ ?_
    · refine nnSup_le ?_
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [ofReal_of_nonneg (sub_nonneg.mpr (posCc_mono hΛ (hfcc 0) (hfcc n) (hfmono_le (Nat.zero_le n))))]
      show Λ (f n) - Λ (f 0) ≤ rU - Λ (f 0); linarith [hle_rU n]
    · by_contra hnot
      have hlt : TINT_PRO_00023_nnSup (Set.range fun n => ofReal (Λ (f n) - Λ (f 0))) <
          finite (rU - Λ (f 0)) (sub_nonneg.mpr hrU_ge) := lt_of_not_ge hnot
      obtain ⟨rS, hrS, hEqS⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt (finite_lt_posInf _ _))
      have hSlt : rS < rU - Λ (f 0) := by rw [hEqS] at hlt; exact hlt
      have hup_le : TINT_DEF_00057_upIntegral D u ≤ TINT_DEF_00015_ExtReal.finite (rS + Λ (f 0)) := by
        rw [hup_eq]
        refine extSup_le' ?_
        rintro _ ⟨n, rfl⟩
        have h1 : ofReal (Λ (f n) - Λ (f 0)) ≤ finite rS hrS := by
          rw [← hEqS]; exact le_nnSup ⟨n, rfl⟩
        rw [ofReal_of_nonneg (sub_nonneg.mpr (posCc_mono hΛ (hfcc 0) (hfcc n) (hfmono_le (Nat.zero_le n))))] at h1
        have h1R : Λ (f n) - Λ (f 0) ≤ rS := h1
        show Λ (f n) ≤ rS + Λ (f 0); linarith
      rw [hEqU] at hup_le
      have : rU ≤ rS + Λ (f 0) := hup_le
      linarith
  -- Relacionamos `u` con `f 0 + g` puntualmente en `ExtReal`
  have hu_split : ∀ x, u x = match g x with
      | .finite r _ => TINT_DEF_00015_ExtReal.finite (f 0 x + r)
      | .posInf => TINT_DEF_00015_ExtReal.posInf := by
    intro x
    rw [hu_eq x]
    cases hgx : g x with
    | posInf =>
      refine le_antisymm (TINT_DEF_00015_ExtReal.le_posInf _) ?_
      by_contra hnot
      have hlt : TINT_PRO_00023_extSup (Set.range fun n => ofRealFun (f n) x) <
          TINT_DEF_00015_ExtReal.posInf := lt_of_not_ge hnot
      cases hs : TINT_PRO_00023_extSup (Set.range fun n => ofRealFun (f n) x) with
      | posInf => rw [hs] at hlt; exact lt_irrefl _ hlt
      | negInf =>
        have h0 : ofRealFun (f 0) x ≤ TINT_DEF_00015_ExtReal.negInf := by rw [← hs]; exact le_extSup' ⟨0, rfl⟩
        exact h0
      | finite M =>
        have hbdd : g x ≤ ofReal (max (M - f 0 x) 0) := by
          refine nnSup_le ?_
          rintro _ ⟨n, rfl⟩
          have h1 : ofRealFun (f n) x ≤ TINT_DEF_00015_ExtReal.finite M := by rw [← hs]; exact le_extSup' ⟨n, rfl⟩
          have h1R : f n x ≤ M := h1
          dsimp only [gn]; rw [ofReal_of_nonneg (hgn_nn n x), ofReal_of_nonneg (le_max_right _ _)]
          show f n x - f 0 x ≤ max (M - f 0 x) 0
          exact le_trans (sub_le_sub_right h1R (f 0 x)) (le_max_left _ _)
        rw [hgx, ofReal_of_nonneg (le_max_right _ _)] at hbdd
        exact hbdd
    | finite rx hrx =>
      refine le_antisymm ?_ ?_
      · refine extSup_le' ?_
        rintro _ ⟨n, rfl⟩
        have h1 : gn n x ≤ finite rx hrx := by rw [← hgx]; exact le_nnSup ⟨n, rfl⟩
        dsimp only [gn] at h1; rw [ofReal_of_nonneg (hgn_nn n x)] at h1
        have h1R : f n x - f 0 x ≤ rx := h1
        show f n x ≤ f 0 x + rx; linarith
      · by_contra hnot
        have hlt : TINT_PRO_00023_extSup (Set.range fun n => ofRealFun (f n) x) <
            TINT_DEF_00015_ExtReal.finite (f 0 x + rx) := lt_of_not_ge hnot
        have hnot_neg : TINT_PRO_00023_extSup (Set.range fun n => ofRealFun (f n) x) ≠
            TINT_DEF_00015_ExtReal.negInf := by
          intro hneg
          have h0 : ofRealFun (f 0) x ≤ TINT_DEF_00015_ExtReal.negInf := by
            rw [← hneg]; exact le_extSup' ⟨0, rfl⟩
          exact h0
        cases hs : TINT_PRO_00023_extSup (Set.range fun n => ofRealFun (f n) x) with
        | negInf => exact hnot_neg hs
        | posInf => rw [hs] at hlt; exact hlt
        | finite s =>
          rw [hs] at hlt
          have hslt : s < f 0 x + rx := hlt
          have hle : g x ≤ ofReal (max (s - f 0 x) 0) := by
            refine nnSup_le ?_
            rintro _ ⟨n, rfl⟩
            have h1 : ofRealFun (f n) x ≤ TINT_DEF_00015_ExtReal.finite s := by rw [← hs]; exact le_extSup' ⟨n, rfl⟩
            have h1R : f n x ≤ s := h1
            dsimp only [gn]; rw [ofReal_of_nonneg (hgn_nn n x), ofReal_of_nonneg (le_max_right _ _)]
            show f n x - f 0 x ≤ max (s - f 0 x) 0
            exact le_trans (sub_le_sub_right h1R (f 0 x)) (le_max_left _ _)
          rw [hgx, ofReal_of_nonneg (le_max_right _ _)] at hle
          have hleR : rx ≤ max (s - f 0 x) 0 := hle
          have h0le : f 0 x ≤ s := by
            have h0 : ofRealFun (f 0) x ≤ TINT_DEF_00015_ExtReal.finite s := by rw [← hs]; exact le_extSup' ⟨0, rfl⟩
            exact h0
          rw [max_eq_left (sub_nonneg.mpr h0le)] at hleR
          linarith
  -- Como `nnIntegral μbar g < +∞`, `g < +∞` `μbar`-c.t.p. y `u = l1Add (ofRealFun (f 0)) g_ext` `μbar`-c.t.p.
  have hg_fin_int : TINT_DEF_00026_nnIntegral μbar g < posInf := by
    rw [hg_int_val]; exact finite_lt_posInf _ _
  have hg_ext_L1 : TINT_DEF_00028_L1Integrable μbar (fun x => (g x).toExtReal) := by
    rw [TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨hmct.1, ?_⟩
    have hEq : (fun x => extAbs (g x).toExtReal) = g := by
      funext x; cases g x with
      | posInf => rfl
      | finite r hr =>
        change extAbs (TINT_DEF_00015_ExtReal.finite r) = finite r hr
        rw [Chapter6.DominatedConvergence.extAbs_finite, abs_of_nonneg hr, ofReal_of_nonneg hr]
    rwa [hEq]
  have hf0_L1_bar : TINT_DEF_00028_L1Integrable μbar (ofRealFun (f 0)) := by
    rw [TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨fun a => hRMK.1.1 ((hRMK.2.2.1 (f 0) (hfcc 0)).1.1 a), ?_⟩
    -- Acotamos `extAbs (ofRealFun (f 0))` por `M0 * 1_{K0}`
    have hK0_mem : TINT_DEF_00060_supp T (f 0) ∈ MΛ.sets :=
      hRMK.1.1 (isCompact_mem_borelSigmaTop T hLCH.1 (hfcc 0).2)
    by_cases hne : (TINT_DEF_00060_supp T (f 0)).Nonempty
    · obtain ⟨_, ⟨xm, _, hxm⟩⟩ :=
        (TINT_PRO_00070_compact_closed_and_extrema T).2.2 (hfcc 0).2 hne (isContinuousReal_abs T (hfcc 0).1)
      let M0 := |f 0 xm|
      have hdom : ∀ x, extAbs (ofRealFun (f 0) x) ≤ ofReal M0 * TINT_DEF_00024_nnIndicator (TINT_DEF_00060_supp T (f 0)) x := by
        intro x; dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite]
        by_cases hx : x ∈ TINT_DEF_00060_supp T (f 0)
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
          rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _)]
          exact hxm x hx
        · have h0 : f 0 x = 0 := by by_contra hne'; exact hx (subset_closure T _ hne')
          rw [h0, abs_zero, ofReal_of_nonneg le_rfl, ← zero_def]; exact zero_le _
      have hle := (TINT_PRO_00032_mono_homog_null μbar _ _).1 hdom
      rw [(TINT_PRO_00032_mono_homog_null μbar
          (TINT_DEF_00024_nnIndicator (TINT_DEF_00060_supp T (f 0))) (fun _ => 0)).2.2.1 M0 (abs_nonneg _),
        nnIntegral_nnIndicator_eq μbar hK0_mem] at hle
      obtain ⟨r0, hr0, hEq0⟩ := (lt_posInf_iff_exists_finite _).mp (hRMK.2.1.1 _ (hfcc 0).2)
      change μbar (TINT_DEF_00060_supp T (f 0)) = finite r0 hr0 at hEq0
      rw [hEq0, ofReal_of_nonneg (abs_nonneg _), finite_mul_finite] at hle
      exact lt_of_le_of_lt hle (finite_lt_posInf _ _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : ∀ x, f 0 x = 0 := fun x => by
        by_contra hne'; have : x ∈ TINT_DEF_00060_supp T (f 0) := subset_closure T _ hne'
        rw [hne] at this; exact this
      have hEq0 : (fun x => extAbs (ofRealFun (f 0) x)) = fun _ => ofReal 0 * (0 : TINT_DEF_00015_NNExtReal) := by
        funext x; dsimp only [ofRealFun]; rw [h0 x, Chapter6.DominatedConvergence.extAbs_finite, abs_zero,
          ofReal_of_nonneg le_rfl, ← zero_def, zero_mul]
      rw [hEq0, (TINT_PRO_00032_mono_homog_null μbar (fun _ => 0) (fun _ => 0)).2.2.1 0 le_rfl,
        ofReal_of_nonneg le_rfl, ← zero_def, zero_mul, zero_def]
      exact finite_lt_posInf 0 le_rfl
  have hf0_int_bar : TINT_DEF_00028_l1Integral μbar (ofRealFun (f 0)) = Λ (f 0) := by
    have hfp := cc_posPart T (hfcc 0)
    have hfm := cc_negPart T (hfcc 0)
    have hnn_eq : ∀ h : X → ℝ, TINT_DEF_00060_IsCc T h → (∀ x, 0 ≤ h x) →
        TINT_DEF_00026_nnIntegral μbar (fun x => ofReal (h x)) =
        TINT_DEF_00026_nnIntegral μ (fun x => ofReal (h x)) := by
      intro h hcc hnn
      have hbm : TINT_DEF_00023_NNMeasurable (TINT_DEF_00061_borelSigmaTop T) (fun x => ofReal (h x)) :=
        nnMeasurable_ofReal_of_extMeasurable (hRMK.2.2.1 h hcc).1.1 hnn
      have happrox := TINT_THM_00028_simple_approximation (fun x => ofReal (h x)) hbm
      let sn := TINT_THM_00028_dyadicApprox (fun x => ofReal (h x)) hbm
      have hsn_mono : ∀ k x, (sn k).toNNFun x ≤ (sn (k + 1)).toNNFun x := fun k x =>
        happrox.2.1 k x
      have hsn_lim := happrox.2.2.2.1
      let sn_M : ℕ → TINT_DEF_00024_SimpleNNFun MΛ := fun k =>
        { toFun := (sn k).toFun
          nonneg := (sn k).nonneg
          finite_range := (sn k).finite_range
          measurable := fun a => hRMK.1.1 ((sn k).measurable a) }
      have hm1 := TINT_THM_00029_monotone_convergence μbar (fun k => (sn_M k).toNNFun)
        (fun k => (sn_M k).toNNFun_measurable) hsn_mono
      have hm2 := TINT_THM_00029_monotone_convergence μ (fun k => (sn k).toNNFun)
        (fun k => (sn k).toNNFun_measurable) hsn_mono
      have hEqf : nnSeqSup (fun k => (sn k).toNNFun) = fun x => ofReal (h x) := funext hsn_lim
      have hEqfM : nnSeqSup (fun k => (sn_M k).toNNFun) = fun x => ofReal (h x) := hEqf
      conv_lhs => rw [← hEqfM]
      conv_rhs => rw [← hEqf]
      rw [hm1.2, hm2.2]
      congr 1; ext v
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩; dsimp only
        rw [TINT_PRO_00032_consistent_simple μbar (sn_M k), TINT_PRO_00032_consistent_simple μ (sn k)]
        rfl
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩; dsimp only
        rw [TINT_PRO_00032_consistent_simple μbar (sn_M k), TINT_PRO_00032_consistent_simple μ (sn k)]
        rfl
    have hpos_eq : (fun x => extPosPart (ofRealFun (f 0) x)) = fun x => ofReal (max (f 0 x) 0) := by
      funext x; dsimp only [ofRealFun]; rw [extPosPart_finite]
    have hneg_eq : (fun x => extNegPart (ofRealFun (f 0) x)) = fun x => ofReal (max (-f 0 x) 0) := by
      funext x; dsimp only [ofRealFun]; rw [extNegPart_finite]
    unfold TINT_DEF_00028_l1Integral
    rw [hpos_eq, hneg_eq, hnn_eq _ hfp (fun x => le_max_right _ _),
      hnn_eq _ hfm (fun x => le_max_right _ _)]
    have hEq2 : (TINT_DEF_00026_nnIntegral μ fun x => ofReal (max (f 0 x) 0)).toReal -
        (TINT_DEF_00026_nnIntegral μ fun x => ofReal (max (-f 0 x) 0)).toReal =
        l1IntegralR μ (f 0) := by
      unfold l1IntegralR TINT_DEF_00028_l1Integral
      rw [hpos_eq, hneg_eq]
    rw [hEq2, (hRMK.2.2.1 (f 0) (hfcc 0)).2]
  -- `u` coincide `μbar`-c.t.p. con `l1Add (ofRealFun (f 0)) g_ext`
  have hsum_L1 := (l1_add' μbar hf0_L1_bar hg_ext_L1).1
  have hsum_int := (l1_add' μbar hf0_L1_bar hg_ext_L1).2
  have hg_ae_fin : TINT_DEF_00027_AlmostEverywhere μbar (fun x => g x < posInf) :=
    (TINT_PRO_00032_zero_and_finite_ae μbar hmct.1).2 hg_fin_int
  have hae_eq : TINT_DEF_00027_AlmostEverywhere μbar
      (fun x => u x = TINT_DEF_00028_l1Add (ofRealFun (f 0)) (fun y => (g y).toExtReal) x) := by
    refine ae_mono hg_ae_fin fun x hgx => ?_
    obtain ⟨rx, hrx, hEqx⟩ := (lt_posInf_iff_exists_finite (g x)).mp hgx
    rw [hu_split x, hEqx]
    unfold TINT_DEF_00028_l1Add ofRealFun
    simp [hEqx, TINT_DEF_00015_NNExtReal.toExtReal]
  have hu_L1 : TINT_DEF_00028_L1Integrable μbar u :=
    (TINT_PRO_00033_ae_invariance μbar hsum_L1 (fun a => hRMK.1.1 (hu_meas a)) hae_eq).1
  have hu_int : TINT_DEF_00028_l1Integral μbar u =
      TINT_DEF_00028_l1Integral μbar (TINT_DEF_00028_l1Add (ofRealFun (f 0)) (fun y => (g y).toExtReal)) :=
    (TINT_PRO_00033_ae_invariance μbar hsum_L1 (fun a => hRMK.1.1 (hu_meas a)) hae_eq).2
  have hg_int_r : TINT_DEF_00028_l1Integral μbar (fun x => (g x).toExtReal) = rU - Λ (f 0) := by
    have hEqg : (fun x => extPosPart (g x).toExtReal) = g := by
      funext x; cases g x with
      | posInf => rfl
      | finite r hr =>
        change extPosPart (TINT_DEF_00015_ExtReal.finite r) = finite r hr
        rw [extPosPart_finite, max_eq_left hr, ofReal_of_nonneg hr]
    have hEqgn : (fun x => extNegPart (g x).toExtReal) = fun _ => 0 := by
      funext x; cases g x with
      | posInf => rfl
      | finite r hr =>
        change extNegPart (TINT_DEF_00015_ExtReal.finite r) = 0
        rw [extNegPart_finite, max_eq_right (by linarith), ofReal_of_nonneg le_rfl, ← zero_def]
    have hgn0 : TINT_DEF_00026_nnIntegral μbar (fun x => extNegPart (g x).toExtReal) = 0 := by
      rw [hEqgn]
      have h0 : (fun _ : X => (0 : TINT_DEF_00015_NNExtReal)) = fun _ => ofReal 0 * (0 : TINT_DEF_00015_NNExtReal) := by
        funext _; rw [ofReal_of_nonneg le_rfl, ← zero_def, zero_mul]
      rw [h0, (TINT_PRO_00032_mono_homog_null μbar (fun _ => 0) (fun _ => 0)).2.2.1 0 le_rfl,
        ofReal_of_nonneg le_rfl, ← zero_def, zero_mul]
    unfold TINT_DEF_00028_l1Integral
    rw [hEqg, hg_int_val, hgn0]; simp [zero_def]
  refine ⟨hu_L1, ?_⟩
  rw [hu_int, hsum_int, hf0_int_bar, hg_int_r, hEqU]
  congr 1; ring

/-- `TINT-PRO-00073` (Parte 2, `DC`): Acoplamiento `ℒ¹(Λ) ⊆ ℒ¹(X, ℳ_Λ, μ̄)` con igualdad de
integrales (blindando la aritmética extendida mediante el nulo boreliano `N_0`), y coincidencia
en `σ(C_c(X))` cuando `X` es `σ`-compacto. -/
theorem TINT_PRO_00073_daniell_rmk_coupling {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (Λ : (X → ℝ) → ℝ) (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    let D := TINT_PRO_00073_daniellSystemOfPosCc T hLCH Λ hΛ
    let μbar := TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ
    let μ := TINT_THM_00086_rmkBorelMeasure T hLCH Λ hΛ
    (∀ f : X → TINT_DEF_00015_ExtReal, f ∈ TINT_DEF_00058_DaniellL1 D →
      TINT_DEF_00028_L1Integrable μbar f ∧
      TINT_DEF_00028_l1Integral μbar f = TINT_DEF_00058_daniellIntegral D f) ∧
    (TINT_DEF_00060_IsSigmaCompact T →
      ∀ E ∈ (TINT_THM_00083_sigmaGenerated D.lattice).sets,
        E ∈ (TINT_DEF_00061_borelSigmaTop T).sets ∧
        TINT_DEF_00059_daniellMeasure D E = μ E) := by
  dsimp only
  let D := TINT_PRO_00073_daniellSystemOfPosCc T hLCH Λ hΛ
  let MΛ := TINT_THM_00086_rmkCompleteSigma T hLCH Λ hΛ
  let μbar := TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ
  let μ := TINT_THM_00086_rmkBorelMeasure T hLCH Λ hΛ
  have hDspec := daniellSystemOfPosCc_spec T hLCH Λ hΛ
  have hRMK := TINT_THM_00086_rmk_positive_representation T hLCH Λ hΛ
  have hdown_rmk : ∀ v : X → TINT_DEF_00015_ExtReal, v ∈ TINT_DEF_00057_DownCone D →
      TINT_DEF_00023_ExtMeasurable (TINT_DEF_00061_borelSigmaTop T) v ∧
      (TINT_DEF_00015_ExtReal.negInf < TINT_DEF_00057_downIntegral D v →
        TINT_DEF_00028_L1Integrable μbar v ∧
        TINT_DEF_00015_ExtReal.finite (TINT_DEF_00028_l1Integral μbar v) = TINT_DEF_00057_downIntegral D v) := by
    intro v hv
    have hu := upCone_rmk_integral T hLCH Λ hΛ hv
    have hv_m : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00061_borelSigmaTop T) v := by
      have hEq : v = fun x => -(-v x) := funext fun x => (extNeg_invol (v x)).symm
      rw [hEq]; exact extMeasurable_neg hu.1
    refine ⟨hv_m, fun hgt => ?_⟩
    have hlt : TINT_DEF_00057_upIntegral D (fun x => -v x) < TINT_DEF_00015_ExtReal.posInf := by
      unfold TINT_DEF_00057_downIntegral at hgt
      cases h : TINT_DEF_00057_upIntegral D (fun x => -v x) with
      | posInf => rw [h] at hgt; exact False.elim hgt
      | finite _ => trivial
      | negInf => trivial
    obtain ⟨hneg_L1, hneg_int⟩ := hu.2 hlt
    have hv_L1 : TINT_DEF_00028_L1Integrable μbar v := by
      have hEq : v = fun x => -(-v x) := funext fun x => (extNeg_invol (v x)).symm
      rw [hEq]; exact (l1_neg' μbar hneg_L1).1
    have hv_int : TINT_DEF_00028_l1Integral μbar v = -TINT_DEF_00028_l1Integral μbar (fun x => -v x) := by
      have hEq : v = fun x => -(-v x) := funext fun x => (extNeg_invol (v x)).symm
      conv_lhs => rw [hEq]
      exact (l1_neg' μbar hneg_L1).2
    refine ⟨hv_L1, ?_⟩
    unfold TINT_DEF_00057_downIntegral
    rw [← hneg_int, hv_int]; rfl
  -- Parte (2a): `ℒ¹(Λ) ⊆ ℒ¹(μbar)` con igualdad de integrales
  have hcouple : ∀ f : X → TINT_DEF_00015_ExtReal, f ∈ TINT_DEF_00058_DaniellL1 D →
      TINT_DEF_00028_L1Integrable μbar f ∧
      TINT_DEF_00028_l1Integral μbar f = TINT_DEF_00058_daniellIntegral D f := by
    intro f hfL1
    have hsand := ((TINT_THM_00080_sandwich_lattice_density D).1 f).mp hfL1
    have hex : ∀ n : ℕ, ∃ vu : (X → TINT_DEF_00015_ExtReal) × (X → TINT_DEF_00015_ExtReal),
        vu.1 ∈ TINT_DEF_00057_DownCone D ∧ vu.2 ∈ TINT_DEF_00057_UpCone D ∧
        (∀ x, vu.1 x ≤ f x) ∧ (∀ x, f x ≤ vu.2 x) ∧
        (∃ rv ru : ℝ, TINT_DEF_00057_downIntegral D vu.1 = .finite rv ∧
          TINT_DEF_00057_upIntegral D vu.2 = .finite ru ∧ ru - rv < 1 / ((n : ℝ) + 1)) := fun n => by
      obtain ⟨v, hv, u, hu, rv, ru, hEqv, hEqu, hvf, hlt⟩ := hsand (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨(v, u), hv, hu, fun x => (hvf x).1, fun x => (hvf x).2, rv, ru, hEqv, hEqu, hlt⟩
    let vn : ℕ → X → TINT_DEF_00015_ExtReal := fun n => (hex n).choose.1
    let un : ℕ → X → TINT_DEF_00015_ExtReal := fun n => (hex n).choose.2
    have hvn_d : ∀ n, vn n ∈ TINT_DEF_00057_DownCone D := fun n => (hex n).choose_spec.1
    have hun_u : ∀ n, un n ∈ TINT_DEF_00057_UpCone D := fun n => (hex n).choose_spec.2.1
    have hvn_le : ∀ n x, vn n x ≤ f x := fun n => (hex n).choose_spec.2.2.1
    have hfun_le : ∀ n x, f x ≤ un n x := fun n => (hex n).choose_spec.2.2.2.1
    have hgap : ∀ n, ∃ rv ru : ℝ, TINT_DEF_00057_downIntegral D (vn n) = .finite rv ∧
        TINT_DEF_00057_upIntegral D (un n) = .finite ru ∧ ru - rv < 1 / ((n : ℝ) + 1) :=
      fun n => (hex n).choose_spec.2.2.2.2
    have hvn_L1 : ∀ n, TINT_DEF_00028_L1Integrable μbar (vn n) := fun n => by
      obtain ⟨rv, _, hEqv, _, _⟩ := hgap n
      exact ((hdown_rmk (vn n) (hvn_d n)).2 (by rw [hEqv]; trivial)).1
    have hun_L1 : ∀ n, TINT_DEF_00028_L1Integrable μbar (un n) := fun n => by
      obtain ⟨_, ru, _, hEqu, _⟩ := hgap n
      exact ((upCone_rmk_integral T hLCH Λ hΛ (hun_u n)).2 (by rw [hEqu]; trivial)).1
    have hvn_int : ∀ n, TINT_DEF_00015_ExtReal.finite (TINT_DEF_00028_l1Integral μbar (vn n)) =
        TINT_DEF_00057_downIntegral D (vn n) := fun n => by
      obtain ⟨rv, _, hEqv, _, _⟩ := hgap n
      exact ((hdown_rmk (vn n) (hvn_d n)).2 (by rw [hEqv]; trivial)).2
    have hun_int : ∀ n, TINT_DEF_00015_ExtReal.finite (TINT_DEF_00028_l1Integral μbar (un n)) =
        TINT_DEF_00057_upIntegral D (un n) := fun n => by
      obtain ⟨_, ru, _, hEqu, _⟩ := hgap n
      exact ((upCone_rmk_integral T hLCH Λ hΛ (hun_u n)).2 (by rw [hEqu]; trivial)).2
    -- Definimos `v := sup_n vn`, `u := inf_n un` (ambas `ℬ(X)`-medibles) y el nulo boreliano `N_0`
    let v : X → TINT_DEF_00015_ExtReal := extSeqSup vn
    let u : X → TINT_DEF_00015_ExtReal := extSeqInf un
    have hv_bm : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00061_borelSigmaTop T) v :=
      (TINT_PRO_00030_countable_limits (TINT_DEF_00061_borelSigmaTop T) vn
        (fun n => (hdown_rmk (vn n) (hvn_d n)).1)).1
    have hu_bm : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00061_borelSigmaTop T) u :=
      (TINT_PRO_00030_countable_limits (TINT_DEF_00061_borelSigmaTop T) un
        (fun n => (upCone_rmk_integral T hLCH Λ hΛ (hun_u n)).1)).2.1
    have hvfu : ∀ x, v x ≤ f x ∧ f x ≤ u x := fun x =>
      ⟨extSup_le' (by rintro _ ⟨n, rfl⟩; exact hvn_le n x),
       le_extInf' (by rintro _ ⟨n, rfl⟩; exact hfun_le n x)⟩
    have hv_L1 : TINT_DEF_00028_L1Integrable μbar v := by
      rw [TINT_DEF_00028_l1Integrable_iff_abs]
      refine ⟨fun a => hRMK.1.1 (hv_bm a), ?_⟩
      have hdom : ∀ x, extAbs (v x) ≤ extAbs (vn 0 x) + extAbs (un 0 x) := fun x => by
        have h1 : vn 0 x ≤ v x := le_extSup' ⟨0, rfl⟩
        have h2 : v x ≤ un 0 x := (hvfu x).1.trans (hfun_le 0 x)
        cases hvx : v x <;> rw [hvx] at h1 h2
        · cases hvn0 : vn 0 x <;> rw [hvn0] at h1
          · exact le_add_right _ _
          · exact False.elim h1
          · exact False.elim h1
        · rename_i rv
          cases hvn0 : vn 0 x <;> rw [hvn0] at h1
          · change _ ≤ posInf + _; rw [posInf_add]; exact le_posInf _
          · rename_i r1
            cases hun0 : un 0 x <;> rw [hun0] at h2
            · exact False.elim h2
            · rename_i r2
              rw [Chapter6.DominatedConvergence.extAbs_finite,
                Chapter6.DominatedConvergence.extAbs_finite,
                Chapter6.DominatedConvergence.extAbs_finite,
                ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _),
                ofReal_of_nonneg (abs_nonneg _), finite_add_finite]
              have h1R : r1 ≤ rv := h1
              have h2R : rv ≤ r2 := h2
              show |rv| ≤ |r1| + |r2|
              rw [abs_le]
              exact ⟨by linarith [neg_abs_le r1, abs_nonneg r2], by linarith [le_abs_self r2, abs_nonneg r1]⟩
            · change _ ≤ _ + posInf; rw [add_posInf]; exact le_posInf _
          · exact False.elim h1
        · cases hun0 : un 0 x <;> rw [hun0] at h2
          · exact False.elim h2
          · exact False.elim h2
          · change _ ≤ _ + posInf; rw [add_posInf]; exact le_posInf _
      have hle1 := (TINT_PRO_00032_mono_homog_null μbar _ _).1 hdom
      have hmeas1 := (TINT_PRO_00030_algebra MΛ (hvn_L1 0).1 (hvn_L1 0).1).2.2.2.1
      have hmeas2 := (TINT_PRO_00030_algebra MΛ (hun_L1 0).1 (hun_L1 0).1).2.2.2.1
      rw [(TINT_COR_00007_add_and_linear μbar hmeas1 hmeas2).1] at hle1
      obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp
        (((TINT_DEF_00028_l1Integrable_iff_abs μbar _).mp (hvn_L1 0)).2)
      obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp
        (((TINT_DEF_00028_l1Integrable_iff_abs μbar _).mp (hun_L1 0)).2)
      rw [hEq1, hEq2, finite_add_finite] at hle1
      exact lt_of_le_of_lt hle1 (finite_lt_posInf _ _)
    have hu_L1 : TINT_DEF_00028_L1Integrable μbar u := by
      rw [TINT_DEF_00028_l1Integrable_iff_abs]
      refine ⟨fun a => hRMK.1.1 (hu_bm a), ?_⟩
      have hdom : ∀ x, extAbs (u x) ≤ extAbs (vn 0 x) + extAbs (un 0 x) := fun x => by
        have h1 : vn 0 x ≤ u x := (hvn_le 0 x).trans (hvfu x).2
        have h2 : u x ≤ un 0 x := extInf_le' ⟨0, rfl⟩
        cases hux : u x <;> rw [hux] at h1 h2
        · cases hvn0 : vn 0 x <;> rw [hvn0] at h1
          · exact le_add_right _ _
          · exact False.elim h1
          · exact False.elim h1
        · rename_i ru
          cases hvn0 : vn 0 x <;> rw [hvn0] at h1
          · change _ ≤ posInf + _; rw [posInf_add]; exact le_posInf _
          · rename_i r1
            cases hun0 : un 0 x <;> rw [hun0] at h2
            · exact False.elim h2
            · rename_i r2
              rw [Chapter6.DominatedConvergence.extAbs_finite,
                Chapter6.DominatedConvergence.extAbs_finite,
                Chapter6.DominatedConvergence.extAbs_finite,
                ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _),
                ofReal_of_nonneg (abs_nonneg _), finite_add_finite]
              have h1R : r1 ≤ ru := h1
              have h2R : ru ≤ r2 := h2
              show |ru| ≤ |r1| + |r2|
              rw [abs_le]
              exact ⟨by linarith [neg_abs_le r1, abs_nonneg r2], by linarith [le_abs_self r2, abs_nonneg r1]⟩
            · change _ ≤ _ + posInf; rw [add_posInf]; exact le_posInf _
          · exact False.elim h1
        · cases hun0 : un 0 x <;> rw [hun0] at h2
          · exact False.elim h2
          · exact False.elim h2
          · change _ ≤ _ + posInf; rw [add_posInf]; exact le_posInf _
      have hle1 := (TINT_PRO_00032_mono_homog_null μbar _ _).1 hdom
      rw [(TINT_COR_00007_add_and_linear μbar
        (TINT_PRO_00030_algebra MΛ (hvn_L1 0).1 (hvn_L1 0).1).2.2.2.1
        (TINT_PRO_00030_algebra MΛ (hun_L1 0).1 (hun_L1 0).1).2.2.2.1).1] at hle1
      obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp
        (((TINT_DEF_00028_l1Integrable_iff_abs μbar _).mp (hvn_L1 0)).2)
      obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp
        (((TINT_DEF_00028_l1Integrable_iff_abs μbar _).mp (hun_L1 0)).2)
      rw [hEq1, hEq2, finite_add_finite] at hle1
      exact lt_of_le_of_lt hle1 (finite_lt_posInf _ _)
    -- Nulo boreliano `N_0` (blindaje `DQA-01`): donde `vn 0 = -∞` o `un 0 = +∞`
    have hfin_v0 : TINT_DEF_00027_AlmostEverywhere μbar (fun x => extAbs (vn 0 x) < posInf) :=
      (TINT_PRO_00032_zero_and_finite_ae μbar
        (TINT_PRO_00030_algebra MΛ (hvn_L1 0).1 (hvn_L1 0).1).2.2.2.1).2
        (((TINT_DEF_00028_l1Integrable_iff_abs μbar _).mp (hvn_L1 0)).2)
    have hfin_u0 : TINT_DEF_00027_AlmostEverywhere μbar (fun x => extAbs (un 0 x) < posInf) :=
      (TINT_PRO_00032_zero_and_finite_ae μbar
        (TINT_PRO_00030_algebra MΛ (hun_L1 0).1 (hun_L1 0).1).2.2.2.1).2
        (((TINT_DEF_00028_l1Integrable_iff_abs μbar _).mp (hun_L1 0)).2)
    -- `∫ v dμbar = ∫ u dμbar = Î(f)` y `v = u` `μbar`-c.t.p.
    have hint_diff : ∀ n : ℕ, TINT_DEF_00028_l1Integral μbar u - TINT_DEF_00028_l1Integral μbar v <
        1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨rv, ru, hEqv, hEqu, hlt⟩ := hgap n
      have h1 : TINT_DEF_00028_l1Integral μbar (vn n) ≤ TINT_DEF_00028_l1Integral μbar v :=
        (TINT_PRO_00033_mono_and_triangle μbar (hvn_L1 n) hv_L1).1 (ae_of_all μbar fun x => le_extSup' ⟨n, rfl⟩)
      have h2 : TINT_DEF_00028_l1Integral μbar u ≤ TINT_DEF_00028_l1Integral μbar (un n) :=
        (TINT_PRO_00033_mono_and_triangle μbar hu_L1 (hun_L1 n)).1 (ae_of_all μbar fun x => extInf_le' ⟨n, rfl⟩)
      have hv_eq : TINT_DEF_00028_l1Integral μbar (vn n) = rv := by
        have h := hvn_int n; rw [hEqv] at h; exact TINT_DEF_00015_ExtReal.finite.inj h
      have hu_eq' : TINT_DEF_00028_l1Integral μbar (un n) = ru := by
        have h := hun_int n; rw [hEqu] at h; exact TINT_DEF_00015_ExtReal.finite.inj h
      linarith
    have hint_vu_eq : TINT_DEF_00028_l1Integral μbar v = TINT_DEF_00028_l1Integral μbar u := by
      have hle : TINT_DEF_00028_l1Integral μbar v ≤ TINT_DEF_00028_l1Integral μbar u :=
        (TINT_PRO_00033_mono_and_triangle μbar hv_L1 hu_L1).1 (ae_of_all μbar fun x => (hvfu x).1.trans (hvfu x).2)
      refine le_antisymm hle ?_
      by_contra hnot; push Not at hnot
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hnot)
      linarith [hint_diff n]
    -- `d := l1Add u (-v)` es no negativa `μbar`-c.t.p. con integral `0`, luego `u = v` `μbar`-c.t.p.
    let negv : X → TINT_DEF_00015_ExtReal := fun x => -v x
    have hnegv_L1 : TINT_DEF_00028_L1Integrable μbar negv := (l1_neg' μbar hv_L1).1
    let diff : X → TINT_DEF_00015_ExtReal := TINT_DEF_00028_l1Add u negv
    have hdiff_L1 := (l1_add' μbar hu_L1 hnegv_L1).1
    have hdiff_int : TINT_DEF_00028_l1Integral μbar diff = 0 := by
      rw [(l1_add' μbar hu_L1 hnegv_L1).2, (l1_neg' μbar hv_L1).2, hint_vu_eq]; ring
    have hdiff_nn_ae : TINT_DEF_00027_AlmostEverywhere μbar (fun x => TINT_DEF_00015_ExtReal.finite 0 ≤ diff x) := by
      refine ae_mono (Chapter8.RealPowersLp.ae_and hfin_v0 hfin_u0) fun x ⟨hv0x, hu0x⟩ => ?_
      have h1 : vn 0 x ≤ v x := le_extSup' ⟨0, rfl⟩
      have h2 : v x ≤ u x := (hvfu x).1.trans (hvfu x).2
      have h3 : u x ≤ un 0 x := extInf_le' ⟨0, rfl⟩
      cases hvn0 : vn 0 x <;> rw [hvn0] at hv0x h1
      · exact False.elim (lt_irrefl _ hv0x)
      · cases hun0 : un 0 x <;> rw [hun0] at hu0x h3
        · exact False.elim (lt_irrefl _ hu0x)
        · cases hvx : v x <;> rw [hvx] at h1 h2
          · exact False.elim h1
          · rename_i rv
            cases hux : u x <;> rw [hux] at h2 h3
            · exact False.elim h2
            · rename_i ru
              dsimp only [diff, negv, TINT_DEF_00028_l1Add]
              rw [hux, hvx]
              have h2R : rv ≤ ru := h2
              show 0 ≤ ru + -rv
              linarith
            · exact False.elim h3
          · exact False.elim (h2.trans h3)
        · exact False.elim (lt_irrefl _ hu0x)
      · exact False.elim (lt_irrefl _ hv0x)
    have hdiff_pos_zero : TINT_DEF_00026_nnIntegral μbar (fun x => extPosPart (diff x)) = 0 := by
      have hneg_zero : TINT_DEF_00026_nnIntegral μbar (fun x => extNegPart (diff x)) = 0 := by
        refine (TINT_PRO_00032_zero_and_finite_ae μbar
          (TINT_PRO_00030_algebra MΛ hdiff_L1.1 hdiff_L1.1).2.2.2.2.2.1).1.mpr ?_
        refine ae_mono hdiff_nn_ae fun x hge => ?_
        cases hdx : diff x with
        | negInf => rw [hdx] at hge; exact False.elim hge
        | finite rd =>
          rw [hdx] at hge; have hgeR : 0 ≤ rd := hge
          change extNegPart (diff x) = 0
          rw [hdx, extNegPart_finite, max_eq_right (by linarith), ofReal_of_nonneg le_rfl, ← zero_def]
        | posInf => change extNegPart (diff x) = 0; rw [hdx]; rfl
      have hfin_pos := hdiff_L1.2.1
      obtain ⟨rp, hrp, hEqp⟩ := (lt_posInf_iff_exists_finite _).mp hfin_pos
      unfold TINT_DEF_00028_l1Integral at hdiff_int
      rw [hEqp, hneg_zero] at hdiff_int
      have hrp0 : rp = 0 := by simpa [zero_def] using hdiff_int
      rw [hEqp]; exact ext_finite hrp0
    have hvu_ae : TINT_DEF_00027_AlmostEverywhere μbar (fun x => v x = u x) := by
      have h0ae := (TINT_PRO_00032_zero_and_finite_ae μbar
        (TINT_PRO_00030_algebra MΛ hdiff_L1.1 hdiff_L1.1).2.2.2.2.1).1.mp hdiff_pos_zero
      refine ae_mono (Chapter8.RealPowersLp.ae_and (Chapter8.RealPowersLp.ae_and hfin_v0 hfin_u0) h0ae) fun x ⟨⟨hv0x, hu0x⟩, hpx⟩ => ?_
      have h1 : vn 0 x ≤ v x := le_extSup' ⟨0, rfl⟩
      have h2 : v x ≤ u x := (hvfu x).1.trans (hvfu x).2
      have h3 : u x ≤ un 0 x := extInf_le' ⟨0, rfl⟩
      cases hvn0 : vn 0 x <;> rw [hvn0] at hv0x h1
      · exact False.elim (lt_irrefl _ hv0x)
      · cases hun0 : un 0 x <;> rw [hun0] at hu0x h3
        · exact False.elim (lt_irrefl _ hu0x)
        · cases hvx : v x <;> rw [hvx] at h1 h2
          · exact False.elim h1
          · rename_i rv
            cases hux : u x <;> rw [hux] at h2 h3
            · exact False.elim h2
            · rename_i ru
              dsimp only [diff, negv, TINT_DEF_00028_l1Add] at hpx
              rw [hux, hvx] at hpx
              change extPosPart (TINT_DEF_00015_ExtReal.finite (ru + -rv)) = 0 at hpx
              rw [extPosPart_finite] at hpx
              have h2R : rv ≤ ru := h2
              have hge0 : 0 ≤ ru + -rv := by linarith
              rw [max_eq_left hge0, ofReal_of_nonneg hge0, zero_def] at hpx
              have heqR : ru + -rv = 0 := finite.inj hpx
              congr 1; linarith
            · exact False.elim h3
          · exact False.elim (h2.trans h3)
        · exact False.elim (lt_irrefl _ hu0x)
      · exact False.elim (lt_irrefl _ hv0x)
    have hvf_ae : TINT_DEF_00027_AlmostEverywhere μbar (fun x => v x = f x) :=
      ae_mono hvu_ae fun x h => le_antisymm (hvfu x).1 (h ▸ (hvfu x).2)
    -- Por completitud de `(ℳ_Λ, μ̄)`, `f` es `ℳ_Λ`-medible
    have hf_meas : TINT_DEF_00023_ExtMeasurable MΛ f := by
      obtain ⟨N, hNm, hN0, houtside⟩ := hvf_ae
      intro a
      let A := { x : X | TINT_DEF_00015_ExtReal.finite a < f x }
      let B := { x : X | TINT_DEF_00015_ExtReal.finite a < v x }
      have hBm : B ∈ MΛ.sets := hRMK.1.1 (hv_bm a)
      have hEq : A = (B \ N) ∪ (A ∩ N) := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
        constructor
        · intro hxA
          by_cases hxN : x ∈ N
          · exact Or.inr ⟨hxA, hxN⟩
          · exact Or.inl ⟨show TINT_DEF_00015_ExtReal.finite a < v x by
              have hx' : TINT_DEF_00015_ExtReal.finite a < f x := hxA
              rwa [houtside x hxN], hxN⟩
        · rintro (⟨hxB, hxnotN⟩ | ⟨hxA, _⟩)
          · show TINT_DEF_00015_ExtReal.finite a < f x
            have hx' : TINT_DEF_00015_ExtReal.finite a < v x := hxB
            rwa [← houtside x hxnotN]
          · exact hxA
      change A ∈ MΛ.sets
      rw [hEq]
      exact MΛ.union_mem (MΛ.sdiff_mem hBm hNm) (hRMK.1.2 N (A ∩ N) hNm hN0 Set.inter_subset_right)
    have hf_L1 := (TINT_PRO_00033_ae_invariance μbar hv_L1 hf_meas (ae_mono hvf_ae fun _ h => h.symm)).1
    have hf_int_eq := (TINT_PRO_00033_ae_invariance μbar hv_L1 hf_meas (ae_mono hvf_ae fun _ h => h.symm)).2
    -- `∫ v dμbar = Î(f)` porque `rv ≤ Î(f) ≤ ru` y `rv ≤ ∫ v dμbar ≤ ru`
    have hD_eq : TINT_DEF_00028_l1Integral μbar v = TINT_DEF_00058_daniellIntegral D f := by
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
      obtain ⟨rv, ru, hEqv, hEqu, hlt⟩ := hgap n
      have h1 : rv ≤ TINT_DEF_00028_l1Integral μbar v := by
        have hv1 := (TINT_PRO_00033_mono_and_triangle μbar (hvn_L1 n) hv_L1).1 (ae_of_all μbar fun x => le_extSup' ⟨n, rfl⟩)
        have hv_eq : TINT_DEF_00028_l1Integral μbar (vn n) = rv := by
          have h := hvn_int n; rw [hEqv] at h; exact TINT_DEF_00015_ExtReal.finite.inj h
        linarith
      have h2 : TINT_DEF_00028_l1Integral μbar v ≤ ru := by
        have hu1 := (TINT_PRO_00033_mono_and_triangle μbar hv_L1 (hun_L1 n)).1 (ae_of_all μbar fun x => (hvfu x).1.trans (hfun_le n x))
        have hu_eq' : TINT_DEF_00028_l1Integral μbar (un n) = ru := by
          have h := hun_int n; rw [hEqu] at h; exact TINT_DEF_00015_ExtReal.finite.inj h
        linarith
      have h3 : rv ≤ TINT_DEF_00058_daniellIntegral D f := by
        have h := TINT_PRO_00068_upper_lower_and_null_props D
        have hl := (h.2.2.1 (hvn_le n)).2
        have hdv : TINT_DEF_00058_lowerIntegral D (vn n) = .finite rv := by
          rw [← hEqv]
          have hup : TINT_DEF_00058_upperIntegral D (fun x => -vn n x) =
              TINT_DEF_00057_upIntegral D (fun x => -vn n x) := (h.1 (hvn_d n)).1
          unfold TINT_DEF_00058_lowerIntegral TINT_DEF_00057_downIntegral
          rw [hup]
        have hdf : TINT_DEF_00058_lowerIntegral D f = .finite (TINT_DEF_00058_daniellIntegral D f) :=
          (upperIntegral_eq_daniellIntegral hfL1).2
        rw [hdv, hdf] at hl; exact hl
      have h4 : TINT_DEF_00058_daniellIntegral D f ≤ ru := by
        have h := TINT_PRO_00068_upper_lower_and_null_props D
        have hu := (h.2.2.1 (hfun_le n)).1
        have hdu : TINT_DEF_00058_upperIntegral D (un n) = .finite ru := by
          rw [← hEqu]; exact (h.1 (hun_u n)).1
        have hdf : TINT_DEF_00058_upperIntegral D f = .finite (TINT_DEF_00058_daniellIntegral D f) :=
          (upperIntegral_eq_daniellIntegral hfL1).1
        rw [hdu, hdf] at hu; exact hu
      have habs : |TINT_DEF_00028_l1Integral μbar v - TINT_DEF_00058_daniellIntegral D f| ≤ ru - rv :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    exact ⟨hf_L1, by rw [hf_int_eq, hD_eq]⟩
  -- Parte (2b): bajo `σ`-compacidad, coincidencia de `μ_Λ^DS` y `μ` sobre `σ(C_c(X))`
  have hsig_sub : (TINT_THM_00083_sigmaGenerated D.lattice).sets ⊆ (TINT_DEF_00061_borelSigmaTop T).sets := by
    refine fun E hE => hE (TINT_DEF_00061_borelSigmaTop T) ?_
    rintro _ ⟨f, hfE, t, rfl⟩
    rw [hDspec.1] at hfE
    exact isOpen_mem_borelSigmaTop T (hfE.1 _ (isRealOpen_Ioi t))
  refine ⟨hcouple, fun ⟨Kn, hKn_c, hKn_u⟩ => ?_⟩
  have he_ex : ∀ n : ℕ, ∃ e : X → ℝ, TINT_DEF_00060_CompactPrec T (Kn n) e := fun n => by
    obtain ⟨e, heK, _⟩ := TINT_LEM_00023_lch_urysohn T hLCH (hKn_c n) T.isOpen_univ (Set.subset_univ _)
    exact ⟨e, heK⟩
  let en : ℕ → X → ℝ := fun n => (he_ex n).choose
  have hen_mem : ∀ n, en n ∈ D.lattice.carrier := fun n => by
    rw [hDspec.1]; exact (he_ex n).choose_spec.1
  have hen_nn : ∀ n x, 0 ≤ en n x := fun n x => ((he_ex n).choose_spec.2.1 x).1
  have hen_cov : (⋃ n, { x : X | 0 < en n x }) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hKn_u.symm ▸ Set.mem_univ x)
    exact ⟨n, by dsimp only [en]; rw [(he_ex n).choose_spec.2.2 x hxn]; exact zero_lt_one⟩
  let μ_res : TINT_DEF_00020_Measure (TINT_THM_00083_sigmaGenerated D.lattice) :=
    { toFun := μ
      empty := μ.empty
      iUnion_disjoint := fun f hf hdisj => μ.iUnion_disjoint f (fun n => hsig_sub (hf n)) hdisj }
  have huniq := (TINT_THM_00083_uniqueness_sigma_finite D hDspec.2.2 en hen_mem hen_nn hen_cov).2 μ_res
  have hrep_res : ∀ f ∈ D.lattice.carrier, L1IntegrableR μ_res f ∧ l1IntegralR μ_res f = D.integral f := by
    intro f hfE
    have hfcc : TINT_DEF_00060_IsCc T f := by rw [hDspec.1] at hfE; exact hfE
    have hfm : TINT_DEF_00023_ExtMeasurable (TINT_THM_00083_sigmaGenerated D.lattice) (ofRealFun f) :=
      fun a => fun _ hM => hM ⟨f, hfE, a, rfl⟩
    have hnn_eq : ∀ h : X → ℝ, h ∈ D.lattice.carrier → (∀ x, 0 ≤ h x) →
        TINT_DEF_00026_nnIntegral μ_res (fun x => ofReal (h x)) =
        TINT_DEF_00026_nnIntegral μ (fun x => ofReal (h x)) := by
      intro h hhE hnn
      have hsm : TINT_DEF_00023_NNMeasurable (TINT_THM_00083_sigmaGenerated D.lattice) (fun x => ofReal (h x)) :=
        nnMeasurable_ofReal_of_extMeasurable (fun a => fun _ hM => hM ⟨h, hhE, a, rfl⟩) hnn
      have happrox := TINT_THM_00028_simple_approximation (fun x => ofReal (h x)) hsm
      let sn := TINT_THM_00028_dyadicApprox (fun x => ofReal (h x)) hsm
      have hsn_mono : ∀ k x, (sn k).toNNFun x ≤ (sn (k + 1)).toNNFun x := fun k x =>
        happrox.2.1 k x
      have hsn_lim := happrox.2.2.2.1
      let sn_B : ℕ → TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop T) := fun k =>
        { toFun := (sn k).toFun
          nonneg := (sn k).nonneg
          finite_range := (sn k).finite_range
          measurable := fun a => hsig_sub ((sn k).measurable a) }
      have hm1 := TINT_THM_00029_monotone_convergence μ_res (fun k => (sn k).toNNFun)
        (fun k => (sn k).toNNFun_measurable) hsn_mono
      have hm2 := TINT_THM_00029_monotone_convergence μ (fun k => (sn_B k).toNNFun)
        (fun k => (sn_B k).toNNFun_measurable) hsn_mono
      have hEqf : nnSeqSup (fun k => (sn k).toNNFun) = fun x => ofReal (h x) := funext hsn_lim
      have hEqfB : nnSeqSup (fun k => (sn_B k).toNNFun) = fun x => ofReal (h x) := hEqf
      conv_lhs => rw [← hEqf]
      conv_rhs => rw [← hEqfB]
      rw [hm1.2, hm2.2]
      congr 1; ext v
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩; dsimp only
        rw [TINT_PRO_00032_consistent_simple μ_res (sn k), TINT_PRO_00032_consistent_simple μ (sn_B k)]
        rfl
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩; dsimp only
        rw [TINT_PRO_00032_consistent_simple μ_res (sn k), TINT_PRO_00032_consistent_simple μ (sn_B k)]
        rfl
    have hfpE : (fun x => max (f x) 0) ∈ D.lattice.carrier := by rw [hDspec.1]; exact cc_posPart T hfcc
    have hfmE : (fun x => max (-f x) 0) ∈ D.lattice.carrier := by rw [hDspec.1]; exact cc_negPart T hfcc
    have hpos_eq : (fun x => extPosPart (ofRealFun f x)) = fun x => ofReal (max (f x) 0) :=
      funext fun x => extPosPart_finite (f x)
    have hneg_eq : (fun x => extNegPart (ofRealFun f x)) = fun x => ofReal (max (-f x) 0) :=
      funext fun x => extNegPart_finite (f x)
    have hf_μ := hRMK.2.2.1 f hfcc
    have h1 : TINT_DEF_00026_nnIntegral μ_res (fun x => extPosPart (ofRealFun f x)) < posInf := by
      rw [hpos_eq, hnn_eq _ hfpE (fun x => le_max_right _ _), ← hpos_eq]; exact hf_μ.1.2.1
    have h2 : TINT_DEF_00026_nnIntegral μ_res (fun x => extNegPart (ofRealFun f x)) < posInf := by
      rw [hneg_eq, hnn_eq _ hfmE (fun x => le_max_right _ _), ← hneg_eq]; exact hf_μ.1.2.2
    refine ⟨⟨hfm, h1, h2⟩, ?_⟩
    unfold l1IntegralR TINT_DEF_00028_l1Integral
    rw [hpos_eq, hneg_eq, hnn_eq _ hfpE (fun x => le_max_right _ _),
      hnn_eq _ hfmE (fun x => le_max_right _ _), ← hpos_eq, ← hneg_eq]
    rw [hDspec.2.1]
    exact hf_μ.2
  intro E hE
  exact ⟨hsig_sub hE, (huniq hrep_res E hE).symm⟩

/-- `TINT-PRO-00073` (Parte 3, `DC`): Identidad plena en espacios LCH segundo-numerables:
`σ(C_c(X)) = ℬ(X)`, `μ_Λ^{DS,*} = μ*`, `(ℳ_Λ^DS, μ_Λ^DS) = (ℳ_Λ, μ̄)` y `ℒ¹(Λ) = ℒ¹(μ̄)`. -/
theorem TINT_PRO_00073_secondCountable_identity {X : Type*} [Nonempty X]
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (h2nd : TINT_DEF_00060_IsSecondCountable T)
    (Λ : (X → ℝ) → ℝ) (hΛ : TINT_THM_00086_IsPositiveCcFunctional T Λ) :
    let D := TINT_PRO_00073_daniellSystemOfPosCc T hLCH Λ hΛ
    let hS := (daniellSystemOfPosCc_spec T hLCH Λ hΛ).2.2
    let MΛ := TINT_THM_00086_rmkCompleteSigma T hLCH Λ hΛ
    let μbar := TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ
    TINT_THM_00083_sigmaGenerated D.lattice = TINT_DEF_00061_borelSigmaTop T ∧
    (∀ A : Set X, TINT_PRO_00069_daniellOuterMeasure D A = TINT_THM_00086_rmkOuter T hLCH Λ hΛ A) ∧
    TINT_THM_00082_daniellSigma D hS = MΛ ∧
    (∀ E ∈ MΛ.sets, TINT_DEF_00059_daniellMeasure D E = μbar E) ∧
    (∀ f : X → TINT_DEF_00015_ExtReal,
      (f ∈ TINT_DEF_00058_DaniellL1 D ↔ TINT_DEF_00028_L1Integrable μbar f) ∧
      (f ∈ TINT_DEF_00058_DaniellL1 D →
        TINT_DEF_00058_daniellIntegral D f = TINT_DEF_00028_l1Integral μbar f)) := by
  dsimp only
  let D := TINT_PRO_00073_daniellSystemOfPosCc T hLCH Λ hΛ
  have hDspec := daniellSystemOfPosCc_spec T hLCH Λ hΛ
  let hS := hDspec.2.2
  let MΛ := TINT_THM_00086_rmkCompleteSigma T hLCH Λ hΛ
  let μbar := TINT_THM_00086_rmkCompleteMeasure T hLCH Λ hΛ
  let μ := TINT_THM_00086_rmkBorelMeasure T hLCH Λ hΛ
  have hRMK := TINT_THM_00086_rmk_positive_representation T hLCH Λ hΛ
  have hExh := TINT_THM_00085_secondCountable_exhaustion T hLCH h2nd
  have hopen_ksigma := hExh.2.2
  -- 1. `σ(C_c(X)) = ℬ(X)`
  have hsigEq : TINT_THM_00083_sigmaGenerated D.lattice = TINT_DEF_00061_borelSigmaTop T := by
    apply TINT_DEF_00017_SigmaAlgebra.ext
    ext E
    constructor
    · intro hE
      exact hE (TINT_DEF_00061_borelSigmaTop T) (by
        rintro _ ⟨f, hfE, t, rfl⟩
        rw [hDspec.1] at hfE
        exact isOpen_mem_borelSigmaTop T (hfE.1 _ (isRealOpen_Ioi t)))
    · intro hE
      refine hE (TINT_THM_00083_sigmaGenerated D.lattice) fun U hUo => ?_
      obtain ⟨Kn, hKn_c, hKn_u⟩ := hopen_ksigma U hUo
      have hg_ex : ∀ k : ℕ, ∃ g : X → ℝ,
          TINT_DEF_00060_CompactPrec T (Kn k) g ∧ TINT_DEF_00060_PrecOpen T g U := fun k =>
        TINT_LEM_00023_lch_urysohn T hLCH (hKn_c k) hUo (hKn_u ▸ Set.subset_iUnion Kn k)
      let gk : ℕ → X → ℝ := fun k => (hg_ex k).choose
      have hU_eq : U = ⋃ k : ℕ, { x : X | (0 : ℝ) < gk k x } := by
        ext x; simp only [Set.mem_iUnion, Set.mem_setOf_eq]
        constructor
        · intro hxU
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hKn_u.symm ▸ hxU)
          exact ⟨k, by dsimp only [gk]; rw [(hg_ex k).choose_spec.1.2.2 x hxk]; exact zero_lt_one⟩
        · rintro ⟨k, hpos⟩
          exact (hg_ex k).choose_spec.2.2.2 (subset_closure T _ (ne_of_gt hpos))
      rw [hU_eq]
      refine (TINT_THM_00083_sigmaGenerated D.lattice).iUnion_mem _ fun k => ?_
      exact fun _ hM => hM ⟨gk k, by rw [hDspec.1]; exact (hg_ex k).choose_spec.1.1, 0, rfl⟩
  -- 2. Coincidencia de medidas exteriores `μ_Λ^{DS,*} = μ*`
  have houterEq : ∀ A : Set X,
      TINT_PRO_00069_daniellOuterMeasure D A = TINT_THM_00086_rmkOuter T hLCH Λ hΛ A := by
    have h68 := TINT_PRO_00068_upper_lower_and_null_props D
    have h69 := TINT_PRO_00069_outer_variational_caratheodory D hS
    have hcoup := TINT_PRO_00073_daniell_rmk_coupling T hLCH Λ hΛ
    have hagree_open : ∀ U : Set X, T.IsOpen U →
        TINT_PRO_00069_daniellOuterMeasure D U = μ U := by
      intro U hUo
      have hU_sig : U ∈ (TINT_THM_00083_sigmaGenerated D.lattice).sets := by
        rw [hsigEq]; exact isOpen_mem_borelSigmaTop T hUo
      have hU_DS : U ∈ (TINT_THM_00082_daniellSigma D hS).sets :=
        TINT_THM_00083_sigma_generated_subset D hS hU_sig
      rw [← h69.1 U hU_DS]
      exact (hcoup.2 hExh.2.1 U hU_sig).2
    intro A
    refine le_antisymm ?_ ?_
    · -- `μ_Λ^{DS,*}(A) ≤ μ*(A)` por monotonía sobre abiertos `U ⊇ A`
      refine le_nnInf ?_
      rintro _ ⟨U, hUo, hAU, rfl⟩
      rw [← rmkOuter_open_eq T hLCH Λ hΛ hUo]
      change TINT_PRO_00069_daniellOuterMeasure D A ≤ μ U
      rw [← hagree_open U hUo]
      exact (TINT_PRO_00069_daniellOuterMeasure D).mono hAU
    · -- `μ*(A) ≤ μ_Λ^{DS,*}(A)`: para todo `u ∈ C_c(X)_↑` con `u ≥ 1_A` y `α ∈ (0, 1)`,
      -- `U_α = {u > α}` es abierto, contiene a `A` y `μ*(A) ≤ μ(U_α) ≤ α⁻¹ Λ_↑(u)`
      by_cases hinf : TINT_PRO_00069_daniellOuterMeasure D A = posInf
      · rw [hinf]; exact le_posInf _
      · obtain ⟨rD, hrD, hEqD⟩ := (lt_posInf_iff_exists_finite _).mp (ne_posInf_iff_lt_posInf.mp hinf)
        have hDS_ext : (TINT_PRO_00069_daniellOuterMeasure D A).toExtReal =
            TINT_DEF_00058_upperIntegral D (extIndicator A) := by
          change (extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator A))).toExtReal = _
          rw [extPosPart_eq_max, max_eq_left]
          have h0up := (TINT_PRO_00067_upCone_props D).2.1 D.lattice.zero_mem
          have hD0 : D.integral (fun _ => 0) = 0 := by
            have h := D.d1_linear D.lattice.zero_mem D.lattice.zero_mem 0 0
            simpa using h
          have h0u : TINT_DEF_00058_upperIntegral D (ofRealFun (fun _ : X => (0 : ℝ))) = .finite 0 := by
            rw [(h68.1 h0up.1).1, h0up.2, hD0]
          rw [← h0u]; exact (h68.2.2.1 (extIndicator_nonneg' A)).1
        have hforall : ∀ ε : ℝ, (hε : 0 < ε) → TINT_THM_00086_rmkOuter T hLCH Λ hΛ A ≤
            finite (rD + ε) (by linarith) := by
          intro ε hε
          have hlt : TINT_DEF_00058_upperIntegral D (extIndicator A) <
              TINT_DEF_00015_ExtReal.finite (rD + ε / 2) := by
            rw [← hDS_ext, hEqD]; show rD < rD + ε / 2; linarith
          obtain ⟨_, ⟨u, hu, hAu, rfl⟩, hult⟩ := exists_lt_of_extInf_lt'' hlt
          have hu_rmk := upCone_rmk_integral T hLCH Λ hΛ hu
          have hu_fin : TINT_DEF_00057_upIntegral D u < TINT_DEF_00015_ExtReal.posInf :=
            lt_trans hult (by trivial)
          obtain ⟨hu_L1, hu_int_eq⟩ := hu_rmk.2 hu_fin
          have hu_nn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ u x := fun x =>
            le_trans (extIndicator_nonneg' A x) (hAu x)
          -- `U_α := { u > α }` es abierto porque `u = sup f_n` con `f_n ∈ C_c(X)`
          obtain ⟨fn, hfnE, _, hfnlim⟩ := hu
          have hUα_open : ∀ α : ℝ, T.IsOpen { x : X | TINT_DEF_00015_ExtReal.finite α < u x } := by
            intro α
            have hEq : { x : X | TINT_DEF_00015_ExtReal.finite α < u x } =
                ⋃ n : ℕ, (fn n) ⁻¹' { z : ℝ | α < z } := by
              ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
              rw [hfnlim x]
              constructor
              · intro hlt'
                obtain ⟨_, ⟨n, rfl⟩, hgt⟩ := exists_lt_of_lt_extSup' hlt'
                exact ⟨n, hgt⟩
              · rintro ⟨n, hgt⟩
                exact lt_of_lt_of_le hgt (le_extSup' ⟨n, rfl⟩)
            rw [hEq]
            exact isOpen_iUnion T fun n => by
              have hcc : TINT_DEF_00060_IsCc T (fn n) := by rw [hDspec.1] at hfnE; exact hfnE n
              exact hcc.1 _ (isRealOpen_Ioi α)
          have hα_bd : ∀ α : ℝ, 0 < α → α < 1 →
              TINT_THM_00086_rmkOuter T hLCH Λ hΛ A ≤
                ofReal (α⁻¹ * (rD + ε / 2)) := by
            intro α hα0 hα1
            let Uα := { x : X | TINT_DEF_00015_ExtReal.finite α < u x }
            have hAUα : A ⊆ Uα := fun x hxA => by
              have h1 : TINT_DEF_00015_ExtReal.finite 1 ≤ u x := by
                have := hAu x; unfold extIndicator TINT_DEF_00024_indicator at this
                rwa [if_pos hxA] at this
              exact lt_of_lt_of_le (show TINT_DEF_00015_ExtReal.finite α < .finite 1 from hα1) h1
            have hle1 : TINT_THM_00086_rmkOuter T hLCH Λ hΛ A ≤ μbar Uα :=
              (TINT_THM_00086_rmkOuter T hLCH Λ hΛ).mono hAUα
            have hmarkov : ofReal α * μbar Uα ≤ TINT_DEF_00026_nnIntegral μbar (fun x => extPosPart (u x)) := by
              have hdom : ∀ x, ofReal α * TINT_DEF_00024_nnIndicator Uα x ≤ extPosPart (u x) := fun x => by
                unfold TINT_DEF_00024_nnIndicator
                split_ifs with hxU
                · rw [mul_one]
                  have hxU' : TINT_DEF_00015_ExtReal.finite α < u x := hxU
                  cases hux : u x with
                  | negInf => rw [hux] at hxU'; exact False.elim hxU'
                  | posInf => exact le_posInf _
                  | finite rx =>
                    rw [hux] at hxU'; rw [extPosPart_finite, ofReal_of_nonneg (le_of_lt hα0)]
                    have hrx : α < rx := hxU'
                    rw [max_eq_left (le_of_lt (lt_trans hα0 hrx)), ofReal_of_nonneg (le_of_lt (lt_trans hα0 hrx))]
                    exact le_of_lt hrx
                · rw [mul_zero]; exact zero_le _
              have h1 := (TINT_PRO_00032_mono_homog_null μbar _ _).1 hdom
              rwa [(TINT_PRO_00032_mono_homog_null μbar (TINT_DEF_00024_nnIndicator Uα) (fun _ => 0)).2.2.1 α (le_of_lt hα0),
                nnIntegral_nnIndicator_eq μbar (hRMK.1.1 (isOpen_mem_borelSigmaTop T (hUα_open α)))] at h1
            have hmul := mul_le_mul' (le_refl (ofReal α⁻¹)) hmarkov
            have hcancel : ofReal α⁻¹ * (ofReal α * μbar Uα) = μbar Uα := by
              rw [← mul_assoc, ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt hα0)),
                ofReal_of_nonneg (le_of_lt hα0), finite_mul_finite]
              have h1 : finite (α⁻¹ * α) (mul_nonneg (inv_nonneg.mpr (le_of_lt hα0)) (le_of_lt hα0)) = 1 :=
                ext_finite (inv_mul_cancel₀ (ne_of_gt hα0))
              rw [h1, one_mul]
            rw [hcancel] at hmul
            have hpos_le : TINT_DEF_00026_nnIntegral μbar (fun x => extPosPart (u x)) ≤
                ofReal (rD + ε / 2) := by
              have hl1 : TINT_DEF_00028_l1Integral μbar u < rD + ε / 2 := by
                rw [← hu_int_eq] at hult; exact hult
              have hneg0 : TINT_DEF_00026_nnIntegral μbar (fun x => extNegPart (u x)) = 0 := by
                refine (TINT_PRO_00032_zero_and_finite_ae μbar
                  (TINT_PRO_00030_algebra MΛ hu_L1.1 hu_L1.1).2.2.2.2.2.1).1.mpr ?_
                refine ae_of_all μbar fun x => ?_
                cases hux : u x with
                | negInf => have h := hu_nn x; rw [hux] at h; exact False.elim h
                | posInf => rfl
                | finite rx =>
                  have h := hu_nn x; rw [hux] at h
                  have hrx : 0 ≤ rx := h
                  rw [extNegPart_finite, max_eq_right (by linarith), ofReal_of_nonneg le_rfl, ← zero_def]
              obtain ⟨rp, hrp, hEqp⟩ := (lt_posInf_iff_exists_finite _).mp hu_L1.2.1
              unfold TINT_DEF_00028_l1Integral at hl1
              rw [hEqp, hneg0] at hl1
              have hrp_lt : rp < rD + ε / 2 := by simpa [zero_def] using hl1
              rw [hEqp, ofReal_of_nonneg (by linarith)]; exact le_of_lt hrp_lt
            refine hle1.trans (hmul.trans ?_)
            refine (mul_le_mul' (le_refl (ofReal α⁻¹)) hpos_le).trans ?_
            rw [ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt hα0)),
              ofReal_of_nonneg (by linarith), ofReal_of_nonneg (by positivity), finite_mul_finite]
          -- Elegimos `α ∈ (0, 1)` suficientemente cercano a `1` para que `α⁻¹ (rD + ε/2) ≤ rD + ε`
          let α : ℝ := (rD + ε / 2) / (rD + ε)
          have hα0 : 0 < α := div_pos (by linarith) (by linarith)
          have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have h1 := hα_bd α hα0 hα1
          have hEq : α⁻¹ * (rD + ε / 2) = rD + ε := by dsimp only [α]; field_simp
          rw [hEq, ofReal_of_nonneg (by linarith)] at h1
          exact h1
        rw [hEqD]
        cases hL : TINT_THM_00086_rmkOuter T hLCH Λ hΛ A with
        | posInf =>
          have h1 := hforall 1 zero_lt_one; rw [hL] at h1; exact False.elim h1
        | finite rL hrL =>
          show rL ≤ rD
          refine le_of_forall_pos_le_add fun ε hε => ?_
          have h1 := hforall ε hε; rw [hL] at h1; exact h1
  -- 3. Al coincidir las medidas exteriores, coinciden las `σ`-álgebras y medidas de Carathéodory
  have houter_obj : TINT_PRO_00069_daniellOuterMeasure D = TINT_THM_00086_rmkOuter T hLCH Λ hΛ := by
    cases h1 : TINT_PRO_00069_daniellOuterMeasure D
    cases h2 : TINT_THM_00086_rmkOuter T hLCH Λ hΛ
    congr 1; funext A
    have hA := houterEq A; rw [h1, h2] at hA; exact hA
  have h69 := TINT_PRO_00069_outer_variational_caratheodory D hS
  have hSigmaEq : TINT_THM_00082_daniellSigma D hS = MΛ := by
    rw [← h69.2.1, houter_obj]; rfl
  have hMeasEq : ∀ E ∈ MΛ.sets, TINT_DEF_00059_daniellMeasure D E = μbar E := by
    intro E hE
    have hEDS : E ∈ (TINT_THM_00082_daniellSigma D hS).sets := hSigmaEq.symm ▸ hE
    rw [h69.1 E hEDS, houterEq E]; rfl
  -- 4. Igualdad `ℒ¹(Λ) = ℒ¹(μ̄)` con igualdad de integrales
  have hL1_eq : ∀ f : X → TINT_DEF_00015_ExtReal,
      (f ∈ TINT_DEF_00058_DaniellL1 D ↔ TINT_DEF_00028_L1Integrable μbar f) ∧
      (f ∈ TINT_DEF_00058_DaniellL1 D →
        TINT_DEF_00058_daniellIntegral D f = TINT_DEF_00028_l1Integral μbar f) := by
    have hrepDS := TINT_THM_00082_l1_representation D hS
    have hcouple := (TINT_PRO_00073_daniell_rmk_coupling T hLCH Λ hΛ).1
    intro f
    refine ⟨⟨fun hf => (hcouple f hf).1, fun hf => ?_⟩, fun hf => (hcouple f hf).2.symm⟩
    rw [(hrepDS f).1]
    -- Transportamos `L1Integrable μbar f` a `L1Integrable (daniellMeasureObj D hS) f`
    have hsame_nn : ∀ g : X → TINT_DEF_00015_NNExtReal,
        TINT_DEF_00026_nnIntegral (TINT_THM_00082_daniellMeasureObj D hS) g =
        TINT_DEF_00026_nnIntegral μbar g := by
      intro g
      unfold TINT_DEF_00026_nnIntegral
      congr 1; ext v
      constructor
      · rintro ⟨s, hsle, rfl⟩
        let s' : TINT_DEF_00024_SimpleNNFun MΛ :=
          { toFun := s.toFun
            nonneg := s.nonneg
            finite_range := s.finite_range
            measurable := fun a => hSigmaEq ▸ s.measurable a }
        refine ⟨s', hsle, ?_⟩
        unfold TINT_DEF_00025_simpleIntegral
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        exact hMeasEq (s.fiber c) (hSigmaEq ▸ s.fiber_measurable c)
      · rintro ⟨s, hsle, rfl⟩
        let s' : TINT_DEF_00024_SimpleNNFun (TINT_THM_00082_daniellSigma D hS) :=
          { toFun := s.toFun
            nonneg := s.nonneg
            finite_range := s.finite_range
            measurable := fun a => hSigmaEq.symm ▸ s.measurable a }
        refine ⟨s', hsle, ?_⟩
        unfold TINT_DEF_00025_simpleIntegral
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        exact (hMeasEq (s.fiber c) (s.fiber_measurable c)).symm
    exact ⟨fun a => hSigmaEq.symm ▸ hf.1 a, by rw [hsame_nn]; exact hf.2.1,
      by rw [hsame_nn]; exact hf.2.2⟩
  exact ⟨hsigEq, houterEq, hSigmaEq, hMeasEq, hL1_eq⟩

/-! ### `TINT-THM-00087` (§16.5.1, `DC`): Densidad de `C_c(X)` en `L^p(X, ℬ(X), μ)` -/

/-- Auxiliar (sin `AC` pleno): densidad de funciones simples integrables en `ℒ^p(μ)` (`1 ≤ p < ∞`),
demostrada directamente desde la aproximación diádica `TINT-THM-00028` y convergencia dominada. -/
private lemma simple_dense_in_Lp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp : 1 ≤ p)
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00034_InLp μ (.fin p hp) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (E : Fin m → Set X),
      (∀ j, E j ∈ M.sets ∧ μ (E j) < posInf) ∧
      TINT_DEF_00034_lpNorm μ (.fin p hp)
        (TINT_THM_00042_lpAdd f (fun x => ofRealFun (fun y => -(∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) y)) x)) <
        ofReal ε := by
  classical
  have hp0 : 0 < p := by linarith
  have hrf := TINT_PRO_00037_finite_ae_and_realRep μ hf
  let fr := TINT_PRO_00037_realRep f
  have hfr_m : TINT_DEF_00023_RealMeasurable M fr := hrf.2.1
  have hfr_Lp : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun fr) := ⟨hfr_m, by rw [hrf.2.2.2]; exact hf.2⟩
  -- Descomponemos `fr = fr⁺ - fr⁻` y aproximamos cada parte no negativa por funciones simples `s_n ↑`
  have happrox_nn : ∀ (h : X → ℝ), TINT_DEF_00023_RealMeasurable M h → (∀ x, 0 ≤ h x) →
      TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun h) → ∀ η : ℝ, 0 < η →
      ∃ s : TINT_DEF_00024_SimpleNNFun M,
        (∀ c ∈ s.canonicalValues, c ≠ 0 → μ (s.fiber c) < posInf) ∧
        TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun x => h x - s.toFun x)) < ofReal η := by
    intro h hm hnn hLp η hη
    have hnn_m : TINT_DEF_00023_NNMeasurable M (fun x => ofReal (h x)) :=
      nnMeasurable_ofReal_of_extMeasurable hm hnn
    have happrox := TINT_THM_00028_simple_approximation (fun x => ofReal (h x)) hnn_m
    let sn := TINT_THM_00028_dyadicApprox (fun x => ofReal (h x)) hnn_m
    have hsn_mono : ∀ k x, (sn k).toNNFun x ≤ (sn (k + 1)).toNNFun x := fun k x =>
      happrox.2.1 k x
    have hsn_lim := happrox.2.2.2.1
    have hsn_le_h : ∀ n x, (sn n).toFun x ≤ h x := fun n x => by
      have h1 : (sn n).toNNFun x ≤ ofReal (h x) := by rw [← hsn_lim x]; exact le_nnSup ⟨n, rfl⟩
      dsimp only [TINT_DEF_00024_SimpleNNFun.toNNFun] at h1
      rw [ofReal_of_nonneg (hnn x)] at h1
      exact h1
    have hhp_fin : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (ofReal (h x)) p hp0) < posInf := by
      have hnorm := hLp.2
      dsimp only [TINT_DEF_00034_lpNorm] at hnorm
      have hEq : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun h x)) p hp0) =
          fun x => TINT_DEF_00034_nnPow (ofReal (h x)) p hp0 := by
        funext x; dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite, abs_of_nonneg (hnn x)]
      rw [hEq] at hnorm
      cases hI : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (ofReal (h x)) p hp0) with
      | posInf => rw [hI] at hnorm; exact False.elim (lt_irrefl _ hnorm)
      | finite r hr => exact finite_lt_posInf r hr
    -- Dominada real para `d_n(x) := (h(x) - sn n x)^p → 0` dominada por `h(x)^p`
    let dn : ℕ → X → ℝ := fun n x => TINT_LEM_00011_rpow (h x - (sn n).toFun x) p
    let dom : X → TINT_DEF_00015_NNExtReal := fun x => TINT_DEF_00034_nnPow (ofReal (h x)) p hp0
    have hdn_m : ∀ n, TINT_DEF_00023_RealMeasurable M (dn n) := fun n => by
      have hsub_m : TINT_DEF_00023_NNMeasurable M (fun x => ofReal (h x - (sn n).toFun x)) :=
        nnMeasurable_ofReal_of_extMeasurable (realMeasurable_sub hm (sn n).measurable)
          (fun x => sub_nonneg.mpr (hsn_le_h n x))
      have hpow_m := nnMeasurable_nnPow hsub_m hp0
      intro a
      have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < ofRealFun (dn n) x } =
          { x : X | TINT_DEF_00015_ExtReal.finite a <
            (TINT_DEF_00034_nnPow (ofReal (h x - (sn n).toFun x)) p hp0).toExtReal } := by
        ext x; simp only [Set.mem_setOf_eq, ofRealFun, dn, TINT_DEF_00034_nnPow]
        rw [ofReal_of_nonneg (sub_nonneg.mpr (hsn_le_h n x))]; rfl
      exact hEq.symm ▸ hpow_m a
    have hdom_m : TINT_DEF_00023_NNMeasurable M dom := nnMeasurable_nnPow hnn_m hp0
    have hdn_dom : ∀ n, TINT_DEF_00027_AlmostEverywhere μ (fun x => ofReal |dn n x| ≤ dom x) := fun n =>
      ae_of_all μ fun x => by
        dsimp only [dn, dom, TINT_DEF_00034_nnPow]
        rw [ofReal_of_nonneg (hnn x), abs_of_nonneg (rpow_nonneg' _ p), ofReal_of_nonneg (rpow_nonneg' _ p)]
        exact rpow_mono' (sub_nonneg.mpr (hsn_le_h n x)) (sub_le_self (h x) ((sn n).nonneg x)) hp0
    have hdn_lim : TINT_DEF_00027_AlmostEverywhere μ
        (fun x => Tendsto (fun n => dn n x) atTop (nhds 0)) := by
      refine ae_of_all μ fun x => ?_
      have hlim_x : Tendsto (fun n => (sn n).toFun x) atTop (nhds (h x)) := by
        rw [Metric.tendsto_atTop]
        intro γ hγ
        by_cases hhx0 : h x < γ
        · refine ⟨0, fun n _ => ?_⟩
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsn_le_h n x))]
          have := (sn n).nonneg x; linarith
        · push Not at hhx0
          have hlt : finite (h x - γ) (by linarith) < TINT_PRO_00023_nnSup (Set.range fun n => (sn n).toNNFun x) := by
            rw [hsn_lim x, ofReal_of_nonneg (hnn x)]; show h x - γ < h x; linarith
          obtain ⟨_, ⟨N, rfl⟩, hgt⟩ := exists_lt_of_lt_nnSup hlt
          refine ⟨N, fun n hn => ?_⟩
          have hmono : (sn N).toFun x ≤ (sn n).toFun x :=
            monotone_nat_of_le_succ (fun k => hsn_mono k x) hn
          have hNgt : h x - γ < (sn N).toFun x := hgt
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsn_le_h n x))]; linarith
      have hsub_lim : Tendsto (fun n => h x - (sn n).toFun x) atTop (nhds 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := h x)).sub hlim_x
      have hcont := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.1 p hp0 0 Set.self_mem_Ici).tendsto
      rw [rpow_zero' p] at hcont
      have hcomp := hcont.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_lim
          (Filter.Eventually.of_forall fun n => sub_nonneg.mpr (hsn_le_h n x)))
      exact hcomp
    have hdct := TINT_THM_00031_dominated_convergence_real μ dn (fun _ => 0) dom hdn_m
      (realMeasurable_const' M 0) hdom_m hhp_fin hdn_lim hdn_dom
    have hηp_pos : 0 < TINT_LEM_00011_rpow η p := by
      rw [← rpow_zero' p]; exact rpow_strictMono' le_rfl hη hp0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdct.2.2.1 (TINT_LEM_00011_rpow η p) hηp_pos
    have hNlt : (TINT_DEF_00026_nnIntegral μ (fun x => ofReal |dn N x - 0|)).toReal < TINT_LEM_00011_rpow η p := by
      have hd := hN N le_rfl
      rw [Real.dist_eq, sub_zero] at hd
      exact lt_of_le_of_lt (le_abs_self _) hd
    refine ⟨sn N, ?_, ?_⟩
    · intro c hc hc0
      have hcn_pos : 0 < c := lt_of_le_of_ne ((sn N).mem_canonicalValues_nonneg hc) (Ne.symm hc0)
      have hcp_pos : 0 < TINT_LEM_00011_rpow c p := by
        rw [← rpow_zero' p]; exact rpow_strictMono' le_rfl hcn_pos hp0
      have hdom_c : ∀ x, ofReal (TINT_LEM_00011_rpow c p) * TINT_DEF_00024_nnIndicator ((sn N).fiber c) x ≤ dom x := by
        intro x; unfold TINT_DEF_00024_nnIndicator
        split_ifs with hx
        · rw [mul_one]; dsimp only [dom, TINT_DEF_00034_nnPow]
          rw [ofReal_of_nonneg (hnn x), ofReal_of_nonneg (le_of_lt hcp_pos)]
          have hle : c ≤ h x := by rw [← hx]; exact hsn_le_h N x
          exact rpow_mono' (le_of_lt hcn_pos) hle hp0
        · rw [mul_zero]; exact zero_le _
      have h1 := (TINT_PRO_00032_mono_homog_null μ _ _).1 hdom_c
      rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator ((sn N).fiber c)) (fun _ => 0)).2.2.1 _ (le_of_lt hcp_pos),
        nnIntegral_nnIndicator_eq μ ((sn N).fiber_measurable c)] at h1
      by_contra hinf
      have hEqInf : μ ((sn N).fiber c) = posInf := le_antisymm (le_posInf _) (not_lt.mp hinf)
      rw [hEqInf, ofReal_of_nonneg (le_of_lt hcp_pos), finite_mul_posInf, if_neg (ne_of_gt hcp_pos)] at h1
      exact not_lt_of_ge h1 hhp_fin
    · -- `‖h - sn N‖_p < η`
      dsimp only [TINT_DEF_00034_lpNorm]
      have hEq_int : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => h y - (sn N).toFun y) x)) p hp0) =
          fun x => ofReal |dn N x - 0| := by
        funext x; dsimp only [ofRealFun, dn, TINT_DEF_00034_nnPow]
        rw [Chapter6.DominatedConvergence.extAbs_finite, abs_of_nonneg (sub_nonneg.mpr (hsn_le_h N x)),
          ofReal_of_nonneg (sub_nonneg.mpr (hsn_le_h N x)), sub_zero, abs_of_nonneg (rpow_nonneg' _ p),
          ofReal_of_nonneg (rpow_nonneg' _ p)]
      rw [hEq_int]
      have hfin_N : TINT_DEF_00026_nnIntegral μ (fun x => ofReal |dn N x - 0|) < posInf := by
        have hL1 := (TINT_DEF_00028_l1Integrable_iff_abs μ _).mp (hdct.1 N)
        have hEq2 : (fun x => ofReal |dn N x - 0|) = fun x => extAbs (ofRealFun (dn N) x) := by
          funext x; dsimp only [ofRealFun]; rw [sub_zero, Chapter6.DominatedConvergence.extAbs_finite]
        rw [hEq2]; exact hL1.2
      obtain ⟨rN, hrN, hEqN⟩ := (lt_posInf_iff_exists_finite _).mp hfin_N
      have hrN_lt : rN < TINT_LEM_00011_rpow η p := by
        rw [hEqN] at hNlt; exact hNlt
      rw [hEqN, ofReal_of_nonneg (le_of_lt hη)]
      change TINT_LEM_00011_rpow rN (1 / p) < η
      have hinv : TINT_LEM_00011_rpow (TINT_LEM_00011_rpow η p) (1 / p) = η := by
        rw [rpow_rpow' (le_of_lt hη) hp0 (by positivity), mul_one_div_cancel (ne_of_gt hp0),
          rpow_one_right' (le_of_lt hη)]
      rw [← hinv]
      exact rpow_strictMono' hrN hrN_lt (by positivity)
  -- Aplicamos `happrox_nn` a `fr⁺` y `fr⁻` con tolerancia `ε / 2`
  let frp : X → ℝ := fun x => max (fr x) 0
  let frm : X → ℝ := fun x => max (-fr x) 0
  have hfrp_m : TINT_DEF_00023_RealMeasurable M frp := realMeasurable_max' hfr_m (realMeasurable_const' M 0)
  have hfrm_m : TINT_DEF_00023_RealMeasurable M frm :=
    realMeasurable_max' (by simpa using realMeasurable_smul hfr_m (-1)) (realMeasurable_const' M 0)
  have hfrp_Lp : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun frp) := by
    refine ⟨hfrp_m, lt_of_le_of_lt ?_ hfr_Lp.2⟩
    dsimp only [TINT_DEF_00034_lpNorm]
    refine nnPow_mono (by positivity) ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => ?_)
    refine nnPow_mono hp0 ?_
    dsimp only [ofRealFun, frp]
    rw [Chapter6.DominatedConvergence.extAbs_finite, Chapter6.DominatedConvergence.extAbs_finite,
      ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _)]
    show |max (fr x) 0| ≤ |fr x|
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hfrm_Lp : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun frm) := by
    refine ⟨hfrm_m, lt_of_le_of_lt ?_ hfr_Lp.2⟩
    dsimp only [TINT_DEF_00034_lpNorm]
    refine nnPow_mono (by positivity) ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => ?_)
    refine nnPow_mono hp0 ?_
    dsimp only [ofRealFun, frm]
    rw [Chapter6.DominatedConvergence.extAbs_finite, Chapter6.DominatedConvergence.extAbs_finite,
      ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _)]
    show |max (-fr x) 0| ≤ |fr x|
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  obtain ⟨sp, hsp_fin, hsp_lt⟩ := happrox_nn frp hfrp_m (fun x => le_max_right _ _) hfrp_Lp (ε / 2) (half_pos hε)
  obtain ⟨sm, hsm_fin, hsm_lt⟩ := happrox_nn frm hfrm_m (fun x => le_max_right _ _) hfrm_Lp (ε / 2) (half_pos hε)
  -- Combinamos los términos no nulos de `sp` y `-sm`
  let vp := sp.canonicalValues.filter (fun c => c ≠ 0)
  let vm := sm.canonicalValues.filter (fun c => c ≠ 0)
  let ep := vp.equivFin
  let em := vm.equivFin
  let m := vp.card + vm.card
  let c : Fin m → ℝ := fun j =>
    if h : j.val < vp.card then (ep.symm ⟨j.val, h⟩).1
    else - (em.symm ⟨j.val - vp.card, by omega⟩).1
  let E : Fin m → Set X := fun j =>
    if h : j.val < vp.card then sp.fiber (ep.symm ⟨j.val, h⟩).1
    else sm.fiber (em.symm ⟨j.val - vp.card, by omega⟩).1
  have hE_spec : ∀ j : Fin m, E j ∈ M.sets ∧ μ (E j) < posInf := fun j => by
    dsimp only [E]
    split_ifs with h
    · have hmem := Finset.mem_filter.mp (ep.symm ⟨j.val, h⟩).2
      exact ⟨sp.fiber_measurable _, hsp_fin _ hmem.1 hmem.2⟩
    · have hmem := Finset.mem_filter.mp (em.symm ⟨j.val - vp.card, by omega⟩).2
      exact ⟨sm.fiber_measurable _, hsm_fin _ hmem.1 hmem.2⟩
  have hsum_eq : ∀ x, (∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x) = sp.toFun x - sm.toFun x := by
    intro x
    have hsplit_sum : (∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x) =
        (∑ i : Fin vp.card, (ep.symm i).1 * TINT_DEF_00024_indicator (sp.fiber (ep.symm i).1) x) +
        (∑ k : Fin vm.card, -(em.symm k).1 * TINT_DEF_00024_indicator (sm.fiber (em.symm k).1) x) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [c, E, Fin.castAdd, Fin.castLE]; simp only [dif_pos i.isLt]
      · refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [c, E, Fin.natAdd]
        have hnot : ¬ (vp.card + k.val < vp.card) := by omega
        have hfin : (⟨vp.card + k.val - vp.card, by omega⟩ : Fin vm.card) = k :=
          Fin.ext (by dsimp; omega)
        simp only [dif_neg hnot, hfin]
    rw [hsplit_sum]
    have hsp_eq : (∑ i : Fin vp.card, (ep.symm i).1 * TINT_DEF_00024_indicator (sp.fiber (ep.symm i).1) x) =
        sp.toFun x := by
      have h1 : (∑ i : Fin vp.card, (ep.symm i).1 * TINT_DEF_00024_indicator (sp.fiber (ep.symm i).1) x) =
          ∑ r ∈ vp, r * TINT_DEF_00024_indicator (sp.fiber r) x := by
        rw [← Finset.sum_coe_sort vp (fun r => r * TINT_DEF_00024_indicator (sp.fiber r) x)]
        exact Fintype.sum_equiv ep.symm _ _ (fun _ => rfl)
      rw [h1]
      by_cases hx0 : sp.toFun x = 0
      · rw [hx0]; refine Finset.sum_eq_zero fun r hr => ?_
        have hr0 := (Finset.mem_filter.mp hr).2
        unfold TINT_DEF_00024_indicator TINT_DEF_00024_SimpleNNFun.fiber
        rw [if_neg (by simp [hx0, Ne.symm hr0]), mul_zero]
      · have hmem : sp.toFun x ∈ vp := Finset.mem_filter.mpr ⟨sp.finite_range.mem_toFinset.mpr ⟨x, rfl⟩, hx0⟩
        rw [Finset.sum_eq_single (sp.toFun x)]
        · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_SimpleNNFun.fiber]
        · intro r _ hrne
          unfold TINT_DEF_00024_indicator TINT_DEF_00024_SimpleNNFun.fiber
          simp only [Set.mem_setOf_eq]
          rw [if_neg (show ¬(sp.toFun x = r) from Ne.symm hrne), mul_zero]
        · intro hnot; exact False.elim (hnot hmem)
    have hsm_eq : (∑ k : Fin vm.card, -(em.symm k).1 * TINT_DEF_00024_indicator (sm.fiber (em.symm k).1) x) =
        -sm.toFun x := by
      have h1 : (∑ k : Fin vm.card, -(em.symm k).1 * TINT_DEF_00024_indicator (sm.fiber (em.symm k).1) x) =
          ∑ r ∈ vm, -r * TINT_DEF_00024_indicator (sm.fiber r) x := by
        rw [← Finset.sum_coe_sort vm (fun r => -r * TINT_DEF_00024_indicator (sm.fiber r) x)]
        exact Fintype.sum_equiv em.symm _ _ (fun _ => rfl)
      rw [h1]
      by_cases hx0 : sm.toFun x = 0
      · rw [hx0, neg_zero]; refine Finset.sum_eq_zero fun r hr => ?_
        have hr0 := (Finset.mem_filter.mp hr).2
        unfold TINT_DEF_00024_indicator TINT_DEF_00024_SimpleNNFun.fiber
        rw [if_neg (by simp [hx0, Ne.symm hr0]), mul_zero]
      · have hmem : sm.toFun x ∈ vm := Finset.mem_filter.mpr ⟨sm.finite_range.mem_toFinset.mpr ⟨x, rfl⟩, hx0⟩
        rw [Finset.sum_eq_single (sm.toFun x)]
        · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_SimpleNNFun.fiber]
        · intro r _ hrne
          unfold TINT_DEF_00024_indicator TINT_DEF_00024_SimpleNNFun.fiber
          simp only [Set.mem_setOf_eq]
          rw [if_neg (show ¬(sm.toFun x = r) from Ne.symm hrne), mul_zero]
        · intro hnot; exact False.elim (hnot hmem)
    rw [hsp_eq, hsm_eq]; ring
  refine ⟨m, c, E, hE_spec, ?_⟩
  -- Por Minkowski: `‖f - (sp - sm)‖_p = ‖(frp - sp) + (-(frm - sm))‖_p ≤ ‖frp - sp‖_p + ‖frm - sm‖_p < ε`
  have h1Lp : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun (fun x => frp x - sp.toFun x)) :=
    ⟨realMeasurable_sub hfrp_m sp.measurable, lt_trans hsp_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _)⟩
  have h2Lp : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun (fun x => -(frm x - sm.toFun x))) := by
    refine ⟨?_, ?_⟩
    · have hEqm : (fun x => -(frm x - sm.toFun x)) = fun x => (-1 : ℝ) * (frm x - sm.toFun x) := funext fun _ => by ring
      rw [hEqm]; exact realMeasurable_smul (realMeasurable_sub hfrm_m sm.measurable) (-1)
    · have hEq_n : TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun x => -(frm x - sm.toFun x))) =
          TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun x => frm x - sm.toFun x)) := by
        dsimp only [TINT_DEF_00034_lpNorm]
        congr 1; congr 1; funext x; dsimp only [ofRealFun]
        rw [Chapter6.DominatedConvergence.extAbs_finite, Chapter6.DominatedConvergence.extAbs_finite, abs_neg]
      rw [hEq_n]; exact lt_trans hsm_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _)
  have hmink := (TINT_THM_00042_minkowski μ (.fin p hp) h1Lp h2Lp).2
  have hEq_add : TINT_THM_00042_lpAdd f (fun x => ofRealFun (fun y => -(∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) y)) x) =
      TINT_THM_00042_lpAdd (ofRealFun (fun x => frp x - sp.toFun x)) (ofRealFun (fun x => -(frm x - sm.toFun x))) := by
    funext x
    change TINT_DEF_00015_ExtReal.finite (fr x + -(∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x)) =
      TINT_DEF_00015_ExtReal.finite ((frp x - sp.toFun x) + -(frm x - sm.toFun x))
    rw [hsum_eq x]
    have hfr_split : fr x = frp x - frm x := by
      dsimp only [fr, frp, frm]
      rcases le_total 0 (TINT_PRO_00037_realRep f x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    congr 1; linarith
  rw [hEq_add]
  have h2eq : TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun x => -(frm x - sm.toFun x))) =
      TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun x => frm x - sm.toFun x)) := by
    dsimp only [TINT_DEF_00034_lpNorm]
    congr 1; congr 1; funext x; dsimp only [ofRealFun]
    rw [Chapter6.DominatedConvergence.extAbs_finite, Chapter6.DominatedConvergence.extAbs_finite, abs_neg]
  rw [h2eq] at hmink
  obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp h1Lp.2
  obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hsm_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
  have hr1_lt : r1 < ε / 2 := by rw [hEq1, ofReal_of_nonneg (by linarith)] at hsp_lt; exact hsp_lt
  have hr2_lt : r2 < ε / 2 := by rw [hEq2, ofReal_of_nonneg (by linarith)] at hsm_lt; exact hsm_lt
  refine lt_of_le_of_lt hmink ?_
  rw [hEq1, hEq2, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
  show r1 + r2 < ε; linarith

/-- `TINT-THM-00087` (`DC`, §16.5.1): Para toda medida de Radon positiva `μ` sobre `(X, ℬ(X))`
y `1 ≤ p < ∞`, se cumple `C_c(X) ⊆ ℒ^p(μ)` y `C_c(X)` es denso en `ℒ^p(μ)`. -/
theorem TINT_THM_00087_cc_dense_Lp {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    {p : ℝ} (hp : 1 ≤ p) :
    (∀ g : X → ℝ, TINT_DEF_00060_IsCc T g → TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun g)) ∧
    (∀ f : X → TINT_DEF_00015_ExtReal, TINT_DEF_00034_InLp μ (.fin p hp) f →
      ∀ ε : ℝ, 0 < ε →
        ∃ g : X → ℝ, TINT_DEF_00060_IsCc T g ∧
          TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun g) ∧
          TINT_DEF_00034_lpNorm μ (.fin p hp)
            (TINT_THM_00042_lpAdd f (ofRealFun (fun x => -g x))) < ofReal ε) := by
  have hp0 : 0 < p := by linarith
  have hcc_in_Lp : ∀ g : X → ℝ, TINT_DEF_00060_IsCc T g →
      TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun g) := by
    intro g hg
    have hg_meas : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00061_borelSigmaTop T) (ofRealFun g) :=
      fun a => isOpen_mem_borelSigmaTop T (hg.1 _ (isRealOpen_Ioi a))
    refine ⟨hg_meas, ?_⟩
    dsimp only [TINT_DEF_00034_lpNorm]
    let K := TINT_DEF_00060_supp T g
    have hK_mem := isCompact_mem_borelSigmaTop T hLCH.1 hg.2
    have hnnInt_fin : TINT_DEF_00026_nnIntegral μ
        (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) p hp0) < posInf := by
      by_cases hKne : K.Nonempty
      · obtain ⟨_, ⟨xm, _, hxm⟩⟩ :=
          (TINT_PRO_00070_compact_closed_and_extrema T).2.2 hg.2 hKne (isContinuousReal_abs T hg.1)
        let M := |g xm|
        have hMp : 0 ≤ TINT_LEM_00011_rpow M p := rpow_nonneg' M p
        have hdom : ∀ x, TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) p hp0 ≤
            ofReal (TINT_LEM_00011_rpow M p) * TINT_DEF_00024_nnIndicator K x := fun x => by
          dsimp only [ofRealFun, TINT_DEF_00034_nnPow]
          rw [Chapter6.DominatedConvergence.extAbs_finite, ofReal_of_nonneg (abs_nonneg _)]
          unfold TINT_DEF_00024_nnIndicator
          split_ifs with hxK
          · rw [mul_one, ofReal_of_nonneg hMp]
            exact rpow_mono' (abs_nonneg _) (hxm x hxK) hp0
          · have hgx0 : g x = 0 := by by_contra hne; exact hxK (subset_closure T _ hne)
            have habs0 : |g x| = 0 := by rw [hgx0, abs_zero]
            rw [mul_zero]; show TINT_LEM_00011_rpow |g x| p ≤ 0; rw [habs0, rpow_zero' p]
        have hle := (TINT_PRO_00032_mono_homog_null μ _ _).1 hdom
        rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator K) (fun _ => 0)).2.2.1 _ hMp, nnIntegral_nnIndicator_eq μ hK_mem] at hle
        obtain ⟨rK, hrK, hEqK⟩ := (lt_posInf_iff_exists_finite (μ K)).mp (hR.1 K hg.2)
        rw [hEqK, ofReal_of_nonneg hMp, finite_mul_finite] at hle
        exact lt_of_le_of_lt hle (finite_lt_posInf _ _)
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        have hg0 : ∀ x, g x = 0 := fun x => by
          by_contra hne; have : x ∈ K := subset_closure T _ hne; rw [hKne] at this; exact this
        have hEq0 : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) p hp0) =
            fun _ => ofReal 0 * (0 : TINT_DEF_00015_NNExtReal) := by
          funext x; dsimp only [ofRealFun, TINT_DEF_00034_nnPow]
          rw [hg0 x, Chapter6.DominatedConvergence.extAbs_finite, abs_zero, ofReal_of_nonneg le_rfl,
            ← zero_def, zero_mul]
          exact ext_finite (rpow_zero' p)
        rw [hEq0, (TINT_PRO_00032_mono_homog_null μ (fun _ => 0) (fun _ => 0)).2.2.1 0 le_rfl,
          ofReal_of_nonneg le_rfl, ← zero_def, zero_mul, zero_def]
        exact finite_lt_posInf 0 le_rfl
    obtain ⟨rI, hrI, hEqI⟩ := (lt_posInf_iff_exists_finite _).mp hnnInt_fin
    rw [hEqI]; exact finite_lt_posInf _ _
  refine ⟨hcc_in_Lp, fun f hf ε hε => ?_⟩
  obtain ⟨m, c, E, hE, hs_lt⟩ := simple_dense_in_Lp μ hp hf (half_pos hε)
  let C : ℝ := (∑ j : Fin m, |c j|) + 1
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ j : Fin m, |c j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  let δ : ℝ := TINT_LEM_00011_rpow (ε / (2 * C)) p
  have hδpos : 0 < δ := by
    dsimp only [δ]; rw [← rpow_zero' p]; exact rpow_strictMono' le_rfl (by positivity) hp0
  -- Para cada `j : Fin m`, sándwich `K_j ⊆ E_j ⊆ U_j` con `μ(U_j \ K_j) < δ` y `h_j ∈ C_c(X)` con `K_j ≺ h_j ≺ U_j`
  have hex_h : ∀ j : Fin m, ∃ h : X → ℝ, TINT_DEF_00060_IsCc T h ∧
      TINT_DEF_00034_lpNorm μ (.fin p hp)
        (ofRealFun (fun x => TINT_DEF_00024_indicator (E j) x - h x)) ≤ ofReal (ε / (2 * C)) := by
    intro j
    obtain ⟨K, U, hKc, hUo, hKE, hEU, hUK_lt⟩ :=
      ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH μ hR).1
        (E j) (hE j).1 (hE j).2).2 δ hδpos
    obtain ⟨h, hhK, hhU⟩ := TINT_LEM_00023_lch_urysohn T hLCH hKc hUo (hKE.trans hEU)
    refine ⟨h, hhK.1, ?_⟩
    -- `|1_{E j} - h| ≤ 1_{U \ K}` en todo `X`
    have hdiff_le : ∀ x, |TINT_DEF_00024_indicator (E j) x - h x| ≤ TINT_DEF_00024_indicator (U \ K) x := by
      intro x
      unfold TINT_DEF_00024_indicator
      by_cases hxK : x ∈ K
      · have hxE : x ∈ E j := hKE hxK
        have hxnot : x ∉ U \ K := fun h' => h'.2 hxK
        rw [if_pos hxE, if_neg hxnot, hhK.2.2 x hxK, sub_self, abs_zero]
      · by_cases hxU : x ∈ U
        · have hxUK : x ∈ U \ K := ⟨hxU, hxK⟩
          rw [if_pos hxUK]
          by_cases hxE : x ∈ E j
          · rw [if_pos hxE, abs_le]; exact ⟨by linarith [(hhK.2.1 x).2], by linarith [(hhK.2.1 x).1]⟩
          · rw [if_neg hxE, zero_sub, abs_neg, abs_of_nonneg (hhK.2.1 x).1]; exact (hhK.2.1 x).2
        · have hxnotE : x ∉ E j := fun h' => hxU (hEU h')
          have hxnotUK : x ∉ U \ K := fun h' => hxU h'.1
          have hhx0 : h x = 0 := by by_contra hne; exact hxU (hhU.2.2 (subset_closure T _ hne))
          rw [if_neg hxnotE, if_neg hxnotUK, hhx0, sub_self, abs_zero]
    dsimp only [TINT_DEF_00034_lpNorm]
    have hpow_le : ∀ x, TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_DEF_00024_indicator (E j) y - h y) x)) p hp0 ≤
        TINT_DEF_00024_nnIndicator (U \ K) x := fun x => by
      dsimp only [ofRealFun, TINT_DEF_00034_nnPow]
      rw [Chapter6.DominatedConvergence.extAbs_finite, ofReal_of_nonneg (abs_nonneg _)]
      have h1 := hdiff_le x
      unfold TINT_DEF_00024_nnIndicator
      by_cases hxUK : x ∈ U \ K
      · rw [if_pos hxUK]
        have h1' : |TINT_DEF_00024_indicator (E j) x - h x| ≤ 1 := by
          unfold TINT_DEF_00024_indicator at h1; rwa [if_pos hxUK] at h1
        change TINT_LEM_00011_rpow |TINT_DEF_00024_indicator (E j) x - h x| p ≤ 1
        have := rpow_mono' (abs_nonneg _) h1' hp0
        rwa [rpow_one_left' hp0] at this
      · rw [if_neg hxUK]
        have h1' : |TINT_DEF_00024_indicator (E j) x - h x| ≤ 0 := by
          unfold TINT_DEF_00024_indicator at h1; rwa [if_neg hxUK] at h1
        have h0 : |TINT_DEF_00024_indicator (E j) x - h x| = 0 := le_antisymm h1' (abs_nonneg _)
        show TINT_LEM_00011_rpow |TINT_DEF_00024_indicator (E j) x - h x| p ≤ 0
        rw [h0, rpow_zero' p]
    have hint_le : TINT_DEF_00026_nnIntegral μ
        (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_DEF_00024_indicator (E j) y - h y) x)) p hp0) ≤
        ofReal δ := by
      have h1 := (TINT_PRO_00032_mono_homog_null μ _ _).1 hpow_le
      rw [nnIntegral_nnIndicator_eq μ
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUo)
          (isCompact_mem_borelSigmaTop T hLCH.1 hKc))] at h1
      exact h1.trans (le_of_lt hUK_lt)
    refine (nnPow_mono (by positivity) hint_le).trans ?_
    rw [ofReal_of_nonneg (le_of_lt hδpos), ofReal_of_nonneg (by positivity)]
    change TINT_LEM_00011_rpow δ (1 / p) ≤ ε / (2 * C)
    dsimp only [δ]
    rw [rpow_rpow' (by positivity) hp0 (by positivity),
      mul_one_div_cancel (ne_of_gt hp0), rpow_one_right' (by positivity)]
  let hj : Fin m → X → ℝ := fun j => (hex_h j).choose
  let g : X → ℝ := fun x => ∑ j : Fin m, c j * hj j x
  have hgcc : TINT_DEF_00060_IsCc T g :=
    cc_finset_sum T Finset.univ (fun j x => c j * hj j x) fun j _ => cc_smul T (hex_h j).choose_spec.1 (c j)
  refine ⟨g, hgcc, hcc_in_Lp g hgcc, ?_⟩
  -- Desigualdad de Minkowski sobre la suma finita `s - g = ∑ c_j (1_{E_j} - h_j)`
  have hs_sub_g_le : TINT_DEF_00034_lpNorm μ (.fin p hp)
      (ofRealFun (fun x => (∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x) - g x)) ≤
      ofReal ((∑ j : Fin m, |c j|) * (ε / (2 * C))) := by
    have hfin_mink : ∀ s : Finset (Fin m),
        TINT_DEF_00034_InLp μ (.fin p hp)
          (ofRealFun (fun x => ∑ j ∈ s, c j * (TINT_DEF_00024_indicator (E j) x - hj j x))) ∧
        TINT_DEF_00034_lpNorm μ (.fin p hp)
          (ofRealFun (fun x => ∑ j ∈ s, c j * (TINT_DEF_00024_indicator (E j) x - hj j x))) ≤
          ofReal ((∑ j ∈ s, |c j|) * (ε / (2 * C))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (fun _ : X => (0 : ℝ))) = 0 := by
          dsimp only [TINT_DEF_00034_lpNorm]
          have hEq0 : (fun x : X => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun _ : X => (0 : ℝ)) x)) p hp0) =
              fun _ => ofReal 0 * (0 : TINT_DEF_00015_NNExtReal) := by
            funext _; dsimp only [ofRealFun, TINT_DEF_00034_nnPow]
            rw [Chapter6.DominatedConvergence.extAbs_finite, abs_zero, ofReal_of_nonneg le_rfl,
              ← zero_def, zero_mul]
            exact ext_finite (rpow_zero' p)
          rw [hEq0, (TINT_PRO_00032_mono_homog_null μ (fun _ => 0) (fun _ => 0)).2.2.1 0 le_rfl,
            ofReal_of_nonneg le_rfl, ← zero_def, zero_mul, zero_def]
          exact ext_finite (rpow_zero' (1 / p))
        have hEqE : (fun x : X => ∑ j ∈ (∅ : Finset (Fin m)), c j * (TINT_DEF_00024_indicator (E j) x - hj j x)) =
            fun _ => 0 := funext fun _ => by simp
        rw [hEqE]
        refine ⟨⟨realMeasurable_const' _ 0, by rw [h0, zero_def]; exact finite_lt_posInf 0 le_rfl⟩, ?_⟩
        simp [h0]
      | @insert a s ha ih =>
        have hbase_m : TINT_DEF_00023_RealMeasurable (TINT_DEF_00061_borelSigmaTop T)
            (fun x => TINT_DEF_00024_indicator (E a) x - hj a x) :=
          realMeasurable_sub (realMeasurable_indicator (hE a).1)
            (fun t => isOpen_mem_borelSigmaTop T ((hex_h a).choose_spec.1.1 _ (isRealOpen_Ioi t)))
        have hhom := (TINT_PRO_00037_homog_ae_zero μ (.fin p hp)).2.1 (c a)
          (ofRealFun (fun x => TINT_DEF_00024_indicator (E a) x - hj a x)) hbase_m
        have hEq_sc : (fun x => TINT_CNV_00002_mulMeasure (.finite (c a))
            (ofRealFun (fun y => TINT_DEF_00024_indicator (E a) y - hj a y) x)) =
            ofRealFun (fun x => c a * (TINT_DEF_00024_indicator (E a) x - hj a x)) := rfl
        rw [hEq_sc] at hhom
        have hterm_Lp : TINT_DEF_00034_InLp μ (.fin p hp)
            (ofRealFun (fun x => c a * (TINT_DEF_00024_indicator (E a) x - hj a x))) := by
          refine ⟨realMeasurable_smul hbase_m (c a), ?_⟩
          rw [hhom]
          have hbd := mul_le_mul' (le_refl (ofReal |c a|)) (hex_h a).choose_spec.2
          have hmul_eq : ofReal |c a| * ofReal (ε / (2 * C)) =
              finite (|c a| * (ε / (2 * C))) (mul_nonneg (abs_nonneg _) (by positivity)) := by
            rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (by positivity), finite_mul_finite]
          exact lt_of_le_of_lt (hbd.trans_eq hmul_eq) (finite_lt_posInf _ _)
        have hmink := TINT_THM_00042_minkowski μ (.fin p hp) hterm_Lp ih.1
        have hEq_ins : TINT_THM_00042_lpAdd
            (ofRealFun (fun x => c a * (TINT_DEF_00024_indicator (E a) x - hj a x)))
            (ofRealFun (fun x => ∑ j ∈ s, c j * (TINT_DEF_00024_indicator (E j) x - hj j x))) =
            ofRealFun (fun x => ∑ j ∈ insert a s, c j * (TINT_DEF_00024_indicator (E j) x - hj j x)) := by
          funext x; dsimp only [TINT_THM_00042_lpAdd, ofRealFun, TINT_PRO_00037_realRep, extToReal]
          congr 1; rw [Finset.sum_insert ha]
        rw [hEq_ins] at hmink
        refine ⟨hmink.1, hmink.2.trans ?_⟩
        rw [hhom]
        have h1 : ofReal |c a| * TINT_DEF_00034_lpNorm μ (.fin p hp)
            (ofRealFun (fun x => TINT_DEF_00024_indicator (E a) x - hj a x)) ≤
            ofReal (|c a| * (ε / (2 * C))) := by
          have hbd := mul_le_mul' (le_refl (ofReal |c a|)) (hex_h a).choose_spec.2
          have hmul_eq : ofReal |c a| * ofReal (ε / (2 * C)) = ofReal (|c a| * (ε / (2 * C))) := by
            rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (by positivity),
              ofReal_of_nonneg (by positivity), finite_mul_finite]
          exact hbd.trans_eq hmul_eq
        have h2 := add_le_add' h1 ih.2
        have hsum_add : ofReal (|c a| * (ε / (2 * C))) + ofReal ((∑ j ∈ s, |c j|) * (ε / (2 * C))) =
            ofReal ((∑ j ∈ insert a s, |c j|) * (ε / (2 * C))) := by
          rw [ofReal_of_nonneg (by positivity),
            ofReal_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)),
            ofReal_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)),
            finite_add_finite]
          apply ext_finite; rw [Finset.sum_insert ha]; ring
        exact h2.trans_eq hsum_add
    have hEq_all : (fun x => (∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x) - g x) =
        fun x => ∑ j ∈ (Finset.univ : Finset (Fin m)), c j * (TINT_DEF_00024_indicator (E j) x - hj j x) := by
      funext x; dsimp only [g]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hEq_all]; exact (hfin_mink Finset.univ).2
  -- Combinamos `f - s` y `s - g` por Minkowski
  have h1Lp : TINT_DEF_00034_InLp μ (.fin p hp)
      (TINT_THM_00042_lpAdd f (fun x => ofRealFun (fun y => -(∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) y)) x)) := by
    have hrf := TINT_PRO_00037_finite_ae_and_realRep μ hf
    have hs_m : TINT_DEF_00023_RealMeasurable (TINT_DEF_00061_borelSigmaTop T)
        (fun x => -(∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x)) := by
      have h1 : ∀ s : Finset (Fin m), TINT_DEF_00023_RealMeasurable (TINT_DEF_00061_borelSigmaTop T)
          (fun x => ∑ j ∈ s, c j * TINT_DEF_00024_indicator (E j) x) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using realMeasurable_const' _ 0
        | @insert a s ha ih =>
          have hEq : (fun x => ∑ j ∈ insert a s, c j * TINT_DEF_00024_indicator (E j) x) =
              fun x => c a * TINT_DEF_00024_indicator (E a) x + ∑ j ∈ s, c j * TINT_DEF_00024_indicator (E j) x := by
            funext x; rw [Finset.sum_insert ha]
          rw [hEq]
          exact realMeasurable_add (realMeasurable_smul (realMeasurable_indicator (hE a).1) (c a)) ih
      simpa using realMeasurable_smul (h1 Finset.univ) (-1)
    refine ⟨realMeasurable_add hrf.2.1 hs_m, lt_trans hs_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _)⟩
  have h2Lp : TINT_DEF_00034_InLp μ (.fin p hp)
      (ofRealFun (fun x => (∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x) - g x)) := by
    have hs_m : TINT_DEF_00023_RealMeasurable (TINT_DEF_00061_borelSigmaTop T)
        (fun x => ∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x) := by
      have h1 : ∀ s : Finset (Fin m), TINT_DEF_00023_RealMeasurable (TINT_DEF_00061_borelSigmaTop T)
          (fun x => ∑ j ∈ s, c j * TINT_DEF_00024_indicator (E j) x) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using realMeasurable_const' _ 0
        | @insert a s ha ih =>
          have hEq : (fun x => ∑ j ∈ insert a s, c j * TINT_DEF_00024_indicator (E j) x) =
              fun x => c a * TINT_DEF_00024_indicator (E a) x + ∑ j ∈ s, c j * TINT_DEF_00024_indicator (E j) x := by
            funext x; rw [Finset.sum_insert ha]
          rw [hEq]
          exact realMeasurable_add (realMeasurable_smul (realMeasurable_indicator (hE a).1) (c a)) ih
      exact h1 Finset.univ
    refine ⟨realMeasurable_sub hs_m (fun t => isOpen_mem_borelSigmaTop T (hgcc.1 _ (isRealOpen_Ioi t))),
      lt_of_le_of_lt hs_sub_g_le (by
        rw [ofReal_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))]
        exact finite_lt_posInf _ _)⟩
  have hmink := (TINT_THM_00042_minkowski μ (.fin p hp) h1Lp h2Lp).2
  have hEq_tot : TINT_THM_00042_lpAdd
      (TINT_THM_00042_lpAdd f (fun x => ofRealFun (fun y => -(∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) y)) x))
      (ofRealFun (fun x => (∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x) - g x)) =
      TINT_THM_00042_lpAdd f (ofRealFun (fun x => -g x)) := by
    funext x; dsimp only [TINT_THM_00042_lpAdd, ofRealFun, TINT_PRO_00037_realRep, extToReal]; congr 1; ring
  rw [hEq_tot] at hmink
  obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp h1Lp.2
  have hr1_lt : r1 < ε / 2 := by rw [hEq1, ofReal_of_nonneg (by linarith)] at hs_lt; exact hs_lt
  have hsum_le_C : (∑ j : Fin m, |c j|) * (ε / (2 * C)) < ε / 2 := by
    have hlt1 : (∑ j : Fin m, |c j|) < C := by dsimp only [C]; linarith
    have h1 := mul_lt_mul_of_pos_right hlt1 (by positivity : 0 < ε / (2 * C))
    have h2 : C * (ε / (2 * C)) = ε / 2 := by field_simp
    linarith
  refine lt_of_le_of_lt hmink ?_
  have h3 : TINT_DEF_00034_lpNorm μ (.fin p hp)
      (TINT_THM_00042_lpAdd f (fun x => ofRealFun (fun y => -(∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) y)) x)) +
      TINT_DEF_00034_lpNorm μ (.fin p hp)
        (ofRealFun (fun x => (∑ j : Fin m, c j * TINT_DEF_00024_indicator (E j) x) - g x)) ≤
      finite r1 hr1 + ofReal ((∑ j : Fin m, |c j|) * (ε / (2 * C))) :=
    add_le_add' (by rw [hEq1]) hs_sub_g_le
  refine lt_of_le_of_lt h3 ?_
  rw [ofReal_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)),
    finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
  show r1 + (∑ j : Fin m, |c j|) * (ε / (2 * C)) < ε; linarith

/-! ### `TINT-THM-00088` (§16.5.2, `DC`): Teorema de Lusin en espacios LCH -/

/-- Continuidad de `f : X → ℝ` restringida al subespacio `K ⊆ X` con la topología relativa. -/
def TINT_THM_00088_IsContinuousOnSubspace {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (K : Set X) (f : X → ℝ) : Prop :=
  ∀ W : Set ℝ, IsRealOpen W → ∃ U : Set X, T.IsOpen U ∧ K ∩ f ⁻¹' W = K ∩ U

private lemma isContinuousReal_of_uniform_limit {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (s : ℕ → X → ℝ) (f : X → ℝ)
    (hcont : ∀ n, TINT_DEF_00060_IsContinuousReal T (s n))
    (hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, |s n x - f x| < ε) :
    TINT_DEF_00060_IsContinuousReal T f := by
  rw [isContinuousReal_iff_nhds]
  intro x₀ ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 3) (by linarith)
  obtain ⟨U, hUo, hx₀U, hUball⟩ := (isContinuousReal_iff_nhds T (s N)).mp (hcont N) x₀ (ε / 3) (by linarith)
  refine ⟨U, hUo, hx₀U, fun x hxU => ?_⟩
  have h1 := hN N le_rfl x
  have h2 := hUball x hxU
  have h3 := hN N le_rfl x₀
  have htri : |f x - f x₀| ≤ |f x - s N x| + |s N x - s N x₀| + |s N x₀ - f x₀| := by
    have h1' := abs_add_le (f x - s N x) (s N x - s N x₀)
    have h2' := abs_add_le ((f x - s N x) + (s N x - s N x₀)) (s N x₀ - f x₀)
    have hEq : (f x - s N x) + (s N x - s N x₀) + (s N x₀ - f x₀) = f x - f x₀ := by ring
    rw [hEq] at h2'; linarith
  rw [abs_sub_comm (f x) (s N x)] at htri
  linarith

private lemma isContinuousOnSubspace_of_uniform_limit {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {K : Set X} (s : ℕ → X → ℝ) (f : X → ℝ)
    (hcont : ∀ n, TINT_DEF_00060_IsContinuousReal T (s n))
    (hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, |s n x - f x| < ε) :
    TINT_THM_00088_IsContinuousOnSubspace T K f := by
  intro W hWo
  -- Para cada `x₀ ∈ K ∩ f⁻¹(W)`, hallamos abierto `U_{x₀}` con `x₀ ∈ U_{x₀}` y `K ∩ U_{x₀} ⊆ f⁻¹(W)`
  have hex : ∀ x₀ : X, x₀ ∈ K ∩ f ⁻¹' W →
      ∃ U : Set X, T.IsOpen U ∧ x₀ ∈ U ∧ K ∩ U ⊆ f ⁻¹' W := by
    intro x₀ ⟨hx₀K, hx₀W⟩
    obtain ⟨r, hr, hb⟩ := hWo (f x₀) hx₀W
    obtain ⟨N, hN⟩ := hunif (r / 3) (by linarith)
    obtain ⟨U, hUo, hx₀U, hUball⟩ := (isContinuousReal_iff_nhds T (s N)).mp (hcont N) x₀ (r / 3) (by linarith)
    refine ⟨U, hUo, hx₀U, fun x ⟨hxK, hxU⟩ => hb (f x) ?_⟩
    have h1 := hN N le_rfl x hxK
    have h2 := hUball x hxU
    have h3 := hN N le_rfl x₀ hx₀K
    have htri : |f x - f x₀| ≤ |f x - s N x| + |s N x - s N x₀| + |s N x₀ - f x₀| := by
      have h1' := abs_add_le (f x - s N x) (s N x - s N x₀)
      have h2' := abs_add_le ((f x - s N x) + (s N x - s N x₀)) (s N x₀ - f x₀)
      have hEq : (f x - s N x) + (s N x - s N x₀) + (s N x₀ - f x₀) = f x - f x₀ := by ring
      rw [hEq] at h2'; linarith
    rw [abs_sub_comm (f x) (s N x)] at htri
    linarith
  let 𝒰 : Set (Set X) := { U : Set X | T.IsOpen U ∧ K ∩ U ⊆ f ⁻¹' W }
  refine ⟨⋃₀ 𝒰, T.isOpen_sUnion 𝒰 (fun U hU => hU.1), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨U, hUo, hxU, hKU⟩ := hex x hx
    exact ⟨hx.1, U, ⟨hUo, hKU⟩, hxU⟩
  · rintro ⟨hxK, U, ⟨_, hKU⟩, hxU⟩
    exact ⟨hxK, hKU ⟨hxK, hxU⟩⟩

/-- Auxiliar (sin `AC` pleno): Teorema de Egorov local en un conjunto medible de medida finita. -/
private lemma egorov_on_finite_set {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {K₀ : Set X} (hK₀m : K₀ ∈ M.sets) (hK₀fin : μ K₀ < posInf)
    (h : ℕ → X → ℝ) (f : X → ℝ)
    (hhm : ∀ n, TINT_DEF_00023_RealMeasurable M (h n))
    (hfm : TINT_DEF_00023_RealMeasurable M f)
    (hae : TINT_DEF_00027_AlmostEverywhere μ (fun x => x ∈ K₀ → Tendsto (fun n => h n x) atTop (nhds (f x))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set X, F ∈ M.sets ∧ F ⊆ K₀ ∧ μ (K₀ \ F) < ofReal ε ∧
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ F, |h n x - f x| < δ := by
  obtain ⟨N₀, hN₀m, hN₀zero, houtside⟩ := hae
  let E : ℕ → ℕ → Set X := fun k m =>
    ⋃ n : ℕ, if m ≤ n then { x ∈ K₀ \ N₀ | 1 / ((k : ℝ) + 1) ≤ |h n x - f x| } else ∅
  have hE_mem : ∀ k m, E k m ∈ M.sets := fun k m => by
    refine M.iUnion_mem _ fun n => ?_
    split_ifs
    · have habs_m : TINT_DEF_00023_RealMeasurable M (fun x => |h n x - f x|) :=
        realMeasurable_abs' (realMeasurable_sub (hhm n) hfm)
      have hge_m : { x : X | 1 / ((k : ℝ) + 1) ≤ |h n x - f x| } ∈ M.sets := by
        have hEq : { x : X | 1 / ((k : ℝ) + 1) ≤ |h n x - f x| } =
            ⋂ j : ℕ, { x : X | 1 / ((k : ℝ) + 1) - 1 / ((j : ℝ) + 1) < |h n x - f x| } := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter]
          constructor
          · intro hle j; linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
          · intro hall
            by_contra hlt; push Not at hlt
            obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            linarith [hall j]
        rw [hEq]
        exact M.iInter_mem _ fun j => habs_m _
      exact M.inter_mem (M.sdiff_mem hK₀m hN₀m) hge_m
    · exact M.empty_mem
  have hE_anti : ∀ k, Antitone (E k) := fun k a b hab x hx => by
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    split_ifs at hxn with hbn
    · refine Set.mem_iUnion.mpr ⟨n, ?_⟩; rw [if_pos (le_trans hab hbn)]; exact hxn
    · exact False.elim hxn
  have hE_inter : ∀ k, (⋂ m, E k m) = ∅ := fun k => by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    obtain ⟨n₀, hxn₀⟩ := Set.mem_iUnion.mp (hall 0)
    rw [if_pos (Nat.zero_le n₀)] at hxn₀
    have hxK₀ := hxn₀.1.1
    have hxnotN := hxn₀.1.2
    have hlim := houtside x hxnotN hxK₀
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hall M₀)
    split_ifs at hxn with hMn
    · have hd := hM₀ n hMn; rw [Real.dist_eq] at hd; linarith [hxn.2]
    · exact False.elim hxn
  have hex_m : ∀ k : ℕ, ∃ m : ℕ, μ (E k m) < ofReal (ε * (1 / 2 : ℝ) ^ (k + 2)) := fun k => by
    have h0fin : μ (E k 0) < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ (hE_mem k 0) hK₀m fun x hx => by
        obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx; rw [if_pos (Nat.zero_le n)] at hxn; exact hxn.1.1).2.1 hK₀fin
    have hcont := TINT_PRO_00026_continuity_from_above μ (E k) (hE_mem k) (hE_anti k) h0fin
    rw [hE_inter k, μ.empty] at hcont
    have hlt : TINT_PRO_00023_nnInf (Set.range fun m => μ (E k m)) < ofReal (ε * (1 / 2 : ℝ) ^ (k + 2)) := by
      rw [← hcont, ofReal_of_nonneg (by positivity), zero_def]
      show (0 : ℝ) < ε * (1 / 2 : ℝ) ^ (k + 2); positivity
    obtain ⟨_, ⟨m, rfl⟩, hmlt⟩ := exists_lt_of_nnInf_lt hlt
    exact ⟨m, hmlt⟩
  let mk : ℕ → ℕ := fun k => (hex_m k).choose
  let B : Set X := N₀ ∪ ⋃ k, E k (mk k)
  have hBm : B ∈ M.sets := M.union_mem hN₀m (M.iUnion_mem _ fun k => hE_mem k (mk k))
  let F : Set X := K₀ \ B
  have hFm : F ∈ M.sets := M.sdiff_mem hK₀m hBm
  have hFK₀ : F ⊆ K₀ := Set.sdiff_subset
  have hK₀F_sub : K₀ \ F ⊆ B := fun x ⟨hxK₀, hxnotF⟩ => by
    by_contra hxnotB; exact hxnotF ⟨hxK₀, hxnotB⟩
  have hB_le : μ B ≤ ofReal (ε / 2) := by
    have h1 := RadonMeasures.measure_union_le μ hN₀m (M.iUnion_mem _ fun k => hE_mem k (mk k))
    rw [hN₀zero, zero_add] at h1
    have h2 := TINT_PRO_00026_countable_subadditivity μ (fun k => E k (mk k)) (fun k => hE_mem k (mk k))
    have h3 : TINT_DEF_00016_extSeries (fun k => μ (E k (mk k))) ≤
        TINT_DEF_00016_extSeries (fun k => ofReal (ε / 2 * (1 / 2 : ℝ) ^ (k + 1))) :=
      TINT_THM_00022_mono fun k => by
        have hlt := (hex_m k).choose_spec
        have hEq : ε / 2 * (1 / 2 : ℝ) ^ (k + 1) = ε * (1 / 2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring
        rw [hEq]; exact le_of_lt hlt
    rw [extSeries_half_pow (half_pos hε)] at h3
    exact h1.trans (h2.trans h3)
  have hK₀F_lt : μ (K₀ \ F) < ofReal ε := by
    have h1 := (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hK₀m hFm) hBm hK₀F_sub).2.1
    refine lt_of_le_of_lt (h1.trans hB_le) ?_
    rw [ofReal_of_nonneg (by linarith), ofReal_of_nonneg (le_of_lt hε)]
    show ε / 2 < ε; linarith
  refine ⟨F, hFm, hFK₀, hK₀F_lt, fun δ hδ => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨mk k, fun n hn x hxF => ?_⟩
  have hxK₀ : x ∈ K₀ := hxF.1
  have hxnotN₀ : x ∉ N₀ := fun h' => hxF.2 (Or.inl h')
  have hxnotE : x ∉ E k (mk k) := fun h' => hxF.2 (Or.inr (Set.mem_iUnion.mpr ⟨k, h'⟩))
  by_contra hge; push Not at hge
  apply hxnotE
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  rw [if_pos hn]
  exact ⟨⟨hxK₀, hxnotN₀⟩, le_trans (le_of_lt hk) hge⟩

/-- `TINT-THM-00088` (`DC`, §16.5.2): Teorema de Lusin en espacios localmente compactos de
Hausdorff para medidas de Radon positivas, con extensión global `g ∈ C_c(X)` (vía serie
telescópica truncada) que preserva cualquier cota uniforme `|f| ≤ M`. -/
theorem TINT_THM_00088_lusin_lch {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    {E : Set X} (hE : E ∈ (TINT_DEF_00061_borelSigmaTop T).sets) (hEfin : μ E < posInf)
    {f : X → ℝ} (hfm : TINT_DEF_00023_RealMeasurable (TINT_DEF_00061_borelSigmaTop T) f)
    (hzero : ∀ x, x ∉ E → f x = 0) :
    -- Parte A: versión acotada preservando la cota `M`
    (∀ M : ℝ, 0 ≤ M → (∀ x, |f x| ≤ M) → ∀ ε : ℝ, 0 < ε →
      ∃ K : Set X, ∃ g : X → ℝ,
        TINT_DEF_00060_IsCompact T K ∧ K ⊆ E ∧ μ (E \ K) < ofReal ε ∧
        TINT_THM_00088_IsContinuousOnSubspace T K f ∧
        TINT_DEF_00060_IsCc T g ∧ (∀ x ∈ K, g x = f x) ∧ (∀ x, |g x| ≤ M) ∧
        μ { x : X | f x ≠ g x } < ofReal ε) ∧
    -- Parte B: versión general (no acotada)
    (∀ ε : ℝ, 0 < ε →
      ∃ K : Set X, ∃ g : X → ℝ,
        TINT_DEF_00060_IsCompact T K ∧ K ⊆ E ∧ μ (E \ K) < ofReal ε ∧
        TINT_THM_00088_IsContinuousOnSubspace T K f ∧
        TINT_DEF_00060_IsCc T g ∧ (∀ x ∈ K, g x = f x) ∧
        μ { x : X | f x ≠ g x } < ofReal ε) := by
  -- Paso 1: versión acotada (generalizada sobre `E, f, M`)
  have hbounded : ∀ (E' : Set X) (hE' : E' ∈ (TINT_DEF_00061_borelSigmaTop T).sets)
      (hE'fin : μ E' < posInf) (f' : X → ℝ)
      (hf'm : TINT_DEF_00023_RealMeasurable (TINT_DEF_00061_borelSigmaTop T) f')
      (hf'zero : ∀ x, x ∉ E' → f' x = 0)
      (M : ℝ) (hM : 0 ≤ M) (hf'M : ∀ x, |f' x| ≤ M) (ε : ℝ) (hε : 0 < ε),
      ∃ K : Set X, ∃ g : X → ℝ,
        TINT_DEF_00060_IsCompact T K ∧ K ⊆ E' ∧ μ (E' \ K) < ofReal ε ∧
        TINT_THM_00088_IsContinuousOnSubspace T K f' ∧
        TINT_DEF_00060_IsCc T g ∧ (∀ x ∈ K, g x = f' x) ∧ (∀ x, |g x| ≤ M) ∧
        μ { x : X | f' x ≠ g x } < ofReal ε := by
    intro E' hE' hE'fin f' hf'm hf'zero M hM hf'M ε hε
    by_cases hM0 : M = 0
    · have hf0 : ∀ x, f' x = 0 := fun x => abs_nonpos_iff.mp (hM0 ▸ hf'M x)
      obtain ⟨K, _, hKc, _, hKE', _, hUK'⟩ :=
        ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH μ hR).1 E' hE' hE'fin).2 ε hε
      have hEK_lt : μ (E' \ K) < ofReal ε :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hE' (isCompact_mem_borelSigmaTop T hLCH.1 hKc))
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T ‹_›)
            (isCompact_mem_borelSigmaTop T hLCH.1 hKc))
          (Set.sdiff_subset_sdiff_left ‹_›)).2.1 hUK'
      refine ⟨K, fun _ => 0, hKc, hKE', hEK_lt, ?_, cc_zero T, fun x _ => (hf0 x).symm,
        fun _ => by simpa using hM, ?_⟩
      · intro W hWo
        by_cases h0W : (0 : ℝ) ∈ W
        · refine ⟨Set.univ, T.isOpen_univ, ?_⟩; ext x; simp [hf0 x, h0W]
        · refine ⟨∅, T.isOpen_empty, ?_⟩; ext x; simp [hf0 x, h0W]
      · have hEq : { x : X | f' x ≠ (0 : ℝ) } = ∅ := by ext x; simp [hf0 x]
        rw [hEq, μ.empty, ofReal_of_nonneg (le_of_lt hε), zero_def]; exact hε
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      -- 1. Sándwich `K₀ ⊆ E' ⊆ U` con `μ(U \ K₀) < ε/4`, abierto precompacto `V` y `ψ` con `K₀ ≺ ψ ≺ V`
      obtain ⟨K₀, U, hK₀c, hUo, hK₀E', hE'U, hUK₀_lt⟩ :=
        ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH μ hR).1 E' hE' hE'fin).2
          (ε / 4) (by linarith)
      obtain ⟨V, ⟨hVo, hclVc⟩, hK₀V, hclVU⟩ :=
        TINT_PRO_00070_precompact_between T hLCH hK₀c hUo (hK₀E'.trans hE'U)
      obtain ⟨ψ, hψK₀, hψV⟩ := TINT_LEM_00023_lch_urysohn T hLCH hK₀c hVo hK₀V
      -- 2. `f' ∈ ℒ¹(μ)` y aproximación `h_n ∈ C_c(X)` con `‖h_n - f'‖₁ < 2^{-(n+1)}`
      have hf'_L1 : TINT_DEF_00034_InLp μ (.fin 1 le_rfl) (ofRealFun f') := by
        refine ⟨hf'm, ?_⟩
        dsimp only [TINT_DEF_00034_lpNorm]
        have hdom : ∀ x, TINT_DEF_00034_nnPow (extAbs (ofRealFun f' x)) 1 zero_lt_one ≤
            ofReal M * TINT_DEF_00024_nnIndicator E' x := fun x => by
          dsimp only [ofRealFun, TINT_DEF_00034_nnPow]
          rw [Chapter6.DominatedConvergence.extAbs_finite, ofReal_of_nonneg (abs_nonneg _)]
          unfold TINT_DEF_00024_nnIndicator
          split_ifs with hxE'
          · rw [mul_one, ofReal_of_nonneg hM]
            change TINT_LEM_00011_rpow |f' x| 1 ≤ M
            rw [rpow_one_right' (abs_nonneg _)]; exact hf'M x
          · rw [mul_zero]
            change TINT_LEM_00011_rpow |f' x| 1 ≤ 0
            rw [hf'zero x hxE', abs_zero, rpow_zero' 1]
        have hle := (TINT_PRO_00032_mono_homog_null μ _ _).1 hdom
        rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator E') (fun _ => 0)).2.2.1 M hM,
          nnIntegral_nnIndicator_eq μ hE'] at hle
        obtain ⟨rE', hrE', hEqE'⟩ := (lt_posInf_iff_exists_finite (μ E')).mp hE'fin
        rw [hEqE', ofReal_of_nonneg hM, finite_mul_finite] at hle
        obtain ⟨rI, hrI, hEqI⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hle (finite_lt_posInf _ _))
        rw [hEqI]; exact finite_lt_posInf _ _
      have hex_h : ∀ n : ℕ, ∃ h : X → ℝ, TINT_DEF_00060_IsCc T h ∧
          TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) (TINT_THM_00042_lpAdd (ofRealFun f') (ofRealFun (fun x => -h x))) <
            ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n => by
        obtain ⟨h, hcc, _, hlt⟩ := (TINT_THM_00087_cc_dense_Lp T hLCH μ hR le_rfl).2 (ofRealFun f') hf'_L1
          ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
        exact ⟨h, hcc, hlt⟩
      let hn : ℕ → X → ℝ := fun n => (hex_h n).choose
      let htilde : ℕ → X → ℝ := fun n x => max (-M) (min M (ψ x * hn n x))
      have htilde_cc : ∀ n, TINT_DEF_00060_IsCc T (htilde n) := fun n => by
        have hcont : TINT_DEF_00060_IsContinuousReal T (htilde n) :=
          isContinuousReal_max T (isContinuousReal_const T (-M))
            (isContinuousReal_min T (isContinuousReal_const T M)
              (isContinuousReal_mul T hψK₀.1.1 (hex_h n).choose_spec.1.1))
        refine ⟨hcont, ?_⟩
        have hsub : TINT_DEF_00060_supp T (htilde n) ⊆ TINT_DEF_00060_closure T V := by
          refine closure_minimal T (fun x hx => ?_) (isClosed_closure T V)
          have hψne : ψ x ≠ 0 := by
            intro h0; apply hx; dsimp only [htilde]; rw [h0, zero_mul, min_eq_right hM, max_eq_right (by linarith)]
          exact subset_closure T V (hψV.2.2 (subset_closure T _ hψne))
        exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hclVc (isClosed_closure T _) hsub
      have htilde_supp : ∀ n, TINT_DEF_00060_supp T (htilde n) ⊆ TINT_DEF_00060_closure T V := fun n => by
        refine closure_minimal T (fun x hx => ?_) (isClosed_closure T V)
        have hψne : ψ x ≠ 0 := by
          intro h0; apply hx; dsimp only [htilde]; rw [h0, zero_mul, min_eq_right hM, max_eq_right (by linarith)]
        exact subset_closure T V (hψV.2.2 (subset_closure T _ hψne))
      -- En `K₀`, `|htilde n x - f' x| ≤ |hn n x - f' x|`, luego `∑ ∫_{K₀} |htilde n - f'| dμ < 1 < +∞`
      have hK₀_dom : ∀ n x, x ∈ K₀ → |htilde n x - f' x| ≤ |hn n x - f' x| := fun n x hxK₀ => by
        dsimp only [htilde]; rw [hψK₀.2.2 x hxK₀, one_mul]
        have hfbd := abs_le.mp (hf'M x)
        by_cases h1 : hn n x ≤ -M
        · rw [min_eq_right (by linarith), max_eq_left h1,
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · push Not at h1
          by_cases h2 : M ≤ hn n x
          · rw [min_eq_left h2, max_eq_right (by linarith),
              abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · push Not at h2
            rw [min_eq_right (le_of_lt h2), max_eq_right (le_of_lt h1)]
      -- Convergencia `htilde n → f'` `μ`-c.t.p. en `K₀` vía Beppo Levi (`TINT-COR-00007`)
      let dn : ℕ → X → TINT_DEF_00015_NNExtReal := fun n x =>
        ofReal |htilde n x - f' x| * TINT_DEF_00024_nnIndicator K₀ x
      have hdn_m : ∀ n, TINT_DEF_00023_NNMeasurable (TINT_DEF_00061_borelSigmaTop T) (dn n) := fun n => by
        have hrm : TINT_DEF_00023_RealMeasurable (TINT_DEF_00061_borelSigmaTop T)
            (fun x => |htilde n x - f' x| * TINT_DEF_00024_indicator K₀ x) :=
          realMeasurable_mul
            (realMeasurable_abs' (realMeasurable_sub
              (fun a => isOpen_mem_borelSigmaTop T ((htilde_cc n).1 _ (isRealOpen_Ioi a))) hf'm))
            (realMeasurable_indicator (isCompact_mem_borelSigmaTop T hLCH.1 hK₀c))
        have hEq : dn n = fun x => ofReal (|htilde n x - f' x| * TINT_DEF_00024_indicator K₀ x) := by
          funext x; dsimp only [dn]; unfold TINT_DEF_00024_nnIndicator TINT_DEF_00024_indicator
          split_ifs
          · rw [mul_one, mul_one]
          · rw [mul_zero, mul_zero, ofReal_of_nonneg le_rfl, ← zero_def]
        rw [hEq]
        exact nnMeasurable_ofReal_of_extMeasurable hrm fun x =>
          mul_nonneg (abs_nonneg _) (by unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num)
      have hdn_int_le : ∀ n, TINT_DEF_00026_nnIntegral μ (dn n) ≤ ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n => by
        have hlt := (hex_h n).choose_spec.2
        dsimp only [TINT_DEF_00034_lpNorm] at hlt
        have hEq_norm : (fun x => TINT_DEF_00034_nnPow
            (extAbs (TINT_THM_00042_lpAdd (ofRealFun f') (ofRealFun (fun y => -hn n y)) x)) 1 zero_lt_one) =
            fun x => ofReal |hn n x - f' x| := by
          funext x
          dsimp only [TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep, extToReal, ofRealFun, TINT_DEF_00034_nnPow]
          rw [Chapter6.DominatedConvergence.extAbs_finite, ofReal_of_nonneg (abs_nonneg _),
            ofReal_of_nonneg (abs_nonneg _)]
          apply ext_finite
          have habs_eq : |f' x + -hn n x| = |hn n x - f' x| := by rw [← sub_eq_add_neg, abs_sub_comm]
          rw [habs_eq, rpow_one_right' (abs_nonneg _)]
        change TINT_DEF_00034_nnPow
            (TINT_DEF_00026_nnIntegral μ fun x =>
              TINT_DEF_00034_nnPow (extAbs (TINT_THM_00042_lpAdd (ofRealFun f') (ofRealFun fun y => -hn n y) x)) 1 zero_lt_one)
            (1 / 1) (by norm_num) < ofReal ((1 / 2 : ℝ) ^ (n + 1)) at hlt
        rw [hEq_norm] at hlt
        have hI_lt : TINT_DEF_00026_nnIntegral μ (fun x => ofReal |hn n x - f' x|) <
            ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
          cases hI : TINT_DEF_00026_nnIntegral μ (fun x => ofReal |hn n x - f' x|) with
          | posInf =>
            rw [hI] at hlt; rw [ofReal_of_nonneg (by positivity)] at hlt; exact False.elim hlt
          | finite rI hrI =>
            rw [hI] at hlt
            rw [ofReal_of_nonneg (by positivity)] at hlt ⊢
            change TINT_LEM_00011_rpow rI (1 / 1) < (1 / 2 : ℝ) ^ (n + 1) at hlt
            rw [div_one, rpow_one_right' hrI] at hlt
            exact hlt
        have hdom_n : ∀ x, dn n x ≤ ofReal |hn n x - f' x| := fun x => by
          dsimp only [dn]; unfold TINT_DEF_00024_nnIndicator
          split_ifs with hxK₀
          · rw [mul_one, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _)]
            exact hK₀_dom n x hxK₀
          · rw [mul_zero]; exact zero_le _
        exact ((TINT_PRO_00032_mono_homog_null μ _ _).1 hdom_n).trans (le_of_lt hI_lt)
      have hbl := TINT_COR_00007_beppo_levi_series μ dn hdn_m
      have hser_fin : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00016_extSeries (fun n => dn n x)) < posInf := by
        rw [hbl.2]
        have hle := TINT_THM_00022_mono hdn_int_le
        have hpow1 : (fun n : ℕ => ofReal ((1 / 2 : ℝ) ^ (n + 1))) =
            fun n => ofReal (1 * (1 / 2 : ℝ) ^ (n + 1)) := by simp
        rw [hpow1, extSeries_half_pow zero_lt_one, ofReal_of_nonneg zero_le_one] at hle
        exact lt_of_le_of_lt hle (finite_lt_posInf 1 zero_le_one)
      have hae_fin := (TINT_PRO_00032_zero_and_finite_ae μ hbl.1).2 hser_fin
      have hae_conv : TINT_DEF_00027_AlmostEverywhere μ
          (fun x => x ∈ K₀ → Tendsto (fun n => htilde n x) atTop (nhds (f' x))) := by
        refine ae_mono hae_fin fun x hfin hxK₀ => ?_
        have hsumm : Summable (fun n => |htilde n x - f' x|) := by
          refine (summable_of_extSeries_lt_posInf (fun n => abs_nonneg _) ?_).1
          have hEq : (fun n => ofReal |htilde n x - f' x|) = fun n => dn n x := by
            funext n; dsimp only [dn]; unfold TINT_DEF_00024_nnIndicator; rw [if_pos hxK₀, mul_one]
          rwa [hEq]
        have h0 := hsumm.tendsto_atTop_zero
        rw [Metric.tendsto_atTop] at h0 ⊢
        intro δ hδ
        obtain ⟨N, hN⟩ := h0 δ hδ
        refine ⟨N, fun n hn => ?_⟩
        have h1 := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_abs] at h1
      -- 3. Egorov en `K₀` → compacto `K ⊆ F ⊆ K₀` con `μ(E' \ K) < 3ε/4` y `htilde n → f'` uniformemente en `K`
      obtain ⟨F, hFm, hFK₀, hK₀F_lt, hunif_F⟩ :=
        egorov_on_finite_set μ (isCompact_mem_borelSigmaTop T hLCH.1 hK₀c) (hR.1 K₀ hK₀c)
          htilde f' (fun n a => isOpen_mem_borelSigmaTop T ((htilde_cc n).1 _ (isRealOpen_Ioi a)))
          hf'm hae_conv (show 0 < ε / 4 by linarith)
      have hFfin : μ F < posInf :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hFm (isCompact_mem_borelSigmaTop T hLCH.1 hK₀c) hFK₀).2.1
          (hR.1 K₀ hK₀c)
      obtain ⟨K, UK, hKc, hUKo, hKF, hFUK, hUKK_lt⟩ :=
        ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH μ hR).1 F hFm hFfin).2
          (ε / 4) (by linarith)
      have hFK_lt : μ (F \ K) < ofReal (ε / 4) :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hFm (isCompact_mem_borelSigmaTop T hLCH.1 hKc))
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUKo)
            (isCompact_mem_borelSigmaTop T hLCH.1 hKc))
          (Set.sdiff_subset_sdiff_left hFUK)).2.1 hUKK_lt
      have hKE' : K ⊆ E' := hKF.trans (hFK₀.trans hK₀E')
      have hunif_K : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, |htilde n x - f' x| < δ :=
        fun δ hδ => let ⟨N, hN⟩ := hunif_F δ hδ; ⟨N, fun n hn x hxK => hN n hn x (hKF hxK)⟩
      have hf'_cont_K : TINT_THM_00088_IsContinuousOnSubspace T K f' :=
        isContinuousOnSubspace_of_uniform_limit T htilde f' (fun n => (htilde_cc n).1) hunif_K
      -- 4. Subsucesión rápida `(n_k)` y serie telescópica truncada `S_m` (sin teorema de extensión externo)
      have hex_nk : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, |htilde n x - f' x| < (1 / 2 : ℝ) ^ (k + 3) :=
        fun k => hunif_K ((1 / 2 : ℝ) ^ (k + 3)) (by positivity)
      let nk : ℕ → ℕ := Nat.rec (hex_nk 0).choose (fun k prev => max (prev + 1) (hex_nk (k + 1)).choose)
      have hnk_ge : ∀ k, (hex_nk k).choose ≤ nk k := fun k => by
        cases k with
        | zero => exact le_rfl
        | succ k => exact le_max_right _ _
      have hnk_err : ∀ k x, x ∈ K → |htilde (nk k) x - f' x| < (1 / 2 : ℝ) ^ (k + 3) :=
        fun k x hxK => (hex_nk k).choose_spec (nk k) (hnk_ge k) x hxK
      let wk : ℕ → X → ℝ := fun k x =>
        max (-((1 / 2 : ℝ) ^ (k + 2))) (min ((1 / 2 : ℝ) ^ (k + 2)) (htilde (nk (k + 1)) x - htilde (nk k) x))
      have hwk_bound : ∀ k x, |wk k x| ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k x => by
        dsimp only [wk]; rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) by positivity]) (min_le_left _ _)⟩
      have hwk_eq_K : ∀ k x, x ∈ K → wk k x = htilde (nk (k + 1)) x - htilde (nk k) x := fun k x hxK => by
        have h1 := hnk_err (k + 1) x hxK
        have h2 := hnk_err k x hxK
        have hdiff : |htilde (nk (k + 1)) x - htilde (nk k) x| < (1 / 2 : ℝ) ^ (k + 2) := by
          have htri : |htilde (nk (k + 1)) x - htilde (nk k) x| ≤
              |htilde (nk (k + 1)) x - f' x| + |htilde (nk k) x - f' x| := by
            rw [abs_sub_comm (htilde (nk k) x) (f' x)]
            exact abs_sub_le (htilde (nk (k + 1)) x) (f' x) (htilde (nk k) x)
          have hpow : (1 / 2 : ℝ) ^ (k + 1 + 3) + (1 / 2 : ℝ) ^ (k + 3) < (1 / 2 : ℝ) ^ (k + 2) := by
            have hA : (1 / 2 : ℝ) ^ (k + 1 + 3) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
              have : k + 1 + 3 = (k + 2) + 2 := by omega
              rw [this, pow_add]; ring
            have hB : (1 / 2 : ℝ) ^ (k + 3) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
              have : k + 3 = (k + 2) + 1 := by omega
              rw [this, pow_add]; ring
            rw [hA, hB]; nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) by positivity]
          linarith
        have habs := abs_lt.mp hdiff
        dsimp only [wk]
        rw [min_eq_right (le_of_lt habs.2), max_eq_right (le_of_lt habs.1)]
      have hwk_zero_out : ∀ k x, x ∉ TINT_DEF_00060_closure T V → wk k x = 0 := fun k x hx => by
        have h1 : htilde (nk (k + 1)) x = 0 := by by_contra hne; exact hx (htilde_supp _ (subset_closure T _ hne))
        have h2 : htilde (nk k) x = 0 := by by_contra hne; exact hx (htilde_supp _ (subset_closure T _ hne))
        dsimp only [wk]; rw [h1, h2, sub_self, min_eq_right (by positivity), max_eq_right (by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) by positivity])]
      have hwk_cont : ∀ k, TINT_DEF_00060_IsContinuousReal T (wk k) := fun k =>
        isContinuousReal_max T (isContinuousReal_const T _)
          (isContinuousReal_min T (isContinuousReal_const T _)
            (isContinuousReal_sub T (htilde_cc (nk (k + 1))).1 (htilde_cc (nk k)).1))
      let Sm : ℕ → X → ℝ := fun m x => htilde (nk 0) x + ∑ k ∈ Finset.range m, wk k x
      have hSm_cont : ∀ m, TINT_DEF_00060_IsContinuousReal T (Sm m) := fun m => by
        refine isContinuousReal_add T (htilde_cc (nk 0)).1 ?_
        induction m with
        | zero => simpa using isContinuousReal_const T 0
        | succ m ih =>
          have hEq : (fun x => ∑ k ∈ Finset.range (m + 1), wk k x) =
              fun x => (∑ k ∈ Finset.range m, wk k x) + wk m x := by
            funext x; rw [Finset.sum_range_succ]
          rw [hEq]; exact isContinuousReal_add T ih (hwk_cont m)
      have hSm_cauchy : ∀ p q : ℕ, p ≤ q → ∀ x : X, |Sm q x - Sm p x| ≤ (1 / 2 : ℝ) ^ (p + 1) := by
        intro p q hpq x
        have hdiff : Sm q x - Sm p x = ∑ k ∈ Finset.Ico p q, wk k x := by
          dsimp only [Sm]
          have := Finset.sum_range_add_sum_Ico (fun k => wk k x) hpq
          linarith
        rw [hdiff]
        have h1 : |∑ k ∈ Finset.Ico p q, wk k x| ≤ ∑ k ∈ Finset.Ico p q, |wk k x| :=
          Finset.abs_sum_le_sum_abs _ _
        have h2 : ∑ k ∈ Finset.Ico p q, |wk k x| ≤ ∑ k ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ (k + 2) :=
          Finset.sum_le_sum fun k _ => hwk_bound k x
        have h3 : ∑ k ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (p + 1) := by
          have hEq : ∀ r : ℕ, p ≤ r → ∑ k ∈ Finset.Ico p r, (1 / 2 : ℝ) ^ (k + 2) =
              (1 / 2 : ℝ) ^ (p + 1) - (1 / 2 : ℝ) ^ (r + 1) := by
            intro r hpr
            induction r, hpr using Nat.le_induction with
            | base => simp
            | succ r hpr ih =>
              rw [Finset.sum_Ico_succ_top hpr, ih]
              have hA : (1 / 2 : ℝ) ^ (r + 1) - (1 / 2 : ℝ) ^ (r + 2) = (1 / 2 : ℝ) ^ (r + 2) := by
                rw [pow_succ (1 / 2 : ℝ) (r + 1)]; ring
              linarith
          rw [hEq q hpq]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (q + 1) by positivity]
        exact h1.trans (h2.trans h3)
      have hSm_conv : ∀ x, ∃ L : ℝ, Tendsto (fun m => Sm m x) atTop (nhds L) := fun x => by
        refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ => ?_)
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
        refine ⟨N, fun p hp q hq => ?_⟩
        rw [Real.dist_eq]
        have hpow_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / ((n : ℝ) + 1) := fun n => by
          rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
          have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
            induction n with
            | zero => norm_num
            | succ n ih => push_cast; rw [pow_succ]; linarith
          exact h2
        rcases le_total p q with hpq | hqp
        · rw [abs_sub_comm]; exact lt_of_le_of_lt ((hSm_cauchy p q hpq x).trans (by
            have : (1 / 2 : ℝ) ^ (p + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hp)
            exact this.trans (hpow_le N))) hN
        · exact lt_of_le_of_lt ((hSm_cauchy q p hqp x).trans (by
            have : (1 / 2 : ℝ) ^ (q + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hq)
            exact this.trans (hpow_le N))) hN
      let g₀ : X → ℝ := fun x => (hSm_conv x).choose
      have hg₀_unif : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m ≥ N, ∀ x : X, |Sm m x - g₀ x| < δ := by
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
        refine ⟨N, fun m hm x => ?_⟩
        have hle : |Sm m x - g₀ x| ≤ (1 / 2 : ℝ) ^ (m + 1) := by
          have hlim : Tendsto (fun q => |Sm q x - Sm m x|) atTop (nhds |g₀ x - Sm m x|) :=
            ((hSm_conv x).choose_spec.sub_const (Sm m x)).abs
          rw [abs_sub_comm]
          exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨m, fun q hqm => hSm_cauchy m q hqm x⟩)
        have hpow_le : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / ((N : ℝ) + 1) := by
          have h1 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hm)
          refine h1.trans ?_
          rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
          have h2 : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := fun n => by
            induction n with
            | zero => norm_num
            | succ n ih => push_cast; rw [pow_succ]; linarith
          exact h2 N
        linarith
      have hg₀_cont : TINT_DEF_00060_IsContinuousReal T g₀ :=
        isContinuousReal_of_uniform_limit T Sm g₀ hSm_cont hg₀_unif
      have hg₀_eq_K : ∀ x ∈ K, g₀ x = f' x := fun x hxK => by
        have hSm_K : ∀ m, Sm m x = htilde (nk m) x := fun m => by
          dsimp only [Sm]
          have hsum : ∑ k ∈ Finset.range m, wk k x = htilde (nk m) x - htilde (nk 0) x := by
            have hEq : ∑ k ∈ Finset.range m, wk k x =
                ∑ k ∈ Finset.range m, (htilde (nk (k + 1)) x - htilde (nk k) x) :=
              Finset.sum_congr rfl fun k _ => hwk_eq_K k x hxK
            rw [hEq, Finset.sum_range_sub (fun k => htilde (nk k) x) m]
          linarith
        have hlim1 : Tendsto (fun m => htilde (nk m) x) atTop (nhds (g₀ x)) := by
          have h : Tendsto (fun m => Sm m x) atTop (nhds (g₀ x)) := (hSm_conv x).choose_spec
          simp_rw [hSm_K] at h; exact h
        have hlim2 : Tendsto (fun m => htilde (nk m) x) atTop (nhds (f' x)) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
          refine ⟨N, fun m hm => ?_⟩
          rw [Real.dist_eq]
          refine lt_of_lt_of_le (hnk_err m x hxK) ?_
          have h1 : (1 / 2 : ℝ) ^ (m + 3) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have h2 : (1 / 2 : ℝ) ^ (N + 1) ≤ 1 / ((N : ℝ) + 1) := by
            rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
            have h2pow : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := fun n => by
              induction n with
              | zero => norm_num
              | succ n ih => push_cast; rw [pow_succ]; linarith
            exact h2pow N
          linarith
        exact tendsto_nhds_unique hlim1 hlim2
      have hg₀_zero_out : ∀ x, x ∉ TINT_DEF_00060_closure T V → g₀ x = 0 := fun x hx => by
        have hSm0 : ∀ m, Sm m x = 0 := fun m => by
          dsimp only [Sm]
          have h0 : htilde (nk 0) x = 0 := by by_contra hne; exact hx (htilde_supp _ (subset_closure T _ hne))
          have hsum0 : ∑ k ∈ Finset.range m, wk k x = 0 := Finset.sum_eq_zero fun k _ => hwk_zero_out k x hx
          rw [h0, hsum0, add_zero]
        have hlim : Tendsto (fun m => Sm m x) atTop (nhds (g₀ x)) := (hSm_conv x).choose_spec
        simp_rw [hSm0] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      let g : X → ℝ := fun x => max (-M) (min M (g₀ x))
      have hg_cc : TINT_DEF_00060_IsCc T g := by
        refine ⟨isContinuousReal_max T (isContinuousReal_const T (-M))
          (isContinuousReal_min T (isContinuousReal_const T M) hg₀_cont), ?_⟩
        have hsub : TINT_DEF_00060_supp T g ⊆ TINT_DEF_00060_closure T V := by
          refine closure_minimal T (fun x hx => ?_) (isClosed_closure T V)
          by_contra hxnot
          apply hx; dsimp only [g]; rw [hg₀_zero_out x hxnot, min_eq_right hM, max_eq_right (by linarith)]
        exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hclVc (isClosed_closure T _) hsub
      have hg_eq_K : ∀ x ∈ K, g x = f' x := fun x hxK => by
        dsimp only [g]; rw [hg₀_eq_K x hxK]
        have hbd := abs_le.mp (hf'M x)
        rw [min_eq_right hbd.2, max_eq_right hbd.1]
      have hg_M : ∀ x, |g x| ≤ M := fun x => by
        dsimp only [g]; rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      -- Acotamos `μ(E' \ K)` y `μ({f' ≠ g})` por `μ(U \ K) ≤ μ(U \ K₀) + μ(K₀ \ F) + μ(F \ K) < 3ε/4 < ε`
      have hUK_sub : U \ K ⊆ (U \ K₀) ∪ ((K₀ \ F) ∪ (F \ K)) := fun x ⟨hxU, hxnotK⟩ => by
        by_cases hxK₀ : x ∈ K₀
        · by_cases hxF : x ∈ F
          · exact Or.inr (Or.inr ⟨hxF, hxnotK⟩)
          · exact Or.inr (Or.inl ⟨hxK₀, hxF⟩)
        · exact Or.inl ⟨hxU, hxK₀⟩
      have hUK_tot_lt : μ (U \ K) < ofReal ε := by
        have hU_m := isOpen_mem_borelSigmaTop T hUo
        have hK₀_m := isCompact_mem_borelSigmaTop T hLCH.1 hK₀c
        have hK_m := isCompact_mem_borelSigmaTop T hLCH.1 hKc
        have h1 := (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_m hK_m)
          ((TINT_DEF_00061_borelSigmaTop T).union_mem
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_m hK₀_m)
            ((TINT_DEF_00061_borelSigmaTop T).union_mem
              ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hK₀_m hFm)
              ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hFm hK_m))) hUK_sub).2.1
        have h2 := RadonMeasures.measure_union_le μ ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_m hK₀_m)
          ((TINT_DEF_00061_borelSigmaTop T).union_mem
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hK₀_m hFm)
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hFm hK_m))
        have h3 := RadonMeasures.measure_union_le μ ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hK₀_m hFm)
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hFm hK_m)
        have htot := h1.trans (h2.trans (add_le_add' le_rfl h3))
        obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hUK₀_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
        obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hK₀F_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
        obtain ⟨r3, hr3, hEq3⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hFK_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
        have hr1_lt : r1 < ε / 4 := by rw [hEq1, ofReal_of_nonneg (by linarith)] at hUK₀_lt; exact hUK₀_lt
        have hr2_lt : r2 < ε / 4 := by rw [hEq2, ofReal_of_nonneg (by linarith)] at hK₀F_lt; exact hK₀F_lt
        have hr3_lt : r3 < ε / 4 := by rw [hEq3, ofReal_of_nonneg (by linarith)] at hFK_lt; exact hFK_lt
        refine lt_of_le_of_lt htot ?_
        rw [hEq1, hEq2, hEq3, finite_add_finite, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
        show r1 + (r2 + r3) < ε; linarith
      have hEK_lt : μ (E' \ K) < ofReal ε :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hE' (isCompact_mem_borelSigmaTop T hLCH.1 hKc))
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUo)
            (isCompact_mem_borelSigmaTop T hLCH.1 hKc))
          (Set.sdiff_subset_sdiff_left hE'U)).2.1 hUK_tot_lt
      have hneq_sub : { x : X | f' x ≠ g x } ⊆ U \ K := by
        intro x hne
        refine ⟨?_, fun hxK => hne (hg_eq_K x hxK).symm⟩
        by_contra hxnotU
        have hxnotE' : x ∉ E' := fun h => hxnotU (hE'U h)
        have hxnotclV : x ∉ TINT_DEF_00060_closure T V := fun h => hxnotU (hclVU h)
        have hfx0 : f' x = 0 := hf'zero x hxnotE'
        have hgx0 : g x = 0 := by
          dsimp only [g]; rw [hg₀_zero_out x hxnotclV, min_eq_right hM, max_eq_right (by linarith)]
        exact hne (hfx0.trans hgx0.symm)
      have hneq_mem : { x : X | f' x ≠ g x } ∈ (TINT_DEF_00061_borelSigmaTop T).sets := by
        have hEq : { x : X | f' x ≠ g x } = { x : X | (0 : ℝ) < |f' x - g x| } := by
          ext x; simp [sub_ne_zero]
        rw [hEq]
        exact realMeasurable_abs' (realMeasurable_sub hf'm
          (fun a => isOpen_mem_borelSigmaTop T (hg_cc.1 _ (isRealOpen_Ioi a)))) 0
      have hneq_lt : μ { x : X | f' x ≠ g x } < ofReal ε :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hneq_mem
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUo)
            (isCompact_mem_borelSigmaTop T hLCH.1 hKc)) hneq_sub).2.1 hUK_tot_lt
      exact ⟨K, g, hKc, hKE', hEK_lt, hf'_cont_K, hg_cc, hg_eq_K, hg_M, hneq_lt⟩
  -- Combinamos Paso 1 (acotado) y Paso 2 (general no acotado)
  refine ⟨fun M hM hfM ε hε => hbounded E hE hEfin f hfm hzero M hM hfM ε hε, fun ε hε => ?_⟩
  let En : ℕ → Set X := fun n => { x ∈ E | (n : ℝ) < |f x| }
  have hEn_mem : ∀ n, En n ∈ (TINT_DEF_00061_borelSigmaTop T).sets := fun n =>
    (TINT_DEF_00061_borelSigmaTop T).inter_mem hE (realMeasurable_abs' hfm (n : ℝ))
  have hEn_anti : Antitone En := fun a b hab x ⟨hxE, hgt⟩ =>
    ⟨hxE, lt_of_le_of_lt (Nat.cast_le.mpr hab) hgt⟩
  have hEn_empty : (⋂ n, En n) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    obtain ⟨n, hn⟩ := exists_nat_gt |f x|
    exact not_lt_of_gt hn (hall n).2
  have hE0_fin : μ (En 0) < posInf :=
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ (hEn_mem 0) hE Set.inter_subset_left).2.1 hEfin
  have hcont := TINT_PRO_00026_continuity_from_above μ En hEn_mem hEn_anti hE0_fin
  rw [hEn_empty, μ.empty] at hcont
  have hlt0 : TINT_PRO_00023_nnInf (Set.range fun n => μ (En n)) < ofReal (ε / 2) := by
    rw [← hcont, ofReal_of_nonneg (by linarith), zero_def]; show 0 < ε / 2; linarith
  obtain ⟨_, ⟨n₀, rfl⟩, hEn₀_lt0⟩ := exists_lt_of_nnInf_lt hlt0
  have hEn₀_lt : μ (En n₀) < ofReal (ε / 2) := hEn₀_lt0
  let E' := E \ En n₀
  have hE'm : E' ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
    (TINT_DEF_00061_borelSigmaTop T).sdiff_mem hE (hEn_mem n₀)
  have hE'fin : μ E' < posInf :=
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hE'm hE Set.sdiff_subset).2.1 hEfin
  let f' : X → ℝ := fun x => f x * TINT_DEF_00024_indicator E' x
  have hf'm : TINT_DEF_00023_RealMeasurable (TINT_DEF_00061_borelSigmaTop T) f' :=
    realMeasurable_mul hfm (realMeasurable_indicator hE'm)
  have hf'zero : ∀ x, x ∉ E' → f' x = 0 := fun x hx => by
    dsimp only [f']; unfold TINT_DEF_00024_indicator; rw [if_neg hx, mul_zero]
  have hf'M : ∀ x, |f' x| ≤ (n₀ : ℝ) := fun x => by
    dsimp only [f']; unfold TINT_DEF_00024_indicator
    split_ifs with hxE'
    · rw [mul_one]; by_contra hgt; push Not at hgt; exact hxE'.2 ⟨hxE'.1, hgt⟩
    · rw [mul_zero, abs_zero]; exact Nat.cast_nonneg n₀
  obtain ⟨K, g, hKc, hKE', hE'K_lt, hf'_cont_K, hg_cc, hg_eq_K, _, hneq'_lt⟩ :=
    hbounded E' hE'm hE'fin f' hf'm hf'zero (n₀ : ℝ) (Nat.cast_nonneg n₀) hf'M (ε / 2) (half_pos hε)
  have hKE : K ⊆ E := hKE'.trans Set.sdiff_subset
  have hf_eq_f'_K : ∀ x ∈ K, f x = f' x := fun x hxK => by
    dsimp only [f']; unfold TINT_DEF_00024_indicator; rw [if_pos (hKE' hxK), mul_one]
  have hf_cont_K : TINT_THM_00088_IsContinuousOnSubspace T K f := by
    intro W hWo
    obtain ⟨U, hUo, hEq⟩ := hf'_cont_K W hWo
    refine ⟨U, hUo, ?_⟩
    rw [← hEq]; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor <;> (rintro ⟨hxK, hxW⟩; refine ⟨hxK, ?_⟩)
    · rwa [← hf_eq_f'_K x hxK]
    · rwa [hf_eq_f'_K x hxK]
  have hEK_sub : E \ K ⊆ En n₀ ∪ (E' \ K) := fun x ⟨hxE, hxnotK⟩ => by
    by_cases hxn : x ∈ En n₀
    · exact Or.inl hxn
    · exact Or.inr ⟨⟨hxE, hxn⟩, hxnotK⟩
  have hEK_lt : μ (E \ K) < ofReal ε := by
    have h1 := (TINT_PRO_00026_mono_and_sdiff μ
      ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hE (isCompact_mem_borelSigmaTop T hLCH.1 hKc))
      ((TINT_DEF_00061_borelSigmaTop T).union_mem (hEn_mem n₀)
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hE'm (isCompact_mem_borelSigmaTop T hLCH.1 hKc)))
      hEK_sub).2.1
    have h2 := RadonMeasures.measure_union_le μ (hEn_mem n₀)
      ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hE'm (isCompact_mem_borelSigmaTop T hLCH.1 hKc))
    obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hEn₀_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
    obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hE'K_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
    have hr1_lt : r1 < ε / 2 := by rw [hEq1, ofReal_of_nonneg (by linarith)] at hEn₀_lt; exact hEn₀_lt
    have hr2_lt : r2 < ε / 2 := by rw [hEq2, ofReal_of_nonneg (by linarith)] at hE'K_lt; exact hE'K_lt
    refine lt_of_le_of_lt (h1.trans h2) ?_
    rw [hEq1, hEq2, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
    show r1 + r2 < ε; linarith
  have hneq_sub : { x : X | f x ≠ g x } ⊆ En n₀ ∪ { x : X | f' x ≠ g x } := by
    intro x hne
    by_cases hxn : x ∈ En n₀
    · exact Or.inl hxn
    · right
      have hff' : f x = f' x := by
        dsimp only [f']; unfold TINT_DEF_00024_indicator
        by_cases hxE : x ∈ E
        · rw [if_pos ⟨hxE, hxn⟩, mul_one]
        · rw [if_neg (fun h => hxE h.1), mul_zero]; exact hzero x hxE
      show f' x ≠ g x; rwa [← hff']
  have hneq_mem : { x : X | f x ≠ g x } ∈ (TINT_DEF_00061_borelSigmaTop T).sets := by
    have hEq : { x : X | f x ≠ g x } = { x : X | (0 : ℝ) < |f x - g x| } := by
      ext x; simp [sub_ne_zero]
    rw [hEq]
    exact realMeasurable_abs' (realMeasurable_sub hfm
      (fun a => isOpen_mem_borelSigmaTop T (hg_cc.1 _ (isRealOpen_Ioi a)))) 0
  have hneq'_mem : { x : X | f' x ≠ g x } ∈ (TINT_DEF_00061_borelSigmaTop T).sets := by
    have hEq : { x : X | f' x ≠ g x } = { x : X | (0 : ℝ) < |f' x - g x| } := by
      ext x; simp [sub_ne_zero]
    rw [hEq]
    exact realMeasurable_abs' (realMeasurable_sub hf'm
      (fun a => isOpen_mem_borelSigmaTop T (hg_cc.1 _ (isRealOpen_Ioi a)))) 0
  have hneq_lt : μ { x : X | f x ≠ g x } < ofReal ε := by
    have h1 := (TINT_PRO_00026_mono_and_sdiff μ hneq_mem
      ((TINT_DEF_00061_borelSigmaTop T).union_mem (hEn_mem n₀) hneq'_mem) hneq_sub).2.1
    have h2 := RadonMeasures.measure_union_le μ (hEn_mem n₀) hneq'_mem
    obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hEn₀_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
    obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hneq'_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
    have hr1_lt : r1 < ε / 2 := by rw [hEq1, ofReal_of_nonneg (by linarith)] at hEn₀_lt; exact hEn₀_lt
    have hr2_lt : r2 < ε / 2 := by rw [hEq2, ofReal_of_nonneg (by linarith)] at hneq'_lt; exact hneq'_lt
    refine lt_of_le_of_lt (h1.trans h2) ?_
    rw [hEq1, hEq2, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
    show r1 + r2 < ε; linarith
  exact ⟨K, g, hKc, hKE, hEK_lt, hf_cont_K, hg_cc, fun x hxK => (hg_eq_K x hxK).trans (hf_eq_f'_K x hxK).symm,
    hneq_lt⟩

end TratadoIntegracion.Chapter16.RieszMarkovKakutani
