import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter11.JordanBanachComplex
import TratadoIntegracion.Chapter15.DaniellElementary
import TratadoIntegracion.Chapter15.DaniellStoneRepresentation
import TratadoIntegracion.Chapter16.LCHTopologyUrysohn
import Mathlib.Data.Rat.Denumerable

/-!
# Capítulo 16, Sección 16.3 — Medidas de Borel, medidas de Radon y regularidad topológica

Certificación en nivel `lean-structural` sobre `ℝ` de los cuatro resultados de §16.3 de
`TINT-C16 v1.0.0` (cero `AC` pleno; cero `DC`; libre de módulos con elección plena):

- `TINT-DEF-00061` (`none`, §16.3.1): `σ`-álgebra de Borel `ℬ(X) := σ(τ)`, regularidad exterior
  e interior, medida de Radon positiva (`(R1)` finitud en compactos, `(R2)` regularidad exterior
  en todo boreliano, `(R3)` regularidad interior en abiertos) y medidas de Radon con signo
  finitas `M_r(X)`.
- `TINT-PRO-00072` (`none`, §16.3.2): Regularidad interior automática en borelianos de medida
  finita (con sándwich `K ⊆ E ⊆ U`, `μ(U \ K) < ε`) y en borelianos `σ`-finitos, lema de Dini
  topológico en compactos, y puente elemental `(C_c(X), ∫ · dμ)` como sistema elemental de
  Daniell con condición de Stone.
- `TINT-THM-00085` (`AC_omega`, §16.3.3): Exhaustación precompacta creciente `cl(W_m) ⊆ W_{m+1}`
  en espacios LCH segundo-numerables, `σ`-compacidad, propiedad `K_σ` de los abiertos y
  automaticidad plena de Radon para toda medida de Borel finita en compactos (sin separación
  continua ni `DC`).
- `TINT-CEX-00039` (`AC_omega`, §16.3.4): Contraejemplo en `X = ℝ × ℝ_disc` (LCH no `σ`-compacto
  ni segundo-numerable) con medida de Radon positiva `μ` cuya regularidad interior fracasa por
  completo en el cerrado boreliano `E = {0} × ℝ` (`μ(E) = +∞`, `μ(K) = 0` para todo compacto
  `K ⊆ E`), construido directamente desde `LebesgueMeasure.lean` sin elección plena.

Construcción enteramente propia sobre nuestra infraestructura `Chapter5..Chapter16`, sin atajos
externos (`DQA-08`, `DQA-14`, `DQA-18`).
-/

namespace TratadoIntegracion.Chapter16.RadonMeasures

open Function Filter
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter3.MultipleRiemann
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter11.JordanBanachComplex
open TratadoIntegracion.Chapter15.DaniellElementary
open TratadoIntegracion.Chapter15.DaniellStoneRepresentation
open TratadoIntegracion.Chapter16.LCHTopologyUrysohn

/-! ### `TINT-DEF-00061` (§16.3.1, `none`): `σ`-álgebra de Borel, medidas de Radon y `M_r(X)` -/

/-- `TINT-DEF-00061` (Parte 1): `σ`-álgebra de Borel `ℬ(X) := σ(τ)` de un espacio topológico. -/
def TINT_DEF_00061_borelSigmaTop {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00017_SigmaAlgebra X :=
  TINT_DEF_00017_generateSigmaAlgebra { U : Set X | T.IsOpen U }

/-- `TINT-DEF-00061` (Parte 2a): Regularidad exterior de `E` respecto de una medida de Borel `μ`. -/
def TINT_DEF_00061_IsOuterRegular {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T)) (E : Set X) : Prop :=
  μ E = TINT_PRO_00023_nnInf { s | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = μ U }

/-- `TINT-DEF-00061` (Parte 2b): Regularidad interior de `E` respecto de una medida de Borel `μ`. -/
def TINT_DEF_00061_IsInnerRegular {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T)) (E : Set X) : Prop :=
  μ E = TINT_PRO_00023_nnSup { s | ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ E ∧ s = μ K }

/-- `TINT-DEF-00061` (Parte 3): Medida de Radon positiva (`(R1)`, `(R2)` y `(R3)`). -/
def TINT_DEF_00061_IsRadonMeasure {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T)) : Prop :=
  (∀ K : Set X, TINT_DEF_00060_IsCompact T K → μ K < posInf) ∧
  (∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, TINT_DEF_00061_IsOuterRegular T μ E) ∧
  (∀ U : Set X, T.IsOpen U → TINT_DEF_00061_IsInnerRegular T μ U)

/-- `TINT-DEF-00061` (Parte 4): Medida de Radon finita con signo (`ν ∈ M_r(X)`). -/
def TINT_DEF_00061_IsSignedRadon {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T)) : Prop :=
  TINT_DEF_00061_IsRadonMeasure T (TINT_DEF_00048_totalVarMeasure ν.toSigned)

/-! ### Auxiliares básicos de Borel y medidas positivas -/

lemma isOpen_mem_borelSigmaTop {X : Type*} (T : TINT_DEF_00060_TopSpace X) {U : Set X}
    (hU : T.IsOpen U) : U ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
  fun _ hM => hM hU

lemma isClosed_mem_borelSigmaTop {X : Type*} (T : TINT_DEF_00060_TopSpace X) {F : Set X}
    (hF : TINT_DEF_00060_IsClosed T F) : F ∈ (TINT_DEF_00061_borelSigmaTop T).sets := by
  have hc : Fᶜ ∈ (TINT_DEF_00061_borelSigmaTop T).sets := isOpen_mem_borelSigmaTop T hF
  simpa using (TINT_DEF_00061_borelSigmaTop T).compl_mem hc

lemma isCompact_mem_borelSigmaTop {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hT : TINT_DEF_00060_IsHausdorff T) {K : Set X} (hK : TINT_DEF_00060_IsCompact T K) :
    K ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
  isClosed_mem_borelSigmaTop T ((TINT_PRO_00070_compact_closed_and_extrema T).1 hT hK)

lemma measure_union_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A B : Set X} (hA : A ∈ M.sets) (hB : B ∈ M.sets) :
    μ (A ∪ B) ≤ μ A + μ B := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hun : A ∪ (B \ A) = A ∪ B := Set.union_sdiff_self
  rw [← hun, TINT_PRO_00026_union_disjoint μ hA (M.sdiff_mem hB hA) hdisj]
  have hle : μ (B \ A) ≤ μ B :=
    (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hB hA) hB Set.sdiff_subset).2.1
  exact add_le_add' le_rfl hle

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

private lemma nnFinset_single_le_sum {α : Type*} (F : Finset α)
    (f : α → TINT_DEF_00015_NNExtReal) {a : α} (ha : a ∈ F) :
    f a ≤ ∑ b ∈ F, f b := by
  classical
  rw [← Finset.add_sum_erase F f ha]
  exact le_add_right _ _

lemma isInnerRegular_of_forall_lt {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hT : TINT_DEF_00060_IsHausdorff T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T)) {E : Set X}
    (hE : E ∈ (TINT_DEF_00061_borelSigmaTop T).sets)
    (happrox : ∀ s : TINT_DEF_00015_NNExtReal, s < μ E →
      ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ E ∧ s < μ K) :
    TINT_DEF_00061_IsInnerRegular T μ E := by
  unfold TINT_DEF_00061_IsInnerRegular
  refine le_antisymm ?_ ?_
  · by_contra hnot
    have hlt : TINT_PRO_00023_nnSup
        { s | ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ E ∧ s = μ K } < μ E :=
      lt_of_not_ge hnot
    obtain ⟨K, hKc, hKE, hgt⟩ := happrox _ hlt
    have hle : μ K ≤ TINT_PRO_00023_nnSup
        { s | ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ E ∧ s = μ K } :=
      le_nnSup ⟨K, hKc, hKE, rfl⟩
    exact not_lt_of_ge hle hgt
  · refine nnSup_le ?_
    rintro _ ⟨K, hKc, hKE, rfl⟩
    exact (TINT_PRO_00026_mono_and_sdiff μ (isCompact_mem_borelSigmaTop T hT hKc) hE hKE).2.1

lemma isOuterRegular_of_forall_gt {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T)) {E : Set X}
    (hE : E ∈ (TINT_DEF_00061_borelSigmaTop T).sets)
    (happrox : ∀ s : TINT_DEF_00015_NNExtReal, μ E < s →
      ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ μ U < s) :
    TINT_DEF_00061_IsOuterRegular T μ E := by
  unfold TINT_DEF_00061_IsOuterRegular
  refine le_antisymm ?_ ?_
  · refine le_nnInf ?_
    rintro _ ⟨U, hUo, hEU, rfl⟩
    exact (TINT_PRO_00026_mono_and_sdiff μ hE (isOpen_mem_borelSigmaTop T hUo) hEU).2.1
  · by_contra hnot
    have hlt : μ E < TINT_PRO_00023_nnInf
        { s | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = μ U } := lt_of_not_ge hnot
    obtain ⟨U, hUo, hEU, hUlt⟩ := happrox _ hlt
    have hle : TINT_PRO_00023_nnInf
        { s | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = μ U } ≤ μ U :=
      nnInf_le ⟨U, hUo, hEU, rfl⟩
    exact not_lt_of_ge hle hUlt

/-! ### `TINT-PRO-00072` (§16.3.2, `none`): Regularidad interior, Dini topológico y puente Daniell -/

/-- `TINT-PRO-00072` (Parte 1): Regularidad interior automática de toda medida de Radon sobre
borelianos de medida finita (con sándwich `K ⊆ E ⊆ U`, `μ(U \ K) < ε`) y sobre borelianos
`σ`-finitos. -/
theorem TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ) :
    (∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, μ E < posInf →
      TINT_DEF_00061_IsInnerRegular T μ E ∧
      ∀ ε : ℝ, 0 < ε → ∃ K U : Set X,
        TINT_DEF_00060_IsCompact T K ∧ T.IsOpen U ∧ K ⊆ E ∧ E ⊆ U ∧ μ (U \ K) < ofReal ε) ∧
    (∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets,
      (∃ Eseq : ℕ → Set X, (∀ n, Eseq n ∈ (TINT_DEF_00061_borelSigmaTop T).sets) ∧
        (⋃ n, Eseq n) = E ∧ ∀ n, μ (Eseq n) < posInf) →
      TINT_DEF_00061_IsInnerRegular T μ E) := by
  have hfin_sand : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, μ E < posInf →
      ∀ ε : ℝ, 0 < ε → ∃ K U : Set X,
        TINT_DEF_00060_IsCompact T K ∧ T.IsOpen U ∧ K ⊆ E ∧ E ⊆ U ∧ μ (U \ K) < ofReal ε := by
    intro E hE hEfin ε hε
    obtain ⟨rE, hrE, hEqE⟩ := (lt_posInf_iff_exists_finite (μ E)).mp hEfin
    -- 1. Abierto `U ⊇ E` con `μ(U) < μ(E) + ε/4`
    have hU_lt : TINT_PRO_00023_nnInf { s | ∃ U : Set X, T.IsOpen U ∧ E ⊆ U ∧ s = μ U } <
        finite (rE + ε / 4) (by linarith) := by
      rw [← hR.2.1 E hE, hEqE]; show rE < rE + ε / 4; linarith
    obtain ⟨_, ⟨U, hUo, hEU, rfl⟩, hU_bound⟩ := exists_lt_of_nnInf_lt hU_lt
    have hU_mem : U ∈ (TINT_DEF_00061_borelSigmaTop T).sets := isOpen_mem_borelSigmaTop T hUo
    have hU_fin : μ U < posInf := lt_trans hU_bound (finite_lt_posInf _ _)
    obtain ⟨rU, hrU, hEqU⟩ := (lt_posInf_iff_exists_finite (μ U)).mp hU_fin
    have hrU_lt : rU < rE + ε / 4 := by rw [hEqU] at hU_bound; exact hU_bound
    have hUE_mem : U \ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
      (TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_mem hE
    have hU_split := (TINT_PRO_00026_mono_and_sdiff μ hE hU_mem hEU).1
    have hUE_fin : μ (U \ E) < posInf := by
      have hle : μ (U \ E) ≤ μ U := by rw [hU_split]; exact le_add_left _ _
      exact lt_of_le_of_lt hle hU_fin
    obtain ⟨rUE, hrUE, hEqUE⟩ := (lt_posInf_iff_exists_finite (μ (U \ E))).mp hUE_fin
    have hrUE_eq : rU = rE + rUE := by
      rw [hEqU, hEqE, hEqUE, finite_add_finite] at hU_split
      exact finite.inj hU_split
    have hrUE_lt : rUE < ε / 4 := by linarith
    -- 2. Abierto `V ⊇ U \ E` con `μ(V) < μ(U \ E) + ε/4 < ε/2`
    have hV_lt : TINT_PRO_00023_nnInf { s | ∃ V : Set X, T.IsOpen V ∧ U \ E ⊆ V ∧ s = μ V } <
        finite (rUE + ε / 4) (by linarith) := by
      rw [← hR.2.1 (U \ E) hUE_mem, hEqUE]; show rUE < rUE + ε / 4; linarith
    obtain ⟨_, ⟨V, hVo, hUEV, rfl⟩, hV_bound⟩ := exists_lt_of_nnInf_lt hV_lt
    have hV_mem : V ∈ (TINT_DEF_00061_borelSigmaTop T).sets := isOpen_mem_borelSigmaTop T hVo
    have hV_fin : μ V < posInf := lt_trans hV_bound (finite_lt_posInf _ _)
    obtain ⟨rV, hrV, hEqV⟩ := (lt_posInf_iff_exists_finite (μ V)).mp hV_fin
    have hrV_lt : rV < ε / 2 := by
      have : rV < rUE + ε / 4 := by rw [hEqV] at hV_bound; exact hV_bound
      linarith
    -- 3. Compacto `K₀ ⊆ U` con `μ(U \ K₀) < ε/4`
    have hK₀_ex : ∃ K₀ : Set X, TINT_DEF_00060_IsCompact T K₀ ∧ K₀ ⊆ U ∧
        μ (U \ K₀) < finite (ε / 4) (by linarith) := by
      by_cases hrU0 : rU < ε / 4
      · refine ⟨∅, isCompact_empty T, Set.empty_subset U, ?_⟩
        rw [Set.sdiff_empty, hEqU]; exact hrU0
      · push Not at hrU0
        have hlt_sup : finite (rU - ε / 4) (by linarith) <
            TINT_PRO_00023_nnSup { s | ∃ K : Set X, TINT_DEF_00060_IsCompact T K ∧ K ⊆ U ∧ s = μ K } := by
          rw [← hR.2.2 U hUo, hEqU]; show rU - ε / 4 < rU; linarith
        obtain ⟨_, ⟨K₀, hK₀c, hK₀U, rfl⟩, hK₀_gt⟩ := exists_lt_of_lt_nnSup hlt_sup
        have hK₀_mem := isCompact_mem_borelSigmaTop T hLCH.1 hK₀c
        have hK₀_fin : μ K₀ < posInf := hR.1 K₀ hK₀c
        obtain ⟨rK₀, hrK₀, hEqK₀⟩ := (lt_posInf_iff_exists_finite (μ K₀)).mp hK₀_fin
        have hsp := (TINT_PRO_00026_mono_and_sdiff μ hK₀_mem hU_mem hK₀U).1
        have hUK₀_fin : μ (U \ K₀) < posInf := by
          have hle : μ (U \ K₀) ≤ μ U := by rw [hsp]; exact le_add_left _ _
          exact lt_of_le_of_lt hle hU_fin
        obtain ⟨rUK₀, hrUK₀, hEqUK₀⟩ := (lt_posInf_iff_exists_finite (μ (U \ K₀))).mp hUK₀_fin
        have hsum : rU = rK₀ + rUK₀ := by
          rw [hEqU, hEqK₀, hEqUK₀, finite_add_finite] at hsp; exact finite.inj hsp
        have hrK₀_gt : rU - ε / 4 < rK₀ := by rw [hEqK₀] at hK₀_gt; exact hK₀_gt
        refine ⟨K₀, hK₀c, hK₀U, ?_⟩
        rw [hEqUK₀]; show rUK₀ < ε / 4; linarith
    obtain ⟨K₀, hK₀c, hK₀U, hUK₀_lt⟩ := hK₀_ex
    -- 4. `K := K₀ \ V` compacto contenido en `E` con `U \ K ⊆ (U \ K₀) ∪ V`
    let K : Set X := K₀ \ V
    have hKc : TINT_DEF_00060_IsCompact T K :=
      (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hK₀c
        (isClosed_inter T ((TINT_PRO_00070_compact_closed_and_extrema T).1 hLCH.1 hK₀c)
          (isClosed_compl_of_isOpen T hVo)) Set.sdiff_subset
    have hKE : K ⊆ E := by
      intro x ⟨hxK₀, hxnotV⟩
      by_contra hxnotE
      exact hxnotV (hUEV ⟨hK₀U hxK₀, hxnotE⟩)
    have hsub : U \ K ⊆ (U \ K₀) ∪ V := by
      intro x ⟨hxU, hxnotK⟩
      by_cases hxV : x ∈ V
      · exact Or.inr hxV
      · left; exact ⟨hxU, fun hxK₀ => hxnotK ⟨hxK₀, hxV⟩⟩
    have hK_mem := isCompact_mem_borelSigmaTop T hLCH.1 hKc
    have hK₀_mem := isCompact_mem_borelSigmaTop T hLCH.1 hK₀c
    have hUK_le : μ (U \ K) ≤ μ (U \ K₀) + μ V := by
      have h1 := (TINT_PRO_00026_mono_and_sdiff μ
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_mem hK_mem)
        ((TINT_DEF_00061_borelSigmaTop T).union_mem
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_mem hK₀_mem) hV_mem) hsub).2.1
      exact h1.trans (measure_union_le μ ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_mem hK₀_mem) hV_mem)
    have hUK₀_fin : μ (U \ K₀) < posInf := lt_trans hUK₀_lt (finite_lt_posInf _ _)
    obtain ⟨rUK₀, hrUK₀, hEqUK₀⟩ := (lt_posInf_iff_exists_finite (μ (U \ K₀))).mp hUK₀_fin
    have hrUK₀_lt : rUK₀ < ε / 4 := by rw [hEqUK₀] at hUK₀_lt; exact hUK₀_lt
    have hbound : μ (U \ K) < ofReal ε := by
      rw [ofReal_of_nonneg (le_of_lt hε)]
      refine lt_of_le_of_lt hUK_le ?_
      rw [hEqUK₀, hEqV, finite_add_finite]
      show rUK₀ + rV < ε
      linarith
    exact ⟨K, U, hKc, hUo, hKE, hEU, hbound⟩
  have hfin_inner : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, μ E < posInf →
      TINT_DEF_00061_IsInnerRegular T μ E := by
    intro E hE hEfin
    refine isInnerRegular_of_forall_lt T hLCH.1 μ hE fun s hs => ?_
    obtain ⟨rE, hrE, hEqE⟩ := (lt_posInf_iff_exists_finite (μ E)).mp hEfin
    obtain ⟨rs, hrs, hEqs⟩ := (lt_posInf_iff_exists_finite s).mp (lt_trans hs hEfin)
    have hgap : 0 < rE - rs := by rw [hEqs, hEqE] at hs; exact sub_pos.mpr hs
    obtain ⟨K, U, hKc, hUo, hKE, hEU, hUK_lt⟩ := hfin_sand E hE hEfin (rE - rs) hgap
    have hK_mem := isCompact_mem_borelSigmaTop T hLCH.1 hKc
    have hU_mem := isOpen_mem_borelSigmaTop T hUo
    have hEK_le : μ (E \ K) ≤ μ (U \ K) :=
      (TINT_PRO_00026_mono_and_sdiff μ
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hE hK_mem)
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_mem hK_mem)
        (Set.sdiff_subset_sdiff_left hEU)).2.1
    have hEK_lt : μ (E \ K) < finite (rE - rs) (le_of_lt hgap) := by
      rw [ofReal_of_nonneg (le_of_lt hgap)] at hUK_lt
      exact lt_of_le_of_lt hEK_le hUK_lt
    obtain ⟨rEK, hrEK, hEqEK⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hEK_lt (finite_lt_posInf _ _))
    obtain ⟨rK, hrK, hEqK⟩ := (lt_posInf_iff_exists_finite (μ K)).mp (hR.1 K hKc)
    have hsp := (TINT_PRO_00026_mono_and_sdiff μ hK_mem hE hKE).1
    have hsum : rE = rK + rEK := by
      rw [hEqE, hEqK, hEqEK, finite_add_finite] at hsp; exact finite.inj hsp
    have hrEK_lt : rEK < rE - rs := by rw [hEqEK] at hEK_lt; exact hEK_lt
    exact ⟨K, hKc, hKE, by rw [hEqs, hEqK]; show rs < rK; linarith⟩
  refine ⟨fun E hE hEfin => ⟨hfin_inner E hE hEfin, hfin_sand E hE hEfin⟩, ?_⟩
  intro E hE ⟨Eseq, hEseq_m, hEseq_u, hEseq_fin⟩
  let F : ℕ → Set X := fun N => ⋃ n ∈ Finset.range (N + 1), Eseq n
  have hF_mem : ∀ N, F N ∈ (TINT_DEF_00061_borelSigmaTop T).sets := fun N =>
    (TINT_DEF_00061_borelSigmaTop T).biUnion_finset_mem _ _ fun n _ => hEseq_m n
  have hF_mono : Monotone F := by
    intro a b hab x hx
    obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn)
      (Nat.succ_le_succ hab)), hxn⟩
  have hF_un : (⋃ N, F N) = E := by
    rw [← hEseq_u]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, F]
    constructor
    · rintro ⟨_, n, _, hxn⟩; exact ⟨n, hxn⟩
    · rintro ⟨n, hxn⟩; exact ⟨n, n, Nat.lt_succ_self n, hxn⟩
  have hF_fin : ∀ N, μ (F N) < posInf := by
    intro N
    induction N with
    | zero =>
      have h0 : F 0 = Eseq 0 := by ext x; simp [F]
      rw [h0]; exact hEseq_fin 0
    | succ N ih =>
      have hEq : F (N + 1) = F N ∪ Eseq (N + 1) := by
        ext x; simp only [F, Set.mem_iUnion, Finset.mem_range, Set.mem_union]
        constructor
        · rintro ⟨n, hn, hxn⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | rfl
          · exact Or.inl ⟨n, h, hxn⟩
          · exact Or.inr hxn
        · rintro (⟨n, hn, hxn⟩ | hxn)
          · exact ⟨n, Nat.lt_succ_of_lt hn, hxn⟩
          · exact ⟨N + 1, Nat.lt_succ_self _, hxn⟩
      rw [hEq]
      have hle := measure_union_le μ (hF_mem N) (hEseq_m (N + 1))
      obtain ⟨r1, hr1, h1⟩ := (lt_posInf_iff_exists_finite _).mp ih
      obtain ⟨r2, hr2, h2⟩ := (lt_posInf_iff_exists_finite _).mp (hEseq_fin (N + 1))
      rw [h1, h2, finite_add_finite] at hle
      exact lt_of_le_of_lt hle (finite_lt_posInf _ _)
  have hcont := TINT_PRO_00026_continuity_from_below μ F hF_mem hF_mono
  rw [hF_un] at hcont
  refine isInnerRegular_of_forall_lt T hLCH.1 μ hE fun s hs => ?_
  rw [hcont] at hs
  obtain ⟨_, ⟨N, rfl⟩, hsN⟩ := exists_lt_of_lt_nnSup hs
  have hFN_sub : F N ⊆ E := hF_un ▸ Set.subset_iUnion F N
  have hFN_inner := hfin_inner (F N) (hF_mem N) (hF_fin N)
  dsimp only at hsN
  rw [hFN_inner] at hsN
  obtain ⟨_, ⟨K, hKc, hKF, rfl⟩, hsK⟩ := exists_lt_of_lt_nnSup hsN
  exact ⟨K, hKc, hKF.trans hFN_sub, hsK⟩

/-- `TINT-PRO-00072` (Parte 2): Lema de Dini topológico en compactos de un espacio topológico
arbitrario. -/
theorem TINT_PRO_00072_topological_dini {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {K : Set X} (hK : TINT_DEF_00060_IsCompact T K)
    (f : ℕ → X → ℝ)
    (hcont : ∀ n, TINT_DEF_00060_IsContinuousReal T (f n))
    (hdec : ∀ n x, x ∈ K → f (n + 1) x ≤ f n x)
    (hnn : ∀ n x, x ∈ K → 0 ≤ f n x)
    (hzero : ∀ x ∈ K, Tendsto (fun n => f n x) atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, f n x < ε := by
  intro ε hε
  have hanti : ∀ x ∈ K, Antitone (fun n => f n x) := fun x hx =>
    antitone_nat_of_succ_le (fun n => hdec n x hx)
  let U : ℕ → Set X := fun n => f n ⁻¹' { z : ℝ | z < ε }
  have hUo : ∀ n, T.IsOpen (U n) := fun n => hcont n _ (isRealOpen_Iio ε)
  have hcov : K ⊆ ⋃ n : ℕ, U n := by
    intro x hxK
    have hev := (Metric.tendsto_atTop.mp (hzero x hxK)) ε hε
    obtain ⟨n, hn⟩ := hev
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hd := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n x hxK)] at hd
    exact hd
  obtain ⟨F, hFcov⟩ := isCompact_indexed_cover T hK U hUo hcov
  let N : ℕ := if hFne : F.Nonempty then F.max' hFne else 0
  refine ⟨N, fun n hn x hxK => ?_⟩
  obtain ⟨m, hmF, hxm⟩ := Set.mem_iUnion₂.mp (hFcov hxK)
  have hmN : m ≤ N := by
    have hFne : F.Nonempty := ⟨m, hmF⟩
    dsimp only [N]; rw [dif_pos hFne]; exact Finset.le_max' F m hmF
  have hle : f n x ≤ f m x := hanti x hxK (le_trans hmN hn)
  exact lt_of_le_of_lt hle hxm

/-- `TINT-PRO-00072` (Parte 3): `C_c(X)` es retículo vectorial elemental con condición de Stone,
y toda medida de Borel que satisface `(R1)` induce un sistema elemental de Daniell `(C_c(X), ∫ · dμ)`. -/
theorem TINT_PRO_00072_cc_daniell_stone_bridge {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) :
    (∃ E : TINT_DEF_00056_ElementaryLattice X,
      E.carrier = { f : X → ℝ | TINT_DEF_00060_IsCc T f } ∧
      TINT_DEF_00059_SatisfiesStone E) ∧
    (∀ μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T),
      (∀ K : Set X, TINT_DEF_00060_IsCompact T K → μ K < posInf) →
      (∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → L1IntegrableR μ f) ∧
      ∃ D : TINT_DEF_00056_DaniellSystem X,
        D.lattice.carrier = { f : X → ℝ | TINT_DEF_00060_IsCc T f } ∧
        TINT_DEF_00059_SatisfiesStone D.lattice ∧
        ∀ f : X → ℝ, D.integral f = l1IntegralR μ f) := by
  have hzero_cc : TINT_DEF_00060_IsCc T (fun _ : X => (0 : ℝ)) := by
    refine ⟨isContinuousReal_const T 0, ?_⟩
    have hEq : TINT_DEF_00060_supp T (fun _ : X => (0 : ℝ)) = ∅ := by
      unfold TINT_DEF_00060_supp
      simpa using closure_eq_of_isClosed T (isClosed_empty T)
    rw [hEq]; exact isCompact_empty T
  let E : TINT_DEF_00056_ElementaryLattice X := {
    carrier := { f : X → ℝ | TINT_DEF_00060_IsCc T f }
    nonempty := ⟨fun _ => 0, hzero_cc⟩
    linear_mem := fun {f g} hf hg α β => by
      refine ⟨isContinuousReal_add T (isContinuousReal_smul T hf.1 α) (isContinuousReal_smul T hg.1 β), ?_⟩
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
    sup_mem := fun {f g} hf hg => by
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
    inf_mem := fun {f g} hf hg => by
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
  }
  have hStone : TINT_DEF_00059_SatisfiesStone E := by
    intro f hf
    refine ⟨isContinuousReal_min T hf.1 (isContinuousReal_const T 1), ?_⟩
    have hsub : TINT_DEF_00060_supp T (fun x => min (f x) 1) ⊆ TINT_DEF_00060_supp T f := by
      refine closure_mono T fun x hx => ?_
      intro hfx; apply hx; simp [hfx]
    exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hf.2 (isClosed_closure T _) hsub
  refine ⟨⟨E, rfl, hStone⟩, ?_⟩
  intro μ hR1
  have hL1_of_cc : ∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → L1IntegrableR μ f := by
    intro f hf
    rw [L1IntegrableR, TINT_DEF_00028_l1Integrable_iff_abs]
    have hmeas : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00061_borelSigmaTop T) (ofRealFun f) := by
      intro a
      have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < ofRealFun f x } =
          f ⁻¹' { z : ℝ | a < z } := by ext x; rfl
      rw [hEq]
      exact isOpen_mem_borelSigmaTop T (hf.1 _ (isRealOpen_Ioi a))
    refine ⟨hmeas, ?_⟩
    let K := TINT_DEF_00060_supp T f
    by_cases hKne : K.Nonempty
    · obtain ⟨_, ⟨x_max, hxmK, hxmax⟩⟩ :=
        (TINT_PRO_00070_compact_closed_and_extrema T).2.2 hf.2 hKne (isContinuousReal_abs T hf.1)
      let M : ℝ := |f x_max|
      have hMnn : 0 ≤ M := abs_nonneg _
      have hK_mem := isCompact_mem_borelSigmaTop T hLCH.1 hf.2
      have hdom : ∀ x, extAbs (ofRealFun f x) ≤
          TINT_DEF_00015_NNExtReal.ofReal M * TINT_DEF_00024_nnIndicator K x := by
        intro x
        dsimp only [ofRealFun]
        rw [Chapter6.DominatedConvergence.extAbs_finite]
        by_cases hxK : x ∈ K
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hxK, mul_one]
          rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hMnn]
          exact hxmax x hxK
        · have hfx0 : f x = 0 := by by_contra hne; exact hxK (subset_closure T _ hne)
          rw [hfx0, abs_zero, ofReal_of_nonneg le_rfl, ← zero_def]
          exact zero_le _
      have hle_int := (TINT_PRO_00032_mono_homog_null μ
        (fun x => extAbs (ofRealFun f x))
        (fun x => ofReal M * TINT_DEF_00024_nnIndicator K x)).1 hdom
      have hK_ind : TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator K) = μ K := by
        let sK : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop T) :=
          { toFun := TINT_DEF_00024_indicator K
            nonneg := fun x => by unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num
            finite_range := by
              refine Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) ?_
              rintro _ ⟨x, rfl⟩; unfold TINT_DEF_00024_indicator; split_ifs <;> simp
            measurable := realMeasurable_indicator hK_mem }
        have hEqs : TINT_DEF_00024_nnIndicator K = sK.toNNFun := by
          funext x
          dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_SimpleNNFun.toNNFun, sK,
            TINT_DEF_00024_indicator]
          split_ifs <;> rfl
        rw [hEqs, TINT_PRO_00032_consistent_simple μ sK]
        rw [TINT_PRO_00031_repr_independent μ sK ({0} : Finset ℕ) (fun _ => 1) (fun _ => K)
          (fun _ _ => zero_le_one) (fun _ _ => hK_mem)
          (fun x => by simp [sK, TINT_DEF_00024_indicator])]
        rw [Finset.sum_singleton, ofReal_of_nonneg zero_le_one]
        change (1 : TINT_DEF_00015_NNExtReal) * μ K = μ K
        exact one_mul _
      have hK_int : TINT_DEF_00026_nnIntegral μ
          (fun x => ofReal M * TINT_DEF_00024_nnIndicator K x) = ofReal M * μ K := by
        rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator K)
          (TINT_DEF_00024_nnIndicator K)).2.2.1 M hMnn, hK_ind]
      rw [hK_int] at hle_int
      obtain ⟨rK, hrK, hEqK⟩ := (lt_posInf_iff_exists_finite (μ K)).mp (hR1 K hf.2)
      rw [hEqK, ofReal_of_nonneg hMnn, finite_mul_finite] at hle_int
      exact lt_of_le_of_lt hle_int (finite_lt_posInf _ _)
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      have hf0 : ∀ x, f x = 0 := fun x => by
        by_contra hne
        have : x ∈ K := subset_closure T _ hne
        rw [hKne] at this; exact this
      have h0 : (fun x => extAbs (ofRealFun f x)) = fun _ => ofReal 0 * (0 : TINT_DEF_00015_NNExtReal) := by
        funext x
        dsimp only [ofRealFun]
        rw [hf0 x, Chapter6.DominatedConvergence.extAbs_finite, abs_zero, ofReal_of_nonneg le_rfl]
        change (0 : TINT_DEF_00015_NNExtReal) = 0 * 0
        rw [zero_mul]
      rw [h0, (TINT_PRO_00032_mono_homog_null μ (fun _ => 0) (fun _ => 0)).2.2.1 0 le_rfl,
        ofReal_of_nonneg le_rfl]
      change (0 : TINT_DEF_00015_NNExtReal) * _ < posInf
      rw [zero_mul, zero_def]
      exact finite_lt_posInf 0 le_rfl
  obtain ⟨D_L1, hD_car, hD_int⟩ := TINT_EXA_00008_lebesgue_model μ
  refine ⟨hL1_of_cc, ?_⟩
  refine ⟨{
    lattice := E
    integral := l1IntegralR μ
    d1_linear := fun {f g} hf hg α β => by
      have hf' : f ∈ D_L1.lattice.carrier := hD_car ▸ hL1_of_cc f hf
      have hg' : g ∈ D_L1.lattice.carrier := hD_car ▸ hL1_of_cc g hg
      have h := D_L1.d1_linear hf' hg' α β
      simpa [hD_int] using h
    d2_pos := fun {f} hf hnn => by
      have hf' : f ∈ D_L1.lattice.carrier := hD_car ▸ hL1_of_cc f hf
      have h := D_L1.d2_pos hf' hnn
      simpa [hD_int] using h
    d3_mono_zero := fun fseq hfseq hdec hnn hlim => by
      have hfseq' : ∀ n, fseq n ∈ D_L1.lattice.carrier := fun n =>
        hD_car ▸ hL1_of_cc (fseq n) (hfseq n)
      have h := D_L1.d3_mono_zero fseq hfseq' hdec hnn hlim
      simpa [hD_int] using h
  }, rfl, hStone, fun _ => rfl⟩

/-! ### `TINT-THM-00085` (§16.3.3, `AC_omega`): Automaticidad de Radon en LCH segundo-numerables -/

/-- `TINT-THM-00085` (Parte 1): En todo espacio LCH segundo-numerable no vacío existe una
exhaustación creciente de abiertos precompactos `cl(W_m) ⊆ W_{m+1}` con `⋃ W_m = X`; en
particular `X` es `σ`-compacto y todo abierto es `K_σ`. -/
theorem TINT_THM_00085_secondCountable_exhaustion {X : Type*} [Nonempty X]
    (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) (h2nd : TINT_DEF_00060_IsSecondCountable T) :
    (∃ W : ℕ → Set X,
      (∀ m, TINT_DEF_00060_IsPrecompact T (W m)) ∧
      (∀ m, TINT_DEF_00060_closure T (W m) ⊆ W (m + 1)) ∧
      (⋃ m, W m) = Set.univ) ∧
    TINT_DEF_00060_IsSigmaCompact T ∧
    (∀ U : Set X, T.IsOpen U →
      ∃ K : ℕ → Set X, (∀ n, TINT_DEF_00060_IsCompact T (K n)) ∧ (⋃ n, K n) = U) := by
  classical
  obtain ⟨B, hBo, hBbase⟩ := h2nd
  -- Subbase numerable de abiertos precompactos `G_k := if cl(B_k) compacto then B_k else ∅`
  let G : ℕ → Set X := fun k => if TINT_DEF_00060_IsCompact T (TINT_DEF_00060_closure T (B k)) then B k else ∅
  have hG_pre : ∀ k, TINT_DEF_00060_IsPrecompact T (G k) := fun k => by
    dsimp only [G]
    split_ifs with hc
    · exact ⟨hBo k, hc⟩
    · refine ⟨T.isOpen_empty, ?_⟩
      rw [closure_eq_of_isClosed T (isClosed_empty T)]
      exact isCompact_empty T
  have hG_base : ∀ U : Set X, T.IsOpen U → ∀ x ∈ U, ∃ k : ℕ, x ∈ G k ∧ TINT_DEF_00060_closure T (G k) ⊆ U := by
    intro U hUo x hxU
    obtain ⟨V, hVpre, hxV, hclVU⟩ :=
      TINT_PRO_00070_precompact_between T hLCH (isCompact_singleton T x) hUo
        (Set.singleton_subset_iff.mpr hxU)
    obtain ⟨k, hxk, hBkV⟩ := hBbase V hVpre.1 x (hxV (Set.mem_singleton x))
    have hclBk_sub : TINT_DEF_00060_closure T (B k) ⊆ TINT_DEF_00060_closure T V :=
      closure_mono T hBkV
    have hclBk_comp : TINT_DEF_00060_IsCompact T (TINT_DEF_00060_closure T (B k)) :=
      (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hVpre.2 (isClosed_closure T _) hclBk_sub
    refine ⟨k, ?_, ?_⟩
    · dsimp only [G]; rw [if_pos hclBk_comp]; exact hxk
    · dsimp only [G]; rw [if_pos hclBk_comp]; exact hclBk_sub.trans hclVU
  have hG_univ : (⋃ k, G k) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hxk, _⟩ := hG_base Set.univ T.isOpen_univ x trivial
    exact ⟨k, hxk⟩
  -- Recursión determinista: `W 0 := G 0`, `W (m + 1) := G (m + 1) ∪ ⋃_{k ≤ N_m} G k`
  have hstep : ∀ (W : Set X), TINT_DEF_00060_IsPrecompact T W → ∀ m : ℕ,
      ∃ W' : Set X, TINT_DEF_00060_IsPrecompact T W' ∧
        TINT_DEF_00060_closure T W ⊆ W' ∧ G (m + 1) ⊆ W' := by
    intro W hWpre m
    have hcov : TINT_DEF_00060_closure T W ⊆ ⋃ k, G k := by rw [hG_univ]; exact Set.subset_univ _
    obtain ⟨F, hFcov⟩ := isCompact_indexed_cover T hWpre.2 G (fun k => (hG_pre k).1) hcov
    let F' : Finset ℕ := insert (m + 1) F
    let W' : Set X := ⋃ k ∈ F', G k
    have hW'_open : T.IsOpen W' := isOpen_finset_biUnion T F' (fun k _ => (hG_pre k).1)
    have hW'_cl_comp : TINT_DEF_00060_IsCompact T (TINT_DEF_00060_closure T W') := by
      dsimp only [W']
      rw [closure_finset_biUnion]
      exact isCompact_finset_biUnion T F' (fun k _ => (hG_pre k).2)
    refine ⟨W', ⟨hW'_open, hW'_cl_comp⟩, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.mp (hFcov hx)
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_insert_of_mem hkF, hxk⟩
    · exact Set.mem_iUnion₂.mpr ⟨m + 1, Finset.mem_insert_self _ _, hx⟩
  let Wpair : ℕ → { S : Set X // TINT_DEF_00060_IsPrecompact T S } :=
    Nat.rec ⟨G 0, hG_pre 0⟩ fun m prev =>
      ⟨(hstep prev.1 prev.2 m).choose, (hstep prev.1 prev.2 m).choose_spec.1⟩
  let W : ℕ → Set X := fun m => (Wpair m).1
  have hW_pre : ∀ m, TINT_DEF_00060_IsPrecompact T (W m) := fun m => (Wpair m).2
  have hW_inc : ∀ m, TINT_DEF_00060_closure T (W m) ⊆ W (m + 1) := fun m =>
    (hstep (Wpair m).1 (Wpair m).2 m).choose_spec.2.1
  have hG_sub_W : ∀ m, G m ⊆ W m := by
    intro m
    cases m with
    | zero => exact Set.Subset.rfl
    | succ m => exact (hstep (Wpair m).1 (Wpair m).2 m).choose_spec.2.2
  have hW_univ : (⋃ m, W m) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hxk, _⟩ := hG_base Set.univ T.isOpen_univ x trivial
    exact ⟨k, hG_sub_W k hxk⟩
  have hsigma : TINT_DEF_00060_IsSigmaCompact T := by
    refine ⟨fun m => TINT_DEF_00060_closure T (W m), fun m => (hW_pre m).2, ?_⟩
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hW_univ.symm ▸ Set.mem_univ x)
    exact ⟨m, subset_closure T _ hxm⟩
  have hopen_ksigma : ∀ U : Set X, T.IsOpen U →
      ∃ K : ℕ → Set X, (∀ n, TINT_DEF_00060_IsCompact T (K n)) ∧ (⋃ n, K n) = U := by
    intro U hUo
    let K : ℕ → Set X := fun k =>
      if TINT_DEF_00060_closure T (G k) ⊆ U then TINT_DEF_00060_closure T (G k) else ∅
    refine ⟨K, fun k => by dsimp only [K]; split_ifs; exact (hG_pre k).2; exact isCompact_empty T, ?_⟩
    ext x
    simp only [Set.mem_iUnion, K]
    constructor
    · rintro ⟨k, hxk⟩
      split_ifs at hxk with hsub
      · exact hsub hxk
      · exact False.elim hxk
    · intro hxU
      obtain ⟨k, hxk, hclsub⟩ := hG_base U hUo x hxU
      exact ⟨k, by rw [if_pos hclsub]; exact subset_closure T _ hxk⟩
  exact ⟨⟨W, hW_pre, hW_inc, hW_univ⟩, hsigma, hopen_ksigma⟩

/-- `TINT-THM-00085` (Parte 2, `AC_omega`): Toda medida de Borel finita en compactos sobre un
espacio LCH segundo-numerable es automáticamente `σ`-finita, medida de Radon y regular
interiormente en **todo** conjunto de Borel. -/
theorem TINT_THM_00085_secondCountable_auto_radon {X : Type*} [Nonempty X]
    (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) (h2nd : TINT_DEF_00060_IsSecondCountable T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR1 : ∀ K : Set X, TINT_DEF_00060_IsCompact T K → μ K < posInf) :
    TINT_DEF_00020_IsSigmaFinite μ ∧
    TINT_DEF_00061_IsRadonMeasure T μ ∧
    (∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, TINT_DEF_00061_IsInnerRegular T μ E) := by
  classical
  obtain ⟨⟨W, hW_pre, hW_inc, hW_univ⟩, _, hopen_ksigma⟩ :=
    TINT_THM_00085_secondCountable_exhaustion T hLCH h2nd
  have hclW_mem : ∀ m, TINT_DEF_00060_closure T (W m) ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
    fun m => isClosed_mem_borelSigmaTop T (isClosed_closure T _)
  have hclW_univ : (⋃ m, TINT_DEF_00060_closure T (W m)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hW_univ.symm ▸ Set.mem_univ x)
    exact ⟨m, subset_closure T _ hxm⟩
  have hsigmaFin : TINT_DEF_00020_IsSigmaFinite μ :=
    ⟨fun m => TINT_DEF_00060_closure T (W m), hclW_mem, hclW_univ, fun m => hR1 _ (hW_pre m).2⟩
  -- Paso A: Para toda medida de Borel finita `ν` sobre `X`, todo `E ∈ ℬ(X)` posee `F ⊆ E ⊆ U`
  -- con `F` cerrado, `U` abierto y `ν(U \ F) < ε` (y de hecho con `K` compacto).
  have hfinite_sand : ∀ (ν : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T)),
      TINT_DEF_00020_IsFinite ν →
      ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, ∀ ε : ℝ, 0 < ε →
        ∃ K U : Set X, TINT_DEF_00060_IsCompact T K ∧ T.IsOpen U ∧
          K ⊆ E ∧ E ⊆ U ∧ ν (U \ K) < ofReal ε := by
    intro ν hνfin
    let Rsets : Set (Set X) :=
      { E ∈ (TINT_DEF_00061_borelSigmaTop T).sets |
          ∀ ε : ℝ, 0 < ε → ∃ F U : Set X, TINT_DEF_00060_IsClosed T F ∧ T.IsOpen U ∧
            F ⊆ E ∧ E ⊆ U ∧ ν (U \ F) < ofReal ε }
    let hR_sigma : TINT_DEF_00017_SigmaAlgebra X := {
      sets := Rsets
      univ_mem := ⟨(TINT_DEF_00061_borelSigmaTop T).univ_mem, fun ε hε =>
        ⟨Set.univ, Set.univ, isClosed_univ T, T.isOpen_univ, Set.Subset.rfl, Set.Subset.rfl,
          by rw [Set.sdiff_self, ν.empty, ofReal_of_nonneg (le_of_lt hε)]; exact hε⟩⟩
      compl_mem := by
        rintro E ⟨hEb, hEap⟩
        refine ⟨(TINT_DEF_00061_borelSigmaTop T).compl_mem hEb, fun ε hε => ?_⟩
        obtain ⟨F, U, hFc, hUo, hFE, hEU, hlt⟩ := hEap ε hε
        refine ⟨Uᶜ, Fᶜ, isClosed_compl_of_isOpen T hUo, hFc, Set.compl_subset_compl.mpr hEU,
          Set.compl_subset_compl.mpr hFE, ?_⟩
        have hEq : Fᶜ \ Uᶜ = U \ F := by ext x; simp [and_comm]
        rwa [hEq]
      iUnion_mem := by
        intro Eseq hEseq
        refine ⟨(TINT_DEF_00061_borelSigmaTop T).iUnion_mem Eseq (fun n => (hEseq n).1), fun ε hε => ?_⟩
        -- Uso explícito de `AC_omega`
        have hex : ∀ n : ℕ, ∃ FU : Set X × Set X,
            TINT_DEF_00060_IsClosed T FU.1 ∧ T.IsOpen FU.2 ∧
            FU.1 ⊆ Eseq n ∧ Eseq n ⊆ FU.2 ∧
            ν (FU.2 \ FU.1) < ofReal (ε * (1 / 2 : ℝ) ^ (n + 2)) := fun n => by
          obtain ⟨F, U, hFc, hUo, hFE, hEU, hlt⟩ := (hEseq n).2 (ε * (1 / 2 : ℝ) ^ (n + 2)) (by positivity)
          exact ⟨(F, U), hFc, hUo, hFE, hEU, hlt⟩
        let Fn : ℕ → Set X := fun n => (hex n).choose.1
        let Un : ℕ → Set X := fun n => (hex n).choose.2
        have hFn_c : ∀ n, TINT_DEF_00060_IsClosed T (Fn n) := fun n => (hex n).choose_spec.1
        have hUn_o : ∀ n, T.IsOpen (Un n) := fun n => (hex n).choose_spec.2.1
        have hFn_sub : ∀ n, Fn n ⊆ Eseq n := fun n => (hex n).choose_spec.2.2.1
        have hUn_sup : ∀ n, Eseq n ⊆ Un n := fun n => (hex n).choose_spec.2.2.2.1
        have hdiff_lt : ∀ n, ν (Un n \ Fn n) < ofReal (ε * (1 / 2 : ℝ) ^ (n + 2)) :=
          fun n => (hex n).choose_spec.2.2.2.2
        let U : Set X := ⋃ n, Un n
        let S : Set X := ⋃ n, Fn n
        let SN : ℕ → Set X := fun N => ⋃ n ∈ Finset.range (N + 1), Fn n
        have hUo : T.IsOpen U := isOpen_iUnion T hUn_o
        have hU_mem := isOpen_mem_borelSigmaTop T hUo
        have hFn_mem : ∀ n, Fn n ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
          fun n => isClosed_mem_borelSigmaTop T (hFn_c n)
        have hUn_mem : ∀ n, Un n ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
          fun n => isOpen_mem_borelSigmaTop T (hUn_o n)
        have hS_mem : S ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
          (TINT_DEF_00061_borelSigmaTop T).iUnion_mem Fn hFn_mem
        have hSN_c : ∀ N, TINT_DEF_00060_IsClosed T (SN N) := fun N => by
          unfold SN
          induction Finset.range (N + 1) using Finset.induction_on with
          | empty => simpa using isClosed_empty T
          | @insert a s _ ih =>
            have h1 : (⋃ n ∈ insert a s, Fn n) = Fn a ∪ ⋃ n ∈ s, Fn n := by ext x; simp
            rw [h1]; exact isClosed_union T (hFn_c a) ih
        have hSN_mem : ∀ N, SN N ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
          fun N => isClosed_mem_borelSigmaTop T (hSN_c N)
        have hSN_mono : Monotone SN := by
          intro a b hab x hx
          obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hx
          exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.succ_le_succ hab)), hxn⟩
        have hSN_un : (⋃ N, SN N) = S := by
          ext x; simp only [SN, S, Set.mem_iUnion, Finset.mem_range]
          constructor
          · rintro ⟨_, n, _, hxn⟩; exact ⟨n, hxn⟩
          · rintro ⟨n, hxn⟩; exact ⟨n, n, Nat.lt_succ_self n, hxn⟩
        -- `ν(U \ S) ≤ ∑_n ν(Un n \ Fn n) ≤ ε/2`
        have hUS_sub : U \ S ⊆ ⋃ n, (Un n \ Fn n) := by
          intro x ⟨hxU, hxnotS⟩
          obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxU
          exact Set.mem_iUnion.mpr ⟨n, hxn, fun hxf => hxnotS (Set.mem_iUnion.mpr ⟨n, hxf⟩)⟩
        have hUS_le : ν (U \ S) ≤ ofReal (ε / 2) := by
          have h1 := (TINT_PRO_00026_mono_and_sdiff ν
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_mem hS_mem)
            ((TINT_DEF_00061_borelSigmaTop T).iUnion_mem _ fun n =>
              (TINT_DEF_00061_borelSigmaTop T).sdiff_mem (hUn_mem n) (hFn_mem n)) hUS_sub).2.1
          have h2 := TINT_PRO_00026_countable_subadditivity ν (fun n => Un n \ Fn n)
            (fun n => (TINT_DEF_00061_borelSigmaTop T).sdiff_mem (hUn_mem n) (hFn_mem n))
          have h3 : TINT_DEF_00016_extSeries (fun n => ν (Un n \ Fn n)) ≤
              TINT_DEF_00016_extSeries (fun n => ofReal (ε * (1 / 2 : ℝ) ^ (n + 2))) :=
            TINT_THM_00022_mono (fun n => le_of_lt (hdiff_lt n))
          have hgeo : TINT_DEF_00016_extSeries (fun n => ofReal (ε * (1 / 2 : ℝ) ^ (n + 2))) =
              ofReal (ε / 2) := by
            have hhas : HasSum (fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 2)) (ε / 2) := by
              have h0 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
                have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
                norm_num at this; exact this
              have h1 := h0.mul_left (ε / 4)
              have hEq : (fun n : ℕ => ε / 4 * (1 / 2 : ℝ) ^ n) =
                  fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 2) := by
                funext n; rw [pow_add]; ring
              rw [hEq] at h1
              have hval : ε / 4 * 2 = ε / 2 := by ring
              rwa [hval] at h1
            rw [extSeries_ofReal_eq_tsum (fun n => by positivity) hhas.summable, hhas.tsum_eq]
          exact h1.trans (h2.trans (h3.trans_eq hgeo))
        -- Elegimos `N` tal que `ν(S \ SN N) < ε/2` por continuidad desde abajo
        have hS_fin : ν S < posInf :=
          lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff ν hS_mem
            (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ _)).2.1 hνfin
        obtain ⟨rS, hrS, hEqS⟩ := (lt_posInf_iff_exists_finite (ν S)).mp hS_fin
        have hcontS := TINT_PRO_00026_continuity_from_below ν SN hSN_mem hSN_mono
        rw [hSN_un] at hcontS
        have hN_ex : ∃ N : ℕ, ν (S \ SN N) < ofReal (ε / 2) := by
          by_cases hrS0 : rS < ε / 2
          · refine ⟨0, ?_⟩
            have hle : ν (S \ SN 0) ≤ ν S :=
              (TINT_PRO_00026_mono_and_sdiff ν
                ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hS_mem (hSN_mem 0)) hS_mem Set.sdiff_subset).2.1
            refine lt_of_le_of_lt hle ?_
            rw [hEqS, ofReal_of_nonneg (by linarith)]; exact hrS0
          · push Not at hrS0
            have hlt_sup : finite (rS - ε / 2) (by linarith) <
                TINT_PRO_00023_nnSup (Set.range fun N => ν (SN N)) := by
              rw [← hcontS, hEqS]; show rS - ε / 2 < rS; linarith
            obtain ⟨_, ⟨N, rfl⟩, hgt⟩ := exists_lt_of_lt_nnSup hlt_sup
            have hSN_sub : SN N ⊆ S := hSN_un ▸ Set.subset_iUnion SN N
            have hSN_fin : ν (SN N) < posInf :=
              lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff ν (hSN_mem N) hS_mem hSN_sub).2.1 hS_fin
            obtain ⟨rN, hrN, hEqN⟩ := (lt_posInf_iff_exists_finite _).mp hSN_fin
            have hsp := (TINT_PRO_00026_mono_and_sdiff ν (hSN_mem N) hS_mem hSN_sub).1
            have hdiff_fin : ν (S \ SN N) < posInf := by
              have hle : ν (S \ SN N) ≤ ν S := by rw [hsp]; exact le_add_left _ _
              exact lt_of_le_of_lt hle hS_fin
            obtain ⟨rD, hrD, hEqD⟩ := (lt_posInf_iff_exists_finite _).mp hdiff_fin
            have hsum : rS = rN + rD := by
              rw [hEqS, hEqN, hEqD, finite_add_finite] at hsp; exact finite.inj hsp
            have hrN_gt : rS - ε / 2 < rN := by dsimp only at hgt; rw [hEqN] at hgt; exact hgt
            refine ⟨N, ?_⟩
            rw [hEqD, ofReal_of_nonneg (by linarith)]; show rD < ε / 2; linarith
        obtain ⟨N, hSSN_lt⟩ := hN_ex
        have hSN_sub_S : SN N ⊆ S := hSN_un ▸ Set.subset_iUnion SN N
        have hS_sub_E : S ⊆ ⋃ n, Eseq n := fun x hx => by
          obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨n, hFn_sub n hxn⟩
        have hE_sub_U : (⋃ n, Eseq n) ⊆ U := fun x hx => by
          obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨n, hUn_sup n hxn⟩
        have hsplit : U \ SN N = (U \ S) ∪ (S \ SN N) := by
          ext x; simp only [Set.mem_sdiff, Set.mem_union]
          constructor
          · rintro ⟨hxU, hxnotN⟩
            by_cases hxS : x ∈ S
            · exact Or.inr ⟨hxS, hxnotN⟩
            · exact Or.inl ⟨hxU, hxS⟩
          · rintro (⟨hxU, hxnotS⟩ | ⟨hxS, hxnotN⟩)
            · exact ⟨hxU, fun hxN => hxnotS (hSN_sub_S hxN)⟩
            · exact ⟨hE_sub_U (hS_sub_E hxS), hxnotN⟩
        refine ⟨SN N, U, hSN_c N, hUo, hSN_sub_S.trans hS_sub_E, hE_sub_U, ?_⟩
        rw [hsplit]
        have hle1 := measure_union_le ν
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_mem hS_mem)
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hS_mem (hSN_mem N))
        have hD_fin : ν (S \ SN N) < posInf := lt_trans hSSN_lt (finite_lt_posInf _ _)
        obtain ⟨rD, hrD, hEqD⟩ := (lt_posInf_iff_exists_finite _).mp hD_fin
        have hrD_lt : rD < ε / 2 := by
          rw [hEqD, ofReal_of_nonneg (by linarith)] at hSSN_lt; exact hSSN_lt
        have hUS_fin : ν (U \ S) < posInf := lt_of_le_of_lt hUS_le (finite_lt_posInf _ _)
        obtain ⟨rUS, hrUS, hEqUS⟩ := (lt_posInf_iff_exists_finite _).mp hUS_fin
        have hrUS_le : rUS ≤ ε / 2 := by
          rw [hEqUS, ofReal_of_nonneg (by linarith)] at hUS_le; exact hUS_le
        refine lt_of_le_of_lt hle1 ?_
        rw [hEqUS, hEqD, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
        show rUS + rD < ε; linarith
    }
    -- Todo abierto `U` pertenece a `Rsets` porque `U` es `K_σ`
    have hopen_in_R : { U : Set X | T.IsOpen U } ⊆ hR_sigma.sets := by
      intro U hUo
      refine ⟨isOpen_mem_borelSigmaTop T hUo, fun ε hε => ?_⟩
      obtain ⟨Kn, hKn_c, hKn_u⟩ := hopen_ksigma U hUo
      let FN : ℕ → Set X := fun N => ⋃ n ∈ Finset.range (N + 1), Kn n
      have hFN_comp : ∀ N, TINT_DEF_00060_IsCompact T (FN N) := fun N =>
        isCompact_finset_biUnion T _ fun n _ => hKn_c n
      have hFN_closed : ∀ N, TINT_DEF_00060_IsClosed T (FN N) := fun N =>
        (TINT_PRO_00070_compact_closed_and_extrema T).1 hLCH.1 (hFN_comp N)
      have hFN_mem : ∀ N, FN N ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
        fun N => isClosed_mem_borelSigmaTop T (hFN_closed N)
      have hFN_mono : Monotone FN := by
        intro a b hab x hx
        obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.succ_le_succ hab)), hxn⟩
      have hFN_un : (⋃ N, FN N) = U := by
        rw [← hKn_u]; ext x; simp only [FN, Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro ⟨_, n, _, hxn⟩; exact ⟨n, hxn⟩
        · rintro ⟨n, hxn⟩; exact ⟨n, n, Nat.lt_succ_self n, hxn⟩
      have hU_mem := isOpen_mem_borelSigmaTop T hUo
      have hU_fin : ν U < posInf :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff ν hU_mem
          (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ _)).2.1 hνfin
      obtain ⟨rU, hrU, hEqU⟩ := (lt_posInf_iff_exists_finite (ν U)).mp hU_fin
      have hcont := TINT_PRO_00026_continuity_from_below ν FN hFN_mem hFN_mono
      rw [hFN_un] at hcont
      by_cases hrU0 : rU < ε
      · refine ⟨∅, U, isClosed_empty T, hUo, Set.empty_subset U, Set.Subset.rfl, ?_⟩
        rw [Set.sdiff_empty, hEqU, ofReal_of_nonneg (le_of_lt hε)]; exact hrU0
      · push Not at hrU0
        have hlt_sup : finite (rU - ε) (by linarith) <
            TINT_PRO_00023_nnSup (Set.range fun N => ν (FN N)) := by
          rw [← hcont, hEqU]; show rU - ε < rU; linarith
        obtain ⟨_, ⟨N, rfl⟩, hgt⟩ := exists_lt_of_lt_nnSup hlt_sup
        have hFN_sub : FN N ⊆ U := hFN_un ▸ Set.subset_iUnion FN N
        have hsp := (TINT_PRO_00026_mono_and_sdiff ν (hFN_mem N) hU_mem hFN_sub).1
        obtain ⟨rN, hrN, hEqN⟩ := (lt_posInf_iff_exists_finite (ν (FN N))).mp
          (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff ν (hFN_mem N) hU_mem hFN_sub).2.1 hU_fin)
        obtain ⟨rD, hrD, hEqD⟩ := (lt_posInf_iff_exists_finite (ν (U \ FN N))).mp
          (lt_of_le_of_lt (by rw [hsp]; exact le_add_left _ _) hU_fin)
        have hsum : rU = rN + rD := by
          rw [hEqU, hEqN, hEqD, finite_add_finite] at hsp; exact finite.inj hsp
        have hrN_gt : rU - ε < rN := by dsimp only at hgt; rw [hEqN] at hgt; exact hgt
        refine ⟨FN N, U, hFN_closed N, hUo, hFN_sub, Set.Subset.rfl, ?_⟩
        rw [hEqD, ofReal_of_nonneg (le_of_lt hε)]; show rD < ε; linarith
    -- Luego `ℬ(X) ⊆ Rsets`, y recortando `F` por `cl(W_m)` obtenemos compacto `K ⊆ E ⊆ U`
    intro E hE ε hε
    have hER : E ∈ hR_sigma.sets := hE hR_sigma hopen_in_R
    obtain ⟨F, U, hFc, hUo, hFE, hEU, hUF_lt⟩ := hER.2 (ε / 2) (half_pos hε)
    let Km : ℕ → Set X := fun m => F ∩ TINT_DEF_00060_closure T (W m)
    have hKm_comp : ∀ m, TINT_DEF_00060_IsCompact T (Km m) := fun m =>
      (TINT_PRO_00070_compact_closed_and_extrema T).2.1 (hW_pre m).2
        (isClosed_inter T hFc (isClosed_closure T _)) Set.inter_subset_right
    have hKm_mem : ∀ m, Km m ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
      fun m => isCompact_mem_borelSigmaTop T hLCH.1 (hKm_comp m)
    have hKm_mono : Monotone Km := by
      intro a b hab
      refine Set.inter_subset_inter_right F ?_
      clear hE hER F U hFc hUo hFE hEU hUF_lt Km hKm_comp hKm_mem
      induction hab with
      | refl => exact Set.Subset.rfl
      | @step k _ ih =>
        exact ih.trans ((hW_inc k).trans (subset_closure T _))
    have hKm_un : (⋃ m, Km m) = F := by
      ext x; simp only [Km, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨_, hxF, _⟩; exact hxF
      · intro hxF
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hclW_univ.symm ▸ Set.mem_univ x)
        exact ⟨m, hxF, hxm⟩
    have hF_mem := isClosed_mem_borelSigmaTop T hFc
    have hU_mem := isOpen_mem_borelSigmaTop T hUo
    have hF_fin : ν F < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff ν hF_mem
        (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ _)).2.1 hνfin
    obtain ⟨rF, hrF, hEqF⟩ := (lt_posInf_iff_exists_finite (ν F)).mp hF_fin
    have hcontF := TINT_PRO_00026_continuity_from_below ν Km hKm_mem hKm_mono
    rw [hKm_un] at hcontF
    have hm_ex : ∃ m : ℕ, ν (F \ Km m) < ofReal (ε / 2) := by
      by_cases hrF0 : rF < ε / 2
      · refine ⟨0, ?_⟩
        have hle : ν (F \ Km 0) ≤ ν F :=
          (TINT_PRO_00026_mono_and_sdiff ν
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hF_mem (hKm_mem 0)) hF_mem Set.sdiff_subset).2.1
        refine lt_of_le_of_lt hle ?_
        rw [hEqF, ofReal_of_nonneg (by linarith)]; exact hrF0
      · push Not at hrF0
        have hlt_sup : finite (rF - ε / 2) (by linarith) <
            TINT_PRO_00023_nnSup (Set.range fun m => ν (Km m)) := by
          rw [← hcontF, hEqF]; show rF - ε / 2 < rF; linarith
        obtain ⟨_, ⟨m, rfl⟩, hgt⟩ := exists_lt_of_lt_nnSup hlt_sup
        have hKm_sub : Km m ⊆ F := Set.inter_subset_left
        have hsp := (TINT_PRO_00026_mono_and_sdiff ν (hKm_mem m) hF_mem hKm_sub).1
        obtain ⟨rm, hrm, hEqm⟩ := (lt_posInf_iff_exists_finite (ν (Km m))).mp
          (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff ν (hKm_mem m) hF_mem hKm_sub).2.1 hF_fin)
        obtain ⟨rD, hrD, hEqD⟩ := (lt_posInf_iff_exists_finite (ν (F \ Km m))).mp
          (lt_of_le_of_lt (by rw [hsp]; exact le_add_left _ _) hF_fin)
        have hsum : rF = rm + rD := by
          rw [hEqF, hEqm, hEqD, finite_add_finite] at hsp; exact finite.inj hsp
        have hrm_gt : rF - ε / 2 < rm := by dsimp only at hgt; rw [hEqm] at hgt; exact hgt
        refine ⟨m, ?_⟩
        rw [hEqD, ofReal_of_nonneg (by linarith)]; show rD < ε / 2; linarith
    obtain ⟨m, hFK_lt⟩ := hm_ex
    have hsplit : U \ Km m = (U \ F) ∪ (F \ Km m) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨hxU, hxnotK⟩
        by_cases hxF : x ∈ F
        · exact Or.inr ⟨hxF, hxnotK⟩
        · exact Or.inl ⟨hxU, hxF⟩
      · rintro (⟨hxU, hxnotF⟩ | ⟨hxF, hxnotK⟩)
        · exact ⟨hxU, fun hxK => hxnotF hxK.1⟩
        · exact ⟨hEU (hFE hxF), hxnotK⟩
    refine ⟨Km m, U, hKm_comp m, hUo, Set.inter_subset_left.trans hFE, hEU, ?_⟩
    rw [hsplit]
    have hle1 := measure_union_le ν
      ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_mem hF_mem)
      ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hF_mem (hKm_mem m))
    obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hUF_lt (finite_lt_posInf _ _))
    obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hFK_lt (finite_lt_posInf _ _))
    have hr1_lt : r1 < ε / 2 := by rw [hEq1, ofReal_of_nonneg (by linarith)] at hUF_lt; exact hUF_lt
    have hr2_lt : r2 < ε / 2 := by rw [hEq2, ofReal_of_nonneg (by linarith)] at hFK_lt; exact hFK_lt
    refine lt_of_le_of_lt hle1 ?_
    rw [hEq1, hEq2, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
    show r1 + r2 < ε; linarith
  -- Paso B: Restricciones finitas `μ_m(A) := μ(A ∩ cl(W_m))` para obtener (R2) y regularidad
  -- interior sobre todo `E ∈ ℬ(X)`.
  let μm : ℕ → TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T) := fun m => {
    toFun := fun A => μ (A ∩ TINT_DEF_00060_closure T (W m))
    empty := by simp [μ.empty]
    iUnion_disjoint := fun f hf hdisj => by
      have hEq : (⋃ n, f n) ∩ TINT_DEF_00060_closure T (W m) =
          ⋃ n, (f n ∩ TINT_DEF_00060_closure T (W m)) := Set.iUnion_inter _ _
      rw [hEq]
      exact μ.iUnion_disjoint (fun n => f n ∩ TINT_DEF_00060_closure T (W m))
        (fun n => (TINT_DEF_00061_borelSigmaTop T).inter_mem (hf n) (hclW_mem m))
        (fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
  }
  have hμm_fin : ∀ m, TINT_DEF_00020_IsFinite (μm m) := fun m => by
    unfold TINT_DEF_00020_IsFinite; dsimp only [μm]; rw [Set.univ_inter]; exact hR1 _ (hW_pre m).2
  have hOuter : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, TINT_DEF_00061_IsOuterRegular T μ E := by
    intro E hE
    refine isOuterRegular_of_forall_gt T μ hE fun s hs => ?_
    obtain ⟨rE, hrE, hEqE⟩ := (lt_posInf_iff_exists_finite (μ E)).mp (lt_of_lt_of_le hs (le_posInf s))
    have hgap_ex : ∃ ε : ℝ, ∃ hε : 0 < ε, finite (rE + ε) (by linarith) < s := by
      rcases lt_or_eq_of_le (le_posInf s) with hsfin | rfl
      · obtain ⟨rs, hrs, hEqs⟩ := (lt_posInf_iff_exists_finite s).mp hsfin
        have hlt : rE < rs := by rw [hEqE, hEqs] at hs; exact hs
        refine ⟨(rs - rE) / 2, by linarith, ?_⟩
        rw [hEqs]; show rE + (rs - rE) / 2 < rs; linarith
      · exact ⟨1, zero_lt_one, finite_lt_posInf _ _⟩
    obtain ⟨ε, hε, hε_lt⟩ := hgap_ex
    -- Para cada `m`, aproximamos `E_m := E ∩ W_m` dentro de `W_{m+1}` usando `μ_{m+1}` y `AC_omega`
    have hexU : ∀ m : ℕ, ∃ Um : Set X, T.IsOpen Um ∧ E ∩ W m ⊆ Um ∧
        μ (Um \ (E ∩ W m)) < ofReal (ε * (1 / 2 : ℝ) ^ (m + 1)) := fun m => by
      have hEm_mem : E ∩ W m ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
        (TINT_DEF_00061_borelSigmaTop T).inter_mem hE (isOpen_mem_borelSigmaTop T (hW_pre m).1)
      obtain ⟨K, Vm, _, hVmo, hKEm, hEmVm, hVm_lt⟩ :=
        hfinite_sand (μm (m + 1)) (hμm_fin (m + 1)) (E ∩ W m) hEm_mem
          (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity)
      let Um : Set X := Vm ∩ W (m + 1)
      have hUmo : T.IsOpen Um := T.isOpen_inter hVmo (hW_pre (m + 1)).1
      have hEmUm : E ∩ W m ⊆ Um := fun x hx =>
        ⟨hEmVm hx, hW_inc m (subset_closure T _ hx.2)⟩
      have hdiff_sub : Um \ (E ∩ W m) ⊆ (Vm \ K) ∩ TINT_DEF_00060_closure T (W (m + 1)) := by
        intro x ⟨⟨hxV, hxWm1⟩, hxnot⟩
        exact ⟨⟨hxV, fun hxK => hxnot (hKEm hxK)⟩, subset_closure T _ hxWm1⟩
      have hle := (TINT_PRO_00026_mono_and_sdiff μ
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUmo) hEm_mem)
        ((TINT_DEF_00061_borelSigmaTop T).inter_mem
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hVmo)
            (isCompact_mem_borelSigmaTop T hLCH.1 ‹_›))
          (hclW_mem (m + 1))) hdiff_sub).2.1
      exact ⟨Um, hUmo, hEmUm, lt_of_le_of_lt hle hVm_lt⟩
    let Um : ℕ → Set X := fun m => (hexU m).choose
    have hUm_o : ∀ m, T.IsOpen (Um m) := fun m => (hexU m).choose_spec.1
    have hUm_sup : ∀ m, E ∩ W m ⊆ Um m := fun m => (hexU m).choose_spec.2.1
    have hUm_lt : ∀ m, μ (Um m \ (E ∩ W m)) < ofReal (ε * (1 / 2 : ℝ) ^ (m + 1)) :=
      fun m => (hexU m).choose_spec.2.2
    let U : Set X := ⋃ m, Um m
    have hUo : T.IsOpen U := isOpen_iUnion T hUm_o
    have hEU : E ⊆ U := fun x hxE => by
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hW_univ.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨m, hUm_sup m ⟨hxE, hxm⟩⟩
    have hUE_sub : U \ E ⊆ ⋃ m, (Um m \ (E ∩ W m)) := by
      intro x ⟨hxU, hxnotE⟩
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxU
      exact Set.mem_iUnion.mpr ⟨m, hxm, fun h => hxnotE h.1⟩
    have hU_mem := isOpen_mem_borelSigmaTop T hUo
    have hUE_le : μ (U \ E) ≤ ofReal ε := by
      have h1 := (TINT_PRO_00026_mono_and_sdiff μ
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hU_mem hE)
        ((TINT_DEF_00061_borelSigmaTop T).iUnion_mem _ fun m =>
          (TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T (hUm_o m))
            ((TINT_DEF_00061_borelSigmaTop T).inter_mem hE (isOpen_mem_borelSigmaTop T (hW_pre m).1)))
        hUE_sub).2.1
      have h2 := TINT_PRO_00026_countable_subadditivity μ (fun m => Um m \ (E ∩ W m))
        (fun m => (TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T (hUm_o m))
          ((TINT_DEF_00061_borelSigmaTop T).inter_mem hE (isOpen_mem_borelSigmaTop T (hW_pre m).1)))
      have h3 : TINT_DEF_00016_extSeries (fun m => μ (Um m \ (E ∩ W m))) ≤
          TINT_DEF_00016_extSeries (fun m => ofReal (ε * (1 / 2 : ℝ) ^ (m + 1))) :=
        TINT_THM_00022_mono (fun m => le_of_lt (hUm_lt m))
      have hgeo : TINT_DEF_00016_extSeries (fun m => ofReal (ε * (1 / 2 : ℝ) ^ (m + 1))) =
          ofReal ε := by
        have hhas : HasSum (fun m : ℕ => ε * (1 / 2 : ℝ) ^ (m + 1)) ε := by
          have h0 : HasSum (fun m : ℕ => (1 / 2 : ℝ) ^ m) 2 := by
            have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            norm_num at this; exact this
          have h1 := h0.mul_left (ε / 2)
          have hEq : (fun m : ℕ => ε / 2 * (1 / 2 : ℝ) ^ m) =
              fun m : ℕ => ε * (1 / 2 : ℝ) ^ (m + 1) := by
            funext m; rw [pow_succ]; ring
          rw [hEq] at h1
          have hval : ε / 2 * 2 = ε := by ring
          rwa [hval] at h1
        rw [extSeries_ofReal_eq_tsum (fun m => by positivity) hhas.summable, hhas.tsum_eq]
      exact h1.trans (h2.trans (h3.trans_eq hgeo))
    have hsp := (TINT_PRO_00026_mono_and_sdiff μ hE hU_mem hEU).1
    refine ⟨U, hUo, hEU, ?_⟩
    rw [hsp]
    have hsum_le : μ E + μ (U \ E) ≤ finite (rE + ε) (by linarith) := by
      rw [hEqE]
      have hadd := add_le_add' (le_refl (finite rE hrE)) hUE_le
      rw [ofReal_of_nonneg (le_of_lt hε), finite_add_finite] at hadd
      exact hadd
    exact lt_of_le_of_lt hsum_le hε_lt
  have hInner : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, TINT_DEF_00061_IsInnerRegular T μ E := by
    intro E hE
    let Em : ℕ → Set X := fun m => E ∩ TINT_DEF_00060_closure T (W m)
    have hEm_mem : ∀ m, Em m ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
      fun m => (TINT_DEF_00061_borelSigmaTop T).inter_mem hE (hclW_mem m)
    have hEm_mono : Monotone Em := by
      intro a b hab
      refine Set.inter_subset_inter_right E ?_
      induction hab with
      | refl => exact Set.Subset.rfl
      | @step k _ ih => exact ih.trans ((hW_inc k).trans (subset_closure T _))
    have hEm_un : (⋃ m, Em m) = E := by
      ext x; simp only [Em, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨_, hxE, _⟩; exact hxE
      · intro hxE
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hclW_univ.symm ▸ Set.mem_univ x)
        exact ⟨m, hxE, hxm⟩
    have hcont := TINT_PRO_00026_continuity_from_below μ Em hEm_mem hEm_mono
    rw [hEm_un] at hcont
    refine isInnerRegular_of_forall_lt T hLCH.1 μ hE fun s hs => ?_
    rw [hcont] at hs
    obtain ⟨_, ⟨m, rfl⟩, hsm⟩ := exists_lt_of_lt_nnSup hs
    have hEm_fin : μ (Em m) < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ (hEm_mem m) (hclW_mem m)
        Set.inter_subset_right).2.1 (hR1 _ (hW_pre m).2)
    obtain ⟨rEm, hrEm, hEqEm⟩ := (lt_posInf_iff_exists_finite (μ (Em m))).mp hEm_fin
    obtain ⟨rs, hrs, hEqs⟩ := (lt_posInf_iff_exists_finite s).mp (lt_trans hsm hEm_fin)
    have hgap : 0 < rEm - rs := by dsimp only at hsm; rw [hEqs, hEqEm] at hsm; exact sub_pos.mpr hsm
    obtain ⟨K, U, hKc, hUo, hKEm, hEmU, hUK_lt⟩ :=
      hfinite_sand (μm m) (hμm_fin m) (Em m) (hEm_mem m) (rEm - rs) hgap
    have hK_mem := isCompact_mem_borelSigmaTop T hLCH.1 hKc
    have hK_sub_clW : K ⊆ TINT_DEF_00060_closure T (W m) := hKEm.trans Set.inter_subset_right
    have hEK_sub : Em m \ K ⊆ (U \ K) ∩ TINT_DEF_00060_closure T (W m) :=
      fun x ⟨hxEm, hxnotK⟩ => ⟨⟨hEmU hxEm, hxnotK⟩, hxEm.2⟩
    have hEK_le : μ (Em m \ K) ≤ μm m (U \ K) :=
      (TINT_PRO_00026_mono_and_sdiff μ
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (hEm_mem m) hK_mem)
        ((TINT_DEF_00061_borelSigmaTop T).inter_mem
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUo) hK_mem)
          (hclW_mem m)) hEK_sub).2.1
    have hEK_lt : μ (Em m \ K) < finite (rEm - rs) (le_of_lt hgap) := by
      rw [ofReal_of_nonneg (le_of_lt hgap)] at hUK_lt
      exact lt_of_le_of_lt hEK_le hUK_lt
    obtain ⟨rEK, hrEK, hEqEK⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hEK_lt (finite_lt_posInf _ _))
    obtain ⟨rK, hrK, hEqK⟩ := (lt_posInf_iff_exists_finite (μ K)).mp (hR1 K hKc)
    have hsp := (TINT_PRO_00026_mono_and_sdiff μ hK_mem (hEm_mem m) hKEm).1
    have hsum : rEm = rK + rEK := by
      rw [hEqEm, hEqK, hEqEK, finite_add_finite] at hsp; exact finite.inj hsp
    have hrEK_lt : rEK < rEm - rs := by rw [hEqEK] at hEK_lt; exact hEK_lt
    exact ⟨K, hKc, hKEm.trans Set.inter_subset_left, by rw [hEqs, hEqK]; show rs < rK; linarith⟩
  exact ⟨hsigmaFin, ⟨hR1, hOuter, fun U hUo => hInner U (isOpen_mem_borelSigmaTop T hUo)⟩, hInner⟩

/-! ### `TINT-CEX-00039` (§16.3.4, `AC_omega`): Contraejemplo en `ℝ × ℝ_disc` sin elección plena -/

/-- Topología producto `ℝ_usual × ℝ_disc` sobre `ℝ × ℝ`: un conjunto `U` es abierto si y solo si
cada sección horizontal `U^y := {x | (x, y) ∈ U}` es abierta en `ℝ`. -/
def TINT_CEX_00039_prodDiscTop : TINT_DEF_00060_TopSpace (ℝ × ℝ) where
  IsOpen U := ∀ y : ℝ, IsRealOpen { x : ℝ | (x, y) ∈ U }
  isOpen_empty := fun _ _ hx => False.elim hx
  isOpen_univ := fun _ _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩
  isOpen_inter := fun hU hV y x ⟨hxU, hxV⟩ => by
    obtain ⟨r₁, hr₁, hb₁⟩ := hU y x hxU
    obtain ⟨r₂, hr₂, hb₂⟩ := hV y x hxV
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz =>
      ⟨hb₁ z (lt_of_lt_of_le hz (min_le_left _ _)),
       hb₂ z (lt_of_lt_of_le hz (min_le_right _ _))⟩⟩
  isOpen_sUnion := fun 𝒮 h𝒮 y x hx => by
    obtain ⟨U, hU𝒮, hxU⟩ := hx
    obtain ⟨r, hr, hb⟩ := h𝒮 U hU𝒮 y x hxU
    exact ⟨r, hr, fun z hz => ⟨U, hU𝒮, hb z hz⟩⟩

/-- Sección horizontal `E^y := {x ∈ ℝ | (x, y) ∈ E}`. -/
def hSlice (E : Set (ℝ × ℝ)) (y : ℝ) : Set ℝ := { x : ℝ | (x, y) ∈ E }

/-- Conjunto de fibras activas `S(E) := {y ∈ ℝ | E^y ≠ ∅}`. -/
def activeFibers (E : Set (ℝ × ℝ)) : Set ℝ := { y : ℝ | (hSlice E y).Nonempty }

/-- Función de conjunto `μ(E)` sobre `ℝ × ℝ_disc`: suma de `λ₁(E^y)` si `S(E)` es a lo sumo
numerable, y `+∞` si `S(E)` es no numerable. -/
noncomputable def TINT_CEX_00039_fiberMeasureVal (E : Set (ℝ × ℝ)) : TINT_DEF_00015_NNExtReal := by
  classical
  exact if (activeFibers E).Countable then
    TINT_PRO_00023_nnSup
      { s | ∃ F : Finset ℝ, (∀ y ∈ F, y ∈ activeFibers E) ∧
        s = ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice E y) }
  else posInf

private lemma isRealOpen_iff_isOpenR (W : Set ℝ) : IsRealOpen W ↔ IsOpen W := by
  rw [Metric.isOpen_iff]
  constructor
  · intro h y hy
    obtain ⟨r, hr, hb⟩ := h y hy
    exact ⟨r, hr, fun z hz => hb z (by rwa [Metric.mem_ball, Real.dist_eq] at hz)⟩
  · intro h y hy
    obtain ⟨r, hr, hb⟩ := h y hy
    exact ⟨r, hr, fun z hz => hb (by rwa [Metric.mem_ball, Real.dist_eq])⟩

private lemma isRealOpen_mem_borelR {W : Set ℝ} (hW : IsRealOpen W) :
    W ∈ TINT_DEF_00019_borelSigmaR.sets :=
  fun _ hM => hM ((isRealOpen_iff_isOpenR W).mp hW)

private lemma slice_borel_of_prodDisc {E : Set (ℝ × ℝ)}
    (hE : E ∈ (TINT_DEF_00061_borelSigmaTop TINT_CEX_00039_prodDiscTop).sets) (y : ℝ) :
    hSlice E y ∈ TINT_DEF_00019_borelSigmaR.sets := by
  let My : TINT_DEF_00017_SigmaAlgebra (ℝ × ℝ) := {
    sets := { A : Set (ℝ × ℝ) | hSlice A y ∈ TINT_DEF_00019_borelSigmaR.sets }
    univ_mem := TINT_DEF_00019_borelSigmaR.univ_mem
    compl_mem := fun {A} hA => by
      have hEq : hSlice Aᶜ y = (hSlice A y)ᶜ := rfl
      change hSlice Aᶜ y ∈ TINT_DEF_00019_borelSigmaR.sets
      rw [hEq]; exact TINT_DEF_00019_borelSigmaR.compl_mem hA
    iUnion_mem := fun f hf => by
      have hEq : hSlice (⋃ n, f n) y = ⋃ n, hSlice (f n) y := by ext x; simp [hSlice]
      change hSlice (⋃ n, f n) y ∈ TINT_DEF_00019_borelSigmaR.sets
      rw [hEq]; exact TINT_DEF_00019_borelSigmaR.iUnion_mem _ hf
  }
  exact hE My (fun U hUo => isRealOpen_mem_borelR (hUo y))

private lemma slice_lebesgue_of_prodDisc {E : Set (ℝ × ℝ)}
    (hE : E ∈ (TINT_DEF_00061_borelSigmaTop TINT_CEX_00039_prodDiscTop).sets) (y : ℝ) :
    hSlice E y ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
  borelR_subset_lebesgue1D (slice_borel_of_prodDisc hE y)

private lemma extSeries_finset_sum {α : Type*} (F : Finset α) (a : α → ℕ → TINT_DEF_00015_NNExtReal) :
    (∑ y ∈ F, TINT_DEF_00016_extSeries (a y)) =
      TINT_DEF_00016_extSeries (fun n => ∑ y ∈ F, a y n) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp [TINT_DEF_00016_extSeries_zero]
  | @insert y F hy ih =>
    rw [Finset.sum_insert hy, ih, ← TINT_THM_00022_add]
    congr 1; funext n; rw [Finset.sum_insert hy]

private lemma nnSup_add_nnSup {A B : Set TINT_DEF_00015_NNExtReal}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    TINT_PRO_00023_nnSup A + TINT_PRO_00023_nnSup B =
      TINT_PRO_00023_nnSup { s | ∃ a ∈ A, ∃ b ∈ B, s = a + b } := by
  refine le_antisymm ?_ ?_
  · let C := { s | ∃ a ∈ A, ∃ b ∈ B, s = a + b }
    by_cases hC : TINT_PRO_00023_nnSup C = posInf
    · rw [hC]; exact le_posInf _
    · obtain ⟨rC, hrC, hEqC⟩ := (lt_posInf_iff_exists_finite _).mp (ne_posInf_iff_lt_posInf.mp hC)
      have hA_fin : TINT_PRO_00023_nnSup A < posInf := by
        obtain ⟨b₀, hb₀⟩ := hB
        refine lt_of_le_of_lt ?_ (ne_posInf_iff_lt_posInf.mp hC)
        refine nnSup_le fun a ha => ?_
        have hmem : a + b₀ ∈ C := ⟨a, ha, b₀, hb₀, rfl⟩
        exact (le_add_right a b₀).trans (le_nnSup hmem)
      have hB_fin : TINT_PRO_00023_nnSup B < posInf := by
        obtain ⟨a₀, ha₀⟩ := hA
        refine lt_of_le_of_lt ?_ (ne_posInf_iff_lt_posInf.mp hC)
        refine nnSup_le fun b hb => ?_
        have hmem : a₀ + b ∈ C := ⟨a₀, ha₀, b, hb, rfl⟩
        exact (le_add_left a₀ b).trans (le_nnSup hmem)
      obtain ⟨rA, hrA, hEqA⟩ := (lt_posInf_iff_exists_finite _).mp hA_fin
      obtain ⟨rB, hrB, hEqB⟩ := (lt_posInf_iff_exists_finite _).mp hB_fin
      rw [hEqA, hEqB, finite_add_finite, hEqC]
      show rA + rB ≤ rC
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have ha_ex : ∃ a ∈ A, rA - ε / 2 ≤ a.toReal ∧ a < posInf := by
        by_cases h1 : rA < ε / 2
        · obtain ⟨a, ha⟩ := hA
          have hafin := lt_of_le_of_lt (le_nnSup ha) hA_fin
          obtain ⟨ra, hra, hEqa⟩ := (lt_posInf_iff_exists_finite a).mp hafin
          exact ⟨a, ha, by rw [hEqa]; show rA - ε / 2 ≤ ra; linarith, hafin⟩
        · push Not at h1
          have hlt : finite (rA - ε / 2) (by linarith) < TINT_PRO_00023_nnSup A := by
            rw [hEqA]; show rA - ε / 2 < rA; linarith
          obtain ⟨a, ha, hagt⟩ := exists_lt_of_lt_nnSup hlt
          have hafin := lt_of_le_of_lt (le_nnSup ha) hA_fin
          obtain ⟨ra, hra, hEqa⟩ := (lt_posInf_iff_exists_finite a).mp hafin
          have hra_gt : rA - ε / 2 < ra := by rw [hEqa] at hagt; exact hagt
          exact ⟨a, ha, by rw [hEqa]; exact le_of_lt hra_gt, hafin⟩
      have hb_ex : ∃ b ∈ B, rB - ε / 2 ≤ b.toReal ∧ b < posInf := by
        by_cases h1 : rB < ε / 2
        · obtain ⟨b, hb⟩ := hB
          have hbfin := lt_of_le_of_lt (le_nnSup hb) hB_fin
          obtain ⟨rb, hrb, hEqb⟩ := (lt_posInf_iff_exists_finite b).mp hbfin
          exact ⟨b, hb, by rw [hEqb]; show rB - ε / 2 ≤ rb; linarith, hbfin⟩
        · push Not at h1
          have hlt : finite (rB - ε / 2) (by linarith) < TINT_PRO_00023_nnSup B := by
            rw [hEqB]; show rB - ε / 2 < rB; linarith
          obtain ⟨b, hb, hbgt⟩ := exists_lt_of_lt_nnSup hlt
          have hbfin := lt_of_le_of_lt (le_nnSup hb) hB_fin
          obtain ⟨rb, hrb, hEqb⟩ := (lt_posInf_iff_exists_finite b).mp hbfin
          have hrb_gt : rB - ε / 2 < rb := by rw [hEqb] at hbgt; exact hbgt
          exact ⟨b, hb, by rw [hEqb]; exact le_of_lt hrb_gt, hbfin⟩
      obtain ⟨a, ha, hage, hafin⟩ := ha_ex
      obtain ⟨b, hb, hbge, hbfin⟩ := hb_ex
      obtain ⟨ra, hra, hEqa⟩ := (lt_posInf_iff_exists_finite a).mp hafin
      obtain ⟨rb, hrb, hEqb⟩ := (lt_posInf_iff_exists_finite b).mp hbfin
      have hleC : a + b ≤ finite rC hrC := by
        rw [← hEqC]; exact le_nnSup (show a + b ∈ C from ⟨a, ha, b, hb, rfl⟩)
      rw [hEqa, hEqb, finite_add_finite] at hleC
      rw [hEqa] at hage; rw [hEqb] at hbge
      have hleR : ra + rb ≤ rC := hleC
      change rA - ε / 2 ≤ ra at hage
      change rB - ε / 2 ≤ rb at hbge
      linarith
  · refine nnSup_le ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact add_le_add' (le_nnSup ha) (le_nnSup hb)

private lemma fiberMeasureVal_eq_finset_sum_of_finite {E : Set (ℝ × ℝ)} (hfin : (activeFibers E).Finite) :
    TINT_CEX_00039_fiberMeasureVal E =
      ∑ y ∈ hfin.toFinset, TINT_DEF_00022_lebesgueMeasure1D (hSlice E y) := by
  classical
  unfold TINT_CEX_00039_fiberMeasureVal
  rw [if_pos hfin.countable]
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_
    rintro _ ⟨F, hFsub, rfl⟩
    exact sum_le_sum_of_subset (fun y hy => hfin.mem_toFinset.mpr (hFsub y hy)) _
  · exact le_nnSup ⟨hfin.toFinset, fun y hy => hfin.mem_toFinset.mp hy, rfl⟩

/-- `TINT-CEX-00039`: La medida de Borel `μ` sobre `ℝ × ℝ_disc`. -/
noncomputable def TINT_CEX_00039_fiberMeasure :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TINT_CEX_00039_prodDiscTop) where
  toFun := TINT_CEX_00039_fiberMeasureVal
  empty := by
    have hE : activeFibers (∅ : Set (ℝ × ℝ)) = ∅ := by ext y; simp [activeFibers, hSlice]
    have hfin : (activeFibers (∅ : Set (ℝ × ℝ))).Finite := by rw [hE]; exact Set.finite_empty
    rw [fiberMeasureVal_eq_finset_sum_of_finite hfin]
    have hto : hfin.toFinset = ∅ := by ext y; simp [hE]
    rw [hto]; simp
  iUnion_disjoint E hE hdisj := by
    classical
    have hfib_un : activeFibers (⋃ n, E n) = ⋃ n, activeFibers (E n) := by
      ext y; simp only [activeFibers, hSlice, Set.mem_setOf_eq, Set.mem_iUnion, Set.Nonempty]
      constructor
      · rintro ⟨x, n, hxn⟩; exact ⟨n, x, hxn⟩
      · rintro ⟨n, x, hxn⟩; exact ⟨x, n, hxn⟩
    by_cases hct : ∀ n, (activeFibers (E n)).Countable
    · have hun_ct : (activeFibers (⋃ n, E n)).Countable := by
        rw [hfib_un]; exact Set.countable_iUnion hct
      refine le_antisymm ?_ ?_
      · -- `≤`: para todo `F` finito en `S(⋃ E_n)`
        unfold TINT_CEX_00039_fiberMeasureVal
        rw [if_pos hun_ct]
        refine nnSup_le ?_
        rintro _ ⟨F, _, rfl⟩
        have hslice_eq : ∀ y : ℝ, TINT_DEF_00022_lebesgueMeasure1D (hSlice (⋃ n, E n) y) =
            TINT_DEF_00016_extSeries (fun n => TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y)) := by
          intro y
          have hU : hSlice (⋃ n, E n) y = ⋃ n, hSlice (E n) y := by ext x; simp [hSlice]
          rw [hU]
          exact TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint (fun n => hSlice (E n) y)
            (fun n => slice_lebesgue_of_prodDisc (hE n) y)
            (fun i j hij => by
              change Disjoint (hSlice (E i) y) (hSlice (E j) y)
              rw [Set.disjoint_left]
              intro x hxi hxj
              exact Set.disjoint_left.mp (hdisj hij) hxi hxj)
        simp_rw [hslice_eq]
        rw [extSeries_finset_sum]
        refine TINT_THM_00022_mono fun n => ?_
        rw [if_pos (hct n)]
        let Fn : Finset ℝ := F.filter (fun y => y ∈ activeFibers (E n))
        have hsum_eq : ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y) =
            ∑ y ∈ Fn, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y) := by
          rw [← Finset.sum_filter_add_sum_filter_not F (fun y => y ∈ activeFibers (E n))]
          have hzero : ∑ y ∈ F.filter (fun y => ¬ y ∈ activeFibers (E n)),
              TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y) = 0 := by
            refine Finset.sum_eq_zero fun y hy => ?_
            have hne := (Finset.mem_filter.mp hy).2
            have hemp : hSlice (E n) y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
            rw [hemp, TINT_DEF_00022_lebesgueMeasure1D.empty]
          rw [hzero, add_zero]
        rw [hsum_eq]
        exact le_nnSup ⟨Fn, fun y hy => (Finset.mem_filter.mp hy).2, rfl⟩
      · -- `≥`: para toda suma parcial `∑_{n < N+1} μ(E_n) ≤ μ(⋃ E_n)`
        refine nnSup_le ?_
        rintro _ ⟨N, rfl⟩
        unfold TINT_DEF_00016_partialSum
        suffices hfin_sum : ∀ k : ℕ,
            (∑ n ∈ Finset.range k, TINT_CEX_00039_fiberMeasureVal (E n)) ≤
              TINT_CEX_00039_fiberMeasureVal (⋃ n, E n) from hfin_sum (N + 1)
        intro k
        have hsup_le : ∀ (s : Finset ℕ),
            (∑ n ∈ s, TINT_CEX_00039_fiberMeasureVal (E n)) ≤
              TINT_PRO_00023_nnSup
                { v | ∃ F : Finset ℝ, (∀ y ∈ F, y ∈ activeFibers (⋃ n, E n)) ∧
                  v = ∑ y ∈ F, ∑ n ∈ s, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y) } := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp
          | @insert m s hm ih =>
            rw [Finset.sum_insert hm]
            have h1 : TINT_CEX_00039_fiberMeasureVal (E m) +
                ∑ n ∈ s, TINT_CEX_00039_fiberMeasureVal (E n) ≤
                TINT_PRO_00023_nnSup
                  { v | ∃ F : Finset ℝ, (∀ y ∈ F, y ∈ activeFibers (E m)) ∧
                    v = ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E m) y) } +
                TINT_PRO_00023_nnSup
                  { v | ∃ F : Finset ℝ, (∀ y ∈ F, y ∈ activeFibers (⋃ n, E n)) ∧
                    v = ∑ y ∈ F, ∑ n ∈ s, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y) } := by
              have hm_eq : TINT_CEX_00039_fiberMeasureVal (E m) =
                  TINT_PRO_00023_nnSup
                    { v | ∃ F : Finset ℝ, (∀ y ∈ F, y ∈ activeFibers (E m)) ∧
                      v = ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E m) y) } := by
                unfold TINT_CEX_00039_fiberMeasureVal; rw [if_pos (hct m)]
              rw [← hm_eq]
              exact add_le_add' le_rfl ih
            refine h1.trans ?_
            have hne1 : { v : TINT_DEF_00015_NNExtReal | ∃ F : Finset ℝ, (∀ y ∈ F, y ∈ activeFibers (E m)) ∧
                v = ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E m) y) }.Nonempty :=
              ⟨0, ∅, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
            have hne2 : { v : TINT_DEF_00015_NNExtReal | ∃ F : Finset ℝ, (∀ y ∈ F, y ∈ activeFibers (⋃ n, E n)) ∧
                v = ∑ y ∈ F, ∑ n ∈ s, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y) }.Nonempty :=
              ⟨0, ∅, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
            rw [nnSup_add_nnSup hne1 hne2]
            refine nnSup_le ?_
            rintro _ ⟨_, ⟨F₁, hF₁, rfl⟩, _, ⟨F₂, hF₂, rfl⟩, rfl⟩
            let F : Finset ℝ := F₁ ∪ F₂
            have hFsub : ∀ y ∈ F, y ∈ activeFibers (⋃ n, E n) := fun y hy => by
              rcases Finset.mem_union.mp hy with h1 | h2
              · rw [hfib_un]; exact Set.mem_iUnion.mpr ⟨m, hF₁ y h1⟩
              · exact hF₂ y h2
            have hleF : (∑ y ∈ F₁, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E m) y)) +
                (∑ y ∈ F₂, ∑ n ∈ s, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y)) ≤
                ∑ y ∈ F, ∑ n ∈ insert m s, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y) := by
              have ha := sum_le_sum_of_subset (Finset.subset_union_left (s₁ := F₁) (s₂ := F₂))
                (fun y => TINT_DEF_00022_lebesgueMeasure1D (hSlice (E m) y))
              have hb := sum_le_sum_of_subset (Finset.subset_union_right (s₁ := F₁) (s₂ := F₂))
                (fun y => ∑ n ∈ s, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y))
              have hadd := add_le_add' ha hb
              rw [← Finset.sum_add_distrib] at hadd
              have hEq : (fun y => TINT_DEF_00022_lebesgueMeasure1D (hSlice (E m) y) +
                  ∑ n ∈ s, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y)) =
                  (fun y => ∑ n ∈ insert m s, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y)) := by
                funext y; rw [Finset.sum_insert hm]
              rwa [hEq] at hadd
            exact hleF.trans (le_nnSup ⟨F, hFsub, rfl⟩)
        refine (hsup_le (Finset.range k)).trans ?_
        unfold TINT_CEX_00039_fiberMeasureVal
        rw [if_pos hun_ct]
        refine nnSup_le ?_
        rintro _ ⟨F, hFsub, rfl⟩
        have hle_y : ∀ y ∈ F, (∑ n ∈ Finset.range k, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y)) ≤
            TINT_DEF_00022_lebesgueMeasure1D (hSlice (⋃ n, E n) y) := by
          intro y _
          have hfin_u : TINT_DEF_00022_lebesgueMeasure1D (⋃ i : Fin k, hSlice (E i.val) y) =
              ∑ i : Fin k, TINT_DEF_00022_lebesgueMeasure1D (hSlice (E i.val) y) :=
            TINT_PRO_00026_fin_additivity TINT_DEF_00022_lebesgueMeasure1D
              (fun i : Fin k => hSlice (E i.val) y)
              (fun i => slice_lebesgue_of_prodDisc (hE i.val) y)
              (fun i j hij => by
                change Disjoint (hSlice (E i.val) y) (hSlice (E j.val) y)
                rw [Set.disjoint_left]
                intro x hxi hxj
                exact Set.disjoint_left.mp (hdisj (fun h => hij (Fin.ext h))) hxi hxj)
          rw [← Fin.sum_univ_eq_sum_range (fun n => TINT_DEF_00022_lebesgueMeasure1D (hSlice (E n) y)) k,
            ← hfin_u]
          have hsub : (⋃ i : Fin k, hSlice (E i.val) y) ⊆ hSlice (⋃ n, E n) y := by
            intro x hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
            exact Set.mem_iUnion.mpr ⟨i.val, hxi⟩
          have hmem_fin : (⋃ i : Fin k, hSlice (E i.val) y) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
            have hEq : (⋃ i : Fin k, hSlice (E i.val) y) =
                ⋃ i ∈ (Finset.univ : Finset (Fin k)), hSlice (E i.val) y := by ext x; simp
            rw [hEq]
            exact TINT_DEF_00022_lebesgueSigma1D.biUnion_finset_mem _ _ fun i _ =>
              slice_lebesgue_of_prodDisc (hE i.val) y
          exact (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hmem_fin
            (slice_lebesgue_of_prodDisc ((TINT_DEF_00061_borelSigmaTop TINT_CEX_00039_prodDiscTop).iUnion_mem E hE) y)
            hsub).2.1
        exact (nnFinset_sum_le_sum F _ _ hle_y).trans (le_nnSup ⟨F, hFsub, rfl⟩)
    · push Not at hct
      obtain ⟨n₀, hn₀⟩ := hct
      have hun_nc : ¬ (activeFibers (⋃ n, E n)).Countable := by
        intro h
        exact hn₀ (h.mono (by rw [hfib_un]; exact Set.subset_iUnion (fun n => activeFibers (E n)) n₀))
      have hterm : TINT_CEX_00039_fiberMeasureVal (E n₀) = posInf := by
        unfold TINT_CEX_00039_fiberMeasureVal; rw [if_neg hn₀]
      have hle_ser : posInf ≤ TINT_DEF_00016_extSeries (fun n => TINT_CEX_00039_fiberMeasureVal (E n)) := by
        rw [← hterm]
        exact TINT_DEF_00016_term_le_extSeries (fun n => TINT_CEX_00039_fiberMeasureVal (E n)) n₀
      have hlhs : TINT_CEX_00039_fiberMeasureVal (⋃ n, E n) = posInf := by
        unfold TINT_CEX_00039_fiberMeasureVal; rw [if_neg hun_nc]
      rw [hlhs]
      exact le_antisymm hle_ser (le_posInf _)

/-- Auxiliar (sin elección plena): regularidad exterior en `ℝ` de `λ₁` directamente desde la
definición `TINT_DEF_00022_lebesgueOuterVal`. -/
private lemma lebesgue1D_outer_open_approx {A : Set ℝ} (_hA : A ∈ TINT_DEF_00022_lebesgueSigma1D.sets)
    (hAfin : TINT_DEF_00022_lebesgueMeasure1D A < posInf) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set ℝ, IsRealOpen V ∧ A ⊆ V ∧
      TINT_DEF_00022_lebesgueMeasure1D V < TINT_DEF_00022_lebesgueMeasure1D A + ofReal ε := by
  obtain ⟨rA, hrA, hEqA⟩ := (lt_posInf_iff_exists_finite _).mp hAfin
  have hval_eq : TINT_DEF_00022_lebesgueMeasure1D A =
      TINT_DEF_00022_lebesgueOuterVal (TINT_DEF_00022_embed1D '' A) := rfl
  have hlt : TINT_DEF_00022_lebesgueOuterVal (TINT_DEF_00022_embed1D '' A) <
      finite (rA + ε) (by linarith) := by
    rw [← hval_eq, hEqA]; show rA < rA + ε; linarith
  obtain ⟨_, ⟨U, hcov, rfl⟩, hUlt⟩ := exists_lt_of_nnInf_lt hlt
  let V : Set ℝ := TINT_DEF_00022_embed1D ⁻¹' (⋃ k, TINT_DEF_00022_boxSet (U k))
  have hVo : IsRealOpen V := by
    intro y hy
    obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp hy
    cases hUk : U k with
    | none => rw [hUk] at hyk; exact False.elim hyk
    | some R =>
      rw [hUk] at hyk
      have h1 : R.lower 0 < y ∧ y < R.upper 0 := hyk 0
      refine ⟨min (y - R.lower 0) (R.upper 0 - y),
        lt_min (sub_pos.mpr h1.1) (sub_pos.mpr h1.2), fun z hz => ?_⟩
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [hUk]
      intro i; rw [Fin.eq_zero i]
      have habs := abs_lt.mp hz
      have hm1 := min_le_left (y - R.lower 0) (R.upper 0 - y)
      have hm2 := min_le_right (y - R.lower 0) (R.upper 0 - y)
      change R.lower 0 < z ∧ z < R.upper 0
      exact ⟨by linarith, by linarith⟩
  have hAV : A ⊆ V := fun x hx => hcov ⟨x, hx, rfl⟩
  have hV_le : TINT_DEF_00022_lebesgueMeasure1D V ≤
      TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) := by
    have hEq_im : TINT_DEF_00022_embed1D '' V = ⋃ k, TINT_DEF_00022_boxSet (U k) :=
      Equiv.image_preimage _ _
    change TINT_DEF_00022_lebesgueOuterVal (TINT_DEF_00022_embed1D '' V) ≤ _
    rw [hEq_im]
    exact nnInf_le ⟨U, Set.Subset.rfl, rfl⟩
  refine ⟨V, hVo, hAV, lt_of_le_of_lt hV_le ?_⟩
  rw [hEqA, ofReal_of_nonneg (le_of_lt hε), finite_add_finite]
  exact hUlt

/-- Auxiliar (sin elección plena): todo abierto no vacío `V ⊆ ℝ` tiene medida `λ₁(V) > 0`
y se aproxima interiormente por uniones finitas de intervalos cerrados `[a, b] ⊆ V`. -/
private lemma lebesgue1D_open_inner_compact {V : Set ℝ} (hVo : IsRealOpen V)
    {M : TINT_DEF_00015_NNExtReal} (hM : M < TINT_DEF_00022_lebesgueMeasure1D V) :
    ∃ (m : ℕ) (a b : Fin m → ℝ), (∀ i, a i ≤ b i) ∧
      (⋃ i : Fin m, Set.Icc (a i) (b i)) ⊆ V ∧
      M < TINT_DEF_00022_lebesgueMeasure1D (⋃ i : Fin m, Set.Icc (a i) (b i)) := by
  classical
  -- Enumeramos todos los pares racionales `(p, q)` mediante `Encodable (ℚ × ℚ)`
  let e : ℕ → Option (ℚ × ℚ) := Encodable.decode
  let I : ℕ → Set ℝ := fun k =>
    match e k with
    | some (p, q) => if (p : ℝ) ≤ (q : ℝ) ∧ Set.Icc (p : ℝ) (q : ℝ) ⊆ V then Set.Icc (p : ℝ) (q : ℝ) else ∅
    | none => ∅
  have hI_mem : ∀ k, I k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => by
    dsimp only [I]
    cases h : e k with
    | none => exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
    | some pq =>
      rcases pq with ⟨p, q⟩
      dsimp only
      split_ifs with hpq
      · exact (lebesgueMeasure1D_Icc hpq.1).1
      · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
  have hI_un : (⋃ k, I k) = V := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hxk⟩
      dsimp only [I] at hxk
      cases h : e k with
      | none => rw [h] at hxk; exact False.elim hxk
      | some pq =>
        rw [h] at hxk
        rcases pq with ⟨p, q⟩
        dsimp only at hxk
        split_ifs at hxk with hpq
        · exact hpq.2 hxk
        · exact False.elim hxk
    · intro hxV
      obtain ⟨r, hr, hb⟩ := hVo x hxV
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - r / 2 < x by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + r / 2 by linarith)
      have hpq_le : (p : ℝ) ≤ (q : ℝ) := le_of_lt (lt_trans hp2 hq1)
      have hIcc_sub : Set.Icc (p : ℝ) (q : ℝ) ⊆ V := fun z ⟨hz1, hz2⟩ =>
        hb z (abs_lt.mpr ⟨by linarith, by linarith⟩)
      refine ⟨Encodable.encode (p, q), ?_⟩
      dsimp only [I, e]
      rw [Encodable.encodek]
      dsimp only
      rw [if_pos ⟨hpq_le, hIcc_sub⟩]
      exact ⟨le_of_lt hp2, le_of_lt hq1⟩
  let FN : ℕ → Set ℝ := fun N => ⋃ k ∈ Finset.range (N + 1), I k
  have hFN_mem : ∀ N, FN N ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun N =>
    TINT_DEF_00022_lebesgueSigma1D.biUnion_finset_mem _ _ fun k _ => hI_mem k
  have hFN_mono : Monotone FN := by
    intro a b hab x hx
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hab)), hxk⟩
  have hFN_un : (⋃ N, FN N) = V := by
    rw [← hI_un]; ext x; simp only [FN, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨_, k, _, hxk⟩; exact ⟨k, hxk⟩
    · rintro ⟨k, hxk⟩; exact ⟨k, k, Nat.lt_succ_self k, hxk⟩
  have hcont := TINT_PRO_00026_continuity_from_below TINT_DEF_00022_lebesgueMeasure1D FN hFN_mem hFN_mono
  rw [hFN_un] at hcont
  rw [hcont] at hM
  obtain ⟨_, ⟨N, rfl⟩, hMN⟩ := exists_lt_of_lt_nnSup hM
  -- Extraemos los índices activos de `Finset.range (N + 1)`
  let active : Finset ℕ := (Finset.range (N + 1)).filter (fun k => (I k).Nonempty)
  let equiv := active.equivFin
  let m := active.card
  let getA : Fin m → ℝ := fun i =>
    match e (equiv.symm i).1 with
    | some (p, _) => (p : ℝ)
    | none => 0
  let getB : Fin m → ℝ := fun i =>
    match e (equiv.symm i).1 with
    | some (_, q) => (q : ℝ)
    | none => 0
  have hi_spec : ∀ i : Fin m, getA i ≤ getB i ∧ Set.Icc (getA i) (getB i) ⊆ V ∧
      I (equiv.symm i).1 = Set.Icc (getA i) (getB i) := by
    intro i
    have hne : (I (equiv.symm i).1).Nonempty := (Finset.mem_filter.mp (equiv.symm i).2).2
    dsimp only [getA, getB, I] at hne ⊢
    cases h : e (equiv.symm i).1 with
    | none => rw [h] at hne; exact False.elim (Set.not_nonempty_empty hne)
    | some pq =>
      rw [h] at hne
      rcases pq with ⟨p, q⟩
      dsimp only at hne ⊢
      split_ifs at hne with hpq
      · rw [if_pos hpq]; exact ⟨hpq.1, hpq.2, rfl⟩
      · exact False.elim (Set.not_nonempty_empty hne)
  have hEq_U : (⋃ i : Fin m, Set.Icc (getA i) (getB i)) = FN N := by
    ext x
    simp only [Set.mem_iUnion, FN, Finset.mem_range]
    constructor
    · rintro ⟨i, hxi⟩
      rw [← (hi_spec i).2.2] at hxi
      exact ⟨(equiv.symm i).1, Finset.mem_range.mp (Finset.mem_filter.mp (equiv.symm i).2).1, hxi⟩
    · rintro ⟨k, hk, hxk⟩
      have hmem : k ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ⟨x, hxk⟩⟩
      refine ⟨equiv ⟨k, hmem⟩, ?_⟩
      rw [← (hi_spec (equiv ⟨k, hmem⟩)).2.2]
      simpa using hxk
  refine ⟨m, getA, getB, fun i => (hi_spec i).1, ?_, ?_⟩
  · rw [hEq_U]; exact hFN_un ▸ Set.subset_iUnion FN N
  · rwa [hEq_U]

private lemma isCompact_Icc_fiber (a b y : ℝ) :
    TINT_DEF_00060_IsCompact TINT_CEX_00039_prodDiscTop (Set.Icc a b ×ˢ {y}) := by
  classical
  intro 𝒰 h𝒰 hcov
  by_cases hab : a ≤ b
  · let 𝒱 : Set (Set (Fin 1 → ℝ)) :=
      { W : Set (Fin 1 → ℝ) | ∃ U ∈ 𝒰, W = TINT_DEF_00022_embed1D '' hSlice U y }
    have h𝒱_open : ∀ W ∈ 𝒱, TINT_DEF_00018_IsOpenN W := by
      rintro _ ⟨U, hU𝒰, rfl⟩ v ⟨x, hxU, rfl⟩
      obtain ⟨r, hr, hb⟩ := h𝒰 U hU𝒰 y x hxU
      refine ⟨r, hr, fun w hw => ?_⟩
      refine ⟨w 0, hb (w 0) (hw 0), ?_⟩
      ext i; rw [Fin.eq_zero i]; rfl
    have hbox_cov : TINT_DEF_00018_closedBox (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ⊆ ⋃₀ 𝒱 := by
      intro v hv
      have hxIcc : v 0 ∈ Set.Icc a b := hv 0
      obtain ⟨U, hU𝒰, hxU⟩ := hcov (show (v 0, y) ∈ Set.Icc a b ×ˢ {y} from ⟨hxIcc, rfl⟩)
      refine ⟨TINT_DEF_00022_embed1D '' hSlice U y, ⟨U, hU𝒰, rfl⟩, v 0, hxU, ?_⟩
      ext i; rw [Fin.eq_zero i]; rfl
    obtain ⟨ℱ0, hℱ0_sub, hℱ0_cov⟩ :=
      TINT_THM_00023_heine_borel_box (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) (fun _ => hab)
        𝒱 h𝒱_open hbox_cov
    let pick : Set (Fin 1 → ℝ) → Option (Set (ℝ × ℝ)) := fun W =>
      if h : ∃ U ∈ 𝒰, W = TINT_DEF_00022_embed1D '' hSlice U y then some h.choose else none
    let ℱ : Finset (Set (ℝ × ℝ)) := ℱ0.biUnion fun W =>
      match pick W with
      | some U => {U}
      | none => ∅
    refine ⟨ℱ, fun U hU => ?_, fun p ⟨hp1, hp2⟩ => ?_⟩
    · obtain ⟨W, hWℱ0, hWU⟩ := Finset.mem_biUnion.mp hU
      have hex : ∃ U ∈ 𝒰, W = TINT_DEF_00022_embed1D '' hSlice U y := hℱ0_sub hWℱ0
      dsimp only [pick] at hWU; rw [dif_pos hex] at hWU
      rw [Finset.mem_singleton.mp hWU]
      exact hex.choose_spec.1
    · have hp2' : p.2 = y := Set.mem_singleton_iff.mp hp2
      have hv_box : TINT_DEF_00022_embed1D p.1 ∈
          TINT_DEF_00018_closedBox (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) := fun _ => hp1
      obtain ⟨W, hWℱ0, hvW⟩ := Set.mem_iUnion₂.mp (hℱ0_cov hv_box)
      have hex : ∃ U ∈ 𝒰, W = TINT_DEF_00022_embed1D '' hSlice U y := hℱ0_sub hWℱ0
      have hUmem : hex.choose ∈ ℱ := Finset.mem_biUnion.mpr ⟨W, hWℱ0, by simp [pick, hex]⟩
      rw [hex.choose_spec.2] at hvW
      obtain ⟨x, hxU, hEq⟩ := hvW
      have hxEq : x = p.1 := congrFun hEq 0
      refine Set.mem_iUnion₂.mpr ⟨hex.choose, hUmem, ?_⟩
      cases p with | mk px py =>
        dsimp only at hp2' hxEq; subst hp2'; subst hxEq; exact hxU
  · have hE : Set.Icc a b ×ˢ {y} = ∅ := by
      ext ⟨x, z⟩; simp only [Set.mem_prod, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, _⟩; exact hab (le_trans h1 h2)
    rw [hE]; exact isCompact_empty TINT_CEX_00039_prodDiscTop 𝒰 h𝒰 (Set.empty_subset _)

/-- `TINT-CEX-00039` (`AC_omega`, `DQA-08`): En `X = ℝ × ℝ_disc` (LCH no `σ`-compacto ni
segundo-numerable), `μ := TINT_CEX_00039_fiberMeasure` es una medida de Radon positiva cuya
regularidad interior fracasa por completo sobre el cerrado boreliano `E = {0} × ℝ`. -/
theorem TINT_CEX_00039_inner_regularity_fails_non_sigmaCompact :
    let T := TINT_CEX_00039_prodDiscTop
    let μ := TINT_CEX_00039_fiberMeasure
    let E : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 = 0 }
    (TINT_DEF_00060_IsLCH T ∧ ¬ TINT_DEF_00060_IsSigmaCompact T ∧
      ¬ TINT_DEF_00060_IsSecondCountable T) ∧
    TINT_DEF_00061_IsRadonMeasure T μ ∧
    (TINT_DEF_00060_IsClosed T E ∧
      E ∈ (TINT_DEF_00061_borelSigmaTop T).sets ∧
      μ E = posInf ∧
      (∀ K : Set (ℝ × ℝ), TINT_DEF_00060_IsCompact T K → K ⊆ E → μ K = 0) ∧
      ¬ TINT_DEF_00061_IsInnerRegular T μ E) := by
  classical
  dsimp only
  let T := TINT_CEX_00039_prodDiscTop
  let μ := TINT_CEX_00039_fiberMeasure
  let E : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 = 0 }
  -- Propiedad estructural de compactos en `T`: `S(K)` es finito y cada sección es acotada
  have hK_fin_fibers : ∀ K : Set (ℝ × ℝ), TINT_DEF_00060_IsCompact T K →
      (activeFibers K).Finite := by
    intro K hKc
    let 𝒰 : Set (Set (ℝ × ℝ)) := Set.range (fun y : ℝ => Set.univ ×ˢ ({y} : Set ℝ))
    have h𝒰o : ∀ U ∈ 𝒰, T.IsOpen U := by
      rintro _ ⟨y₀, rfl⟩ y x hx
      refine ⟨1, zero_lt_one, fun z _ => ⟨trivial, hx.2⟩⟩
    have hcov : K ⊆ ⋃₀ 𝒰 := fun p _ => ⟨Set.univ ×ˢ {p.2}, ⟨p.2, rfl⟩, trivial, rfl⟩
    obtain ⟨ℱ, hℱ, hKℱ⟩ := hKc 𝒰 h𝒰o hcov
    let pickY : Set (ℝ × ℝ) → ℝ := fun U => if h : ∃ y : ℝ, Set.univ ×ˢ {y} = U then h.choose else 0
    have hsub : activeFibers K ⊆ (ℱ.image pickY : Set ℝ) := by
      intro y ⟨x, hxy⟩
      obtain ⟨U, hUℱ, hxU⟩ := Set.mem_iUnion₂.mp (hKℱ hxy)
      have hex : ∃ y₀ : ℝ, Set.univ ×ˢ {y₀} = U := hℱ U hUℱ
      have hyEq : pickY U = y := by
        dsimp only [pickY]; rw [dif_pos hex]
        have h2 := hex.choose_spec
        rw [← h2] at hxU
        exact (Set.mem_singleton_iff.mp hxU.2).symm
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨U, hUℱ, hyEq⟩)
    exact (ℱ.image pickY).finite_toSet.subset hsub
  have hK_slice_bdd : ∀ K : Set (ℝ × ℝ), TINT_DEF_00060_IsCompact T K → ∀ y : ℝ,
      ∃ M : ℝ, 0 ≤ M ∧ hSlice K y ⊆ Set.Icc (-M) M := by
    intro K hKc y
    let Un : ℕ → Set (ℝ × ℝ) := fun n =>
      { p : ℝ × ℝ | p.2 ≠ y ∨ (-((n : ℝ) + 1) < p.1 ∧ p.1 < (n : ℝ) + 1) }
    have hUno : ∀ n, T.IsOpen (Un n) := fun n y' x hx => by
      by_cases hy' : y' = y
      · subst hy'
        rcases hx with hne | ⟨h1, h2⟩
        · exact False.elim (hne rfl)
        · obtain ⟨r, hr, hb⟩ := isRealOpen_Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) x ⟨h1, h2⟩
          exact ⟨r, hr, fun z hz => Or.inr (hb z hz)⟩
      · exact ⟨1, zero_lt_one, fun _ _ => Or.inl hy'⟩
    have hcov : K ⊆ ⋃ n : ℕ, Un n := fun p _ => by
      obtain ⟨n, hn⟩ := exists_nat_gt |p.1|
      refine Set.mem_iUnion.mpr ⟨n, Or.inr (abs_lt.mp (lt_trans hn (by linarith)))⟩
    obtain ⟨F, hFcov⟩ := isCompact_indexed_cover T hKc Un hUno hcov
    let N : ℕ := if hne : F.Nonempty then F.max' hne else 0
    refine ⟨(N : ℝ) + 1, by positivity, fun x hx => ?_⟩
    obtain ⟨n, hnF, hxn⟩ := Set.mem_iUnion₂.mp (hFcov hx)
    rcases hxn with hne | ⟨h1, h2⟩
    · exact False.elim (hne rfl)
    · have hnN : n ≤ N := by
        have hne : F.Nonempty := ⟨n, hnF⟩
        dsimp only [N]; rw [dif_pos hne]; exact Finset.le_max' F n hnF
      have hcast : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
      exact ⟨by linarith, by linarith⟩
  -- Parte 1: `T` es LCH, no `σ`-compacto y no segundo-numerable
  have hHaus : TINT_DEF_00060_IsHausdorff T := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hy : y₁ = y₂
    · subst hy
      have hx : x₁ ≠ x₂ := fun h => hne (by rw [h])
      let r : ℝ := |x₁ - x₂| / 2
      have hr : 0 < r := half_pos (abs_pos.mpr (sub_ne_zero.mpr hx))
      let U : Set (ℝ × ℝ) := { p | |p.1 - x₁| < r }
      let V : Set (ℝ × ℝ) := { p | |p.1 - x₂| < r }
      have hUo : T.IsOpen U := fun _ x hx =>
        ⟨r - |x - x₁|, sub_pos.mpr hx, fun z hz => by
          have htri : |z - x₁| ≤ |z - x| + |x - x₁| := by
            simpa [sub_eq_add_neg, add_assoc] using abs_add_le (z - x) (x - x₁)
          show |z - x₁| < r; linarith⟩
      have hVo : T.IsOpen V := fun _ x hx =>
        ⟨r - |x - x₂|, sub_pos.mpr hx, fun z hz => by
          have htri : |z - x₂| ≤ |z - x| + |x - x₂| := by
            simpa [sub_eq_add_neg, add_assoc] using abs_add_le (z - x) (x - x₂)
          show |z - x₂| < r; linarith⟩
      refine ⟨U, V, hUo, hVo, by show |x₁ - x₁| < r; simpa using hr,
        by show |x₂ - x₂| < r; simpa using hr, ?_⟩
      rw [Set.disjoint_left]
      rintro ⟨x, _⟩ hxU hxV
      change |x - x₁| < r at hxU; change |x - x₂| < r at hxV
      have htri : |x₁ - x₂| ≤ |x - x₁| + |x - x₂| := by
        rw [abs_sub_comm x x₁]
        exact abs_sub_le x₁ x x₂
      dsimp only [r] at hxU hxV
      linarith
    · let U : Set (ℝ × ℝ) := Set.univ ×ˢ {y₁}
      let V : Set (ℝ × ℝ) := Set.univ ×ˢ {y₂}
      have hUo : T.IsOpen U := fun _ _ hx => ⟨1, zero_lt_one, fun _ _ => ⟨trivial, hx.2⟩⟩
      have hVo : T.IsOpen V := fun _ _ hx => ⟨1, zero_lt_one, fun _ _ => ⟨trivial, hx.2⟩⟩
      refine ⟨U, V, hUo, hVo, ⟨trivial, rfl⟩, ⟨trivial, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro ⟨_, y⟩ h1 h2
      exact hy ((Set.mem_singleton_iff.mp h1.2).symm.trans (Set.mem_singleton_iff.mp h2.2))
  have hLCH : TINT_DEF_00060_IsLCH T := by
    refine ⟨hHaus, fun ⟨x, y⟩ => ?_⟩
    let V : Set (ℝ × ℝ) := Set.Ioo (x - 1) (x + 1) ×ˢ {y}
    have hVo : T.IsOpen V := fun y' z hz => by
      obtain ⟨r, hr, hb⟩ := isRealOpen_Ioo (x - 1) (x + 1) z hz.1
      exact ⟨r, hr, fun w hw => ⟨hb w hw, hz.2⟩⟩
    have hcl_sub : TINT_DEF_00060_closure T V ⊆ Set.Icc (x - 1) (x + 1) ×ˢ {y} := by
      refine closure_minimal T (fun p ⟨h1, h2⟩ => ⟨⟨le_of_lt h1.1, le_of_lt h1.2⟩, h2⟩) ?_
      -- `(Icc × {y})ᶜ` es abierto
      intro y' z hz
      by_cases hy' : y' = y
      · subst hy'
        have hznot : z ∉ Set.Icc (x - 1) (x + 1) := fun h => hz ⟨h, rfl⟩
        rw [Set.mem_Icc, not_and_or] at hznot
        rcases hznot with hlt | hgt
        · push Not at hlt
          obtain ⟨r, hr, hb⟩ := isRealOpen_Iio (x - 1) z hlt
          exact ⟨r, hr, fun w hw hwI => not_lt_of_ge hwI.1.1 (hb w hw)⟩
        · push Not at hgt
          obtain ⟨r, hr, hb⟩ := isRealOpen_Ioi (x + 1) z hgt
          exact ⟨r, hr, fun w hw hwI => not_lt_of_ge hwI.1.2 (hb w hw)⟩
      · exact ⟨1, zero_lt_one, fun _ _ h => hy' (Set.mem_singleton_iff.mp h.2)⟩
    have hcl_comp : TINT_DEF_00060_IsCompact T (TINT_DEF_00060_closure T V) :=
      (TINT_PRO_00070_compact_closed_and_extrema T).2.1 (isCompact_Icc_fiber (x - 1) (x + 1) y)
        (isClosed_closure T V) hcl_sub
    exact ⟨V, ⟨⟨by linarith, by linarith⟩, rfl⟩, hVo, hcl_comp⟩
  have hR_uncount : ¬ (Set.univ : Set ℝ).Countable := fun h =>
    TINT_COR_00006_cantor.2.2.1 (h.mono (Set.subset_univ _))
  have hnot_sigma : ¬ TINT_DEF_00060_IsSigmaCompact T := by
    rintro ⟨K, hKc, hKun⟩
    have huniv : (Set.univ : Set ℝ) ⊆ ⋃ n, activeFibers (K n) := fun y _ => by
      have : (0, y) ∈ ⋃ n, K n := hKun.symm ▸ Set.mem_univ (0, y)
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp this
      exact Set.mem_iUnion.mpr ⟨n, 0, hn⟩
    exact hR_uncount ((Set.countable_iUnion fun n => (hK_fin_fibers (K n) (hKc n)).countable).mono huniv)
  have hnot_2nd : ¬ TINT_DEF_00060_IsSecondCountable T := by
    rintro ⟨B, _, hBbase⟩
    -- Para cada `y ∈ ℝ`, existe `n_y` tal que `(0, y) ∈ B n_y ⊆ ℝ × {y}` (inyectiva `ℝ → ℕ`)
    have hex : ∀ y : ℝ, ∃ n : ℕ, (0, y) ∈ B n ∧ B n ⊆ Set.univ ×ˢ ({y} : Set ℝ) := fun y =>
      hBbase (Set.univ ×ˢ {y}) (fun _ _ hx => ⟨1, zero_lt_one, fun _ _ => ⟨trivial, hx.2⟩⟩)
        (0, y) ⟨trivial, rfl⟩
    let idx : ℝ → ℕ := fun y => (hex y).choose
    have hinj : Function.Injective idx := by
      intro y₁ y₂ hEq
      have h1 : (0, y₁) ∈ B (idx y₂) := hEq ▸ (hex y₁).choose_spec.1
      have h2 := (hex y₂).choose_spec.2 h1
      exact Set.mem_singleton_iff.mp h2.2
    have hct_univ : (Set.univ : Set ℝ).Countable := by
      haveI : Countable ℝ := Function.Injective.countable hinj
      exact Set.countable_univ
    exact hR_uncount hct_univ
  -- Parte 2: `μ` es medida de Radon (`(R1)`, `(R2)`, `(R3)`)
  have hR1 : ∀ K : Set (ℝ × ℝ), TINT_DEF_00060_IsCompact T K → μ K < posInf := by
    intro K hKc
    have hfin := hK_fin_fibers K hKc
    change TINT_CEX_00039_fiberMeasureVal K < posInf
    rw [fiberMeasureVal_eq_finset_sum_of_finite hfin]
    have hterm_fin : ∀ y ∈ hfin.toFinset,
        TINT_DEF_00022_lebesgueMeasure1D (hSlice K y) < posInf := by
      intro y _
      obtain ⟨M, hM, hsub⟩ := hK_slice_bdd K hKc y
      have hK_mem := isCompact_mem_borelSigmaTop T hHaus hKc
      have hle := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
        (slice_lebesgue_of_prodDisc hK_mem y)
        (lebesgueMeasure1D_Icc (show -M ≤ M by linarith)).1 hsub).2.1
      rw [(lebesgueMeasure1D_Icc (show -M ≤ M by linarith)).2] at hle
      exact lt_of_le_of_lt hle (finite_lt_posInf _ _)
    suffices hfin_sum : ∀ F : Finset ℝ,
        (∀ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice K y) < posInf) →
        (∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice K y)) < posInf from
      hfin_sum hfin.toFinset hterm_fin
    intro F hF
    induction F using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_def]
      exact finite_lt_posInf 0 le_rfl
    | @insert y F hy ih =>
      rw [Finset.sum_insert hy]
      obtain ⟨r1, hr1, h1⟩ := (lt_posInf_iff_exists_finite _).mp (hF y (Finset.mem_insert_self y F))
      obtain ⟨r2, hr2, h2⟩ := (lt_posInf_iff_exists_finite _).mp
        (ih (fun z hz => hF z (Finset.mem_insert_of_mem hz)))
      rw [h1, h2, finite_add_finite]; exact finite_lt_posInf _ _
  have hR2 : ∀ A ∈ (TINT_DEF_00061_borelSigmaTop T).sets, TINT_DEF_00061_IsOuterRegular T μ A := by
    intro A hA
    refine isOuterRegular_of_forall_gt T μ hA fun s hs => ?_
    have hAfin : μ A < posInf := lt_of_lt_of_le hs (le_posInf s)
    have hAct : (activeFibers A).Countable := by
      by_contra hnc
      have hinf : μ A = posInf := by
        change TINT_CEX_00039_fiberMeasureVal A = posInf
        unfold TINT_CEX_00039_fiberMeasureVal; rw [if_neg hnc]
      exact (ne_of_lt hAfin) hinf
    obtain ⟨rA, hrA, hEqA⟩ := (lt_posInf_iff_exists_finite (μ A)).mp hAfin
    have hgap_ex : ∃ ε : ℝ, ∃ hε : 0 < ε, finite (rA + ε) (by linarith) < s := by
      rcases lt_or_eq_of_le (le_posInf s) with hsfin | rfl
      · obtain ⟨rs, hrs, hEqs⟩ := (lt_posInf_iff_exists_finite s).mp hsfin
        have hlt : rA < rs := by rw [hEqA, hEqs] at hs; exact hs
        refine ⟨(rs - rA) / 2, by linarith, ?_⟩
        rw [hEqs]; show rA + (rs - rA) / 2 < rs; linarith
      · exact ⟨1, zero_lt_one, finite_lt_posInf _ _⟩
    obtain ⟨ε, hε, hε_lt⟩ := hgap_ex
    by_cases hAne : (activeFibers A).Nonempty
    · obtain ⟨e, he_surj⟩ := hAct.exists_surjective hAne
      -- Para cada `y ∈ activeFibers A`, escogemos su primer índice `k(y) : ℕ` tal que `e (k y) = y`
      have hslice_fin : ∀ y ∈ activeFibers A,
          TINT_DEF_00022_lebesgueMeasure1D (hSlice A y) < posInf := by
        intro y hy
        have hle : TINT_DEF_00022_lebesgueMeasure1D (hSlice A y) ≤ μ A := by
          change _ ≤ TINT_CEX_00039_fiberMeasureVal A
          unfold TINT_CEX_00039_fiberMeasureVal; rw [if_pos hAct]
          exact le_nnSup ⟨{y}, fun z hz => by rwa [Finset.mem_singleton.mp hz], by simp⟩
        exact lt_of_le_of_lt hle hAfin
      let firstIdx : ∀ y : ℝ, y ∈ activeFibers A → ℕ := fun y hy =>
        Nat.find (he_surj ⟨y, hy⟩)
      have hfirst_inj : ∀ {y₁ y₂ : ℝ} (h₁ : y₁ ∈ activeFibers A) (h₂ : y₂ ∈ activeFibers A),
          firstIdx y₁ h₁ = firstIdx y₂ h₂ → y₁ = y₂ := by
        intro y₁ y₂ h₁ h₂ hEq
        have s1 : (e (firstIdx y₁ h₁)).1 = y₁ := congrArg Subtype.val (Nat.find_spec (he_surj ⟨y₁, h₁⟩))
        have s2 : (e (firstIdx y₂ h₂)).1 = y₂ := congrArg Subtype.val (Nat.find_spec (he_surj ⟨y₂, h₂⟩))
        rw [← s1, hEq, s2]
      have hexV : ∀ y : ℝ, (hy : y ∈ activeFibers A) →
          ∃ V : Set ℝ, IsRealOpen V ∧ hSlice A y ⊆ V ∧
            TINT_DEF_00022_lebesgueMeasure1D V <
              TINT_DEF_00022_lebesgueMeasure1D (hSlice A y) +
                ofReal (ε * (1 / 2 : ℝ) ^ (firstIdx y hy + 1)) := fun y hy =>
        lebesgue1D_outer_open_approx (slice_lebesgue_of_prodDisc hA y) (hslice_fin y hy) (by positivity)
      let Vy : ℝ → Set ℝ := fun y =>
        if hy : y ∈ activeFibers A then (hexV y hy).choose else ∅
      let U : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ∈ Vy p.2 }
      have hUo : T.IsOpen U := fun y => by
        change IsRealOpen (Vy y)
        dsimp only [Vy]
        split_ifs with hy
        · exact (hexV y hy).choose_spec.1
        · intro _ hx; exact False.elim hx
      have hAU : A ⊆ U := fun ⟨x, y⟩ hxy => by
        have hy : y ∈ activeFibers A := ⟨x, hxy⟩
        change x ∈ Vy y; dsimp only [Vy]; rw [dif_pos hy]
        exact (hexV y hy).choose_spec.2.1 hxy
      have hU_fib_sub : activeFibers U ⊆ activeFibers A := fun y ⟨x, hxy⟩ => by
        change x ∈ Vy y at hxy; dsimp only [Vy] at hxy
        split_ifs at hxy with hy
        · exact hy
        · exact False.elim hxy
      have hU_ct : (activeFibers U).Countable := hAct.mono hU_fib_sub
      have hU_le : μ U ≤ finite (rA + ε) (by linarith) := by
        change TINT_CEX_00039_fiberMeasureVal U ≤ _
        unfold TINT_CEX_00039_fiberMeasureVal; rw [if_pos hU_ct]
        refine nnSup_le ?_
        rintro _ ⟨F, hFsub, rfl⟩
        have hFsubA : ∀ y ∈ F, y ∈ activeFibers A := fun y hy => hU_fib_sub (hFsub y hy)
        have hle1 : ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice U y) ≤
            ∑ y ∈ F, (TINT_DEF_00022_lebesgueMeasure1D (hSlice A y) +
              ofReal (ε * (1 / 2 : ℝ) ^ (if hy : y ∈ activeFibers A then firstIdx y hy + 1 else 0))) := by
          refine nnFinset_sum_le_sum F _ _ fun y hyF => ?_
          have hy := hFsubA y hyF
          have hSl : hSlice U y = (hexV y hy).choose := by
            ext x; change x ∈ Vy y ↔ _; simp [Vy, hy]
          rw [hSl, dif_pos hy]
          exact le_of_lt (hexV y hy).choose_spec.2.2
        rw [Finset.sum_add_distrib] at hle1
        have hA_le : ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice A y) ≤ finite rA hrA := by
          rw [← hEqA]
          change _ ≤ TINT_CEX_00039_fiberMeasureVal A
          unfold TINT_CEX_00039_fiberMeasureVal; rw [if_pos hAct]
          exact le_nnSup ⟨F, hFsubA, rfl⟩
        have hE_le : ∑ y ∈ F,
            ofReal (ε * (1 / 2 : ℝ) ^ (if hy : y ∈ activeFibers A then firstIdx y hy + 1 else 0)) ≤
            ofReal ε := by
          -- Suma finita sobre índices inyectivos `k(y)` acotada por serie geométrica `= ε`
          let fIdx : ℝ → ℕ := fun y => if hy : y ∈ activeFibers A then firstIdx y hy else 0
          have hfIdx_inj : Set.InjOn fIdx (F : Set ℝ) := fun y₁ hy₁ y₂ hy₂ hEq => by
            have h1 := hFsubA y₁ hy₁; have h2 := hFsubA y₂ hy₂
            dsimp only [fIdx] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
            exact hfirst_inj h1 h2 hEq
          have hsum_img : ∑ y ∈ F,
              ofReal (ε * (1 / 2 : ℝ) ^ (if hy : y ∈ activeFibers A then firstIdx y hy + 1 else 0)) =
              ∑ k ∈ F.image fIdx, ofReal (ε * (1 / 2 : ℝ) ^ (k + 1)) := by
            rw [Finset.sum_image hfIdx_inj]
            refine Finset.sum_congr rfl fun y hy => ?_
            have h1 := hFsubA y hy
            simp [fIdx, h1]
          rw [hsum_img]
          have hgeo : TINT_DEF_00016_extSeries (fun k => ofReal (ε * (1 / 2 : ℝ) ^ (k + 1))) =
              ofReal ε := by
            have hhas : HasSum (fun k : ℕ => ε * (1 / 2 : ℝ) ^ (k + 1)) ε := by
              have h0 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
                have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
                norm_num at this; exact this
              have h1 := h0.mul_left (ε / 2)
              have hEq : (fun k : ℕ => ε / 2 * (1 / 2 : ℝ) ^ k) =
                  fun k : ℕ => ε * (1 / 2 : ℝ) ^ (k + 1) := by
                funext k; rw [pow_succ]; ring
              rw [hEq] at h1
              have hval : ε / 2 * 2 = ε := by ring
              rwa [hval] at h1
            rw [extSeries_ofReal_eq_tsum (fun k => by positivity) hhas.summable, hhas.tsum_eq]
          rw [← hgeo]
          exact finset_sum_le_extSeries (fun k => ofReal (ε * (1 / 2 : ℝ) ^ (k + 1))) (F.image fIdx)
        have htot := add_le_add' hA_le hE_le
        rw [ofReal_of_nonneg (le_of_lt hε), finite_add_finite] at htot
        exact hle1.trans htot
      exact ⟨U, hUo, hAU, lt_of_le_of_lt hU_le hε_lt⟩
    · have hAemp : A = ∅ := by
        ext ⟨x, y⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro hxy; exact hAne ⟨y, x, hxy⟩
      refine ⟨∅, T.isOpen_empty, hAemp.subset, ?_⟩
      rwa [← hAemp]
  have hR3 : ∀ U : Set (ℝ × ℝ), T.IsOpen U → TINT_DEF_00061_IsInnerRegular T μ U := by
    intro U hUo
    have hU_mem := isOpen_mem_borelSigmaTop T hUo
    refine isInnerRegular_of_forall_lt T hHaus μ hU_mem fun s hs => ?_
    -- Caso 1: `S(U)` es a lo sumo numerable
    by_cases hct : (activeFibers U).Countable
    · have hUeq : μ U = TINT_PRO_00023_nnSup
          { v | ∃ F : Finset ℝ, (∀ y ∈ F, y ∈ activeFibers U) ∧
            v = ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice U y) } := by
        change TINT_CEX_00039_fiberMeasureVal U = _
        unfold TINT_CEX_00039_fiberMeasureVal; rw [if_pos hct]
      rw [hUeq] at hs
      obtain ⟨_, ⟨F, hFsub, rfl⟩, hsF⟩ := exists_lt_of_lt_nnSup hs
      -- Para cada `y ∈ F`, `hSlice U y` es abierto en `ℝ`, aproximamos desde dentro por compactos
      obtain ⟨rs, hrs, hEqs⟩ := (lt_posInf_iff_exists_finite s).mp (lt_of_lt_of_le hsF (le_posInf _))
      -- Caso `F` contiene una fibra de medida infinita o todas finitas
      by_cases hexInf : ∃ y₀ ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice U y₀) = posInf
      · obtain ⟨y₀, _, hInf⟩ := hexInf
        have hlt : finite rs hrs < TINT_DEF_00022_lebesgueMeasure1D (hSlice U y₀) := by
          rw [hInf]; exact finite_lt_posInf _ _
        obtain ⟨m, a, b, hab, hsub, hm_gt⟩ := lebesgue1D_open_inner_compact (hUo y₀) hlt
        let K : Set (ℝ × ℝ) := ⋃ i : Fin m, (Set.Icc (a i) (b i) ×ˢ {y₀})
        have hKc : TINT_DEF_00060_IsCompact T K := by
          have hEq : K = ⋃ i ∈ (Finset.univ : Finset (Fin m)), (Set.Icc (a i) (b i) ×ˢ {y₀}) := by
            ext p; simp [K]
          rw [hEq]
          exact isCompact_finset_biUnion T Finset.univ fun i _ => isCompact_Icc_fiber (a i) (b i) y₀
        have hKU : K ⊆ U := by
          rintro ⟨x, y⟩ hx
          obtain ⟨i, hxI, hyEq⟩ := Set.mem_iUnion.mp hx
          have hy' : y = y₀ := Set.mem_singleton_iff.mp hyEq
          subst hy'
          exact hsub (Set.mem_iUnion.mpr ⟨i, hxI⟩)
        have hK_val : μ K ≥ TINT_DEF_00022_lebesgueMeasure1D (⋃ i : Fin m, Set.Icc (a i) (b i)) := by
          have hSl : hSlice K y₀ = ⋃ i : Fin m, Set.Icc (a i) (b i) := by
            ext x; simp [hSlice, K]
          have hKfin := hK_fin_fibers K hKc
          change _ ≤ TINT_CEX_00039_fiberMeasureVal K
          rw [fiberMeasureVal_eq_finset_sum_of_finite hKfin]
          by_cases hne : (⋃ i : Fin m, Set.Icc (a i) (b i)).Nonempty
          · have hy₀mem : y₀ ∈ hKfin.toFinset :=
              hKfin.mem_toFinset.mpr (show (hSlice K y₀).Nonempty by rwa [hSl])
            rw [← hSl]
            exact nnFinset_single_le_sum hKfin.toFinset
              (fun y => TINT_DEF_00022_lebesgueMeasure1D (hSlice K y)) hy₀mem
          · have hE : (⋃ i : Fin m, Set.Icc (a i) (b i)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
            rw [hE, TINT_DEF_00022_lebesgueMeasure1D.empty]; exact zero_le _
        exact ⟨K, hKc, hKU, lt_of_lt_of_le (hEqs ▸ hm_gt) hK_val⟩
      · push Not at hexInf
        have hF_fin : ∀ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice U y) < posInf :=
          fun y hy => ne_posInf_iff_lt_posInf.mp (hexInf y hy)
        have hFsum_fin : (∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice U y)) < posInf := by
          clear hsF
          induction F using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, zero_def]
            exact finite_lt_posInf 0 le_rfl
          | @insert y F hy ih =>
            rw [Finset.sum_insert hy]
            obtain ⟨r1, hr1, h1⟩ := (lt_posInf_iff_exists_finite _).mp (hF_fin y (Finset.mem_insert_self y F))
            obtain ⟨r2, hr2, h2⟩ := (lt_posInf_iff_exists_finite _).mp
              (ih (fun z hz => hFsub z (Finset.mem_insert_of_mem hz))
                (fun z hz => hexInf z (Finset.mem_insert_of_mem hz))
                (fun z hz => hF_fin z (Finset.mem_insert_of_mem hz)))
            rw [h1, h2, finite_add_finite]; exact finite_lt_posInf _ _
        obtain ⟨rF, hrF, hEqF⟩ := (lt_posInf_iff_exists_finite _).mp hFsum_fin
        have hgap : 0 < rF - rs := by rw [hEqs, hEqF] at hsF; exact sub_pos.mpr hsF
        let δ : ℝ := (rF - rs) / ((F.card : ℝ) + 1)
        have hδ : 0 < δ := div_pos hgap (by positivity)
        have hexKy : ∀ y ∈ F, ∃ Ky : Set (ℝ × ℝ),
            TINT_DEF_00060_IsCompact T Ky ∧ Ky ⊆ U ∧ Ky ⊆ Set.univ ×ˢ {y} ∧
            TINT_DEF_00022_lebesgueMeasure1D (hSlice U y) <
              TINT_DEF_00022_lebesgueMeasure1D (hSlice Ky y) + ofReal δ := by
          intro y hyF
          obtain ⟨ry, hry, hEqy⟩ := (lt_posInf_iff_exists_finite _).mp (hF_fin y hyF)
          by_cases hry0 : ry < δ
          · refine ⟨∅, isCompact_empty T, Set.empty_subset U, Set.empty_subset _, ?_⟩
            have hE : hSlice (∅ : Set (ℝ × ℝ)) y = ∅ := rfl
            rw [hE, TINT_DEF_00022_lebesgueMeasure1D.empty, zero_add, hEqy,
              ofReal_of_nonneg (le_of_lt hδ)]
            exact hry0
          · push Not at hry0
            have hlt : finite (ry - δ) (by linarith) < TINT_DEF_00022_lebesgueMeasure1D (hSlice U y) := by
              rw [hEqy]; show ry - δ < ry; linarith
            obtain ⟨m, a, b, hab, hsub, hm_gt⟩ := lebesgue1D_open_inner_compact (hUo y) hlt
            let Ky : Set (ℝ × ℝ) := ⋃ i : Fin m, (Set.Icc (a i) (b i) ×ˢ {y})
            have hKyc : TINT_DEF_00060_IsCompact T Ky := by
              have hEq : Ky = ⋃ i ∈ (Finset.univ : Finset (Fin m)), (Set.Icc (a i) (b i) ×ˢ {y}) := by
                ext p; simp [Ky]
              rw [hEq]
              exact isCompact_finset_biUnion T Finset.univ fun i _ => isCompact_Icc_fiber (a i) (b i) y
            have hSl : hSlice Ky y = ⋃ i : Fin m, Set.Icc (a i) (b i) := by
              ext x; simp [hSlice, Ky]
            have hKyU : Ky ⊆ U := by
              rintro ⟨x, z⟩ hx
              obtain ⟨i, hxI, hzEq⟩ := Set.mem_iUnion.mp hx
              have hz' : z = y := Set.mem_singleton_iff.mp hzEq
              subst hz'; exact hsub (Set.mem_iUnion.mpr ⟨i, hxI⟩)
            have hKy_fib : Ky ⊆ Set.univ ×ˢ {y} := by
              rintro ⟨x, z⟩ hx
              obtain ⟨i, _, hzEq⟩ := Set.mem_iUnion.mp hx
              exact ⟨trivial, hzEq⟩
            refine ⟨Ky, hKyc, hKyU, hKy_fib, ?_⟩
            rw [hSl, hEqy]
            have hU_fin_y : TINT_DEF_00022_lebesgueMeasure1D (⋃ i : Fin m, Set.Icc (a i) (b i)) < posInf :=
              lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
                (by rw [← hSl]; exact slice_lebesgue_of_prodDisc (isCompact_mem_borelSigmaTop T hHaus hKyc) y)
                (slice_lebesgue_of_prodDisc hU_mem y) hsub).2.1 (hF_fin y hyF)
            obtain ⟨rK, hrK, hEqK⟩ := (lt_posInf_iff_exists_finite _).mp hU_fin_y
            rw [hEqK] at hm_gt ⊢
            rw [ofReal_of_nonneg (le_of_lt hδ), finite_add_finite]
            have hgtR : ry - δ < rK := hm_gt
            show ry < rK + δ; linarith
        let Ky : ℝ → Set (ℝ × ℝ) := fun y => if hy : y ∈ F then (hexKy y hy).choose else ∅
        let K : Set (ℝ × ℝ) := ⋃ y ∈ F, Ky y
        have hKc : TINT_DEF_00060_IsCompact T K :=
          isCompact_finset_biUnion T F fun y hy => by dsimp only [Ky]; rw [dif_pos hy]; exact (hexKy y hy).choose_spec.1
        have hKU : K ⊆ U := by
          intro p hp
          obtain ⟨y, hyF, hpy⟩ := Set.mem_iUnion₂.mp hp
          dsimp only [Ky] at hpy; rw [dif_pos hyF] at hpy
          exact (hexKy y hyF).choose_spec.2.1 hpy
        have hK_sl : ∀ y ∈ F, hSlice K y = hSlice (Ky y) y := by
          intro y hyF
          ext x
          simp only [hSlice, K, Set.mem_iUnion]
          constructor
          · rintro ⟨z, hzF, hxz⟩
            have hfib : (x, y) ∈ Set.univ ×ˢ {z} := by
              dsimp only [Ky] at hxz; rw [dif_pos hzF] at hxz
              exact (hexKy z hzF).choose_spec.2.2.1 hxz
            have hzy : y = z := Set.mem_singleton_iff.mp hfib.2
            subst hzy; exact hxz
          · intro hxy; exact ⟨y, hyF, hxy⟩
        have hK_ge : ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice K y) ≤ μ K := by
          have hKfin := hK_fin_fibers K hKc
          change _ ≤ TINT_CEX_00039_fiberMeasureVal K
          rw [fiberMeasureVal_eq_finset_sum_of_finite hKfin]
          let F' := F.filter (fun y => y ∈ activeFibers K)
          have h1 : ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice K y) =
              ∑ y ∈ F', TINT_DEF_00022_lebesgueMeasure1D (hSlice K y) := by
            rw [← Finset.sum_filter_add_sum_filter_not F (fun y => y ∈ activeFibers K)]
            have hz : ∑ y ∈ F.filter (fun y => ¬ y ∈ activeFibers K),
                TINT_DEF_00022_lebesgueMeasure1D (hSlice K y) = 0 :=
              Finset.sum_eq_zero fun y hy => by
                have hemp : hSlice K y = ∅ := Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hy).2
                rw [hemp, TINT_DEF_00022_lebesgueMeasure1D.empty]
            rw [hz, add_zero]
          rw [h1]
          exact sum_le_sum_of_subset (fun y hy => hKfin.mem_toFinset.mpr (Finset.mem_filter.mp hy).2) _
        have hsum_le : ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice U y) ≤
            (∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice K y)) + ofReal ((F.card : ℝ) * δ) := by
          have h1 : ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice U y) ≤
              ∑ y ∈ F, (TINT_DEF_00022_lebesgueMeasure1D (hSlice K y) + ofReal δ) := by
            refine nnFinset_sum_le_sum F _ _ fun y hyF => ?_
            rw [hK_sl y hyF]
            dsimp only [Ky]; rw [dif_pos hyF]
            exact le_of_lt (hexKy y hyF).choose_spec.2.2.2
          rw [Finset.sum_add_distrib] at h1
          have h2 : ∑ _y ∈ F, ofReal δ = ofReal ((F.card : ℝ) * δ) := by
            rw [sum_finite F (fun _ => δ) (fun _ _ => le_of_lt hδ)]
            simp [Finset.sum_const, nsmul_eq_mul]
          rwa [h2] at h1
        have hK_fin : μ K < posInf := hR1 K hKc
        obtain ⟨rK, hrK, hEqK⟩ := (lt_posInf_iff_exists_finite (μ K)).mp hK_fin
        have hrF_le : rF ≤ rK + (F.card : ℝ) * δ := by
          have h2 : finite rF hrF ≤ finite rK hrK + ofReal ((F.card : ℝ) * δ) := by
            rw [← hEqF, ← hEqK]
            exact hsum_le.trans (add_le_add' hK_ge le_rfl)
          rw [ofReal_of_nonneg (by positivity), finite_add_finite] at h2
          exact h2
        have hmul_lt : (F.card : ℝ) * δ < rF - rs := by
          dsimp only [δ]
          have hden : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hden]
          nlinarith
        exact ⟨K, hKc, hKU, by rw [hEqs, hEqK]; show rs < rK; linarith⟩
    -- Caso 2: `S(U)` es no numerable (`μ(U) = +∞`): algún `A_m = {y | λ₁(U^y) > 1/(m+1)}` es infinito
    · obtain ⟨rs, hrs, hEqs⟩ := (lt_posInf_iff_exists_finite s).mp (lt_of_lt_of_le hs (le_posInf _))
      let Am : ℕ → Set ℝ := fun m =>
        { y ∈ activeFibers U | ofReal (1 / ((m : ℝ) + 1)) < TINT_DEF_00022_lebesgueMeasure1D (hSlice U y) }
      have hAm_un : activeFibers U ⊆ ⋃ m : ℕ, Am m := by
        intro y ⟨x, hxy⟩
        obtain ⟨r, hr, hb⟩ := hUo y x hxy
        have hIcc_sub : Set.Icc (x - r / 2) (x + r / 2) ⊆ hSlice U y := fun z ⟨h1, h2⟩ =>
          hb z (abs_lt.mpr ⟨by linarith, by linarith⟩)
        have hle := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
          (lebesgueMeasure1D_Icc (show x - r / 2 ≤ x + r / 2 by linarith)).1
          (slice_lebesgue_of_prodDisc hU_mem y) hIcc_sub).2.1
        rw [(lebesgueMeasure1D_Icc (show x - r / 2 ≤ x + r / 2 by linarith)).2] at hle
        have hlen : x + r / 2 - (x - r / 2) = r := by ring
        rw [hlen] at hle
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
        refine Set.mem_iUnion.mpr ⟨m, ⟨x, hxy⟩, lt_of_lt_of_le ?_ hle⟩
        rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (le_of_lt hr)]
        exact hm
      have hex_inf : ∃ m₀ : ℕ, (Am m₀).Infinite := by
        by_contra hall
        push Not at hall
        have hct' : (activeFibers U).Countable :=
          (Set.countable_iUnion fun m => (hall m).countable).mono hAm_un
        exact hct hct'
      obtain ⟨m₀, hm₀_inf⟩ := hex_inf
      obtain ⟨N, hN⟩ := exists_nat_gt (rs * ((m₀ : ℝ) + 1))
      obtain ⟨F, hFsub, hFcard⟩ := hm₀_inf.exists_subset_card_eq (N + 1)
      have hexKy : ∀ y ∈ F, ∃ Ky : Set (ℝ × ℝ),
          TINT_DEF_00060_IsCompact T Ky ∧ Ky ⊆ U ∧ Ky ⊆ Set.univ ×ˢ {y} ∧
          ofReal (1 / ((m₀ : ℝ) + 1)) < TINT_DEF_00022_lebesgueMeasure1D (hSlice Ky y) := by
        intro y hyF
        have hlt := (hFsub hyF).2
        obtain ⟨m, a, b, hab, hsub, hm_gt⟩ := lebesgue1D_open_inner_compact (hUo y) hlt
        let Ky : Set (ℝ × ℝ) := ⋃ i : Fin m, (Set.Icc (a i) (b i) ×ˢ {y})
        have hKyc : TINT_DEF_00060_IsCompact T Ky := by
          have hEq : Ky = ⋃ i ∈ (Finset.univ : Finset (Fin m)), (Set.Icc (a i) (b i) ×ˢ {y}) := by
            ext p; simp [Ky]
          rw [hEq]
          exact isCompact_finset_biUnion T Finset.univ fun i _ => isCompact_Icc_fiber (a i) (b i) y
        have hSl : hSlice Ky y = ⋃ i : Fin m, Set.Icc (a i) (b i) := by
          ext x; simp [hSlice, Ky]
        refine ⟨Ky, hKyc, ?_, ?_, by rwa [hSl]⟩
        · rintro ⟨x, z⟩ hx
          obtain ⟨i, hxI, hzEq⟩ := Set.mem_iUnion.mp hx
          have hz' : z = y := Set.mem_singleton_iff.mp hzEq
          subst hz'; exact hsub (Set.mem_iUnion.mpr ⟨i, hxI⟩)
        · rintro ⟨x, z⟩ hx
          obtain ⟨i, _, hzEq⟩ := Set.mem_iUnion.mp hx
          exact ⟨trivial, hzEq⟩
      let Ky : ℝ → Set (ℝ × ℝ) := fun y => if hy : y ∈ F then (hexKy y hy).choose else ∅
      let K : Set (ℝ × ℝ) := ⋃ y ∈ F, Ky y
      have hKc : TINT_DEF_00060_IsCompact T K :=
        isCompact_finset_biUnion T F fun y hy => by dsimp only [Ky]; rw [dif_pos hy]; exact (hexKy y hy).choose_spec.1
      have hKU : K ⊆ U := by
        intro p hp
        obtain ⟨y, hyF, hpy⟩ := Set.mem_iUnion₂.mp hp
        dsimp only [Ky] at hpy; rw [dif_pos hyF] at hpy
        exact (hexKy y hyF).choose_spec.2.1 hpy
      have hK_sl : ∀ y ∈ F, hSlice K y = hSlice (Ky y) y := by
        intro y hyF
        ext x; simp only [hSlice, K, Set.mem_iUnion]
        constructor
        · rintro ⟨z, hzF, hxz⟩
          have hfib : (x, y) ∈ Set.univ ×ˢ {z} := by
            dsimp only [Ky] at hxz; rw [dif_pos hzF] at hxz
            exact (hexKy z hzF).choose_spec.2.2.1 hxz
          have hzy : y = z := Set.mem_singleton_iff.mp hfib.2
          subst hzy; exact hxz
        · intro hxy; exact ⟨y, hyF, hxy⟩
      have hK_ge : ∑ y ∈ F, ofReal (1 / ((m₀ : ℝ) + 1)) ≤ μ K := by
        have hKfin := hK_fin_fibers K hKc
        change _ ≤ TINT_CEX_00039_fiberMeasureVal K
        rw [fiberMeasureVal_eq_finset_sum_of_finite hKfin]
        have h1 : ∑ y ∈ F, ofReal (1 / ((m₀ : ℝ) + 1)) ≤
            ∑ y ∈ F, TINT_DEF_00022_lebesgueMeasure1D (hSlice K y) := by
          refine nnFinset_sum_le_sum F _ _ fun y hyF => ?_
          rw [hK_sl y hyF]
          dsimp only [Ky]; rw [dif_pos hyF]
          exact le_of_lt (hexKy y hyF).choose_spec.2.2.2
        have hF_in_K : F ⊆ hKfin.toFinset := fun y hyF => by
          refine hKfin.mem_toFinset.mpr ?_
          by_contra hne
          have hemp : hSlice K y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          have hgt := (hexKy y hyF).choose_spec.2.2.2
          have hEq := hK_sl y hyF
          dsimp only [Ky] at hEq; rw [dif_pos hyF] at hEq
          rw [← hEq, hemp, TINT_DEF_00022_lebesgueMeasure1D.empty] at hgt
          exact not_lt_of_ge (zero_le _) hgt
        exact h1.trans (sum_le_sum_of_subset hF_in_K _)
      have hsum_val : ∑ _y ∈ F, ofReal (1 / ((m₀ : ℝ) + 1)) =
          ofReal (((N : ℝ) + 1) / ((m₀ : ℝ) + 1)) := by
        rw [sum_finite F (fun _ => 1 / ((m₀ : ℝ) + 1)) (fun _ _ => by positivity)]
        simp only [Finset.sum_const, hFcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        congr 1; ring
      have hlt_rs : s < ofReal (((N : ℝ) + 1) / ((m₀ : ℝ) + 1)) := by
        rw [hEqs, ofReal_of_nonneg (by positivity)]
        show rs < ((N : ℝ) + 1) / ((m₀ : ℝ) + 1)
        rw [lt_div_iff₀ (by positivity)]
        linarith
      exact ⟨K, hKc, hKU, lt_of_lt_of_le (hsum_val ▸ hlt_rs) hK_ge⟩
  -- Parte 3: `E = {0} × ℝ` es cerrado boreliano con `μ(E) = +∞`, pero `μ(K) = 0` para todo `K ⊆ E` compacto
  have hE_closed : TINT_DEF_00060_IsClosed T E := by
    intro y x hx
    change x ≠ 0 at hx
    obtain ⟨r, hr, hb⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z : ℝ, |z - x| < r → z ≠ 0 :=
      ⟨|x|, abs_pos.mpr hx, fun z hz hz0 => by subst hz0; simp at hz⟩
    exact ⟨r, hr, fun z hz => hb z hz⟩
  have hE_borel : E ∈ (TINT_DEF_00061_borelSigmaTop T).sets :=
    isClosed_mem_borelSigmaTop T hE_closed
  have hE_fib : activeFibers E = Set.univ := by
    ext y; simp only [activeFibers, hSlice, E, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨0, rfl⟩
  have hE_inf : μ E = posInf := by
    change TINT_CEX_00039_fiberMeasureVal E = posInf
    unfold TINT_CEX_00039_fiberMeasureVal
    rw [if_neg (by rw [hE_fib]; exact hR_uncount)]
  have hK_zero : ∀ K : Set (ℝ × ℝ), TINT_DEF_00060_IsCompact T K → K ⊆ E → μ K = 0 := by
    intro K hKc hKE
    have hfin := hK_fin_fibers K hKc
    change TINT_CEX_00039_fiberMeasureVal K = 0
    rw [fiberMeasureVal_eq_finset_sum_of_finite hfin]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hsub0 : hSlice K y ⊆ Set.Icc (0 : ℝ) 0 := fun x hx => by
      have hx0 : x = 0 := hKE hx
      rw [hx0]; exact ⟨le_rfl, le_rfl⟩
    have hK_mem := isCompact_mem_borelSigmaTop T hHaus hKc
    have hle := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
      (slice_lebesgue_of_prodDisc hK_mem y)
      (lebesgueMeasure1D_Icc (le_rfl : (0 : ℝ) ≤ 0)).1 hsub0).2.1
    rw [(lebesgueMeasure1D_Icc (le_rfl : (0 : ℝ) ≤ 0)).2] at hle
    have h0 : ofReal ((0 : ℝ) - 0) = 0 := by simp [zero_def]
    rw [h0] at hle
    exact le_antisymm hle (zero_le _)
  have hE_not_inner : ¬ TINT_DEF_00061_IsInnerRegular T μ E := by
    intro hIR
    have hsup0 : TINT_PRO_00023_nnSup
        { s | ∃ K : Set (ℝ × ℝ), TINT_DEF_00060_IsCompact T K ∧ K ⊆ E ∧ s = μ K } = 0 := by
      refine le_antisymm ?_ (zero_le _)
      refine nnSup_le ?_
      rintro _ ⟨K, hKc, hKE, rfl⟩
      rw [hK_zero K hKc hKE]
    unfold TINT_DEF_00061_IsInnerRegular at hIR
    rw [hE_inf, hsup0] at hIR
    cases hIR
  exact ⟨⟨hLCH, hnot_sigma, hnot_2nd⟩, ⟨hR1, hR2, hR3⟩,
    ⟨hE_closed, hE_borel, hE_inf, hK_zero, hE_not_inner⟩⟩

end TratadoIntegracion.Chapter16.RadonMeasures
