import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter1.BarrowDirichlet
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.RiemannEquiv
import TratadoIntegracion.Chapter2.AlgebraProperties
import TratadoIntegracion.Chapter2.Pathologies
import TratadoIntegracion.Chapter2.FTC
import TratadoIntegracion.Chapter4.UniformLimits
import TratadoIntegracion.Chapter4.SmithVolterraCantor
import TratadoIntegracion.Chapter4.Volterra
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Capítulo 6, Secciones 6.6–6.7 — Comparación exacta Riemann–Lebesgue y rescate de Volterra (1881)

Certificación en nivel `lean-structural` de los cuatro resultados de §§6.6–6.7 de `TINT-C06 v1.0.0`
(todos con `choice-use: AC_omega`, heredado únicamente de la medida de Lebesgue `λ₁` del Capítulo 5):

- `TINT-THM-00032` (§6.6.1, `AC_omega`): Comparación exacta entre Riemann–Darboux y Lebesgue sobre
  `[a, b]` (envolventes diádicas Borel-medibles `u_k, v_k` con límites `u, v`, coincidencia
  `∫_{[a, b]} f dλ₁ = ∫_a^b f(x) dx` para toda `f ∈ ℛ([a, b])` vía completitud de `λ₁`, e
  inclusión estricta `ℛ([a, b]) ⊂neq ℒ¹([a, b], λ₁)` resolviendo la Crisis I con Dirichlet `D`,
  la sucesión `TINT-CEX-00010` y la indicatriz de Smith–Volterra–Cantor `1_K`).
- `TINT-CEX-00016` (§6.6.2, `AC_omega`): Escalera armónica alternada `s(x) = (-1)^{k-1}/k` en
  `[k - 1, k)`, cuya integral impropia de Riemann `lim_{R → ∞} ∫_0^R s(x) dx` converge a un
  real finito `L` pero `∫ |s| = ∫ s⁺ = ∫ s⁻ = +∞` (`s ∉ ℒ¹([0, +∞), λ₁)`).
- `TINT-THM-00033` (§6.7.1, `AC_omega`): Teorema Fundamental del Cálculo de Lebesgue para
  derivadas acotadas: si `F` es derivable en todo `[a, b]` con `|F'| ≤ M`, entonces `F'` es
  Borel-medible sobre `[a, b]`, pertenece a `ℒ¹([a, b], λ₁)` y `∫_{[a, b]} F' dλ₁ = F(b) - F(a)`.
- `TINT-COR-00009` (§6.7.2, `AC_omega`): Rescate integral de la función de Volterra (1881)
  (`TINT-DEF-00014`, `TINT-THM-00021`): `V' ∉ ℛ([0, 1])`, pero `V'` es Borel-medible, pertenece
  a `ℒ¹([0, 1], λ₁)` y `∫_{[0, 1]} V' dλ₁ = V(1) - V(0) = 0`.

Sin importaciones de teoría de la medida, integrales ni reales extendidos preconstruidos
de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter6.RiemannComparisonVolterra

open Function
open Filter
open TratadoIntegracion.Chapter1.BarrowDirichlet
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.RiemannEquiv
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.Pathologies
open TratadoIntegracion.Chapter2.FTC
open TratadoIntegracion.Chapter4.UniformLimits
open TratadoIntegracion.Chapter4.SmithVolterraCantor
open TratadoIntegracion.Chapter4.Volterra
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence

/-! ### Auxiliares generales para integrales de funciones reales y funciones escalonadas en `λ₁` -/

/-- Integral `ℒ¹` de un escalar real por una indicatriz medible de medida finita. -/
lemma l1_real_smul_indicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets) (hEfin : μ E < posInf) (c : ℝ) :
    L1IntegrableR μ (fun x => c * TINT_DEF_00024_indicator E x) ∧
      l1IntegralR μ (fun x => c * TINT_DEF_00024_indicator E x) = c * (μ E).toReal := by
  have hind_int : L1IntegrableR μ (TINT_DEF_00024_indicator E) := by
    rw [L1IntegrableR, TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨realMeasurable_indicator hE, ?_⟩
    have hEq : (fun x => extAbs (ofRealFun (TINT_DEF_00024_indicator E) x)) =
        TINT_DEF_00024_nnIndicator E := by
      ext x; unfold ofRealFun TINT_DEF_00024_indicator TINT_DEF_00024_nnIndicator
      split_ifs
      · rw [DominatedConvergence.extAbs_finite, abs_one, ofReal_of_nonneg zero_le_one]; rfl
      · rw [DominatedConvergence.extAbs_finite, abs_zero, ofReal_of_nonneg (le_refl 0)]; rfl
    rw [hEq, nnIntegral_indicator μ hE]; exact hEfin
  have hind_val : l1IntegralR μ (TINT_DEF_00024_indicator E) = (μ E).toReal := by
    rw [l1IntegralR_of_nonneg μ (indicator_nonneg E)]
    have hEq : (fun x => ofReal (TINT_DEF_00024_indicator E x)) = TINT_DEF_00024_nnIndicator E := by
      ext x; unfold TINT_DEF_00024_indicator TINT_DEF_00024_nnIndicator
      split_ifs
      · rw [ofReal_of_nonneg zero_le_one]; rfl
      · rw [ofReal_of_nonneg (le_refl 0)]; rfl
    rw [hEq, nnIntegral_indicator μ hE]
  have hsmul := l1_smul μ hind_int c
  have hEq_fun : (fun x => extSmul c (ofRealFun (TINT_DEF_00024_indicator E) x)) =
      ofRealFun (fun x => c * TINT_DEF_00024_indicator E x) := by
    ext x; rfl
  rw [hEq_fun] at hsmul
  exact ⟨hsmul.1, by rw [l1IntegralR, hsmul.2, ← l1IntegralR, hind_val]⟩

/-- Linealidad real para sumas finitas en `ℒ¹(μ)`. -/
lemma l1_finset_sum_real {X ι : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, L1IntegrableR μ (f i)) :
    L1IntegrableR μ (fun x => ∑ i ∈ s, f i x) ∧
      l1IntegralR μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, l1IntegralR μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : L1IntegrableR μ (fun _ => (0 : ℝ)) := by
      rw [L1IntegrableR, TINT_DEF_00028_l1Integrable_iff_abs]
      refine ⟨extMeasurable_const M (.finite 0), ?_⟩
      have hEq2 : (fun x : X => extAbs (ofRealFun (fun _ => (0 : ℝ)) x)) = fun _ => 0 := by
        ext x; unfold ofRealFun; rw [DominatedConvergence.extAbs_finite, abs_zero, ofReal_of_nonneg (le_refl 0)]; rfl
      rw [hEq2, (TINT_PRO_00032_zero_and_finite_ae μ
        (show TINT_DEF_00023_NNMeasurable M (fun _ => 0) from extMeasurable_const M (.finite 0))).1.mpr
        (ae_of_all μ fun _ => rfl)]
      exact (lt_posInf_iff_exists_finite 0).mpr ⟨0, le_refl 0, rfl⟩
    have hv0 : l1IntegralR μ (fun _ => (0 : ℝ)) = 0 := by
      rw [l1IntegralR_of_nonneg μ (fun _ => le_refl 0)]
      have hEq2 : (fun _ : X => ofReal (0 : ℝ)) = fun _ => 0 := by
        ext _; rw [ofReal_of_nonneg (le_refl 0)]; rfl
      rw [hEq2, (TINT_PRO_00032_zero_and_finite_ae μ
        (show TINT_DEF_00023_NNMeasurable M (fun _ => 0) from extMeasurable_const M (.finite 0))).1.mpr
        (ae_of_all μ fun _ => rfl)]
      rfl
    simpa using And.intro h0 hv0
  | @insert a s ha ih =>
    have hfa : L1IntegrableR μ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := l1_add μ hfa hfs.1
    have hEq_fun : TINT_DEF_00028_l1Add (ofRealFun (f a)) (ofRealFun (fun x => ∑ i ∈ s, f i x)) =
        ofRealFun (fun x => ∑ i ∈ insert a s, f i x) := by
      ext x
      rw [l1Add_ofRealFun]; unfold ofRealFun; dsimp only
      rw [Finset.sum_insert ha]
    rw [hEq_fun] at hadd
    refine ⟨hadd.1, ?_⟩
    rw [Finset.sum_insert ha, l1IntegralR, hadd.2, ← l1IntegralR, ← l1IntegralR, hfs.2]

/-- Medibilidad de sumas finitas de funciones reales medibles. -/
lemma realMeasurable_finset_sum {X ι : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, TINT_DEF_00023_RealMeasurable M (f i)) :
    TINT_DEF_00023_RealMeasurable M (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hEq : (fun x : X => ∑ i ∈ (∅ : Finset ι), f i x) = fun _ => (0 : ℝ) :=
      funext fun _ => Finset.sum_empty
    rw [hEq]
    exact extMeasurable_const M (.finite 0)
  | @insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hEq]
    exact realMeasurable_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Igualdad de `l1IntegralOnR μ E f` con `l1IntegralR μ (fun x => f x * indicator E x)`. -/
lemma l1IntegralOnR_eq_mul_indicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (E : Set X) (f : X → ℝ) :
    l1IntegralOnR μ E f = l1IntegralR μ (fun x => f x * TINT_DEF_00024_indicator E x) := by
  unfold l1IntegralOnR l1IntegralR TINT_DEF_00028_l1IntegralOn
  congr 1

/-- Medibilidad Borel de intervalos cerrados y semiabiertos en `ℝ`. -/
lemma Icc_mem_borelR (a b : ℝ) : Set.Icc a b ∈ TINT_DEF_00019_borelSigmaR.sets := by
  have hcl : IsClosed (Set.Icc a b) := isClosed_Icc
  have hco : (Set.Icc a b)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
    fun _ hM => hM (Set.mem_setOf_eq.mpr hcl.isOpen_compl)
  simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco

lemma Ioc_mem_borelR (a b : ℝ) : Set.Ioc a b ∈ TINT_DEF_00019_borelSigmaR.sets := by
  have hEq : Set.Ioc a b = Set.Ioi a ∩ Set.Iic b := rfl
  rw [hEq]
  have ho : Set.Ioi a ∈ TINT_DEF_00019_borelSigmaR.sets :=
    fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioi)
  have hc : Set.Iic b ∈ TINT_DEF_00019_borelSigmaR.sets := by
    have hco : (Set.Iic b)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Iic.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco
  exact TINT_DEF_00019_borelSigmaR.inter_mem ho hc

lemma Ico_mem_borelR (a b : ℝ) : Set.Ico a b ∈ TINT_DEF_00019_borelSigmaR.sets := by
  have hEq : Set.Ico a b = Set.Ici a ∩ Set.Iio b := rfl
  rw [hEq]
  have hc : Set.Ici a ∈ TINT_DEF_00019_borelSigmaR.sets := by
    have hco : (Set.Ici a)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Ici.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco
  have ho : Set.Iio b ∈ TINT_DEF_00019_borelSigmaR.sets :=
    fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Iio)
  exact TINT_DEF_00019_borelSigmaR.inter_mem hc ho

lemma singleton_mem_borelR (a : ℝ) : ({a} : Set ℝ) ∈ TINT_DEF_00019_borelSigmaR.sets := by
  have hco : ({a} : Set ℝ)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
    fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_singleton.isOpen_compl)
  simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco

/-- Completitud de la medida de Lebesgue 1D `λ₁` (corolario directo de Carathéodory). -/
lemma lebesgueMeasure1D_isComplete : TINT_DEF_00020_IsComplete TINT_DEF_00022_lebesgueMeasure1D :=
  (TINT_THM_00024_caratheodory TINT_DEF_00022_lebesgueOuter1D).2

/-- Convergencia monótona acotada en `ℝ`: toda sucesión creciente y acotada superiormente converge
a su supremo `sSup`. -/
lemma tendsto_sSup_of_monotone_bddAbove {a : ℕ → ℝ} (hmono : Monotone a)
    {M : ℝ} (hM : ∀ k, a k ≤ M) :
    Tendsto a atTop (nhds (sSup (Set.range a))) := by
  have hbdd : BddAbove (Set.range a) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hM k⟩
  have hne : (Set.range a).Nonempty := ⟨a 0, 0, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup (Set.range a)) hε)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle1 : a N ≤ a k := hmono hk
  have hle2 : a k ≤ sSup (Set.range a) := le_csSup hbdd ⟨k, rfl⟩
  exact ⟨by linarith, by linarith⟩

/-- Convergencia monótona acotada en `ℝ`: toda sucesión decreciente y acotada inferiormente converge
a su ínfimo `sInf`. -/
lemma tendsto_sInf_of_antitone_bddBelow {a : ℕ → ℝ} (hanti : Antitone a)
    {m : ℝ} (hm : ∀ k, m ≤ a k) :
    Tendsto a atTop (nhds (sInf (Set.range a))) := by
  have hbdd : BddBelow (Set.range a) := ⟨m, by rintro _ ⟨k, rfl⟩; exact hm k⟩
  have hne : (Set.range a).Nonempty := ⟨a 0, 0, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf (Set.range a)) hε)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle1 : a k ≤ a N := hanti hk
  have hle2 : sInf (Set.range a) ≤ a k := csInf_le hbdd ⟨k, rfl⟩
  exact ⟨by linarith, by linarith⟩

/-! ### `TINT-THM-00032` (§6.6.1, `choice-use: AC_omega`): Comparación exacta Riemann–Darboux vs. Lebesgue -/

/-- Partición diádica `D_k` de `[a, b]` en `2^(k+1)` subintervalos iguales. -/
noncomputable def TINT_THM_00032_dyadicPart {a b : ℝ} (hab : a < b) (k : ℕ) :
    TINT_DEF_00003_Partition a b hab :=
  TINT_LEM_00003_equidistant hab (2 ^ (k + 1)) (Nat.one_le_pow (k + 1) 2 (by norm_num))

/-- Celda disjunta `J_{k, j}` de la partición `P`: cerrada para `j = 0`, semiabierta `(x_{j-1}, x_j]`
para `j > 0`. -/
def partitionCell {a b : ℝ} {hab : a < b} (P : TINT_DEF_00003_Partition a b hab)
    (j : Fin P.n) : Set ℝ :=
  if j.val = 0 then Set.Icc (P.leftPt j) (P.rightPt j) else Set.Ioc (P.leftPt j) (P.rightPt j)

lemma partitionCell_borel {a b : ℝ} {hab : a < b} (P : TINT_DEF_00003_Partition a b hab)
    (j : Fin P.n) : partitionCell P j ∈ TINT_DEF_00019_borelSigmaR.sets := by
  unfold partitionCell
  split_ifs
  · exact Icc_mem_borelR _ _
  · exact Ioc_mem_borelR _ _

lemma partitionCell_subset_subinterval {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (j : Fin P.n) :
    partitionCell P j ⊆ Set.Icc (P.leftPt j) (P.rightPt j) := by
  unfold partitionCell
  split_ifs
  · exact Set.Subset.rfl
  · exact Set.Ioc_subset_Icc_self

lemma partitionCell_measure {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (j : Fin P.n) :
    TINT_DEF_00022_lebesgueMeasure1D (partitionCell P j) = ofReal (P.width j) := by
  unfold partitionCell TINT_DEF_00003_Partition.width
  split_ifs
  · exact (lebesgueMeasure1D_Icc (le_of_lt (P.leftPt_lt_rightPt j))).2
  · exact (lebesgueMeasure1D_Ioc (le_of_lt (P.leftPt_lt_rightPt j))).2

lemma partitionCell_pairwise_disjoint {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) :
    Pairwise (Disjoint on partitionCell P) := by
  intro j₁ j₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  rcases hlt_or with hlt | hgt
  · have hj₂0 : j₂.val ≠ 0 := by omega
    unfold partitionCell at hx₂; rw [if_neg hj₂0] at hx₂
    have hx₁_le : x ≤ P.rightPt j₁ := (partitionCell_subset_subinterval P j₁ hx₁).2
    have hpts : P.rightPt j₁ ≤ P.leftPt j₂ :=
      P.pts_strictMono.monotone (show j₁.succ ≤ j₂.castSucc from hlt)
    linarith [hx₂.1]
  · have hj₁0 : j₁.val ≠ 0 := by omega
    unfold partitionCell at hx₁; rw [if_neg hj₁0] at hx₁
    have hx₂_le : x ≤ P.rightPt j₂ := (partitionCell_subset_subinterval P j₂ hx₂).2
    have hpts : P.rightPt j₂ ≤ P.leftPt j₁ :=
      P.pts_strictMono.monotone (show j₂.succ ≤ j₁.castSucc from hgt)
    linarith [hx₁.1]

lemma mem_Icc_iff_exists_unique_partitionCell {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) {x : ℝ} :
    x ∈ Set.Icc a b ↔ ∃ j : Fin P.n, x ∈ partitionCell P j := by
  constructor
  · intro hx
    by_cases hxa : x = a
    · refine ⟨⟨0, P.n_pos⟩, ?_⟩
      unfold partitionCell; rw [if_pos rfl]
      have hL : P.leftPt ⟨0, P.n_pos⟩ = a := P.pts_zero
      rw [hxa, hL]; exact ⟨le_refl a, le_of_lt (lt_of_eq_of_lt hL.symm (P.leftPt_lt_rightPt ⟨0, P.n_pos⟩))⟩
    · have hxa_lt : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
      let S : Finset (Fin P.n) := Finset.univ.filter (fun j => P.leftPt j < x)
      have hS_ne : S.Nonempty := by
        refine ⟨⟨0, P.n_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hL : P.leftPt ⟨0, P.n_pos⟩ = a := P.pts_zero
        rwa [hL]
      let j₀ : Fin P.n := S.max' hS_ne
      have hj₀_lt : P.leftPt j₀ < x := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hj₀_le : x ≤ P.rightPt j₀ := by
        by_contra hgt
        have hgt' : P.rightPt j₀ < x := not_le.mp hgt
        by_cases hlast : j₀.val + 1 < P.n
        · let j₁ : Fin P.n := ⟨j₀.val + 1, hlast⟩
          have hj₁_mem : j₁ ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hL1 : P.leftPt j₁ = P.rightPt j₀ := by
              unfold TINT_DEF_00003_Partition.leftPt TINT_DEF_00003_Partition.rightPt
              congr 1
            rwa [hL1]
          have hle := Finset.le_max' S j₁ hj₁_mem
          have hv : j₀.val + 1 ≤ j₀.val := hle
          omega
        · have heq : j₀.succ = Fin.last P.n := Fin.ext (by dsimp [Fin.succ, Fin.last]; have := j₀.isLt; omega)
          have hR : P.rightPt j₀ = b := by
            unfold TINT_DEF_00003_Partition.rightPt; rw [heq, P.pts_last]
          linarith [hx.2]
      refine ⟨j₀, ?_⟩
      unfold partitionCell
      split_ifs
      · exact ⟨le_of_lt hj₀_lt, hj₀_le⟩
      · exact ⟨hj₀_lt, hj₀_le⟩
  · rintro ⟨j, hj⟩
    exact P.subinterval_subset_Icc j (partitionCell_subset_subinterval P j hj)

/-- `TINT-THM-00032` (Parte 1): Función escalonada diádica inferior `u_k` (nula fuera de `[a, b]`). -/
noncomputable def TINT_THM_00032_dyadicLower {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (TINT_THM_00032_dyadicPart hab k).n,
    TINT_DEF_00004_subInf f (TINT_THM_00032_dyadicPart hab k) j *
      TINT_DEF_00024_indicator (partitionCell (TINT_THM_00032_dyadicPart hab k) j) x

/-- `TINT-THM-00032` (Parte 1): Función escalonada diádica superior `v_k` (nula fuera de `[a, b]`). -/
noncomputable def TINT_THM_00032_dyadicUpper {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (TINT_THM_00032_dyadicPart hab k).n,
    TINT_DEF_00004_subSup f (TINT_THM_00032_dyadicPart hab k) j *
      TINT_DEF_00024_indicator (partitionCell (TINT_THM_00032_dyadicPart hab k) j) x

lemma dyadicPart_refines_succ {a b : ℝ} (hab : a < b) (k : ℕ) :
    (TINT_THM_00032_dyadicPart hab k).Refines (TINT_THM_00032_dyadicPart hab (k + 1)) := by
  intro y hy
  unfold TINT_THM_00032_dyadicPart TINT_LEM_00003_equidistant at hy ⊢
  simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
  obtain ⟨j, hj, rfl⟩ := hy
  refine ⟨2 * j, ?_, ?_⟩
  · have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    omega
  · have hpos : ((2 ^ (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : ((2 ^ (k + 2) : ℕ) : ℝ) = 2 * ((2 ^ (k + 1) : ℕ) : ℝ) := by
      push_cast [pow_succ]; ring
    rw [hpow]; push_cast; field_simp [hpos]

lemma dyadicLower_eval_cell {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (k : ℕ)
    {j : Fin (TINT_THM_00032_dyadicPart hab k).n} {x : ℝ}
    (hx : x ∈ partitionCell (TINT_THM_00032_dyadicPart hab k) j) :
    TINT_THM_00032_dyadicLower hab f k x =
      TINT_DEF_00004_subInf f (TINT_THM_00032_dyadicPart hab k) j := by
  unfold TINT_THM_00032_dyadicLower
  rw [Finset.sum_eq_single j]
  · unfold TINT_DEF_00024_indicator; rw [if_pos hx, mul_one]
  · intro i _ hi
    have hnot : x ∉ partitionCell (TINT_THM_00032_dyadicPart hab k) i := fun hxi =>
      Set.disjoint_left.mp (partitionCell_pairwise_disjoint _ hi) hxi hx
    unfold TINT_DEF_00024_indicator; rw [if_neg hnot, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ j))

lemma dyadicUpper_eval_cell {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (k : ℕ)
    {j : Fin (TINT_THM_00032_dyadicPart hab k).n} {x : ℝ}
    (hx : x ∈ partitionCell (TINT_THM_00032_dyadicPart hab k) j) :
    TINT_THM_00032_dyadicUpper hab f k x =
      TINT_DEF_00004_subSup f (TINT_THM_00032_dyadicPart hab k) j := by
  unfold TINT_THM_00032_dyadicUpper
  rw [Finset.sum_eq_single j]
  · unfold TINT_DEF_00024_indicator; rw [if_pos hx, mul_one]
  · intro i _ hi
    have hnot : x ∉ partitionCell (TINT_THM_00032_dyadicPart hab k) i := fun hxi =>
      Set.disjoint_left.mp (partitionCell_pairwise_disjoint _ hi) hxi hx
    unfold TINT_DEF_00024_indicator; rw [if_neg hnot, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ j))

lemma dyadic_eval_outside {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (k : ℕ)
    {x : ℝ} (hx : x ∉ Set.Icc a b) :
    TINT_THM_00032_dyadicLower hab f k x = 0 ∧ TINT_THM_00032_dyadicUpper hab f k x = 0 := by
  have hnot : ∀ j : Fin (TINT_THM_00032_dyadicPart hab k).n,
      x ∉ partitionCell (TINT_THM_00032_dyadicPart hab k) j := fun j hxj =>
    hx ((mem_Icc_iff_exists_unique_partitionCell _).mpr ⟨j, hxj⟩)
  constructor
  · unfold TINT_THM_00032_dyadicLower
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold TINT_DEF_00024_indicator; rw [if_neg (hnot j), mul_zero]
  · unfold TINT_THM_00032_dyadicUpper
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold TINT_DEF_00024_indicator; rw [if_neg (hnot j), mul_zero]

/-- `TINT-THM-00032` (Parte 1): Envolventes diádicas Borel-medibles `u ≤ f ≤ v` en `[a, b]`
cuyas integrales de Lebesgue son exactamente las integrales inferior y superior de Darboux. -/
theorem TINT_THM_00032_darboux_envelopes {a b m M : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    let u : ℝ → ℝ := fun x => sSup (Set.range fun k => TINT_THM_00032_dyadicLower hab f k x)
    let v : ℝ → ℝ := fun x => sInf (Set.range fun k => TINT_THM_00032_dyadicUpper hab f k x)
    -- Monotonía y encierro puntual en `[a, b]`
    (∀ k, ∀ x ∈ Set.Icc a b,
      TINT_THM_00032_dyadicLower hab f k x ≤ TINT_THM_00032_dyadicLower hab f (k + 1) x ∧
      TINT_THM_00032_dyadicLower hab f (k + 1) x ≤ f x ∧
      f x ≤ TINT_THM_00032_dyadicUpper hab f (k + 1) x ∧
      TINT_THM_00032_dyadicUpper hab f (k + 1) x ≤ TINT_THM_00032_dyadicUpper hab f k x) ∧
    (∀ x ∈ Set.Icc a b, m ≤ u x ∧ u x ≤ f x ∧ f x ≤ v x ∧ v x ≤ M) ∧
    -- Borel-medibilidad e integrabilidad de `u` y `v`
    TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR u ∧
    TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR v ∧
    L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D u ∧
    L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D v ∧
    -- Coincidencia exacta con las integrales inferior y superior de Darboux
    l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) u = TINT_DEF_00005_lowerIntegral hab f ∧
    l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) v = TINT_DEF_00005_upperIntegral hab f := by
  intro u v
  -- 1. Cotas de `subInf` y `subSup`
  have hsub_bd : ∀ k (j : Fin (TINT_THM_00032_dyadicPart hab k).n),
      m ≤ TINT_DEF_00004_subInf f (TINT_THM_00032_dyadicPart hab k) j ∧
      TINT_DEF_00004_subSup f (TINT_THM_00032_dyadicPart hab k) j ≤ M := by
    intro k j
    let P := TINT_THM_00032_dyadicPart hab k
    have hne : (f '' Set.Icc (P.leftPt j) (P.rightPt j)).Nonempty :=
      ⟨f (P.leftPt j), P.leftPt j, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt j)⟩, rfl⟩
    exact ⟨le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; exact (hbd y (P.subinterval_subset_Icc j hy)).1),
           csSup_le hne (by rintro _ ⟨y, hy, rfl⟩; exact (hbd y (P.subinterval_subset_Icc j hy)).2)⟩
  have hchain : ∀ k, ∀ x ∈ Set.Icc a b,
      TINT_THM_00032_dyadicLower hab f k x ≤ TINT_THM_00032_dyadicLower hab f (k + 1) x ∧
      TINT_THM_00032_dyadicLower hab f (k + 1) x ≤ f x ∧
      f x ≤ TINT_THM_00032_dyadicUpper hab f (k + 1) x ∧
      TINT_THM_00032_dyadicUpper hab f (k + 1) x ≤ TINT_THM_00032_dyadicUpper hab f k x := by
    intro k x hx
    let P := TINT_THM_00032_dyadicPart hab k
    let P' := TINT_THM_00032_dyadicPart hab (k + 1)
    have hRef : P.Refines P' := dyadicPart_refines_succ hab k
    obtain ⟨l, hxl⟩ := (mem_Icc_iff_exists_unique_partitionCell P').mp hx
    let j : Fin P.n := TINT_LEM_00003_coverIdx hRef l
    have hspec := TINT_LEM_00003_coverIdx_spec hRef l
    have hxj : x ∈ partitionCell P j := by
      unfold partitionCell at hxl ⊢
      by_cases hl0 : l.val = 0
      · rw [if_pos hl0] at hxl
        have hj0 : j.val = 0 := by
          have hL0 : P'.leftPt l = a := by
            have : l = ⟨0, P'.n_pos⟩ := Fin.ext hl0
            rw [this]; exact P'.pts_zero
          have hPj_le : P.leftPt j ≤ a := le_trans hspec.1 (le_of_eq hL0)
          have hPj_ge : a ≤ P.leftPt j := (P.subset_Icc _ (P.pts_mem j.castSucc)).1
          have hEq : P.pts j.castSucc = P.pts 0 := (le_antisymm hPj_le hPj_ge).trans P.pts_zero.symm
          have hfin := P.pts_strictMono.injective hEq
          exact congrArg Fin.val hfin
        rw [if_pos hj0]
        exact ⟨le_trans hspec.1 hxl.1, le_trans hxl.2 hspec.2⟩
      · rw [if_neg hl0] at hxl
        have hlt : P.leftPt j < x := lt_of_le_of_lt hspec.1 hxl.1
        have hle : x ≤ P.rightPt j := le_trans hxl.2 hspec.2
        split_ifs
        · exact ⟨le_of_lt hlt, hle⟩
        · exact ⟨hlt, hle⟩
    rw [dyadicLower_eval_cell hab f k hxj, dyadicLower_eval_cell hab f (k + 1) hxl,
      dyadicUpper_eval_cell hab f k hxj, dyadicUpper_eval_cell hab f (k + 1) hxl]
    have hsub : f '' Set.Icc (P'.leftPt l) (P'.rightPt l) ⊆ f '' Set.Icc (P.leftPt j) (P.rightPt j) :=
      Set.image_mono (Set.Icc_subset_Icc hspec.1 hspec.2)
    have hne' : (f '' Set.Icc (P'.leftPt l) (P'.rightPt l)).Nonempty :=
      ⟨f x, x, partitionCell_subset_subinterval P' l hxl, rfl⟩
    have hbb : BddBelow (f '' Set.Icc (P.leftPt j) (P.rightPt j)) :=
      ⟨m, by rintro _ ⟨y, hy, rfl⟩; exact (hbd y (P.subinterval_subset_Icc j hy)).1⟩
    have hba : BddAbove (f '' Set.Icc (P.leftPt j) (P.rightPt j)) :=
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hbd y (P.subinterval_subset_Icc j hy)).2⟩
    have hbb' : BddBelow (f '' Set.Icc (P'.leftPt l) (P'.rightPt l)) := hbb.mono hsub
    have hba' : BddAbove (f '' Set.Icc (P'.leftPt l) (P'.rightPt l)) := hba.mono hsub
    exact ⟨csInf_le_csInf hbb hne' hsub,
           csInf_le hbb' ⟨x, partitionCell_subset_subinterval P' l hxl, rfl⟩,
           le_csSup hba' ⟨x, partitionCell_subset_subinterval P' l hxl, rfl⟩,
           csSup_le_csSup hba hne' hsub⟩
  -- 2. Acotación uniforme y convergencia puntual en todo `ℝ`
  let K : ℝ := max (max |m| |M|) 1
  have hK0 : 0 ≤ K := by positivity
  have huk_bd : ∀ k x, m ≤ TINT_THM_00032_dyadicLower hab f k x ∧
      TINT_THM_00032_dyadicLower hab f k x ≤ M → True := fun _ _ _ => trivial
  have hlow_in : ∀ k, ∀ x ∈ Set.Icc a b,
      m ≤ TINT_THM_00032_dyadicLower hab f k x ∧ TINT_THM_00032_dyadicLower hab f k x ≤ f x := by
    intro k x hx
    obtain ⟨j, hxj⟩ := (mem_Icc_iff_exists_unique_partitionCell (TINT_THM_00032_dyadicPart hab k)).mp hx
    rw [dyadicLower_eval_cell hab f k hxj]
    have hbb : BddBelow (f '' Set.Icc ((TINT_THM_00032_dyadicPart hab k).leftPt j)
        ((TINT_THM_00032_dyadicPart hab k).rightPt j)) :=
      ⟨m, by rintro _ ⟨y, hy, rfl⟩; exact (hbd y ((TINT_THM_00032_dyadicPart hab k).subinterval_subset_Icc j hy)).1⟩
    exact ⟨(hsub_bd k j).1, csInf_le hbb ⟨x, partitionCell_subset_subinterval _ j hxj, rfl⟩⟩
  have hup_in : ∀ k, ∀ x ∈ Set.Icc a b,
      f x ≤ TINT_THM_00032_dyadicUpper hab f k x ∧ TINT_THM_00032_dyadicUpper hab f k x ≤ M := by
    intro k x hx
    obtain ⟨j, hxj⟩ := (mem_Icc_iff_exists_unique_partitionCell (TINT_THM_00032_dyadicPart hab k)).mp hx
    rw [dyadicUpper_eval_cell hab f k hxj]
    have hba : BddAbove (f '' Set.Icc ((TINT_THM_00032_dyadicPart hab k).leftPt j)
        ((TINT_THM_00032_dyadicPart hab k).rightPt j)) :=
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hbd y ((TINT_THM_00032_dyadicPart hab k).subinterval_subset_Icc j hy)).2⟩
    exact ⟨le_csSup hba ⟨x, partitionCell_subset_subinterval _ j hxj, rfl⟩, (hsub_bd k j).2⟩
  have hu_lim : ∀ x, Tendsto (fun k => TINT_THM_00032_dyadicLower hab f k x) atTop (nhds (u x)) := by
    intro x
    by_cases hx : x ∈ Set.Icc a b
    · exact tendsto_sSup_of_monotone_bddAbove
        (monotone_nat_of_le_succ fun k => (hchain k x hx).1)
        (fun k => le_trans (hlow_in k x hx).2 (hbd x hx).2)
    · have h0 : ∀ k, TINT_THM_00032_dyadicLower hab f k x = 0 := fun k => (dyadic_eval_outside hab f k hx).1
      have hu0 : u x = 0 := by
        dsimp only [u]; simp_rw [h0]
        rw [Set.range_const, csSup_singleton]
      simp_rw [h0, hu0]; exact tendsto_const_nhds
  have hv_lim : ∀ x, Tendsto (fun k => TINT_THM_00032_dyadicUpper hab f k x) atTop (nhds (v x)) := by
    intro x
    by_cases hx : x ∈ Set.Icc a b
    · exact tendsto_sInf_of_antitone_bddBelow
        (antitone_nat_of_succ_le fun k => (hchain k x hx).2.2.2)
        (fun k => le_trans (hbd x hx).1 (hup_in k x hx).1)
    · have h0 : ∀ k, TINT_THM_00032_dyadicUpper hab f k x = 0 := fun k => (dyadic_eval_outside hab f k hx).2
      have hv0 : v x = 0 := by
        dsimp only [v]; simp_rw [h0]
        rw [Set.range_const, csInf_singleton]
      simp_rw [h0, hv0]; exact tendsto_const_nhds
  have huv_bd : ∀ x ∈ Set.Icc a b, m ≤ u x ∧ u x ≤ f x ∧ f x ≤ v x ∧ v x ≤ M := by
    intro x hx
    have hbb_u : BddAbove (Set.range fun k => TINT_THM_00032_dyadicLower hab f k x) :=
      ⟨f x, by rintro _ ⟨k, rfl⟩; exact (hlow_in k x hx).2⟩
    have hbb_v : BddBelow (Set.range fun k => TINT_THM_00032_dyadicUpper hab f k x) :=
      ⟨f x, by rintro _ ⟨k, rfl⟩; exact (hup_in k x hx).1⟩
    refine ⟨le_trans (hlow_in 0 x hx).1 (le_csSup hbb_u ⟨0, rfl⟩),
            csSup_le ⟨_, 0, rfl⟩ (by rintro _ ⟨k, rfl⟩; exact (hlow_in k x hx).2),
            le_csInf ⟨_, 0, rfl⟩ (by rintro _ ⟨k, rfl⟩; exact (hup_in k x hx).1),
            le_trans (csInf_le hbb_v ⟨0, rfl⟩) (hup_in 0 x hx).2⟩
  -- 3. Borel-medibilidad de `u_k, v_k, u, v`
  have huk_bm : ∀ k, TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR
      (TINT_THM_00032_dyadicLower hab f k) := fun k =>
    realMeasurable_finset_sum Finset.univ _ fun j _ =>
      realMeasurable_smul (realMeasurable_indicator (partitionCell_borel _ j)) _
  have hvk_bm : ∀ k, TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR
      (TINT_THM_00032_dyadicUpper hab f k) := fun k =>
    realMeasurable_finset_sum Finset.univ _ fun j _ =>
      realMeasurable_smul (realMeasurable_indicator (partitionCell_borel _ j)) _
  have hu_bm : TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR u :=
    realMeasurable_of_tendsto (TINT_THM_00032_dyadicLower hab f) u huk_bm hu_lim
  have hv_bm : TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR v :=
    realMeasurable_of_tendsto (TINT_THM_00032_dyadicUpper hab f) v hvk_bm hv_lim
  -- 4. Integrales exactas de `u_k` y `v_k` = sumas de Darboux
  have huk_int : ∀ k, l1IntegralR TINT_DEF_00022_lebesgueMeasure1D
      (TINT_THM_00032_dyadicLower hab f k) =
      TINT_DEF_00004_lowerSum f (TINT_THM_00032_dyadicPart hab k) := by
    intro k
    let P := TINT_THM_00032_dyadicPart hab k
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin P.n)),
        L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D
          (fun x => TINT_DEF_00004_subInf f P j * TINT_DEF_00024_indicator (partitionCell P j) x) ∧
        l1IntegralR TINT_DEF_00022_lebesgueMeasure1D
          (fun x => TINT_DEF_00004_subInf f P j * TINT_DEF_00024_indicator (partitionCell P j) x) =
          TINT_DEF_00004_subInf f P j * P.width j := by
      intro j _
      have hmeas : partitionCell P j ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        borelR_subset_lebesgue1D (partitionCell_borel P j)
      have hfin : TINT_DEF_00022_lebesgueMeasure1D (partitionCell P j) < posInf := by
        rw [partitionCell_measure P j]; exact ofReal_lt_posInf _
      have h1 := l1_real_smul_indicator TINT_DEF_00022_lebesgueMeasure1D hmeas hfin
        (TINT_DEF_00004_subInf f P j)
      refine ⟨h1.1, ?_⟩
      rw [h1.2, partitionCell_measure P j, toReal_ofReal_of_nonneg (le_of_lt (P.width_pos j))]
    have hsum := l1_finset_sum_real TINT_DEF_00022_lebesgueMeasure1D Finset.univ
      (fun j x => TINT_DEF_00004_subInf f P j * TINT_DEF_00024_indicator (partitionCell P j) x)
      (fun j hj => (hterm j hj).1)
    unfold TINT_THM_00032_dyadicLower TINT_DEF_00004_lowerSum
    rw [hsum.2]
    exact Finset.sum_congr rfl fun j hj => (hterm j hj).2
  have hvk_int : ∀ k, l1IntegralR TINT_DEF_00022_lebesgueMeasure1D
      (TINT_THM_00032_dyadicUpper hab f k) =
      TINT_DEF_00004_upperSum f (TINT_THM_00032_dyadicPart hab k) := by
    intro k
    let P := TINT_THM_00032_dyadicPart hab k
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin P.n)),
        L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D
          (fun x => TINT_DEF_00004_subSup f P j * TINT_DEF_00024_indicator (partitionCell P j) x) ∧
        l1IntegralR TINT_DEF_00022_lebesgueMeasure1D
          (fun x => TINT_DEF_00004_subSup f P j * TINT_DEF_00024_indicator (partitionCell P j) x) =
          TINT_DEF_00004_subSup f P j * P.width j := by
      intro j _
      have hmeas : partitionCell P j ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        borelR_subset_lebesgue1D (partitionCell_borel P j)
      have hfin : TINT_DEF_00022_lebesgueMeasure1D (partitionCell P j) < posInf := by
        rw [partitionCell_measure P j]; exact ofReal_lt_posInf _
      have h1 := l1_real_smul_indicator TINT_DEF_00022_lebesgueMeasure1D hmeas hfin
        (TINT_DEF_00004_subSup f P j)
      refine ⟨h1.1, ?_⟩
      rw [h1.2, partitionCell_measure P j, toReal_ofReal_of_nonneg (le_of_lt (P.width_pos j))]
    have hsum := l1_finset_sum_real TINT_DEF_00022_lebesgueMeasure1D Finset.univ
      (fun j x => TINT_DEF_00004_subSup f P j * TINT_DEF_00024_indicator (partitionCell P j) x)
      (fun j hj => (hterm j hj).1)
    unfold TINT_THM_00032_dyadicUpper TINT_DEF_00004_upperSum
    rw [hsum.2]
    exact Finset.sum_congr rfl fun j hj => (hterm j hj).2
  -- 5. Convergencia de las sumas de Darboux diádicas a las integrales inferior y superior
  have hK_f : ∀ x ∈ Set.Icc a b, |f x| ≤ K := by
    intro x hx
    have h1 := hbd x hx
    have hmK : |m| ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hMK : |M| ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le m], by linarith [le_abs_self M]⟩
  have hmesh_lim : ∀ δ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, (TINT_THM_00032_dyadicPart hab k).mesh < δ := by
    intro δ hδ
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨k₀, fun k hk => ?_⟩
    have hm_eq : (TINT_THM_00032_dyadicPart hab k).mesh = (b - a) / ((2 ^ (k + 1) : ℕ) : ℝ) :=
      (TINT_LEM_00003_equidistant_mesh hab (2 ^ (k + 1)) (Nat.one_le_pow _ 2 (by norm_num))).2.2
    rw [hm_eq, div_lt_iff₀ (by positivity)]
    have hk_lt : (k₀ : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by
      have : k₀ < 2 ^ (k + 1) := lt_of_le_of_lt hk (lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)))
      exact_mod_cast this
    have hba : (b - a) < δ * (k₀ : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hk₀; linarith
    nlinarith
  have hlow_tendsto : Tendsto (fun k => TINT_DEF_00004_lowerSum f (TINT_THM_00032_dyadicPart hab k))
      atTop (nhds (TINT_DEF_00005_lowerIntegral hab f)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hne_low : (Set.range (fun P : TINT_DEF_00003_Partition a b hab =>
        TINT_DEF_00004_lowerSum f P)).Nonempty :=
      ⟨_, TINT_THM_00032_dyadicPart hab 0, rfl⟩
    obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := exists_lt_of_lt_csSup hne_low
      (show TINT_DEF_00005_lowerIntegral hab f - ε / 2 < TINT_DEF_00005_lowerIntegral hab f by linarith)
    set δ : ℝ := ε / (2 * (2 * K * ((Q.n - 1 : ℕ) : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨k₀, hk₀⟩ := hmesh_lim δ hδ
    refine ⟨k₀, fun k hk => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hstab := (TINT_LEM_00004_small_mesh_stability hK0 hK_f Q (TINT_THM_00032_dyadicPart hab k)
      hδ (hk₀ k hk)).2
    have hle_int := (TINT_DEF_00005_lower_le_upper hab hbd).1 (TINT_THM_00032_dyadicPart hab k)
    have herr : 2 * K * ((Q.n - 1 : ℕ) : ℝ) * δ < ε / 2 := by
      dsimp only [δ]
      have hden : 0 < 2 * (2 * K * ((Q.n - 1 : ℕ) : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  have hup_tendsto : Tendsto (fun k => TINT_DEF_00004_upperSum f (TINT_THM_00032_dyadicPart hab k))
      atTop (nhds (TINT_DEF_00005_upperIntegral hab f)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hne_up : (Set.range (fun P : TINT_DEF_00003_Partition a b hab =>
        TINT_DEF_00004_upperSum f P)).Nonempty :=
      ⟨_, TINT_THM_00032_dyadicPart hab 0, rfl⟩
    obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := exists_lt_of_csInf_lt hne_up
      (show TINT_DEF_00005_upperIntegral hab f < TINT_DEF_00005_upperIntegral hab f + ε / 2 by linarith)
    set δ : ℝ := ε / (2 * (2 * K * ((Q.n - 1 : ℕ) : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨k₀, hk₀⟩ := hmesh_lim δ hδ
    refine ⟨k₀, fun k hk => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hstab := (TINT_LEM_00004_small_mesh_stability hK0 hK_f Q (TINT_THM_00032_dyadicPart hab k)
      hδ (hk₀ k hk)).1
    have hge_int := (TINT_DEF_00005_lower_le_upper hab hbd).2.1 (TINT_THM_00032_dyadicPart hab k)
    have herr : 2 * K * ((Q.n - 1 : ℕ) : ℝ) * δ < ε / 2 := by
      dsimp only [δ]
      have hden : 0 < 2 * (2 * K * ((Q.n - 1 : ℕ) : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  -- 6. DCT con dominante `K · 1_{[a, b]}`
  let gdom : ℝ → TINT_DEF_00015_NNExtReal := fun x =>
    ofReal K * TINT_DEF_00024_nnIndicator (Set.Icc a b) x
  have hIcc_m : Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    (lebesgueMeasure1D_Icc (le_of_lt hab)).1
  have hgdom_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D gdom :=
    nnMeasurable_mul (extMeasurable_const _ _) (nnMeasurable_nnIndicator hIcc_m)
  have hgdom_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D gdom < posInf := by
    unfold gdom
    rw [nnIntegral_smul_indicator TINT_DEF_00022_lebesgueMeasure1D hK0 hIcc_m,
      (lebesgueMeasure1D_Icc (le_of_lt hab)).2]
    exact mul_lt_posInf (ofReal_lt_posInf K) (ofReal_lt_posInf (b - a))
  have hdom_u : ∀ k x, ofReal |TINT_THM_00032_dyadicLower hab f k x| ≤ gdom x := by
    intro k x
    by_cases hx : x ∈ Set.Icc a b
    · have h1 := hlow_in k x hx
      have h2 := hbd x hx
      have habs : |TINT_THM_00032_dyadicLower hab f k x| ≤ K := by
        have hmK : |m| ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
        have hMK : |M| ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le m], by linarith [le_abs_self M]⟩
      unfold gdom TINT_DEF_00024_nnIndicator
      rw [if_pos hx, mul_one, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hK0]
      exact habs
    · rw [(dyadic_eval_outside hab f k hx).1, abs_zero, ofReal_of_nonneg (le_refl 0)]
      exact zero_le _
  have hdom_v : ∀ k x, ofReal |TINT_THM_00032_dyadicUpper hab f k x| ≤ gdom x := by
    intro k x
    by_cases hx : x ∈ Set.Icc a b
    · have h1 := hup_in k x hx
      have h2 := hbd x hx
      have habs : |TINT_THM_00032_dyadicUpper hab f k x| ≤ K := by
        have hmK : |m| ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
        have hMK : |M| ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le m], by linarith [le_abs_self M]⟩
      unfold gdom TINT_DEF_00024_nnIndicator
      rw [if_pos hx, mul_one, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hK0]
      exact habs
    · rw [(dyadic_eval_outside hab f k hx).2, abs_zero, ofReal_of_nonneg (le_refl 0)]
      exact zero_le _
  have hdct_u := TINT_THM_00031_dominated_convergence_real TINT_DEF_00022_lebesgueMeasure1D
    (TINT_THM_00032_dyadicLower hab f) u gdom
    (fun k => borelMeasurableR_imp_lebesgueMeasurableR (huk_bm k))
    (borelMeasurableR_imp_lebesgueMeasurableR hu_bm) hgdom_m hgdom_int
    (ae_of_all _ hu_lim) (fun k => ae_of_all _ (hdom_u k))
  have hdct_v := TINT_THM_00031_dominated_convergence_real TINT_DEF_00022_lebesgueMeasure1D
    (TINT_THM_00032_dyadicUpper hab f) v gdom
    (fun k => borelMeasurableR_imp_lebesgueMeasurableR (hvk_bm k))
    (borelMeasurableR_imp_lebesgueMeasurableR hv_bm) hgdom_m hgdom_int
    (ae_of_all _ hv_lim) (fun k => ae_of_all _ (hdom_v k))
  have hu_eq_on : (fun x => u x * TINT_DEF_00024_indicator (Set.Icc a b) x) = u := by
    ext x; unfold TINT_DEF_00024_indicator
    by_cases hx : x ∈ Set.Icc a b
    · rw [if_pos hx, mul_one]
    · rw [if_neg hx, mul_zero]
      dsimp only [u]
      have h0 : ∀ k, TINT_THM_00032_dyadicLower hab f k x = 0 := fun k => (dyadic_eval_outside hab f k hx).1
      simp_rw [h0]; rw [Set.range_const, csSup_singleton]
  have hv_eq_on : (fun x => v x * TINT_DEF_00024_indicator (Set.Icc a b) x) = v := by
    ext x; unfold TINT_DEF_00024_indicator
    by_cases hx : x ∈ Set.Icc a b
    · rw [if_pos hx, mul_one]
    · rw [if_neg hx, mul_zero]
      dsimp only [v]
      have h0 : ∀ k, TINT_THM_00032_dyadicUpper hab f k x = 0 := fun k => (dyadic_eval_outside hab f k hx).2
      simp_rw [h0]; rw [Set.range_const, csInf_singleton]
  have hu_val : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) u =
      TINT_DEF_00005_lowerIntegral hab f := by
    rw [l1IntegralOnR_eq_mul_indicator, hu_eq_on]
    have ht1 := hdct_u.2.2.2
    simp_rw [huk_int] at ht1
    exact tendsto_nhds_unique ht1 hlow_tendsto
  have hv_val : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) v =
      TINT_DEF_00005_upperIntegral hab f := by
    rw [l1IntegralOnR_eq_mul_indicator, hv_eq_on]
    have ht1 := hdct_v.2.2.2
    simp_rw [hvk_int] at ht1
    exact tendsto_nhds_unique ht1 hup_tendsto
  exact ⟨hchain, huv_bd, hu_bm, hv_bm, hdct_u.2.1, hdct_v.2.1, hu_val, hv_val⟩

/-- `TINT-THM-00032` (Parte 2): Toda función Riemann-integrable `f ∈ ℛ([a, b])` es
Lebesgue-medible sobre `[a, b]` (usando la completitud de `λ₁`), pertenece a `ℒ¹([a, b], λ₁)` y
satisface `∫_{[a, b]} f dλ₁ = ∫_a^b f(x) dx`. -/
theorem TINT_THM_00032_riemann_subset_lebesgue {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) :
    TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => f x * TINT_DEF_00024_indicator (Set.Icc a b) x) ∧
    L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D
      (fun x => f x * TINT_DEF_00024_indicator (Set.Icc a b) x) ∧
    l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) f =
      TINT_NOT_00002_integral hab f := by
  obtain ⟨m, M, hbd⟩ := hf.1
  have henv := TINT_THM_00032_darboux_envelopes hab hbd
  set u : ℝ → ℝ := fun x => sSup (Set.range fun k => TINT_THM_00032_dyadicLower hab f k x)
  set v : ℝ → ℝ := fun x => sInf (Set.range fun k => TINT_THM_00032_dyadicUpper hab f k x)
  have hu_out : ∀ x, x ∉ Set.Icc a b → u x = 0 := fun x hx => by
    dsimp only [u]
    have h0 : ∀ k, TINT_THM_00032_dyadicLower hab f k x = 0 := fun k => (dyadic_eval_outside hab f k hx).1
    simp_rw [h0]; rw [Set.range_const, csSup_singleton]
  have hv_out : ∀ x, x ∉ Set.Icc a b → v x = 0 := fun x hx => by
    dsimp only [v]
    have h0 : ∀ k, TINT_THM_00032_dyadicUpper hab f k x = 0 := fun k => (dyadic_eval_outside hab f k hx).2
    simp_rw [h0]; rw [Set.range_const, csInf_singleton]
  have hu_le_v : ∀ x, u x ≤ v x := by
    intro x
    by_cases hx : x ∈ Set.Icc a b
    · exact le_trans (henv.2.1 x hx).2.1 (henv.2.1 x hx).2.2.1
    · rw [hu_out x hx, hv_out x hx]
  have hu_eq_on : (fun x => u x * TINT_DEF_00024_indicator (Set.Icc a b) x) = u := by
    ext x; unfold TINT_DEF_00024_indicator
    by_cases hx : x ∈ Set.Icc a b
    · rw [if_pos hx, mul_one]
    · rw [if_neg hx, mul_zero, hu_out x hx]
  have hv_eq_on : (fun x => v x * TINT_DEF_00024_indicator (Set.Icc a b) x) = v := by
    ext x; unfold TINT_DEF_00024_indicator
    by_cases hx : x ∈ Set.Icc a b
    · rw [if_pos hx, mul_one]
    · rw [if_neg hx, mul_zero, hv_out x hx]
  have hu_int : l1IntegralR TINT_DEF_00022_lebesgueMeasure1D u = TINT_DEF_00005_lowerIntegral hab f := by
    have h := henv.2.2.2.2.2.2.1; rwa [l1IntegralOnR_eq_mul_indicator, hu_eq_on] at h
  have hv_int : l1IntegralR TINT_DEF_00022_lebesgueMeasure1D v = TINT_DEF_00005_upperIntegral hab f := by
    have h := henv.2.2.2.2.2.2.2; rwa [l1IntegralOnR_eq_mul_indicator, hv_eq_on] at h
  -- `∫ (v - u) dλ₁ = 0` con `v - u ≥ 0`, luego `v = u` `λ₁`-c.t.p.
  have hlin := TINT_PRO_00033_linearity TINT_DEF_00022_lebesgueMeasure1D
    henv.2.2.2.2.2.1 henv.2.2.2.2.1 1 (-1)
  have hsub_eq : TINT_DEF_00028_l1Add (fun x => extSmul 1 (ofRealFun v x))
      (fun x => extSmul (-1) (ofRealFun u x)) = ofRealFun (fun x => v x - u x) := by
    ext x
    unfold TINT_DEF_00028_l1Add extSmul ofRealFun
    dsimp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    congr 1; ring
  rw [hsub_eq] at hlin
  have hdiff_zero_real : l1IntegralR TINT_DEF_00022_lebesgueMeasure1D (fun x => v x - u x) = 0 := by
    rw [l1IntegralR, hlin.2, ← l1IntegralR, ← l1IntegralR, hv_int, hu_int, hf.2]; ring
  have hdiff_nn_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => ofReal (v x - u x)) = 0 := by
    have hfin : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun x => ofReal (v x - u x)) < posInf := by
      have h1 := ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hlin.1).2
      have hEq : (fun x => extAbs (ofRealFun (fun y => v y - u y) x)) =
          fun x => ofReal (v x - u x) := by
        ext x; unfold ofRealFun; rw [DominatedConvergence.extAbs_finite, abs_of_nonneg (sub_nonneg.mpr (hu_le_v x))]
      rwa [hEq] at h1
    rw [l1IntegralR_of_nonneg TINT_DEF_00022_lebesgueMeasure1D (fun x => sub_nonneg.mpr (hu_le_v x))] at hdiff_zero_real
    obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
    rw [hreq] at hdiff_zero_real ⊢
    exact ext_finite hdiff_zero_real
  have hdiff_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => ofReal (v x - u x)) := by
    have hrm := borelMeasurableR_imp_lebesgueMeasurableR (realMeasurable_sub henv.2.2.2.1 henv.2.2.1)
    have hEq : (fun x => (ofReal (v x - u x)).toExtReal) = fun x => .finite (v x - u x) := by
      ext x; rw [ofReal_of_nonneg (sub_nonneg.mpr (hu_le_v x))]; rfl
    change TINT_DEF_00023_ExtMeasurable _ _; rw [hEq]; exact hrm
  obtain ⟨N, hNm, hNz, hNspec⟩ :=
    (TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D hdiff_m).1.mp hdiff_nn_int
  have huf_eq : ∀ x, x ∉ N → f x * TINT_DEF_00024_indicator (Set.Icc a b) x = u x := by
    intro x hxN
    have hvux : v x = u x := by
      have h0 := hNspec x hxN
      dsimp only at h0
      rw [ofReal_of_nonneg (sub_nonneg.mpr (hu_le_v x))] at h0
      have h0' : v x - u x = 0 := congrArg toReal h0
      linarith
    unfold TINT_DEF_00024_indicator
    by_cases hx : x ∈ Set.Icc a b
    · rw [if_pos hx, mul_one]
      have h1 := henv.2.1 x hx
      linarith
    · rw [if_neg hx, mul_zero, hu_out x hx]
  -- Completitud de `λ₁`: `f · 1_{[a, b]}` es Lebesgue-medible
  have hf_meas : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => f x * TINT_DEF_00024_indicator (Set.Icc a b) x) := by
    intro c
    have hsplit : { x : ℝ | TINT_DEF_00015_ExtReal.finite c <
        .finite (f x * TINT_DEF_00024_indicator (Set.Icc a b) x) } =
        ({ x : ℝ | TINT_DEF_00015_ExtReal.finite c < .finite (u x) } \ N) ∪
        ({ x : ℝ | x ∈ N ∧ c < f x * TINT_DEF_00024_indicator (Set.Icc a b) x }) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_sdiff, TINT_DEF_00015_ExtReal.finite_lt_finite]
      by_cases hxN : x ∈ N
      · simp [hxN]
      · simp [hxN, huf_eq x hxN]
    rw [hsplit]
    have h1 : ({ x : ℝ | TINT_DEF_00015_ExtReal.finite c < .finite (u x) } \ N) ∈
        TINT_DEF_00022_lebesgueSigma1D.sets :=
      TINT_DEF_00022_lebesgueSigma1D.sdiff_mem
        (borelMeasurableR_imp_lebesgueMeasurableR henv.2.2.1 c) hNm
    have h2 : { x : ℝ | x ∈ N ∧ c < f x * TINT_DEF_00024_indicator (Set.Icc a b) x } ∈
        TINT_DEF_00022_lebesgueSigma1D.sets :=
      lebesgueMeasure1D_isComplete N hNm hNz _ (fun _ hx => hx.1)
    exact TINT_DEF_00022_lebesgueSigma1D.union_mem h1 h2
  have hae := TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D
    henv.2.2.2.2.1 hf_meas ⟨N, hNm, hNz, fun x hx => by dsimp only [ofRealFun]; rw [huf_eq x hx]⟩
  refine ⟨hf_meas, hae.1, ?_⟩
  rw [l1IntegralOnR_eq_mul_indicator, l1IntegralR]
  exact hae.2.trans (by rw [← l1IntegralR, hu_int]; rfl)

/-- `TINT-THM-00032` (Parte 3): Inclusión estricta `ℛ([a, b]) ⊂neq ℒ¹([a, b], λ₁)` y resolución
completa de la Crisis I (Dirichlet `D`, sucesión creciente `TINT-CEX-00010` y `1_K` de
Smith–Volterra–Cantor). -/
theorem TINT_THM_00032_strict_inclusion_and_crisis1 {a b : ℝ} (hab : a < b) :
    -- Inclusión estricta en todo `[a, b]` vía Dirichlet
    (TINT_EXA_00001_dirichlet ∉ TINT_NOT_00002_RiemannSet hab ∧
     TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR TINT_EXA_00001_dirichlet ∧
     L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D
       (fun x => TINT_EXA_00001_dirichlet x * TINT_DEF_00024_indicator (Set.Icc a b) x) ∧
     l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) TINT_EXA_00001_dirichlet = 0) ∧
    -- Resolución en `[0, 1]`: `D`, `1_K` (SVC) y convergencia `L¹` de `TINT-CEX-00010`
    (TINT_EXA_00001_dirichlet ∉ TINT_NOT_00002_RiemannSet zero_lt_one ∧
     l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) TINT_EXA_00001_dirichlet = 0) ∧
    (TINT_PRO_00019_svcIndicator ∉ TINT_NOT_00002_RiemannSet zero_lt_one ∧
     TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR TINT_PRO_00019_svcIndicator ∧
     L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D
       (fun x => TINT_PRO_00019_svcIndicator x * TINT_DEF_00024_indicator (Set.Icc 0 1) x) ∧
     l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) TINT_PRO_00019_svcIndicator = 1 / 2) ∧
    (Tendsto (fun n => (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
        (fun x => ofReal |TINT_CEX_00010_dirichletApprox n x - TINT_EXA_00001_dirichlet x|)).toReal)
        atTop (nhds 0) ∧
     Tendsto (fun n => l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
        (TINT_CEX_00010_dirichletApprox n))
        atTop (nhds (l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) TINT_EXA_00001_dirichlet))) := by
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQ_borel : Q ∈ TINT_DEF_00019_borelSigmaR.sets := TINT_COR_00006_rationals.1
  have hQ_meas : Q ∈ TINT_DEF_00022_lebesgueSigma1D.sets := TINT_COR_00006_rationals.2.1
  have hQ_null : TINT_DEF_00022_lebesgueMeasure1D Q = 0 := TINT_COR_00006_rationals.2.2.1
  have hD_eq_ind : TINT_EXA_00001_dirichlet = TINT_DEF_00024_indicator Q := by
    ext x; unfold TINT_EXA_00001_dirichlet TINT_DEF_00024_indicator
    by_cases h : ∃ q : ℚ, (q : ℝ) = x
    · rw [if_pos h, if_pos (Set.mem_range.mpr h)]
    · rw [if_neg h, if_neg (fun hm => h (Set.mem_range.mp hm))]
  have hD_bm : TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR TINT_EXA_00001_dirichlet := by
    rw [hD_eq_ind]; exact realMeasurable_indicator hQ_borel
  -- `D ∉ ℛ([a, b])` para todo `a < b`
  have hD_not_R : ∀ {u v : ℝ} (huv : u < v), TINT_EXA_00001_dirichlet ∉ TINT_NOT_00002_RiemannSet huv := by
    intro u v huv hR
    have hbd : ∀ x ∈ Set.Icc u v, (0 : ℝ) ≤ TINT_EXA_00001_dirichlet x ∧ TINT_EXA_00001_dirichlet x ≤ 1 := by
      intro x _; unfold TINT_EXA_00001_dirichlet; split_ifs <;> norm_num
    obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion huv hbd).mp hR (v - u) (sub_pos.mpr huv)
    have hlow0 : TINT_DEF_00004_lowerSum TINT_EXA_00001_dirichlet P = 0 := by
      unfold TINT_DEF_00004_lowerSum
      refine Finset.sum_eq_zero fun k _ => ?_
      have hinf0 : TINT_DEF_00004_subInf TINT_EXA_00001_dirichlet P k = 0 := by
        obtain ⟨z, hz_irr, hz_l, hz_r⟩ := exists_irrational_btwn (P.leftPt_lt_rightPt k)
        have hnotQ : ¬ ∃ q : ℚ, (q : ℝ) = z := fun ⟨q, hq⟩ => hz_irr ⟨q, hq⟩
        have hDz : TINT_EXA_00001_dirichlet z = 0 := by unfold TINT_EXA_00001_dirichlet; rw [if_neg hnotQ]
        have hbb : BddBelow (TINT_EXA_00001_dirichlet '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
          ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (hbd y (P.subinterval_subset_Icc k hy)).1⟩
        exact le_antisymm
          (le_trans (csInf_le hbb ⟨z, ⟨le_of_lt hz_l, le_of_lt hz_r⟩, rfl⟩) (le_of_eq hDz))
          (le_csInf ⟨_, P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
            (by rintro _ ⟨y, hy, rfl⟩; exact (hbd y (P.subinterval_subset_Icc k hy)).1))
      rw [hinf0, zero_mul]
    have hup1 : TINT_DEF_00004_upperSum TINT_EXA_00001_dirichlet P = v - u := by
      unfold TINT_DEF_00004_upperSum
      have hsup1 : ∀ k : Fin P.n, TINT_DEF_00004_subSup TINT_EXA_00001_dirichlet P k = 1 := by
        intro k
        obtain ⟨q, hq_l, hq_r⟩ := exists_rat_btwn (P.leftPt_lt_rightPt k)
        have hDq : TINT_EXA_00001_dirichlet (q : ℝ) = 1 := by
          unfold TINT_EXA_00001_dirichlet; rw [if_pos ⟨q, rfl⟩]
        have hba : BddAbove (TINT_EXA_00001_dirichlet '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
          ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (hbd y (P.subinterval_subset_Icc k hy)).2⟩
        exact le_antisymm
          (csSup_le ⟨_, P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
            (by rintro _ ⟨y, hy, rfl⟩; exact (hbd y (P.subinterval_subset_Icc k hy)).2))
          (le_trans (le_of_eq hDq.symm) (le_csSup hba ⟨(q : ℝ), ⟨le_of_lt hq_l, le_of_lt hq_r⟩, rfl⟩))
      simp_rw [hsup1, one_mul]; exact TINT_LEM_00003_sum_widths P
    linarith
  have hD_on_int : ∀ {u v : ℝ} (huv : u ≤ v),
      L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_EXA_00001_dirichlet x * TINT_DEF_00024_indicator (Set.Icc u v) x) ∧
      l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) TINT_EXA_00001_dirichlet = 0 := by
    intro u v huv
    have hmeas : (Q ∩ Set.Icc u v) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
      TINT_DEF_00022_lebesgueSigma1D.inter_mem hQ_meas (lebesgueMeasure1D_Icc huv).1
    have hnull : TINT_DEF_00022_lebesgueMeasure1D (Q ∩ Set.Icc u v) = 0 :=
      le_antisymm (hQ_null ▸ (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
        hmeas hQ_meas Set.inter_subset_left).2.1) (zero_le _)
    have hEq : (fun x => TINT_EXA_00001_dirichlet x * TINT_DEF_00024_indicator (Set.Icc u v) x) =
        fun x => 1 * TINT_DEF_00024_indicator (Q ∩ Set.Icc u v) x := by
      ext x; rw [hD_eq_ind]; unfold TINT_DEF_00024_indicator
      by_cases h1 : x ∈ Q <;> by_cases h2 : x ∈ Set.Icc u v <;> simp [h1, h2]
    have hfin : TINT_DEF_00022_lebesgueMeasure1D (Q ∩ Set.Icc u v) < posInf := by
      rw [hnull]; exact (lt_posInf_iff_exists_finite 0).mpr ⟨0, le_refl 0, rfl⟩
    have hres := l1_real_smul_indicator TINT_DEF_00022_lebesgueMeasure1D hmeas hfin 1
    rw [l1IntegralOnR_eq_mul_indicator, hEq]
    refine ⟨hres.1, ?_⟩
    rw [hres.2, hnull]; change 1 * (0 : ℝ) = 0; ring
  -- Indicatriz `1_K` de Smith–Volterra–Cantor
  have hK_eq_ind : TINT_PRO_00019_svcIndicator = TINT_DEF_00024_indicator TINT_EXA_00004_svcSet := by
    ext x; unfold TINT_PRO_00019_svcIndicator TINT_DEF_00024_indicator; rfl
  have hK_bm : TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR TINT_PRO_00019_svcIndicator := by
    rw [hK_eq_ind]; exact realMeasurable_indicator TINT_COR_00006_smith_volterra_cantor.1
  have hK_sub01 : TINT_EXA_00004_svcSet ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => by
    have h0 := Set.mem_iInter.mp hx 0
    rwa [TratadoIntegracion.Chapter4.SmithVolterraCantor.svcStage_zero] at h0
  have hK_mul_eq : (fun x => TINT_PRO_00019_svcIndicator x * TINT_DEF_00024_indicator (Set.Icc 0 1) x) =
      fun x => 1 * TINT_DEF_00024_indicator TINT_EXA_00004_svcSet x := by
    ext x; rw [hK_eq_ind]; unfold TINT_DEF_00024_indicator
    by_cases hx : x ∈ TINT_EXA_00004_svcSet
    · rw [if_pos hx, if_pos (hK_sub01 hx)]
    · rw [if_neg hx]; ring
  have hK_fin : TINT_DEF_00022_lebesgueMeasure1D TINT_EXA_00004_svcSet < posInf := by
    rw [TINT_COR_00006_smith_volterra_cantor.2.2.2.2]; exact ofReal_lt_posInf _
  have hK_l1 := l1_real_smul_indicator TINT_DEF_00022_lebesgueMeasure1D
    TINT_COR_00006_smith_volterra_cantor.2.1 hK_fin 1
  have hK_val : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) TINT_PRO_00019_svcIndicator = 1 / 2 := by
    rw [l1IntegralOnR_eq_mul_indicator, hK_mul_eq, hK_l1.2,
      TINT_COR_00006_smith_volterra_cantor.2.2.2.2, toReal_ofReal_of_nonneg (by norm_num)]
    ring
  -- Convergencia `L¹` de `TINT_CEX_00010_dirichletApprox n` hacia `D` en `[0, 1]`
  have h01_m : Set.Icc (0 : ℝ) 1 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    (lebesgueMeasure1D_Icc zero_le_one).1
  let f_n : ℕ → ℝ → ℝ := fun n x =>
    TINT_CEX_00010_dirichletApprox n x * TINT_DEF_00024_indicator (Set.Icc 0 1) x
  let f_D : ℝ → ℝ := fun x =>
    TINT_EXA_00001_dirichlet x * TINT_DEF_00024_indicator (Set.Icc 0 1) x
  have hfn_m : ∀ n, TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D (f_n n) := fun n =>
    (TINT_THM_00032_riemann_subset_lebesgue zero_lt_one
      (TINT_CEX_00010_monotone_pointwise_escape.1 n).1).1
  have hfD_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D f_D :=
    realMeasurable_mul (borelMeasurableR_imp_lebesgueMeasurableR hD_bm) (realMeasurable_indicator h01_m)
  have hconv_fn : ∀ x, Tendsto (fun n => f_n n x) atTop (nhds (f_D x)) := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have h1 : ∀ n, f_n n x = TINT_CEX_00010_dirichletApprox n x := fun n => by
        dsimp only [f_n, TINT_DEF_00024_indicator]; rw [if_pos hx, mul_one]
      have h2 : f_D x = TINT_EXA_00001_dirichlet x := by
        dsimp only [f_D, TINT_DEF_00024_indicator]; rw [if_pos hx, mul_one]
      simp_rw [h1, h2]; exact TINT_CEX_00010_monotone_pointwise_escape.2.1 x hx
    · have h1 : ∀ n, f_n n x = 0 := fun n => by
        dsimp only [f_n, TINT_DEF_00024_indicator]; rw [if_neg hx, mul_zero]
      have h2 : f_D x = 0 := by
        dsimp only [f_D, TINT_DEF_00024_indicator]; rw [if_neg hx, mul_zero]
      simp_rw [h1, h2]; exact tendsto_const_nhds
  have hdom_fn : ∀ n x, ofReal |f_n n x| ≤ TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x := by
    intro n x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hbdn := (TINT_CEX_00010_monotone_pointwise_escape.1 n).2.2 x hx
      have h1 : f_n n x = TINT_CEX_00010_dirichletApprox n x := by
        dsimp only [f_n, TINT_DEF_00024_indicator]; rw [if_pos hx, mul_one]
      rw [h1, abs_of_nonneg hbdn.1, ofReal_of_nonneg hbdn.1]
      unfold TINT_DEF_00024_nnIndicator; rw [if_pos hx]
      show TINT_CEX_00010_dirichletApprox n x ≤ 1
      exact le_trans hbdn.2.1 hbdn.2.2
    · have h1 : f_n n x = 0 := by
        dsimp only [f_n, TINT_DEF_00024_indicator]; rw [if_neg hx, mul_zero]
      rw [h1, abs_zero, ofReal_of_nonneg (le_refl 0)]; exact zero_le _
  have h1_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (TINT_DEF_00024_nnIndicator (Set.Icc 0 1)) < posInf := by
    rw [nnIntegral_indicator TINT_DEF_00022_lebesgueMeasure1D h01_m,
      (lebesgueMeasure1D_Icc zero_le_one).2]
    exact ofReal_lt_posInf _
  have hdct_D := TINT_THM_00031_dominated_convergence_real TINT_DEF_00022_lebesgueMeasure1D
    f_n f_D (TINT_DEF_00024_nnIndicator (Set.Icc 0 1)) hfn_m hfD_m
    (nnMeasurable_nnIndicator h01_m) h1_int (ae_of_all _ hconv_fn) (fun n => ae_of_all _ (hdom_fn n))
  have hL1_eq : (fun n => (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
        (fun x => ofReal |TINT_CEX_00010_dirichletApprox n x - TINT_EXA_00001_dirichlet x|)).toReal) =
      fun n => (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun x => ofReal |f_n n x - f_D x|)).toReal := by
    funext n; congr 1; unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext x
    unfold f_n f_D TINT_DEF_00024_indicator TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [if_pos hx, if_pos hx, mul_one, mul_one, mul_one]
    · rw [if_neg hx, if_neg hx, mul_zero, mul_zero, mul_zero, sub_self, abs_zero,
        ofReal_of_nonneg (le_refl 0)]; rfl
  have hint_eq : (fun n => l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
      (TINT_CEX_00010_dirichletApprox n)) = fun n => l1IntegralR TINT_DEF_00022_lebesgueMeasure1D (f_n n) :=
    funext fun n => l1IntegralOnR_eq_mul_indicator _ _ _
  refine ⟨⟨hD_not_R hab, hD_bm, (hD_on_int (le_of_lt hab)).1, (hD_on_int (le_of_lt hab)).2⟩,
          ⟨hD_not_R zero_lt_one, (hD_on_int zero_le_one).2⟩,
          ⟨TINT_PRO_00019_indicator_not_integrable.2.2.2, hK_bm, hK_mul_eq ▸ hK_l1.1, hK_val⟩,
          ⟨hL1_eq ▸ hdct_D.2.2.1, ?_⟩⟩
  rw [hint_eq, l1IntegralOnR_eq_mul_indicator]
  exact hdct_D.2.2.2

/-! ### `TINT-CEX-00016` (§6.6.2, `choice-use: AC_omega`): Integral impropia de Riemann fuera de `ℒ¹([0, +∞), λ₁)` -/

/-- `TINT-CEX-00016`: Escalera armónica alternada `s(x) := (-1)^{k-1}/k` en `[k-1, k)` (`k ≥ 1`),
`0` para `x < 0`. -/
noncomputable def TINT_CEX_00016_altHarmonicStep (x : ℝ) : ℝ :=
  if 0 ≤ x then (-1 : ℝ) ^ (Nat.floor x) / ((Nat.floor x : ℝ) + 1) else 0

/-- Suma parcial alternada `S_N := ∑_{k=0}^{N-1} (-1)^k / (k+1)`. -/
noncomputable def altHarmonicPartial (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1)

/-- Convergencia de la serie armónica alternada por el criterio de Leibniz (`choice-use: none`). -/
lemma altHarmonicPartial_converges : ∃ L : ℝ, Tendsto altHarmonicPartial atTop (nhds L) := by
  have heven_mono : Monotone (fun n => altHarmonicPartial (2 * n)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    unfold altHarmonicPartial
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpe : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    have hpo : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, hpe]; norm_num
    rw [hpe, hpo, neg_div]
    have hle : (1 : ℝ) / (((2 * n + 1 : ℕ) : ℝ) + 1) ≤ (1 : ℝ) / (((2 * n : ℕ) : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith
  have hodd_anti : Antitone (fun n => altHarmonicPartial (2 * n + 1)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    unfold altHarmonicPartial
    have h2 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
    have h2' : 2 * n + 2 = (2 * n + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, h2', Finset.sum_range_succ]
    have hpe : (-1 : ℝ) ^ (2 * n + 2) = 1 := by
      have : 2 * n + 2 = 2 * (n + 1) := by omega
      rw [this, pow_mul]; norm_num
    have hpo : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpo, hpe, neg_div]
    have hle : (1 : ℝ) / (((2 * n + 2 : ℕ) : ℝ) + 1) ≤ (1 : ℝ) / (((2 * n + 1 : ℕ) : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith
  have heven_le_1 : ∀ n, altHarmonicPartial (2 * n) ≤ 1 := fun n => by
    have hstep : altHarmonicPartial (2 * n) ≤ altHarmonicPartial (2 * n + 1) := by
      unfold altHarmonicPartial
      rw [Finset.sum_range_succ]
      have hpe : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
      rw [hpe]; linarith [show (0 : ℝ) ≤ 1 / (((2 * n : ℕ) : ℝ) + 1) by positivity]
    have hle0 : altHarmonicPartial (2 * n + 1) ≤ altHarmonicPartial 1 := hodd_anti (Nat.zero_le n)
    have h1 : altHarmonicPartial 1 = 1 := by simp [altHarmonicPartial]
    linarith
  let L : ℝ := sSup (Set.range fun n => altHarmonicPartial (2 * n))
  have heven_lim : Tendsto (fun n => altHarmonicPartial (2 * n)) atTop (nhds L) :=
    tendsto_sSup_of_monotone_bddAbove heven_mono heven_le_1
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at heven_lim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven_lim (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
  refine ⟨2 * max N₁ N₂, fun N hN => ?_⟩
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : N₁ ≤ m := by omega
    have h1 := hN₁ m hm
    have h2 : m + m = 2 * m := by omega
    rw [h2]; exact lt_trans h1 (by linarith)
  · have hm1 : N₁ ≤ m := by omega
    have hm2 : N₂ ≤ m := by omega
    have h1 := hN₁ m hm1
    have hstep : altHarmonicPartial (2 * m + 1) =
        altHarmonicPartial (2 * m) + 1 / (((2 * m : ℕ) : ℝ) + 1) := by
      unfold altHarmonicPartial
      rw [Finset.sum_range_succ]
      have hpe : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [hpe]
    rw [Real.dist_eq] at h1 ⊢
    rw [hstep]
    have hsmall : 1 / (((2 * m : ℕ) : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : N₂ + 1 ≤ 2 * m + 1))) hN₂
    have htri := abs_add_le (altHarmonicPartial (2 * m) - L) (1 / (((2 * m : ℕ) : ℝ) + 1))
    have hrew : altHarmonicPartial (2 * m) + 1 / (((2 * m : ℕ) : ℝ) + 1) - L =
        (altHarmonicPartial (2 * m) - L) + 1 / (((2 * m : ℕ) : ℝ) + 1) := by ring
    rw [hrew]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (((2 * m : ℕ) : ℝ) + 1))] at htri
    linarith

/-- `TINT-CEX-00016` (`choice-use: AC_omega`): La escalera armónica alternada es Borel-medible,
Riemann-integrable en `[0, R]` para todo `R > 0` con límite impropio finito `L`, pero
`∫_{[0, +∞)} |s| = ∫ s⁺ = ∫ s⁻ = +∞` y por tanto `s ∉ ℒ¹([0, +∞), λ₁)`. -/
theorem TINT_CEX_00016_improper_riemann_not_L1 :
    TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR TINT_CEX_00016_altHarmonicStep ∧
    (∀ (R : ℝ) (hR : 0 < R), TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet hR) ∧
    (∃ L : ℝ, Tendsto (fun R : ℝ => if h : 0 < R then
        TINT_NOT_00002_integral h TINT_CEX_00016_altHarmonicStep else 0) atTop (nhds L)) ∧
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 0)
      (fun x => extAbs (ofRealFun TINT_CEX_00016_altHarmonicStep x)) = posInf ∧
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 0)
      (fun x => extPosPart (ofRealFun TINT_CEX_00016_altHarmonicStep x)) = posInf ∧
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 0)
      (fun x => extNegPart (ofRealFun TINT_CEX_00016_altHarmonicStep x)) = posInf ∧
    ¬ L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CEX_00016_altHarmonicStep x * TINT_DEF_00024_indicator (Set.Ici 0) x) := by
  -- 1. Borel-medibilidad como límite puntual de sumas parciales escalonadas
  let sPart : ℕ → ℝ → ℝ := fun n x =>
    ∑ k ∈ Finset.range n, ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) *
      TINT_DEF_00024_indicator (Set.Ico (k : ℝ) ((k : ℝ) + 1)) x
  have hsPart_bm : ∀ n, TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR (sPart n) := fun n =>
    realMeasurable_finset_sum (Finset.range n) _ fun k _ =>
      realMeasurable_smul (realMeasurable_indicator (Ico_mem_borelR _ _)) _
  have hs_eval_Ico : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) →
      TINT_CEX_00016_altHarmonicStep x = (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
    intro k x hx
    have hfl : Nat.floor x = k := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hx.1) |>.mpr hx
    unfold TINT_CEX_00016_altHarmonicStep
    rw [if_pos (le_trans (Nat.cast_nonneg k) hx.1), hfl]
  have hsPart_lim : ∀ x, Tendsto (fun n => sPart n x) atTop (nhds (TINT_CEX_00016_altHarmonicStep x)) := by
    intro x
    by_cases hx0 : 0 ≤ x
    · let k₀ : ℕ := Nat.floor x
      have hk₀_mem : x ∈ Set.Ico (k₀ : ℝ) ((k₀ : ℝ) + 1) :=
        ⟨Nat.floor_le hx0, Nat.lt_floor_add_one x⟩
      have hev : ∀ n ≥ k₀ + 1, sPart n x = TINT_CEX_00016_altHarmonicStep x := by
        intro n hn
        rw [hs_eval_Ico k₀ x hk₀_mem]
        unfold sPart
        rw [Finset.sum_eq_single k₀]
        · unfold TINT_DEF_00024_indicator; rw [if_pos hk₀_mem, mul_one]
        · intro k _ hne
          have hnot : x ∉ Set.Ico (k : ℝ) ((k : ℝ) + 1) := fun hxk =>
            hne ((Nat.floor_eq_iff hx0).mpr hxk).symm
          unfold TINT_DEF_00024_indicator; rw [if_neg hnot, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      exact tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) hev
    · have h0 : ∀ n, sPart n x = 0 := fun n => by
        unfold sPart
        refine Finset.sum_eq_zero fun k _ => ?_
        have hnot : x ∉ Set.Ico (k : ℝ) ((k : ℝ) + 1) := fun h =>
          hx0 (le_trans (Nat.cast_nonneg k) h.1)
        unfold TINT_DEF_00024_indicator; rw [if_neg hnot, mul_zero]
      have hs0 : TINT_CEX_00016_altHarmonicStep x = 0 := by
        unfold TINT_CEX_00016_altHarmonicStep; rw [if_neg hx0]
      simp_rw [h0, hs0]; exact tendsto_const_nhds
  have hs_bm : TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR TINT_CEX_00016_altHarmonicStep :=
    realMeasurable_of_tendsto sPart TINT_CEX_00016_altHarmonicStep hsPart_bm hsPart_lim
  -- 2. Integrabilidad Riemann y fórmula exacta en `[0, R]` para todo `R > 0`
  have hconst_int : ∀ {u v : ℝ} (huv : u < v) (c : ℝ),
      (fun _ : ℝ => c) ∈ TINT_NOT_00002_RiemannSet huv ∧
      TINT_NOT_00002_integral huv (fun _ : ℝ => c) = c * (v - u) := by
    intro u v huv c
    have hi := (TINT_THM_00008_continuous_integrable huv (continuousOn_const (c := c))).1
    have hb := TINT_PRO_00010_bounds hi (m := c) (M := c) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    exact ⟨hi, le_antisymm hb.2 hb.1⟩
  have hunit_block : ∀ k : ℕ,
      let hlt : (k : ℝ) < (k : ℝ) + 1 := by linarith
      TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet hlt ∧
      TINT_NOT_00002_integral hlt TINT_CEX_00016_altHarmonicStep = (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
    intro k
    have hlt : (k : ℝ) < (k : ℝ) + 1 := by linarith
    have hc := hconst_int hlt ((-1 : ℝ) ^ k / ((k : ℝ) + 1))
    have hmod := TINT_PRO_00010_finite_mod hc.1 ({(k : ℝ) + 1} : Finset ℝ)
      (h := TINT_CEX_00016_altHarmonicStep) (fun x hx hne => by
        have hlt_x : x < (k : ℝ) + 1 := lt_of_le_of_ne hx.2 (Finset.notMem_singleton.mp hne)
        exact hs_eval_Ico k x ⟨hx.1, hlt_x⟩)
    refine ⟨hmod.1, ?_⟩
    rw [hmod.2, hc.2]; ring
  have hs_bd : ∀ x : ℝ, (-1 : ℝ) ≤ TINT_CEX_00016_altHarmonicStep x ∧
      TINT_CEX_00016_altHarmonicStep x ≤ 1 := by
    intro x
    unfold TINT_CEX_00016_altHarmonicStep
    split_ifs
    · have h1 : |(-1 : ℝ) ^ (Nat.floor x) / ((Nat.floor x : ℝ) + 1)| ≤ 1 := by
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor x)]) (by positivity)
      exact abs_le.mp h1
    · norm_num
  have hnat_block : ∀ (N : ℕ) (hN1 : 1 ≤ N),
      let hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet hN ∧
      TINT_NOT_00002_integral hN TINT_CEX_00016_altHarmonicStep = altHarmonicPartial N := by
    intro N hN1
    induction N with
    | zero => omega
    | succ N ih =>
      cases N with
      | zero =>
        have h0 := hunit_block 0
        have h1 : altHarmonicPartial 1 = (-1 : ℝ) ^ 0 / ((0 : ℕ) + 1 : ℝ) := by
          simp [altHarmonicPartial]
        have ha : ((0 : ℕ) : ℝ) = (0 : ℝ) := by norm_num
        have hb : ((0 : ℕ) : ℝ) + 1 = ((1 : ℕ) : ℝ) := by norm_num
        have hpair : ∀ {u v : ℝ} (huv : u < v), u = 0 → v = ((1 : ℕ) : ℝ) →
            (TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet huv ∧
             TINT_NOT_00002_integral huv TINT_CEX_00016_altHarmonicStep = altHarmonicPartial 1) →
            TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet (show (0 : ℝ) < ((1 : ℕ) : ℝ) by norm_num) ∧
            TINT_NOT_00002_integral (show (0 : ℝ) < ((1 : ℕ) : ℝ) by norm_num) TINT_CEX_00016_altHarmonicStep =
              altHarmonicPartial 1 := by
          intro u v huv hu hv hres; subst hu; subst hv; exact hres
        exact hpair (show ((0 : ℕ) : ℝ) < ((0 : ℕ) : ℝ) + 1 by norm_num) ha hb
          ⟨h0.1, h0.2.trans h1.symm⟩
      | succ N =>
        have hprev := ih (by omega)
        have hstep := hunit_block (N + 1)
        have hadd := TINT_PRO_00011_interval_additivity
          (a := (0 : ℝ)) (c := ((N + 1 : ℕ) : ℝ)) (b := ((N + 2 : ℕ) : ℝ))
          (by positivity) (by push_cast; linarith) (f := TINT_CEX_00016_altHarmonicStep)
          (fun x _ => hs_bd x)
        have hmem_l : TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet (show (0 : ℝ) < ((N + 1 : ℕ) : ℝ) by positivity) :=
          hprev.1
        have hstep_tr : TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet
              (show ((N + 1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) by push_cast; linarith) ∧
            TINT_NOT_00002_integral (show ((N + 1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) by push_cast; linarith)
              TINT_CEX_00016_altHarmonicStep = (-1 : ℝ) ^ (N + 1) / (((N + 1 : ℕ) : ℝ) + 1) := by
          have hEq : ((N + 1 : ℕ) : ℝ) + 1 = ((N + 2 : ℕ) : ℝ) := by push_cast; ring
          have htr : ∀ {v : ℝ} (hv : ((N + 1 : ℕ) : ℝ) < v), v = ((N + 2 : ℕ) : ℝ) →
              (TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet hv ∧
               TINT_NOT_00002_integral hv TINT_CEX_00016_altHarmonicStep = (-1 : ℝ) ^ (N + 1) / (((N + 1 : ℕ) : ℝ) + 1)) →
              TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet
                (show ((N + 1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) by push_cast; linarith) ∧
              TINT_NOT_00002_integral (show ((N + 1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) by push_cast; linarith)
                TINT_CEX_00016_altHarmonicStep = (-1 : ℝ) ^ (N + 1) / (((N + 1 : ℕ) : ℝ) + 1) := by
            intro v hv hveq hres; subst hveq; exact hres
          exact htr (show ((N + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 by linarith) hEq hstep
        have htot := hadd.1.mpr ⟨hmem_l, hstep_tr.1⟩
        refine ⟨htot, ?_⟩
        rw [hadd.2 htot, hprev.2, hstep_tr.2]
        exact (Finset.sum_range_succ _ (N + 1)).symm
  have hR_formula : ∀ (R : ℝ) (hR : 0 < R),
      TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet hR ∧
      TINT_NOT_00002_integral hR TINT_CEX_00016_altHarmonicStep =
        altHarmonicPartial (Nat.floor R) +
          (R - (Nat.floor R : ℝ)) * ((-1 : ℝ) ^ (Nat.floor R) / ((Nat.floor R : ℝ) + 1)) := by
    intro R hR
    let N : ℕ := Nat.floor R
    have hNR_le : (N : ℝ) ≤ R := Nat.floor_le (le_of_lt hR)
    have hRN_lt : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
    rcases eq_or_lt_of_le (Nat.zero_le N) with hN0 | hNpos
    · have hN0' : N = 0 := hN0.symm
      have hc := hconst_int hR ((-1 : ℝ) ^ 0 / ((0 : ℕ) + 1 : ℝ))
      have hmod := TINT_PRO_00010_finite_mod hc.1 (∅ : Finset ℝ)
        (h := TINT_CEX_00016_altHarmonicStep) (fun x hx _ => by
          have hx_lt : x < (0 : ℕ) + 1 := by
            have : R < 1 := by simpa [N, hN0'] using hRN_lt
            linarith [hx.2]
          exact hs_eval_Ico 0 x ⟨by simpa using hx.1, by simpa using hx_lt⟩)
      refine ⟨hmod.1, ?_⟩
      rw [hmod.2, hc.2]
      simp only [N, hN0', altHarmonicPartial, Finset.sum_range_zero, Nat.cast_zero, sub_zero, zero_add]
      ring
    · rcases eq_or_lt_of_le hNR_le with hEq | hlt
      · have hnb := hnat_block N (by omega)
        have hnb_tr : TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet hR ∧
            TINT_NOT_00002_integral hR TINT_CEX_00016_altHarmonicStep = altHarmonicPartial N := by
          have htr : ∀ {v : ℝ} (hv : 0 < v), v = R →
              (TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet hv ∧
               TINT_NOT_00002_integral hv TINT_CEX_00016_altHarmonicStep = altHarmonicPartial N) →
              TINT_CEX_00016_altHarmonicStep ∈ TINT_NOT_00002_RiemannSet hR ∧
              TINT_NOT_00002_integral hR TINT_CEX_00016_altHarmonicStep = altHarmonicPartial N := by
            intro v hv hveq hres; subst hveq; exact hres
          exact htr (show (0 : ℝ) < (N : ℝ) by exact_mod_cast hNpos) hEq hnb
        refine ⟨hnb_tr.1, ?_⟩
        have hfl : (Nat.floor R : ℝ) = R := hEq
        rw [hnb_tr.2, hfl, sub_self, zero_mul, add_zero]
      · have hnb := hnat_block N (by omega)
        have htail_c := hconst_int hlt ((-1 : ℝ) ^ N / ((N : ℝ) + 1))
        have htail := TINT_PRO_00010_finite_mod htail_c.1 (∅ : Finset ℝ)
          (h := TINT_CEX_00016_altHarmonicStep) (fun x hx _ =>
            hs_eval_Ico N x ⟨hx.1, lt_of_le_of_lt hx.2 hRN_lt⟩)
        have hadd := TINT_PRO_00011_interval_additivity
          (show (0 : ℝ) < (N : ℝ) by exact_mod_cast hNpos) hlt
          (f := TINT_CEX_00016_altHarmonicStep) (fun x _ => hs_bd x)
        have htot := hadd.1.mpr ⟨hnb.1, htail.1⟩
        refine ⟨htot, ?_⟩
        rw [hadd.2 htot, hnb.2, htail.2, htail_c.2]; ring
  -- 3. Convergencia de la integral impropia de Riemann
  have himproper : ∃ L : ℝ, Tendsto (fun R : ℝ => if h : 0 < R then
      TINT_NOT_00002_integral h TINT_CEX_00016_altHarmonicStep else 0) atTop (nhds L) := by
    obtain ⟨L, hL⟩ := altHarmonicPartial_converges
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hL (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
    refine ⟨(max (max N₁ N₂) 1 : ℝ), fun R hR => ?_⟩
    have hRpos : 0 < R := by
      have : (1 : ℝ) ≤ (max (max N₁ N₂) 1 : ℝ) := le_max_right _ _
      linarith
    rw [dif_pos hRpos, (hR_formula R hRpos).2, Real.dist_eq]
    let N : ℕ := Nat.floor R
    have hN1 : N₁ ≤ N := Nat.le_floor (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR)
    have hN2 : N₂ ≤ N := Nat.le_floor (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR)
    have hS := hN₁ N hN1
    rw [Real.dist_eq] at hS
    have hrem : |(R - (N : ℝ)) * ((-1 : ℝ) ^ N / ((N : ℝ) + 1))| < ε / 2 := by
      have h0 : 0 ≤ R - (N : ℝ) := sub_nonneg.mpr (Nat.floor_le (le_of_lt hRpos))
      have h1 : R - (N : ℝ) < 1 := by linarith [Nat.lt_floor_add_one R]
      rw [abs_mul, abs_of_nonneg h0, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have hsmall : 1 / ((N : ℝ) + 1) < ε / 2 :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hN2 1)) hN₂
      calc (R - (N : ℝ)) * (1 / ((N : ℝ) + 1))
          ≤ 1 * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_right (le_of_lt h1) (by positivity)
        _ = 1 / ((N : ℝ) + 1) := one_mul _
        _ < ε / 2 := hsmall
    have hrew : altHarmonicPartial N + (R - (N : ℝ)) * ((-1 : ℝ) ^ N / ((N : ℝ) + 1)) - L =
        (altHarmonicPartial N - L) + (R - (N : ℝ)) * ((-1 : ℝ) ^ N / ((N : ℝ) + 1)) := by ring
    rw [hrew]
    linarith [abs_add_le (altHarmonicPartial N - L) ((R - (N : ℝ)) * ((-1 : ℝ) ^ N / ((N : ℝ) + 1)))]
  -- 4. Divergencia de `∫_{[0, +∞)} |s|`, `∫ s⁺` y `∫ s⁻`
  have hIco_int : ∀ (c : ℝ) (hc : 0 ≤ c) (k : ℕ),
      TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun x => ofReal c * TINT_DEF_00024_nnIndicator (Set.Ico (k : ℝ) ((k : ℝ) + 1)) x) =
        ofReal c := by
    intro c hc k
    have hI := lebesgueMeasure1D_Ico (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
    rw [nnIntegral_smul_indicator TINT_DEF_00022_lebesgueMeasure1D hc hI.1, hI.2]
    have hsub : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
    rw [hsub, ofReal_of_nonneg zero_le_one]; exact mul_one _
  have habs_inf : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 0)
      (fun x => extAbs (ofRealFun TINT_CEX_00016_altHarmonicStep x)) = posInf := by
    let term : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun k x =>
      ofReal (1 / ((k : ℝ) + 1)) * TINT_DEF_00024_nnIndicator (Set.Ico (k : ℝ) ((k : ℝ) + 1)) x
    have hterm_m : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (term k) := fun k =>
      nnMeasurable_mul (extMeasurable_const _ _)
        (nnMeasurable_nnIndicator (lebesgueMeasure1D_Ico (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)).1)
    have hle : ∀ x, TINT_DEF_00016_extSeries (fun k => term k x) ≤
        extAbs (ofRealFun TINT_CEX_00016_altHarmonicStep x) * TINT_DEF_00024_nnIndicator (Set.Ici 0) x := by
      intro x
      by_cases hx : 0 ≤ x
      · let k₀ : ℕ := Nat.floor x
        have hk₀ : x ∈ Set.Ico (k₀ : ℝ) ((k₀ : ℝ) + 1) := ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩
        have heq_ser : TINT_DEF_00016_extSeries (fun k => term k x) = term k₀ x :=
          extSeries_eq_single fun k hk => by
            have hnot : x ∉ Set.Ico (k : ℝ) ((k : ℝ) + 1) := fun hxk =>
              hk ((Nat.floor_eq_iff hx).mpr hxk).symm
            unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        rw [heq_ser]
        have hx0 : x ∈ Set.Ici (0 : ℝ) := hx
        unfold term ofRealFun TINT_DEF_00024_nnIndicator
        rw [if_pos hk₀, if_pos hx0, mul_one, mul_one, hs_eval_Ico k₀ x hk₀, DominatedConvergence.extAbs_finite,
          abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity : (0 : ℝ) < (k₀ : ℝ) + 1)]
      · have h0 : ∀ k, term k x = 0 := fun k => by
          have hnot : x ∉ Set.Ico (k : ℝ) ((k : ℝ) + 1) := fun h => hx (le_trans (Nat.cast_nonneg k) h.1)
          unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        simp_rw [h0]; rw [TINT_DEF_00016_extSeries_zero]; exact zero_le _
    have hmon := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hle
    rw [(TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D term hterm_m).2] at hmon
    simp_rw [show ∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (term k) =
      ofReal (1 / ((k : ℝ) + 1)) from fun k => hIco_int _ (by positivity) k] at hmon
    rw [harmonic_extSeries_eq_posInf] at hmon
    exact le_antisymm (le_posInf _) hmon
  have hpos_inf : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 0)
      (fun x => extPosPart (ofRealFun TINT_CEX_00016_altHarmonicStep x)) = posInf := by
    let term : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun j x =>
      ofReal (1 / (2 * (j : ℝ) + 1)) * TINT_DEF_00024_nnIndicator (Set.Ico ((2 * j : ℕ) : ℝ) (((2 * j : ℕ) : ℝ) + 1)) x
    have hterm_m : ∀ j, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (term j) := fun j =>
      nnMeasurable_mul (extMeasurable_const _ _)
        (nnMeasurable_nnIndicator (lebesgueMeasure1D_Ico (by linarith : ((2 * j : ℕ) : ℝ) ≤ ((2 * j : ℕ) : ℝ) + 1)).1)
    have hle : ∀ x, TINT_DEF_00016_extSeries (fun j => term j x) ≤
        extPosPart (ofRealFun TINT_CEX_00016_altHarmonicStep x) * TINT_DEF_00024_nnIndicator (Set.Ici 0) x := by
      intro x
      by_cases hx : 0 ≤ x ∧ Even (Nat.floor x)
      · obtain ⟨j₀, hj₀⟩ := hx.2
        have hj₀' : Nat.floor x = 2 * j₀ := by omega
        have hmem : x ∈ Set.Ico ((2 * j₀ : ℕ) : ℝ) (((2 * j₀ : ℕ) : ℝ) + 1) := by
          rw [← hj₀']; exact ⟨Nat.floor_le hx.1, Nat.lt_floor_add_one x⟩
        have heq_ser : TINT_DEF_00016_extSeries (fun j => term j x) = term j₀ x :=
          extSeries_eq_single fun j hj => by
            have hnot : x ∉ Set.Ico ((2 * j : ℕ) : ℝ) (((2 * j : ℕ) : ℝ) + 1) := fun hxj => by
              have hfl : Nat.floor x = 2 * j := (Nat.floor_eq_iff hx.1).mpr hxj
              omega
            unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        rw [heq_ser]
        have hx0 : x ∈ Set.Ici (0 : ℝ) := hx.1
        unfold term ofRealFun TINT_DEF_00024_nnIndicator
        rw [if_pos hmem, if_pos hx0, mul_one, mul_one, hs_eval_Ico (2 * j₀) x hmem, extPosPart_finite]
        have hpe : (-1 : ℝ) ^ (2 * j₀) = 1 := by rw [pow_mul]; norm_num
        rw [hpe, Nat.cast_mul, Nat.cast_ofNat, max_eq_left (by positivity)]
      · have h0 : ∀ j, term j x = 0 := fun j => by
          have hnot : x ∉ Set.Ico ((2 * j : ℕ) : ℝ) (((2 * j : ℕ) : ℝ) + 1) := fun hxj => by
            have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hxj.1
            have hfl : Nat.floor x = 2 * j := (Nat.floor_eq_iff hx0).mpr hxj
            exact hx ⟨hx0, ⟨j, by omega⟩⟩
          unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        simp_rw [h0]; rw [TINT_DEF_00016_extSeries_zero]; exact zero_le _
    have hmon := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hle
    rw [(TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D term hterm_m).2] at hmon
    simp_rw [show ∀ j, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (term j) =
      ofReal (1 / (2 * (j : ℝ) + 1)) from fun j => hIco_int _ (by positivity) (2 * j)] at hmon
    have hhalf : ∀ j : ℕ, ofReal (1 / 2) * ofReal (1 / ((j : ℝ) + 1)) ≤ ofReal (1 / (2 * (j : ℝ) + 1)) := fun j => by
      rw [ofReal_of_nonneg (by norm_num), ofReal_of_nonneg (by positivity),
        ofReal_of_nonneg (by positivity), finite_mul_finite]
      show (1 / 2 : ℝ) * (1 / ((j : ℝ) + 1)) ≤ 1 / (2 * (j : ℝ) + 1)
      rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
      linarith
    have hlow := TINT_THM_00022_mono hhalf
    rw [TINT_THM_00022_mul_const, harmonic_extSeries_eq_posInf, ofReal_of_nonneg (by norm_num),
      finite_mul_posInf_of_pos (by norm_num)] at hlow
    exact le_antisymm (le_posInf _) (le_trans hlow hmon)
  have hneg_inf : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 0)
      (fun x => extNegPart (ofRealFun TINT_CEX_00016_altHarmonicStep x)) = posInf := by
    let term : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun j x =>
      ofReal (1 / (2 * ((j : ℝ) + 1))) *
        TINT_DEF_00024_nnIndicator (Set.Ico ((2 * j + 1 : ℕ) : ℝ) (((2 * j + 1 : ℕ) : ℝ) + 1)) x
    have hterm_m : ∀ j, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (term j) := fun j =>
      nnMeasurable_mul (extMeasurable_const _ _)
        (nnMeasurable_nnIndicator (lebesgueMeasure1D_Ico (by linarith : ((2 * j + 1 : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) + 1)).1)
    have hle : ∀ x, TINT_DEF_00016_extSeries (fun j => term j x) ≤
        extNegPart (ofRealFun TINT_CEX_00016_altHarmonicStep x) * TINT_DEF_00024_nnIndicator (Set.Ici 0) x := by
      intro x
      by_cases hx : 0 ≤ x ∧ Odd (Nat.floor x)
      · obtain ⟨j₀, hj₀⟩ := hx.2
        have hmem : x ∈ Set.Ico ((2 * j₀ + 1 : ℕ) : ℝ) (((2 * j₀ + 1 : ℕ) : ℝ) + 1) := by
          rw [← hj₀]; exact ⟨Nat.floor_le hx.1, Nat.lt_floor_add_one x⟩
        have heq_ser : TINT_DEF_00016_extSeries (fun j => term j x) = term j₀ x :=
          extSeries_eq_single fun j hj => by
            have hnot : x ∉ Set.Ico ((2 * j + 1 : ℕ) : ℝ) (((2 * j + 1 : ℕ) : ℝ) + 1) := fun hxj => by
              have hfl : Nat.floor x = 2 * j + 1 := (Nat.floor_eq_iff hx.1).mpr hxj
              omega
            unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        rw [heq_ser]
        have hx0 : x ∈ Set.Ici (0 : ℝ) := hx.1
        unfold term ofRealFun TINT_DEF_00024_nnIndicator
        rw [if_pos hmem, if_pos hx0, mul_one, mul_one, hs_eval_Ico (2 * j₀ + 1) x hmem, extNegPart_finite]
        have hpo : (-1 : ℝ) ^ (2 * j₀ + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hpo, neg_div, neg_neg]
        have hden : ((2 * j₀ + 1 : ℕ) : ℝ) + 1 = 2 * ((j₀ : ℝ) + 1) := by push_cast; ring
        rw [hden, max_eq_left (by positivity)]
      · have h0 : ∀ j, term j x = 0 := fun j => by
          have hnot : x ∉ Set.Ico ((2 * j + 1 : ℕ) : ℝ) (((2 * j + 1 : ℕ) : ℝ) + 1) := fun hxj => by
            have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hxj.1
            have hfl : Nat.floor x = 2 * j + 1 := (Nat.floor_eq_iff hx0).mpr hxj
            exact hx ⟨hx0, ⟨j, hfl⟩⟩
          unfold term TINT_DEF_00024_nnIndicator; rw [if_neg hnot, mul_zero]
        simp_rw [h0]; rw [TINT_DEF_00016_extSeries_zero]; exact zero_le _
    have hmon := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hle
    rw [(TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D term hterm_m).2] at hmon
    simp_rw [show ∀ j, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (term j) =
      ofReal (1 / (2 * ((j : ℝ) + 1))) from fun j => hIco_int _ (by positivity) (2 * j + 1)] at hmon
    have hhalf : ∀ j : ℕ, ofReal (1 / 2) * ofReal (1 / ((j : ℝ) + 1)) = ofReal (1 / (2 * ((j : ℝ) + 1))) := fun j => by
      rw [ofReal_of_nonneg (by norm_num), ofReal_of_nonneg (by positivity),
        ofReal_of_nonneg (by positivity), finite_mul_finite]
      exact ext_finite (one_div_mul_one_div 2 ((j : ℝ) + 1))
    simp_rw [← hhalf] at hmon
    rw [TINT_THM_00022_mul_const, harmonic_extSeries_eq_posInf, ofReal_of_nonneg (by norm_num),
      finite_mul_posInf_of_pos (by norm_num)] at hmon
    exact le_antisymm (le_posInf _) hmon
  have hnot_L1 : ¬ L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CEX_00016_altHarmonicStep x * TINT_DEF_00024_indicator (Set.Ici 0) x) := by
    intro hL1
    have hfin := ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hL1).2
    have hEq : (fun x => extAbs (ofRealFun (fun y =>
        TINT_CEX_00016_altHarmonicStep y * TINT_DEF_00024_indicator (Set.Ici 0) y) x)) =
        fun x => extAbs (ofRealFun TINT_CEX_00016_altHarmonicStep x) *
          TINT_DEF_00024_nnIndicator (Set.Ici 0) x := by
      ext x; unfold ofRealFun TINT_DEF_00024_indicator TINT_DEF_00024_nnIndicator; dsimp only
      split_ifs
      · rw [mul_one, mul_one]
      · rw [mul_zero, mul_zero, DominatedConvergence.extAbs_finite, abs_zero, ofReal_of_nonneg (le_refl 0)]; rfl
    rw [hEq] at hfin
    change TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ici 0) _ < posInf at hfin
    rw [habs_inf] at hfin
    exact lt_irrefl posInf hfin
  exact ⟨hs_bm, fun R hR => (hR_formula R hR).1, himproper, habs_inf, hpos_inf, hneg_inf, hnot_L1⟩

/-! ### `TINT-THM-00033` (§6.7.1, `choice-use: AC_omega`): TFC de Lebesgue para derivadas acotadas -/

/-- `TINT-THM-00033` (`choice-use: AC_omega`): Teorema Fundamental del Cálculo de Lebesgue para
derivadas acotadas sobre un intervalo compacto `[a, b]`. -/
theorem TINT_THM_00033_lebesgue_ftc_bounded_deriv {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (F F' : ℝ → ℝ)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (F' x) (Set.Icc a b) x)
    (hbd : ∀ x ∈ Set.Icc a b, |F' x| ≤ M) :
    TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR
      (fun x => F' x * TINT_DEF_00024_indicator (Set.Icc a b) x) ∧
    L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D
      (fun x => F' x * TINT_DEF_00024_indicator (Set.Icc a b) x) ∧
    l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) F' = F b - F a := by
  -- 1. Extensión continua `F_ext` a `[a, b + 1]`
  have hF_cont : ContinuousOn F (Set.Icc a b) := fun x hx => (hderiv x hx).continuousWithinAt
  let F_ext : ℝ → ℝ := fun x => if x ≤ b then F x else F b
  have hFext_cont : ContinuousOn F_ext (Set.Icc a (b + 1)) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases lt_trichotomy x b with hxb | hxb | hxb
    · have hc := Metric.continuousWithinAt_iff.mp (hF_cont x ⟨hx.1, le_of_lt hxb⟩) ε hε
      obtain ⟨δ, hδ, hδspec⟩ := hc
      refine ⟨min δ (b - x), lt_min hδ (sub_pos.mpr hxb), fun y hy hyd => ?_⟩
      have hyb : y ≤ b := by
        have h1 : |y - x| < b - x := lt_of_lt_of_le (by rwa [Real.dist_eq] at hyd) (min_le_right _ _)
        linarith [(abs_lt.mp h1).2]
      have hFx : F_ext x = F x := by dsimp [F_ext]; rw [if_pos (le_of_lt hxb)]
      have hFy : F_ext y = F y := by dsimp [F_ext]; rw [if_pos hyb]
      rw [hFx, hFy]
      exact hδspec ⟨hy.1, hyb⟩ (lt_of_lt_of_le hyd (min_le_left _ _))
    · rw [hxb]
      have hc := Metric.continuousWithinAt_iff.mp (hF_cont b ⟨le_of_lt hab, le_rfl⟩) ε hε
      obtain ⟨δ, hδ, hδspec⟩ := hc
      refine ⟨δ, hδ, fun y hy hyd => ?_⟩
      have hFb : F_ext b = F b := by dsimp [F_ext]; rw [if_pos le_rfl]
      rw [hFb]
      by_cases hyb : y ≤ b
      · have hFy : F_ext y = F y := by dsimp [F_ext]; rw [if_pos hyb]
        rw [hFy]; exact hδspec ⟨hy.1, hyb⟩ hyd
      · have hFy : F_ext y = F b := by dsimp [F_ext]; rw [if_neg hyb]
        rw [hFy, dist_self]; exact hε
    · refine ⟨x - b, sub_pos.mpr hxb, fun y _ hyd => ?_⟩
      have hygt : b < y := by
        have h1 : |y - x| < x - b := by rwa [Real.dist_eq] at hyd
        linarith [(abs_lt.mp h1).1]
      have hFx : F_ext x = F b := by dsimp [F_ext]; rw [if_neg (not_le.mpr hxb)]
      have hFy : F_ext y = F b := by dsimp [F_ext]; rw [if_neg (not_le.mpr hygt)]
      rw [hFx, hFy, dist_self]; exact hε
  -- 2. Cocientes incrementales continuos `g_k(x) := (k+1) * (F_ext(x + 1/(k+1)) - F_ext(x))`
  let g_k : ℕ → ℝ → ℝ := fun k x =>
    ((k : ℝ) + 1) * (F_ext (x + 1 / ((k : ℝ) + 1)) - F_ext x)
  have hgk_cont : ∀ k, ContinuousOn (g_k k) (Set.Icc a b) := by
    intro k
    have hshift_maps : Set.MapsTo (fun x : ℝ => x + 1 / ((k : ℝ) + 1)) (Set.Icc a b) (Set.Icc a (b + 1)) := by
      intro x hx
      have h1 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsub_maps : Set.Icc a b ⊆ Set.Icc a (b + 1) := Set.Icc_subset_Icc_right (by linarith)
    exact continuousOn_const.mul
      ((hFext_cont.comp (continuousOn_id.add continuousOn_const) hshift_maps).sub
        (hFext_cont.mono hsub_maps))
  -- Borel-medibilidad de `g_k · 1_{[a, b]}` (prolongando continuamente a todo `ℝ`)
  have hcont_on_Icc_borel : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc a b) →
      TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR
        (fun x => φ x * TINT_DEF_00024_indicator (Set.Icc a b) x) := by
    intro φ hφ
    let φ_ext : ℝ → ℝ := fun x => φ (max a (min b x))
    have hclamp : Continuous (fun x : ℝ => max a (min b x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_maps : ∀ x : ℝ, max a (min b x) ∈ Set.Icc a b := fun x =>
      ⟨le_max_left _ _, max_le (le_of_lt hab) (min_le_left _ _)⟩
    have hφ_ext_cont : Continuous φ_ext :=
      hφ.comp_continuous hclamp hclamp_maps
    have hφ_ext_bm : TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR φ_ext := by
      have hid_bm : TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR (fun x : ℝ => x) :=
        fun c => by
          have hEq : { x : ℝ | TINT_DEF_00015_ExtReal.finite c < .finite x } = Set.Ioi c := by
            ext x; simp
          rw [hEq]; exact fun _ hN => hN (Set.mem_setOf_eq.mpr isOpen_Ioi)
      exact (TINT_PRO_00029_comp_borel_measurable TINT_DEF_00019_borelSigmaR hid_bm).2 φ_ext hφ_ext_cont
    have hEq : (fun x => φ x * TINT_DEF_00024_indicator (Set.Icc a b) x) =
        fun x => φ_ext x * TINT_DEF_00024_indicator (Set.Icc a b) x := by
      ext x; unfold TINT_DEF_00024_indicator
      by_cases hx : x ∈ Set.Icc a b
      · rw [if_pos hx, mul_one, mul_one]
        dsimp only [φ_ext]; rw [min_eq_right hx.2, max_eq_right hx.1]
      · rw [if_neg hx, mul_zero, mul_zero]
    rw [hEq]
    exact realMeasurable_mul hφ_ext_bm (realMeasurable_indicator (Icc_mem_borelR a b))
  -- 3. Límite puntual de `g_k` en `[a, b)` = `F'`, y en `b` = `0`
  have hgk_lim_Ico : ∀ x ∈ Set.Ico a b, Tendsto (fun k => g_k k x) atTop (nhds (F' x)) := by
    intro x hx
    have hder := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv x ⟨hx.1, le_of_lt hx.2⟩)
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
    let t : ℕ → ℝ := fun k => x + 1 / ((k : ℝ) + 1)
    have ht_lim : Tendsto t atTop (nhds x) := by
      have h := tendsto_const_nhds (x := x).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [t] using h
    have ht_ev : ∀ᶠ k in atTop, t k ∈ Set.Icc a b \ {x} := by
      rw [eventually_atTop]
      refine ⟨k₀, fun k hk => ?_⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      exact ⟨⟨by linarith [hx.1], by linarith⟩, fun heq => by
        simp only [Set.mem_singleton_iff, t] at heq; linarith⟩
    have ht_w : Tendsto t atTop (nhdsWithin x (Set.Icc a b \ {x})) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_lim ht_ev
    have hcomp := hder.comp ht_w
    refine hcomp.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨k₀, fun k hk => ?_⟩
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hxb : x + 1 / ((k : ℝ) + 1) ≤ b := by linarith
    dsimp only [Function.comp_def, g_k, F_ext, t]
    rw [if_pos hxb, if_pos (le_of_lt hx.2), slope_def_field]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  -- Borel-medibilidad de `F' · 1_{[a, b]}`
  have hF'_Ico_bm : TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR
      (fun x => F' x * TINT_DEF_00024_indicator (Set.Ico a b) x) := by
    let seq : ℕ → ℝ → ℝ := fun k x => g_k k x * TINT_DEF_00024_indicator (Set.Ico a b) x
    have hseq_bm : ∀ k, TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR (seq k) := fun k => by
      have hEq : seq k = fun x => (g_k k x * TINT_DEF_00024_indicator (Set.Icc a b) x) *
          TINT_DEF_00024_indicator (Set.Ico a b) x := by
        ext x; unfold seq TINT_DEF_00024_indicator
        by_cases hx : x ∈ Set.Ico a b
        · rw [if_pos hx, if_pos (Set.Ico_subset_Icc_self hx)]; ring
        · rw [if_neg hx]; ring
      rw [hEq]
      exact realMeasurable_mul (hcont_on_Icc_borel (hgk_cont k))
        (realMeasurable_indicator (Ico_mem_borelR a b))
    refine realMeasurable_of_tendsto seq _ hseq_bm fun x => ?_
    by_cases hx : x ∈ Set.Ico a b
    · have h1 : ∀ k, seq k x = g_k k x := fun k => by
        dsimp only [seq, TINT_DEF_00024_indicator]; rw [if_pos hx, mul_one]
      have h2 : F' x * TINT_DEF_00024_indicator (Set.Ico a b) x = F' x := by
        dsimp only [TINT_DEF_00024_indicator]; rw [if_pos hx, mul_one]
      simp_rw [h1, h2]; exact hgk_lim_Ico x hx
    · have h1 : ∀ k, seq k x = 0 := fun k => by
        dsimp only [seq, TINT_DEF_00024_indicator]; rw [if_neg hx, mul_zero]
      have h2 : F' x * TINT_DEF_00024_indicator (Set.Ico a b) x = 0 := by
        dsimp only [TINT_DEF_00024_indicator]; rw [if_neg hx, mul_zero]
      simp_rw [h1, h2]; exact tendsto_const_nhds
  have hF'_Icc_bm : TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR
      (fun x => F' x * TINT_DEF_00024_indicator (Set.Icc a b) x) := by
    have hEq : (fun x => F' x * TINT_DEF_00024_indicator (Set.Icc a b) x) =
        fun x => F' x * TINT_DEF_00024_indicator (Set.Ico a b) x +
          F' b * TINT_DEF_00024_indicator ({b} : Set ℝ) x := by
      ext x; unfold TINT_DEF_00024_indicator
      by_cases hxb : x = b
      · rw [hxb]
        have h1 : b ∈ Set.Icc a b := ⟨le_of_lt hab, le_rfl⟩
        have h2 : b ∉ Set.Ico a b := fun h => lt_irrefl b h.2
        rw [if_pos h1, if_neg h2, if_pos (Set.mem_singleton b)]; ring
      · have hnot : x ∉ ({b} : Set ℝ) := hxb
        have hiff : x ∈ Set.Icc a b ↔ x ∈ Set.Ico a b :=
          ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hxb⟩, fun h => Set.Ico_subset_Icc_self h⟩
        rw [if_neg hnot]; by_cases hx : x ∈ Set.Ico a b
        · rw [if_pos (hiff.mpr hx), if_pos hx]; ring
        · rw [if_neg (fun h => hx (hiff.mp h)), if_neg hx]; ring
    rw [hEq]
    exact realMeasurable_add hF'_Ico_bm
      (realMeasurable_smul (realMeasurable_indicator (singleton_mem_borelR b)) (F' b))
  -- 4. Cota uniforme `|g_k(x)| ≤ M` en `[a, b]` por Lagrange (MVT)
  have hgk_bound : ∀ k, ∀ x ∈ Set.Icc a b, |g_k k x| ≤ M := by
    intro k x hx
    rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · rw [hxb]
      have h0 : g_k k b = 0 := by
        dsimp only [g_k, F_ext]
        rw [if_neg (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]), if_pos le_rfl, sub_self, mul_zero]
      rw [h0, abs_zero]; exact hM
    · let y : ℝ := min b (x + 1 / ((k : ℝ) + 1))
      have hxy : x < y := lt_min hxb (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      have hy_le : y ≤ b := min_le_left _ _
      have hy_sub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy_le
      have hcont_xy : ContinuousOn F (Set.Icc x y) := hF_cont.mono hy_sub
      have hder_xy : ∀ t ∈ Set.Ioo x y, HasDerivAt F (F' t) t := fun t ht =>
        (hderiv t (hy_sub (Set.Ioo_subset_Icc_self ht))).hasDerivAt
          (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Set.Ioo_subset_Icc_self.trans hy_sub))
      obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope F F' hxy hcont_xy hder_xy
      have hFext_y : F_ext (x + 1 / ((k : ℝ) + 1)) = F y := by
        dsimp only [F_ext, y]
        by_cases h1 : x + 1 / ((k : ℝ) + 1) ≤ b
        · rw [if_pos h1, min_eq_right h1]
        · rw [if_neg h1, min_eq_left (le_of_not_ge h1)]
      have hFext_x : F_ext x = F x := by dsimp only [F_ext]; rw [if_pos hx.2]
      have hdiff_eq : F y - F x = F' ξ * (y - x) := by
        have hne : y - x ≠ 0 := ne_of_gt (sub_pos.mpr hxy)
        exact (div_eq_iff hne).mp hξ_eq.symm
      have hgk_eq : g_k k x = F' ξ * (((k : ℝ) + 1) * (y - x)) := by
        dsimp only [g_k]; rw [hFext_y, hFext_x, hdiff_eq]; ring
      have hfac_nn : 0 ≤ ((k : ℝ) + 1) * (y - x) := mul_nonneg (by positivity) (le_of_lt (sub_pos.mpr hxy))
      have hfac_le : ((k : ℝ) + 1) * (y - x) ≤ 1 := by
        have hyx : y - x ≤ 1 / ((k : ℝ) + 1) := by linarith [min_le_right b (x + 1 / ((k : ℝ) + 1))]
        have hne : (k : ℝ) + 1 ≠ 0 := by positivity
        calc ((k : ℝ) + 1) * (y - x)
            ≤ ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hyx (by positivity)
          _ = 1 := by field_simp [hne]
      rw [hgk_eq, abs_mul, abs_of_nonneg hfac_nn]
      calc |F' ξ| * (((k : ℝ) + 1) * (y - x))
          ≤ M * 1 := mul_le_mul (hbd ξ (hy_sub (Set.Ioo_subset_Icc_self hξ_oo))) hfac_le hfac_nn hM
        _ = M := mul_one M
  -- 5. DCT para `g_k · 1_{[a, b]} → F' · 1_{[a, b]}` `λ₁`-c.t.p. (fuera de `{b}`)
  let gdom : ℝ → TINT_DEF_00015_NNExtReal := fun x =>
    ofReal M * TINT_DEF_00024_nnIndicator (Set.Icc a b) x
  have hIcc_m : Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets := (lebesgueMeasure1D_Icc (le_of_lt hab)).1
  have hgdom_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D gdom :=
    nnMeasurable_mul (extMeasurable_const _ _) (nnMeasurable_nnIndicator hIcc_m)
  have hgdom_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D gdom < posInf := by
    unfold gdom
    rw [nnIntegral_smul_indicator TINT_DEF_00022_lebesgueMeasure1D hM hIcc_m,
      (lebesgueMeasure1D_Icc (le_of_lt hab)).2]
    exact mul_lt_posInf (ofReal_lt_posInf M) (ofReal_lt_posInf (b - a))
  have hconv_ae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => Tendsto (fun k => g_k k x * TINT_DEF_00024_indicator (Set.Icc a b) x) atTop
        (nhds (F' x * TINT_DEF_00024_indicator (Set.Icc a b) x))) := by
    refine ⟨{b}, (lebesgueMeasure1D_singleton b).1, (lebesgueMeasure1D_singleton b).2, fun x hxb => ?_⟩
    by_cases hx : x ∈ Set.Icc a b
    · have h1 : ∀ k, g_k k x * TINT_DEF_00024_indicator (Set.Icc a b) x = g_k k x := fun k => by
        simp [TINT_DEF_00024_indicator, hx]
      have h2 : F' x * TINT_DEF_00024_indicator (Set.Icc a b) x = F' x := by
        simp [TINT_DEF_00024_indicator, hx]
      simp_rw [h1, h2]
      exact hgk_lim_Ico x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    · have h1 : ∀ k, g_k k x * TINT_DEF_00024_indicator (Set.Icc a b) x = 0 := fun k => by
        simp [TINT_DEF_00024_indicator, hx]
      have h2 : F' x * TINT_DEF_00024_indicator (Set.Icc a b) x = 0 := by
        simp [TINT_DEF_00024_indicator, hx]
      simp_rw [h1, h2]; exact tendsto_const_nhds
  have hdom_gk : ∀ k x, ofReal |g_k k x * TINT_DEF_00024_indicator (Set.Icc a b) x| ≤ gdom x := by
    intro k x
    by_cases hx : x ∈ Set.Icc a b
    · unfold gdom TINT_DEF_00024_indicator TINT_DEF_00024_nnIndicator
      rw [if_pos hx, if_pos hx, mul_one, mul_one, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hM]
      exact hgk_bound k x hx
    · unfold TINT_DEF_00024_indicator
      rw [if_neg hx, mul_zero, abs_zero, ofReal_of_nonneg (le_refl 0)]; exact zero_le _
  have hdct := TINT_THM_00031_dominated_convergence_real TINT_DEF_00022_lebesgueMeasure1D
    (fun k x => g_k k x * TINT_DEF_00024_indicator (Set.Icc a b) x)
    (fun x => F' x * TINT_DEF_00024_indicator (Set.Icc a b) x) gdom
    (fun k => borelMeasurableR_imp_lebesgueMeasurableR (hcont_on_Icc_borel (hgk_cont k)))
    (borelMeasurableR_imp_lebesgueMeasurableR hF'_Icc_bm) hgdom_m hgdom_int
    hconv_ae (fun k => ae_of_all _ (hdom_gk k))
  -- 6. Cálculo exacto de `∫_{[a, b]} g_k dλ₁ = ∫_a^b g_k(x) dx → F(b) - F(a)`
  have hgk_riemann_eq : ∀ k, l1IntegralR TINT_DEF_00022_lebesgueMeasure1D
      (fun x => g_k k x * TINT_DEF_00024_indicator (Set.Icc a b) x) =
      TINT_NOT_00002_integral hab (g_k k) := fun k => by
    rw [← l1IntegralOnR_eq_mul_indicator]
    exact (TINT_THM_00032_riemann_subset_lebesgue hab
      (TINT_THM_00008_continuous_integrable hab (hgk_cont k)).1).2.2
  have hgk_riemann_lim : Tendsto (fun k => TINT_NOT_00002_integral hab (g_k k)) atTop (nhds (F b - F a)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδspec⟩ := Metric.continuousWithinAt_iff.mp (hF_cont a ⟨le_rfl, le_of_lt hab⟩) (ε / 2) (by linarith)
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hab) hδ)
    refine ⟨k₀, fun k hk => ?_⟩
    set h : ℝ := 1 / ((k : ℝ) + 1)
    have hh_pos : 0 < h := by positivity
    have hh_le_k0 : h ≤ 1 / ((k₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hh_lt_ba : h < b - a := lt_of_le_of_lt hh_le_k0 (lt_of_lt_of_le hk₀ (min_le_left _ _))
    have hh_lt_δ : h < δ := lt_of_le_of_lt hh_le_k0 (lt_of_lt_of_le hk₀ (min_le_right _ _))
    have hh_le1 : h ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hah_lt_b : a + h < b := by linarith
    have hb_lt_bh : b < b + h := by linarith
    -- Cambio de variable `φ(t) = t + h` para `∫_a^b F_ext(x + h) dx = ∫_{a+h}^{b+h} F_ext(u) du`
    have hshift_int := TINT_THM_00012_change_of_variables
      (a := a + h) (b := b + h) (hab := by linarith) (hcd := hab)
      (φ := fun t => t + h) (g := fun _ => (1 : ℝ)) (f := F_ext)
      (continuousOn_id.add continuousOn_const)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (TINT_THM_00008_continuous_integrable hab continuousOn_const).1
      (fun t _ => by
        have h1 : HasDerivAt (fun x : ℝ => x + h) (1 + 0) t :=
          (hasDerivAt_id t).add (hasDerivAt_const t h)
        simpa using h1)
      (hFext_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))
    have hshift_val : TINT_NOT_00002_integral hab (fun x => F_ext (x + h)) =
        TINT_NOT_00002_integral (show a + h < b + h by linarith) F_ext := by
      have h1 := hshift_int.2
      simp only [mul_one] at h1
      rw [h1, TINT_CNV_00001_of_lt F_ext (show a + h < b + h by linarith)]
    have hFext_ab : F_ext ∈ TINT_NOT_00002_RiemannSet hab :=
      (TINT_THM_00008_continuous_integrable hab (hFext_cont.mono (Set.Icc_subset_Icc_right (by linarith)))).1
    have hFext_shift : (fun x => F_ext (x + h)) ∈ TINT_NOT_00002_RiemannSet hab := by
      have h1 := hshift_int.1; simpa only [mul_one] using h1
    -- Linealidad: `∫_a^b g_k = (1/h) * (∫_a^b F_ext(x+h) - ∫_a^b F_ext(x))`
    have hgk_lin : TINT_NOT_00002_integral hab (g_k k) =
        ((k : ℝ) + 1) * (TINT_NOT_00002_integral hab (fun x => F_ext (x + h)) -
          TINT_NOT_00002_integral hab F_ext) := by
      have hneg := TINT_PRO_00010_smul hFext_ab (-1)
      have hdiff := TINT_PRO_00010_add hFext_shift hneg.1
      have hsmul := TINT_PRO_00010_smul hdiff.1 ((k : ℝ) + 1)
      have hEq : (fun x => ((k : ℝ) + 1) * (F_ext (x + h) + (-1) * F_ext x)) = g_k k :=
        funext fun x => by dsimp only [g_k, h]; ring
      rw [← hEq, hsmul.2, hdiff.2, hneg.2]; ring
    -- Descomposición por aditividad de intervalos
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hFext_cont
    have hFext_bd : ∀ x ∈ Set.Icc a (b + 1), -C ≤ F_ext x ∧ F_ext x ≤ C := fun x hx =>
      abs_le.mp (by simpa [Real.norm_eq_abs] using hC x hx)
    have hadd1 := TINT_PRO_00011_interval_additivity hah_lt_b hb_lt_bh (f := F_ext)
      (fun x hx => hFext_bd x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hFext_ah_bh : F_ext ∈ TINT_NOT_00002_RiemannSet (show a + h < b + h by linarith) :=
      (TINT_THM_00008_continuous_integrable _ (hFext_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))).1
    have hsplit1 := hadd1.2 hFext_ah_bh
    have hadd2 := TINT_PRO_00011_interval_additivity (show a < a + h by linarith) hah_lt_b (f := F_ext)
      (fun x hx => hFext_bd x ⟨hx.1, by linarith [hx.2]⟩)
    have hsplit2 := hadd2.2 hFext_ab
    -- `∫_b^{b+h} F_ext = h * F(b)`
    have hconst_bh : TINT_NOT_00002_integral hb_lt_bh F_ext = h * F b := by
      have hc := (TINT_THM_00008_continuous_integrable hb_lt_bh (continuousOn_const (c := F b))).1
      have hmod := TINT_PRO_00010_finite_mod hc ({b} : Finset ℝ) (h := F_ext) (fun x hx hne => by
        have hgt : b < x := lt_of_le_of_ne hx.1 (Ne.symm (Finset.notMem_singleton.mp hne))
        dsimp only [F_ext]; rw [if_neg (not_le.mpr hgt)])
      have hbnd := TINT_PRO_00010_bounds hc (m := F b) (M := F b) (fun _ _ => ⟨le_rfl, le_rfl⟩)
      have hc_val : TINT_NOT_00002_integral hb_lt_bh (fun _ => F b) = F b * (b + h - b) :=
        le_antisymm hbnd.2 hbnd.1
      rw [hmod.2, hc_val]; ring
    -- `∫_a^{a+h} F_ext = ∫_a^{a+h} F` y estimación `|(1/h) ∫_a^{a+h} F - F(a)| ≤ ε/2`
    have hFa_ah_int : F ∈ TINT_NOT_00002_RiemannSet (show a < a + h by linarith) :=
      (TINT_THM_00008_continuous_integrable _ (hF_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hah_lt_b)))).1
    have hFext_eq_Fa : TINT_NOT_00002_integral (show a < a + h by linarith) F_ext =
        TINT_NOT_00002_integral (show a < a + h by linarith) F := by
      have hmod := TINT_PRO_00010_finite_mod hFa_ah_int (∅ : Finset ℝ) (h := F_ext) (fun x hx _ => by
        dsimp only [F_ext]; rw [if_pos (le_trans hx.2 (le_of_lt hah_lt_b))])
      exact hmod.2
    have hFa_bounds : ∀ x ∈ Set.Icc a (a + h), F a - ε / 2 ≤ F x ∧ F x ≤ F a + ε / 2 := by
      intro x hx
      have hx_ab : x ∈ Set.Icc a b := ⟨hx.1, le_trans hx.2 (le_of_lt hah_lt_b)⟩
      have hdist : dist x a < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
      have hd := hδspec hx_ab hdist
      rw [Real.dist_eq, abs_lt] at hd
      exact ⟨by linarith, by linarith⟩
    have hFa_est := TINT_PRO_00010_bounds hFa_ah_int hFa_bounds
    have hval_exact : TINT_NOT_00002_integral hab (g_k k) =
        F b - ((k : ℝ) + 1) * TINT_NOT_00002_integral (show a < a + h by linarith) F := by
      rw [hgk_lin, hshift_val, hsplit1, hsplit2, hconst_bh, hFext_eq_Fa]
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkh : ((k : ℝ) + 1) * h = 1 := by dsimp only [h]; field_simp [hne]
      calc ((k : ℝ) + 1) * (TINT_NOT_00002_integral hah_lt_b F_ext + h * F b -
              (TINT_NOT_00002_integral (show a < a + h by linarith) F + TINT_NOT_00002_integral hah_lt_b F_ext))
          = ((k : ℝ) + 1) * h * F b - ((k : ℝ) + 1) * TINT_NOT_00002_integral (show a < a + h by linarith) F := by ring
        _ = F b - ((k : ℝ) + 1) * TINT_NOT_00002_integral (show a < a + h by linarith) F := by rw [hkh, one_mul]
    rw [Real.dist_eq, hval_exact]
    have hkh : ((k : ℝ) + 1) * h = 1 := by
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [h]; field_simp [hne]
    have hlow_est : F a - ε / 2 ≤ ((k : ℝ) + 1) * TINT_NOT_00002_integral (show a < a + h by linarith) F := by
      have h1 := mul_le_mul_of_nonneg_left hFa_est.1 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      have h2 : ((k : ℝ) + 1) * ((F a - ε / 2) * (a + h - a)) = F a - ε / 2 := by
        calc ((k : ℝ) + 1) * ((F a - ε / 2) * (a + h - a))
            = (F a - ε / 2) * (((k : ℝ) + 1) * h) := by ring
          _ = F a - ε / 2 := by rw [hkh, mul_one]
      linarith
    have hup_est : ((k : ℝ) + 1) * TINT_NOT_00002_integral (show a < a + h by linarith) F ≤ F a + ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hFa_est.2 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      have h2 : ((k : ℝ) + 1) * ((F a + ε / 2) * (a + h - a)) = F a + ε / 2 := by
        calc ((k : ℝ) + 1) * ((F a + ε / 2) * (a + h - a))
            = (F a + ε / 2) * (((k : ℝ) + 1) * h) := by ring
          _ = F a + ε / 2 := by rw [hkh, mul_one]
      linarith
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  refine ⟨hF'_Icc_bm, hdct.2.1, ?_⟩
  rw [l1IntegralOnR_eq_mul_indicator]
  have ht1 := hdct.2.2.2
  simp_rw [hgk_riemann_eq] at ht1
  exact tendsto_nhds_unique ht1 hgk_riemann_lim

/-! ### `TINT-COR-00009` (§6.7.2, `choice-use: AC_omega`): Rescate integral de Volterra (1881) -/

/-- `TINT-COR-00009` (`choice-use: AC_omega`): La derivada `V'` de la función de Volterra (1881)
no es Riemann-integrable en `[0, 1]`, pero es Borel-medible, pertenece a `ℒ¹([0, 1], λ₁)` y
satisface `∫_{[0, 1]} V' dλ₁ = V(1) - V(0) = 0`. -/
theorem TINT_COR_00009_volterra_rescue :
    TINT_DEF_00014_volterraDeriv ∉ TINT_NOT_00002_RiemannSet zero_lt_one ∧
    TINT_DEF_00023_RealMeasurable TINT_DEF_00019_borelSigmaR
      (fun x => TINT_DEF_00014_volterraDeriv x * TINT_DEF_00024_indicator (Set.Icc 0 1) x) ∧
    L1IntegrableR TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_DEF_00014_volterraDeriv x * TINT_DEF_00024_indicator (Set.Icc 0 1) x) ∧
    l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) TINT_DEF_00014_volterraDeriv =
      TINT_DEF_00014_volterra 1 - TINT_DEF_00014_volterra 0 ∧
    TINT_DEF_00014_volterra 1 - TINT_DEF_00014_volterra 0 = 0 := by
  have hV := TINT_THM_00021_volterra
  have hftc := TINT_THM_00033_lebesgue_ftc_bounded_deriv zero_lt_one (by norm_num : (0 : ℝ) ≤ 3)
    TINT_DEF_00014_volterra TINT_DEF_00014_volterraDeriv hV.1 hV.2.2.2.1
  have h0K : (0 : ℝ) ∈ TINT_EXA_00004_svcSet := TINT_PRO_00019_structure.2.2.2.2.1
  have h1K : (1 : ℝ) ∈ TINT_EXA_00004_svcSet := TINT_PRO_00019_structure.2.2.2.2.2.1
  have hV_zero_on_K : ∀ x ∈ TINT_EXA_00004_svcSet, TINT_DEF_00014_volterra x = 0 := by
    intro x hx
    classical
    have hnot : ¬ ∃ p : Σ m : ℕ, Fin (2 ^ m), x ∈ TINT_EXA_00004_svcGap p.1 p.2 := by
      rintro ⟨⟨n, j⟩, hgap⟩
      have hc : x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet := by
        rw [svc_compl_eq_iUnion_gaps]
        exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, hgap⟩⟩
      exact hc.2 hx
    unfold TINT_DEF_00014_volterra
    rw [dif_neg hnot]
  have hV0 : TINT_DEF_00014_volterra 0 = 0 := hV_zero_on_K 0 h0K
  have hV1 : TINT_DEF_00014_volterra 1 = 0 := hV_zero_on_K 1 h1K
  exact ⟨hV.2.2.2.2.2.2.2, hftc.1, hftc.2.1, hftc.2.2, by rw [hV1, hV0, sub_zero]⟩

end TratadoIntegracion.Chapter6.RiemannComparisonVolterra
