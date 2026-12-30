/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TratadoIntegracion.Chapter3.RiemannStieltjes
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter11.SignedMeasuresHahn
import TratadoIntegracion.Chapter11.JordanBanachComplex
import TratadoIntegracion.Chapter16.LCHTopologyUrysohn
import TratadoIntegracion.Chapter16.RadonMeasures
import TratadoIntegracion.Chapter16.RieszMarkovKakutani

/-!
# Capítulo 16 (§16.6): El espacio `C_0(X)`, su dual `C_0(X)^* ≅ M_r(X)` y F. Riesz (1909)

Formalización 1-a-1 de la sección §16.6 del *Tratado de integración* (`TINT-C16 v1.0.0`,
checkpoint `TINT-LEAN-0017`, Fase 2/2):

- `TINT-DEF-00062` (`none`): espacio `C_0(X)` de funciones continuas que se anulan en el infinito,
  norma uniforme `‖·‖_∞` y cono positivo `C_0(X)^+`.
- `TINT-PRO-00074` (`none`): estructura de espacio de Banach reticular de `(C_0(X), ‖·‖_∞)` y
  densidad explícita de `C_c(X)` sin elección mediante `g_ε = (f - ε)^+ - ((-f) - ε)^+`.
- `TINT-PRO-00075` (`none`): descomposición de Jordan de funcionales en `C_0(X)^*` (`Λ = Λ^+ - Λ^-`,
  `‖Λ‖ = ‖Λ^+‖ + ‖Λ^-‖` y minimalidad).
- `TINT-THM-00089` (`DC`): completitud de Banach de `M_r(X)`, caracterización `ν ∈ M_r(X) ↔ ν^+, ν^-`
  de Radon finitas, e isomorfismo isométrico `Φ : M_r(X) ≅ C_0(X)^*` emparejando ambas
  descomposiciones de Jordan.
- `TINT-COR-00027` (`DC`): teorema clásico de F. Riesz (1909) sobre `C([a, b])^* ≅ M_r([a, b]) =
  M([a, b], ℬ([a, b])) ≅ NBV([a, b])` con la integral de Riemann–Stieltjes del Capítulo 3.

Todo el módulo permanece libre de elección plena (sin importar módulos que usen elección no numerable
plena) y reutiliza exclusivamente la infraestructura propia de `Chapter3..Chapter16`.
-/

namespace TratadoIntegracion.Chapter16.C0DualityRiesz1909

open Filter Topology
open TratadoIntegracion.Chapter1.BarrowDirichlet
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter3.RiemannStieltjes
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter11.SignedMeasuresHahn
open TratadoIntegracion.Chapter11.JordanBanachComplex
open TratadoIntegracion.Chapter16.LCHTopologyUrysohn
open TratadoIntegracion.Chapter16.RadonMeasures
open TratadoIntegracion.Chapter16.RieszMarkovKakutani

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

private lemma sum_partition_sub {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (g : ℝ → ℝ) :
    (∑ k : Fin P.n, (g (P.rightPt k) - g (P.leftPt k))) = g b - g a := by
  let h : ℕ → ℝ := fun m => if hm : m < P.n + 1 then g (P.pts ⟨m, hm⟩) else g b
  have hsum : (∑ k : Fin P.n, (g (P.rightPt k) - g (P.leftPt k))) =
      ∑ m ∈ Finset.Ico 0 P.n, (h (m + 1) - h m) := by
    refine Finset.sum_nbij (fun k : Fin P.n => k.val) ?_ ?_ ?_ ?_
    · intro k _; rw [Finset.mem_Ico]; exact ⟨Nat.zero_le _, k.isLt⟩
    · intro k₁ _ k₂ _ heq; exact Fin.ext heq
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro k _
      dsimp only [TINT_DEF_00003_Partition.rightPt, TINT_DEF_00003_Partition.leftPt, h]
      rw [dif_pos (by omega : k.val + 1 < P.n + 1), dif_pos (by omega : k.val < P.n + 1)]
      rfl
  have htele : ∀ q : ℕ, ∑ m ∈ Finset.Ico 0 q, (h (m + 1) - h m) = h q - h 0 := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Finset.sum_Ico_succ_top (Nat.zero_le q), ih]; ring
  rw [hsum, htele P.n]
  dsimp only [h]
  rw [dif_pos (Nat.lt_succ_self P.n), dif_pos (Nat.succ_pos P.n)]
  have hlast : (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n := rfl
  have hzero : (⟨0, Nat.succ_pos P.n⟩ : Fin (P.n + 1)) = 0 := rfl
  rw [hlast, hzero, P.pts_last, P.pts_zero]

private lemma fval_sdiff_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) {E F : Set X}
    (hE : E ∈ M.sets) (hF : F ∈ M.sets) (hEF : E ⊆ F) :
    fval ν (F \ E) = fval ν F - fval ν E := by
  obtain ⟨rE, hEqE, hEqDiff⟩ :=
    (TINT_PRO_00053_fin_additivity_and_finite_heredity ν.toSigned).2.1 hE hF hEF (fval ν F) (fval_spec ν F)
  have h1 : fval ν E = rE := TINT_DEF_00015_ExtReal.finite.inj ((fval_spec ν E).symm.trans hEqE)
  have h2 : fval ν (F \ E) = fval ν F - rE :=
    TINT_DEF_00015_ExtReal.finite.inj ((fval_spec ν (F \ E)).symm.trans hEqDiff)
  linarith

/-! ### `TINT-DEF-00062` (§16.6.1, `none`): Espacio `C_0(X)` y norma uniforme `‖·‖_∞` -/

/-- `TINT-DEF-00062` (Parte 1): Predicado `f ∈ C_0(X)` (continua que se anula en el infinito). -/
def TINT_DEF_00062_IsC0 {X : Type*} (T : TINT_DEF_00060_TopSpace X) (f : X → ℝ) : Prop :=
  TINT_DEF_00060_IsContinuousReal T f ∧
  ∀ ε : ℝ, 0 < ε → TINT_DEF_00060_IsCompact T { x : X | ε ≤ |f x| }

/-- `TINT-DEF-00062` (Parte 2): Espacio `C_0(X)` como tipo empaquetado. -/
structure TINT_DEF_00062_C0Space {X : Type*} (T : TINT_DEF_00060_TopSpace X) where
  toFun : X → ℝ
  isC0 : TINT_DEF_00062_IsC0 T toFun

lemma c0Space_ext {X : Type*} {T : TINT_DEF_00060_TopSpace X}
    {f g : TINT_DEF_00062_C0Space T} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact funext h

/-- `TINT-DEF-00062` (Parte 3): Norma uniforme `‖f‖_∞ := sup_{x ∈ X} |f(x)|` (`0` si `X = ∅`). -/
noncomputable def TINT_DEF_00062_supNorm {X : Type*} (f : X → ℝ) : ℝ :=
  sSup (Set.range fun x : X => |f x|)

/-- `TINT-DEF-00062` (Parte 4): Cono positivo `C_0(X)^+`. -/
def TINT_DEF_00062_IsC0Pos {X : Type*} (T : TINT_DEF_00060_TopSpace X) (f : X → ℝ) : Prop :=
  TINT_DEF_00062_IsC0 T f ∧ ∀ x : X, 0 ≤ f x

/-! ### Auxiliares básicos sobre `C_0(X)` y `supNorm` (`none`) -/

private lemma isClosed_abs_ge {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsContinuousReal T f) (ε : ℝ) :
    TINT_DEF_00060_IsClosed T { x : X | ε ≤ |f x| } := by
  unfold TINT_DEF_00060_IsClosed
  have hEq : ({ x : X | ε ≤ |f x| })ᶜ = (fun x => |f x|) ⁻¹' { z : ℝ | z < ε } := by
    ext x; simp [not_le]
  rw [hEq]
  exact isContinuousReal_abs T hf _ (isRealOpen_Iio ε)

private lemma c0_bddAbove {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) :
    BddAbove (Set.range fun x : X => |f x|) := by
  have hK1 : TINT_DEF_00060_IsCompact T { x : X | (1 : ℝ) ≤ |f x| } := hf.2 1 zero_lt_one
  by_cases hne : ({ x : X | (1 : ℝ) ≤ |f x| }).Nonempty
  · obtain ⟨_, ⟨xm, _, hxm⟩⟩ :=
      (TINT_PRO_00070_compact_closed_and_extrema T).2.2 hK1 hne (isContinuousReal_abs T hf.1)
    refine ⟨max 1 |f xm|, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : (1 : ℝ) ≤ |f x|
    · exact le_trans (hxm x hx) (le_max_right _ _)
    · exact le_trans (le_of_not_ge hx) (le_max_left _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_contra hgt; push Not at hgt
    have : x ∈ ({ y : X | (1 : ℝ) ≤ |f y| }) := le_of_lt hgt
    rw [hne] at this; exact this

private lemma supNorm_nonneg {X : Type*} (f : X → ℝ) : 0 ≤ TINT_DEF_00062_supNorm f := by
  unfold TINT_DEF_00062_supNorm
  exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg (f x))

private lemma abs_le_supNorm {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (x : X) :
    |f x| ≤ TINT_DEF_00062_supNorm f :=
  le_csSup (c0_bddAbove T hf) ⟨x, rfl⟩

private lemma supNorm_le_of_forall {X : Type*} {f : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : X, |f x| ≤ M) : TINT_DEF_00062_supNorm f ≤ M := by
  unfold TINT_DEF_00062_supNorm
  exact Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact h x) hM

private lemma supNorm_zero {X : Type*} : TINT_DEF_00062_supNorm (fun _ : X => (0 : ℝ)) = 0 :=
  le_antisymm (supNorm_le_of_forall le_rfl (fun _ => by simp)) (supNorm_nonneg _)

private lemma supNorm_smul {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (a : ℝ) :
    TINT_DEF_00062_supNorm (fun x => a * f x) = |a| * TINT_DEF_00062_supNorm f := by
  refine le_antisymm ?_ ?_
  · refine supNorm_le_of_forall (mul_nonneg (abs_nonneg a) (supNorm_nonneg f)) fun x => ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_supNorm T hf x) (abs_nonneg a)
  · by_cases ha : a = 0
    · simp [ha, supNorm_nonneg]
    · have ha_pos : 0 < |a| := abs_pos.mpr ha
      rw [← le_div_iff₀' ha_pos]
      refine supNorm_le_of_forall (div_nonneg (supNorm_nonneg _) (le_of_lt ha_pos)) fun x => ?_
      rw [le_div_iff₀' ha_pos, ← abs_mul]
      refine le_csSup ?_ ⟨x, rfl⟩
      obtain ⟨B, hB⟩ := c0_bddAbove T hf
      refine ⟨|a| * B, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB ⟨y, rfl⟩) (abs_nonneg a)

private lemma supNorm_add_le {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (hg : TINT_DEF_00062_IsC0 T g) :
    TINT_DEF_00062_supNorm (fun x => f x + g x) ≤
      TINT_DEF_00062_supNorm f + TINT_DEF_00062_supNorm g :=
  supNorm_le_of_forall (add_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun x =>
    (abs_add_le (f x) (g x)).trans (add_le_add (abs_le_supNorm T hf x) (abs_le_supNorm T hg x))

private lemma supNorm_mono_abs {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hg : TINT_DEF_00062_IsC0 T g) (hle : ∀ x, |f x| ≤ |g x|) :
    TINT_DEF_00062_supNorm f ≤ TINT_DEF_00062_supNorm g :=
  supNorm_le_of_forall (supNorm_nonneg g) fun x => (hle x).trans (abs_le_supNorm T hg x)

private lemma c0_zero {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00062_IsC0 T (fun _ => 0) := by
  refine ⟨isContinuousReal_const T 0, fun ε hε => ?_⟩
  have hEq : { _x : X | ε ≤ |(0 : ℝ)| } = ∅ := by ext _; simp; linarith
  rw [hEq]; exact isCompact_empty T

private lemma c0_linear {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (hg : TINT_DEF_00062_IsC0 T g) (α β : ℝ) :
    TINT_DEF_00062_IsC0 T (fun x => α * f x + β * g x) := by
  have hcont := isContinuousReal_add T (isContinuousReal_smul T hf.1 α) (isContinuousReal_smul T hg.1 β)
  refine ⟨hcont, fun ε hε => ?_⟩
  by_cases hC0 : |α| + |β| = 0
  · have hα : α = 0 := abs_eq_zero.mp (by linarith [abs_nonneg α, abs_nonneg β])
    have hβ : β = 0 := abs_eq_zero.mp (by linarith [abs_nonneg α, abs_nonneg β])
    have hEq : { x : X | ε ≤ |α * f x + β * g x| } = ∅ := by ext x; simp [hα, hβ]; linarith
    rw [hEq]; exact isCompact_empty T
  · have hCpos : 0 < |α| + |β| := lt_of_le_of_ne (add_nonneg (abs_nonneg α) (abs_nonneg β)) (Ne.symm hC0)
    let C := |α| + |β|
    have hsub : { x : X | ε ≤ |α * f x + β * g x| } ⊆
        { x : X | ε / (2 * C) ≤ |f x| } ∪ { x : X | ε / (2 * C) ≤ |g x| } := by
      intro x hx
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : |f x| < ε / (2 * C) := not_le.mp hnot.1
      have h2 : |g x| < ε / (2 * C) := not_le.mp hnot.2
      have htri : |α * f x + β * g x| ≤ |α| * |f x| + |β| * |g x| := by
        simpa [abs_mul] using abs_add_le (α * f x) (β * g x)
      have hlt : |α| * |f x| + |β| * |g x| ≤ C * (ε / (2 * C)) := by
        have hA : |α| * |f x| ≤ |α| * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (le_of_lt h1) (abs_nonneg α)
        have hB : |β| * |g x| ≤ |β| * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg β)
        dsimp only [C]; linarith
      have hEqC : C * (ε / (2 * C)) = ε / 2 := by
        have hCne : C ≠ 0 := ne_of_gt hCpos
        field_simp [hCne]
      linarith [show ε ≤ |α * f x + β * g x| from hx]
    have hKc := isCompact_union T (hf.2 (ε / (2 * C)) (by positivity)) (hg.2 (ε / (2 * C)) (by positivity))
    exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hKc (isClosed_abs_ge T hcont ε) hsub

private lemma c0_add {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (hg : TINT_DEF_00062_IsC0 T g) :
    TINT_DEF_00062_IsC0 T (fun x => f x + g x) := by
  simpa using c0_linear T hf hg 1 1

private lemma c0_sub {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (hg : TINT_DEF_00062_IsC0 T g) :
    TINT_DEF_00062_IsC0 T (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using c0_linear T hf hg 1 (-1)

private lemma c0_smul {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (α : ℝ) :
    TINT_DEF_00062_IsC0 T (fun x => α * f x) := by
  simpa using c0_linear T hf (c0_zero T) α 0

private lemma c0_neg {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) :
    TINT_DEF_00062_IsC0 T (fun x => -f x) := by
  simpa using c0_smul T hf (-1)

private lemma c0_abs {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) :
    TINT_DEF_00062_IsC0 T (fun x => |f x|) := by
  refine ⟨isContinuousReal_abs T hf.1, fun ε hε => ?_⟩
  have hEq : { x : X | ε ≤ |(|f x|)| } = { x : X | ε ≤ |f x| } := by ext x; simp [abs_abs]
  rw [hEq]; exact hf.2 ε hε

private lemma c0_posPart {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) :
    TINT_DEF_00062_IsC0 T (fun x => max (f x) 0) := by
  have hEq : (fun x => max (f x) 0) = fun x => (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * |f x| := by
    funext x; rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  rw [hEq]; exact c0_linear T hf (c0_abs T hf) (1 / 2) (1 / 2)

private lemma c0_negPart {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) :
    TINT_DEF_00062_IsC0 T (fun x => max (-f x) 0) :=
  c0_posPart T (c0_neg T hf)

private lemma c0_max {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (hg : TINT_DEF_00062_IsC0 T g) :
    TINT_DEF_00062_IsC0 T (fun x => max (f x) (g x)) := by
  have hEq : (fun x => max (f x) (g x)) = fun x => f x + max (g x - f x) 0 := by
    funext x; rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  rw [hEq]; exact c0_add T hf (c0_posPart T (c0_sub T hg hf))

private lemma c0_min {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f g : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (hg : TINT_DEF_00062_IsC0 T g) :
    TINT_DEF_00062_IsC0 T (fun x => min (f x) (g x)) := by
  have hEq : (fun x => min (f x) (g x)) = fun x => -max (-f x) (-g x) := by
    funext x
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  rw [hEq]; exact c0_neg T (c0_max T (c0_neg T hf) (c0_neg T hg))

private lemma cc_subset_c0 {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) :
    TINT_DEF_00062_IsC0 T f := by
  refine ⟨hf.1, fun ε hε => ?_⟩
  have hsub : { x : X | ε ≤ |f x| } ⊆ TINT_DEF_00060_supp T f := fun x hx => by
    refine subset_closure T _ ?_
    intro h0
    have hxR : ε ≤ |f x| := hx
    rw [h0, abs_zero] at hxR; linarith
  exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hf.2 (isClosed_abs_ge T hf.1 ε) hsub

/-! ### `TINT-PRO-00074` (§16.6.2, `none`): Espacio de Banach reticular `C_0(X)` y densidad explícita de `C_c(X)` -/

/-- `TINT-PRO-00074`: Estructura de espacio normado real sobre `(C_0(X), ‖·‖_∞)`. -/
noncomputable def TINT_PRO_00074_c0_normedSpace {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00035_RealNormedSpace (TINT_DEF_00062_C0Space T) where
  zero := ⟨fun _ => 0, c0_zero T⟩
  add f g := ⟨fun x => f.toFun x + g.toFun x, c0_add T f.isC0 g.isC0⟩
  neg f := ⟨fun x => -f.toFun x, c0_neg T f.isC0⟩
  smul a f := ⟨fun x => a * f.toFun x, c0_smul T f.isC0 a⟩
  add_assoc _ _ _ := c0Space_ext fun _ => add_assoc _ _ _
  add_comm _ _ := c0Space_ext fun _ => add_comm _ _
  zero_add _ := c0Space_ext fun _ => zero_add _
  neg_add_cancel _ := c0Space_ext fun _ => neg_add_cancel _
  one_smul _ := c0Space_ext fun _ => one_mul _
  mul_smul _ _ _ := c0Space_ext fun _ => mul_assoc _ _ _
  smul_add _ _ _ := c0Space_ext fun _ => mul_add _ _ _
  add_smul _ _ _ := c0Space_ext fun _ => add_mul _ _ _
  norm f := TINT_DEF_00062_supNorm f.toFun
  norm_nonneg f := supNorm_nonneg f.toFun
  norm_eq_zero_iff f := by
    constructor
    · intro h0
      refine c0Space_ext fun x => ?_
      have hle : |f.toFun x| ≤ 0 := h0 ▸ abs_le_supNorm T f.isC0 x
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    · rintro rfl; exact supNorm_zero
  norm_smul a f := supNorm_smul T f.isC0 a
  norm_add_le f g := supNorm_add_le T f.isC0 g.isC0

/-- `TINT-PRO-00074` (`none`, §16.6.2): Acotación y retículo vectorial de `C_0(X)`, completitud de
Banach de `(C_0(X), ‖·‖_∞)` y densidad explícita de `C_c(X)` sin elección mediante
`g_ε := (f - ε)^+ - ((-f) - ε)^+`. -/
theorem TINT_PRO_00074_c0_banach_lattice_and_cc_dense {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hT : TINT_DEF_00060_IsHausdorff T) :
    -- (1) Acotación y retículo vectorial
    (∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f →
      BddAbove (Set.range fun x : X => |f x|) ∧
      TINT_DEF_00062_IsC0 T (fun x => |f x|) ∧
      TINT_DEF_00062_IsC0 T (fun x => max (f x) 0) ∧
      TINT_DEF_00062_IsC0 T (fun x => max (-f x) 0)) ∧
    (∀ f g : X → ℝ, TINT_DEF_00062_IsC0 T f → TINT_DEF_00062_IsC0 T g →
      (∀ α β : ℝ, TINT_DEF_00062_IsC0 T (fun x => α * f x + β * g x)) ∧
      TINT_DEF_00062_IsC0 T (fun x => max (f x) (g x)) ∧
      TINT_DEF_00062_IsC0 T (fun x => min (f x) (g x))) ∧
    -- (2) Completitud de Banach
    TINT_DEF_00035_IsBanachSpace (TINT_PRO_00074_c0_normedSpace T) ∧
    -- (3) Inclusión `C_c(X) ⊆ C_0(X)` y aproximación explícita sin elección
    (∀ f : X → ℝ, TINT_DEF_00060_IsCc T f → TINT_DEF_00062_IsC0 T f) ∧
    (∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → ∀ ε : ℝ, 0 < ε →
      let gε : X → ℝ := fun x => max (f x - ε) 0 - max (-f x - ε) 0
      TINT_DEF_00060_IsCc T gε ∧
      TINT_DEF_00062_supNorm (fun x => f x - gε x) ≤ ε ∧
      (∀ x, |gε x| ≤ |f x|) ∧
      ((∀ x, 0 ≤ f x) → ∀ x, 0 ≤ gε x ∧ gε x ≤ f x)) ∧
    TINT_DEF_00035_IsDenseSet (TINT_PRO_00074_c0_normedSpace T)
      { f : TINT_DEF_00062_C0Space T | TINT_DEF_00060_IsCc T f.toFun } := by
  have h1a : ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f →
      BddAbove (Set.range fun x : X => |f x|) ∧
      TINT_DEF_00062_IsC0 T (fun x => |f x|) ∧
      TINT_DEF_00062_IsC0 T (fun x => max (f x) 0) ∧
      TINT_DEF_00062_IsC0 T (fun x => max (-f x) 0) :=
    fun f hf => ⟨c0_bddAbove T hf, c0_abs T hf, c0_posPart T hf, c0_negPart T hf⟩
  have h1b : ∀ f g : X → ℝ, TINT_DEF_00062_IsC0 T f → TINT_DEF_00062_IsC0 T g →
      (∀ α β : ℝ, TINT_DEF_00062_IsC0 T (fun x => α * f x + β * g x)) ∧
      TINT_DEF_00062_IsC0 T (fun x => max (f x) (g x)) ∧
      TINT_DEF_00062_IsC0 T (fun x => min (f x) (g x)) :=
    fun f g hf hg => ⟨fun α β => c0_linear T hf hg α β, c0_max T hf hg, c0_min T hf hg⟩
  -- (2) Completitud de Banach
  have hbanach : TINT_DEF_00035_IsBanachSpace (TINT_PRO_00074_c0_normedSpace T) := by
    intro u hcauchy
    have hpt_cauchy : ∀ x : X, CauchySeq (fun n => (u n).toFun x) := fun x => by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun k hk m hm => ?_⟩
      rw [Real.dist_eq]
      have hle := abs_le_supNorm T (c0_add T (u k).isC0 (c0_neg T (u m).isC0)) x
      change |(u k).toFun x + -(u m).toFun x| ≤ _ at hle
      rw [← sub_eq_add_neg] at hle
      exact lt_of_le_of_lt hle (hN k hk m hm)
    let f : X → ℝ := fun x => limUnder atTop (fun n => (u n).toFun x)
    have hf_lim : ∀ x : X, Tendsto (fun n => (u n).toFun x) atTop (nhds (f x)) := fun x => by
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hpt_cauchy x)
      have hEq : f x = L := hL.limUnder_eq
      rwa [hEq]
    have hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, |(u n).toFun x - f x| ≤ ε / 2 := by
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn x => ?_⟩
      have hlim_abs : Tendsto (fun m => |(u n).toFun x - (u m).toFun x|) atTop
          (nhds |(u n).toFun x - f x|) :=
        (tendsto_const_nhds.sub (hf_lim x)).abs
      refine le_of_tendsto hlim_abs ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      have hle := abs_le_supNorm T (c0_add T (u n).isC0 (c0_neg T (u m).isC0)) x
      change |(u n).toFun x + -(u m).toFun x| ≤ _ at hle
      rw [← sub_eq_add_neg] at hle
      exact le_of_lt (lt_of_le_of_lt hle (hN n hn m hm))
    have hf_cont : TINT_DEF_00060_IsContinuousReal T f := by
      rw [isContinuousReal_iff_nhds]
      intro x₀ η hη
      obtain ⟨N, hN⟩ := hunif (η / 3) (by linarith)
      obtain ⟨U, hUo, hx₀U, hU⟩ := (isContinuousReal_iff_nhds T (u N).toFun).mp (u N).isC0.1 x₀ (η / 3) (by linarith)
      refine ⟨U, hUo, hx₀U, fun x hxU => ?_⟩
      have h1 := hN N le_rfl x
      have h2 := hU x hxU
      have h3 := hN N le_rfl x₀
      have htri : |f x - f x₀| ≤ |f x - (u N).toFun x| + |(u N).toFun x - (u N).toFun x₀| + |(u N).toFun x₀ - f x₀| := by
        have hEq : f x - f x₀ = (f x - (u N).toFun x) + ((u N).toFun x - (u N).toFun x₀) + ((u N).toFun x₀ - f x₀) := by ring
        rw [hEq]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [abs_sub_comm (f x) ((u N).toFun x)] at htri
      linarith
    have hf_c0 : TINT_DEF_00062_IsC0 T f := by
      refine ⟨hf_cont, fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := hunif ε hε
      have hsub : { x : X | ε ≤ |f x| } ⊆ { x : X | ε / 2 ≤ |(u N).toFun x| } := fun x hx => by
        have h1 := hN N le_rfl x
        have h2 : |f x| ≤ |(u N).toFun x| + |(u N).toFun x - f x| := by
          have hEq : f x = (u N).toFun x - ((u N).toFun x - f x) := by ring
          conv_lhs => rw [hEq]
          exact abs_sub _ _
        have hxR : ε ≤ |f x| := hx
        show ε / 2 ≤ |(u N).toFun x|; linarith
      exact (TINT_PRO_00070_compact_closed_and_extrema T).2.1 ((u N).isC0.2 (ε / 2) (half_pos hε))
        (isClosed_abs_ge T hf_cont ε) hsub
    refine ⟨⟨f, hf_c0⟩, ?_⟩
    rw [TINT_DEF_00035_TendstoNorm, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    change |TINT_DEF_00062_supNorm (fun x => (u n).toFun x + -f x)| < ε
    rw [abs_of_nonneg (supNorm_nonneg _)]
    have hle : TINT_DEF_00062_supNorm (fun x => (u n).toFun x + -f x) ≤ ε / 2 :=
      supNorm_le_of_forall (by linarith) fun x => by
        rw [← sub_eq_add_neg]; exact hN n hn x
    exact lt_of_le_of_lt hle (half_lt_self hε)
  -- (3) Aproximación explícita `g_ε := (f - ε)^+ - ((-f) - ε)^+`
  have hexpl : ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → ∀ ε : ℝ, 0 < ε →
      let gε : X → ℝ := fun x => max (f x - ε) 0 - max (-f x - ε) 0
      TINT_DEF_00060_IsCc T gε ∧
      TINT_DEF_00062_supNorm (fun x => f x - gε x) ≤ ε ∧
      (∀ x, |gε x| ≤ |f x|) ∧
      ((∀ x, 0 ≤ f x) → ∀ x, 0 ≤ gε x ∧ gε x ≤ f x) := by
    intro f hf ε hε
    dsimp only
    let gε : X → ℝ := fun x => max (f x - ε) 0 - max (-f x - ε) 0
    have hneg_cont : TINT_DEF_00060_IsContinuousReal T (fun x => -f x) := by
      simpa using isContinuousReal_smul T hf.1 (-1)
    have hg_cont : TINT_DEF_00060_IsContinuousReal T gε :=
      isContinuousReal_sub T
        (isContinuousReal_max T (isContinuousReal_sub T hf.1 (isContinuousReal_const T ε))
          (isContinuousReal_const T 0))
        (isContinuousReal_max T (isContinuousReal_sub T hneg_cont (isContinuousReal_const T ε))
          (isContinuousReal_const T 0))
    have hK_comp : TINT_DEF_00060_IsCompact T { x : X | ε ≤ |f x| } := hf.2 ε hε
    have hK_closed : TINT_DEF_00060_IsClosed T { x : X | ε ≤ |f x| } :=
      (TINT_PRO_00070_compact_closed_and_extrema T).1 hT hK_comp
    have hg_supp : TINT_DEF_00060_supp T gε ⊆ { x : X | ε ≤ |f x| } := by
      refine closure_minimal T (fun x hx => ?_) hK_closed
      by_contra hlt
      have hlt' : |f x| < ε := not_le.mp hlt
      have h1 := abs_lt.mp hlt'
      apply hx; dsimp only [gε]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
    have hg_cc : TINT_DEF_00060_IsCc T gε :=
      ⟨hg_cont, (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hK_comp (isClosed_closure T _) hg_supp⟩
    have hdiff_le : ∀ x, |f x - gε x| ≤ ε := fun x => by
      dsimp only [gε]
      by_cases h1 : ε < f x
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
        have : f x - (f x - ε) = ε := by ring
        rw [this, abs_of_pos hε]
      · by_cases h2 : f x < -ε
        · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub]
          have : f x - -(-f x - ε) = -ε := by ring
          rw [this, abs_neg, abs_of_pos hε]
        · push Not at h1 h2
          rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, sub_zero, abs_le]
          exact ⟨h2, h1⟩
    have habs_le : ∀ x, |gε x| ≤ |f x| := fun x => by
      dsimp only [gε]
      by_cases h1 : ε < f x
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · by_cases h2 : f x < -ε
        · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub,
            abs_neg, abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; linarith
        · push Not at h1 h2
          rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, abs_zero]
          exact abs_nonneg _
    have hpos_prop : (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ gε x ∧ gε x ≤ f x := fun hnn x => by
      dsimp only [gε]
      have hneg : max (-f x - ε) 0 = 0 := max_eq_right (by linarith [hnn x])
      rw [hneg, sub_zero]
      exact ⟨le_max_right _ _, max_le (by linarith) (hnn x)⟩
    exact ⟨hg_cc, supNorm_le_of_forall (le_of_lt hε) hdiff_le, habs_le, hpos_prop⟩
  have hdense : TINT_DEF_00035_IsDenseSet (TINT_PRO_00074_c0_normedSpace T)
      { f : TINT_DEF_00062_C0Space T | TINT_DEF_00060_IsCc T f.toFun } := by
    intro f ε hε
    have hex := hexpl f.toFun f.isC0 (ε / 2) (half_pos hε)
    let gε : X → ℝ := fun x => max (f.toFun x - ε / 2) 0 - max (-f.toFun x - ε / 2) 0
    refine ⟨⟨gε, cc_subset_c0 T hex.1⟩, hex.1, ?_⟩
    have hEq : (fun x => f.toFun x + -gε x) = fun x => f.toFun x - gε x := funext fun _ => by ring
    change TINT_DEF_00062_supNorm (fun x => f.toFun x + -gε x) < ε
    rw [hEq]
    exact lt_of_le_of_lt hex.2.1 (half_lt_self hε)
  exact ⟨h1a, h1b, hbanach, fun f hf => cc_subset_c0 T hf, hexpl, hdense⟩

/-! ### `TINT-PRO-00075` (§16.6.3, `none`): Descomposición de Jordan de funcionales en `C_0(X)^*` -/

/-- `TINT-PRO-00075`: Funcional lineal acotado `Λ ∈ C_0(X)^*`. -/
def TINT_PRO_00075_IsBoundedC0Functional {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (Λ : (X → ℝ) → ℝ) : Prop :=
  (∀ f g : X → ℝ, TINT_DEF_00062_IsC0 T f → TINT_DEF_00062_IsC0 T g →
    ∀ α β : ℝ, Λ (fun x => α * f x + β * g x) = α * Λ f + β * Λ g) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → |Λ f| ≤ M * TINT_DEF_00062_supNorm f)

/-- `TINT-PRO-00075`: Norma de operador `‖Λ‖ := sup { |Λ(f)| : f ∈ C_0(X), ‖f‖_∞ ≤ 1 }`. -/
noncomputable def TINT_PRO_00075_opNorm {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (Λ : (X → ℝ) → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : X → ℝ, TINT_DEF_00062_IsC0 T f ∧ TINT_DEF_00062_supNorm f ≤ 1 ∧ r = |Λ f| }

private lemma bddC0_zero {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_PRO_00075_IsBoundedC0Functional T Λ) : Λ (fun _ => 0) = 0 := by
  have h := hΛ.1 (fun _ => 0) (fun _ => 0) (c0_zero T) (c0_zero T) 0 0
  simpa using h

private lemma bddC0_add {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_PRO_00075_IsBoundedC0Functional T Λ)
    {f g : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (hg : TINT_DEF_00062_IsC0 T g) :
    Λ (fun x => f x + g x) = Λ f + Λ g := by
  simpa using hΛ.1 f g hf hg 1 1

private lemma bddC0_sub {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_PRO_00075_IsBoundedC0Functional T Λ)
    {f g : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (hg : TINT_DEF_00062_IsC0 T g) :
    Λ (fun x => f x - g x) = Λ f - Λ g := by
  have h := hΛ.1 f g hf hg 1 (-1)
  simpa [sub_eq_add_neg] using h

private lemma bddC0_smul {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_PRO_00075_IsBoundedC0Functional T Λ)
    {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) (α : ℝ) :
    Λ (fun x => α * f x) = α * Λ f := by
  have h := hΛ.1 f (fun _ => 0) hf (c0_zero T) α 0
  simpa [bddC0_zero hΛ] using h

private lemma opNorm_bddAbove {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_PRO_00075_IsBoundedC0Functional T Λ) :
    BddAbove { r : ℝ | ∃ f : X → ℝ, TINT_DEF_00062_IsC0 T f ∧ TINT_DEF_00062_supNorm f ≤ 1 ∧ r = |Λ f| } := by
  obtain ⟨M, hM, hMb⟩ := hΛ.2
  refine ⟨M, ?_⟩
  rintro _ ⟨f, hf, hf1, rfl⟩
  exact (hMb f hf).trans (by nlinarith)

private lemma opNorm_nonneg {X : Type*} (T : TINT_DEF_00060_TopSpace X) (Λ : (X → ℝ) → ℝ) :
    0 ≤ TINT_PRO_00075_opNorm T Λ := by
  unfold TINT_PRO_00075_opNorm
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact abs_nonneg _)

private lemma abs_apply_le_opNorm {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_PRO_00075_IsBoundedC0Functional T Λ) {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) :
    |Λ f| ≤ TINT_PRO_00075_opNorm T Λ * TINT_DEF_00062_supNorm f := by
  by_cases hn0 : TINT_DEF_00062_supNorm f = 0
  · have hf0 : f = fun _ => 0 := by
      funext x
      exact abs_eq_zero.mp (le_antisymm (hn0 ▸ abs_le_supNorm T hf x) (abs_nonneg _))
    rw [hn0, mul_zero, hf0, bddC0_zero hΛ, abs_zero]
  · have hnpos : 0 < TINT_DEF_00062_supNorm f := lt_of_le_of_ne (supNorm_nonneg f) (Ne.symm hn0)
    let c := (TINT_DEF_00062_supNorm f)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hnpos
    have hnorm1 : TINT_DEF_00062_supNorm (fun x => c * f x) ≤ 1 := by
      rw [supNorm_smul T hf c, abs_of_pos hc_pos, inv_mul_cancel₀ (ne_of_gt hnpos)]
    have hle : |Λ (fun x => c * f x)| ≤ TINT_PRO_00075_opNorm T Λ :=
      le_csSup (opNorm_bddAbove hΛ) ⟨fun x => c * f x, c0_smul T hf c, hnorm1, rfl⟩
    rw [bddC0_smul hΛ hf c, abs_mul, abs_of_pos hc_pos] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hnpos)
    have hEq : c * |Λ f| * TINT_DEF_00062_supNorm f = |Λ f| := by
      dsimp only [c]; field_simp
    linarith

private lemma opNorm_le_of_bound {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → TINT_DEF_00062_supNorm f ≤ 1 → |Λ f| ≤ M) :
    TINT_PRO_00075_opNorm T Λ ≤ M := by
  unfold TINT_PRO_00075_opNorm
  exact Real.sSup_le (by rintro _ ⟨f, hf, hf1, rfl⟩; exact h f hf hf1) hM

private lemma le_opNorm_of_mem {X : Type*} {T : TINT_DEF_00060_TopSpace X} {Λ : (X → ℝ) → ℝ}
    (hΛ : TINT_PRO_00075_IsBoundedC0Functional T Λ) {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f)
    (hf1 : TINT_DEF_00062_supNorm f ≤ 1) :
    |Λ f| ≤ TINT_PRO_00075_opNorm T Λ :=
  le_csSup (opNorm_bddAbove hΛ) ⟨f, hf, hf1, rfl⟩

/-- `TINT-PRO-00075`: Parte positiva en el cono `C_0(X)^+`. -/
noncomputable def TINT_PRO_00075_posPartOnCone {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (Λ : (X → ℝ) → ℝ) (h : X → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ g : X → ℝ, TINT_DEF_00062_IsC0 T g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ h x) ∧ r = Λ g }

/-- `TINT-PRO-00075`: Parte positiva `Λ^+ : C_0(X) → ℝ` extendida por linealidad. -/
noncomputable def TINT_PRO_00075_posPartFunc {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (Λ : (X → ℝ) → ℝ) (f : X → ℝ) : ℝ :=
  TINT_PRO_00075_posPartOnCone T Λ (fun x => max (f x) 0) -
    TINT_PRO_00075_posPartOnCone T Λ (fun x => max (-f x) 0)

/-- `TINT-PRO-00075`: Parte negativa `Λ^- := Λ^+ - Λ`. -/
noncomputable def TINT_PRO_00075_negPartFunc {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (Λ : (X → ℝ) → ℝ) (f : X → ℝ) : ℝ :=
  TINT_PRO_00075_posPartFunc T Λ f - Λ f

/-- `TINT-PRO-00075` (`none`, §16.6.3): Descomposición de Jordan de funcionales acotados en
`C_0(X)^*`: `Λ = Λ^+ - Λ^-`, `‖Λ‖ = ‖Λ^+‖ + ‖Λ^-‖` y minimalidad. -/
theorem TINT_PRO_00075_jordan_functional_decomp {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (Λ : (X → ℝ) → ℝ)
    (hΛ : TINT_PRO_00075_IsBoundedC0Functional T Λ) :
    let Λp := TINT_PRO_00075_posPartFunc T Λ
    let Λm := TINT_PRO_00075_negPartFunc T Λ
    -- (1) Positividad, acotación, linealidad y coincidencia en el cono positivo
    TINT_PRO_00075_IsBoundedC0Functional T Λp ∧
    TINT_PRO_00075_IsBoundedC0Functional T Λm ∧
    (∀ h : X → ℝ, TINT_DEF_00062_IsC0Pos T h →
      Λp h = TINT_PRO_00075_posPartOnCone T Λ h ∧ 0 ≤ Λp h ∧ 0 ≤ Λm h) ∧
    -- (2) Identidad `Λ = Λ^+ - Λ^-` e igualdad exacta de normas `‖Λ‖ = ‖Λ^+‖ + ‖Λ^-‖`
    (∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → Λ f = Λp f - Λm f) ∧
    TINT_PRO_00075_opNorm T Λ = TINT_PRO_00075_opNorm T Λp + TINT_PRO_00075_opNorm T Λm ∧
    -- (3) Minimalidad frente a toda descomposición positiva `Λ = Φ₁ - Φ₂`
    (∀ Φ₁ Φ₂ : (X → ℝ) → ℝ,
      TINT_PRO_00075_IsBoundedC0Functional T Φ₁ →
      TINT_PRO_00075_IsBoundedC0Functional T Φ₂ →
      (∀ h, TINT_DEF_00062_IsC0Pos T h → 0 ≤ Φ₁ h) →
      (∀ h, TINT_DEF_00062_IsC0Pos T h → 0 ≤ Φ₂ h) →
      (∀ f, TINT_DEF_00062_IsC0 T f → Λ f = Φ₁ f - Φ₂ f) →
      ∀ h, TINT_DEF_00062_IsC0Pos T h → Λp h ≤ Φ₁ h ∧ Λm h ≤ Φ₂ h) := by
  dsimp only
  let Λp := TINT_PRO_00075_posPartFunc T Λ
  let Λm := TINT_PRO_00075_negPartFunc T Λ
  -- Propiedades en el cono positivo `C_0(X)^+`
  have hcone_bdd : ∀ h : X → ℝ, TINT_DEF_00062_IsC0Pos T h →
      BddAbove { r : ℝ | ∃ g : X → ℝ, TINT_DEF_00062_IsC0 T g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ h x) ∧ r = Λ g } := by
    intro h hh
    refine ⟨TINT_PRO_00075_opNorm T Λ * TINT_DEF_00062_supNorm h, ?_⟩
    rintro _ ⟨g, hg, hgh, rfl⟩
    have hng : TINT_DEF_00062_supNorm g ≤ TINT_DEF_00062_supNorm h :=
      supNorm_mono_abs T hh.1 fun x => by
        rw [abs_of_nonneg (hgh x).1, abs_of_nonneg (hh.2 x)]; exact (hgh x).2
    exact (le_abs_self (Λ g)).trans ((abs_apply_le_opNorm hΛ hg).trans
      (mul_le_mul_of_nonneg_left hng (opNorm_nonneg T Λ)))
  have hcone_bounds : ∀ h : X → ℝ, TINT_DEF_00062_IsC0Pos T h →
      0 ≤ TINT_PRO_00075_posPartOnCone T Λ h ∧
      Λ h ≤ TINT_PRO_00075_posPartOnCone T Λ h ∧
      TINT_PRO_00075_posPartOnCone T Λ h ≤ TINT_PRO_00075_opNorm T Λ * TINT_DEF_00062_supNorm h := by
    intro h hh
    have h0 : 0 ≤ TINT_PRO_00075_posPartOnCone T Λ h := by
      have hmem : (0 : ℝ) ∈ { r : ℝ | ∃ g, TINT_DEF_00062_IsC0 T g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ h x) ∧ r = Λ g } :=
        ⟨fun _ => 0, c0_zero T, fun x => ⟨le_rfl, hh.2 x⟩, (bddC0_zero hΛ).symm⟩
      exact le_csSup (hcone_bdd h hh) hmem
    have hge : Λ h ≤ TINT_PRO_00075_posPartOnCone T Λ h :=
      le_csSup (hcone_bdd h hh) ⟨h, hh.1, fun x => ⟨hh.2 x, le_rfl⟩, rfl⟩
    have hle : TINT_PRO_00075_posPartOnCone T Λ h ≤ TINT_PRO_00075_opNorm T Λ * TINT_DEF_00062_supNorm h := by
      refine csSup_le ⟨0, fun _ => 0, c0_zero T, fun x => ⟨le_rfl, hh.2 x⟩, (bddC0_zero hΛ).symm⟩ ?_
      rintro _ ⟨g, hg, hgh, rfl⟩
      have hng : TINT_DEF_00062_supNorm g ≤ TINT_DEF_00062_supNorm h :=
        supNorm_mono_abs T hh.1 fun x => by
          rw [abs_of_nonneg (hgh x).1, abs_of_nonneg (hh.2 x)]; exact (hgh x).2
      exact (le_abs_self (Λ g)).trans ((abs_apply_le_opNorm hΛ hg).trans
        (mul_le_mul_of_nonneg_left hng (opNorm_nonneg T Λ)))
    exact ⟨h0, hge, hle⟩
  have hcone_zero : TINT_PRO_00075_posPartOnCone T Λ (fun _ => 0) = 0 := by
    have hb := hcone_bounds (fun _ => 0) ⟨c0_zero T, fun _ => le_rfl⟩
    rw [supNorm_zero, mul_zero] at hb
    exact le_antisymm hb.2.2 hb.1
  have hcone_smul : ∀ (h : X → ℝ), TINT_DEF_00062_IsC0Pos T h → ∀ α : ℝ, 0 ≤ α →
      TINT_PRO_00075_posPartOnCone T Λ (fun x => α * h x) = α * TINT_PRO_00075_posPartOnCone T Λ h := by
    intro h hh α hα
    by_cases hα0 : α = 0
    · subst hα0; simpa [zero_mul] using hcone_zero
    · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hαh : TINT_DEF_00062_IsC0Pos T (fun x => α * h x) :=
        ⟨c0_smul T hh.1 α, fun x => mul_nonneg hα (hh.2 x)⟩
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨0, fun _ => 0, c0_zero T, fun x => ⟨le_rfl, hαh.2 x⟩, (bddC0_zero hΛ).symm⟩ ?_
        rintro _ ⟨g, hg, hgh, rfl⟩
        have hg' : TINT_DEF_00062_IsC0 T (fun x => α⁻¹ * g x) := c0_smul T hg α⁻¹
        have hbd' : ∀ x, 0 ≤ α⁻¹ * g x ∧ α⁻¹ * g x ≤ h x := fun x =>
          ⟨mul_nonneg (inv_nonneg.mpr hα) (hgh x).1, by
            have := mul_le_mul_of_nonneg_left (hgh x).2 (inv_nonneg.mpr hα)
            rwa [inv_mul_cancel_left₀ (ne_of_gt hαpos)] at this⟩
        have h1 : Λ (fun x => α⁻¹ * g x) ≤ TINT_PRO_00075_posPartOnCone T Λ h :=
          le_csSup (hcone_bdd h hh) ⟨fun x => α⁻¹ * g x, hg', hbd', rfl⟩
        rw [bddC0_smul hΛ hg α⁻¹] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hα
        rwa [mul_inv_cancel_left₀ (ne_of_gt hαpos)] at h2
      · rw [← le_div_iff₀' hαpos]
        refine csSup_le ⟨0, fun _ => 0, c0_zero T, fun x => ⟨le_rfl, hh.2 x⟩, (bddC0_zero hΛ).symm⟩ ?_
        rintro _ ⟨g, hg, hgh, rfl⟩
        rw [le_div_iff₀' hαpos]
        have h1 : Λ (fun x => α * g x) ≤ TINT_PRO_00075_posPartOnCone T Λ (fun x => α * h x) :=
          le_csSup (hcone_bdd _ hαh) ⟨fun x => α * g x, c0_smul T hg α,
            fun x => ⟨mul_nonneg hα (hgh x).1, mul_le_mul_of_nonneg_left (hgh x).2 hα⟩, rfl⟩
        rwa [bddC0_smul hΛ hg α] at h1
  have hcone_add : ∀ h₁ h₂ : X → ℝ, TINT_DEF_00062_IsC0Pos T h₁ → TINT_DEF_00062_IsC0Pos T h₂ →
      TINT_PRO_00075_posPartOnCone T Λ (fun x => h₁ x + h₂ x) =
        TINT_PRO_00075_posPartOnCone T Λ h₁ + TINT_PRO_00075_posPartOnCone T Λ h₂ := by
    intro h₁ h₂ hh₁ hh₂
    have hh12 : TINT_DEF_00062_IsC0Pos T (fun x => h₁ x + h₂ x) :=
      ⟨c0_add T hh₁.1 hh₂.1, fun x => add_nonneg (hh₁.2 x) (hh₂.2 x)⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, fun _ => 0, c0_zero T, fun x => ⟨le_rfl, hh12.2 x⟩, (bddC0_zero hΛ).symm⟩ ?_
      rintro _ ⟨g, hg, hgh, rfl⟩
      let g₁ : X → ℝ := fun x => min (g x) (h₁ x)
      let g₂ : X → ℝ := fun x => g x - g₁ x
      have hg₁_c0 : TINT_DEF_00062_IsC0 T g₁ := c0_min T hg hh₁.1
      have hg₂_c0 : TINT_DEF_00062_IsC0 T g₂ := c0_sub T hg hg₁_c0
      have hg₁_bd : ∀ x, 0 ≤ g₁ x ∧ g₁ x ≤ h₁ x := fun x =>
        ⟨le_min (hgh x).1 (hh₁.2 x), min_le_right _ _⟩
      have hg₂_bd : ∀ x, 0 ≤ g₂ x ∧ g₂ x ≤ h₂ x := fun x => by
        dsimp only [g₂, g₁]
        refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
        rcases le_total (g x) (h₁ x) with hle | hge
        · rw [min_eq_left hle, sub_self]; exact hh₂.2 x
        · rw [min_eq_right hge]; linarith [(hgh x).2]
      have hEq : g = fun x => g₁ x + g₂ x := funext fun x => by dsimp only [g₂]; ring
      rw [hEq, bddC0_add hΛ hg₁_c0 hg₂_c0]
      exact add_le_add (le_csSup (hcone_bdd h₁ hh₁) ⟨g₁, hg₁_c0, hg₁_bd, rfl⟩)
        (le_csSup (hcone_bdd h₂ hh₂) ⟨g₂, hg₂_c0, hg₂_bd, rfl⟩)
    · have h1 : ∀ g₁ : X → ℝ, TINT_DEF_00062_IsC0 T g₁ → (∀ x, 0 ≤ g₁ x ∧ g₁ x ≤ h₁ x) →
          Λ g₁ + TINT_PRO_00075_posPartOnCone T Λ h₂ ≤
            TINT_PRO_00075_posPartOnCone T Λ (fun x => h₁ x + h₂ x) := by
        intro g₁ hg₁ hg₁bd
        rw [← le_sub_iff_add_le']
        refine csSup_le ⟨0, fun _ => 0, c0_zero T, fun x => ⟨le_rfl, hh₂.2 x⟩, (bddC0_zero hΛ).symm⟩ ?_
        rintro _ ⟨g₂, hg₂, hg₂bd, rfl⟩
        rw [le_sub_iff_add_le', ← bddC0_add hΛ hg₁ hg₂]
        exact le_csSup (hcone_bdd _ hh12) ⟨fun x => g₁ x + g₂ x, c0_add T hg₁ hg₂,
          fun x => ⟨add_nonneg (hg₁bd x).1 (hg₂bd x).1, add_le_add (hg₁bd x).2 (hg₂bd x).2⟩, rfl⟩
      rw [← le_sub_iff_add_le]
      refine csSup_le ⟨0, fun _ => 0, c0_zero T, fun x => ⟨le_rfl, hh₁.2 x⟩, (bddC0_zero hΛ).symm⟩ ?_
      rintro _ ⟨g₁, hg₁, hg₁bd, rfl⟩
      rw [le_sub_iff_add_le]
      exact h1 g₁ hg₁ hg₁bd
  -- Buena definición de la extensión `Λ^+(u - v) = Λ^+(u) - Λ^+(v)`
  have hcone_diff : ∀ (f u v : X → ℝ), TINT_DEF_00062_IsC0Pos T u → TINT_DEF_00062_IsC0Pos T v →
      (∀ x, f x = u x - v x) →
      Λp f = TINT_PRO_00075_posPartOnCone T Λ u - TINT_PRO_00075_posPartOnCone T Λ v := by
    intro f u v hu hv hEq
    have hf : TINT_DEF_00062_IsC0 T f := by
      have : f = fun x => u x - v x := funext hEq
      rw [this]; exact c0_sub T hu.1 hv.1
    have hfp : TINT_DEF_00062_IsC0Pos T (fun x => max (f x) 0) := ⟨c0_posPart T hf, fun _ => le_max_right _ _⟩
    have hfm : TINT_DEF_00062_IsC0Pos T (fun x => max (-f x) 0) := ⟨c0_negPart T hf, fun _ => le_max_right _ _⟩
    have hsum_eq : (fun x => u x + max (-f x) 0) = fun x => v x + max (f x) 0 := by
      funext x
      have hfsplit : f x = max (f x) 0 - max (-f x) 0 := by
        rcases le_total 0 (f x) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      linarith [hEq x]
    have h1 := hcone_add u (fun x => max (-f x) 0) hu hfm
    have h2 := hcone_add v (fun x => max (f x) 0) hv hfp
    rw [hsum_eq] at h1
    dsimp only [Λp, TINT_PRO_00075_posPartFunc]; linarith
  have hΛp_cone : ∀ h : X → ℝ, TINT_DEF_00062_IsC0Pos T h →
      Λp h = TINT_PRO_00075_posPartOnCone T Λ h := fun h hh => by
    have h := hcone_diff h h (fun _ => 0) hh ⟨c0_zero T, fun _ => le_rfl⟩ (fun x => by ring)
    rwa [hcone_zero, sub_zero] at h
  have hΛp_lin : ∀ f g : X → ℝ, TINT_DEF_00062_IsC0 T f → TINT_DEF_00062_IsC0 T g →
      ∀ α β : ℝ, Λp (fun x => α * f x + β * g x) = α * Λp f + β * Λp g := by
    have hadd : ∀ f g : X → ℝ, TINT_DEF_00062_IsC0 T f → TINT_DEF_00062_IsC0 T g →
        Λp (fun x => f x + g x) = Λp f + Λp g := by
      intro f g hf hg
      let u : X → ℝ := fun x => max (f x) 0 + max (g x) 0
      let v : X → ℝ := fun x => max (-f x) 0 + max (-g x) 0
      have hu : TINT_DEF_00062_IsC0Pos T u :=
        ⟨c0_add T (c0_posPart T hf) (c0_posPart T hg), fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _)⟩
      have hv : TINT_DEF_00062_IsC0Pos T v :=
        ⟨c0_add T (c0_negPart T hf) (c0_negPart T hg), fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _)⟩
      have hEq : ∀ x, f x + g x = u x - v x := fun x => by
        dsimp only [u, v]
        have hf1 : f x = max (f x) 0 - max (-f x) 0 := by
          rcases le_total 0 (f x) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        have hg1 : g x = max (g x) 0 - max (-g x) 0 := by
          rcases le_total 0 (g x) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        linarith
      rw [hcone_diff (fun x => f x + g x) u v hu hv hEq,
        hcone_add _ _ ⟨c0_posPart T hf, fun _ => le_max_right _ _⟩ ⟨c0_posPart T hg, fun _ => le_max_right _ _⟩,
        hcone_add _ _ ⟨c0_negPart T hf, fun _ => le_max_right _ _⟩ ⟨c0_negPart T hg, fun _ => le_max_right _ _⟩]
      dsimp only [Λp, TINT_PRO_00075_posPartFunc]; ring
    have hsmul : ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → ∀ α : ℝ, Λp (fun x => α * f x) = α * Λp f := by
      intro f hf α
      rcases le_total 0 α with hα | hα
      · let u : X → ℝ := fun x => α * max (f x) 0
        let v : X → ℝ := fun x => α * max (-f x) 0
        have hu : TINT_DEF_00062_IsC0Pos T u := ⟨c0_smul T (c0_posPart T hf) α, fun _ => mul_nonneg hα (le_max_right _ _)⟩
        have hv : TINT_DEF_00062_IsC0Pos T v := ⟨c0_smul T (c0_negPart T hf) α, fun _ => mul_nonneg hα (le_max_right _ _)⟩
        have hEq : ∀ x, α * f x = u x - v x := fun x => by
          dsimp only [u, v]
          have hf1 : f x = max (f x) 0 - max (-f x) 0 := by
            rcases le_total 0 (f x) with h | h
            · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
            · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          conv_lhs => rw [hf1]
          ring
        rw [hcone_diff (fun x => α * f x) u v hu hv hEq]
        dsimp only [u, v]
        rw [hcone_smul _ ⟨c0_posPart T hf, fun _ => le_max_right _ _⟩ α hα,
          hcone_smul _ ⟨c0_negPart T hf, fun _ => le_max_right _ _⟩ α hα]
        dsimp only [Λp, TINT_PRO_00075_posPartFunc]; ring
      · let u : X → ℝ := fun x => (-α) * max (-f x) 0
        let v : X → ℝ := fun x => (-α) * max (f x) 0
        have hna : 0 ≤ -α := by linarith
        have hu : TINT_DEF_00062_IsC0Pos T u := ⟨c0_smul T (c0_negPart T hf) (-α), fun _ => mul_nonneg hna (le_max_right _ _)⟩
        have hv : TINT_DEF_00062_IsC0Pos T v := ⟨c0_smul T (c0_posPart T hf) (-α), fun _ => mul_nonneg hna (le_max_right _ _)⟩
        have hEq : ∀ x, α * f x = u x - v x := fun x => by
          dsimp only [u, v]
          have hf1 : f x = max (f x) 0 - max (-f x) 0 := by
            rcases le_total 0 (f x) with h | h
            · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
            · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          conv_lhs => rw [hf1]
          ring
        rw [hcone_diff (fun x => α * f x) u v hu hv hEq]
        dsimp only [u, v]
        rw [hcone_smul _ ⟨c0_negPart T hf, fun _ => le_max_right _ _⟩ (-α) hna,
          hcone_smul _ ⟨c0_posPart T hf, fun _ => le_max_right _ _⟩ (-α) hna]
        dsimp only [Λp, TINT_PRO_00075_posPartFunc]; ring
    intro f g hf hg α β
    rw [hadd _ _ (c0_smul T hf α) (c0_smul T hg β), hsmul f hf α, hsmul g hg β]
  have hΛp_bdd : TINT_PRO_00075_IsBoundedC0Functional T Λp := by
    refine ⟨hΛp_lin, TINT_PRO_00075_opNorm T Λ, opNorm_nonneg T Λ, fun f hf => ?_⟩
    have hfp := hcone_bounds _ ⟨c0_posPart T hf, fun _ => le_max_right _ _⟩
    have hfm := hcone_bounds _ ⟨c0_negPart T hf, fun _ => le_max_right _ _⟩
    have habs_eq : (fun x => |f x|) = fun x => max (f x) 0 + max (-f x) 0 := by
      funext x; rcases le_total 0 (f x) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
    have h1 : |Λp f| ≤ TINT_PRO_00075_posPartOnCone T Λ (fun x => |f x|) := by
      rw [habs_eq, hcone_add _ _ ⟨c0_posPart T hf, fun _ => le_max_right _ _⟩
        ⟨c0_negPart T hf, fun _ => le_max_right _ _⟩]
      dsimp only [Λp, TINT_PRO_00075_posPartFunc]
      rw [abs_le]; exact ⟨by linarith [hfp.1, hfm.1], by linarith [hfp.1, hfm.1]⟩
    have h2 := (hcone_bounds _ ⟨c0_abs T hf, fun x => abs_nonneg (f x)⟩).2.2
    have hnorm_abs : TINT_DEF_00062_supNorm (fun x => |f x|) = TINT_DEF_00062_supNorm f := by
      unfold TINT_DEF_00062_supNorm; simp [abs_abs]
    rw [hnorm_abs] at h2
    exact h1.trans h2
  have hΛm_bdd : TINT_PRO_00075_IsBoundedC0Functional T Λm := by
    refine ⟨fun f g hf hg α β => ?_, 2 * TINT_PRO_00075_opNorm T Λ, by linarith [opNorm_nonneg T Λ], fun f hf => ?_⟩
    · change Λp (fun x => α * f x + β * g x) - Λ (fun x => α * f x + β * g x) =
          α * (Λp f - Λ f) + β * (Λp g - Λ g)
      rw [hΛp_lin f g hf hg α β, hΛ.1 f g hf hg α β]; ring
    · dsimp only [Λm, TINT_PRO_00075_negPartFunc]
      have h1 := abs_apply_le_opNorm hΛp_bdd hf
      have h2 := abs_apply_le_opNorm hΛ hf
      have hp_le : TINT_PRO_00075_opNorm T Λp ≤ TINT_PRO_00075_opNorm T Λ :=
        opNorm_le_of_bound (opNorm_nonneg T Λ) fun g hg hg1 => by
          obtain ⟨M, _, _⟩ := hΛp_bdd.2
          have := (hΛp_bdd.2.choose_spec.2 g hg)
          -- Usamos la cota directa `|Λp g| ≤ ‖Λ‖ ‖g‖_∞`
          have hfp := hcone_bounds _ ⟨c0_posPart T hg, fun _ => le_max_right _ _⟩
          have hfm := hcone_bounds _ ⟨c0_negPart T hg, fun _ => le_max_right _ _⟩
          have habs_eq : (fun x => |g x|) = fun x => max (g x) 0 + max (-g x) 0 := by
            funext x; rcases le_total 0 (g x) with h | h
            · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
            · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
          have hA : |Λp g| ≤ TINT_PRO_00075_posPartOnCone T Λ (fun x => |g x|) := by
            rw [habs_eq, hcone_add _ _ ⟨c0_posPart T hg, fun _ => le_max_right _ _⟩
              ⟨c0_negPart T hg, fun _ => le_max_right _ _⟩]
            dsimp only [Λp, TINT_PRO_00075_posPartFunc]
            rw [abs_le]; exact ⟨by linarith [hfp.1, hfm.1], by linarith [hfp.1, hfm.1]⟩
          have hB := (hcone_bounds _ ⟨c0_abs T hg, fun x => abs_nonneg (g x)⟩).2.2
          have hnorm_abs : TINT_DEF_00062_supNorm (fun x => |g x|) = TINT_DEF_00062_supNorm g := by
            unfold TINT_DEF_00062_supNorm; simp [abs_abs]
          rw [hnorm_abs] at hB
          exact (hA.trans hB).trans (by nlinarith [opNorm_nonneg T Λ])
      have htri : |Λp f - Λ f| ≤ |Λp f| + |Λ f| := abs_sub _ _
      nlinarith [supNorm_nonneg f]
  have hpos_both : ∀ h : X → ℝ, TINT_DEF_00062_IsC0Pos T h →
      Λp h = TINT_PRO_00075_posPartOnCone T Λ h ∧ 0 ≤ Λp h ∧ 0 ≤ Λm h := by
    intro h hh
    have hEq := hΛp_cone h hh
    have hb := hcone_bounds h hh
    refine ⟨hEq, hEq ▸ hb.1, ?_⟩
    dsimp only [Λm, TINT_PRO_00075_negPartFunc]; linarith
  -- (2) Norma exacta `‖Λ‖ = ‖Λ^+‖ + ‖Λ^-‖`
  have hnorm_eq : TINT_PRO_00075_opNorm T Λ = TINT_PRO_00075_opNorm T Λp + TINT_PRO_00075_opNorm T Λm := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_of_bound (add_nonneg (opNorm_nonneg T Λp) (opNorm_nonneg T Λm)) fun f hf hf1 => ?_
      have hEq : Λ f = Λp f - Λm f := by dsimp only [Λm, TINT_PRO_00075_negPartFunc]; ring
      rw [hEq]
      exact (abs_sub _ _).trans (add_le_add (le_opNorm_of_mem hΛp_bdd hf hf1) (le_opNorm_of_mem hΛm_bdd hf hf1))
    · -- Para todo funcional positivo `Φ`, `‖Φ‖ = sup { Φ h : h ∈ C_0^+, ‖h‖_∞ ≤ 1 }`
      have hpos_norm : ∀ Φ : (X → ℝ) → ℝ, TINT_PRO_00075_IsBoundedC0Functional T Φ →
          (∀ h, TINT_DEF_00062_IsC0Pos T h → 0 ≤ Φ h) →
          ∀ M : ℝ, 0 ≤ M →
            (∀ h, TINT_DEF_00062_IsC0Pos T h → TINT_DEF_00062_supNorm h ≤ 1 → Φ h ≤ M) →
            TINT_PRO_00075_opNorm T Φ ≤ M := by
        intro Φ hΦ hΦpos M hM hbd
        refine opNorm_le_of_bound hM fun f hf hf1 => ?_
        have hpos1 := hΦpos (fun x => |f x| - f x) ⟨c0_sub T (c0_abs T hf) hf, fun x => sub_nonneg.mpr (le_abs_self _)⟩
        have hpos2 := hΦpos (fun x => |f x| + f x) ⟨c0_add T (c0_abs T hf) hf, fun x => by linarith [neg_abs_le (f x)]⟩
        rw [bddC0_sub hΦ (c0_abs T hf) hf] at hpos1
        rw [bddC0_add hΦ (c0_abs T hf) hf] at hpos2
        have habs_le : |Φ f| ≤ Φ (fun x => |f x|) := abs_le.mpr ⟨by linarith, by linarith⟩
        have hnorm_abs : TINT_DEF_00062_supNorm (fun x => |f x|) ≤ 1 := by
          have hEq : TINT_DEF_00062_supNorm (fun x => |f x|) = TINT_DEF_00062_supNorm f := by
            unfold TINT_DEF_00062_supNorm; simp [abs_abs]
          rw [hEq]; exact hf1
        exact habs_le.trans (hbd (fun x => |f x|) ⟨c0_abs T hf, fun x => abs_nonneg (f x)⟩ hnorm_abs)
      have hpair : ∀ h₁ h₂ : X → ℝ, TINT_DEF_00062_IsC0Pos T h₁ → TINT_DEF_00062_IsC0Pos T h₂ →
          TINT_DEF_00062_supNorm h₁ ≤ 1 → TINT_DEF_00062_supNorm h₂ ≤ 1 →
          Λp h₁ + Λm h₂ ≤ TINT_PRO_00075_opNorm T Λ := by
        intro h₁ h₂ hh₁ hh₂ h1_le h2_le
        let h : X → ℝ := fun x => max (h₁ x) (h₂ x)
        have hh : TINT_DEF_00062_IsC0Pos T h := ⟨c0_max T hh₁.1 hh₂.1, fun x => le_trans (hh₁.2 x) (le_max_left _ _)⟩
        have hh1 : TINT_DEF_00062_supNorm h ≤ 1 :=
          supNorm_le_of_forall zero_le_one fun x => by
            rw [abs_of_nonneg (hh.2 x)]
            exact max_le ((le_abs_self _).trans ((abs_le_supNorm T hh₁.1 x).trans h1_le))
              ((le_abs_self _).trans ((abs_le_supNorm T hh₂.1 x).trans h2_le))
        have hmono_p : Λp h₁ ≤ Λp h := by
          have hnn := (hpos_both _ ⟨c0_sub T hh.1 hh₁.1, fun x => sub_nonneg.mpr (le_max_left _ _)⟩).2.1
          rw [bddC0_sub hΛp_bdd hh.1 hh₁.1] at hnn; linarith
        have hmono_m : Λm h₂ ≤ Λm h := by
          have hnn := (hpos_both _ ⟨c0_sub T hh.1 hh₂.1, fun x => sub_nonneg.mpr (le_max_right _ _)⟩).2.2
          rw [bddC0_sub hΛm_bdd hh.1 hh₂.1] at hnn; linarith
        have h2Λp : 2 * Λp h - Λ h ≤ TINT_PRO_00075_opNorm T Λ := by
          rw [hΛp_cone h hh]
          have hle_half : TINT_PRO_00075_posPartOnCone T Λ h ≤ (TINT_PRO_00075_opNorm T Λ + Λ h) / 2 := by
            refine csSup_le ⟨0, fun _ => 0, c0_zero T, fun x => ⟨le_rfl, hh.2 x⟩, (bddC0_zero hΛ).symm⟩ ?_
            rintro _ ⟨g, hg, hgh, rfl⟩
            let u : X → ℝ := fun x => 2 * g x - h x
            have hu_c0 : TINT_DEF_00062_IsC0 T u := c0_sub T (c0_smul T hg 2) hh.1
            have hu1 : TINT_DEF_00062_supNorm u ≤ 1 :=
              supNorm_le_of_forall zero_le_one fun x => by
                dsimp only [u]; rw [abs_le]
                have hhx : h x ≤ 1 := (le_abs_self _).trans ((abs_le_supNorm T hh.1 x).trans hh1)
                exact ⟨by linarith [(hgh x).1], by linarith [(hgh x).2]⟩
            have hΛu : Λ u ≤ TINT_PRO_00075_opNorm T Λ :=
              (le_abs_self _).trans (le_opNorm_of_mem hΛ hu_c0 hu1)
            have hΛu_eq : Λ u = 2 * Λ g - Λ h := by
              dsimp only [u]; rw [bddC0_sub hΛ (c0_smul T hg 2) hh.1, bddC0_smul hΛ hg 2]
            linarith
          linarith
        have hsum_eq : Λp h + Λm h = 2 * Λp h - Λ h := by
          dsimp only [Λm, TINT_PRO_00075_negPartFunc]; ring
        linarith
      -- Fijado `h₁ ∈ C_0^+` con `‖h₁‖_∞ ≤ 1`, `‖Λ^-‖ ≤ ‖Λ‖ - Λ^+(h₁)`
      have hstep1 : ∀ h₁ : X → ℝ, TINT_DEF_00062_IsC0Pos T h₁ → TINT_DEF_00062_supNorm h₁ ≤ 1 →
          Λp h₁ + TINT_PRO_00075_opNorm T Λm ≤ TINT_PRO_00075_opNorm T Λ := by
        intro h₁ hh₁ h1_le
        have hnn : 0 ≤ TINT_PRO_00075_opNorm T Λ - Λp h₁ := by
          have := hpair h₁ (fun _ => 0) hh₁ ⟨c0_zero T, fun _ => le_rfl⟩ h1_le (by rw [supNorm_zero]; exact zero_le_one)
          have h0m : Λm (fun _ => 0) = 0 := bddC0_zero hΛm_bdd
          linarith
        have hle := hpos_norm Λm hΛm_bdd (fun h hh => (hpos_both h hh).2.2)
          (TINT_PRO_00075_opNorm T Λ - Λp h₁) hnn
          (fun h₂ hh₂ h2_le => by linarith [hpair h₁ h₂ hh₁ hh₂ h1_le h2_le])
        linarith
      have hnn2 : 0 ≤ TINT_PRO_00075_opNorm T Λ - TINT_PRO_00075_opNorm T Λm := by
        have := hstep1 (fun _ => 0) ⟨c0_zero T, fun _ => le_rfl⟩ (by rw [supNorm_zero]; exact zero_le_one)
        rw [bddC0_zero hΛp_bdd] at this; linarith
      have htot := hpos_norm Λp hΛp_bdd (fun h hh => (hpos_both h hh).2.1)
        (TINT_PRO_00075_opNorm T Λ - TINT_PRO_00075_opNorm T Λm) hnn2
        (fun h₁ hh₁ h1_le => by linarith [hstep1 h₁ hh₁ h1_le])
      linarith
  -- (3) Minimalidad
  have hmin : ∀ Φ₁ Φ₂ : (X → ℝ) → ℝ,
      TINT_PRO_00075_IsBoundedC0Functional T Φ₁ →
      TINT_PRO_00075_IsBoundedC0Functional T Φ₂ →
      (∀ h, TINT_DEF_00062_IsC0Pos T h → 0 ≤ Φ₁ h) →
      (∀ h, TINT_DEF_00062_IsC0Pos T h → 0 ≤ Φ₂ h) →
      (∀ f, TINT_DEF_00062_IsC0 T f → Λ f = Φ₁ f - Φ₂ f) →
      ∀ h, TINT_DEF_00062_IsC0Pos T h → Λp h ≤ Φ₁ h ∧ Λm h ≤ Φ₂ h := by
    intro Φ₁ Φ₂ hΦ₁ hΦ₂ hΦ₁p hΦ₂p hdiff h hh
    have h1 : Λp h ≤ Φ₁ h := by
      rw [hΛp_cone h hh]
      refine csSup_le ⟨0, fun _ => 0, c0_zero T, fun x => ⟨le_rfl, hh.2 x⟩, (bddC0_zero hΛ).symm⟩ ?_
      rintro _ ⟨g, hg, hgh, rfl⟩
      rw [hdiff g hg]
      have h2 := hΦ₂p g ⟨hg, fun x => (hgh x).1⟩
      have h3 := hΦ₁p (fun x => h x - g x) ⟨c0_sub T hh.1 hg, fun x => sub_nonneg.mpr (hgh x).2⟩
      rw [bddC0_sub hΦ₁ hh.1 hg] at h3
      linarith
    refine ⟨h1, ?_⟩
    dsimp only [Λm, TINT_PRO_00075_negPartFunc]
    rw [hdiff h hh.1]; linarith
  exact ⟨hΛp_bdd, hΛm_bdd, hpos_both, fun f _ => by dsimp only [Λm, TINT_PRO_00075_negPartFunc]; ring, hnorm_eq, hmin⟩

/-! ### `TINT-THM-00089` (§16.6.4, `DC`): Espacio de Banach `M_r(X)` e isomorfismo isométrico `M_r(X) ≅ C_0(X)^*` -/

/-- `TINT-THM-00089`: Subespacio `M_r(X)` de medidas de Radon finitas con signo sobre `(X, ℬ(X))`. -/
abbrev TINT_THM_00089_MrSpace {X : Type*} (T : TINT_DEF_00060_TopSpace X) : Type _ :=
  { ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T) //
    TINT_DEF_00061_IsSignedRadon T ν }

/-- `TINT-THM-00089`: Operador de Riesz `Φ(ν)(f) := ∫_X f dν` sobre `C_0(X)`. -/
noncomputable def TINT_THM_00089_rieszOp {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (ν : TINT_THM_00089_MrSpace T) (f : X → ℝ) : ℝ :=
  TINT_DEF_00048_signedIntegral ν.1 (ofRealFun f)

/-- Auxiliar: toda medida de Borel finita `μ` que satisface sándwich `K ⊆ E ⊆ U` con `μ(U \ K) < ε`
es una medida de Radon positiva. -/
private lemma isRadon_of_sandwich {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hT : TINT_DEF_00060_IsHausdorff T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hfin : TINT_DEF_00020_IsFinite μ)
    (hsand : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, ∀ ε : ℝ, 0 < ε →
      ∃ K U : Set X, TINT_DEF_00060_IsCompact T K ∧ T.IsOpen U ∧ K ⊆ E ∧ E ⊆ U ∧
        μ (U \ K) < ofReal ε) :
    TINT_DEF_00061_IsRadonMeasure T μ := by
  refine ⟨fun K hKc => lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
      (isCompact_mem_borelSigmaTop T hT hKc) (TINT_DEF_00061_borelSigmaTop T).univ_mem
      (Set.subset_univ K)).2.1 hfin, ?_, ?_⟩
  · intro E hE
    have hEfin : μ E < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hE (TINT_DEF_00061_borelSigmaTop T).univ_mem
        (Set.subset_univ E)).2.1 hfin
    obtain ⟨rE, hrE, hEqE⟩ := (lt_posInf_iff_exists_finite (μ E)).mp hEfin
    refine le_antisymm ?_ ?_
    · refine le_nnInf ?_
      rintro _ ⟨U, hUo, hEU, rfl⟩
      exact (TINT_PRO_00026_mono_and_sdiff μ hE (isOpen_mem_borelSigmaTop T hUo) hEU).2.1
    · rw [hEqE]
      cases hI : TINT_PRO_00023_nnInf { s | ∃ U, T.IsOpen U ∧ E ⊆ U ∧ s = μ U } with
      | posInf =>
        obtain ⟨_, U, _, hUo, _, hEU, _⟩ := hsand E hE 1 zero_lt_one
        have hUfin : μ U < posInf :=
          lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ (isOpen_mem_borelSigmaTop T hUo)
            (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ U)).2.1 hfin
        have hle : TINT_PRO_00023_nnInf { s | ∃ U, T.IsOpen U ∧ E ⊆ U ∧ s = μ U } ≤ μ U :=
          nnInf_le ⟨U, hUo, hEU, rfl⟩
        rw [hI] at hle; exact False.elim (not_lt_of_ge hle hUfin)
      | finite rI hrI =>
        show rI ≤ rE
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨K, U, hKc, hUo, hKE, hEU, hUK_lt⟩ := hsand E hE ε hε
        have hUE_lt : μ (U \ E) < ofReal ε :=
          lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUo) hE)
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUo)
              (isCompact_mem_borelSigmaTop T hT hKc))
            (Set.sdiff_subset_sdiff_right hKE)).2.1 hUK_lt
        have hUeq : μ U = μ E + μ (U \ E) := by
          have hun : E ∪ (U \ E) = U := Set.union_sdiff_cancel hEU
          conv_lhs => rw [← hun]
          exact TINT_PRO_00026_union_disjoint μ hE
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUo) hE)
            disjoint_sdiff_self_right
        have hle : finite rI hrI ≤ μ E + μ (U \ E) := by
          rw [← hI, ← hUeq]; exact nnInf_le ⟨U, hUo, hEU, rfl⟩
        have hle2 : finite rI hrI ≤ finite rE hrE + ofReal ε :=
          hle.trans (by rw [hEqE]; exact add_le_add' le_rfl (le_of_lt hUE_lt))
        rw [ofReal_of_nonneg (le_of_lt hε), finite_add_finite] at hle2
        exact hle2
  · intro U hUo
    have hUm := isOpen_mem_borelSigmaTop T hUo
    have hUfin : μ U < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hUm (TINT_DEF_00061_borelSigmaTop T).univ_mem
        (Set.subset_univ U)).2.1 hfin
    obtain ⟨rU, hrU, hEqU⟩ := (lt_posInf_iff_exists_finite (μ U)).mp hUfin
    refine le_antisymm ?_ ?_
    · rw [hEqU]
      cases hS : TINT_PRO_00023_nnSup { s | ∃ K, TINT_DEF_00060_IsCompact T K ∧ K ⊆ U ∧ s = μ K } with
      | posInf => exact le_posInf _
      | finite rS hrS =>
        show rU ≤ rS
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨K, W, hKc, hWo, hKU, hUW, hWK_lt⟩ := hsand U hUm ε hε
        have hUK_lt : μ (U \ K) < ofReal ε :=
          lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hUm (isCompact_mem_borelSigmaTop T hT hKc))
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hWo)
              (isCompact_mem_borelSigmaTop T hT hKc))
            (Set.sdiff_subset_sdiff_left hUW)).2.1 hWK_lt
        have hUeq : μ U = μ K + μ (U \ K) := by
          have hun : K ∪ (U \ K) = U := Set.union_sdiff_cancel hKU
          conv_lhs => rw [← hun]
          exact TINT_PRO_00026_union_disjoint μ (isCompact_mem_borelSigmaTop T hT hKc)
            ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hUm (isCompact_mem_borelSigmaTop T hT hKc))
            disjoint_sdiff_self_right
        have hK_le : μ K ≤ finite rS hrS := by rw [← hS]; exact le_nnSup ⟨K, hKc, hKU, rfl⟩
        have htot : finite rU hrU ≤ finite rS hrS + ofReal ε := by
          rw [← hEqU, hUeq]; exact add_le_add' hK_le (le_of_lt hUK_lt)
        rw [ofReal_of_nonneg (le_of_lt hε), finite_add_finite] at htot
        exact htot
    · refine nnSup_le ?_
      rintro _ ⟨K, hKc, hKU, rfl⟩
      exact (TINT_PRO_00026_mono_and_sdiff μ (isCompact_mem_borelSigmaTop T hT hKc) hUm hKU).2.1

/-- Auxiliar: medida con signo finita construida a partir de la diferencia de dos medidas positivas
finitas `μ₁, μ₂`. -/
private noncomputable def diffMeasureFS {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ₁ μ₂ : TINT_DEF_00020_Measure M)
    (h1 : TINT_DEF_00020_IsFinite μ₁) (h2 : TINT_DEF_00020_IsFinite μ₂) :
    TINT_DEF_00048_FiniteSignedSpace M := by
  classical
  have h1E : ∀ E ∈ M.sets, μ₁ E < posInf := fun E hE =>
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₁ hE M.univ_mem (Set.subset_univ E)).2.1 h1
  have h2E : ∀ E ∈ M.sets, μ₂ E < posInf := fun E hE =>
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₂ hE M.univ_mem (Set.subset_univ E)).2.1 h2
  refine mkFiniteSigned
    (fun E => if E ∈ M.sets then (μ₁ E).toReal - (μ₂ E).toReal else 0)
    (by rw [if_pos M.empty_mem, μ₁.empty, μ₂.empty]; simp [zero_def])
    (fun E hE => if_neg hE)
    (fun E hE hdisj => ?_)
  have hUm : (⋃ n, E n) ∈ M.sets := M.iUnion_mem E hE
  rw [if_pos hUm]
  have h1sum : HasSum (fun n => (μ₁ (E n)).toReal) (μ₁ (⋃ n, E n)).toReal := by
    have hEq := μ₁.iUnion_disjoint E hE hdisj
    have hfinU : TINT_DEF_00016_extSeries (fun n => μ₁ (E n)) < posInf := by
      rw [← hEq]; exact h1E _ hUm
    have h := hasSum_toReal_of_extSeries_fin hfinU
    rwa [← hEq] at h
  have h2sum : HasSum (fun n => (μ₂ (E n)).toReal) (μ₂ (⋃ n, E n)).toReal := by
    have hEq := μ₂.iUnion_disjoint E hE hdisj
    have hfinU : TINT_DEF_00016_extSeries (fun n => μ₂ (E n)) < posInf := by
      rw [← hEq]; exact h2E _ hUm
    have h := hasSum_toReal_of_extSeries_fin hfinU
    rwa [← hEq] at h
  have hdiff := h1sum.sub h2sum
  have hEq_fun : (fun n => if E n ∈ M.sets then (μ₁ (E n)).toReal - (μ₂ (E n)).toReal else 0) =
      fun n => (μ₁ (E n)).toReal - (μ₂ (E n)).toReal := funext fun n => if_pos (hE n)
  have hEq_abs : (fun n => |if E n ∈ M.sets then (μ₁ (E n)).toReal - (μ₂ (E n)).toReal else 0|) =
      fun n => |(μ₁ (E n)).toReal - (μ₂ (E n)).toReal| := funext fun n => by rw [if_pos (hE n)]
  rw [hEq_abs, hEq_fun]
  have habs_sum : Summable (fun n => |(μ₁ (E n)).toReal - (μ₂ (E n)).toReal|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun n => (abs_sub _ _).trans (by
        rw [abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _),
          abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _)]))
      (h1sum.summable.add h2sum.summable)
  exact ⟨habs_sum, hdiff⟩

private lemma diffMeasureFS_apply {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ₁ μ₂ : TINT_DEF_00020_Measure M)
    (h1 : TINT_DEF_00020_IsFinite μ₁) (h2 : TINT_DEF_00020_IsFinite μ₂)
    {E : Set X} (hE : E ∈ M.sets) :
    (diffMeasureFS μ₁ μ₂ h1 h2).toSigned E = .finite ((μ₁ E).toReal - (μ₂ E).toReal) := by
  classical
  dsimp only [diffMeasureFS, mkFiniteSigned]
  exact congrArg TINT_DEF_00015_ExtReal.finite (if_pos hE)

private lemma diffMeasureFS_jordan_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ₁ μ₂ : TINT_DEF_00020_Measure M)
    (h1 : TINT_DEF_00020_IsFinite μ₁) (h2 : TINT_DEF_00020_IsFinite μ₂) :
    ∀ E ∈ M.sets,
      TINT_DEF_00048_posVarMeasure (diffMeasureFS μ₁ μ₂ h1 h2).toSigned E ≤ μ₁ E ∧
      TINT_DEF_00048_negVarMeasure (diffMeasureFS μ₁ μ₂ h1 h2).toSigned E ≤ μ₂ E := by
  have hj := (TINT_THM_00060_jordan_decomposition (diffMeasureFS μ₁ μ₂ h1 h2).toSigned).2.2.2.2.2.2.1 μ₁ μ₂ h2
  refine (hj fun E hE => Or.inr ?_).1
  have h1E : μ₁ E < posInf :=
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₁ hE M.univ_mem (Set.subset_univ E)).2.1 h1
  have h2E : μ₂ E < posInf :=
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₂ hE M.univ_mem (Set.subset_univ E)).2.1 h2
  obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite (μ₁ E)).mp h1E
  obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite (μ₂ E)).mp h2E
  refine ⟨r1, r2, hr1, hr2, hEq1, hEq2, ?_⟩
  rw [diffMeasureFS_apply μ₁ μ₂ h1 h2 hE, hEq1, hEq2]; rfl

/-- Auxiliar: `|α ν₁ + β ν₂|(E) ≤ |α| |ν₁|(E) + |β| |ν₂|(E)`. -/
private lemma totalVar_linear_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν₁ ν₂ : TINT_DEF_00048_FiniteSignedSpace M) (α β : ℝ) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00048_totalVarMeasure (addFS (smulFS α ν₁) (smulFS β ν₂)).toSigned E ≤
      ofReal |α| * TINT_DEF_00048_totalVarMeasure ν₁.toSigned E +
      ofReal |β| * TINT_DEF_00048_totalVarMeasure ν₂.toSigned E := by
  rw [tv_eq_nnSup_real (addFS (smulFS α ν₁) (smulFS β ν₂)) hE]
  refine nnSup_le ?_
  rintro _ ⟨m, P, hP, rfl⟩
  have h1 : ofReal (∑ i : Fin m, |fval ν₁ (P i)|) ≤ TINT_DEF_00048_totalVarMeasure ν₁.toSigned E := by
    rw [tv_eq_nnSup_real ν₁ hE]; exact le_nnSup ⟨m, P, hP, rfl⟩
  have h2 : ofReal (∑ i : Fin m, |fval ν₂ (P i)|) ≤ TINT_DEF_00048_totalVarMeasure ν₂.toSigned E := by
    rw [tv_eq_nnSup_real ν₂ hE]; exact le_nnSup ⟨m, P, hP, rfl⟩
  have hsum_le : ∑ i : Fin m, |fval (addFS (smulFS α ν₁) (smulFS β ν₂)) (P i)| ≤
      |α| * (∑ i : Fin m, |fval ν₁ (P i)|) + |β| * (∑ i : Fin m, |fval ν₂ (P i)|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    change |α * fval ν₁ (P i) + β * fval ν₂ (P i)| ≤ _
    simpa [abs_mul] using abs_add_le (α * fval ν₁ (P i)) (β * fval ν₂ (P i))
  have hnn1 : 0 ≤ ∑ i : Fin m, |fval ν₁ (P i)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn2 : 0 ≤ ∑ i : Fin m, |fval ν₂ (P i)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle0 : ofReal (∑ i : Fin m, |fval (addFS (smulFS α ν₁) (smulFS β ν₂)) (P i)|) ≤
      ofReal |α| * ofReal (∑ i : Fin m, |fval ν₁ (P i)|) +
      ofReal |β| * ofReal (∑ i : Fin m, |fval ν₂ (P i)|) := by
    rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      ofReal_of_nonneg (abs_nonneg α), ofReal_of_nonneg hnn1,
      ofReal_of_nonneg (abs_nonneg β), ofReal_of_nonneg hnn2,
      finite_mul_finite, finite_mul_finite, finite_add_finite]
    exact hsum_le
  exact hle0.trans (add_le_add' (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2))

/-- `TINT-THM-00089` (Parte 1, `DC`): Caracterización de `M_r(X)` por sus variaciones de Jordan
y carácter de subespacio vectorial cerrado (luego espacio de Banach) en `M(X, ℬ(X))`. -/
theorem TINT_THM_00089_Mr_banach_and_jordan_char {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T) :
    -- (1a) `ν ∈ M_r(X) ↔ ν^+ y ν^- son medidas de Radon positivas finitas`
    (∀ ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
      TINT_DEF_00061_IsSignedRadon T ν ↔
        (TINT_DEF_00061_IsRadonMeasure T (TINT_DEF_00048_posVarMeasure ν.toSigned) ∧
          TINT_DEF_00061_IsRadonMeasure T (TINT_DEF_00048_negVarMeasure ν.toSigned))) ∧
    -- (1b) `M_r(X)` es subespacio vectorial de `M(X, ℬ(X))`
    TINT_DEF_00061_IsSignedRadon T (zeroFS (TINT_DEF_00061_borelSigmaTop T)) ∧
    (∀ ν₁ ν₂ : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
      TINT_DEF_00061_IsSignedRadon T ν₁ → TINT_DEF_00061_IsSignedRadon T ν₂ →
      ∀ α β : ℝ, TINT_DEF_00061_IsSignedRadon T (addFS (smulFS α ν₁) (smulFS β ν₂))) ∧
    -- (1c) `M_r(X)` es cerrado en `(M(X, ℬ(X)), ‖·‖_TV)` (y por tanto completo de Banach)
    TINT_DEF_00035_IsClosedSet (TINT_PRO_00054_finiteSigned_normedSpace (TINT_DEF_00061_borelSigmaTop T))
      { ν | TINT_DEF_00061_IsSignedRadon T ν } := by
  have hchar : ∀ ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
      TINT_DEF_00061_IsSignedRadon T ν ↔
        (TINT_DEF_00061_IsRadonMeasure T (TINT_DEF_00048_posVarMeasure ν.toSigned) ∧
          TINT_DEF_00061_IsRadonMeasure T (TINT_DEF_00048_negVarMeasure ν.toSigned)) := by
    intro ν
    have hfin_tv : TINT_DEF_00020_IsFinite (TINT_DEF_00048_totalVarMeasure ν.toSigned) :=
      (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.2.2.1.mp ν.isFinite
    have hfin_p : TINT_DEF_00020_IsFinite (TINT_DEF_00048_posVarMeasure ν.toSigned) :=
      lt_of_le_of_lt (le_add_right _ _) hfin_tv
    have hfin_n : TINT_DEF_00020_IsFinite (TINT_DEF_00048_negVarMeasure ν.toSigned) :=
      (TINT_THM_00060_jordan_decomposition ν.toSigned).2.1
    constructor
    · intro hR
      have hsand : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, ∀ ε : ℝ, 0 < ε →
          ∃ K U : Set X, TINT_DEF_00060_IsCompact T K ∧ T.IsOpen U ∧ K ⊆ E ∧ E ⊆ U ∧
            TINT_DEF_00048_totalVarMeasure ν.toSigned (U \ K) < ofReal ε := fun E hE ε hε =>
        ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH _ hR).1 E hE
          (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hE (TINT_DEF_00061_borelSigmaTop T).univ_mem
            (Set.subset_univ E)).2.1 hfin_tv)).2 ε hε
      refine ⟨isRadon_of_sandwich T hLCH.1 _ hfin_p fun E hE ε hε => ?_,
              isRadon_of_sandwich T hLCH.1 _ hfin_n fun E hE ε hε => ?_⟩
      · obtain ⟨K, U, hKc, hUo, hKE, hEU, hlt⟩ := hsand E hE ε hε
        exact ⟨K, U, hKc, hUo, hKE, hEU, lt_of_le_of_lt (le_add_right _ _) hlt⟩
      · obtain ⟨K, U, hKc, hUo, hKE, hEU, hlt⟩ := hsand E hE ε hε
        exact ⟨K, U, hKc, hUo, hKE, hEU, lt_of_le_of_lt (le_add_left _ _) hlt⟩
    · rintro ⟨hRp, hRn⟩
      refine isRadon_of_sandwich T hLCH.1 _ hfin_tv fun E hE ε hε => ?_
      have hEp : TINT_DEF_00048_posVarMeasure ν.toSigned E < posInf :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hE (TINT_DEF_00061_borelSigmaTop T).univ_mem
          (Set.subset_univ E)).2.1 hfin_p
      have hEn : TINT_DEF_00048_negVarMeasure ν.toSigned E < posInf :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hE (TINT_DEF_00061_borelSigmaTop T).univ_mem
          (Set.subset_univ E)).2.1 hfin_n
      obtain ⟨Kp, Up, hKpc, hUpo, hKpE, hEUp, hltp⟩ :=
        ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH _ hRp).1 E hE hEp).2 (ε / 2) (half_pos hε)
      obtain ⟨Kn, Un, hKnc, hUno, hKnE, hEUn, hltn⟩ :=
        ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH _ hRn).1 E hE hEn).2 (ε / 2) (half_pos hε)
      refine ⟨Kp ∪ Kn, Up ∩ Un, isCompact_union T hKpc hKnc, T.isOpen_inter hUpo hUno,
        Set.union_subset hKpE hKnE, Set.subset_inter hEUp hEUn, ?_⟩
      have hsub1 : (Up ∩ Un) \ (Kp ∪ Kn) ⊆ Up \ Kp := fun x ⟨⟨hx1, _⟩, hnot⟩ =>
        ⟨hx1, fun h => hnot (Or.inl h)⟩
      have hsub2 : (Up ∩ Un) \ (Kp ∪ Kn) ⊆ Un \ Kn := fun x ⟨⟨_, hx2⟩, hnot⟩ =>
        ⟨hx2, fun h => hnot (Or.inr h)⟩
      have hm0 := (TINT_DEF_00061_borelSigmaTop T).sdiff_mem
        (isOpen_mem_borelSigmaTop T (T.isOpen_inter hUpo hUno))
        (isCompact_mem_borelSigmaTop T hLCH.1 (isCompact_union T hKpc hKnc))
      have h1 := lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hm0
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUpo)
          (isCompact_mem_borelSigmaTop T hLCH.1 hKpc)) hsub1).2.1 hltp
      have h2 := lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hm0
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hUno)
          (isCompact_mem_borelSigmaTop T hLCH.1 hKnc)) hsub2).2.1 hltn
      obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp
        (lt_trans h1 (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
      obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp
        (lt_trans h2 (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
      have hr1_lt : r1 < ε / 2 := by rw [hEq1, ofReal_of_nonneg (by linarith)] at h1; exact h1
      have hr2_lt : r2 < ε / 2 := by rw [hEq2, ofReal_of_nonneg (by linarith)] at h2; exact h2
      change TINT_DEF_00048_posVarMeasure ν.toSigned _ + TINT_DEF_00048_negVarMeasure ν.toSigned _ < ofReal ε
      rw [hEq1, hEq2, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
      show r1 + r2 < ε; linarith
  have hzero : TINT_DEF_00061_IsSignedRadon T (zeroFS (TINT_DEF_00061_borelSigmaTop T)) := by
    have hfin0 : TINT_DEF_00020_IsFinite (TINT_DEF_00048_totalVarMeasure (zeroFS (TINT_DEF_00061_borelSigmaTop T)).toSigned) :=
      (TINT_THM_00060_jordan_decomposition _).2.2.2.2.1.mp (zeroFS _).isFinite
    refine isRadon_of_sandwich T hLCH.1 _ hfin0 fun E hE ε hε => ?_
    refine ⟨∅, Set.univ, isCompact_empty T, T.isOpen_univ, Set.empty_subset E, Set.subset_univ E, ?_⟩
    have h0 : TINT_DEF_00048_totalVarMeasure (zeroFS (TINT_DEF_00061_borelSigmaTop T)).toSigned Set.univ = 0 := by
      have htv0 : TINT_DEF_00048_tvNorm (zeroFS (TINT_DEF_00061_borelSigmaTop T)) = 0 :=
        ((TINT_PRO_00054_finiteSigned_normedSpace _).norm_eq_zero_iff _).mpr rfl
      rw [tvNorm_finite, zero_def]
      exact ext_finite htv0
    have hle := (TINT_PRO_00026_mono_and_sdiff
      (TINT_DEF_00048_totalVarMeasure (zeroFS (TINT_DEF_00061_borelSigmaTop T)).toSigned)
      ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (TINT_DEF_00061_borelSigmaTop T).univ_mem
        (TINT_DEF_00061_borelSigmaTop T).empty_mem)
      (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ _)).2.1
    rw [h0] at hle
    exact lt_of_le_of_lt hle (by rw [ofReal_of_nonneg (le_of_lt hε), zero_def]; exact hε)
  have hlin : ∀ ν₁ ν₂ : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
      TINT_DEF_00061_IsSignedRadon T ν₁ → TINT_DEF_00061_IsSignedRadon T ν₂ →
      ∀ α β : ℝ, TINT_DEF_00061_IsSignedRadon T (addFS (smulFS α ν₁) (smulFS β ν₂)) := by
    intro ν₁ ν₂ hR₁ hR₂ α β
    have hfin := (TINT_THM_00060_jordan_decomposition (addFS (smulFS α ν₁) (smulFS β ν₂)).toSigned).2.2.2.2.1.mp
      (addFS (smulFS α ν₁) (smulFS β ν₂)).isFinite
    refine isRadon_of_sandwich T hLCH.1 _ hfin fun E hE ε hε => ?_
    have hfin1 := (TINT_THM_00060_jordan_decomposition ν₁.toSigned).2.2.2.2.1.mp ν₁.isFinite
    have hfin2 := (TINT_THM_00060_jordan_decomposition ν₂.toSigned).2.2.2.2.1.mp ν₂.isFinite
    have hE1 : TINT_DEF_00048_totalVarMeasure ν₁.toSigned E < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hE (TINT_DEF_00061_borelSigmaTop T).univ_mem
        (Set.subset_univ E)).2.1 hfin1
    have hE2 : TINT_DEF_00048_totalVarMeasure ν₂.toSigned E < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hE (TINT_DEF_00061_borelSigmaTop T).univ_mem
        (Set.subset_univ E)).2.1 hfin2
    let δ₁ := ε / (2 * (|α| + 1))
    let δ₂ := ε / (2 * (|β| + 1))
    have hδ₁ : 0 < δ₁ := div_pos hε (by linarith [abs_nonneg α])
    have hδ₂ : 0 < δ₂ := div_pos hε (by linarith [abs_nonneg β])
    obtain ⟨K₁, U₁, hK₁c, hU₁o, hK₁E, hEU₁, hlt1⟩ :=
      ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH _ hR₁).1 E hE hE1).2 δ₁ hδ₁
    obtain ⟨K₂, U₂, hK₂c, hU₂o, hK₂E, hEU₂, hlt2⟩ :=
      ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH _ hR₂).1 E hE hE2).2 δ₂ hδ₂
    refine ⟨K₁ ∪ K₂, U₁ ∩ U₂, isCompact_union T hK₁c hK₂c, T.isOpen_inter hU₁o hU₂o,
      Set.union_subset hK₁E hK₂E, Set.subset_inter hEU₁ hEU₂, ?_⟩
    have hm0 := (TINT_DEF_00061_borelSigmaTop T).sdiff_mem
      (isOpen_mem_borelSigmaTop T (T.isOpen_inter hU₁o hU₂o))
      (isCompact_mem_borelSigmaTop T hLCH.1 (isCompact_union T hK₁c hK₂c))
    have hsub1 : (U₁ ∩ U₂) \ (K₁ ∪ K₂) ⊆ U₁ \ K₁ := fun x ⟨⟨hx1, _⟩, hnot⟩ => ⟨hx1, fun h => hnot (Or.inl h)⟩
    have hsub2 : (U₁ ∩ U₂) \ (K₁ ∪ K₂) ⊆ U₂ \ K₂ := fun x ⟨⟨_, hx2⟩, hnot⟩ => ⟨hx2, fun h => hnot (Or.inr h)⟩
    have hle_tv := totalVar_linear_le ν₁ ν₂ α β hm0
    have h1 := lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hm0
      ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hU₁o)
        (isCompact_mem_borelSigmaTop T hLCH.1 hK₁c)) hsub1).2.1 hlt1
    have h2 := lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hm0
      ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hU₂o)
        (isCompact_mem_borelSigmaTop T hLCH.1 hK₂c)) hsub2).2.1 hlt2
    obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp
      (lt_trans h1 (by rw [ofReal_of_nonneg (le_of_lt hδ₁)]; exact finite_lt_posInf _ _))
    obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp
      (lt_trans h2 (by rw [ofReal_of_nonneg (le_of_lt hδ₂)]; exact finite_lt_posInf _ _))
    have hr1_lt : r1 < δ₁ := by rw [hEq1, ofReal_of_nonneg (le_of_lt hδ₁)] at h1; exact h1
    have hr2_lt : r2 < δ₂ := by rw [hEq2, ofReal_of_nonneg (le_of_lt hδ₂)] at h2; exact h2
    refine lt_of_le_of_lt hle_tv ?_
    rw [hEq1, hEq2, ofReal_of_nonneg (abs_nonneg α), ofReal_of_nonneg (abs_nonneg β),
      finite_mul_finite, finite_mul_finite, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
    show |α| * r1 + |β| * r2 < ε
    have hA : |α| * r1 < ε / 2 := by
      have hA1 : |α| * r1 ≤ |α| * δ₁ := mul_le_mul_of_nonneg_left (le_of_lt hr1_lt) (abs_nonneg α)
      have hA2 : |α| * δ₁ < ε / 2 := by
        dsimp only [δ₁]; rw [mul_div_assoc', div_lt_iff₀ (by linarith [abs_nonneg α])]
        nlinarith [abs_nonneg α]
      linarith
    have hB : |β| * r2 < ε / 2 := by
      have hB1 : |β| * r2 ≤ |β| * δ₂ := mul_le_mul_of_nonneg_left (le_of_lt hr2_lt) (abs_nonneg β)
      have hB2 : |β| * δ₂ < ε / 2 := by
        dsimp only [δ₂]; rw [mul_div_assoc', div_lt_iff₀ (by linarith [abs_nonneg β])]
        nlinarith [abs_nonneg β]
      linarith
    linarith
  have hclosed : TINT_DEF_00035_IsClosedSet
      (TINT_PRO_00054_finiteSigned_normedSpace (TINT_DEF_00061_borelSigmaTop T))
      { ν | TINT_DEF_00061_IsSignedRadon T ν } := by
    intro u hu ν hlim
    have hfin := (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.2.2.1.mp ν.isFinite
    refine isRadon_of_sandwich T hLCH.1 _ hfin fun E hE ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 3) (by linarith)
    have hdN : TINT_DEF_00048_tvNorm (addFS (u N) (negFS ν)) < ε / 3 := by
      have hd := hN N le_rfl
      rw [Real.dist_eq, sub_zero] at hd
      have hnn : 0 ≤ TINT_DEF_00048_tvNorm (addFS (u N) (negFS ν)) :=
        TINT_DEF_00015_NNExtReal.toReal_nonneg _
      change |TINT_DEF_00048_tvNorm (addFS (u N) (negFS ν))| < ε / 3 at hd
      rwa [abs_of_nonneg hnn] at hd
    have hfinN := (TINT_THM_00060_jordan_decomposition (u N).toSigned).2.2.2.2.1.mp (u N).isFinite
    have hEN : TINT_DEF_00048_totalVarMeasure (u N).toSigned E < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hE (TINT_DEF_00061_borelSigmaTop T).univ_mem
        (Set.subset_univ E)).2.1 hfinN
    obtain ⟨K, U, hKc, hUo, hKE, hEU, hltN⟩ :=
      ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH _ (hu N)).1 E hE hEN).2
        (ε / 3) (by linarith)
    refine ⟨K, U, hKc, hUo, hKE, hEU, ?_⟩
    have hmUK := (TINT_DEF_00061_borelSigmaTop T).sdiff_mem
      (isOpen_mem_borelSigmaTop T hUo) (isCompact_mem_borelSigmaTop T hLCH.1 hKc)
    have hEqν : ν = addFS (smulFS 1 (u N)) (smulFS (-1) (addFS (u N) (negFS ν))) := by
      refine finiteSigned_ext fun A _ => ?_
      show ν.toSigned A = TINT_DEF_00015_ExtReal.finite _
      rw [fval_spec ν A]; congr 1
      change fval ν A = 1 * fval (u N) A + (-1) * (fval (u N) A + -fval ν A)
      ring
    have htv_le : TINT_DEF_00048_totalVarMeasure ν.toSigned (U \ K) ≤
        TINT_DEF_00048_totalVarMeasure (u N).toSigned (U \ K) +
        TINT_DEF_00048_totalVarMeasure (addFS (u N) (negFS ν)).toSigned Set.univ := by
      conv_lhs => rw [hEqν]
      refine (totalVar_linear_le (u N) (addFS (u N) (negFS ν)) 1 (-1) hmUK).trans ?_
      rw [abs_one, abs_neg, abs_one, ofReal_of_nonneg zero_le_one]
      have h1 : finite 1 zero_le_one = 1 := rfl
      rw [h1, one_mul, one_mul]
      exact add_le_add' le_rfl (TINT_PRO_00026_mono_and_sdiff _ hmUK
        (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ _)).2.1
    obtain ⟨rN, hrN, hEqN⟩ := (lt_posInf_iff_exists_finite _).mp
      (lt_trans hltN (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
    have hrN_lt : rN < ε / 3 := by rw [hEqN, ofReal_of_nonneg (by linarith)] at hltN; exact hltN
    refine lt_of_le_of_lt htv_le ?_
    rw [hEqN, tvNorm_finite (addFS (u N) (negFS ν)), finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
    show rN + TINT_DEF_00048_tvNorm (addFS (u N) (negFS ν)) < ε; linarith
  exact ⟨hchar, hzero, hlin, hclosed⟩

/-- Auxiliar: toda `f ∈ C_0(X)` pertenece a `ℒ¹(|ν|)` para cualquier `ν ∈ M(X, ℬ(X))`. -/
private lemma c0_l1Integrable_finiteMeasure {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hfin : TINT_DEF_00020_IsFinite μ) {f : X → ℝ} (hf : TINT_DEF_00062_IsC0 T f) :
    L1IntegrableR μ f := by
  rw [L1IntegrableR, TINT_DEF_00028_l1Integrable_iff_abs]
  refine ⟨fun a => isOpen_mem_borelSigmaTop T (hf.1 _ (isRealOpen_Ioi a)), ?_⟩
  have hdom : ∀ x, extAbs (ofRealFun f x) ≤
      ofReal (TINT_DEF_00062_supNorm f) * TINT_DEF_00024_nnIndicator Set.univ x := fun x => by
    dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite]
    unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_univ x), mul_one,
      ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (supNorm_nonneg f)]
    exact abs_le_supNorm T hf x
  have hle := (TINT_PRO_00032_mono_homog_null μ _ _).1 hdom
  rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator Set.univ) (fun _ => 0)).2.2.1 _ (supNorm_nonneg f),
    nnIntegral_nnIndicator_eq μ (TINT_DEF_00061_borelSigmaTop T).univ_mem] at hle
  obtain ⟨rU, hrU, hEqU⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  rw [hEqU, ofReal_of_nonneg (supNorm_nonneg f), finite_mul_finite] at hle
  exact lt_of_le_of_lt hle (finite_lt_posInf _ _)

/-- Auxiliar: integral de `1_A` respecto de `μ` positiva finita coincide con `(μ A).toReal`. -/
private lemma l1IntegralR_indicator_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (hfin : TINT_DEF_00020_IsFinite μ) {A : Set X} (hA : A ∈ M.sets) :
    L1IntegrableR μ (TINT_DEF_00024_indicator A) ∧
    l1IntegralR μ (TINT_DEF_00024_indicator A) = (μ A).toReal := by
  have hnn : ∀ x, 0 ≤ TINT_DEF_00024_indicator A x := fun x => by
    unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num
  have hEq : (fun x => ofReal (TINT_DEF_00024_indicator A x)) = TINT_DEF_00024_nnIndicator A := by
    funext x; unfold TINT_DEF_00024_indicator TINT_DEF_00024_nnIndicator
    split_ifs
    · rw [ofReal_of_nonneg zero_le_one]; rfl
    · rw [ofReal_of_nonneg le_rfl]; rfl
  have hL1 : L1IntegrableR μ (TINT_DEF_00024_indicator A) := by
    rw [L1IntegrableR, TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨realMeasurable_indicator hA, ?_⟩
    have hAbs : (fun x => extAbs (ofRealFun (TINT_DEF_00024_indicator A) x)) = TINT_DEF_00024_nnIndicator A := by
      funext x; dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite, abs_of_nonneg (hnn x)]
      exact congrFun hEq x
    rw [hAbs, nnIntegral_nnIndicator_eq μ hA]
    exact lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hA M.univ_mem (Set.subset_univ A)).2.1 hfin
  refine ⟨hL1, ?_⟩
  have h := l1IntegralR_eq_nnIntegral_toReal_of_nonneg μ hL1 hnn
  rw [hEq, nnIntegral_nnIndicator_eq μ hA] at h
  have hAfin : μ A < posInf :=
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hA M.univ_mem (Set.subset_univ A)).2.1 hfin
  obtain ⟨rA, hrA, hEqA⟩ := (lt_posInf_iff_exists_finite _).mp hAfin
  rw [hEqA] at h ⊢
  have hnn_int : 0 ≤ l1IntegralR μ (TINT_DEF_00024_indicator A) := by
    rw [l1IntegralR_of_nonneg μ hnn]; exact TINT_DEF_00015_NNExtReal.toReal_nonneg _
  rw [ofReal_of_nonneg hnn_int] at h
  exact finite.inj h

/-- Auxiliar: integral con signo de `1_A` coincide con `fval ν A`. -/
private lemma signedIntegral_indicator_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) {A : Set X} (hA : A ∈ M.sets) :
    TINT_DEF_00048_signedIntegral ν (ofRealFun (TINT_DEF_00024_indicator A)) = fval ν A := by
  have hfin_tv := (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.2.2.1.mp ν.isFinite
  have hfin_p : TINT_DEF_00020_IsFinite (TINT_DEF_00048_posVarMeasure ν.toSigned) :=
    lt_of_le_of_lt (le_add_right _ _) hfin_tv
  have hfin_n : TINT_DEF_00020_IsFinite (TINT_DEF_00048_negVarMeasure ν.toSigned) :=
    (TINT_THM_00060_jordan_decomposition ν.toSigned).2.1
  unfold TINT_DEF_00048_signedIntegral
  change l1IntegralR (TINT_DEF_00048_posVarMeasure ν.toSigned) (TINT_DEF_00024_indicator A) -
    l1IntegralR (TINT_DEF_00048_negVarMeasure ν.toSigned) (TINT_DEF_00024_indicator A) = fval ν A
  rw [(l1IntegralR_indicator_eq _ hfin_p hA).2, (l1IntegralR_indicator_eq _ hfin_n hA).2]
  rcases (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.1 A hA with ⟨hinf, _⟩ | ⟨p, n, hp, hn, hEqp, hEqn, hEqν⟩
  · have hlt : TINT_DEF_00048_posVarMeasure ν.toSigned A < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hA M.univ_mem (Set.subset_univ A)).2.1 hfin_p
    rw [hinf] at hlt; exact False.elim (lt_irrefl _ hlt)
  · rw [hEqp, hEqn]
    have hf := fval_spec ν A
    rw [hEqν] at hf
    change p - n = fval ν A
    exact TINT_DEF_00015_ExtReal.finite.inj hf

/-- `TINT-THM-00089` (Parte 2, `DC`, §16.6.4): Isomorfismo isométrico `Φ : M_r(X) ≅ C_0(X)^*`,
emparejando las descomposiciones de Jordan de medidas y de funcionales. -/
theorem TINT_THM_00089_riesz_markov_kakutani_C0 {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T) :
    -- (2a) `Φ(ν) ∈ C_0(X)^*` con isometría exacta `‖Φ(ν)‖ = ‖ν‖_TV`
    (∀ ν : TINT_THM_00089_MrSpace T,
      TINT_PRO_00075_IsBoundedC0Functional T (TINT_THM_00089_rieszOp T ν) ∧
      TINT_PRO_00075_opNorm T (TINT_THM_00089_rieszOp T ν) = TINT_DEF_00048_tvNorm ν.1) ∧
    -- (2b) Linealidad e inyectividad de `Φ`
    (∀ ν₁ ν₂ : TINT_THM_00089_MrSpace T, ∀ α β : ℝ,
      let νlin : TINT_THM_00089_MrSpace T :=
        ⟨addFS (smulFS α ν₁.1) (smulFS β ν₂.1),
          (TINT_THM_00089_Mr_banach_and_jordan_char T hLCH).2.2.1 ν₁.1 ν₂.1 ν₁.2 ν₂.2 α β⟩
      ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f →
        TINT_THM_00089_rieszOp T νlin f =
          α * TINT_THM_00089_rieszOp T ν₁ f + β * TINT_THM_00089_rieszOp T ν₂ f) ∧
    (∀ ν₁ ν₂ : TINT_THM_00089_MrSpace T,
      (∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f →
        TINT_THM_00089_rieszOp T ν₁ f = TINT_THM_00089_rieszOp T ν₂ f) → ν₁ = ν₂) ∧
    -- (2c) Sobreyectividad, unicidad y emparejamiento exacto de Jordan
    (∀ Λ : (X → ℝ) → ℝ, TINT_PRO_00075_IsBoundedC0Functional T Λ →
      ∃! ν : TINT_THM_00089_MrSpace T,
        (∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → TINT_THM_00089_rieszOp T ν f = Λ f) ∧
        TINT_DEF_00048_tvNorm ν.1 = TINT_PRO_00075_opNorm T Λ ∧
        (∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f →
          l1IntegralR (TINT_DEF_00048_posVarMeasure ν.1.toSigned) f =
            TINT_PRO_00075_posPartFunc T Λ f ∧
          l1IntegralR (TINT_DEF_00048_negVarMeasure ν.1.toSigned) f =
            TINT_PRO_00075_negPartFunc T Λ f)) := by
  have hMR := TINT_THM_00089_Mr_banach_and_jordan_char T hLCH
  -- Paso A: acotación e isometría de `Φ(ν)`
  have hbound_iso : ∀ ν : TINT_THM_00089_MrSpace T,
      TINT_PRO_00075_IsBoundedC0Functional T (TINT_THM_00089_rieszOp T ν) ∧
      TINT_PRO_00075_opNorm T (TINT_THM_00089_rieszOp T ν) = TINT_DEF_00048_tvNorm ν.1 := by
    intro ν
    have hfin_tv : TINT_DEF_00020_IsFinite (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) :=
      (TINT_THM_00060_jordan_decomposition ν.1.toSigned).2.2.2.2.1.mp ν.1.isFinite
    have hbdd : TINT_PRO_00075_IsBoundedC0Functional T (TINT_THM_00089_rieszOp T ν) := by
      refine ⟨fun f g hf hg α β => ?_, TINT_DEF_00048_tvNorm ν.1, TINT_DEF_00015_NNExtReal.toReal_nonneg _, fun f hf => ?_⟩
      · have hfL1 := c0_l1Integrable_finiteMeasure T _ hfin_tv hf
        have hgL1 := c0_l1Integrable_finiteMeasure T _ hfin_tv hg
        have hlin := TINT_PRO_00054_signedIntegral_props.1 ν.1 α β hfL1 hgL1
        have hEq : TINT_DEF_00028_l1Add (fun x => extSmul α (ofRealFun f x)) (fun x => extSmul β (ofRealFun g x)) =
            ofRealFun (fun x => α * f x + β * g x) := by
          funext x; unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure; rfl
        rw [hEq] at hlin; exact hlin
      · have hfL1 := c0_l1Integrable_finiteMeasure T _ hfin_tv hf
        have h1 := TINT_PRO_00054_signedIntegral_props.2.2 ν.1 hfL1
        have hdom : ∀ x, extAbs (ofRealFun f x) ≤
            ofReal (TINT_DEF_00062_supNorm f) * TINT_DEF_00024_nnIndicator Set.univ x := fun x => by
          dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite]
          unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_univ x), mul_one,
            ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (supNorm_nonneg f)]
          exact abs_le_supNorm T hf x
        have hle := (TINT_PRO_00032_mono_homog_null (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) _ _).1 hdom
        rw [(TINT_PRO_00032_mono_homog_null (TINT_DEF_00048_totalVarMeasure ν.1.toSigned)
            (TINT_DEF_00024_nnIndicator Set.univ) (fun _ => 0)).2.2.1 _ (supNorm_nonneg f),
          nnIntegral_nnIndicator_eq _ (TINT_DEF_00061_borelSigmaTop T).univ_mem, tvNorm_finite ν.1,
          ofReal_of_nonneg (supNorm_nonneg f), finite_mul_finite] at hle
        obtain ⟨rI, hrI, hEqI⟩ := (lt_posInf_iff_exists_finite _).mp
          (lt_of_le_of_lt hle (finite_lt_posInf _ _))
        rw [hEqI] at h1 hle
        have hleR : rI ≤ TINT_DEF_00062_supNorm f * TINT_DEF_00048_tvNorm ν.1 := hle
        change |TINT_THM_00089_rieszOp T ν f| ≤ rI at h1
        linarith
    refine ⟨hbdd, le_antisymm ?_ ?_⟩
    · refine opNorm_le_of_bound (TINT_DEF_00015_NNExtReal.toReal_nonneg _) fun f hf hf1 => ?_
      have h1 := hbdd.2
      -- Usamos directamente la desigualdad `|Φ(ν)(f)| ≤ ‖ν‖_TV * ‖f‖_∞ ≤ ‖ν‖_TV`
      have hfL1 := c0_l1Integrable_finiteMeasure T _ hfin_tv hf
      have h2 := TINT_PRO_00054_signedIntegral_props.2.2 ν.1 hfL1
      have hdom : ∀ x, extAbs (ofRealFun f x) ≤
          ofReal 1 * TINT_DEF_00024_nnIndicator Set.univ x := fun x => by
        dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite]
        unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_univ x), mul_one,
          ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg zero_le_one]
        exact (abs_le_supNorm T hf x).trans hf1
      have hle := (TINT_PRO_00032_mono_homog_null (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) _ _).1 hdom
      rw [(TINT_PRO_00032_mono_homog_null (TINT_DEF_00048_totalVarMeasure ν.1.toSigned)
          (TINT_DEF_00024_nnIndicator Set.univ) (fun _ => 0)).2.2.1 1 zero_le_one,
        nnIntegral_nnIndicator_eq _ (TINT_DEF_00061_borelSigmaTop T).univ_mem, tvNorm_finite ν.1,
        ofReal_of_nonneg zero_le_one, finite_mul_finite] at hle
      obtain ⟨rI, hrI, hEqI⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hle (finite_lt_posInf _ _))
      rw [hEqI] at h2 hle
      have hleR : rI ≤ 1 * TINT_DEF_00048_tvNorm ν.1 := hle
      change |TINT_THM_00089_rieszOp T ν f| ≤ rI at h2
      linarith
    · -- Isometría: `‖ν‖_TV ≤ ‖Φ(ν)‖` vía Hahn + regularidad interior de `|ν|` + Urysohn
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨⟨P, N, hPN⟩, _⟩ := TINT_THM_00059_hahn_decomposition ν.1.toSigned
      have hPm : P ∈ (TINT_DEF_00061_borelSigmaTop T).sets := hPN.1.1
      have hNm : N ∈ (TINT_DEF_00061_borelSigmaTop T).sets := hPN.2.1.1
      have hPfin : TINT_DEF_00048_totalVarMeasure ν.1.toSigned P < posInf :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hPm (TINT_DEF_00061_borelSigmaTop T).univ_mem
          (Set.subset_univ P)).2.1 hfin_tv
      have hNfin : TINT_DEF_00048_totalVarMeasure ν.1.toSigned N < posInf :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hNm (TINT_DEF_00061_borelSigmaTop T).univ_mem
          (Set.subset_univ N)).2.1 hfin_tv
      obtain ⟨K₁, _, hK₁c, _, hK₁P, _, hPK₁_lt0⟩ :=
        ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH _ ν.2).1 P hPm hPfin).2 (ε / 4) (by linarith)
      obtain ⟨K₂, _, hK₂c, _, hK₂N, _, hNK₂_lt0⟩ :=
        ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH _ ν.2).1 N hNm hNfin).2 (ε / 4) (by linarith)
      have hPK₁_lt : TINT_DEF_00048_totalVarMeasure ν.1.toSigned (P \ K₁) < ofReal (ε / 4) :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hPm (isCompact_mem_borelSigmaTop T hLCH.1 hK₁c))
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T ‹_›)
            (isCompact_mem_borelSigmaTop T hLCH.1 hK₁c))
          (Set.sdiff_subset_sdiff_left ‹_›)).2.1 hPK₁_lt0
      have hNK₂_lt : TINT_DEF_00048_totalVarMeasure ν.1.toSigned (N \ K₂) < ofReal (ε / 4) :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem hNm (isCompact_mem_borelSigmaTop T hLCH.1 hK₂c))
          ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T ‹_›)
            (isCompact_mem_borelSigmaTop T hLCH.1 hK₂c))
          (Set.sdiff_subset_sdiff_left ‹_›)).2.1 hNK₂_lt0
      have hKdisj : Disjoint K₁ K₂ := hPN.2.2.1.mono hK₁P hK₂N
      obtain ⟨U₁, U₂, hU₁o, hU₂o, hK₁U₁, hK₂U₂, hUdisj⟩ :=
        TINT_PRO_00070_separate_compacts T hLCH.1 hK₁c hK₂c hKdisj
      obtain ⟨f₁, hf₁K, hf₁U⟩ := TINT_LEM_00023_lch_urysohn T hLCH hK₁c hU₁o hK₁U₁
      obtain ⟨f₂, hf₂K, hf₂U⟩ := TINT_LEM_00023_lch_urysohn T hLCH hK₂c hU₂o hK₂U₂
      let g : X → ℝ := fun x => f₁ x - f₂ x
      have hg_c0 : TINT_DEF_00062_IsC0 T g := c0_sub T (cc_subset_c0 T hf₁K.1) (cc_subset_c0 T hf₂K.1)
      have hg1 : TINT_DEF_00062_supNorm g ≤ 1 :=
        supNorm_le_of_forall zero_le_one fun x => by
          dsimp only [g]
          by_cases hx1 : x ∈ U₁
          · have hf₂0 : f₂ x = 0 := by
              by_contra hne
              exact Set.disjoint_left.mp hUdisj hx1 (hf₂U.2.2 (subset_closure T _ hne))
            rw [hf₂0, sub_zero, abs_of_nonneg (hf₁K.2.1 x).1]; exact (hf₁K.2.1 x).2
          · have hf₁0 : f₁ x = 0 := by
              by_contra hne; exact hx1 (hf₁U.2.2 (subset_closure T _ hne))
            rw [hf₁0, zero_sub, abs_neg, abs_of_nonneg (hf₂K.2.1 x).1]; exact (hf₂K.2.1 x).2
      -- Comparamos `∫ g dν` con `∫ (1_P - 1_N) dν = |ν|(X)`
      let hPN_fun : X → ℝ := fun x => TINT_DEF_00024_indicator P x - TINT_DEF_00024_indicator N x
      have hhPN_L1 : L1IntegrableR (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) hPN_fun := by
        have hP1 := (l1IntegralR_indicator_eq (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) hfin_tv hPm).1
        have hN1 := (l1IntegralR_indicator_eq (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) hfin_tv hNm).1
        have hlin := (TINT_PRO_00033_linearity (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) hP1 hN1 1 (-1)).1
        have hEq : TINT_DEF_00028_l1Add (fun x => extSmul 1 (ofRealFun (TINT_DEF_00024_indicator P) x))
            (fun x => extSmul (-1) (ofRealFun (TINT_DEF_00024_indicator N) x)) = ofRealFun hPN_fun := by
          funext x; unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure hPN_fun
          simp only [TINT_DEF_00015_mulPartial]; congr 1; ring
        rwa [hEq] at hlin
      have hhPN_int : TINT_DEF_00048_signedIntegral ν.1 (ofRealFun hPN_fun) = TINT_DEF_00048_tvNorm ν.1 := by
        have hP1 := (l1IntegralR_indicator_eq (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) hfin_tv hPm).1
        have hN1 := (l1IntegralR_indicator_eq (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) hfin_tv hNm).1
        have hlin := TINT_PRO_00054_signedIntegral_props.1 ν.1 1 (-1) hP1 hN1
        have hEq : TINT_DEF_00028_l1Add (fun x => extSmul 1 (ofRealFun (TINT_DEF_00024_indicator P) x))
            (fun x => extSmul (-1) (ofRealFun (TINT_DEF_00024_indicator N) x)) = ofRealFun hPN_fun := by
          funext x; unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure hPN_fun
          simp only [TINT_DEF_00015_mulPartial]; congr 1; ring
        rw [hEq, signedIntegral_indicator_eq ν.1 hPm, signedIntegral_indicator_eq ν.1 hNm] at hlin
        rw [hlin]
        -- `fval ν P - fval ν N = |ν|(X)` por `TINT_THM_00060_jordan_decomposition`
        have hj := (TINT_THM_00060_jordan_decomposition ν.1.toSigned).1 P N hPN
        have hposP : TINT_DEF_00048_posVarMeasure ν.1.toSigned Set.univ =
            posVarMeasureOf ν.1.toSigned P N hPN Set.univ := by rw [hj.1]
        have hnegN : TINT_DEF_00048_negVarMeasure ν.1.toSigned Set.univ =
            negVarMeasureOf ν.1.toSigned P N hPN Set.univ := by rw [hj.2.1]
        have htvU : TINT_DEF_00048_totalVarMeasure ν.1.toSigned Set.univ =
            TINT_DEF_00048_posVarMeasure ν.1.toSigned Set.univ +
            TINT_DEF_00048_negVarMeasure ν.1.toSigned Set.univ := rfl
        have hP_nn : 0 ≤ fval ν.1 P := by
          have h := hPN.1.2 P hPm Set.Subset.rfl
          rw [fval_spec ν.1 P] at h; exact h
        have hN_np : fval ν.1 N ≤ 0 := by
          have h := hPN.2.1.2 N hNm Set.Subset.rfl
          rw [fval_spec ν.1 N] at h; exact h
        have hpos_val : TINT_DEF_00048_posVarMeasure ν.1.toSigned Set.univ = finite (fval ν.1 P) hP_nn := by
          rw [hposP]; unfold posVarMeasureOf
          simp only [Set.univ_inter, (TINT_DEF_00061_borelSigmaTop T).univ_mem, if_true]
          rw [fval_spec ν.1 P]; exact toNN_eq_finite hP_nn
        have hneg_val : TINT_DEF_00048_negVarMeasure ν.1.toSigned Set.univ = finite (-fval ν.1 N) (by linarith) := by
          rw [hnegN]; unfold negVarMeasureOf
          simp only [Set.univ_inter, (TINT_DEF_00061_borelSigmaTop T).univ_mem, if_true]
          rw [fval_spec ν.1 N]
          exact toNN_eq_finite (by linarith : 0 ≤ -fval ν.1 N)
        unfold TINT_DEF_00048_tvNorm
        rw [htvU, hpos_val, hneg_val, finite_add_finite]
        change 1 * fval ν.1 P + -1 * fval ν.1 N = fval ν.1 P + -fval ν.1 N; ring
      have hgL1 := c0_l1Integrable_finiteMeasure T _ hfin_tv hg_c0
      have hdiff_L1 : L1IntegrableR (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) (fun x => g x - hPN_fun x) := by
        have hlin := (TINT_PRO_00033_linearity (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) hgL1 hhPN_L1 1 (-1)).1
        have hEq : TINT_DEF_00028_l1Add (fun x => extSmul 1 (ofRealFun g x))
            (fun x => extSmul (-1) (ofRealFun hPN_fun x)) = ofRealFun (fun x => g x - hPN_fun x) := by
          funext x; unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure
          simp only [TINT_DEF_00015_mulPartial]; congr 1; ring
        rwa [hEq] at hlin
      have hdiff_int : TINT_THM_00089_rieszOp T ν g - TINT_DEF_00048_tvNorm ν.1 =
          TINT_DEF_00048_signedIntegral ν.1 (ofRealFun (fun x => g x - hPN_fun x)) := by
        have hlin := TINT_PRO_00054_signedIntegral_props.1 ν.1 1 (-1) hgL1 hhPN_L1
        have hEq : TINT_DEF_00028_l1Add (fun x => extSmul 1 (ofRealFun g x))
            (fun x => extSmul (-1) (ofRealFun hPN_fun x)) = ofRealFun (fun x => g x - hPN_fun x) := by
          funext x; unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure
          simp only [TINT_DEF_00015_mulPartial]; congr 1; ring
        rw [hEq, hhPN_int] at hlin
        dsimp only [TINT_THM_00089_rieszOp]; linarith
      have hdom_diff : ∀ x, extAbs (ofRealFun (fun y => g y - hPN_fun y) x) ≤
          ofReal 2 * TINT_DEF_00024_nnIndicator ((P \ K₁) ∪ (N \ K₂)) x := fun x => by
        dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite]
        unfold TINT_DEF_00024_nnIndicator
        split_ifs with hx
        · rw [mul_one, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (by norm_num)]
          have hg_bd : |g x| ≤ 1 := (abs_le_supNorm T hg_c0 x).trans hg1
          have hh_bd : |hPN_fun x| ≤ 1 := by
            dsimp only [hPN_fun]; unfold TINT_DEF_00024_indicator
            split_ifs with hxP hxN hxN
            · exact False.elim (Set.disjoint_left.mp hPN.2.2.1 hxP hxN)
            · norm_num
            · norm_num
            · norm_num
          change |g x - hPN_fun x| ≤ 2
          exact (abs_sub _ _).trans (by linarith)
        · rw [mul_zero]
          have hx_in : x ∈ K₁ ∨ x ∈ K₂ := by
            have hcov : x ∈ P ∪ N := hPN.2.2.2.symm ▸ Set.mem_univ x
            rcases hcov with hxP | hxN
            · by_cases h1 : x ∈ K₁
              · exact Or.inl h1
              · exact False.elim (hx (Or.inl ⟨hxP, h1⟩))
            · by_cases h2 : x ∈ K₂
              · exact Or.inr h2
              · exact False.elim (hx (Or.inr ⟨hxN, h2⟩))
          have hEq0 : g x - hPN_fun x = 0 := by
            rcases hx_in with hx1 | hx2
            · have hxP : x ∈ P := hK₁P hx1
              have hxnotN : x ∉ N := Set.disjoint_left.mp hPN.2.2.1 hxP
              have hf₂0 : f₂ x = 0 := by
                by_contra hne
                exact Set.disjoint_left.mp hUdisj (hK₁U₁ hx1) (hf₂U.2.2 (subset_closure T _ hne))
              dsimp only [g, hPN_fun]; unfold TINT_DEF_00024_indicator
              rw [if_pos hxP, if_neg hxnotN, hf₁K.2.2 x hx1, hf₂0]; ring
            · have hxN : x ∈ N := hK₂N hx2
              have hxnotP : x ∉ P := Set.disjoint_right.mp hPN.2.2.1 hxN
              have hf₁0 : f₁ x = 0 := by
                by_contra hne
                exact Set.disjoint_right.mp hUdisj (hK₂U₂ hx2) (hf₁U.2.2 (subset_closure T _ hne))
              dsimp only [g, hPN_fun]; unfold TINT_DEF_00024_indicator
              rw [if_neg hxnotP, if_pos hxN, hf₂K.2.2 x hx2, hf₁0]; ring
          rw [hEq0, abs_zero, ofReal_of_nonneg le_rfl]; exact zero_le _
      have hbd_int := TINT_PRO_00054_signedIntegral_props.2.2 ν.1 hdiff_L1
      have hle_nn := (TINT_PRO_00032_mono_homog_null (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) _ _).1 hdom_diff
      have hPK_m := (TINT_DEF_00061_borelSigmaTop T).sdiff_mem hPm (isCompact_mem_borelSigmaTop T hLCH.1 hK₁c)
      have hNK_m := (TINT_DEF_00061_borelSigmaTop T).sdiff_mem hNm (isCompact_mem_borelSigmaTop T hLCH.1 hK₂c)
      rw [(TINT_PRO_00032_mono_homog_null (TINT_DEF_00048_totalVarMeasure ν.1.toSigned)
          (TINT_DEF_00024_nnIndicator ((P \ K₁) ∪ (N \ K₂))) (fun _ => 0)).2.2.1 2 (by norm_num),
        nnIntegral_nnIndicator_eq _ ((TINT_DEF_00061_borelSigmaTop T).union_mem hPK_m hNK_m)] at hle_nn
      have hun_le := RadonMeasures.measure_union_le (TINT_DEF_00048_totalVarMeasure ν.1.toSigned) hPK_m hNK_m
      obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp
        (lt_trans hPK₁_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
      obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp
        (lt_trans hNK₂_lt (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
      have hr1_lt : r1 < ε / 4 := by rw [hEq1, ofReal_of_nonneg (by linarith)] at hPK₁_lt; exact hPK₁_lt
      have hr2_lt : r2 < ε / 4 := by rw [hEq2, ofReal_of_nonneg (by linarith)] at hNK₂_lt; exact hNK₂_lt
      have htot_nn : TINT_DEF_00026_nnIntegral (TINT_DEF_00048_totalVarMeasure ν.1.toSigned)
          (fun x => extAbs (ofRealFun (fun y => g y - hPN_fun y) x)) < ofReal ε := by
        refine lt_of_le_of_lt (hle_nn.trans (mul_le_mul' le_rfl hun_le)) ?_
        rw [hEq1, hEq2, finite_add_finite, ofReal_of_nonneg (by norm_num), finite_mul_finite,
          ofReal_of_nonneg (le_of_lt hε)]
        show 2 * (r1 + r2) < ε; linarith
      obtain ⟨rD, hrD, hEqD⟩ := (lt_posInf_iff_exists_finite _).mp
        (lt_trans htot_nn (by rw [ofReal_of_nonneg (le_of_lt hε)]; exact finite_lt_posInf _ _))
      have hrD_lt : rD < ε := by rw [hEqD, ofReal_of_nonneg (le_of_lt hε)] at htot_nn; exact htot_nn
      rw [hEqD] at hbd_int
      have habs_diff : |TINT_THM_00089_rieszOp T ν g - TINT_DEF_00048_tvNorm ν.1| < ε := by
        rw [hdiff_int]; exact lt_of_le_of_lt hbd_int hrD_lt
      have hΦg_le : |TINT_THM_00089_rieszOp T ν g| ≤ TINT_PRO_00075_opNorm T (TINT_THM_00089_rieszOp T ν) :=
        le_opNorm_of_mem hbdd hg_c0 hg1
      linarith [le_abs_self (TINT_THM_00089_rieszOp T ν g), (abs_lt.mp habs_diff).1]
  -- Paso B: linealidad e inyectividad
  have hlin_op : ∀ ν₁ ν₂ : TINT_THM_00089_MrSpace T, ∀ α β : ℝ,
      let νlin : TINT_THM_00089_MrSpace T :=
        ⟨addFS (smulFS α ν₁.1) (smulFS β ν₂.1), hMR.2.2.1 ν₁.1 ν₂.1 ν₁.2 ν₂.2 α β⟩
      ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f →
        TINT_THM_00089_rieszOp T νlin f =
          α * TINT_THM_00089_rieszOp T ν₁ f + β * TINT_THM_00089_rieszOp T ν₂ f := by
    intro ν₁ ν₂ α β νlin f hf
    have h1 := c0_l1Integrable_finiteMeasure T _
      ((TINT_THM_00060_jordan_decomposition ν₁.1.toSigned).2.2.2.2.1.mp ν₁.1.isFinite) hf
    have h2 := c0_l1Integrable_finiteMeasure T _
      ((TINT_THM_00060_jordan_decomposition ν₂.1.toSigned).2.2.2.2.1.mp ν₂.1.isFinite) hf
    exact TINT_PRO_00054_signedIntegral_props.2.1 ν₁.1 ν₂.1 α β h1 h2
  have hinj : ∀ ν₁ ν₂ : TINT_THM_00089_MrSpace T,
      (∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f →
        TINT_THM_00089_rieszOp T ν₁ f = TINT_THM_00089_rieszOp T ν₂ f) → ν₁ = ν₂ := by
    intro ν₁ ν₂ hEq
    let νd : TINT_THM_00089_MrSpace T :=
      ⟨addFS (smulFS 1 ν₁.1) (smulFS (-1) ν₂.1), hMR.2.2.1 ν₁.1 ν₂.1 ν₁.2 ν₂.2 1 (-1)⟩
    have h0op : ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → TINT_THM_00089_rieszOp T νd f = 0 := fun f hf => by
      rw [hlin_op ν₁ ν₂ 1 (-1) f hf, hEq f hf]; ring
    have hnorm0 : TINT_DEF_00048_tvNorm νd.1 = 0 := by
      rw [← (hbound_iso νd).2]
      refine le_antisymm (opNorm_le_of_bound le_rfl fun f hf _ => by rw [h0op f hf, abs_zero])
        (opNorm_nonneg T _)
    have hνd0 : νd.1 = zeroFS (TINT_DEF_00061_borelSigmaTop T) :=
      ((TINT_PRO_00054_finiteSigned_normedSpace _).norm_eq_zero_iff νd.1).mp hnorm0
    apply Subtype.ext
    refine finiteSigned_ext fun E _ => ?_
    have hE0 : fval νd.1 E = 0 := by rw [hνd0]; rfl
    change 1 * fval ν₁.1 E + (-1) * fval ν₂.1 E = 0 at hE0
    rw [fval_spec ν₁.1 E, fval_spec ν₂.1 E]; congr 1; linarith
  -- Paso C: sobreyectividad y emparejamiento exacto de Jordan
  have hsurj : ∀ Λ : (X → ℝ) → ℝ, TINT_PRO_00075_IsBoundedC0Functional T Λ →
      ∃! ν : TINT_THM_00089_MrSpace T,
        (∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → TINT_THM_00089_rieszOp T ν f = Λ f) ∧
        TINT_DEF_00048_tvNorm ν.1 = TINT_PRO_00075_opNorm T Λ ∧
        (∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f →
          l1IntegralR (TINT_DEF_00048_posVarMeasure ν.1.toSigned) f =
            TINT_PRO_00075_posPartFunc T Λ f ∧
          l1IntegralR (TINT_DEF_00048_negVarMeasure ν.1.toSigned) f =
            TINT_PRO_00075_negPartFunc T Λ f) := by
    intro Λ hΛ
    have hJ := TINT_PRO_00075_jordan_functional_decomp T Λ hΛ
    let Λp := TINT_PRO_00075_posPartFunc T Λ
    let Λm := TINT_PRO_00075_negPartFunc T Λ
    have hΛp_cc : TINT_THM_00086_IsPositiveCcFunctional T Λp :=
      ⟨fun f g hf hg α β => hJ.1.1 f g (cc_subset_c0 T hf) (cc_subset_c0 T hg) α β,
       fun f hf hnn => (hJ.2.2.1 f ⟨cc_subset_c0 T hf, hnn⟩).2.1⟩
    have hΛm_cc : TINT_THM_00086_IsPositiveCcFunctional T Λm :=
      ⟨fun f g hf hg α β => hJ.2.1.1 f g (cc_subset_c0 T hf) (cc_subset_c0 T hg) α β,
       fun f hf hnn => (hJ.2.2.1 f ⟨cc_subset_c0 T hf, hnn⟩).2.2⟩
    let μ₁ := TINT_THM_00086_rmkBorelMeasure T hLCH Λp hΛp_cc
    let μ₂ := TINT_THM_00086_rmkBorelMeasure T hLCH Λm hΛm_cc
    have hR₁ := TINT_THM_00086_rmk_positive_representation T hLCH Λp hΛp_cc
    have hR₂ := TINT_THM_00086_rmk_positive_representation T hLCH Λm hΛm_cc
    have hμ₁_le : μ₁ Set.univ ≤ ofReal (TINT_PRO_00075_opNorm T Λp) := by
      rw [hR₁.2.2.2.2.1 Set.univ T.isOpen_univ]
      refine nnSup_le ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : TINT_DEF_00062_supNorm f ≤ 1 :=
        supNorm_le_of_forall zero_le_one fun x => by
          rw [abs_of_nonneg (hf.2.1 x).1]; exact (hf.2.1 x).2
      have hnn := hΛp_cc.2 f hf.1 (fun x => (hf.2.1 x).1)
      rw [ofReal_of_nonneg hnn, ofReal_of_nonneg (opNorm_nonneg T Λp)]
      change Λp f ≤ TINT_PRO_00075_opNorm T Λp
      exact (le_abs_self _).trans (le_opNorm_of_mem hJ.1 (cc_subset_c0 T hf.1) hf1)
    have hμ₂_le : μ₂ Set.univ ≤ ofReal (TINT_PRO_00075_opNorm T Λm) := by
      rw [hR₂.2.2.2.2.1 Set.univ T.isOpen_univ]
      refine nnSup_le ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : TINT_DEF_00062_supNorm f ≤ 1 :=
        supNorm_le_of_forall zero_le_one fun x => by
          rw [abs_of_nonneg (hf.2.1 x).1]; exact (hf.2.1 x).2
      have hnn := hΛm_cc.2 f hf.1 (fun x => (hf.2.1 x).1)
      rw [ofReal_of_nonneg hnn, ofReal_of_nonneg (opNorm_nonneg T Λm)]
      change Λm f ≤ TINT_PRO_00075_opNorm T Λm
      exact (le_abs_self _).trans (le_opNorm_of_mem hJ.2.1 (cc_subset_c0 T hf.1) hf1)
    have hfin₁ : TINT_DEF_00020_IsFinite μ₁ :=
      lt_of_le_of_lt hμ₁_le (by rw [ofReal_of_nonneg (opNorm_nonneg T Λp)]; exact finite_lt_posInf _ _)
    have hfin₂ : TINT_DEF_00020_IsFinite μ₂ :=
      lt_of_le_of_lt hμ₂_le (by rw [ofReal_of_nonneg (opNorm_nonneg T Λm)]; exact finite_lt_posInf _ _)
    -- Construimos `ν = μ₁ - μ₂ ∈ M_r(X)`
    let νFS := diffMeasureFS μ₁ μ₂ hfin₁ hfin₂
    have hν_radon : TINT_DEF_00061_IsSignedRadon T νFS := by
      have hjle := diffMeasureFS_jordan_le μ₁ μ₂ hfin₁ hfin₂
      have hfin_tv := (TINT_THM_00060_jordan_decomposition νFS.toSigned).2.2.2.2.1.mp νFS.isFinite
      refine isRadon_of_sandwich T hLCH.1 _ hfin_tv fun E hE ε hε => ?_
      have hE1 : μ₁ E < posInf := lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₁ hE
        (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ E)).2.1 hfin₁
      have hE2 : μ₂ E < posInf := lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₂ hE
        (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ E)).2.1 hfin₂
      obtain ⟨K₁, U₁, hK₁c, hU₁o, hK₁E, hEU₁, hlt1⟩ :=
        ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH μ₁ hR₁.2.1).1 E hE hE1).2 (ε / 2) (half_pos hε)
      obtain ⟨K₂, U₂, hK₂c, hU₂o, hK₂E, hEU₂, hlt2⟩ :=
        ((TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite T hLCH μ₂ hR₂.2.1).1 E hE hE2).2 (ε / 2) (half_pos hε)
      refine ⟨K₁ ∪ K₂, U₁ ∩ U₂, isCompact_union T hK₁c hK₂c, T.isOpen_inter hU₁o hU₂o,
        Set.union_subset hK₁E hK₂E, Set.subset_inter hEU₁ hEU₂, ?_⟩
      have hm0 := (TINT_DEF_00061_borelSigmaTop T).sdiff_mem
        (isOpen_mem_borelSigmaTop T (T.isOpen_inter hU₁o hU₂o))
        (isCompact_mem_borelSigmaTop T hLCH.1 (isCompact_union T hK₁c hK₂c))
      have h1 := lt_of_le_of_lt ((hjle _ hm0).1.trans (TINT_PRO_00026_mono_and_sdiff μ₁ hm0
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hU₁o)
          (isCompact_mem_borelSigmaTop T hLCH.1 hK₁c))
        (fun x ⟨⟨hx1, _⟩, hnot⟩ => ⟨hx1, fun h => hnot (Or.inl h)⟩)).2.1) hlt1
      have h2 := lt_of_le_of_lt ((hjle _ hm0).2.trans (TINT_PRO_00026_mono_and_sdiff μ₂ hm0
        ((TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hU₂o)
          (isCompact_mem_borelSigmaTop T hLCH.1 hK₂c))
        (fun x ⟨⟨_, hx2⟩, hnot⟩ => ⟨hx2, fun h => hnot (Or.inr h)⟩)).2.1) hlt2
      obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp
        (lt_trans h1 (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
      obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp
        (lt_trans h2 (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
      have hr1_lt : r1 < ε / 2 := by rw [hEq1, ofReal_of_nonneg (by linarith)] at h1; exact h1
      have hr2_lt : r2 < ε / 2 := by rw [hEq2, ofReal_of_nonneg (by linarith)] at h2; exact h2
      change TINT_DEF_00048_posVarMeasure νFS.toSigned _ + TINT_DEF_00048_negVarMeasure νFS.toSigned _ < ofReal ε
      rw [hEq1, hEq2, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
      show r1 + r2 < ε; linarith
    let ν : TINT_THM_00089_MrSpace T := ⟨νFS, hν_radon⟩
    -- Representación en `C_0(X)` por densidad de `C_c(X)` (sin elección)
    have hμ₁_rep_c0 : ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → l1IntegralR μ₁ f = Λp f := by
      intro f hf
      by_contra hne
      have hpos : 0 < |l1IntegralR μ₁ f - Λp f| := abs_pos.mpr (sub_ne_zero.mpr hne)
      let C := (μ₁ Set.univ).toReal + TINT_PRO_00075_opNorm T Λp + 1
      have hCpos : 0 < C := by
        have := TINT_DEF_00015_NNExtReal.toReal_nonneg (μ₁ Set.univ)
        have := opNorm_nonneg T Λp; linarith
      let δ := |l1IntegralR μ₁ f - Λp f| / (2 * C)
      have hδpos : 0 < δ := div_pos hpos (by linarith)
      have hex := (TINT_PRO_00074_c0_banach_lattice_and_cc_dense T hLCH.1).2.2.2.2.1 f hf δ hδpos
      let g : X → ℝ := fun x => max (f x - δ) 0 - max (-f x - δ) 0
      have hg_c0 : TINT_DEF_00062_IsC0 T g := cc_subset_c0 T hex.1
      have hfg_int : |l1IntegralR μ₁ f - l1IntegralR μ₁ g| ≤ (μ₁ Set.univ).toReal * δ := by
        have hfL1 := c0_l1Integrable_finiteMeasure T μ₁ hfin₁ hf
        have hgL1 := c0_l1Integrable_finiteMeasure T μ₁ hfin₁ hg_c0
        have hlin := TINT_PRO_00033_linearity μ₁ hfL1 hgL1 1 (-1)
        have hEq : TINT_DEF_00028_l1Add (fun x => extSmul 1 (ofRealFun f x))
            (fun x => extSmul (-1) (ofRealFun g x)) = ofRealFun (fun x => f x - g x) := by
          funext x; unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure
          simp only [TINT_DEF_00015_mulPartial]; congr 1; ring
        rw [hEq] at hlin
        have hsub_eq : l1IntegralR μ₁ f - l1IntegralR μ₁ g = l1IntegralR μ₁ (fun x => f x - g x) := by
          change _ = TINT_DEF_00028_l1Integral μ₁ (ofRealFun (fun x => f x - g x))
          rw [hlin.2]; unfold l1IntegralR; ring
        rw [hsub_eq]
        have htri := (TINT_PRO_00033_mono_and_triangle μ₁ hlin.1 hlin.1).2
        have hdom : ∀ x, extAbs (ofRealFun (fun y => f y - g y) x) ≤
            ofReal δ * TINT_DEF_00024_nnIndicator Set.univ x := fun x => by
          dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite]
          unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_univ x), mul_one,
            ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (le_of_lt hδpos)]
          exact (abs_le_supNorm T (c0_sub T hf hg_c0) x).trans hex.2.1
        have hle := (TINT_PRO_00032_mono_homog_null μ₁ _ _).1 hdom
        rw [(TINT_PRO_00032_mono_homog_null μ₁ (TINT_DEF_00024_nnIndicator Set.univ) (fun _ => 0)).2.2.1 δ (le_of_lt hδpos),
          nnIntegral_nnIndicator_eq μ₁ (TINT_DEF_00061_borelSigmaTop T).univ_mem] at hle
        obtain ⟨rU, hrU, hEqU⟩ := (lt_posInf_iff_exists_finite _).mp hfin₁
        rw [hEqU, ofReal_of_nonneg (le_of_lt hδpos), finite_mul_finite] at hle
        obtain ⟨rA, hrA, hEqA⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hle (finite_lt_posInf _ _))
        rw [hEqA] at htri hle
        have hleR : rA ≤ δ * rU := hle
        have hrU_eq : (μ₁ Set.univ).toReal = rU := by rw [hEqU]; rfl
        rw [hrU_eq]
        change |l1IntegralR μ₁ (fun x => f x - g x)| ≤ rA at htri
        nlinarith
      have hfg_Λ : |Λp f - Λp g| ≤ TINT_PRO_00075_opNorm T Λp * δ := by
        rw [← bddC0_sub hJ.1 hf hg_c0]
        exact (abs_apply_le_opNorm hJ.1 (c0_sub T hf hg_c0)).trans
          (mul_le_mul_of_nonneg_left hex.2.1 (opNorm_nonneg T Λp))
      have hg_eq : l1IntegralR μ₁ g = Λp g := (hR₁.2.2.1 g hex.1).2
      have htri : |l1IntegralR μ₁ f - Λp f| ≤ |l1IntegralR μ₁ f - l1IntegralR μ₁ g| + |Λp g - Λp f| := by
        rw [hg_eq]; exact abs_sub_le _ _ _
      rw [abs_sub_comm (Λp g) (Λp f)] at htri
      have htot : |l1IntegralR μ₁ f - Λp f| ≤ C * δ := by dsimp only [C]; linarith
      have hCδ : C * δ = |l1IntegralR μ₁ f - Λp f| / 2 := by dsimp only [δ]; field_simp
      linarith
    have hμ₂_rep_c0 : ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → l1IntegralR μ₂ f = Λm f := by
      intro f hf
      by_contra hne
      have hpos : 0 < |l1IntegralR μ₂ f - Λm f| := abs_pos.mpr (sub_ne_zero.mpr hne)
      let C := (μ₂ Set.univ).toReal + TINT_PRO_00075_opNorm T Λm + 1
      have hCpos : 0 < C := by
        have := TINT_DEF_00015_NNExtReal.toReal_nonneg (μ₂ Set.univ)
        have := opNorm_nonneg T Λm; linarith
      let δ := |l1IntegralR μ₂ f - Λm f| / (2 * C)
      have hδpos : 0 < δ := div_pos hpos (by linarith)
      have hex := (TINT_PRO_00074_c0_banach_lattice_and_cc_dense T hLCH.1).2.2.2.2.1 f hf δ hδpos
      let g : X → ℝ := fun x => max (f x - δ) 0 - max (-f x - δ) 0
      have hg_c0 : TINT_DEF_00062_IsC0 T g := cc_subset_c0 T hex.1
      have hfg_int : |l1IntegralR μ₂ f - l1IntegralR μ₂ g| ≤ (μ₂ Set.univ).toReal * δ := by
        have hfL1 := c0_l1Integrable_finiteMeasure T μ₂ hfin₂ hf
        have hgL1 := c0_l1Integrable_finiteMeasure T μ₂ hfin₂ hg_c0
        have hlin := TINT_PRO_00033_linearity μ₂ hfL1 hgL1 1 (-1)
        have hEq : TINT_DEF_00028_l1Add (fun x => extSmul 1 (ofRealFun f x))
            (fun x => extSmul (-1) (ofRealFun g x)) = ofRealFun (fun x => f x - g x) := by
          funext x; unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure
          simp only [TINT_DEF_00015_mulPartial]; congr 1; ring
        rw [hEq] at hlin
        have hsub_eq : l1IntegralR μ₂ f - l1IntegralR μ₂ g = l1IntegralR μ₂ (fun x => f x - g x) := by
          change _ = TINT_DEF_00028_l1Integral μ₂ (ofRealFun (fun x => f x - g x))
          rw [hlin.2]; unfold l1IntegralR; ring
        rw [hsub_eq]
        have htri := (TINT_PRO_00033_mono_and_triangle μ₂ hlin.1 hlin.1).2
        have hdom : ∀ x, extAbs (ofRealFun (fun y => f y - g y) x) ≤
            ofReal δ * TINT_DEF_00024_nnIndicator Set.univ x := fun x => by
          dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite]
          unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_univ x), mul_one,
            ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (le_of_lt hδpos)]
          exact (abs_le_supNorm T (c0_sub T hf hg_c0) x).trans hex.2.1
        have hle := (TINT_PRO_00032_mono_homog_null μ₂ _ _).1 hdom
        rw [(TINT_PRO_00032_mono_homog_null μ₂ (TINT_DEF_00024_nnIndicator Set.univ) (fun _ => 0)).2.2.1 δ (le_of_lt hδpos),
          nnIntegral_nnIndicator_eq μ₂ (TINT_DEF_00061_borelSigmaTop T).univ_mem] at hle
        obtain ⟨rU, hrU, hEqU⟩ := (lt_posInf_iff_exists_finite _).mp hfin₂
        rw [hEqU, ofReal_of_nonneg (le_of_lt hδpos), finite_mul_finite] at hle
        obtain ⟨rA, hrA, hEqA⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hle (finite_lt_posInf _ _))
        rw [hEqA] at htri hle
        have hleR : rA ≤ δ * rU := hle
        have hrU_eq : (μ₂ Set.univ).toReal = rU := by rw [hEqU]; rfl
        rw [hrU_eq]
        change |l1IntegralR μ₂ (fun x => f x - g x)| ≤ rA at htri
        nlinarith
      have hfg_Λ : |Λm f - Λm g| ≤ TINT_PRO_00075_opNorm T Λm * δ := by
        rw [← bddC0_sub hJ.2.1 hf hg_c0]
        exact (abs_apply_le_opNorm hJ.2.1 (c0_sub T hf hg_c0)).trans
          (mul_le_mul_of_nonneg_left hex.2.1 (opNorm_nonneg T Λm))
      have hg_eq : l1IntegralR μ₂ g = Λm g := (hR₂.2.2.1 g hex.1).2
      have htri : |l1IntegralR μ₂ f - Λm f| ≤ |l1IntegralR μ₂ f - l1IntegralR μ₂ g| + |Λm g - Λm f| := by
        rw [hg_eq]; exact abs_sub_le _ _ _
      rw [abs_sub_comm (Λm g) (Λm f)] at htri
      have htot : |l1IntegralR μ₂ f - Λm f| ≤ C * δ := by dsimp only [C]; linarith
      have hCδ : C * δ = |l1IntegralR μ₂ f - Λm f| / 2 := by dsimp only [δ]; field_simp
      linarith
    -- Igualdad `∫ f dν = ∫ f dμ₁ - ∫ f dμ₂ = Λ f` en `C_0(X)`
    have hrep_ν : ∀ f : X → ℝ, TINT_DEF_00062_IsC0 T f → TINT_THM_00089_rieszOp T ν f = Λ f := by
      intro f hf
      have hfin_tv := (TINT_THM_00060_jordan_decomposition νFS.toSigned).2.2.2.2.1.mp νFS.isFinite
      have hfin_p : TINT_DEF_00020_IsFinite (TINT_DEF_00048_posVarMeasure νFS.toSigned) :=
        lt_of_le_of_lt (le_add_right _ _) hfin_tv
      have hfin_n : TINT_DEF_00020_IsFinite (TINT_DEF_00048_negVarMeasure νFS.toSigned) :=
        (TINT_THM_00060_jordan_decomposition νFS.toSigned).2.1
      -- `ν^+ + μ₂ = μ₁ + ν^-` como medidas en `ℬ(X)`, luego `∫ f dν^+ - ∫ f dν^- = ∫ f dμ₁ - ∫ f dμ₂`
      have hsum_meas : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets,
          TINT_DEF_00048_posVarMeasure νFS.toSigned E + μ₂ E =
          μ₁ E + TINT_DEF_00048_negVarMeasure νFS.toSigned E := by
        intro E hE
        have h1E : μ₁ E < posInf := lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₁ hE
          (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ E)).2.1 hfin₁
        have h2E : μ₂ E < posInf := lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₂ hE
          (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ E)).2.1 hfin₂
        obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp h1E
        obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp h2E
        rcases (TINT_THM_00060_jordan_decomposition νFS.toSigned).2.2.1 E hE with ⟨hinf, _⟩ | ⟨p, n, hp, hn, hEqp, hEqn, hEqν⟩
        · have hlt := lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hE
            (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ E)).2.1 hfin_p
          rw [hinf] at hlt; exact False.elim (lt_irrefl _ hlt)
        · rw [diffMeasureFS_apply μ₁ μ₂ hfin₁ hfin₂ hE, hEq1, hEq2] at hEqν
          have hsub : r1 - r2 = p - n := TINT_DEF_00015_ExtReal.finite.inj hEqν
          rw [hEqp, hEqn, hEq1, hEq2, finite_add_finite, finite_add_finite]
          exact ext_finite (by linarith)
      have hnn_eq : ∀ g : X → TINT_DEF_00015_NNExtReal,
          TINT_DEF_00023_NNMeasurable (TINT_DEF_00061_borelSigmaTop T) g →
          TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure νFS.toSigned) g +
            TINT_DEF_00026_nnIntegral μ₂ g =
          TINT_DEF_00026_nnIntegral μ₁ g +
            TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure νFS.toSigned) g := by
        intro g hg
        let σ₁ := addMeasure (TINT_DEF_00048_posVarMeasure νFS.toSigned) μ₂
        let σ₂ := addMeasure μ₁ (TINT_DEF_00048_negVarMeasure νFS.toSigned)
        have hσ_eq : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, σ₁ E = σ₂ E := hsum_meas
        have hIeq : TINT_DEF_00026_nnIntegral σ₁ g = TINT_DEF_00026_nnIntegral σ₂ g := by
          unfold TINT_DEF_00026_nnIntegral
          congr 1; ext v
          constructor
          · rintro ⟨s, hsle, rfl⟩
            refine ⟨s, hsle, ?_⟩
            unfold TINT_DEF_00025_simpleIntegral
            refine Finset.sum_congr rfl fun c _ => ?_
            congr 1; exact hσ_eq _ (s.fiber_measurable c)
          · rintro ⟨s, hsle, rfl⟩
            refine ⟨s, hsle, ?_⟩
            unfold TINT_DEF_00025_simpleIntegral
            refine Finset.sum_congr rfl fun c _ => ?_
            congr 1; exact (hσ_eq _ (s.fiber_measurable c)).symm
        have hadd_nn : ∀ (α β : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T)),
            TINT_DEF_00026_nnIntegral (addMeasure α β) g =
              TINT_DEF_00026_nnIntegral α g + TINT_DEF_00026_nnIntegral β g := by
          intro α β
          have happrox := TINT_THM_00028_simple_approximation g hg
          let sn := TINT_THM_00028_dyadicApprox g hg
          have hsn_mono : ∀ k x, (sn k).toNNFun x ≤ (sn (k + 1)).toNNFun x := fun k x => happrox.2.1 k x
          have hEqg : nnSeqSup (fun k => (sn k).toNNFun) = g := funext happrox.2.2.2.1
          have hm0 := (TINT_THM_00029_monotone_convergence (addMeasure α β) (fun k => (sn k).toNNFun)
            (fun k => (sn k).toNNFun_measurable) hsn_mono).2
          have hm1 := (TINT_THM_00029_monotone_convergence α (fun k => (sn k).toNNFun)
            (fun k => (sn k).toNNFun_measurable) hsn_mono).2
          have hm2 := (TINT_THM_00029_monotone_convergence β (fun k => (sn k).toNNFun)
            (fun k => (sn k).toNNFun_measurable) hsn_mono).2
          rw [← hEqg, hm0, hm1, hm2]
          have hsimp_add : ∀ k, TINT_DEF_00026_nnIntegral (addMeasure α β) (sn k).toNNFun =
              TINT_DEF_00026_nnIntegral α (sn k).toNNFun + TINT_DEF_00026_nnIntegral β (sn k).toNNFun := by
            intro k
            rw [TINT_PRO_00032_consistent_simple (addMeasure α β) (sn k),
              TINT_PRO_00032_consistent_simple α (sn k),
              TINT_PRO_00032_consistent_simple β (sn k)]
            unfold TINT_DEF_00025_simpleIntegral
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            change ofReal c * (α _ + β _) = ofReal c * α _ + ofReal c * β _
            rw [mul_add]
          simp_rw [hsimp_add]
          refine le_antisymm ?_ ?_
          · refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
            exact add_le_add' (le_nnSup ⟨k, rfl⟩) (le_nnSup ⟨k, rfl⟩)
          · have hmono1 : Monotone (fun k => TINT_DEF_00026_nnIntegral α (sn k).toNNFun) :=
              monotone_nat_of_le_succ fun k => (TINT_PRO_00032_mono_homog_null α _ _).1 (hsn_mono k)
            have hmono2 : Monotone (fun k => TINT_DEF_00026_nnIntegral β (sn k).toNNFun) :=
              monotone_nat_of_le_succ fun k => (TINT_PRO_00032_mono_homog_null β _ _).1 (hsn_mono k)
            by_contra hlt; have hlt' := lt_of_not_ge hlt
            have hlt_inf : TINT_PRO_00023_nnSup (Set.range fun k =>
                TINT_DEF_00026_nnIntegral α (sn k).toNNFun + TINT_DEF_00026_nnIntegral β (sn k).toNNFun) < posInf :=
              lt_of_lt_of_le hlt' (le_posInf _)
            obtain ⟨rS, hrS, hEqS⟩ := (lt_posInf_iff_exists_finite _).mp hlt_inf
            have h1fin : TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral α (sn k).toNNFun) ≤ finite rS hrS := by
              refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
              exact (le_add_right _ _).trans (by rw [← hEqS]; exact le_nnSup ⟨k, rfl⟩)
            have h2fin : TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral β (sn k).toNNFun) ≤ finite rS hrS := by
              refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
              exact (le_add_left _ _).trans (by rw [← hEqS]; exact le_nnSup ⟨k, rfl⟩)
            obtain ⟨a1, ha1, hEqa1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt h1fin (finite_lt_posInf _ _))
            obtain ⟨a2, ha2, hEqa2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt h2fin (finite_lt_posInf _ _))
            rw [hEqS, hEqa1, hEqa2, finite_add_finite] at hlt'
            have hgap : rS < a1 + a2 := hlt'
            let δ := (a1 + a2 - rS) / 2
            have hδ : 0 < δ := by dsimp only [δ]; linarith
            by_cases ha10 : a1 = 0
            · have ha2gt : rS < a2 := by linarith
              obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_nnSup (show finite rS hrS < _ by rw [hEqa2]; exact ha2gt)
              have hle := (le_add_left (TINT_DEF_00026_nnIntegral α (sn k).toNNFun) _).trans
                (show _ ≤ finite rS hrS by rw [← hEqS]; exact le_nnSup ⟨k, rfl⟩)
              exact not_lt_of_ge hle hk
            · by_cases ha20 : a2 = 0
              · have ha1gt : rS < a1 := by linarith
                obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_nnSup (show finite rS hrS < _ by rw [hEqa1]; exact ha1gt)
                have hle := (le_add_right _ (TINT_DEF_00026_nnIntegral β (sn k).toNNFun)).trans
                  (show _ ≤ finite rS hrS by rw [← hEqS]; exact le_nnSup ⟨k, rfl⟩)
                exact not_lt_of_ge hle hk
              · have ha1pos : 0 < a1 := lt_of_le_of_ne ha1 (Ne.symm ha10)
                have ha2pos : 0 < a2 := lt_of_le_of_ne ha2 (Ne.symm ha20)
                let η := min (δ / 2) (min (a1 / 2) (a2 / 2))
                have hη : 0 < η := lt_min (half_pos hδ) (lt_min (half_pos ha1pos) (half_pos ha2pos))
                have hη1 : η ≤ a1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
                have hη2 : η ≤ a2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
                have hηδ : η ≤ δ / 2 := min_le_left _ _
                obtain ⟨_, ⟨k₁, rfl⟩, hk₁⟩ := exists_lt_of_lt_nnSup
                  (show finite (a1 - η) (by linarith) < _ by rw [hEqa1]; show a1 - η < a1; linarith)
                obtain ⟨_, ⟨k₂, rfl⟩, hk₂⟩ := exists_lt_of_lt_nnSup
                  (show finite (a2 - η) (by linarith) < _ by rw [hEqa2]; show a2 - η < a2; linarith)
                let k := max k₁ k₂
                have hge1 : finite (a1 - η) (by linarith) < TINT_DEF_00026_nnIntegral α (sn k).toNNFun :=
                  lt_of_lt_of_le hk₁ (hmono1 (le_max_left k₁ k₂))
                have hge2 : finite (a2 - η) (by linarith) < TINT_DEF_00026_nnIntegral β (sn k).toNNFun :=
                  lt_of_lt_of_le hk₂ (hmono2 (le_max_right k₁ k₂))
                have hsum_le : TINT_DEF_00026_nnIntegral α (sn k).toNNFun + TINT_DEF_00026_nnIntegral β (sn k).toNNFun ≤ finite rS hrS := by
                  rw [← hEqS]; exact le_nnSup ⟨k, rfl⟩
                have hsum_gt : finite ((a1 - η) + (a2 - η)) (by linarith) <
                    TINT_DEF_00026_nnIntegral α (sn k).toNNFun + TINT_DEF_00026_nnIntegral β (sn k).toNNFun := by
                  cases hA : TINT_DEF_00026_nnIntegral α (sn k).toNNFun with
                  | posInf => rw [posInf_add]; exact finite_lt_posInf _ _
                  | finite x1 hx1 =>
                    cases hB : TINT_DEF_00026_nnIntegral β (sn k).toNNFun with
                    | posInf => rw [add_posInf]; exact finite_lt_posInf _ _
                    | finite x2 hx2 =>
                      rw [hA] at hge1; rw [hB] at hge2; rw [finite_add_finite]
                      have hx1gt : a1 - η < x1 := hge1
                      have hx2gt : a2 - η < x2 := hge2
                      show (a1 - η) + (a2 - η) < x1 + x2; linarith
                have htot := lt_of_lt_of_le hsum_gt hsum_le
                have htotR : (a1 - η) + (a2 - η) < rS := htot
                dsimp only [δ] at hηδ; linarith
        rw [← hadd_nn (TINT_DEF_00048_posVarMeasure νFS.toSigned) μ₂,
          ← hadd_nn μ₁ (TINT_DEF_00048_negVarMeasure νFS.toSigned)]
        exact hIeq
      have hf_m := (c0_l1Integrable_finiteMeasure T μ₁ hfin₁ hf).1
      have hfp_m := (TINT_PRO_00030_algebra _ hf_m hf_m).2.2.2.2.1
      have hfn_m := (TINT_PRO_00030_algebra _ hf_m hf_m).2.2.2.2.2.1
      have hp_eq := hnn_eq _ hfp_m
      have hn_eq := hnn_eq _ hfn_m
      have h1L1 := c0_l1Integrable_finiteMeasure T μ₁ hfin₁ hf
      have h2L1 := c0_l1Integrable_finiteMeasure T μ₂ hfin₂ hf
      have hpL1 := c0_l1Integrable_finiteMeasure T _ hfin_p hf
      have hnL1 := c0_l1Integrable_finiteMeasure T _ hfin_n hf
      have htoReal_add : ∀ a b : TINT_DEF_00015_NNExtReal, a < posInf → b < posInf →
          (a + b).toReal = a.toReal + b.toReal := fun a b ha hb => by
        obtain ⟨ra, hra, rfl⟩ := (lt_posInf_iff_exists_finite a).mp ha
        obtain ⟨rb, hrb, rfl⟩ := (lt_posInf_iff_exists_finite b).mp hb
        rw [finite_add_finite]; rfl
      have hpR : (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure νFS.toSigned) (fun x => extPosPart (ofRealFun f x))).toReal +
          (TINT_DEF_00026_nnIntegral μ₂ (fun x => extPosPart (ofRealFun f x))).toReal =
          (TINT_DEF_00026_nnIntegral μ₁ (fun x => extPosPart (ofRealFun f x))).toReal +
          (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure νFS.toSigned) (fun x => extPosPart (ofRealFun f x))).toReal := by
        rw [← htoReal_add _ _ hpL1.2.1 h2L1.2.1, ← htoReal_add _ _ h1L1.2.1 hnL1.2.1, hp_eq]
      have hnR : (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure νFS.toSigned) (fun x => extNegPart (ofRealFun f x))).toReal +
          (TINT_DEF_00026_nnIntegral μ₂ (fun x => extNegPart (ofRealFun f x))).toReal =
          (TINT_DEF_00026_nnIntegral μ₁ (fun x => extNegPart (ofRealFun f x))).toReal +
          (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure νFS.toSigned) (fun x => extNegPart (ofRealFun f x))).toReal := by
        rw [← htoReal_add _ _ hpL1.2.2 h2L1.2.2, ← htoReal_add _ _ h1L1.2.2 hnL1.2.2, hn_eq]
      have hdiff_eq : TINT_THM_00089_rieszOp T ν f = l1IntegralR μ₁ f - l1IntegralR μ₂ f := by
        unfold TINT_THM_00089_rieszOp TINT_DEF_00048_signedIntegral l1IntegralR TINT_DEF_00028_l1Integral
        linarith
      rw [hdiff_eq, hμ₁_rep_c0 f hf, hμ₂_rep_c0 f hf, ← hJ.2.2.2.1 f hf]
    -- Norma exacta y coincidencia `μ₁ = ν^+`, `μ₂ = ν^-`
    have hnorm_ν : TINT_DEF_00048_tvNorm ν.1 = TINT_PRO_00075_opNorm T Λ := by
      rw [← (hbound_iso ν).2]
      unfold TINT_PRO_00075_opNorm
      congr 1; ext r
      constructor <;> (rintro ⟨f, hf, hf1, rfl⟩; exact ⟨f, hf, hf1, by rw [hrep_ν f hf]⟩)
    have hμ_eq_jordan : (∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets,
          TINT_DEF_00048_posVarMeasure νFS.toSigned E = μ₁ E ∧
          TINT_DEF_00048_negVarMeasure νFS.toSigned E = μ₂ E) := by
      have hjle := diffMeasureFS_jordan_le μ₁ μ₂ hfin₁ hfin₂
      have htv_eq : TINT_DEF_00048_posVarMeasure νFS.toSigned Set.univ +
          TINT_DEF_00048_negVarMeasure νFS.toSigned Set.univ = μ₁ Set.univ + μ₂ Set.univ := by
        have h1 : TINT_DEF_00048_posVarMeasure νFS.toSigned Set.univ +
            TINT_DEF_00048_negVarMeasure νFS.toSigned Set.univ ≤ μ₁ Set.univ + μ₂ Set.univ :=
          add_le_add' (hjle Set.univ (TINT_DEF_00061_borelSigmaTop T).univ_mem).1
            (hjle Set.univ (TINT_DEF_00061_borelSigmaTop T).univ_mem).2
        have h2 : μ₁ Set.univ + μ₂ Set.univ ≤
            ofReal (TINT_PRO_00075_opNorm T Λp) + ofReal (TINT_PRO_00075_opNorm T Λm) :=
          add_le_add' hμ₁_le hμ₂_le
        have hsum_op : ofReal (TINT_PRO_00075_opNorm T Λp) + ofReal (TINT_PRO_00075_opNorm T Λm) =
            TINT_DEF_00048_posVarMeasure νFS.toSigned Set.univ +
            TINT_DEF_00048_negVarMeasure νFS.toSigned Set.univ := by
          change ofReal (TINT_PRO_00075_opNorm T Λp) + ofReal (TINT_PRO_00075_opNorm T Λm) =
            TINT_DEF_00048_totalVarMeasure ν.1.toSigned Set.univ
          rw [ofReal_of_nonneg (opNorm_nonneg T Λp), ofReal_of_nonneg (opNorm_nonneg T Λm),
            finite_add_finite, tvNorm_finite ν.1]
          exact ext_finite (by linarith [hJ.2.2.2.2.1, hnorm_ν])
        exact le_antisymm h1 (h2.trans_eq hsum_op)
      have hU_eq : TINT_DEF_00048_posVarMeasure νFS.toSigned Set.univ = μ₁ Set.univ ∧
          TINT_DEF_00048_negVarMeasure νFS.toSigned Set.univ = μ₂ Set.univ := by
        obtain ⟨r1, hr1, hEq1⟩ := (lt_posInf_iff_exists_finite _).mp hfin₁
        obtain ⟨r2, hr2, hEq2⟩ := (lt_posInf_iff_exists_finite _).mp hfin₂
        have hp_le := (hjle Set.univ (TINT_DEF_00061_borelSigmaTop T).univ_mem).1
        have hn_le := (hjle Set.univ (TINT_DEF_00061_borelSigmaTop T).univ_mem).2
        obtain ⟨rp, hrp, hEqp⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hp_le hfin₁)
        obtain ⟨rn, hrn, hEqn⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hn_le hfin₂)
        rw [hEqp, hEq1] at hp_le; rw [hEqn, hEq2] at hn_le
        rw [hEqp, hEqn, hEq1, hEq2, finite_add_finite, finite_add_finite] at htv_eq
        have hsumR : rp + rn = r1 + r2 := finite.inj htv_eq
        have hpR : rp ≤ r1 := hp_le; have hnR : rn ≤ r2 := hn_le
        exact ⟨by rw [hEqp, hEq1]; exact ext_finite (by linarith),
               by rw [hEqn, hEq2]; exact ext_finite (by linarith)⟩
      intro E hE
      have hEc := (TINT_DEF_00061_borelSigmaTop T).compl_mem hE
      have hle_pos := (hjle E hE).1; have hle_pos_c := (hjle Eᶜ hEc).1
      have hle_neg := (hjle E hE).2; have hle_neg_c := (hjle Eᶜ hEc).2
      have hsum_p1 := TINT_PRO_00026_union_disjoint (TINT_DEF_00048_posVarMeasure νFS.toSigned) hE hEc disjoint_compl_right
      have hsum_p2 := TINT_PRO_00026_union_disjoint μ₁ hE hEc disjoint_compl_right
      have hsum_n1 := TINT_PRO_00026_union_disjoint (TINT_DEF_00048_negVarMeasure νFS.toSigned) hE hEc disjoint_compl_right
      have hsum_n2 := TINT_PRO_00026_union_disjoint μ₂ hE hEc disjoint_compl_right
      rw [Set.union_compl_self] at hsum_p1 hsum_p2 hsum_n1 hsum_n2
      have hEqp_sum : TINT_DEF_00048_posVarMeasure νFS.toSigned E + TINT_DEF_00048_posVarMeasure νFS.toSigned Eᶜ =
          μ₁ E + μ₁ Eᶜ := by rw [← hsum_p1, ← hsum_p2, hU_eq.1]
      have hEqn_sum : TINT_DEF_00048_negVarMeasure νFS.toSigned E + TINT_DEF_00048_negVarMeasure νFS.toSigned Eᶜ =
          μ₂ E + μ₂ Eᶜ := by rw [← hsum_n1, ← hsum_n2, hU_eq.2]
      have hcancel : ∀ a b c d : TINT_DEF_00015_NNExtReal, a ≤ c → b ≤ d → c < posInf → d < posInf →
          a + b = c + d → a = c := fun a b c d hac hbd hc hd hsum => by
        obtain ⟨rc, hrc, rfl⟩ := (lt_posInf_iff_exists_finite c).mp hc
        obtain ⟨rd, hrd, rfl⟩ := (lt_posInf_iff_exists_finite d).mp hd
        obtain ⟨ra, hra, rfl⟩ := (lt_posInf_iff_exists_finite a).mp (lt_of_le_of_lt hac (finite_lt_posInf _ _))
        obtain ⟨rb, hrb, rfl⟩ := (lt_posInf_iff_exists_finite b).mp (lt_of_le_of_lt hbd (finite_lt_posInf _ _))
        rw [finite_add_finite, finite_add_finite] at hsum
        have hs : ra + rb = rc + rd := finite.inj hsum
        have h1 : ra ≤ rc := hac; have h2 : rb ≤ rd := hbd
        exact ext_finite (by linarith)
      refine ⟨hcancel _ _ _ _ hle_pos hle_pos_c
          (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₁ hE (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ _)).2.1 hfin₁)
          (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₁ hEc (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ _)).2.1 hfin₁)
          hEqp_sum,
        hcancel _ _ _ _ hle_neg hle_neg_c
          (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₂ hE (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ _)).2.1 hfin₂)
          (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ₂ hEc (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ _)).2.1 hfin₂)
          hEqn_sum⟩
    have hl1_congr : ∀ (α β : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T)),
        (∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets, α E = β E) →
        ∀ f : X → ℝ, l1IntegralR α f = l1IntegralR β f := by
      intro α β hEq f
      have hnn : ∀ g : X → TINT_DEF_00015_NNExtReal,
          TINT_DEF_00026_nnIntegral α g = TINT_DEF_00026_nnIntegral β g := fun g => by
        unfold TINT_DEF_00026_nnIntegral; congr 1; ext v
        constructor
        · rintro ⟨s, hs, rfl⟩
          refine ⟨s, hs, ?_⟩
          unfold TINT_DEF_00025_simpleIntegral
          refine Finset.sum_congr rfl fun c _ => ?_
          congr 1; exact hEq _ (s.fiber_measurable c)
        · rintro ⟨s, hs, rfl⟩
          refine ⟨s, hs, ?_⟩
          unfold TINT_DEF_00025_simpleIntegral
          refine Finset.sum_congr rfl fun c _ => ?_
          congr 1; exact (hEq _ (s.fiber_measurable c)).symm
      unfold l1IntegralR TINT_DEF_00028_l1Integral
      rw [hnn, hnn]
    refine ⟨ν, ⟨hrep_ν, hnorm_ν, fun f hf => ⟨?_, ?_⟩⟩, fun ν' hν' => hinj ν' ν fun f hf => ?_⟩
    · rw [hl1_congr _ μ₁ (fun E hE => (hμ_eq_jordan E hE).1) f, hμ₁_rep_c0 f hf]
    · rw [hl1_congr _ μ₂ (fun E hE => (hμ_eq_jordan E hE).2) f, hμ₂_rep_c0 f hf]
    · rw [hν'.1 f hf, hrep_ν f hf]
  exact ⟨hbound_iso, hlin_op, hinj, hsurj⟩

/-! ### `TINT-COR-00027` (§16.6.5, `DC`): Teorema de representación de F. Riesz (1909) sobre `C([a, b])` -/

/-- `TINT-COR-00027`: Topología métrica inducida sobre el intervalo compacto `[a, b]`. -/
def TINT_COR_00027_IccTop (a b : ℝ) : TINT_DEF_00060_TopSpace (Set.Icc a b) where
  IsOpen U := ∃ W : Set ℝ, IsRealOpen W ∧ U = Subtype.val ⁻¹' W
  isOpen_univ := ⟨Set.univ, fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩, rfl⟩
  isOpen_empty := ⟨∅, fun _ h => False.elim h, rfl⟩
  isOpen_inter := fun {U V} ⟨W₁, hW₁, hU⟩ ⟨W₂, hW₂, hV⟩ =>
    ⟨W₁ ∩ W₂, fun x ⟨hx1, hx2⟩ => by
      obtain ⟨r1, hr1, hb1⟩ := hW₁ x hx1
      obtain ⟨r2, hr2, hb2⟩ := hW₂ x hx2
      exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy =>
        ⟨hb1 y (lt_of_lt_of_le hy (min_le_left _ _)), hb2 y (lt_of_lt_of_le hy (min_le_right _ _))⟩⟩,
     by rw [hU, hV, Set.preimage_inter]⟩
  isOpen_sUnion := fun 𝒰 h𝒰 => by
    let 𝒲 : Set (Set ℝ) := { W : Set ℝ | IsRealOpen W ∧ Subtype.val ⁻¹' W ∈ 𝒰 }
    refine ⟨⋃₀ 𝒲, fun x ⟨W, hW, hxW⟩ => ?_, ?_⟩
    · obtain ⟨r, hr, hb⟩ := hW.1 x hxW
      exact ⟨r, hr, fun y hy => ⟨W, hW, hb y hy⟩⟩
    · ext ⟨x, hx⟩
      simp only [Set.mem_sUnion, Set.mem_preimage]
      constructor
      · rintro ⟨U, hU𝒰, hxU⟩
        obtain ⟨W, hWo, hEq⟩ := h𝒰 U hU𝒰
        exact ⟨W, ⟨hWo, hEq ▸ hU𝒰⟩, by rw [hEq] at hxU; exact hxU⟩
      · rintro ⟨W, ⟨_, hW𝒰⟩, hxW⟩
        exact ⟨Subtype.val ⁻¹' W, hW𝒰, hxW⟩

/-- `TINT-COR-00027`: Espacio `NBV([a, b])` de funciones de variación acotada normalizadas
(`α(a) = 0` y continua por la derecha en `(a, b)`). -/
def TINT_COR_00027_IsNBV {a b : ℝ} (hab : a < b) (α : ℝ → ℝ) : Prop :=
  TINT_DEF_00011_IsBV hab α ∧
  α a = 0 ∧
  ∀ x ∈ Set.Ioo a b, Tendsto α (nhdsWithin x (Set.Ioi x)) (nhds (α x))

private lemma isRealOpen_iff_isOpen_R (W : Set ℝ) : IsRealOpen W ↔ IsOpen W := by
  rw [Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨r, hr, hb⟩ := h x hx
    exact ⟨r, hr, fun y hy => hb y (by simpa [Metric.mem_ball, Real.dist_eq] using hy)⟩
  · intro h x hx
    obtain ⟨r, hr, hb⟩ := h x hx
    exact ⟨r, hr, fun y hy => hb (by simpa [Metric.mem_ball, Real.dist_eq] using hy)⟩

private lemma iccTop_isCompact_univ (a b : ℝ) :
    TINT_DEF_00060_IsCompact (TINT_COR_00027_IccTop a b) Set.univ := by
  intro 𝒰 h𝒰 hcov
  have hW : ∀ U : { U : Set (Set.Icc a b) // U ∈ 𝒰 }, ∃ W : Set ℝ, IsOpen W ∧ U.1 = Subtype.val ⁻¹' W := fun U => by
    obtain ⟨W, hWo, hEq⟩ := h𝒰 U.1 U.2
    exact ⟨W, (isRealOpen_iff_isOpen_R W).mp hWo, hEq⟩
  let Wf : { U : Set (Set.Icc a b) // U ∈ 𝒰 } → Set ℝ := fun U => (hW U).choose
  have hcovR : Set.Icc a b ⊆ ⋃ U, Wf U := fun x hx => by
    obtain ⟨U, hU𝒰, hxU⟩ := hcov (Set.mem_univ ⟨x, hx⟩)
    refine Set.mem_iUnion.mpr ⟨⟨U, hU𝒰⟩, ?_⟩
    have hEq := (hW ⟨U, hU𝒰⟩).choose_spec.2
    change (⟨x, hx⟩ : Set.Icc a b) ∈ (⟨U, hU𝒰⟩ : { U : Set (Set.Icc a b) // U ∈ 𝒰 }).1 at hxU
    rw [hEq] at hxU; exact hxU
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover Wf (fun U => (hW U).choose_spec.1) hcovR
  classical
  refine ⟨F.image (fun U => U.1), fun U hU => by
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU; exact V.2, fun ⟨x, hx⟩ _ => ?_⟩
  obtain ⟨U, hUF, hxW⟩ := Set.mem_iUnion₂.mp (hF hx)
  refine Set.mem_iUnion₂.mpr ⟨U.1, Finset.mem_image_of_mem _ hUF, ?_⟩
  rw [(hW U).choose_spec.2]; exact hxW

private lemma iccTop_isLCH (a b : ℝ) : TINT_DEF_00060_IsLCH (TINT_COR_00027_IccTop a b) := by
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    let r := |x.1 - y.1| / 2
    have hr : 0 < r := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    refine ⟨Subtype.val ⁻¹' { z : ℝ | |z - x.1| < r }, Subtype.val ⁻¹' { z : ℝ | |z - y.1| < r },
      ⟨_, fun z hz => ⟨r - |z - x.1|, sub_pos.mpr hz, fun w hw => by
        have htri := abs_sub_le w z x.1; show |w - x.1| < r; linarith⟩, rfl⟩,
      ⟨_, fun z hz => ⟨r - |z - y.1|, sub_pos.mpr hz, fun w hw => by
        have htri := abs_sub_le w z y.1; show |w - y.1| < r; linarith⟩, rfl⟩,
      by simp [hr], by simp [hr], Set.disjoint_left.mpr fun z hz1 hz2 => ?_⟩
    have htri : |x.1 - y.1| ≤ |z.1 - x.1| + |z.1 - y.1| := by
      rw [abs_sub_comm z.1 x.1]; exact abs_sub_le x.1 z.1 y.1
    have h1 : |z.1 - x.1| < r := hz1
    have h2 : |z.1 - y.1| < r := hz2
    dsimp only [r] at h1 h2; linarith
  · refine ⟨Set.univ, Set.mem_univ x, (TINT_COR_00027_IccTop a b).isOpen_univ, ?_⟩
    have hcl : TINT_DEF_00060_closure (TINT_COR_00027_IccTop a b) Set.univ = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _) (subset_closure _ _)
    rw [hcl]; exact iccTop_isCompact_univ a b

private lemma iccTop_isSecondCountable (a b : ℝ) :
    TINT_DEF_00060_IsSecondCountable (TINT_COR_00027_IccTop a b) := by
  let e : ℕ ≃ ℚ × ℚ := (Denumerable.eqv (ℚ × ℚ)).symm
  let B : ℕ → Set (Set.Icc a b) := fun n =>
    Subtype.val ⁻¹' { z : ℝ | ((e n).1 : ℝ) < z ∧ z < ((e n).2 : ℝ) }
  refine ⟨B, fun n => ?_, fun U hUo x hxU => ?_⟩
  · refine ⟨{ z : ℝ | ((e n).1 : ℝ) < z ∧ z < ((e n).2 : ℝ) }, fun z hz => ?_, rfl⟩
    obtain ⟨h1, h2⟩ := hz
    refine ⟨min (z - (e n).1) ((e n).2 - z), lt_min (sub_pos.mpr h1) (sub_pos.mpr h2), fun w hw => ?_⟩
    have hlt1 : |w - z| < z - (e n).1 := lt_of_lt_of_le hw (min_le_left _ _)
    have hlt2 : |w - z| < (e n).2 - z := lt_of_lt_of_le hw (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp hlt1).1], by linarith [(abs_lt.mp hlt2).2]⟩
  · obtain ⟨W, hWo, rfl⟩ := hUo
    obtain ⟨r, hr, hb⟩ := hWo x.1 hxU
    obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show x.1 - r < x.1 by linarith)
    obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn (show x.1 < x.1 + r by linarith)
    refine ⟨e.symm (q₁, q₂), ?_, ?_⟩
    · dsimp only [B]; rw [Equiv.apply_symm_apply]; exact ⟨hq₁2, hq₂1⟩
    · intro y hy; dsimp only [B] at hy; rw [Equiv.apply_symm_apply] at hy
      exact hb y.1 (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)

private lemma iccTop_isC0_iff_continuousOn {a b : ℝ} (f : ℝ → ℝ) :
    TINT_DEF_00062_IsC0 (TINT_COR_00027_IccTop a b) (fun x : Set.Icc a b => f x.1) ↔
      ContinuousOn f (Set.Icc a b) := by
  constructor
  · intro hf
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨U, hUo, hxU, hU⟩ := (isContinuousReal_iff_nhds (TINT_COR_00027_IccTop a b) _).mp hf.1 ⟨x, hx⟩ ε hε
    obtain ⟨W, hWo, rfl⟩ := hUo
    obtain ⟨δ, hδ, hb⟩ := hWo x hxU
    refine ⟨δ, hδ, fun y hy hyd => ?_⟩
    rw [Real.dist_eq] at hyd ⊢
    exact hU ⟨y, hy⟩ (hb y hyd)
  · intro hf
    have hcont : TINT_DEF_00060_IsContinuousReal (TINT_COR_00027_IccTop a b) (fun x : Set.Icc a b => f x.1) := by
      rw [isContinuousReal_iff_nhds]
      intro x ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hf x.1 x.2 ε hε
      refine ⟨Subtype.val ⁻¹' { z : ℝ | |z - x.1| < δ },
        ⟨_, fun z hz => ⟨δ - |z - x.1|, sub_pos.mpr hz, fun w hw => by
          have := abs_sub_le w z x.1; show |w - x.1| < δ; linarith⟩, rfl⟩,
        by simp [hδ], fun y hy => ?_⟩
      have hd : dist y.1 x.1 < δ := by simpa [Real.dist_eq] using hy
      simpa [Real.dist_eq] using hball y.1 y.2 hd
    refine ⟨hcont, fun ε _ => ?_⟩
    exact (TINT_PRO_00070_compact_closed_and_extrema (TINT_COR_00027_IccTop a b)).2.1
      (iccTop_isCompact_univ a b) (isClosed_abs_ge _ hcont ε) (Set.subset_univ _)

/-- Auxiliar: intervalos `[a, x]` y `(u, v]` son borelianos en `IccTop a b`. -/
private lemma iccTop_Iic_borel (a b x : ℝ) :
    { t : Set.Icc a b | t.1 ≤ x } ∈ (TINT_DEF_00061_borelSigmaTop (TINT_COR_00027_IccTop a b)).sets := by
  have hclosed : TINT_DEF_00060_IsClosed (TINT_COR_00027_IccTop a b) { t : Set.Icc a b | t.1 ≤ x } := by
    refine ⟨{ z : ℝ | x < z }, isRealOpen_Ioi x, ?_⟩
    ext t; simp [not_le]
  exact isClosed_mem_borelSigmaTop (TINT_COR_00027_IccTop a b) hclosed

private lemma iccTop_Ioc_borel (a b u v : ℝ) :
    { t : Set.Icc a b | u < t.1 ∧ t.1 ≤ v } ∈ (TINT_DEF_00061_borelSigmaTop (TINT_COR_00027_IccTop a b)).sets := by
  have hEq : { t : Set.Icc a b | u < t.1 ∧ t.1 ≤ v } =
      { t : Set.Icc a b | t.1 ≤ v } \ { t : Set.Icc a b | t.1 ≤ u } := by
    ext t; simp [not_le, and_comm]
  rw [hEq]
  exact (TINT_DEF_00061_borelSigmaTop (TINT_COR_00027_IccTop a b)).sdiff_mem
    (iccTop_Iic_borel a b v) (iccTop_Iic_borel a b u)

/-- Auxiliar: función de distribución normalizada `α_ν ∈ NBV([a, b])` asociada a `ν ∈ M_r([a, b])`. -/
noncomputable def TINT_COR_00027_nbvOfMeasure {a b : ℝ}
    (ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop (TINT_COR_00027_IccTop a b))) :
    ℝ → ℝ := fun x =>
  if x ≤ a then 0 else fval ν { t : Set.Icc a b | t.1 ≤ x }

/-- `TINT-COR-00027` (`DC`, §16.6.5): Teorema de representación de F. Riesz (1909) sobre `C([a, b])`:
automaticidad de Radon `M_r([a, b]) = M([a, b], ℬ([a, b]))`, representación única de cada funcional
`Λ ∈ C([a, b])^*` por una función `α ∈ NBV([a, b])` mediante la integral de Riemann–Stieltjes con
`‖Λ‖ = V_a^b(α)`, e isomorfismo isométrico `M_r([a, b]) ≅ NBV([a, b])`. -/
theorem TINT_COR_00027_riesz_1909_Icc {a b : ℝ} (hab : a < b) :
    let T := TINT_COR_00027_IccTop a b
    -- (1) Automaticidad de Radon en `[a, b]`: `M_r([a, b]) = M([a, b], ℬ([a, b]))`
    (∀ ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
      TINT_DEF_00061_IsSignedRadon T ν) ∧
    -- (2) Correspondencia isométrica `ν ↦ α_ν` entre `M([a, b], ℬ([a, b]))` y `NBV([a, b])`
    --     con coincidencia `∫_{[a, b]} f dν = ∫_a^b f dα_ν`
    (∀ ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
      let α := TINT_COR_00027_nbvOfMeasure ν
      TINT_COR_00027_IsNBV hab α ∧
      TINT_DEF_00011_totalVar a b α = TINT_DEF_00048_tvNorm ν ∧
      (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
        TINT_DEF_00010_RSIntegrable hab f α ∧
        TINT_DEF_00048_signedIntegral ν (ofRealFun fun t : Set.Icc a b => f t.1) =
          TINT_DEF_00010_rsIntegral hab f α)) ∧
    -- (3) Teorema de F. Riesz (1909): representación única de `Λ ∈ C([a, b])^*` por `α ∈ NBV([a, b])`
    (∀ Λ : (Set.Icc a b → ℝ) → ℝ, TINT_PRO_00075_IsBoundedC0Functional T Λ →
      ∃ α : ℝ → ℝ, TINT_COR_00027_IsNBV hab α ∧
        TINT_PRO_00075_opNorm T Λ = TINT_DEF_00011_totalVar a b α ∧
        (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
          TINT_DEF_00010_RSIntegrable hab f α ∧
          Λ (fun t : Set.Icc a b => f t.1) = TINT_DEF_00010_rsIntegral hab f α) ∧
        (∀ β : ℝ → ℝ, TINT_COR_00027_IsNBV hab β →
          (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
            TINT_DEF_00010_RSIntegrable hab f β ∧
            Λ (fun t : Set.Icc a b => f t.1) = TINT_DEF_00010_rsIntegral hab f β) →
          ∀ x ∈ Set.Icc a b, β x = α x)) ∧
    -- (4) Sobreyectividad de `ν ↦ α_ν` sobre `NBV([a, b])`
    (∀ α : ℝ → ℝ, TINT_COR_00027_IsNBV hab α →
      ∃ ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
        ∀ x ∈ Set.Icc a b, TINT_COR_00027_nbvOfMeasure ν x = α x) := by
  dsimp only
  let T := TINT_COR_00027_IccTop a b
  have hLCH : TINT_DEF_00060_IsLCH T := iccTop_isLCH a b
  have h2nd : TINT_DEF_00060_IsSecondCountable T := iccTop_isSecondCountable a b
  haveI : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, le_of_lt hab⟩⟩
  -- (1) Automaticidad de Radon en `[a, b]`
  have hall_radon : ∀ ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
      TINT_DEF_00061_IsSignedRadon T ν := fun ν => by
    have hfin := (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.2.2.1.mp ν.isFinite
    exact (TINT_THM_00085_secondCountable_auto_radon T hLCH h2nd _ fun K hKc =>
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ (isCompact_mem_borelSigmaTop T hLCH.1 hKc)
        (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ K)).2.1 hfin).2.1
  -- Auxiliar A: `α_ν ∈ NBV([a, b])` y `V_a^b(α_ν) ≤ ‖ν‖_TV`
  have hnbv_and_le : ∀ ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
      TINT_COR_00027_IsNBV hab (TINT_COR_00027_nbvOfMeasure ν) ∧
      TINT_DEF_00011_totalVar a b (TINT_COR_00027_nbvOfMeasure ν) ≤ TINT_DEF_00048_tvNorm ν := by
    intro ν
    let α := TINT_COR_00027_nbvOfMeasure ν
    have hαa : α a = 0 := if_pos le_rfl
    have hpart_le : ∀ P : TINT_DEF_00003_Partition a b hab,
        TINT_DEF_00011_partitionVar α P ≤ TINT_DEF_00048_tvNorm ν := by
      intro P
      let I : Fin P.n → Set (Set.Icc a b) := fun k =>
        if k.val = 0 then { t : Set.Icc a b | t.1 ≤ P.rightPt k }
        else { t : Set.Icc a b | P.leftPt k < t.1 ∧ t.1 ≤ P.rightPt k }
      have hIm : ∀ k, I k ∈ (TINT_DEF_00061_borelSigmaTop T).sets := fun k => by
        dsimp only [I]; split_ifs
        · exact iccTop_Iic_borel a b _
        · exact iccTop_Ioc_borel a b _ _
      have hI_disj : Pairwise (fun i j => Disjoint (I i) (I j)) := fun i j hij => by
        wlog hlt : i.val < j.val generalizing i j
        · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hij (Fin.ext h.symm)))).symm
        have hj0 : j.val ≠ 0 := by omega
        have hrij : P.rightPt i ≤ P.leftPt j := by
          unfold TINT_DEF_00003_Partition.rightPt TINT_DEF_00003_Partition.leftPt
          exact P.pts_strictMono.monotone (Nat.succ_le_of_lt hlt)
        refine Set.disjoint_left.mpr fun t hti htj => ?_
        dsimp only [I] at hti htj
        rw [if_neg hj0] at htj
        split_ifs at hti
        · have hti' : t.1 ≤ P.rightPt i := hti
          have htj' : P.leftPt j < t.1 ∧ t.1 ≤ P.rightPt j := htj
          linarith [hti', htj'.1]
        · have hti' : P.leftPt i < t.1 ∧ t.1 ≤ P.rightPt i := hti
          have htj' : P.leftPt j < t.1 ∧ t.1 ≤ P.rightPt j := htj
          linarith [hti'.2, htj'.1]
      have hI_cov : (⋃ k : Fin P.n, I k) = Set.univ := by
        ext ⟨x, hx⟩
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hxa : x = a
        · have h0lt : 0 < P.n := P.n_pos
          refine ⟨⟨0, h0lt⟩, ?_⟩
          dsimp only [I]; rw [if_pos rfl]
          have hL0 : P.leftPt ⟨0, h0lt⟩ = a := P.pts_zero
          show x ≤ P.rightPt ⟨0, h0lt⟩
          linarith [P.leftPt_lt_rightPt ⟨0, h0lt⟩, hxa]
        · have hxgt : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
          -- Elegimos el primer índice `k` con `x ≤ P.rightPt k`
          have hex : ∃ k : ℕ, ∃ hk : k < P.n, x ≤ P.rightPt ⟨k, hk⟩ := by
            refine ⟨P.n - 1, Nat.sub_lt P.n_pos zero_lt_one, ?_⟩
            unfold TINT_DEF_00003_Partition.rightPt
            have hpt : P.pts (⟨P.n - 1, Nat.sub_lt P.n_pos zero_lt_one⟩ : Fin P.n).succ = b := by
              convert P.pts_last; exact Fin.ext (Nat.sub_add_cancel P.n_pos)
            rw [hpt]; exact hx.2
          classical
          let k0 := Nat.find hex
          have hk0_spec := Nat.find_spec hex
          obtain ⟨hk0_lt, hxle⟩ := hk0_spec
          refine ⟨⟨k0, hk0_lt⟩, ?_⟩
          dsimp only [I]
          by_cases hk0 : k0 = 0
          · rw [if_pos hk0]; exact hxle
          · rw [if_neg hk0]
            refine ⟨?_, hxle⟩
            have hprev_lt : k0 - 1 < k0 := Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one
            have hnot := Nat.find_min hex hprev_lt
            push Not at hnot
            have h1 := hnot (by omega)
            have hEqPt : P.rightPt ⟨k0 - 1, by omega⟩ = P.leftPt ⟨k0, hk0_lt⟩ := by
              unfold TINT_DEF_00003_Partition.rightPt TINT_DEF_00003_Partition.leftPt
              congr 1; exact Fin.ext (by dsimp; omega)
            rwa [← hEqPt]
      have hP_meas : IsFiniteMeasPartition (TINT_DEF_00061_borelSigmaTop T) Set.univ P.n I :=
        ⟨hIm, hI_disj, hI_cov⟩
      have hdiff_eq : ∀ k : Fin P.n, α (P.rightPt k) - α (P.leftPt k) = fval ν (I k) := by
        intro k
        have hLR := P.leftPt_lt_rightPt k
        have ha_le_L : a ≤ P.leftPt k := (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt hLR))).1
        have ha_lt_R : a < P.rightPt k := lt_of_le_of_lt ha_le_L hLR
        dsimp only [α, TINT_COR_00027_nbvOfMeasure, I]
        rw [if_neg (not_le.mpr ha_lt_R)]
        by_cases hk0 : k.val = 0
        · rw [if_pos hk0]
          have hLa : P.leftPt k = a := by
            have hkEq : k = ⟨0, P.n_pos⟩ := Fin.ext hk0
            rw [hkEq]; exact P.pts_zero
          rw [hLa, if_pos le_rfl, sub_zero]
        · rw [if_neg hk0]
          have ha_lt_L : a < P.leftPt k := by
            have h0lt : (0 : Fin (P.n + 1)) < ⟨k.val, by omega⟩ := Nat.pos_of_ne_zero hk0
            have := P.pts_strictMono h0lt
            rwa [P.pts_zero] at this
          rw [if_neg (not_le.mpr ha_lt_L)]
          have hsub : { t : Set.Icc a b | t.1 ≤ P.leftPt k } ⊆ { t : Set.Icc a b | t.1 ≤ P.rightPt k } :=
            fun t ht => le_trans ht (le_of_lt hLR)
          have hdiff : { t : Set.Icc a b | P.leftPt k < t.1 ∧ t.1 ≤ P.rightPt k } =
              { t : Set.Icc a b | t.1 ≤ P.rightPt k } \ { t : Set.Icc a b | t.1 ≤ P.leftPt k } := by
            ext t; simp [not_le, and_comm]
          rw [hdiff, fval_sdiff_eq ν (iccTop_Iic_borel a b (P.leftPt k)) (iccTop_Iic_borel a b (P.rightPt k)) hsub]
      unfold TINT_DEF_00011_partitionVar
      simp_rw [hdiff_eq]
      exact sum_abs_le_tvNorm ν I hP_meas
    have hBV : TINT_DEF_00011_IsBV hab α := ⟨TINT_DEF_00048_tvNorm ν, by
      rintro _ ⟨P, rfl⟩; exact hpart_le P⟩
    have htv_le : TINT_DEF_00011_totalVar a b α ≤ TINT_DEF_00048_tvNorm ν := by
      unfold TINT_DEF_00011_totalVar
      rw [dif_pos hab]
      refine csSup_le ⟨_, ⟨TINT_LEM_00003_equidistant hab 1 le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨P, rfl⟩; exact hpart_le P
    -- Continuidad por la derecha de `α` en `(a, b)` usando continuidad desde arriba de `ν^+, ν^-`
    have hrc : ∀ x ∈ Set.Ioo a b, Tendsto α (nhdsWithin x (Set.Ioi x)) (nhds (α x)) := by
      intro x hx
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hfin_tv := (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.2.2.1.mp ν.isFinite
      let An : ℕ → Set (Set.Icc a b) := fun n => { t : Set.Icc a b | x < t.1 ∧ t.1 ≤ x + 1 / ((n : ℝ) + 1) }
      have hAn_m : ∀ n, An n ∈ (TINT_DEF_00061_borelSigmaTop T).sets := fun n => iccTop_Ioc_borel a b x _
      have hAn_anti : Antitone An := fun i j hij t ht =>
        ⟨ht.1, ht.2.trans (add_le_add le_rfl
          (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1)
            (by have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij; linarith : (i : ℝ) + 1 ≤ (j : ℝ) + 1)))⟩
      have hAn_empty : (⋂ n, An n) = ∅ := by
        ext t; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
        intro hall
        have hgt : 0 < t.1 - x := sub_pos.mpr (hall 0).1
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgt
        linarith [(hall n).2]
      have hA0_fin : TINT_DEF_00048_totalVarMeasure ν.toSigned (An 0) < posInf :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ (hAn_m 0)
          (TINT_DEF_00061_borelSigmaTop T).univ_mem (Set.subset_univ _)).2.1 hfin_tv
      have hcont := TINT_PRO_00026_continuity_from_above (TINT_DEF_00048_totalVarMeasure ν.toSigned)
        An hAn_m hAn_anti hA0_fin
      rw [hAn_empty, (TINT_DEF_00048_totalVarMeasure ν.toSigned).empty] at hcont
      have hlt0 : TINT_PRO_00023_nnInf (Set.range fun n => TINT_DEF_00048_totalVarMeasure ν.toSigned (An n)) <
          ofReal ε := by
        rw [← hcont, ofReal_of_nonneg (le_of_lt hε), zero_def]; exact hε
      obtain ⟨_, ⟨N, rfl⟩, hNlt⟩ := exists_lt_of_nnInf_lt hlt0
      refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy hyd => ?_⟩
      have hygt : x < y := hy
      have hyle : y ≤ x + 1 / ((N : ℝ) + 1) := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hygt)] at hyd; linarith
      have hdiff_set : α y - α x = fval ν { t : Set.Icc a b | x < t.1 ∧ t.1 ≤ y } := by
        dsimp only [α, TINT_COR_00027_nbvOfMeasure]
        rw [if_neg (not_le.mpr (lt_trans hx.1 hygt)), if_neg (not_le.mpr hx.1)]
        have hsub : { t : Set.Icc a b | t.1 ≤ x } ⊆ { t : Set.Icc a b | t.1 ≤ y } :=
          fun t ht => le_trans ht (le_of_lt hygt)
        have hdiff : { t : Set.Icc a b | x < t.1 ∧ t.1 ≤ y } =
            { t : Set.Icc a b | t.1 ≤ y } \ { t : Set.Icc a b | t.1 ≤ x } := by
          ext t; simp [not_le, and_comm]
        rw [hdiff, fval_sdiff_eq ν (iccTop_Iic_borel a b x) (iccTop_Iic_borel a b y) hsub]
      rw [Real.dist_eq, hdiff_set]
      have habs_le : ofReal |fval ν { t : Set.Icc a b | x < t.1 ∧ t.1 ≤ y }| ≤
          TINT_DEF_00048_totalVarMeasure ν.toSigned (An N) := by
        have h1 : ofReal |fval ν { t : Set.Icc a b | x < t.1 ∧ t.1 ≤ y }| ≤
            TINT_DEF_00048_totalVarMeasure ν.toSigned { t : Set.Icc a b | x < t.1 ∧ t.1 ≤ y } := by
          rw [tv_eq_nnSup_real ν (iccTop_Ioc_borel a b x y)]
          refine le_nnSup ⟨1, fun _ => { t : Set.Icc a b | x < t.1 ∧ t.1 ≤ y },
            ⟨fun _ => iccTop_Ioc_borel a b x y, fun i j hij => False.elim (hij (Subsingleton.elim i j)),
             by ext t; simp⟩, by simp⟩
        exact h1.trans (TINT_PRO_00026_mono_and_sdiff _ (iccTop_Ioc_borel a b x y) (hAn_m N)
          fun t ht => ⟨ht.1, ht.2.trans hyle⟩).2.1
      have htot := lt_of_le_of_lt habs_le hNlt
      rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (le_of_lt hε)] at htot
      exact htot
    exact ⟨⟨hBV, hαa, hrc⟩, htv_le⟩
  -- Auxiliar B: coincidencia `∫_{[a, b]} f dν = ∫_a^b f dα_ν` para toda `f` continua en `[a, b]`
  have hrep_rs : ∀ ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
      ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
        TINT_DEF_00010_RSIntegrable hab f (TINT_COR_00027_nbvOfMeasure ν) ∧
        TINT_DEF_00048_signedIntegral ν (ofRealFun fun t : Set.Icc a b => f t.1) =
          TINT_DEF_00010_rsIntegral hab f (TINT_COR_00027_nbvOfMeasure ν) := by
    intro ν f hf
    let α := TINT_COR_00027_nbvOfMeasure ν
    have hfin_tv := (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.2.2.1.mp ν.isFinite
    have hHas : TINT_DEF_00010_HasRSIntegral hab f α
        (TINT_DEF_00048_signedIntegral ν (ofRealFun fun t : Set.Icc a b => f t.1)) := by
      intro ε hε
      let Mν := TINT_DEF_00048_tvNorm ν
      have hMν_nn : 0 ≤ Mν := TINT_DEF_00015_NNExtReal.toReal_nonneg _
      have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hf
      obtain ⟨δ, hδ, hδball⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (Mν + 1)) (div_pos hε (by linarith))
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
      let m := N + 1
      have hm_pos : 0 < m := Nat.succ_pos N
      have hstep_lt : (b - a) / (m : ℝ) < δ := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]
        have h1 : (b - a) / δ < (m : ℝ) := by dsimp only [m]; push_cast; linarith
        rw [div_lt_iff₀ hδ] at h1; linarith
      let P₀ := TINT_LEM_00003_equidistant hab m hm_pos
      refine ⟨P₀, fun P hRef ξ => ?_⟩
      -- Cada subintervalo de `P` tiene longitud `< δ` pues `P` refina a `P₀`
      have hsub_lt : ∀ k : Fin P.n, P.rightPt k - P.leftPt k < δ := fun k => by
        have hmesh : P.mesh ≤ P₀.mesh := TINT_LEM_00003_mesh_le_of_refines hRef
        have hlen_le : P.rightPt k - P.leftPt k ≤ P.mesh := P.width_le_mesh k
        have hP₀_mesh : P₀.mesh = (b - a) / (m : ℝ) := (TINT_LEM_00003_equidistant_mesh hab m hm_pos).2.2
        linarith
      let I : Fin P.n → Set (Set.Icc a b) := fun k =>
        if k.val = 0 then { t : Set.Icc a b | t.1 ≤ P.rightPt k }
        else { t : Set.Icc a b | P.leftPt k < t.1 ∧ t.1 ≤ P.rightPt k }
      have hIm : ∀ k, I k ∈ (TINT_DEF_00061_borelSigmaTop T).sets := fun k => by
        dsimp only [I]; split_ifs; exact iccTop_Iic_borel a b _; exact iccTop_Ioc_borel a b _ _
      have hdiff_eq : ∀ k : Fin P.n, α (P.rightPt k) - α (P.leftPt k) = fval ν (I k) := by
        intro k
        have hLR := P.leftPt_lt_rightPt k
        have ha_le_L : a ≤ P.leftPt k := (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt hLR))).1
        have ha_lt_R : a < P.rightPt k := lt_of_le_of_lt ha_le_L hLR
        dsimp only [α, TINT_COR_00027_nbvOfMeasure, I]
        rw [if_neg (not_le.mpr ha_lt_R)]
        by_cases hk0 : k.val = 0
        · rw [if_pos hk0]
          have hLa : P.leftPt k = a := by
            have hkEq : k = ⟨0, P.n_pos⟩ := Fin.ext hk0
            rw [hkEq]; exact P.pts_zero
          rw [hLa, if_pos le_rfl, sub_zero]
        · rw [if_neg hk0]
          have ha_lt_L : a < P.leftPt k := by
            have h0lt : (0 : Fin (P.n + 1)) < ⟨k.val, by omega⟩ := Nat.pos_of_ne_zero hk0
            have := P.pts_strictMono h0lt
            rwa [P.pts_zero] at this
          rw [if_neg (not_le.mpr ha_lt_L)]
          have hsub : { t : Set.Icc a b | t.1 ≤ P.leftPt k } ⊆ { t : Set.Icc a b | t.1 ≤ P.rightPt k } :=
            fun t ht => le_trans ht (le_of_lt hLR)
          have hdiff : { t : Set.Icc a b | P.leftPt k < t.1 ∧ t.1 ≤ P.rightPt k } =
              { t : Set.Icc a b | t.1 ≤ P.rightPt k } \ { t : Set.Icc a b | t.1 ≤ P.leftPt k } := by
            ext t; simp [not_le, and_comm]
          rw [hdiff, fval_sdiff_eq ν (iccTop_Iic_borel a b (P.leftPt k)) (iccTop_Iic_borel a b (P.rightPt k)) hsub]
      -- Función escalonada `s(t) := ∑ k, f(ξ k) · 1_{I k}(t)` tiene integral `TINT_DEF_00010_rsSum f α P ξ`
      let sFun : Set.Icc a b → ℝ := fun t => ∑ k : Fin P.n, f (ξ.ξ k) * TINT_DEF_00024_indicator (I k) t
      have hs_int : L1IntegrableR (TINT_DEF_00048_totalVarMeasure ν.toSigned) sFun ∧
          TINT_DEF_00048_signedIntegral ν (ofRealFun sFun) = TINT_DEF_00010_rsSum f α P ξ := by
        have hfin_s : ∀ F : Finset (Fin P.n),
            L1IntegrableR (TINT_DEF_00048_totalVarMeasure ν.toSigned)
              (fun t => ∑ k ∈ F, f (ξ.ξ k) * TINT_DEF_00024_indicator (I k) t) ∧
            TINT_DEF_00048_signedIntegral ν
              (ofRealFun fun t => ∑ k ∈ F, f (ξ.ξ k) * TINT_DEF_00024_indicator (I k) t) =
              ∑ k ∈ F, f (ξ.ξ k) * (α (P.rightPt k) - α (P.leftPt k)) := by
          intro F
          classical
          induction F using Finset.induction_on with
          | empty =>
            have h0L1 : L1IntegrableR (TINT_DEF_00048_totalVarMeasure ν.toSigned) (fun _ => 0) :=
              c0_l1Integrable_finiteMeasure T _ hfin_tv (c0_zero T)
            refine ⟨by simpa using h0L1, ?_⟩
            have h0 := TINT_PRO_00054_signedIntegral_props.1 ν 0 0 h0L1 h0L1
            have hEq : TINT_DEF_00028_l1Add (fun x => extSmul 0 (ofRealFun (fun _ : Set.Icc a b => (0 : ℝ)) x))
                (fun x => extSmul 0 (ofRealFun (fun _ : Set.Icc a b => (0 : ℝ)) x)) =
                ofRealFun (fun _ : Set.Icc a b => (0 : ℝ)) := by
              funext x; unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure
              simp only [TINT_DEF_00015_mulPartial]; simp
            rw [hEq] at h0; simpa using h0
          | @insert k s hk ih =>
            have hIkL1 := (l1IntegralR_indicator_eq (TINT_DEF_00048_totalVarMeasure ν.toSigned) hfin_tv (hIm k)).1
            have hlin1 := TINT_PRO_00033_linearity (TINT_DEF_00048_totalVarMeasure ν.toSigned) hIkL1 ih.1 (f (ξ.ξ k)) 1
            have hlin2 := TINT_PRO_00054_signedIntegral_props.1 ν (f (ξ.ξ k)) 1 hIkL1 ih.1
            have hEq : TINT_DEF_00028_l1Add
                (fun t => extSmul (f (ξ.ξ k)) (ofRealFun (TINT_DEF_00024_indicator (I k)) t))
                (fun t => extSmul 1 (ofRealFun (fun t => ∑ j ∈ s, f (ξ.ξ j) * TINT_DEF_00024_indicator (I j) t) t)) =
                ofRealFun (fun t => ∑ j ∈ insert k s, f (ξ.ξ j) * TINT_DEF_00024_indicator (I j) t) := by
              funext t; unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure
              simp only [TINT_DEF_00015_mulPartial, Finset.sum_insert hk, one_mul]
            rw [hEq] at hlin1 hlin2
            refine ⟨hlin1.1, ?_⟩
            rw [hlin2, signedIntegral_indicator_eq ν (hIm k), ih.2, Finset.sum_insert hk, hdiff_eq k]; ring
        exact hfin_s Finset.univ
      -- `|sFun t - f t.1| < ε / (Mν + 1)` en todo `t ∈ [a, b]`
      have hs_close : ∀ t : Set.Icc a b, |sFun t - f t.1| ≤ ε / (Mν + 1) := fun t => by
        -- Hallamos el único `k` con `t ∈ I k`
        have hexk : ∃ k : Fin P.n, t ∈ I k ∧ ∀ j : Fin P.n, j ≠ k → t ∉ I j := by
          have hI_disj : Pairwise (fun i j => Disjoint (I i) (I j)) := fun i j hij => by
            wlog hlt : i.val < j.val generalizing i j
            · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hij (Fin.ext h.symm)))).symm
            have hj0 : j.val ≠ 0 := by omega
            have hrij : P.rightPt i ≤ P.leftPt j := P.pts_strictMono.monotone (Nat.succ_le_of_lt hlt)
            refine Set.disjoint_left.mpr fun z hzi hzj => ?_
            dsimp only [I] at hzi hzj; rw [if_neg hj0] at hzj
            split_ifs at hzi
            · have hzi' : z.1 ≤ P.rightPt i := hzi
              have hzj' : P.leftPt j < z.1 ∧ z.1 ≤ P.rightPt j := hzj
              linarith [hzi', hzj'.1]
            · have hzi' : P.leftPt i < z.1 ∧ z.1 ≤ P.rightPt i := hzi
              have hzj' : P.leftPt j < z.1 ∧ z.1 ≤ P.rightPt j := hzj
              linarith [hzi'.2, hzj'.1]
          have hcov : ∃ k : Fin P.n, t ∈ I k := by
            by_cases hta : t.1 = a
            · refine ⟨⟨0, P.n_pos⟩, ?_⟩
              dsimp only [I]; rw [if_pos rfl]
              have hL0 : P.leftPt ⟨0, P.n_pos⟩ = a := P.pts_zero
              show t.1 ≤ P.rightPt ⟨0, P.n_pos⟩
              linarith [P.leftPt_lt_rightPt ⟨0, P.n_pos⟩, hta]
            · have hex : ∃ k : ℕ, ∃ hk : k < P.n, t.1 ≤ P.rightPt ⟨k, hk⟩ := by
                refine ⟨P.n - 1, Nat.sub_lt P.n_pos zero_lt_one, ?_⟩
                unfold TINT_DEF_00003_Partition.rightPt
                have hpt : P.pts (⟨P.n - 1, Nat.sub_lt P.n_pos zero_lt_one⟩ : Fin P.n).succ = b := by
                  convert P.pts_last; exact Fin.ext (Nat.sub_add_cancel P.n_pos)
                rw [hpt]; exact t.2.2
              classical
              let k0 := Nat.find hex
              obtain ⟨hk0_lt, hxle⟩ := Nat.find_spec hex
              refine ⟨⟨k0, hk0_lt⟩, ?_⟩
              dsimp only [I]
              by_cases hk0 : k0 = 0
              · rw [if_pos hk0]; exact hxle
              · rw [if_neg hk0]; refine ⟨?_, hxle⟩
                have hnot := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
                push Not at hnot
                have h1 := hnot (by omega)
                have hEqPt : P.rightPt ⟨k0 - 1, by omega⟩ = P.leftPt ⟨k0, hk0_lt⟩ := by
                  unfold TINT_DEF_00003_Partition.rightPt TINT_DEF_00003_Partition.leftPt
                  congr 1; exact Fin.ext (by dsimp; omega)
                rwa [← hEqPt]
          obtain ⟨k, htk⟩ := hcov
          exact ⟨k, htk, fun j hjk htj => Set.disjoint_left.mp (hI_disj hjk) htj htk⟩
        obtain ⟨k, htk, hunik⟩ := hexk
        have hs_val : sFun t = f (ξ.ξ k) := by
          dsimp only [sFun]
          rw [Finset.sum_eq_single k]
          · unfold TINT_DEF_00024_indicator; rw [if_pos htk, mul_one]
          · intro j _ hjk; unfold TINT_DEF_00024_indicator; rw [if_neg (hunik j hjk), mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ k))
        rw [hs_val]
        have ht_in : t.1 ∈ Set.Icc (P.leftPt k) (P.rightPt k) := by
          dsimp only [I] at htk
          split_ifs at htk with hk0
          · have hLa : P.leftPt k = a := by
              have hkEq : k = ⟨0, P.n_pos⟩ := Fin.ext hk0
              rw [hkEq]; exact P.pts_zero
            exact ⟨hLa.symm ▸ t.2.1, htk⟩
          · exact ⟨le_of_lt htk.1, htk.2⟩
        have hξ_in : ξ.ξ k ∈ Set.Icc (P.leftPt k) (P.rightPt k) := ξ.mem_sub k
        have hdist : dist (ξ.ξ k) t.1 < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hξ_in.1, ht_in.2, hsub_lt k], by linarith [hξ_in.2, ht_in.1, hsub_lt k]⟩
        have hball := hδball (ξ.ξ k) (P.subinterval_subset_Icc k hξ_in) t.1 t.2 hdist
        rw [Real.dist_eq] at hball; exact le_of_lt hball
      -- Acotamos `|∫ sFun dν - ∫ f dν| ≤ (ε / (Mν + 1)) · Mν < ε`
      have hfL1 := c0_l1Integrable_finiteMeasure T _ hfin_tv ((iccTop_isC0_iff_continuousOn f).mpr hf)
      have hdiff_L1 := (TINT_PRO_00033_linearity (TINT_DEF_00048_totalVarMeasure ν.toSigned) hs_int.1 hfL1 1 (-1)).1
      have hdiff_int := TINT_PRO_00054_signedIntegral_props.1 ν 1 (-1) hs_int.1 hfL1
      have hEq : TINT_DEF_00028_l1Add (fun t => extSmul 1 (ofRealFun sFun t))
          (fun t => extSmul (-1) (ofRealFun (fun t : Set.Icc a b => f t.1) t)) =
          ofRealFun (fun t => sFun t - f t.1) := by
        funext t; unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure
        simp only [TINT_DEF_00015_mulPartial]; congr 1; ring
      rw [hEq] at hdiff_L1 hdiff_int
      have hbd := TINT_PRO_00054_signedIntegral_props.2.2 ν hdiff_L1
      have hdom : ∀ t, extAbs (ofRealFun (fun z => sFun z - f z.1) t) ≤
          ofReal (ε / (Mν + 1)) * TINT_DEF_00024_nnIndicator Set.univ t := fun t => by
        dsimp only [ofRealFun]; rw [Chapter6.DominatedConvergence.extAbs_finite]
        unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_univ t), mul_one,
          ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (by positivity)]
        exact hs_close t
      have hle_nn := (TINT_PRO_00032_mono_homog_null (TINT_DEF_00048_totalVarMeasure ν.toSigned) _ _).1 hdom
      rw [(TINT_PRO_00032_mono_homog_null (TINT_DEF_00048_totalVarMeasure ν.toSigned)
          (TINT_DEF_00024_nnIndicator Set.univ) (fun _ => 0)).2.2.1 _ (by positivity),
        nnIntegral_nnIndicator_eq _ (TINT_DEF_00061_borelSigmaTop T).univ_mem, tvNorm_finite ν,
        ofReal_of_nonneg (by positivity), finite_mul_finite] at hle_nn
      obtain ⟨rD, hrD, hEqD⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hle_nn (finite_lt_posInf _ _))
      rw [hEqD] at hbd hle_nn
      have hleR : rD ≤ ε / (Mν + 1) * Mν := hle_nn
      have hltε : ε / (Mν + 1) * Mν < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      have hSubEq : TINT_DEF_00010_rsSum f α P ξ - TINT_DEF_00048_signedIntegral ν (ofRealFun fun t : Set.Icc a b => f t.1) =
          TINT_DEF_00048_signedIntegral ν (ofRealFun fun t => sFun t - f t.1) := by
        rw [← hs_int.2, hdiff_int]; ring
      rw [hSubEq]
      exact lt_of_le_of_lt hbd (lt_of_le_of_lt hleR hltε)
    exact ⟨⟨_, hHas⟩, (hasRSIntegral_iff_eq hHas).symm⟩
  -- Auxiliar C: recuperación de `α` desde `Λ_α(f) := ∫_a^b f dα` vía RMK + DCT + integración por partes
  have hsurj_nbv : ∀ α : ℝ → ℝ, TINT_COR_00027_IsNBV hab α →
      ∃ ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
        TINT_DEF_00048_tvNorm ν ≤ TINT_DEF_00011_totalVar a b α ∧
        (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
          TINT_DEF_00048_signedIntegral ν (ofRealFun fun t : Set.Icc a b => f t.1) =
            TINT_DEF_00010_rsIntegral hab f α) ∧
        (∀ x ∈ Set.Icc a b, TINT_COR_00027_nbvOfMeasure ν x = α x) := by
    intro α hα
    -- Extendemos cada `g : Set.Icc a b → ℝ` a `ℝ → ℝ` (con valor `0` fuera) para aplicar `rsIntegral`
    let extR : (Set.Icc a b → ℝ) → (ℝ → ℝ) := fun g x =>
      if h : x ∈ Set.Icc a b then g ⟨x, h⟩ else 0
    have hextR_cont : ∀ g : Set.Icc a b → ℝ, TINT_DEF_00062_IsC0 T g → ContinuousOn (extR g) (Set.Icc a b) := by
      intro g hg
      have hEq : (fun t : Set.Icc a b => extR g t.1) = g := funext fun t => dif_pos t.2
      exact (iccTop_isC0_iff_continuousOn (extR g)).mp (hEq.symm ▸ hg)
    let Λα : (Set.Icc a b → ℝ) → ℝ := fun g => TINT_DEF_00010_rsIntegral hab (extR g) α
    have hΛα_bdd : TINT_PRO_00075_IsBoundedC0Functional T Λα := by
      have hV_nn : 0 ≤ TINT_DEF_00011_totalVar a b α := by
        unfold TINT_DEF_00011_totalVar; rw [dif_pos hab]
        exact Real.sSup_nonneg (by rintro _ ⟨P, rfl⟩; exact Finset.sum_nonneg fun _ _ => abs_nonneg _)
      refine ⟨fun g₁ g₂ hg₁ hg₂ c₁ c₂ => ?_, TINT_DEF_00011_totalVar a b α, hV_nn, fun g hg => ?_⟩
      · have hi1 := (TINT_THM_00018_continuous_bv_integrable hab (hextR_cont g₁ hg₁) hα.1).1
        have hi2 := (TINT_THM_00018_continuous_bv_integrable hab (hextR_cont g₂ hg₂) hα.1).1
        have hs1 := TINT_PRO_00017_smul_left c₁ hi1
        have hs2 := TINT_PRO_00017_smul_left c₂ hi2
        have hadd := TINT_PRO_00017_add_left hs1.1 hs2.1
        have hcongr : TINT_DEF_00010_HasRSIntegral hab (extR (fun t => c₁ * g₁ t + c₂ * g₂ t)) α
            (c₁ * Λα g₁ + c₂ * Λα g₂) := by
          intro ε hε
          obtain ⟨P₀, hP₀⟩ := rsIntegral_spec hadd.1 ε hε
          refine ⟨P₀, fun P hRef ξ => ?_⟩
          have hsumEq : TINT_DEF_00010_rsSum (extR (fun t => c₁ * g₁ t + c₂ * g₂ t)) α P ξ =
              TINT_DEF_00010_rsSum (fun x => c₁ * extR g₁ x + c₂ * extR g₂ x) α P ξ := by
            unfold TINT_DEF_00010_rsSum
            refine Finset.sum_congr rfl fun k _ => ?_
            have hx := P.subinterval_subset_Icc k (ξ.mem_sub k)
            dsimp only [extR]; rw [dif_pos hx, dif_pos hx, dif_pos hx]
          rw [hsumEq, ← hs1.2, ← hs2.2, ← hadd.2]; exact hP₀ P hRef ξ
        exact hasRSIntegral_iff_eq hcongr
      · have hbd := (TINT_THM_00018_continuous_bv_integrable hab (hextR_cont g hg) hα.1).2.2
        have hsup_le : sSup ((fun x => |extR g x|) '' Set.Icc a b) ≤ TINT_DEF_00062_supNorm g := by
          refine Real.sSup_le ?_ (supNorm_nonneg g)
          rintro _ ⟨x, hx, rfl⟩
          dsimp only [extR]; rw [dif_pos hx]
          exact abs_le_supNorm T hg ⟨x, hx⟩
        exact hbd.trans (by nlinarith)
    have hΛα_norm_le : TINT_PRO_00075_opNorm T Λα ≤ TINT_DEF_00011_totalVar a b α := by
      have hV_nn : 0 ≤ TINT_DEF_00011_totalVar a b α := by
        unfold TINT_DEF_00011_totalVar; rw [dif_pos hab]
        exact Real.sSup_nonneg (by rintro _ ⟨P, rfl⟩; exact Finset.sum_nonneg fun _ _ => abs_nonneg _)
      refine opNorm_le_of_bound hV_nn fun g hg hg1 => ?_
      have hbd := (TINT_THM_00018_continuous_bv_integrable hab (hextR_cont g hg) hα.1).2.2
      have hsup_le : sSup ((fun x => |extR g x|) '' Set.Icc a b) ≤ 1 := by
        refine Real.sSup_le ?_ zero_le_one
        rintro _ ⟨x, hx, rfl⟩
        dsimp only [extR]; rw [dif_pos hx]
        exact (abs_le_supNorm T hg ⟨x, hx⟩).trans hg1
      exact hbd.trans (by nlinarith)
    obtain ⟨⟨ν, hνR⟩, ⟨hν_rep, hν_norm, _⟩, _⟩ := (TINT_THM_00089_riesz_markov_kakutani_C0 T hLCH).2.2.2 Λα hΛα_bdd
    have hν_rs_eq : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
        TINT_DEF_00048_signedIntegral ν (ofRealFun fun t : Set.Icc a b => f t.1) =
          TINT_DEF_00010_rsIntegral hab f α := by
      intro f hf
      have h1 := hν_rep (fun t : Set.Icc a b => f t.1) ((iccTop_isC0_iff_continuousOn f).mpr hf)
      have hcongr : TINT_DEF_00010_rsIntegral hab (extR fun t : Set.Icc a b => f t.1) α =
          TINT_DEF_00010_rsIntegral hab f α := by
        have hif := (TINT_THM_00018_continuous_bv_integrable hab hf hα.1).1
        refine hasRSIntegral_iff_eq ?_
        intro ε hε
        obtain ⟨P₀, hP₀⟩ := rsIntegral_spec hif ε hε
        refine ⟨P₀, fun P hRef ξ => ?_⟩
        have hsumEq : TINT_DEF_00010_rsSum (extR fun t : Set.Icc a b => f t.1) α P ξ =
            TINT_DEF_00010_rsSum f α P ξ := by
          unfold TINT_DEF_00010_rsSum
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [extR]; rw [dif_pos (P.subinterval_subset_Icc k (ξ.mem_sub k))]
        rw [hsumEq]; exact hP₀ P hRef ξ
      exact h1.trans hcongr
    -- Verificamos `TINT_COR_00027_nbvOfMeasure ν x = α x` para todo `x ∈ [a, b]`
    have hα_eq : ∀ x ∈ Set.Icc a b, TINT_COR_00027_nbvOfMeasure ν x = α x := by
      intro x hx
      by_cases hxa : x = a
      · subst hxa; rw [hα.2.1]; exact if_pos le_rfl
      · by_cases hxb : x = b
        · rw [hxb]
          have h1 := hν_rs_eq (fun _ => 1) continuousOn_const
          have hU_eq : { t : Set.Icc a b | t.1 ≤ b } = Set.univ := by ext t; simp [t.2.2]
          have hLHS : TINT_DEF_00048_signedIntegral ν (ofRealFun fun _ : Set.Icc a b => (1 : ℝ)) =
              fval ν Set.univ := by
            have hEq : (fun _ : Set.Icc a b => (1 : ℝ)) = TINT_DEF_00024_indicator Set.univ := by
              funext _; unfold TINT_DEF_00024_indicator; simp
            rw [hEq]; exact signedIntegral_indicator_eq ν (TINT_DEF_00061_borelSigmaTop T).univ_mem
          have hRHS : TINT_DEF_00010_rsIntegral hab (fun _ => 1) α = α b - α a := by
            refine hasRSIntegral_iff_eq ?_
            intro ε hε
            refine ⟨TINT_LEM_00003_equidistant hab 1 le_rfl, fun P _ ξ => ?_⟩
            unfold TINT_DEF_00010_rsSum
            have htele : (∑ k : Fin P.n, 1 * (α (P.rightPt k) - α (P.leftPt k))) = α b - α a := by
              simp only [one_mul]; exact sum_partition_sub P α
            rw [htele, sub_self, abs_zero]; exact hε
          dsimp only [TINT_COR_00027_nbvOfMeasure]
          rw [if_neg (not_le.mpr hab), hU_eq, ← hLHS, h1, hRHS, hα.2.1, sub_zero]
        · -- Caso `x ∈ (a, b)`: aproximación continua por rampas `φ_n ↓ 1_{[a, x]}`
          have hxoo : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
          let δn : ℕ → ℝ := fun n => min ((b - x) / 2) (1 / ((n : ℝ) + 1))
          have hδn_pos : ∀ n, 0 < δn n := fun n => lt_min (half_pos (sub_pos.mpr hxoo.2)) (by positivity)
          have hδn_le_bx : ∀ n, x + δn n < b := fun n => by
            have h1 : δn n ≤ (b - x) / 2 := min_le_left _ _; linarith [hxoo.2]
          let φ : ℕ → ℝ → ℝ := fun n t =>
            if t ≤ x then 1 else if t ≤ x + δn n then 1 - (t - x) / δn n else 0
          have hφ_eq : ∀ n, φ n = fun t => max 0 (min 1 (1 - (t - x) / δn n)) := fun n => by
            funext t; dsimp only [φ]
            have hd := hδn_pos n
            by_cases h1 : t ≤ x
            · rw [if_pos h1]
              have hge1 : 1 ≤ 1 - (t - x) / δn n := by
                have : (t - x) / δn n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hd)
                linarith
              rw [min_eq_left hge1, max_eq_right zero_le_one]
            · push Not at h1
              rw [if_neg (not_le.mpr h1)]
              by_cases h2 : t ≤ x + δn n
              · rw [if_pos h2]
                have hle1 : 1 - (t - x) / δn n ≤ 1 := by
                  have : 0 < (t - x) / δn n := div_pos (by linarith) hd
                  linarith
                have hge0 : 0 ≤ 1 - (t - x) / δn n := by
                  have : (t - x) / δn n ≤ 1 := (div_le_one hd).mpr (by linarith)
                  linarith
                rw [min_eq_right hle1, max_eq_right hge0]
              · push Not at h2
                rw [if_neg (not_le.mpr h2)]
                have hle0 : 1 - (t - x) / δn n ≤ 0 := by
                  have : 1 < (t - x) / δn n := (one_lt_div hd).mpr (by linarith)
                  linarith
                rw [min_eq_right (by linarith), max_eq_left hle0]
          have hφ_cont : ∀ n, Continuous (φ n) := fun n => by rw [hφ_eq n]; fun_prop
          have hφ_anti : ∀ n s t, s ≤ t → φ n t ≤ φ n s := fun n s t hst => by
            rw [hφ_eq n]
            have hdiv : (s - x) / δn n ≤ (t - x) / δn n :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt (hδn_pos n))
            exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
          have hφ_bd : ∀ n t, 0 ≤ φ n t ∧ φ n t ≤ 1 := fun n t => by
            dsimp only [φ]; have hd := hδn_pos n
            split_ifs with h1 h2
            · exact ⟨zero_le_one, le_rfl⟩
            · have hpos : 0 < (t - x) / δn n := div_pos (by linarith [not_le.mp h1]) hd
              have hle1 : (t - x) / δn n ≤ 1 := (div_le_one hd).mpr (by linarith)
              exact ⟨by linarith, by linarith⟩
            · exact ⟨le_rfl, zero_le_one⟩
          -- Límite izquierdo: `∫ φ_n dν → ν([a, x]) = α_ν(x)` por DCT aplicado a `ν^+` y `ν^-`
          have hφ_lim_pt : ∀ t : Set.Icc a b, Tendsto (fun n => φ n t.1) atTop
              (nhds (TINT_DEF_00024_indicator { z : Set.Icc a b | z.1 ≤ x } t)) := fun t => by
            unfold TINT_DEF_00024_indicator
            simp only [Set.mem_setOf_eq]
            by_cases htx : t.1 ≤ x
            · rw [if_pos htx]
              have hEq : (fun n => φ n t.1) = fun _ => 1 := funext fun n => by dsimp only [φ]; rw [if_pos htx]
              rw [hEq]; exact tendsto_const_nhds
            · rw [if_neg htx]
              have hgt : 0 < t.1 - x := sub_pos.mpr (not_le.mp htx)
              obtain ⟨N, hN⟩ := exists_nat_one_div_lt hgt
              refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
              dsimp only [φ]
              rw [if_neg htx]
              have hle : δn n ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
              have hleN : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity) (by gcongr)
              rw [if_neg (not_le.mpr (by linarith))]
          have hfin_tv := (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.2.2.1.mp ν.isFinite
          have hfin_p : TINT_DEF_00020_IsFinite (TINT_DEF_00048_posVarMeasure ν.toSigned) :=
            lt_of_le_of_lt (le_add_right _ _) hfin_tv
          have hfin_n : TINT_DEF_00020_IsFinite (TINT_DEF_00048_negVarMeasure ν.toSigned) :=
            (TINT_THM_00060_jordan_decomposition ν.toSigned).2.1
          have hlim_ν : Tendsto (fun n => TINT_DEF_00048_signedIntegral ν (ofRealFun fun t : Set.Icc a b => φ n t.1))
              atTop (nhds (fval ν { z : Set.Icc a b | z.1 ≤ x })) := by
            have h1_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00061_borelSigmaTop T)
                (TINT_DEF_00024_nnIndicator (Set.univ : Set (Set.Icc a b))) := by
              intro r; by_cases hr : r < 1
              · by_cases hr0 : r < 0
                · have : { t : Set.Icc a b | TINT_DEF_00015_ExtReal.finite r < (TINT_DEF_00024_nnIndicator Set.univ t).toExtReal } = Set.univ := by
                    ext t; simp [TINT_DEF_00024_nnIndicator]; show r < 1; exact hr
                  rw [this]; exact (TINT_DEF_00061_borelSigmaTop T).univ_mem
                · have : { t : Set.Icc a b | TINT_DEF_00015_ExtReal.finite r < (TINT_DEF_00024_nnIndicator Set.univ t).toExtReal } = Set.univ := by
                    ext t; simp [TINT_DEF_00024_nnIndicator]; show r < 1; exact hr
                  rw [this]; exact (TINT_DEF_00061_borelSigmaTop T).univ_mem
              · have : { t : Set.Icc a b | TINT_DEF_00015_ExtReal.finite r < (TINT_DEF_00024_nnIndicator Set.univ t).toExtReal } = ∅ := by
                  ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                  unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_univ t)]
                  exact hr
                rw [this]; exact (TINT_DEF_00061_borelSigmaTop T).empty_mem
            have hφ_m : ∀ n, TINT_DEF_00023_RealMeasurable (TINT_DEF_00061_borelSigmaTop T) (fun t : Set.Icc a b => φ n t.1) :=
              fun n => (c0_l1Integrable_finiteMeasure T _ hfin_p ((iccTop_isC0_iff_continuousOn (φ n)).mpr (hφ_cont n).continuousOn)).1
            have hdom_φ : ∀ n (t : Set.Icc a b), ofReal |φ n t.1| ≤ TINT_DEF_00024_nnIndicator Set.univ t := fun n t => by
              unfold TINT_DEF_00024_nnIndicator; rw [if_pos (Set.mem_univ t),
                abs_of_nonneg (hφ_bd n t.1).1, ofReal_of_nonneg (hφ_bd n t.1).1]
              exact (hφ_bd n t.1).2
            have hdct_p := (TINT_THM_00031_dominated_convergence_real (TINT_DEF_00048_posVarMeasure ν.toSigned)
              (fun n (t : Set.Icc a b) => φ n t.1) (TINT_DEF_00024_indicator { z : Set.Icc a b | z.1 ≤ x })
              (TINT_DEF_00024_nnIndicator Set.univ) hφ_m (realMeasurable_indicator (iccTop_Iic_borel a b x)) h1_m
              (by rw [nnIntegral_nnIndicator_eq _ (TINT_DEF_00061_borelSigmaTop T).univ_mem]; exact hfin_p)
              (ae_of_all _ hφ_lim_pt) (fun n => ae_of_all _ (hdom_φ n))).2.2.2
            have hdct_n := (TINT_THM_00031_dominated_convergence_real (TINT_DEF_00048_negVarMeasure ν.toSigned)
              (fun n (t : Set.Icc a b) => φ n t.1) (TINT_DEF_00024_indicator { z : Set.Icc a b | z.1 ≤ x })
              (TINT_DEF_00024_nnIndicator Set.univ) hφ_m (realMeasurable_indicator (iccTop_Iic_borel a b x)) h1_m
              (by rw [nnIntegral_nnIndicator_eq _ (TINT_DEF_00061_borelSigmaTop T).univ_mem]; exact hfin_n)
              (ae_of_all _ hφ_lim_pt) (fun n => ae_of_all _ (hdom_φ n))).2.2.2
            have hdiff_lim := hdct_p.sub hdct_n
            rw [← signedIntegral_indicator_eq ν (iccTop_Iic_borel a b x)]
            exact hdiff_lim
          -- Límite derecho: `∫_a^b φ_n dα → α x` por integración por partes + continuidad por la derecha de `α`
          have hlim_rs : Tendsto (fun n => TINT_DEF_00010_rsIntegral hab (φ n) α) atTop (nhds (α x)) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨γ, hγ, hγball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hα.2.2 x hxoo) (ε / 2) (half_pos hε)
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hγ
            refine ⟨N, fun n hn => ?_⟩
            have hδlt : δn n < γ := lt_of_le_of_lt ((min_le_right _ _).trans
              (one_div_le_one_div_of_le (by positivity) (by gcongr))) hN
            have hφ_rs := (TINT_THM_00018_continuous_bv_integrable hab (hφ_cont n).continuousOn hα.1).1
            have hibp := TINT_THM_00017_integration_by_parts hab hφ_rs
            -- `∫_a^b φ_n dα = φ_n(b) α(b) - φ_n(a) α(a) - ∫_a^b α dφ_n = - ∫_a^b α dφ_n`
            have hφa : φ n a = 1 := by dsimp only [φ]; rw [if_pos (le_of_lt hxoo.1)]
            have hφb : φ n b = 0 := by
              dsimp only [φ]; rw [if_neg (not_le.mpr hxoo.2), if_neg (not_le.mpr (hδn_le_bx n))]
            have heval0 : TINT_NOT_00001_evalBar (fun t => φ n t * α t) a b = 0 := by
              unfold TINT_NOT_00001_evalBar; dsimp only; rw [hφb, hφa, hα.2.1]; ring
            -- Acotamos `|∫_a^b α dφ_n + α x| ≤ ε / 2` directamente desde la suma de Riemann–Stieltjes de `α` contra `φ_n`
            have hα_close : ∀ t ∈ Set.Icc x (x + δn n), |α t - α x| ≤ ε / 2 := fun t ht => by
              by_cases htx : t = x
              · subst htx; rw [sub_self, abs_zero]; linarith
              · have h1 := hγball (lt_of_le_of_ne ht.1 (Ne.symm htx))
                  (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_le_of_ne ht.1 (Ne.symm htx)))]; linarith [ht.2])
                rw [Real.dist_eq] at h1; exact le_of_lt h1
            have hbd_ibp : |TINT_DEF_00010_rsIntegral hab α (φ n) - (-α x)| < ε := by
              obtain ⟨P₀, hP₀⟩ := rsIntegral_spec hibp.1 (ε / 4) (by linarith)
              -- Insertamos `x` y `x + δn n` en `P₀` para formar una partición `P ⪰ P₀`
              let P : TINT_DEF_00003_Partition a b hab :=
                { nodes := P₀.nodes ∪ {x, x + δn n}
                  left_mem := Finset.mem_union_left _ P₀.left_mem
                  right_mem := Finset.mem_union_left _ P₀.right_mem
                  subset_Icc := fun z hz => by
                    rcases Finset.mem_union.mp hz with h1 | h2
                    · exact P₀.subset_Icc z h1
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
                      rcases h2 with rfl | rfl
                      · exact ⟨le_of_lt hxoo.1, le_of_lt hxoo.2⟩
                      · exact ⟨by linarith [hxoo.1, hδn_pos n], le_of_lt (hδn_le_bx n)⟩ }
              let ξ : TINT_DEF_00003_Tag P := { ξ := fun k => P.leftPt k, mem_sub := fun k => ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩ }
              have hPerr := hP₀ P Finset.subset_union_left ξ
              -- Evaluamos `rsSum α (φ n) P ξ` comparándolo con `-α x = ∑_k (α x) · (φ_n(rightPt k) - φ_n(leftPt k))`
              have htele : (∑ k : Fin P.n, α x * (φ n (P.rightPt k) - φ n (P.leftPt k))) = -α x := by
                rw [← Finset.mul_sum, sum_partition_sub P (φ n), hφb, hφa]; ring
              have hsum_diff : |TINT_DEF_00010_rsSum α (φ n) P ξ - (-α x)| ≤ ε / 2 := by
                rw [← htele]; unfold TINT_DEF_00010_rsSum
                rw [← Finset.sum_sub_distrib]
                have h1 : |∑ k : Fin P.n, (α (P.leftPt k) * (φ n (P.rightPt k) - φ n (P.leftPt k)) -
                      α x * (φ n (P.rightPt k) - φ n (P.leftPt k)))| ≤
                    ∑ k : Fin P.n, |α (P.leftPt k) - α x| * (φ n (P.leftPt k) - φ n (P.rightPt k)) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                  have hanti : φ n (P.rightPt k) ≤ φ n (P.leftPt k) :=
                    hφ_anti n _ _ (le_of_lt (P.leftPt_lt_rightPt k))
                  have hEq : α (P.leftPt k) * (φ n (P.rightPt k) - φ n (P.leftPt k)) -
                      α x * (φ n (P.rightPt k) - φ n (P.leftPt k)) =
                      -(α (P.leftPt k) - α x) * (φ n (P.leftPt k) - φ n (P.rightPt k)) := by ring
                  rw [hEq, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hanti)]
                have h2 : ∑ k : Fin P.n, |α (P.leftPt k) - α x| * (φ n (P.leftPt k) - φ n (P.rightPt k)) ≤
                    ∑ k : Fin P.n, (ε / 2) * (φ n (P.leftPt k) - φ n (P.rightPt k)) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  by_cases hL1 : P.rightPt k ≤ x
                  · have hL0 : P.leftPt k ≤ x := le_trans (le_of_lt (P.leftPt_lt_rightPt k)) hL1
                    dsimp only [φ]; rw [if_pos hL0, if_pos hL1, sub_self, mul_zero, mul_zero]
                  · by_cases hL2 : x + δn n ≤ P.leftPt k
                    · have hφ_zero : ∀ t, x + δn n ≤ t → φ n t = 0 := fun t ht => by
                        rw [hφ_eq n]; dsimp only
                        have hge1 : 1 ≤ (t - x) / δn n := (one_le_div (hδn_pos n)).mpr (by linarith)
                        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
                      rw [hφ_zero (P.leftPt k) hL2, hφ_zero (P.rightPt k) (hL2.trans (le_of_lt (P.leftPt_lt_rightPt k))),
                        sub_self, mul_zero, mul_zero]
                    · push Not at hL1 hL2
                      -- Como `x ∈ P.nodes` y `P.rightPt k > x`, se cumple `x ≤ P.leftPt k < x + δn n`
                      have hx_mem : x ∈ P.nodes := Finset.mem_union_right _ (by simp)
                      have hx_le_L : x ≤ P.leftPt k := by
                        by_contra hlt; push Not at hlt
                        exact P.no_node_strictly_between k hx_mem ⟨hlt, hL1⟩
                      have hanti : φ n (P.rightPt k) ≤ φ n (P.leftPt k) :=
                        hφ_anti n _ _ (le_of_lt (P.leftPt_lt_rightPt k))
                      exact mul_le_mul_of_nonneg_right (hα_close (P.leftPt k) ⟨hx_le_L, le_of_lt hL2⟩)
                        (sub_nonneg.mpr hanti)
                have h3 : ∑ k : Fin P.n, (ε / 2) * (φ n (P.leftPt k) - φ n (P.rightPt k)) = ε / 2 := by
                  rw [← Finset.mul_sum]
                  have hsum : (∑ k : Fin P.n, (φ n (P.leftPt k) - φ n (P.rightPt k))) = φ n a - φ n b := by
                    have h := sum_partition_sub P (φ n)
                    have hneg : (∑ k : Fin P.n, (φ n (P.leftPt k) - φ n (P.rightPt k))) =
                        -(∑ k : Fin P.n, (φ n (P.rightPt k) - φ n (P.leftPt k))) := by
                      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
                    linarith
                  rw [hsum, hφa, hφb]; ring
                exact h1.trans (h2.trans (le_of_eq h3))
              have htri := abs_sub_le (TINT_DEF_00010_rsIntegral hab α (φ n)) (TINT_DEF_00010_rsSum α (φ n) P ξ) (-α x)
              rw [abs_sub_comm (TINT_DEF_00010_rsIntegral hab α (φ n)) (TINT_DEF_00010_rsSum α (φ n) P ξ)] at htri
              linarith
            have hEq_int : TINT_DEF_00010_rsIntegral hab (φ n) α - α x =
                -(TINT_DEF_00010_rsIntegral hab α (φ n) - (-α x)) := by
              have h := hibp.2; rw [heval0] at h; linarith
            rw [Real.dist_eq, hEq_int, abs_neg]; exact hbd_ibp
          have hseq_eq : (fun n => TINT_DEF_00048_signedIntegral ν (ofRealFun fun t : Set.Icc a b => φ n t.1)) =
              fun n => TINT_DEF_00010_rsIntegral hab (φ n) α := funext fun n => hν_rs_eq (φ n) (hφ_cont n).continuousOn
          rw [hseq_eq] at hlim_ν
          dsimp only [TINT_COR_00027_nbvOfMeasure]
          rw [if_neg (not_le.mpr hxoo.1)]
          exact tendsto_nhds_unique hlim_ν hlim_rs
    exact ⟨ν, hν_norm.le.trans hΛα_norm_le, hν_rs_eq, hα_eq⟩
  -- Combinamos (1), (2), (3) y (4)
  have hpart2 : ∀ ν : TINT_DEF_00048_FiniteSignedSpace (TINT_DEF_00061_borelSigmaTop T),
      let α := TINT_COR_00027_nbvOfMeasure ν
      TINT_COR_00027_IsNBV hab α ∧
      TINT_DEF_00011_totalVar a b α = TINT_DEF_00048_tvNorm ν ∧
      (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
        TINT_DEF_00010_RSIntegrable hab f α ∧
        TINT_DEF_00048_signedIntegral ν (ofRealFun fun t : Set.Icc a b => f t.1) =
          TINT_DEF_00010_rsIntegral hab f α) := by
    intro ν
    dsimp only
    obtain ⟨hnbv, hle⟩ := hnbv_and_le ν
    obtain ⟨ν', htv', hrep', hαeq'⟩ := hsurj_nbv (TINT_COR_00027_nbvOfMeasure ν) hnbv
    -- Como `ν` y `ν'` coinciden en toda `f ∈ C([a, b])` (ambas integran a `∫ f dα_ν`), `ν' = ν` por inyectividad de RMK
    have hνEq : ν' = ν := by
      have h1 := (TINT_THM_00089_riesz_markov_kakutani_C0 T hLCH).2.2.1 ⟨ν', hall_radon ν'⟩ ⟨ν, hall_radon ν⟩
      have hsub := h1 fun g hg => by
        let extR : ℝ → ℝ := fun x => if h : x ∈ Set.Icc a b then g ⟨x, h⟩ else 0
        have hext_eq : (fun t : Set.Icc a b => extR t.1) = g := funext fun t => dif_pos t.2
        have hcont : ContinuousOn extR (Set.Icc a b) := (iccTop_isC0_iff_continuousOn extR).mp (hext_eq.symm ▸ hg)
        change TINT_DEF_00048_signedIntegral ν' (ofRealFun g) = TINT_DEF_00048_signedIntegral ν (ofRealFun g)
        rw [← hext_eq, hrep' extR hcont, (hrep_rs ν extR hcont).2]
      exact congrArg Subtype.val hsub
    rw [hνEq] at htv'
    exact ⟨hnbv, le_antisymm hle htv', hrep_rs ν⟩
  refine ⟨hall_radon, hpart2, fun Λ hΛ => ?_, fun α hα => let ⟨ν, _, _, hEq⟩ := hsurj_nbv α hα; ⟨ν, hEq⟩⟩
  obtain ⟨⟨ν, _⟩, ⟨hν_rep, hν_norm, _⟩, _⟩ := (TINT_THM_00089_riesz_markov_kakutani_C0 T hLCH).2.2.2 Λ hΛ
  obtain ⟨hnbv, htv_eq, hrs⟩ := hpart2 ν
  refine ⟨TINT_COR_00027_nbvOfMeasure ν, hnbv, by rw [htv_eq, hν_norm], fun f hf => ?_, fun β hβ hβrep x hx => ?_⟩
  · refine ⟨(hrs f hf).1, ?_⟩
    rw [← (hrs f hf).2, ← hν_rep (fun t : Set.Icc a b => f t.1) ((iccTop_isC0_iff_continuousOn f).mpr hf)]
    rfl
  · obtain ⟨νβ, _, hrepβ, hEqβ⟩ := hsurj_nbv β hβ
    have hνEq : νβ = ν := by
      have h1 := (TINT_THM_00089_riesz_markov_kakutani_C0 T hLCH).2.2.1 ⟨νβ, hall_radon νβ⟩ ⟨ν, hall_radon ν⟩
      have hsub := h1 fun g hg => by
        let extR : ℝ → ℝ := fun x => if h : x ∈ Set.Icc a b then g ⟨x, h⟩ else 0
        have hext_eq : (fun t : Set.Icc a b => extR t.1) = g := funext fun t => dif_pos t.2
        have hcont : ContinuousOn extR (Set.Icc a b) := (iccTop_isC0_iff_continuousOn extR).mp (hext_eq.symm ▸ hg)
        change TINT_DEF_00048_signedIntegral νβ (ofRealFun g) = TINT_DEF_00048_signedIntegral ν (ofRealFun g)
        rw [← hext_eq, hrepβ extR hcont, ← (hβrep extR hcont).2, hext_eq, ← hν_rep g hg]; rfl
      exact congrArg Subtype.val hsub
    rw [← hEqβ x hx, hνEq]

end TratadoIntegracion.Chapter16.C0DualityRiesz1909
