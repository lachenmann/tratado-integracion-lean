/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.RiemannEquiv
import TratadoIntegracion.Chapter2.AlgebraProperties
import TratadoIntegracion.Chapter3.RiemannStieltjes
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter6.RiemannComparisonVolterra
import TratadoIntegracion.Chapter9.VitaliCovering
import TratadoIntegracion.Chapter9.MonotoneDifferentiation
import TratadoIntegracion.Chapter10.BoundedVariationLebesgue
import TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
import TratadoIntegracion.Chapter12.PerronIntegral
import TratadoIntegracion.Chapter13.CousinGauge
import TratadoIntegracion.Chapter13.HKIntegralBasic
import TratadoIntegracion.Chapter13.UniversalFTC
import TratadoIntegracion.Chapter14.AbsoluteHKLattice
import TratadoIntegracion.Chapter14.HKConvergenceLebesgue
import TratadoIntegracion.Chapter14.HakeImproper

/-!
# Capítulo 14 (§14.6) — Clases `ACG_*`, propiedad `(N)` y gran unificación `ℋ𝒦 = 𝒫 = 𝒟_*`

Certificación formal de nivel `lean-structural` sobre `ℝ` (cero `AC` pleno, cero `DC`,
cero inducción transfinita y cero teorema de Baire) para los cinco resultados de la
Sección 14.6 del *Tratado de integración* (`TINT-C14 v1.0.0`):

- `TINT-DEF-00055` (`Definición 14.6.1`, `none`): oscilación `osc`, clases `VB_*(E)`,
  `AC_*(E)`, `AC_*^{(1)}(E)`, `ACG_*([a, b])` e integral descriptiva restringida de
  Denjoy `𝒟_*([a, b])`;
- `TINT-LEM-00019` (`Lema 14.6.2`, `none`): estabilidad de `VB_*` y `AC_*` bajo clausura
  y equivalencia unilateral `AC_*(K) ↔ AC_*^{(1)}(K)` en cerrados `K ⊆ [a, b]`;
- `TINT-LEM-00020` (`Lema 14.6.3`, `AC_omega`): teorema de Banach–Zarecki restringido,
  propiedad `(N)` y diferenciabilidad `λ₁`-c.t.p. de `ACG_*`, y propiedad `(N)` de Lusin
  para toda primitiva indefinida de Henstock–Kurzweil (vía radio determinista `d(t)` y
  Vitali `5r` `TINT-COR-00015`);
- `TINT-THM-00078` (`Teorema 14.6.4`, `AC_omega`): inclusiones `𝒫([a, b]) ⊆ ℋ𝒦([a, b]) ⊆ 𝒟_*([a, b])`
  con preservación de valores;
- `TINT-THM-00079` (`Teorema 14.6.5`, `AC_omega`): inclusión `𝒟_*([a, b]) ⊆ 𝒫([a, b])`,
  unicidad de la primitiva `ACG_*` salvo constante y gran unificación
  `ℛ([a, b]) ⊂neq ℒ¹([a, b], λ₁) ⊂neq ℋ𝒦([a, b]) = 𝒫([a, b]) = 𝒟_*([a, b])`.

Aislamiento fundacional (`DQA-18`): cero importaciones directas del módulo de Vitali del Cap. 5.
-/

noncomputable section

namespace TratadoIntegracion.Chapter14.GrandUnification

open Filter Topology
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.RiemannEquiv
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter3.RiemannStieltjes
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter6.RiemannComparisonVolterra
open TratadoIntegracion.Chapter9.VitaliCovering
open TratadoIntegracion.Chapter9.MonotoneDifferentiation
open TratadoIntegracion.Chapter10.BoundedVariationLebesgue
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
open TratadoIntegracion.Chapter12.PerronIntegral
open TratadoIntegracion.Chapter13.CousinGauge
open TratadoIntegracion.Chapter13.HKIntegralBasic
open TratadoIntegracion.Chapter13.UniversalFTC
open TratadoIntegracion.Chapter14.AbsoluteHKLattice
open TratadoIntegracion.Chapter14.HKConvergenceLebesgue
open TratadoIntegracion.Chapter14.HakeImproper

/-! ## `TINT-DEF-00055` — Definición 14.6.1: `osc`, `VB_*`, `AC_*`, `AC_*^{(1)}`, `ACG_*` y `𝒟_*` (`none`) -/

/-- `TINT-DEF-00055`: Oscilación de `F` sobre el subintervalo cerrado `[u, v]`. -/
def TINT_DEF_00055_osc (F : ℝ → ℝ) (u v : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x ∈ Set.Icc u v, ∃ y ∈ Set.Icc u v, r = |F y - F x| }

/-- `TINT-DEF-00055` Parte (1): Variación acotada restringida `F ∈ VB_*(E)` sobre `[a, b]`. -/
def TINT_DEF_00055_VBStar (a b : ℝ) (E : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧
    ∀ (p : ℕ) (u v : Fin p → ℝ),
      (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ b ∧ u j ∈ E ∧ v j ∈ E) →
      (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
      (∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j)) ≤ M

/-- `TINT-DEF-00055` Parte (2a): Continuidad absoluta restringida `F ∈ AC_*(E)` (ambos extremos en `E`). -/
def TINT_DEF_00055_ACStar (a b : ℝ) (E : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (p : ℕ) (u v : Fin p → ℝ),
      (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ b ∧ u j ∈ E ∧ v j ∈ E) →
      (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
      (∑ j : Fin p, (v j - u j)) < δ →
      (∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j)) < ε

/-- `TINT-DEF-00055` Parte (2b): Variante unilateral `F ∈ AC_*^{(1)}(E)` (al menos un extremo en `E`). -/
def TINT_DEF_00055_ACStar1 (a b : ℝ) (E : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (p : ℕ) (u v : Fin p → ℝ),
      (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ b ∧ (u j ∈ E ∨ v j ∈ E)) →
      (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
      (∑ j : Fin p, (v j - u j)) < δ →
      (∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j)) < ε

/-- `TINT-DEF-00055` Parte (3): Continuidad absoluta generalizada restringida `F ∈ ACG_*([a, b])`. -/
def TINT_DEF_00055_ACGStar (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Set.Icc a b) ∧
  ∃ E : ℕ → Set ℝ, (Set.Icc a b ⊆ ⋃ k : ℕ, E k) ∧
    ∀ k : ℕ, E k ⊆ Set.Icc a b ∧ TINT_DEF_00055_ACStar a b (E k) F

/-- `TINT-DEF-00055` Parte (4a): Integrabilidad descriptiva restringida de Denjoy `f ∈ 𝒟_*([a, b])`. -/
def TINT_DEF_00055_DenjoyStarIntegrable (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, TINT_DEF_00055_ACGStar a b F ∧
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → HasDerivAt F (f x) x)

open Classical in
/-- `TINT-DEF-00055` Parte (4b): Valor de la integral descriptiva restringida `𝒟_*∫_a^b f`. -/
def TINT_DEF_00055_denjoyStarIntegral (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  if a = b then 0
  else if h : TINT_DEF_00055_DenjoyStarIntegrable a b f then h.choose b - h.choose a
  else 0

/-! ## Auxiliares sobre oscilación, familias ordenadas y descomposición en huecos contiguos -/

private lemma osc_bddAbove_of_cont {a b u v : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    BddAbove { r : ℝ | ∃ x ∈ Set.Icc u v, ∃ y ∈ Set.Icc u v, r = |F y - F x| } := by
  have hsub : Set.Icc u v ⊆ Set.Icc a b := fun t ht => ⟨le_trans hau ht.1, le_trans ht.2 hvb⟩
  have hne : (Set.Icc u v).Nonempty := ⟨u, le_rfl, huv⟩
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hF.mono hsub)
  obtain ⟨xM, hxM, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hF.mono hsub)
  refine ⟨F xM - F xm, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [abs_le]
  exact ⟨by linarith [isMinOn_iff.mp hmin y hy, isMaxOn_iff.mp hmax x hx],
         by linarith [isMinOn_iff.mp hmin x hx, isMaxOn_iff.mp hmax y hy]⟩

private lemma osc_nonneg_of_cont {a b u v : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    0 ≤ TINT_DEF_00055_osc F u v := by
  have hbdd := osc_bddAbove_of_cont hF hau huv hvb
  have h0 : (0 : ℝ) ∈ { r : ℝ | ∃ x ∈ Set.Icc u v, ∃ y ∈ Set.Icc u v, r = |F y - F x| } :=
    ⟨u, ⟨le_rfl, huv⟩, u, ⟨le_rfl, huv⟩, by simp⟩
  exact le_csSup hbdd h0

private lemma abs_sub_le_osc {a b u v x y : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v) :
    |F y - F x| ≤ TINT_DEF_00055_osc F u v :=
  le_csSup (osc_bddAbove_of_cont hF hau huv hvb) ⟨x, hx, y, hy, rfl⟩

private lemma osc_le_of_forall {u v C : ℝ} {F : ℝ → ℝ} (huv : u ≤ v)
    (hC : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, |F y - F x| ≤ C) :
    TINT_DEF_00055_osc F u v ≤ C := by
  refine csSup_le ⟨|F u - F u|, u, ⟨le_rfl, huv⟩, u, ⟨le_rfl, huv⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hC x hx y hy

private lemma osc_attained_of_cont {a b u v : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    ∃ x ∈ Set.Icc u v, ∃ y ∈ Set.Icc u v, |F y - F x| = TINT_DEF_00055_osc F u v := by
  have hsub : Set.Icc u v ⊆ Set.Icc a b := fun t ht => ⟨le_trans hau ht.1, le_trans ht.2 hvb⟩
  have hne : (Set.Icc u v).Nonempty := ⟨u, le_rfl, huv⟩
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hF.mono hsub)
  obtain ⟨xM, hxM, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hF.mono hsub)
  refine ⟨xm, hxm, xM, hxM, le_antisymm (abs_sub_le_osc hF hau huv hvb hxm hxM) ?_⟩
  refine osc_le_of_forall huv fun x hx y hy => ?_
  have hnn : 0 ≤ F xM - F xm := by linarith [isMinOn_iff.mp hmin xM hxM]
  rw [abs_of_nonneg hnn, abs_le]
  exact ⟨by linarith [isMinOn_iff.mp hmin y hy, isMaxOn_iff.mp hmax x hx],
         by linarith [isMinOn_iff.mp hmin x hx, isMaxOn_iff.mp hmax y hy]⟩

private lemma osc_mono {a b u u' v' v : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hau : a ≤ u) (huu' : u ≤ u')
    (huv' : u' ≤ v') (hv'v : v' ≤ v) (hvb : v ≤ b) :
    TINT_DEF_00055_osc F u' v' ≤ TINT_DEF_00055_osc F u v :=
  osc_le_of_forall huv' fun _ hx _ hy =>
    abs_sub_le_osc hF hau (le_trans huu' (le_trans huv' hv'v)) hvb
      ⟨le_trans huu' hx.1, le_trans hx.2 hv'v⟩
      ⟨le_trans huu' hy.1, le_trans hy.2 hv'v⟩

private lemma osc_split {a b u c v : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hau : a ≤ u) (huc : u ≤ c) (hcv : c ≤ v) (hvb : v ≤ b) :
    TINT_DEF_00055_osc F u v ≤ TINT_DEF_00055_osc F u c + TINT_DEF_00055_osc F c v := by
  have hnn1 := osc_nonneg_of_cont hF hau huc (le_trans hcv hvb)
  have hnn2 := osc_nonneg_of_cont hF (le_trans hau huc) hcv hvb
  refine osc_le_of_forall (le_trans huc hcv) fun x hx y hy => ?_
  by_cases hxc : x ≤ c
  · by_cases hyc : y ≤ c
    · linarith [abs_sub_le_osc hF hau huc (le_trans hcv hvb) ⟨hx.1, hxc⟩ ⟨hy.1, hyc⟩]
    · have hcy : c ≤ y := le_of_not_ge hyc
      have h1 := abs_sub_le_osc hF hau huc (le_trans hcv hvb) ⟨hx.1, hxc⟩ ⟨huc, le_rfl⟩
      have h2 := abs_sub_le_osc hF (le_trans hau huc) hcv hvb ⟨le_rfl, hcv⟩ ⟨hcy, hy.2⟩
      have htri : |F y - F x| ≤ |F y - F c| + |F c - F x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (F y - F c) (F c - F x)
      linarith
  · have hcx : c ≤ x := le_of_not_ge hxc
    by_cases hyc : y ≤ c
    · have h1 := abs_sub_le_osc hF hau huc (le_trans hcv hvb) ⟨huc, le_rfl⟩ ⟨hy.1, hyc⟩
      have h2 := abs_sub_le_osc hF (le_trans hau huc) hcv hvb ⟨hcx, hx.2⟩ ⟨le_rfl, hcv⟩
      have htri : |F y - F x| ≤ |F y - F c| + |F c - F x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (F y - F c) (F c - F x)
      linarith
    · have hcy : c ≤ y := le_of_not_ge hyc
      linarith [abs_sub_le_osc hF (le_trans hau huc) hcv hvb ⟨hcx, hx.2⟩ ⟨hcy, hy.2⟩]

/-- Suma de longitudes de intervalos abiertos disjuntos en `[a, b]` no supera `b - a`. -/
private lemma sum_disjoint_Ioo_le {a b : ℝ} (hab : a ≤ b) {p : ℕ} (u v : Fin p → ℝ)
    (hI : ∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ b)
    (hdisj : ∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) :
    ∑ j : Fin p, (v j - u j) ≤ b - a := by
  let σ : Equiv.Perm (Fin p) := Tuple.sort u
  have hord : ∀ i j : Fin p, i < j → v (σ i) ≤ u (σ j) := by
    intro i j hij
    have hule : u (σ i) ≤ u (σ j) := Tuple.monotone_sort u (le_of_lt hij)
    have hne : σ i ≠ σ j := fun h => ne_of_lt hij (σ.injective h)
    by_contra hgt; push Not at hgt
    have hlt_v := (hI (σ j)).2.1
    let x := (u (σ j) + min (v (σ i)) (v (σ j))) / 2
    have hx1 : x ∈ Set.Ioo (u (σ i)) (v (σ i)) :=
      ⟨by dsimp only [x]; linarith [lt_min hgt hlt_v],
       by dsimp only [x]; linarith [min_le_left (v (σ i)) (v (σ j)), lt_min hgt hlt_v]⟩
    have hx2 : x ∈ Set.Ioo (u (σ j)) (v (σ j)) :=
      ⟨by dsimp only [x]; linarith [lt_min hgt hlt_v],
       by dsimp only [x]; linarith [min_le_right (v (σ i)) (v (σ j)), lt_min hgt hlt_v]⟩
    exact Set.disjoint_left.mp (hdisj (σ i) (σ j) hne) hx1 hx2
  rw [← Equiv.sum_comp σ (fun j => v j - u j)]
  cases p with
  | zero =>
    simp; linarith
  | succ m =>
    have htele : ∀ k : ℕ, (hk : k < m + 1) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ k), (v (σ i) - u (σ i)) ≤
          v (σ ⟨k, hk⟩) - u (σ ⟨0, Nat.zero_lt_succ m⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ 0) = {⟨0, hk⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext (Nat.eq_zero_of_le_zero h), fun h => by rw [h]⟩
        rw [hfilt, Finset.sum_singleton]
      | succ k ih =>
        intro hk
        have hk' : k < m + 1 := Nat.lt_of_succ_lt hk
        have hfilt : Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ k + 1) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h => by
            rcases Nat.eq_or_lt_of_le h with h1 | h2
            · exact Or.inl (Fin.ext h1)
            · exact Or.inr (Nat.lt_succ_iff.mp h2),
            fun h => h.elim (fun h1 => by rw [h1]) (fun h2 => Nat.le_succ_of_le h2)⟩
        have hnot : (⟨k + 1, hk⟩ : Fin (m + 1)) ∉ Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ k) := by
          simp
        rw [hfilt, Finset.sum_insert hnot]
        have hgap := hord ⟨k, hk'⟩ ⟨k + 1, hk⟩ (by change k < k + 1; omega)
        linarith [ih hk']
    have hall : Finset.univ = Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ m) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]; omega
    rw [hall]
    have h1 := htele m (Nat.lt_succ_self m)
    have h2 := (hI (σ ⟨0, Nat.zero_lt_succ m⟩)).1
    have h3 := (hI (σ ⟨m, Nat.lt_succ_self m⟩)).2.2
    linarith

/-- Toda `F ∈ C([a, b]) ∩ AC_*(E)` satisface `F ∈ VB_*(E)`. -/
private lemma acStar_imp_vbStar {a b : ℝ} (hab : a < b) {E : Set ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hAC : TINT_DEF_00055_ACStar a b E F) :
    TINT_DEF_00055_VBStar a b E F := by
  classical
  obtain ⟨δ, hδ, hAC1⟩ := hAC 1 zero_lt_one
  have hOsc_ab : 0 ≤ TINT_DEF_00055_osc F a b := osc_nonneg_of_cont hF le_rfl (le_of_lt hab) le_rfl
  let Bbig : ℕ := Nat.floor (2 * (b - a) / δ)
  let Bbuck : ℕ := Nat.floor (2 * (b - a) / δ) + 1
  refine ⟨(Bbig : ℝ) * TINT_DEF_00055_osc F a b + (Bbuck : ℝ), by positivity, ?_⟩
  intro p u v hI hdisj
  let Sbig : Finset (Fin p) := Finset.univ.filter fun j => δ / 2 ≤ v j - u j
  let Ssm : Finset (Fin p) := Finset.univ.filter fun j => v j - u j < δ / 2
  have hsplit : ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) =
      (∑ j ∈ Sbig, TINT_DEF_00055_osc F (u j) (v j)) +
      (∑ j ∈ Ssm, TINT_DEF_00055_osc F (u j) (v j)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p => δ / 2 ≤ v j - u j)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp [Ssm]
  -- Cota para Sbig: a lo sumo Bbig intervalos
  have hbig_card : Sbig.card ≤ Bbig := by
    have hsum_len : (Sbig.card : ℝ) * (δ / 2) ≤ b - a := by
      calc (Sbig.card : ℝ) * (δ / 2)
          = ∑ _j ∈ Sbig, (δ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Sbig, (v j - u j) := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin p, (v j - u j) :=
            Finset.sum_le_univ_sum_of_nonneg fun j => sub_nonneg.mpr (le_of_lt (hI j).2.1)
        _ ≤ b - a := sum_disjoint_Ioo_le (le_of_lt hab) u v (fun j => ⟨(hI j).1, (hI j).2.1, (hI j).2.2.1⟩) hdisj
    have hle : (Sbig.card : ℝ) ≤ 2 * (b - a) / δ := by
      rw [le_div_iff₀ hδ]; linarith
    exact Nat.le_floor hle
  have hbig_le : ∑ j ∈ Sbig, TINT_DEF_00055_osc F (u j) (v j) ≤
      (Bbig : ℝ) * TINT_DEF_00055_osc F a b := by
    calc ∑ j ∈ Sbig, TINT_DEF_00055_osc F (u j) (v j)
        ≤ ∑ _j ∈ Sbig, TINT_DEF_00055_osc F a b := Finset.sum_le_sum fun j _ =>
            osc_mono hF le_rfl (hI j).1 (le_of_lt (hI j).2.1) (hI j).2.2.1 le_rfl
      _ = (Sbig.card : ℝ) * TINT_DEF_00055_osc F a b := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Bbig : ℝ) * TINT_DEF_00055_osc F a b :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbig_card) hOsc_ab
  -- Cota para Ssm: agrupar en cubetas de longitud acumulada < δ
  have hsm_le : ∑ j ∈ Ssm, TINT_DEF_00055_osc F (u j) (v j) ≤ (Bbuck : ℝ) := by
    let eqv : Fin Ssm.card ≃ { j : Fin p // j ∈ Ssm } :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let u' : Fin Ssm.card → ℝ := fun k => u (eqv k).1
    let v' : Fin Ssm.card → ℝ := fun k => v (eqv k).1
    let pref : Fin Ssm.card → ℝ := fun k =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin Ssm.card => i < k), (v' i - u' i)
    let buck : Fin Ssm.card → ℕ := fun k => Nat.floor (pref k / (δ / 2))
    have hpref_nn : ∀ k, 0 ≤ pref k := fun k =>
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (le_of_lt (hI (eqv i).1).2.1)
    have hpref_le : ∀ k, pref k ≤ b - a := fun k => by
      have h1 : pref k ≤ ∑ i : Fin Ssm.card, (v' i - u' i) :=
        Finset.sum_le_univ_sum_of_nonneg fun i => sub_nonneg.mpr (le_of_lt (hI (eqv i).1).2.1)
      have h2 : ∑ i : Fin Ssm.card, (v' i - u' i) ≤ ∑ j : Fin p, (v j - u j) := by
        dsimp only [u', v']
        rw [Equiv.sum_comp eqv (fun x : { j : Fin p // j ∈ Ssm } => v x.1 - u x.1),
            Finset.sum_coe_sort Ssm (fun j => v j - u j)]
        exact Finset.sum_le_univ_sum_of_nonneg fun j => sub_nonneg.mpr (le_of_lt (hI j).2.1)
      exact le_trans (le_trans h1 h2)
        (sum_disjoint_Ioo_le (le_of_lt hab) u v (fun j => ⟨(hI j).1, (hI j).2.1, (hI j).2.2.1⟩) hdisj)
    have hbuck_lt : ∀ k : Fin Ssm.card, buck k < Bbuck := fun k => by
      have hle : pref k / (δ / 2) ≤ 2 * (b - a) / δ := by
        rw [div_le_div_iff₀ (half_pos hδ) hδ]; nlinarith [hpref_le k]
      have hfl : buck k ≤ Nat.floor (2 * (b - a) / δ) :=
        Nat.floor_mono hle
      dsimp only [Bbuck]; omega
    have hsum_rew : ∑ j ∈ Ssm, TINT_DEF_00055_osc F (u j) (v j) =
        ∑ k : Fin Ssm.card, TINT_DEF_00055_osc F (u' k) (v' k) := by
      dsimp only [u', v']
      rw [Equiv.sum_comp eqv (fun x : { j : Fin p // j ∈ Ssm } => TINT_DEF_00055_osc F (u x.1) (v x.1)),
          Finset.sum_coe_sort Ssm (fun j => TINT_DEF_00055_osc F (u j) (v j))]
    rw [hsum_rew]
    rw [← Finset.sum_fiberwise_of_maps_to (g := buck) (t := Finset.range Bbuck)
      (fun k _ => Finset.mem_range.mpr (hbuck_lt k))]
    calc ∑ r ∈ Finset.range Bbuck,
            ∑ k ∈ Finset.univ.filter (fun k : Fin Ssm.card => buck k = r),
              TINT_DEF_00055_osc F (u' k) (v' k)
        ≤ ∑ _r ∈ Finset.range Bbuck, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          let Fr := Finset.univ.filter (fun k : Fin Ssm.card => buck k = r)
          by_cases hFr : Fr.Nonempty
          · let kMin := Fr.min' hFr
            let kMax := Fr.max' hFr
            have hkMin_mem : buck kMin = r := (Finset.mem_filter.mp (Fr.min'_mem hFr)).2
            have hkMax_mem : buck kMax = r := (Finset.mem_filter.mp (Fr.max'_mem hFr)).2
            have hlen_Fr : ∑ k ∈ Fr, (v' k - u' k) < δ := by
              have hsub_lt : Fr.erase kMax ⊆ Finset.univ.filter (fun i : Fin Ssm.card => kMin ≤ i ∧ i < kMax) := by
                intro k hk
                obtain ⟨hne, hkF⟩ := Finset.mem_erase.mp hk
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fr.min'_le k hkF,
                  lt_of_le_of_ne (Fr.le_max' k hkF) hne⟩
              have hsum_erase : ∑ k ∈ Fr.erase kMax, (v' k - u' k) ≤ pref kMax - pref kMin := by
                have hdisj_f : Disjoint (Finset.univ.filter (fun i : Fin Ssm.card => i < kMin))
                    (Finset.univ.filter (fun i : Fin Ssm.card => kMin ≤ i ∧ i < kMax)) :=
                  Finset.disjoint_left.mpr fun i h1 h2 =>
                    not_le_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
                have hunion_f : Finset.univ.filter (fun i : Fin Ssm.card => i < kMin) ∪
                    Finset.univ.filter (fun i : Fin Ssm.card => kMin ≤ i ∧ i < kMax) =
                    Finset.univ.filter (fun i : Fin Ssm.card => i < kMax) := by
                  ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                  have hkmm : kMin ≤ kMax := Fr.min'_le kMax (Fr.max'_mem hFr)
                  constructor
                  · rintro (h | ⟨_, h⟩); exact lt_of_lt_of_le h hkmm; exact h
                  · intro h; by_cases hi : i < kMin; exact Or.inl hi; exact Or.inr ⟨le_of_not_gt hi, h⟩
                have hsplit_p : pref kMax = pref kMin +
                    ∑ i ∈ Finset.univ.filter (fun i : Fin Ssm.card => kMin ≤ i ∧ i < kMax), (v' i - u' i) := by
                  dsimp only [pref]; rw [← hunion_f, Finset.sum_union hdisj_f]
                have hle_er := Finset.sum_le_sum_of_subset_of_nonneg hsub_lt
                  (fun i _ _ => sub_nonneg.mpr (le_of_lt (hI (eqv i).1).2.1))
                linarith
              have hFr_split : ∑ k ∈ Fr, (v' k - u' k) =
                  (∑ k ∈ Fr.erase kMax, (v' k - u' k)) + (v' kMax - u' kMax) := by
                dsimp only [kMax]
                rw [add_comm, Finset.add_sum_erase Fr (fun k => v' k - u' k) (Fr.max'_mem hFr)]
              have hkMin_ge : (r : ℝ) * (δ / 2) ≤ pref kMin := by
                have h1 : (r : ℝ) ≤ pref kMin / (δ / 2) := by
                  rw [← hkMin_mem]; exact Nat.floor_le (div_nonneg (hpref_nn kMin) (le_of_lt (half_pos hδ)))
                exact (le_div_iff₀ (half_pos hδ)).mp h1
              have hkMax_lt : pref kMax < ((r : ℝ) + 1) * (δ / 2) := by
                have h1 : pref kMax / (δ / 2) < (r : ℝ) + 1 := by
                  rw [← hkMax_mem]; exact Nat.lt_floor_add_one _
                exact (div_lt_iff₀ (half_pos hδ)).mp h1
              have hlast_lt : v' kMax - u' kMax < δ / 2 := (Finset.mem_filter.mp (eqv kMax).2).2
              linarith
            let eqr : Fin Fr.card ≃ { k : Fin Ssm.card // k ∈ Fr } :=
              (Fintype.equivFinOfCardEq (by simp)).symm
            have hACr := hAC1 Fr.card (fun t => u' (eqr t).1) (fun t => v' (eqr t).1)
              (fun t => hI (eqv (eqr t).1).1)
              (fun t₁ t₂ hne => hdisj _ _ (fun h => hne (eqr.injective (Subtype.ext (eqv.injective (Subtype.ext h))))))
              (by
                rw [Equiv.sum_comp eqr (fun x : { k : Fin Ssm.card // k ∈ Fr } => v' x.1 - u' x.1),
                    Finset.sum_coe_sort Fr (fun k => v' k - u' k)]
                exact hlen_Fr)
            rw [Equiv.sum_comp eqr (fun x : { k : Fin Ssm.card // k ∈ Fr } => TINT_DEF_00055_osc F (u' x.1) (v' x.1)),
                Finset.sum_coe_sort Fr (fun k => TINT_DEF_00055_osc F (u' k) (v' k))] at hACr
            exact le_of_lt hACr
          · change ∑ k ∈ Fr, TINT_DEF_00055_osc F (u' k) (v' k) ≤ 1
            rw [Finset.not_nonempty_iff_eq_empty.mp hFr, Finset.sum_empty]; norm_num
      _ = (Bbuck : ℝ) := by simp
  linarith

/-! ### Descomposición en huecos contiguos de `(c, d) \ K` para un cerrado `K ⊆ [a, b]` -/

/-- Extremo izquierdo del hueco contiguo de `(c, d) \ K` que contiene a `x`. -/
private def gapL (K : Set ℝ) (x : ℝ) : ℝ := sSup { y ∈ K | y < x }

/-- Extremo derecho del hueco contiguo de `(c, d) \ K` que contiene a `x`. -/
private def gapR (K : Set ℝ) (x : ℝ) : ℝ := sInf { y ∈ K | x < y }

private lemma gap_basic_props {K : Set ℝ} {c d x : ℝ}
    (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K)
    (hx : x ∈ Set.Ioo c d \ K) :
    gapL K x ∈ K ∧ gapR K x ∈ K ∧
    c ≤ gapL K x ∧ gapL K x < x ∧ x < gapR K x ∧ gapR K x ≤ d ∧
    Set.Ioo (gapL K x) (gapR K x) ⊆ Set.Ioo c d \ K := by
  have hL_ne : { y ∈ K | y < x }.Nonempty := ⟨c, hc, hx.1.1⟩
  have hL_bdd : BddAbove { y ∈ K | y < x } := ⟨x, fun _ hy => le_of_lt hy.2⟩
  have hR_ne : { y ∈ K | x < y }.Nonempty := ⟨d, hd, hx.1.2⟩
  have hR_bdd : BddBelow { y ∈ K | x < y } := ⟨x, fun _ hy => le_of_lt hy.2⟩
  have hc_le : c ≤ gapL K x := le_csSup hL_bdd ⟨hc, hx.1.1⟩
  have hL_le_x : gapL K x ≤ x := csSup_le hL_ne fun _ hy => le_of_lt hy.2
  have hx_le_R : x ≤ gapR K x := le_csInf hR_ne fun _ hy => le_of_lt hy.2
  have hR_le_d : gapR K x ≤ d := csInf_le hR_bdd ⟨hd, hx.1.2⟩
  have hL_mem : gapL K x ∈ K := by
    have hcl : gapL K x ∈ closure K := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hy, hlt⟩ := exists_lt_of_lt_csSup hL_ne (by linarith : gapL K x - ε < gapL K x)
      refine ⟨y, hy.1, ?_⟩
      have hle : y ≤ gapL K x := le_csSup hL_bdd hy
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
    rwa [hK_closed.closure_eq] at hcl
  have hR_mem : gapR K x ∈ K := by
    have hcl : gapR K x ∈ closure K := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hy, hlt⟩ := exists_lt_of_csInf_lt hR_ne (by linarith : gapR K x < gapR K x + ε)
      refine ⟨y, hy.1, ?_⟩
      have hle : gapR K x ≤ y := csInf_le hR_bdd hy
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    rwa [hK_closed.closure_eq] at hcl
  have hL_lt : gapL K x < x := lt_of_le_of_ne hL_le_x (fun h => hx.2 (h ▸ hL_mem))
  have hR_gt : x < gapR K x := lt_of_le_of_ne hx_le_R (fun h => hx.2 (h.symm ▸ hR_mem))
  have hsub : Set.Ioo (gapL K x) (gapR K x) ⊆ Set.Ioo c d \ K := by
    intro z hz
    refine ⟨⟨lt_of_le_of_lt hc_le hz.1, lt_of_lt_of_le hz.2 hR_le_d⟩, fun hzK => ?_⟩
    rcases lt_trichotomy z x with hlt | rfl | hgt
    · have : z ≤ gapL K x := le_csSup hL_bdd ⟨hzK, hlt⟩
      linarith [hz.1]
    · exact hx.2 hzK
    · have : gapR K x ≤ z := csInf_le hR_bdd ⟨hzK, hgt⟩
      linarith [hz.2]
  exact ⟨hL_mem, hR_mem, hc_le, hL_lt, hR_gt, hR_le_d, hsub⟩

private lemma gap_eq_of_mem {K : Set ℝ} {c d x y : ℝ}
    (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K)
    (hx : x ∈ Set.Ioo c d \ K) (hy : y ∈ Set.Ioo (gapL K x) (gapR K x)) :
    gapL K y = gapL K x ∧ gapR K y = gapR K x := by
  have hpx := gap_basic_props hK_closed hc hd hx
  have hy_in : y ∈ Set.Ioo c d \ K := hpx.2.2.2.2.2.2 hy
  have hpy := gap_basic_props hK_closed hc hd hy_in
  have hL : gapL K y = gapL K x := by
    apply le_antisymm
    · refine csSup_le ⟨c, hc, hy_in.1.1⟩ fun z hz => ?_
      by_contra hgt; push Not at hgt
      have : z ∈ Set.Ioo (gapL K x) (gapR K x) := ⟨hgt, lt_trans hz.2 hy.2⟩
      exact (hpx.2.2.2.2.2.2 this).2 hz.1
    · exact le_csSup ⟨y, fun _ hz => le_of_lt hz.2⟩ ⟨hpx.1, hy.1⟩
  have hR : gapR K y = gapR K x := by
    apply le_antisymm
    · exact csInf_le ⟨y, fun _ hz => le_of_lt hz.2⟩ ⟨hpx.2.1, hy.2⟩
    · refine le_csInf ⟨d, hd, hy_in.1.2⟩ fun z hz => ?_
      by_contra hlt; push Not at hlt
      have : z ∈ Set.Ioo (gapL K x) (gapR K x) := ⟨lt_trans hy.1 hz.2, hlt⟩
      exact (hpx.2.2.2.2.2.2 this).2 hz.1
  exact ⟨hL, hR⟩

private lemma gap_eq_or_disjoint {K : Set ℝ} {c d x y : ℝ}
    (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K)
    (hx : x ∈ Set.Ioo c d \ K) (hy : y ∈ Set.Ioo c d \ K) :
    (gapL K x = gapL K y ∧ gapR K x = gapR K y) ∨
    Disjoint (Set.Ioo (gapL K x) (gapR K x)) (Set.Ioo (gapL K y) (gapR K y)) := by
  by_cases h : Disjoint (Set.Ioo (gapL K x) (gapR K x)) (Set.Ioo (gapL K y) (gapR K y))
  · exact Or.inr h
  · left
    rw [Set.not_disjoint_iff] at h
    obtain ⟨z, hzx, hzy⟩ := h
    have h1 := gap_eq_of_mem hK_closed hc hd hx hzx
    have h2 := gap_eq_of_mem hK_closed hc hd hy hzy
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- Predicado determinista de índice representante `n : ℕ` de un hueco contiguo de `(c, d) \ K`. -/
private def isGapRep (K : Set ℝ) (c d : ℝ) (n : ℕ) : Prop :=
  ∃ q : ℚ, Encodable.decode (α := ℚ) n = some q ∧
    (q : ℝ) ∈ Set.Ioo c d \ K ∧
    ∀ m < n, ∀ q' : ℚ, Encodable.decode (α := ℚ) m = some q' →
      (q' : ℝ) ∉ Set.Ioo (gapL K q) (gapR K q)

private def gapEndL (K : Set ℝ) (n : ℕ) : ℝ :=
  match Encodable.decode (α := ℚ) n with
  | some q => gapL K (q : ℝ)
  | none => 0

private def gapEndR (K : Set ℝ) (n : ℕ) : ℝ :=
  match Encodable.decode (α := ℚ) n with
  | some q => gapR K (q : ℝ)
  | none => 0

private lemma gapRep_props {K : Set ℝ} {c d : ℝ}
    (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K) :
    (∀ n, isGapRep K c d n →
      gapEndL K n ∈ K ∧ gapEndR K n ∈ K ∧
      c ≤ gapEndL K n ∧ gapEndL K n < gapEndR K n ∧ gapEndR K n ≤ d ∧
      Set.Ioo (gapEndL K n) (gapEndR K n) ⊆ Set.Ioo c d \ K) ∧
    (∀ m n, isGapRep K c d m → isGapRep K c d n → m ≠ n →
      Disjoint (Set.Ioo (gapEndL K m) (gapEndR K m)) (Set.Ioo (gapEndL K n) (gapEndR K n))) ∧
    (∀ x ∈ Set.Ioo c d \ K, ∃ n : ℕ, isGapRep K c d n ∧
      x ∈ Set.Ioo (gapEndL K n) (gapEndR K n) ∧
      gapEndL K n = gapL K x ∧ gapEndR K n = gapR K x) := by
  classical
  have h1 : ∀ n, isGapRep K c d n →
      gapEndL K n ∈ K ∧ gapEndR K n ∈ K ∧
      c ≤ gapEndL K n ∧ gapEndL K n < gapEndR K n ∧ gapEndR K n ≤ d ∧
      Set.Ioo (gapEndL K n) (gapEndR K n) ⊆ Set.Ioo c d \ K := by
    intro n ⟨q, hdec, hq, _⟩
    have hp := gap_basic_props hK_closed hc hd hq
    simp only [gapEndL, gapEndR, hdec]
    exact ⟨hp.1, hp.2.1, hp.2.2.1, lt_trans hp.2.2.2.1 hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  have h2 : ∀ m n, isGapRep K c d m → isGapRep K c d n → m ≠ n →
      Disjoint (Set.Ioo (gapEndL K m) (gapEndR K m)) (Set.Ioo (gapEndL K n) (gapEndR K n)) := by
    intro m n ⟨qm, hdm, hqm, hminm⟩ ⟨qn, hdn, hqn, hminn⟩ hne
    simp only [gapEndL, gapEndR, hdm, hdn]
    rcases gap_eq_or_disjoint hK_closed hc hd hqm hqn with ⟨hL, hR⟩ | hdisj
    · exfalso
      have hpm := gap_basic_props hK_closed hc hd hqm
      have hpn := gap_basic_props hK_closed hc hd hqn
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hminn m hlt qm hdm ⟨by rw [← hL]; exact hpm.2.2.2.1, by rw [← hR]; exact hpm.2.2.2.2.1⟩
      · exact hminm n hgt qn hdn ⟨by rw [hL]; exact hpn.2.2.2.1, by rw [hR]; exact hpn.2.2.2.2.1⟩
    · exact hdisj
  have h3 : ∀ x ∈ Set.Ioo c d \ K, ∃ n : ℕ, isGapRep K c d n ∧
      x ∈ Set.Ioo (gapEndL K n) (gapEndR K n) ∧
      gapEndL K n = gapL K x ∧ gapEndR K n = gapR K x := by
    intro x hx
    have hpx := gap_basic_props hK_closed hc hd hx
    have hex : ∃ m : ℕ, ∃ q : ℚ, Encodable.decode (α := ℚ) m = some q ∧
        (q : ℝ) ∈ Set.Ioo (gapL K x) (gapR K x) := by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_trans hpx.2.2.2.1 hpx.2.2.2.2.1)
      exact ⟨Encodable.encode q, q, Encodable.encodek q, hq1, hq2⟩
    let n := Nat.find hex
    obtain ⟨q, hdec, hqI⟩ := Nat.find_spec hex
    have hqe := gap_eq_of_mem hK_closed hc hd hx hqI
    refine ⟨n, ⟨q, hdec, hpx.2.2.2.2.2.2 hqI, fun m hm q' hdec' hmem => ?_⟩, ?_, ?_, ?_⟩
    · rw [hqe.1, hqe.2] at hmem
      exact Nat.find_min hex hm ⟨q', hdec', hmem⟩
    · dsimp only [gapEndL, gapEndR, n]
      rw [hdec]; dsimp only; rw [hqe.1, hqe.2]
      exact ⟨hpx.2.2.2.1, hpx.2.2.2.2.1⟩
    · dsimp only [gapEndL, n]; rw [hdec]; exact hqe.1
    · dsimp only [gapEndR, n]; rw [hdec]; exact hqe.2
  exact ⟨h1, h2, h3⟩

open Classical in
private lemma gap_lengths_summable {K : Set ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K) :
    Summable (fun n : ℕ => if isGapRep K c d n then gapEndR K n - gapEndL K n else 0) := by
  have hgp := gapRep_props hK_closed hc hd
  refine summable_of_sum_range_le (fun n => by
    split_ifs with h
    · exact sub_nonneg.mpr (le_of_lt (hgp.1 n h).2.2.2.1)
    · exact le_rfl) (c := d - c) (fun N => ?_)
  let S := (Finset.range N).filter (isGapRep K c d)
  have hsum_eq : ∑ n ∈ Finset.range N, (if isGapRep K c d n then gapEndR K n - gapEndL K n else 0) =
      ∑ n ∈ S, (gapEndR K n - gapEndL K n) := by
    rw [Finset.sum_filter]
  rw [hsum_eq]
  let eqv : Fin S.card ≃ { n : ℕ // n ∈ S } := (Fintype.equivFinOfCardEq (by simp)).symm
  have hle := sum_disjoint_Ioo_le hcd (fun j : Fin S.card => gapEndL K (eqv j).1)
    (fun j : Fin S.card => gapEndR K (eqv j).1)
    (fun j => by
      have hr := (Finset.mem_filter.mp (eqv j).2).2
      have hp := hgp.1 _ hr
      exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩)
    (fun i j hne => by
      have hri := (Finset.mem_filter.mp (eqv i).2).2
      have hrj := (Finset.mem_filter.mp (eqv j).2).2
      exact hgp.2.1 _ _ hri hrj (fun h => hne (eqv.injective (Subtype.ext h))))
  rwa [Equiv.sum_comp eqv (fun x : { n : ℕ // n ∈ S } => gapEndR K x.1 - gapEndL K x.1),
      Finset.sum_coe_sort S (fun n => gapEndR K n - gapEndL K n)] at hle

open Classical in
private lemma gap_osc_summable {a b c d : ℝ} {K : Set ℝ} {F : ℝ → ℝ}
    (hK_sub : K ⊆ Set.Icc a b) (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K)
    (hF : ContinuousOn F (Set.Icc a b)) (hVB : TINT_DEF_00055_VBStar a b K F) :
    Summable (fun n : ℕ => if isGapRep K c d n then TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) else 0) := by
  have hgp := gapRep_props hK_closed hc hd
  obtain ⟨M, hM0, hM⟩ := hVB
  refine summable_of_sum_range_le (fun n => by
    split_ifs with h
    · have hp := hgp.1 n h
      exact osc_nonneg_of_cont hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
    · exact le_rfl) (c := M) (fun N => ?_)
  let S := (Finset.range N).filter (isGapRep K c d)
  rw [show ∑ n ∈ Finset.range N, (if isGapRep K c d n then TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) else 0) =
      ∑ n ∈ S, TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) from by rw [Finset.sum_filter]]
  let eqv : Fin S.card ≃ { n : ℕ // n ∈ S } := (Fintype.equivFinOfCardEq (by simp)).symm
  have hle := hM S.card (fun j : Fin S.card => gapEndL K (eqv j).1)
    (fun j : Fin S.card => gapEndR K (eqv j).1)
    (fun j => by
      have hr := (Finset.mem_filter.mp (eqv j).2).2
      have hp := hgp.1 _ hr
      exact ⟨(hK_sub hp.1).1, hp.2.2.2.1, (hK_sub hp.2.1).2, hp.1, hp.2.1⟩)
    (fun i j hne => by
      have hri := (Finset.mem_filter.mp (eqv i).2).2
      have hrj := (Finset.mem_filter.mp (eqv j).2).2
      exact hgp.2.1 _ _ hri hrj (fun h => hne (eqv.injective (Subtype.ext h))))
  rwa [Equiv.sum_comp eqv (fun x : { n : ℕ // n ∈ S } => TINT_DEF_00055_osc F (gapEndL K x.1) (gapEndR K x.1)),
      Finset.sum_coe_sort S (fun n => TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n))] at hle

/-- Cola finita de una serie sumable no negativa: existe `N` tal que toda suma finita sobre
índices `≥ N` es menor que `η`. -/
private lemma summable_tail_finset_lt {g : ℕ → ℝ} (hnn : ∀ n, 0 ≤ g n) (hsum : Summable g)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ S : Finset ℕ, (∀ n ∈ S, N ≤ n) → ∑ n ∈ S, g n < η := by
  have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, g n) atTop (𝓝 (∑' n, g n)) :=
    hsum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend η hη
  refine ⟨N, fun S hS => ?_⟩
  let M := S.sup id + 1 + N
  have hsub : S ⊆ Finset.range M \ Finset.range N := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]
    have h1 : n ≤ S.sup id := Finset.le_sup (f := id) hn
    have h2 : N ≤ n := hS n hn
    exact ⟨by omega, by omega⟩
  have hle1 : ∑ n ∈ S, g n ≤ ∑ n ∈ Finset.range M \ Finset.range N, g n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hnn n
  have hdiff : ∑ n ∈ Finset.range M \ Finset.range N, g n =
      (∑ n ∈ Finset.range M, g n) - (∑ n ∈ Finset.range N, g n) := by
    have hsubN : Finset.range N ⊆ Finset.range M := Finset.range_mono (by omega)
    have hadd := Finset.sum_sdiff hsubN (f := g)
    linarith
  have hM_le : ∑ n ∈ Finset.range M, g n ≤ ∑' n, g n := hsum.sum_le_tsum (Finset.range M) fun _ _ => hnn _
  have hN_close := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hN_close
  linarith

/-! ## `TINT-LEM-00019` — Lema 14.6.2: Clausura y equivalencia unilateral en cerrados (`none`) -/

/-- `TINT-LEM-00019` Parte (1) (`choice-use: none`): estabilidad de `VB_*` y `AC_*` bajo clausura
para toda función continua en `[a, b]`. -/
theorem TINT_LEM_00019_acStar_closure {a b : ℝ} (_hab : a < b) {E : Set ℝ} {F : ℝ → ℝ}
    (hE : E ⊆ Set.Icc a b) (hF : ContinuousOn F (Set.Icc a b)) :
    (TINT_DEF_00055_VBStar a b E F → TINT_DEF_00055_VBStar a b (closure E ∩ Set.Icc a b) F) ∧
    (TINT_DEF_00055_ACStar a b E F → TINT_DEF_00055_ACStar a b (closure E ∩ Set.Icc a b) F) := by
  classical
  -- Perturbación común: dada una familia finita en `closure E ∩ [a, b]` y `η, τ > 0`,
  -- existe una familia no solapada con extremos en `E` que controla oscilación y longitud.
  have hperturb : ∀ (p : ℕ) (u v : Fin p → ℝ),
      (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ b ∧
        u j ∈ closure E ∩ Set.Icc a b ∧ v j ∈ closure E ∩ Set.Icc a b) →
      (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
      ∀ (η τ : ℝ), 0 < η → 0 < τ →
      ∃ (u' v' : Fin p → ℝ),
        (∀ j : Fin p, a ≤ u' j ∧ u' j < v' j ∧ v' j ≤ b ∧ u' j ∈ E ∧ v' j ∈ E) ∧
        (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u' i) (v' i)) (Set.Ioo (u' j) (v' j))) ∧
        (∑ j : Fin p, (v' j - u' j)) < (∑ j : Fin p, (v j - u j)) + τ ∧
        (∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j)) ≤
          (∑ j : Fin p, TINT_DEF_00055_osc F (u' j) (v' j)) + η := by
    intro p u v hI hdisj η τ hη hτ
    cases p with
    | zero =>
      exact ⟨u, v, fun j => j.elim0, fun i => i.elim0, by simp [hτ], by simp [le_of_lt hη]⟩
    | succ m =>
      have hp_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous hF
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨σ, hσ, huc_spec⟩ := huc (η / (4 * (m + 1 : ℝ))) (by positivity)
      let σ₁ : ℝ := min σ (τ / (4 * (m + 1 : ℝ)))
      have hσ₁_pos : 0 < σ₁ := lt_min hσ (by positivity)
      -- Distancia mínima entre extremos distintos de {u j, v j}
      let pts : Finset ℝ := Finset.univ.image u ∪ Finset.univ.image v
      let pairs : Finset (ℝ × ℝ) := (pts ×ˢ pts).filter fun x => x.1 < x.2
      have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ σ₁ ∧
          ∀ x ∈ pts, ∀ y ∈ pts, x < y → 2 * ρ < y - x := by
        by_cases hp : pairs.Nonempty
        · let dMin := (pairs.image fun x : ℝ × ℝ => x.2 - x.1).min' (hp.image _)
          have hdMin_pos : 0 < dMin := by
            obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp (Finset.min'_mem (pairs.image fun x : ℝ × ℝ => x.2 - x.1) (hp.image _))
            dsimp only [dMin]; rw [← heq]; exact sub_pos.mpr (Finset.mem_filter.mp hz).2
          refine ⟨min σ₁ (dMin / 3), lt_min hσ₁_pos (by positivity), min_le_left _ _, fun x hx y hy hxy => ?_⟩
          have hmem : y - x ∈ pairs.image fun z : ℝ × ℝ => z.2 - z.1 :=
            Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩
          have hle : dMin ≤ y - x := Finset.min'_le _ _ hmem
          have hρ_le : min σ₁ (dMin / 3) ≤ dMin / 3 := min_le_right _ _
          linarith
        · refine ⟨σ₁, hσ₁_pos, le_rfl, fun x hx y hy hxy => ?_⟩
          exfalso
          have hmem : (x, y) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
          rw [Finset.not_nonempty_iff_eq_empty.mp hp] at hmem
          exact Finset.notMem_empty _ hmem
      obtain ⟨ρ, hρ_pos, hρ_le, hρ_sep⟩ := hρ_ex
      -- Para cada punto w ∈ pts (todos en closure E), elegir un único punto pert w ∈ E con |pert w - w| < ρ
      have hex_pert : ∀ w : ℝ, w ∈ pts → ∃ w' ∈ E, |w' - w| < ρ := by
        intro w hw
        have hwcl : w ∈ closure E := by
          rcases Finset.mem_union.mp hw with h1 | h2
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; exact (hI j).2.2.2.1.1
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; exact (hI j).2.2.2.2.1
        obtain ⟨w', hw'E, hdist⟩ := Metric.mem_closure_iff.mp hwcl ρ hρ_pos
        exact ⟨w', hw'E, by rwa [Real.dist_eq, abs_sub_comm] at hdist⟩
      let pert : ℝ → ℝ := fun w => if h : w ∈ pts then (hex_pert w h).choose else w
      have hpert_E : ∀ w ∈ pts, pert w ∈ E := fun w hw => by
        dsimp only [pert]; rw [dif_pos hw]; exact (hex_pert w hw).choose_spec.1
      have hpert_dist : ∀ w ∈ pts, |pert w - w| < ρ := fun w hw => by
        dsimp only [pert]; rw [dif_pos hw]; exact (hex_pert w hw).choose_spec.2
      have hpert_mono : ∀ x ∈ pts, ∀ y ∈ pts, x ≤ y → pert x ≤ pert y := by
        intro x hx y hy hxy
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact le_rfl
        · have hx1 := (abs_lt.mp (hpert_dist x hx)).2
          have hy1 := (abs_lt.mp (hpert_dist y hy)).1
          have hsep := hρ_sep x hx y hy hlt
          linarith
      have hpert_strict : ∀ x ∈ pts, ∀ y ∈ pts, x < y → pert x < pert y := by
        intro x hx y hy hlt
        have hx1 := (abs_lt.mp (hpert_dist x hx)).2
        have hy1 := (abs_lt.mp (hpert_dist y hy)).1
        have hsep := hρ_sep x hx y hy hlt
        linarith
      let u' : Fin (m + 1) → ℝ := fun j => pert (u j)
      let v' : Fin (m + 1) → ℝ := fun j => pert (v j)
      have hu_pts : ∀ j, u j ∈ pts := fun j => Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ j))
      have hv_pts : ∀ j, v j ∈ pts := fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ j))
      refine ⟨u', v', fun j => ?_, fun i j hne => ?_, ?_, ?_⟩
      · have huE := hpert_E (u j) (hu_pts j)
        have hvE := hpert_E (v j) (hv_pts j)
        exact ⟨(hE huE).1, hpert_strict _ (hu_pts j) _ (hv_pts j) (hI j).2.1, (hE hvE).2, huE, hvE⟩
      · have hord : v i ≤ u j ∨ v j ≤ u i := by
          by_contra hnot; push Not at hnot
          let x := (max (u i) (u j) + min (v i) (v j)) / 2
          have hlt1 : max (u i) (u j) < min (v i) (v j) :=
            max_lt (lt_min (hI i).2.1 hnot.2) (lt_min hnot.1 (hI j).2.1)
          have hx1 : x ∈ Set.Ioo (u i) (v i) :=
            ⟨by dsimp only [x]; linarith [le_max_left (u i) (u j)],
             by dsimp only [x]; linarith [min_le_left (v i) (v j)]⟩
          have hx2 : x ∈ Set.Ioo (u j) (v j) :=
            ⟨by dsimp only [x]; linarith [le_max_right (u i) (u j)],
             by dsimp only [x]; linarith [min_le_right (v i) (v j)]⟩
          exact Set.disjoint_left.mp (hdisj i j hne) hx1 hx2
        rw [Set.disjoint_left]
        intro x hxi hxj
        rcases hord with h1 | h2
        · have := hpert_mono _ (hv_pts i) _ (hu_pts j) h1
          linarith [hxi.2, hxj.1]
        · have := hpert_mono _ (hv_pts j) _ (hu_pts i) h2
          linarith [hxj.2, hxi.1]
      · have hterm_len : ∀ j : Fin (m + 1), (v' j - u' j) < (v j - u j) + 2 * ρ := fun j => by
          have hu1 := (abs_lt.mp (hpert_dist (u j) (hu_pts j))).1
          have hv1 := (abs_lt.mp (hpert_dist (v j) (hv_pts j))).2
          dsimp only [u', v']; linarith
        have hsum1 : ∑ j : Fin (m + 1), (v' j - u' j) <
            ∑ j : Fin (m + 1), ((v j - u j) + 2 * ρ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hterm_len j
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1
        have hρ_τ : ρ ≤ τ / (4 * (m + 1 : ℝ)) := le_trans hρ_le (min_le_right _ _)
        have hmul : (m + 1 : ℝ) * (2 * ρ) < τ := by
          have h1 : (m + 1 : ℝ) * (2 * ρ) ≤ (m + 1 : ℝ) * (2 * (τ / (4 * (m + 1 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hp_pos)
          have h2 : (m + 1 : ℝ) * (2 * (τ / (4 * (m + 1 : ℝ)))) = τ / 2 := by
            field_simp [ne_of_gt hp_pos]; ring
          linarith
        have hcast : ((m + 1 : ℕ) : ℝ) * (2 * ρ) = (m + 1 : ℝ) * (2 * ρ) := by push_cast; rfl
        linarith
      · have hterm_osc : ∀ j : Fin (m + 1),
            TINT_DEF_00055_osc F (u j) (v j) ≤
              TINT_DEF_00055_osc F (u' j) (v' j) + η / (2 * (m + 1 : ℝ)) := by
          intro j
          have huE := hpert_E (u j) (hu_pts j)
          have hvE := hpert_E (v j) (hv_pts j)
          have hlt' : u' j < v' j := hpert_strict _ (hu_pts j) _ (hv_pts j) (hI j).2.1
          have hclose : ∀ x ∈ Set.Icc (u j) (v j), ∃ x' ∈ Set.Icc (u' j) (v' j),
              |F x - F x'| ≤ η / (4 * (m + 1 : ℝ)) := by
            intro x hx
            by_cases h1 : x ∈ Set.Icc (u' j) (v' j)
            · exact ⟨x, h1, by rw [sub_self, abs_zero]; positivity⟩
            · simp only [Set.mem_Icc, not_and_or, not_le] at h1
              rcases h1 with hltL | hgtR
              · refine ⟨u' j, ⟨le_rfl, le_of_lt hlt'⟩, ?_⟩
                have hdist : dist x (u' j) < σ := by
                  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hltL)]
                  have hdu := (abs_lt.mp (hpert_dist (u j) (hu_pts j))).2
                  have hρσ : ρ ≤ σ := le_trans hρ_le (min_le_left _ _)
                  dsimp only [u'] at hltL ⊢; linarith [hx.1]
                have hxI : x ∈ Set.Icc a b := ⟨le_trans (hI j).1 hx.1, le_trans hx.2 (hI j).2.2.1⟩
                have hFcl := huc_spec x hxI (u' j) (hE huE) hdist
                rw [Real.dist_eq] at hFcl; exact le_of_lt hFcl
              · refine ⟨v' j, ⟨le_of_lt hlt', le_rfl⟩, ?_⟩
                have hdist : dist x (v' j) < σ := by
                  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgtR)]
                  have hdv := (abs_lt.mp (hpert_dist (v j) (hv_pts j))).1
                  have hρσ : ρ ≤ σ := le_trans hρ_le (min_le_left _ _)
                  dsimp only [v'] at hgtR ⊢; linarith [hx.2]
                have hxI : x ∈ Set.Icc a b := ⟨le_trans (hI j).1 hx.1, le_trans hx.2 (hI j).2.2.1⟩
                have hFcl := huc_spec x hxI (v' j) (hE hvE) hdist
                rw [Real.dist_eq] at hFcl; exact le_of_lt hFcl
          refine osc_le_of_forall (le_of_lt (hI j).2.1) fun x hx y hy => ?_
          obtain ⟨x', hx', hFx⟩ := hclose x hx
          obtain ⟨y', hy', hFy⟩ := hclose y hy
          have hmid := abs_sub_le_osc hF (hE huE).1 (le_of_lt hlt') (hE hvE).2 hx' hy'
          have htri : |F y - F x| ≤ |F y - F y'| + |F y' - F x'| + |F x' - F x| := by
            have h1 : F y - F x = (F y - F y') + (F y' - F x') + (F x' - F x) := by ring
            rw [h1]
            linarith [abs_add_le ((F y - F y') + (F y' - F x')) (F x' - F x),
                      abs_add_le (F y - F y') (F y' - F x')]
          rw [abs_sub_comm (F x') (F x)] at htri
          have hhalf : η / (4 * (m + 1 : ℝ)) + η / (4 * (m + 1 : ℝ)) = η / (2 * (m + 1 : ℝ)) := by
            field_simp [ne_of_gt hp_pos]; ring
          linarith
        calc ∑ j : Fin (m + 1), TINT_DEF_00055_osc F (u j) (v j)
            ≤ ∑ j : Fin (m + 1), (TINT_DEF_00055_osc F (u' j) (v' j) + η / (2 * (m + 1 : ℝ))) :=
              Finset.sum_le_sum fun j _ => hterm_osc j
          _ = (∑ j : Fin (m + 1), TINT_DEF_00055_osc F (u' j) (v' j)) +
                ((m + 1 : ℕ) : ℝ) * (η / (2 * (m + 1 : ℝ))) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (∑ j : Fin (m + 1), TINT_DEF_00055_osc F (u' j) (v' j)) + η := by
              have heq : ((m + 1 : ℕ) : ℝ) * (η / (2 * (m + 1 : ℝ))) = η / 2 := by
                push_cast; field_simp [ne_of_gt hp_pos]
              linarith
  constructor
  · rintro ⟨M, hM0, hM⟩
    refine ⟨M, hM0, fun p u v hI hdisj => ?_⟩
    refine le_of_forall_pos_lt_add fun η hη => ?_
    obtain ⟨u', v', hI', hdisj', _, hosc⟩ := hperturb p u v hI hdisj (η / 2) 1 (half_pos hη) zero_lt_one
    linarith [hM p u' v' hI' hdisj']
  · intro hAC ε hε
    obtain ⟨δ, hδ, hAC'⟩ := hAC (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun p u v hI hdisj hlen => ?_⟩
    obtain ⟨u', v', hI', hdisj', hlen', hosc⟩ :=
      hperturb p u v hI hdisj (ε / 2) (δ - ∑ j : Fin p, (v j - u j)) (half_pos hε) (by linarith)
    have hlen_u' : ∑ j : Fin p, (v' j - u' j) < δ := by linarith
    linarith [hAC' p u' v' hI' hdisj' hlen_u']

/-- `TINT-LEM-00019` Parte (2) (`choice-use: none`): en todo conjunto cerrado `K ⊆ [a, b]`
y toda `F ∈ C([a, b])`, `AC_*(K)` equivale a la versión unilateral `AC_*^{(1)}(K)`. -/
theorem TINT_LEM_00019_acStar_iff_acStar1_closed {a b : ℝ} (_hab : a < b) {K : Set ℝ} {F : ℝ → ℝ}
    (hK_sub : K ⊆ Set.Icc a b) (hK_closed : IsClosed K) (hF : ContinuousOn F (Set.Icc a b)) :
    TINT_DEF_00055_ACStar a b K F ↔ TINT_DEF_00055_ACStar1 a b K F := by
  classical
  constructor
  · intro hAC ε hε
    -- Caso K = ∅: vacuo
    by_cases hKne : K.Nonempty
    · have hK_bddB : BddBelow K := ⟨a, fun _ hx => (hK_sub hx).1⟩
      have hK_bddA : BddAbove K := ⟨b, fun _ hx => (hK_sub hx).2⟩
      let c := sInf K
      let d := sSup K
      have hcK : c ∈ K := hK_closed.csInf_mem hKne hK_bddB
      have hdK : d ∈ K := hK_closed.csSup_mem hKne hK_bddA
      have hcd_le : c ≤ d := le_trans (csInf_le hK_bddB hcK) (le_csSup hK_bddA hcK)
      -- Caso K = {c} unitario: a lo sumo dos intervalos no degenerados tocan c
      rcases eq_or_lt_of_le hcd_le with hcd_eq | hcd_lt
      · have hK_eq : K = {c} := by
          ext x; constructor
          · intro hx
            exact le_antisymm (hcd_eq ▸ le_csSup hK_bddA hx) (csInf_le hK_bddB hx)
          · rintro rfl; exact hcK
        obtain ⟨σ, hσ, hcont_c⟩ := Metric.continuousWithinAt_iff.mp (hF c (hK_sub hcK)) (ε / 8) (by positivity)
        refine ⟨σ, hσ, fun p u v hI hdisj hlen => ?_⟩
        -- En K = {c}, a lo sumo 1 intervalo tiene u j = c y a lo sumo 1 tiene v j = c
        let SL := Finset.univ.filter fun j : Fin p => u j = c
        let SR := Finset.univ.filter fun j : Fin p => v j = c
        have hSL : SL.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
          by_contra hne
          have hui : u i = c := (Finset.mem_filter.mp hi).2
          have huj : u j = c := (Finset.mem_filter.mp hj).2
          have hvi : c < v i := hui ▸ (hI i).2.1
          have hvj : c < v j := huj ▸ (hI j).2.1
          let x := (c + min (v i) (v j)) / 2
          have hx1 : x ∈ Set.Ioo (u i) (v i) :=
            ⟨by rw [hui]; dsimp only [x]; linarith [lt_min hvi hvj],
             by dsimp only [x]; linarith [min_le_left (v i) (v j), lt_min hvi hvj]⟩
          have hx2 : x ∈ Set.Ioo (u j) (v j) :=
            ⟨by rw [huj]; dsimp only [x]; linarith [lt_min hvi hvj],
             by dsimp only [x]; linarith [min_le_right (v i) (v j), lt_min hvi hvj]⟩
          exact Set.disjoint_left.mp (hdisj i j hne) hx1 hx2
        have hSR : SR.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
          by_contra hne
          have hvi : v i = c := (Finset.mem_filter.mp hi).2
          have hvj : v j = c := (Finset.mem_filter.mp hj).2
          have hui : u i < c := hvi ▸ (hI i).2.1
          have huj : u j < c := hvj ▸ (hI j).2.1
          let x := (max (u i) (u j) + c) / 2
          have hx1 : x ∈ Set.Ioo (u i) (v i) :=
            ⟨by dsimp only [x]; linarith [le_max_left (u i) (u j), max_lt hui huj],
             by rw [hvi]; dsimp only [x]; linarith [max_lt hui huj]⟩
          have hx2 : x ∈ Set.Ioo (u j) (v j) :=
            ⟨by dsimp only [x]; linarith [le_max_right (u i) (u j), max_lt hui huj],
             by rw [hvj]; dsimp only [x]; linarith [max_lt hui huj]⟩
          exact Set.disjoint_left.mp (hdisj i j hne) hx1 hx2
        have hcov : (Finset.univ : Finset (Fin p)) ⊆ SL ∪ SR := fun j _ => by
          rw [Finset.mem_union]
          rcases (hI j).2.2.2 with hu | hv
          · rw [hK_eq] at hu; exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
          · rw [hK_eq] at hv; exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        have hcard_p : p ≤ 2 := by
          have := Finset.card_le_card hcov
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact le_trans this (le_trans (Finset.card_union_le SL SR) (Nat.add_le_add hSL hSR))
        have hosc_lt : ∀ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) ≤ ε / 4 := fun j => by
          have hlen_j : v j - u j < σ := lt_of_le_of_lt
            (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (le_of_lt (hI i).2.1)) (Finset.mem_univ j)) hlen
          have hc_mem : c ∈ Set.Icc (u j) (v j) := by
            rcases (hI j).2.2.2 with hu | hv
            · rw [hK_eq] at hu; rw [Set.mem_singleton_iff] at hu; exact ⟨le_of_eq hu, le_of_lt (hu ▸ (hI j).2.1)⟩
            · rw [hK_eq] at hv; rw [Set.mem_singleton_iff] at hv; exact ⟨le_of_lt (hv ▸ (hI j).2.1), le_of_eq hv.symm⟩
          refine osc_le_of_forall (le_of_lt (hI j).2.1) fun x hx y hy => ?_
          have hdx : dist x c < σ := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hc_mem.1, hc_mem.2]
          have hdy : dist y c < σ := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hc_mem.1, hc_mem.2]
          have hFx := hcont_c ⟨le_trans (hI j).1 hx.1, le_trans hx.2 (hI j).2.2.1⟩ hdx
          have hFy := hcont_c ⟨le_trans (hI j).1 hy.1, le_trans hy.2 (hI j).2.2.1⟩ hdy
          rw [Real.dist_eq] at hFx hFy
          have htri : |F y - F x| ≤ |F y - F c| + |F x - F c| := by
            have : F y - F x = (F y - F c) - (F x - F c) := by ring
            rw [this]; exact abs_sub _ _
          linarith
        calc ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j)
            ≤ ∑ _j : Fin p, (ε / 4) := Finset.sum_le_sum fun j _ => hosc_lt j
          _ = (p : ℝ) * (ε / 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 2 * (ε / 4) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_p) (by positivity)
          _ < ε := by linarith
      · -- Caso general c < d: descomposición por huecos contiguos de (c, d) \ K
        obtain ⟨δ₀, hδ₀, hAC0⟩ := hAC (ε / 16) (by positivity)
        have hgp := gapRep_props hK_closed hcK hdK
        have hsum_len := gap_lengths_summable (le_of_lt hcd_lt) hK_closed hcK hdK
        obtain ⟨N, hN_tail⟩ := summable_tail_finset_lt
          (fun n => by split_ifs with h; exact sub_nonneg.mpr (le_of_lt (hgp.1 n h).2.2.2.1); exact le_rfl)
          hsum_len (half_pos hδ₀)
        have huc := isCompact_Icc.uniformContinuousOn_of_continuous hF
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨σ, hσ, huc_spec⟩ := huc (ε / (16 * ((N : ℝ) + 2))) (by positivity)
        let δ := min (δ₀ / 2) σ
        have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) hσ
        refine ⟨δ, hδ_pos, fun p u v hI hdisj hlen => ?_⟩
        -- Función auxiliar: para todo [x, y] ⊆ [a, b] de longitud < σ, osc F x y ≤ ε / (16 (N + 2))
        have hsmall_osc : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → y - x < σ →
            TINT_DEF_00055_osc F x y ≤ ε / (16 * ((N : ℝ) + 2)) := by
          intro x y hax hxy hyb hlt
          refine osc_le_of_forall hxy fun s hs t ht => ?_
          have hdist : dist t s < σ := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
          have h1 := huc_spec t ⟨le_trans hax ht.1, le_trans ht.2 hyb⟩
            s ⟨le_trans hax hs.1, le_trans hs.2 hyb⟩ hdist
          rw [Real.dist_eq] at h1; exact le_of_lt h1
        -- Acotar cada osc F (u j) (v j) descomponiendo [u j, v j] en:
        --   (a) posible tramo izquierdo fuera de [c, d] o en un hueco (α_n, β_n) con β_n = u'_j
        --   (b) núcleo [u'_j, v'_j] con ambos extremos en K (si u'_j < v'_j)
        --   (c) posible tramo derecho fuera de [c, d] o en un hueco (α_m, β_m) con α_m = v'_j
        have hK_Icc : ∀ x ∈ K, c ≤ x ∧ x ≤ d := fun x hx => ⟨csInf_le hK_bddB hx, le_csSup hK_bddA hx⟩
        let K_in : Fin p → Set ℝ := fun j => K ∩ Set.Icc (u j) (v j)
        have hKin_ne : ∀ j, (K_in j).Nonempty := fun j => by
          rcases (hI j).2.2.2 with hu | hv
          · exact ⟨u j, hu, le_rfl, le_of_lt (hI j).2.1⟩
          · exact ⟨v j, hv, le_of_lt (hI j).2.1, le_rfl⟩
        have hKin_cl : ∀ j, IsClosed (K_in j) := fun j => hK_closed.inter isClosed_Icc
        let u' : Fin p → ℝ := fun j => sInf (K_in j)
        let v' : Fin p → ℝ := fun j => sSup (K_in j)
        have hu'_mem : ∀ j, u' j ∈ K_in j := fun j =>
          (hKin_cl j).csInf_mem (hKin_ne j) ⟨u j, fun _ h => h.2.1⟩
        have hv'_mem : ∀ j, v' j ∈ K_in j := fun j =>
          (hKin_cl j).csSup_mem (hKin_ne j) ⟨v j, fun _ h => h.2.2⟩
        have hu'_le_v' : ∀ j, u' j ≤ v' j := fun j =>
          le_trans (csInf_le ⟨u j, fun _ h => h.2.1⟩ (hu'_mem j)) (le_csSup ⟨v j, fun _ h => h.2.2⟩ (hu'_mem j))
        -- Descomposición de cada oscilación en 3 piezas: [u j, u' j], [u' j, v' j], [v' j, v j]
        have hosc3 : ∀ j : Fin p,
            TINT_DEF_00055_osc F (u j) (v j) ≤
              TINT_DEF_00055_osc F (u j) (u' j) +
              TINT_DEF_00055_osc F (u' j) (v' j) +
              TINT_DEF_00055_osc F (v' j) (v j) := fun j => by
          have h1 := osc_split hF (hI j).1 (hu'_mem j).2.1 (le_trans (hu'_le_v' j) (hv'_mem j).2.2) (hI j).2.2.1
          have h2 := osc_split hF (le_trans (hI j).1 (hu'_mem j).2.1) (hu'_le_v' j) (hv'_mem j).2.2 (hI j).2.2.1
          linarith
        -- 1) Núcleos [u' j, v' j] con u' j < v' j: suman < ε / 16
        have hcore_sum : ∑ j : Fin p, TINT_DEF_00055_osc F (u' j) (v' j) < ε / 16 := by
          let Sc := Finset.univ.filter fun j : Fin p => u' j < v' j
          have hrew : ∑ j : Fin p, TINT_DEF_00055_osc F (u' j) (v' j) =
              ∑ j ∈ Sc, TINT_DEF_00055_osc F (u' j) (v' j) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
            have heq : u' j = v' j := le_antisymm (hu'_le_v' j) (le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            rw [heq]; refine le_antisymm (osc_le_of_forall le_rfl fun x hx y hy => by
              have hx' : x = v' j := le_antisymm hx.2 hx.1
              have hy' : y = v' j := le_antisymm hy.2 hy.1
              rw [hx', hy', sub_self, abs_zero]) (osc_nonneg_of_cont hF (hK_sub (hv'_mem j).1).1 le_rfl (hK_sub (hv'_mem j).1).2)
          rw [hrew]
          let eqc : Fin Sc.card ≃ { j : Fin p // j ∈ Sc } := (Fintype.equivFinOfCardEq (by simp)).symm
          have hlen_c : ∑ t : Fin Sc.card, (v' (eqc t).1 - u' (eqc t).1) < δ₀ := by
            rw [Equiv.sum_comp eqc (fun x : { j : Fin p // j ∈ Sc } => v' x.1 - u' x.1),
                Finset.sum_coe_sort Sc (fun j => v' j - u' j)]
            calc ∑ j ∈ Sc, (v' j - u' j)
                ≤ ∑ j ∈ Sc, (v j - u j) := Finset.sum_le_sum fun j _ => by linarith [(hu'_mem j).2.1, (hv'_mem j).2.2]
              _ ≤ ∑ j : Fin p, (v j - u j) := Finset.sum_le_univ_sum_of_nonneg fun j => sub_nonneg.mpr (le_of_lt (hI j).2.1)
              _ < δ := hlen
              _ ≤ δ₀ / 2 := min_le_left _ _
              _ < δ₀ := half_lt_self hδ₀
          have hACc := hAC0 Sc.card (fun t => u' (eqc t).1) (fun t => v' (eqc t).1)
            (fun t => ⟨(hK_sub (hu'_mem _).1).1, (Finset.mem_filter.mp (eqc t).2).2,
              (hK_sub (hv'_mem _).1).2, (hu'_mem _).1, (hv'_mem _).1⟩)
            (fun t₁ t₂ hne => (hdisj _ _ (fun h => hne (eqc.injective (Subtype.ext h)))).mono
              (Set.Ioo_subset_Ioo (hu'_mem _).2.1 (hv'_mem _).2.2)
              (Set.Ioo_subset_Ioo (hu'_mem _).2.1 (hv'_mem _).2.2))
            hlen_c
          rwa [Equiv.sum_comp eqc (fun x : { j : Fin p // j ∈ Sc } => TINT_DEF_00055_osc F (u' x.1) (v' x.1)),
              Finset.sum_coe_sort Sc (fun j => TINT_DEF_00055_osc F (u' j) (v' j))] at hACc
        -- 2) Tramos izquierdos [u j, u' j] (cuando u j < u' j):
        --    Si u j < c entonces u' j = c (a lo sumo 1 índice j);
        --    si c ≤ u j < u' j entonces (u j, u' j) está contenido en un único hueco n con gapEndR K n = u' j,
        --    y los distintos j producen índices n INYECTIVOS!
        have hleft_sum : ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (u' j) <
            ((N : ℝ) + 1) * (ε / (16 * ((N : ℝ) + 2))) + ε / 16 := by
          let SL_pos := Finset.univ.filter fun j : Fin p => u j < u' j
          have hrew : ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (u' j) =
              ∑ j ∈ SL_pos, TINT_DEF_00055_osc F (u j) (u' j) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
            have heq : u j = u' j := le_antisymm (hu'_mem j).2.1
              (le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            rw [heq]; refine le_antisymm (osc_le_of_forall le_rfl fun x hx y hy => by
              have hx' : x = u' j := le_antisymm hx.2 hx.1
              have hy' : y = u' j := le_antisymm hy.2 hy.1
              rw [hx', hy', sub_self, abs_zero]) (osc_nonneg_of_cont hF (hK_sub (hu'_mem j).1).1 le_rfl (hK_sub (hu'_mem j).1).2)
          rw [hrew]
          let SL_out := SL_pos.filter fun j : Fin p => u j < c
          let SL_in := SL_pos.filter fun j : Fin p => c ≤ u j
          have hsplit_L : ∑ j ∈ SL_pos, TINT_DEF_00055_osc F (u j) (u' j) =
              (∑ j ∈ SL_out, TINT_DEF_00055_osc F (u j) (u' j)) +
              (∑ j ∈ SL_in, TINT_DEF_00055_osc F (u j) (u' j)) := by
            rw [← Finset.sum_filter_add_sum_filter_not SL_pos (fun j : Fin p => u j < c)]
            congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp [SL_in]
          -- En SL_out hay a lo sumo 1 elemento (todos contienen (u j, c) con c ≤ u' j)
          have hSL_out_card : SL_out.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
            by_contra hne
            have hui : u i < c := (Finset.mem_filter.mp hi).2
            have huj : u j < c := (Finset.mem_filter.mp hj).2
            have hci : c ≤ u' i := (hK_Icc _ (hu'_mem i).1).1
            have hcj : c ≤ u' j := (hK_Icc _ (hu'_mem j).1).1
            have hvi : c ≤ v i := le_trans hci (hu'_mem i).2.2
            have hvj : c ≤ v j := le_trans hcj (hu'_mem j).2.2
            let x := (max (u i) (u j) + c) / 2
            have hx1 : x ∈ Set.Ioo (u i) (v i) :=
              ⟨by dsimp only [x]; linarith [le_max_left (u i) (u j), max_lt hui huj],
               by dsimp only [x]; linarith [max_lt hui huj, hvi]⟩
            have hx2 : x ∈ Set.Ioo (u j) (v j) :=
              ⟨by dsimp only [x]; linarith [le_max_right (u i) (u j), max_lt hui huj],
               by dsimp only [x]; linarith [max_lt hui huj, hvj]⟩
            exact Set.disjoint_left.mp (hdisj i j hne) hx1 hx2
          have hSL_out_le : ∑ j ∈ SL_out, TINT_DEF_00055_osc F (u j) (u' j) ≤
              ε / (16 * ((N : ℝ) + 2)) := by
            calc ∑ j ∈ SL_out, TINT_DEF_00055_osc F (u j) (u' j)
                ≤ ∑ _j ∈ SL_out, (ε / (16 * ((N : ℝ) + 2))) := Finset.sum_le_sum fun j hj => by
                  have hlt_σ : u' j - u j < σ := lt_of_le_of_lt
                    (by have := Finset.single_le_sum (fun i _ => sub_nonneg.mpr (le_of_lt (hI i).2.1)) (Finset.mem_univ j)
                        linarith [(hu'_mem j).2.2])
                    (lt_of_lt_of_le hlen (min_le_right _ _))
                  exact hsmall_osc (hI j).1 (hu'_mem j).2.1 (le_trans (hu'_mem j).2.2 (hI j).2.2.1) hlt_σ
              _ = (SL_out.card : ℝ) * (ε / (16 * ((N : ℝ) + 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 1 * (ε / (16 * ((N : ℝ) + 2))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hSL_out_card) (by positivity)
              _ = ε / (16 * ((N : ℝ) + 2)) := one_mul _
          -- En SL_in, cada j tiene su punto medio en un hueco único n(j) con gapEndR K (n j) = u' j
          have hex_gapL : ∀ j ∈ SL_in, ∃ n : ℕ, isGapRep K c d n ∧
              gapEndL K n ≤ u j ∧ gapEndR K n = u' j := fun j hj => by
            have hj1 := (Finset.mem_filter.mp hj).1
            have hlt_u : u j < u' j := (Finset.mem_filter.mp hj1).2
            have hc_le_u : c ≤ u j := (Finset.mem_filter.mp hj).2
            have hu'_le_d : u' j ≤ d := (hK_Icc _ (hu'_mem j).1).2
            let mid := (u j + u' j) / 2
            have hmid_in : mid ∈ Set.Ioo c d \ K := by
              refine ⟨⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩, fun hK => ?_⟩
              have hmem_Kin : mid ∈ K_in j := ⟨hK, by dsimp only [mid]; linarith,
                le_trans (by dsimp only [mid]; linarith) (hu'_mem j).2.2⟩
              have := csInf_le ⟨u j, fun _ h => h.2.1⟩ hmem_Kin
              change u' j ≤ mid at this; dsimp only [mid] at this; linarith
            obtain ⟨n, hrep, hmid_g, hL_eq, hR_eq⟩ := hgp.2.2 mid hmid_in
            refine ⟨n, hrep, ?_, ?_⟩
            · have hp := hgp.1 n hrep
              by_contra hgt; push Not at hgt
              have hmem_Kin : gapEndL K n ∈ K_in j :=
                ⟨hp.1, le_of_lt hgt, le_trans (le_of_lt (lt_trans hmid_g.1 (by dsimp only [mid]; linarith))) (hu'_mem j).2.2⟩
              have := csInf_le ⟨u j, fun _ h => h.2.1⟩ hmem_Kin
              change u' j ≤ gapEndL K n at this
              linarith [hmid_g.1, show mid < u' j by dsimp only [mid]; linarith]
            · have hp := hgp.1 n hrep
              apply le_antisymm
              · rw [hR_eq]; exact csInf_le ⟨mid, fun _ h => le_of_lt h.2⟩ ⟨(hu'_mem j).1, by dsimp only [mid]; linarith⟩
              · by_contra hlt; push Not at hlt
                have hmem_Kin : gapEndR K n ∈ K_in j :=
                  ⟨hp.2.1, le_of_lt (lt_trans (by dsimp only [mid]; linarith) hmid_g.2),
                   le_trans (le_of_lt hlt) (hu'_mem j).2.2⟩
                have := csInf_le ⟨u j, fun _ h => h.2.1⟩ hmem_Kin
                change u' j ≤ gapEndR K n at this; linarith
          let gL : Fin p → ℕ := fun j => if h : j ∈ SL_in then (hex_gapL j h).choose else 0
          have hgL_inj : Set.InjOn gL (SL_in : Set (Fin p)) := fun i hi j hj heq => by
            by_contra hne
            have hi' : i ∈ SL_in := hi
            have hj' : j ∈ SL_in := hj
            have hsi := (hex_gapL i hi').choose_spec
            have hsj := (hex_gapL j hj').choose_spec
            have hne_g : gL i = gL j := heq
            dsimp only [gL] at hne_g; rw [dif_pos hi', dif_pos hj'] at hne_g
            have hu'_eq : u' i = u' j := hsi.2.2.symm.trans (by rw [hne_g]; exact hsj.2.2)
            have hui_lt : u i < u' i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).2
            have huj_lt : u j < u' j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj').1).2
            let x := (max (u i) (u j) + u' i) / 2
            have hx1 : x ∈ Set.Ioo (u i) (v i) :=
              ⟨by dsimp only [x]; linarith [le_max_left (u i) (u j), max_lt hui_lt (hu'_eq ▸ huj_lt)],
               by dsimp only [x]; linarith [max_lt hui_lt (hu'_eq ▸ huj_lt), (hu'_mem i).2.2]⟩
            have hx2 : x ∈ Set.Ioo (u j) (v j) :=
              ⟨by dsimp only [x]; linarith [le_max_right (u i) (u j), max_lt hui_lt (hu'_eq ▸ huj_lt)],
               by dsimp only [x]; linarith [max_lt hui_lt (hu'_eq ▸ huj_lt), hu'_eq, (hu'_mem j).2.2]⟩
            exact Set.disjoint_left.mp (hdisj i j hne) hx1 hx2
          let SL_small := SL_in.filter fun j => gL j < N
          let SL_tail := SL_in.filter fun j => N ≤ gL j
          have hsplit_in : ∑ j ∈ SL_in, TINT_DEF_00055_osc F (u j) (u' j) =
              (∑ j ∈ SL_small, TINT_DEF_00055_osc F (u j) (u' j)) +
              (∑ j ∈ SL_tail, TINT_DEF_00055_osc F (u j) (u' j)) := by
            rw [← Finset.sum_filter_add_sum_filter_not SL_in (fun j => gL j < N)]
            congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp [SL_tail]
          have hSL_small_card : SL_small.card ≤ N := by
            have hinj : Set.InjOn gL (SL_small : Set (Fin p)) :=
              hgL_inj.mono (Finset.filter_subset _ _)
            have hsub : SL_small.image gL ⊆ Finset.range N := fun n hn => by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            rw [← Finset.card_image_of_injOn hinj]
            exact le_trans (Finset.card_le_card hsub) (by simp)
          have hSL_small_le : ∑ j ∈ SL_small, TINT_DEF_00055_osc F (u j) (u' j) ≤
              (N : ℝ) * (ε / (16 * ((N : ℝ) + 2))) := by
            calc ∑ j ∈ SL_small, TINT_DEF_00055_osc F (u j) (u' j)
                ≤ ∑ _j ∈ SL_small, (ε / (16 * ((N : ℝ) + 2))) := Finset.sum_le_sum fun j hj => by
                  have hlt_σ : u' j - u j < σ := lt_of_le_of_lt
                    (by have := Finset.single_le_sum (fun i _ => sub_nonneg.mpr (le_of_lt (hI i).2.1)) (Finset.mem_univ j)
                        linarith [(hu'_mem j).2.2])
                    (lt_of_lt_of_le hlen (min_le_right _ _))
                  exact hsmall_osc (hI j).1 (hu'_mem j).2.1 (le_trans (hu'_mem j).2.2 (hI j).2.2.1) hlt_σ
              _ = (SL_small.card : ℝ) * (ε / (16 * ((N : ℝ) + 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (N : ℝ) * (ε / (16 * ((N : ℝ) + 2))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hSL_small_card) (by positivity)
          have hSL_tail_lt : ∑ j ∈ SL_tail, TINT_DEF_00055_osc F (u j) (u' j) < ε / 16 := by
            let St := SL_tail.image gL
            have hSt_rep : ∀ n ∈ St, isGapRep K c d n ∧ N ≤ n := fun n hn => by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
              have hj_in := (Finset.mem_filter.mp hj).1
              have hj_ge := (Finset.mem_filter.mp hj).2
              dsimp only [gL] at hj_ge ⊢; rw [dif_pos hj_in] at hj_ge ⊢
              exact ⟨(hex_gapL j hj_in).choose_spec.1, hj_ge⟩
            have hSt_len : ∑ n ∈ St, (gapEndR K n - gapEndL K n) < δ₀ := by
              have h1 := hN_tail St fun n hn => (hSt_rep n hn).2
              have heq : ∑ n ∈ St, (if isGapRep K c d n then gapEndR K n - gapEndL K n else 0) =
                  ∑ n ∈ St, (gapEndR K n - gapEndL K n) :=
                Finset.sum_congr rfl fun n hn => if_pos (hSt_rep n hn).1
              rw [heq] at h1; linarith [half_lt_self hδ₀]
            let eqt : Fin St.card ≃ { n : ℕ // n ∈ St } := (Fintype.equivFinOfCardEq (by simp)).symm
            have hACt := hAC0 St.card (fun t => gapEndL K (eqt t).1) (fun t => gapEndR K (eqt t).1)
              (fun t => by
                have hp := hgp.1 _ (hSt_rep _ (eqt t).2).1
                exact ⟨(hK_sub hp.1).1, hp.2.2.2.1, (hK_sub hp.2.1).2, hp.1, hp.2.1⟩)
              (fun t₁ t₂ hne => hgp.2.1 _ _ (hSt_rep _ (eqt t₁).2).1 (hSt_rep _ (eqt t₂).2).1
                (fun h => hne (eqt.injective (Subtype.ext h))))
              (by
                rw [Equiv.sum_comp eqt (fun x : { n : ℕ // n ∈ St } => gapEndR K x.1 - gapEndL K x.1),
                    Finset.sum_coe_sort St (fun n => gapEndR K n - gapEndL K n)]
                exact hSt_len)
            rw [Equiv.sum_comp eqt (fun x : { n : ℕ // n ∈ St } => TINT_DEF_00055_osc F (gapEndL K x.1) (gapEndR K x.1)),
                Finset.sum_coe_sort St (fun n => TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n))] at hACt
            have hle_t : ∑ j ∈ SL_tail, TINT_DEF_00055_osc F (u j) (u' j) ≤
                ∑ n ∈ St, TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) := by
              have hinj : Set.InjOn gL (SL_tail : Set (Fin p)) := hgL_inj.mono (Finset.filter_subset _ _)
              rw [Finset.sum_image (fun i hi j hj h => hinj hi hj h)]
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_in := (Finset.mem_filter.mp hj).1
              have hs := (hex_gapL j hj_in).choose_spec
              have hgl_eq : gL j = (hex_gapL j hj_in).choose := by dsimp only [gL]; rw [dif_pos hj_in]
              rw [hgl_eq]
              have hp := hgp.1 _ hs.1
              exact osc_mono hF (hK_sub hp.1).1 hs.2.1 (hu'_mem j).2.1 (le_of_eq hs.2.2.symm) (hK_sub hp.2.1).2
            linarith
          linarith
        -- 3) Tramos derechos [v' j, v j] (simétrico exacto)
        have hright_sum : ∑ j : Fin p, TINT_DEF_00055_osc F (v' j) (v j) <
            ((N : ℝ) + 1) * (ε / (16 * ((N : ℝ) + 2))) + ε / 16 := by
          let SR_pos := Finset.univ.filter fun j : Fin p => v' j < v j
          have hrew : ∑ j : Fin p, TINT_DEF_00055_osc F (v' j) (v j) =
              ∑ j ∈ SR_pos, TINT_DEF_00055_osc F (v' j) (v j) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
            have heq : v' j = v j := le_antisymm (hv'_mem j).2.2
              (le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            rw [heq]; refine le_antisymm (osc_le_of_forall le_rfl fun x hx y hy => by
              have hx' : x = v j := le_antisymm hx.2 hx.1
              have hy' : y = v j := le_antisymm hy.2 hy.1
              rw [hx', hy', sub_self, abs_zero]) (osc_nonneg_of_cont hF (le_trans (hI j).1 (le_of_lt (hI j).2.1)) le_rfl (hI j).2.2.1)
          rw [hrew]
          let SR_out := SR_pos.filter fun j : Fin p => d < v j
          let SR_in := SR_pos.filter fun j : Fin p => v j ≤ d
          have hsplit_R : ∑ j ∈ SR_pos, TINT_DEF_00055_osc F (v' j) (v j) =
              (∑ j ∈ SR_out, TINT_DEF_00055_osc F (v' j) (v j)) +
              (∑ j ∈ SR_in, TINT_DEF_00055_osc F (v' j) (v j)) := by
            rw [← Finset.sum_filter_add_sum_filter_not SR_pos (fun j : Fin p => d < v j)]
            congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp [SR_in]
          have hSR_out_card : SR_out.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
            by_contra hne
            have hvi : d < v i := (Finset.mem_filter.mp hi).2
            have hvj : d < v j := (Finset.mem_filter.mp hj).2
            have hui : u i ≤ d := le_trans (hv'_mem i).2.1 (hK_Icc _ (hv'_mem i).1).2
            have huj : u j ≤ d := le_trans (hv'_mem j).2.1 (hK_Icc _ (hv'_mem j).1).2
            let x := (d + min (v i) (v j)) / 2
            have hx1 : x ∈ Set.Ioo (u i) (v i) :=
              ⟨by dsimp only [x]; linarith [lt_min hvi hvj, hui],
               by dsimp only [x]; linarith [min_le_left (v i) (v j), lt_min hvi hvj]⟩
            have hx2 : x ∈ Set.Ioo (u j) (v j) :=
              ⟨by dsimp only [x]; linarith [lt_min hvi hvj, huj],
               by dsimp only [x]; linarith [min_le_right (v i) (v j), lt_min hvi hvj]⟩
            exact Set.disjoint_left.mp (hdisj i j hne) hx1 hx2
          have hSR_out_le : ∑ j ∈ SR_out, TINT_DEF_00055_osc F (v' j) (v j) ≤
              ε / (16 * ((N : ℝ) + 2)) := by
            calc ∑ j ∈ SR_out, TINT_DEF_00055_osc F (v' j) (v j)
                ≤ ∑ _j ∈ SR_out, (ε / (16 * ((N : ℝ) + 2))) := Finset.sum_le_sum fun j hj => by
                  have hlt_σ : v j - v' j < σ := lt_of_le_of_lt
                    (by have := Finset.single_le_sum (fun i _ => sub_nonneg.mpr (le_of_lt (hI i).2.1)) (Finset.mem_univ j)
                        linarith [(hv'_mem j).2.1])
                    (lt_of_lt_of_le hlen (min_le_right _ _))
                  exact hsmall_osc (le_trans (hI j).1 (hv'_mem j).2.1) (hv'_mem j).2.2 (hI j).2.2.1 hlt_σ
              _ = (SR_out.card : ℝ) * (ε / (16 * ((N : ℝ) + 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 1 * (ε / (16 * ((N : ℝ) + 2))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hSR_out_card) (by positivity)
              _ = ε / (16 * ((N : ℝ) + 2)) := one_mul _
          have hex_gapR : ∀ j ∈ SR_in, ∃ n : ℕ, isGapRep K c d n ∧
              gapEndL K n = v' j ∧ v j ≤ gapEndR K n := fun j hj => by
            have hj1 := (Finset.mem_filter.mp hj).1
            have hlt_v : v' j < v j := (Finset.mem_filter.mp hj1).2
            have hv_le_d : v j ≤ d := (Finset.mem_filter.mp hj).2
            have hc_le_v' : c ≤ v' j := (hK_Icc _ (hv'_mem j).1).1
            let mid := (v' j + v j) / 2
            have hmid_in : mid ∈ Set.Ioo c d \ K := by
              refine ⟨⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩, fun hK => ?_⟩
              have hmem_Kin : mid ∈ K_in j := ⟨hK, le_trans (hv'_mem j).2.1 (by dsimp only [mid]; linarith),
                by dsimp only [mid]; linarith⟩
              have := le_csSup ⟨v j, fun _ h => h.2.2⟩ hmem_Kin
              change mid ≤ v' j at this; dsimp only [mid] at this; linarith
            obtain ⟨n, hrep, hmid_g, hL_eq, hR_eq⟩ := hgp.2.2 mid hmid_in
            refine ⟨n, hrep, ?_, ?_⟩
            · have hp := hgp.1 n hrep
              apply le_antisymm
              · by_contra hgt; push Not at hgt
                have hmem_Kin : gapEndL K n ∈ K_in j :=
                  ⟨hp.1, le_trans (hv'_mem j).2.1 (le_of_lt hgt),
                   le_of_lt (lt_trans hmid_g.1 (by dsimp only [mid]; linarith))⟩
                have := le_csSup ⟨v j, fun _ h => h.2.2⟩ hmem_Kin
                change gapEndL K n ≤ v' j at this; linarith
              · rw [hL_eq]; exact le_csSup ⟨mid, fun _ h => le_of_lt h.2⟩ ⟨(hv'_mem j).1, by dsimp only [mid]; linarith⟩
            · have hp := hgp.1 n hrep
              by_contra hlt; push Not at hlt
              have hmem_Kin : gapEndR K n ∈ K_in j :=
                ⟨hp.2.1, le_trans (hv'_mem j).2.1 (le_of_lt (lt_trans (by dsimp only [mid]; linarith) hmid_g.2)),
                 le_of_lt hlt⟩
              have := le_csSup ⟨v j, fun _ h => h.2.2⟩ hmem_Kin
              change gapEndR K n ≤ v' j at this
              linarith [hmid_g.2, show v' j < mid by dsimp only [mid]; linarith]
          let gR : Fin p → ℕ := fun j => if h : j ∈ SR_in then (hex_gapR j h).choose else 0
          have hgR_inj : Set.InjOn gR (SR_in : Set (Fin p)) := fun i hi j hj heq => by
            by_contra hne
            have hi' : i ∈ SR_in := hi
            have hj' : j ∈ SR_in := hj
            have hsi := (hex_gapR i hi').choose_spec
            have hsj := (hex_gapR j hj').choose_spec
            have hne_g : gR i = gR j := heq
            dsimp only [gR] at hne_g; rw [dif_pos hi', dif_pos hj'] at hne_g
            have hv'_eq : v' i = v' j := hsi.2.1.symm.trans (by rw [hne_g]; exact hsj.2.1)
            have hvi_lt : v' i < v i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).2
            have hvj_lt : v' j < v j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj').1).2
            let x := (v' i + min (v i) (v j)) / 2
            have hx1 : x ∈ Set.Ioo (u i) (v i) :=
              ⟨by dsimp only [x]; linarith [lt_min hvi_lt (hv'_eq ▸ hvj_lt), (hv'_mem i).2.1],
               by dsimp only [x]; linarith [min_le_left (v i) (v j), lt_min hvi_lt (hv'_eq ▸ hvj_lt)]⟩
            have hx2 : x ∈ Set.Ioo (u j) (v j) :=
              ⟨by dsimp only [x]; linarith [lt_min hvi_lt (hv'_eq ▸ hvj_lt), hv'_eq, (hv'_mem j).2.1],
               by dsimp only [x]; linarith [min_le_right (v i) (v j), lt_min hvi_lt (hv'_eq ▸ hvj_lt)]⟩
            exact Set.disjoint_left.mp (hdisj i j hne) hx1 hx2
          let SR_small := SR_in.filter fun j => gR j < N
          let SR_tail := SR_in.filter fun j => N ≤ gR j
          have hsplit_in : ∑ j ∈ SR_in, TINT_DEF_00055_osc F (v' j) (v j) =
              (∑ j ∈ SR_small, TINT_DEF_00055_osc F (v' j) (v j)) +
              (∑ j ∈ SR_tail, TINT_DEF_00055_osc F (v' j) (v j)) := by
            rw [← Finset.sum_filter_add_sum_filter_not SR_in (fun j => gR j < N)]
            congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp [SR_tail]
          have hSR_small_card : SR_small.card ≤ N := by
            have hinj : Set.InjOn gR (SR_small : Set (Fin p)) := hgR_inj.mono (Finset.filter_subset _ _)
            have hsub : SR_small.image gR ⊆ Finset.range N := fun n hn => by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            rw [← Finset.card_image_of_injOn hinj]
            exact le_trans (Finset.card_le_card hsub) (by simp)
          have hSR_small_le : ∑ j ∈ SR_small, TINT_DEF_00055_osc F (v' j) (v j) ≤
              (N : ℝ) * (ε / (16 * ((N : ℝ) + 2))) := by
            calc ∑ j ∈ SR_small, TINT_DEF_00055_osc F (v' j) (v j)
                ≤ ∑ _j ∈ SR_small, (ε / (16 * ((N : ℝ) + 2))) := Finset.sum_le_sum fun j hj => by
                  have hlt_σ : v j - v' j < σ := lt_of_le_of_lt
                    (by have := Finset.single_le_sum (fun i _ => sub_nonneg.mpr (le_of_lt (hI i).2.1)) (Finset.mem_univ j)
                        linarith [(hv'_mem j).2.1])
                    (lt_of_lt_of_le hlen (min_le_right _ _))
                  exact hsmall_osc (le_trans (hI j).1 (hv'_mem j).2.1) (hv'_mem j).2.2 (hI j).2.2.1 hlt_σ
              _ = (SR_small.card : ℝ) * (ε / (16 * ((N : ℝ) + 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (N : ℝ) * (ε / (16 * ((N : ℝ) + 2))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hSR_small_card) (by positivity)
          have hSR_tail_lt : ∑ j ∈ SR_tail, TINT_DEF_00055_osc F (v' j) (v j) < ε / 16 := by
            let St := SR_tail.image gR
            have hSt_rep : ∀ n ∈ St, isGapRep K c d n ∧ N ≤ n := fun n hn => by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
              have hj_in := (Finset.mem_filter.mp hj).1
              have hj_ge := (Finset.mem_filter.mp hj).2
              dsimp only [gR] at hj_ge ⊢; rw [dif_pos hj_in] at hj_ge ⊢
              exact ⟨(hex_gapR j hj_in).choose_spec.1, hj_ge⟩
            have hSt_len : ∑ n ∈ St, (gapEndR K n - gapEndL K n) < δ₀ := by
              have h1 := hN_tail St fun n hn => (hSt_rep n hn).2
              have heq : ∑ n ∈ St, (if isGapRep K c d n then gapEndR K n - gapEndL K n else 0) =
                  ∑ n ∈ St, (gapEndR K n - gapEndL K n) :=
                Finset.sum_congr rfl fun n hn => if_pos (hSt_rep n hn).1
              rw [heq] at h1; linarith [half_lt_self hδ₀]
            let eqt : Fin St.card ≃ { n : ℕ // n ∈ St } := (Fintype.equivFinOfCardEq (by simp)).symm
            have hACt := hAC0 St.card (fun t => gapEndL K (eqt t).1) (fun t => gapEndR K (eqt t).1)
              (fun t => by
                have hp := hgp.1 _ (hSt_rep _ (eqt t).2).1
                exact ⟨(hK_sub hp.1).1, hp.2.2.2.1, (hK_sub hp.2.1).2, hp.1, hp.2.1⟩)
              (fun t₁ t₂ hne => hgp.2.1 _ _ (hSt_rep _ (eqt t₁).2).1 (hSt_rep _ (eqt t₂).2).1
                (fun h => hne (eqt.injective (Subtype.ext h))))
              (by
                rw [Equiv.sum_comp eqt (fun x : { n : ℕ // n ∈ St } => gapEndR K x.1 - gapEndL K x.1),
                    Finset.sum_coe_sort St (fun n => gapEndR K n - gapEndL K n)]
                exact hSt_len)
            rw [Equiv.sum_comp eqt (fun x : { n : ℕ // n ∈ St } => TINT_DEF_00055_osc F (gapEndL K x.1) (gapEndR K x.1)),
                Finset.sum_coe_sort St (fun n => TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n))] at hACt
            have hle_t : ∑ j ∈ SR_tail, TINT_DEF_00055_osc F (v' j) (v j) ≤
                ∑ n ∈ St, TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) := by
              have hinj : Set.InjOn gR (SR_tail : Set (Fin p)) := hgR_inj.mono (Finset.filter_subset _ _)
              rw [Finset.sum_image (fun i hi j hj h => hinj hi hj h)]
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_in := (Finset.mem_filter.mp hj).1
              have hs := (hex_gapR j hj_in).choose_spec
              have hgr_eq : gR j = (hex_gapR j hj_in).choose := by dsimp only [gR]; rw [dif_pos hj_in]
              rw [hgr_eq]
              have hp := hgp.1 _ hs.1
              exact osc_mono hF (hK_sub hp.1).1 (le_of_eq hs.2.1) (hv'_mem j).2.2 hs.2.2 (hK_sub hp.2.1).2
            linarith
          linarith
        -- Reunión final: < 2(N+1)/(16(N+2)) ε + 3/16 ε < ε
        have htot : ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) ≤
            (∑ j : Fin p, TINT_DEF_00055_osc F (u j) (u' j)) +
            (∑ j : Fin p, TINT_DEF_00055_osc F (u' j) (v' j)) +
            (∑ j : Fin p, TINT_DEF_00055_osc F (v' j) (v j)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => hosc3 j
        have hfrac : 2 * (((N : ℝ) + 1) * (ε / (16 * ((N : ℝ) + 2)))) < 2 * (ε / 16) := by
          have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
          have hlt1 : ((N : ℝ) + 1) / ((N : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
          have heq : ((N : ℝ) + 1) * (ε / (16 * ((N : ℝ) + 2))) =
              (((N : ℝ) + 1) / ((N : ℝ) + 2)) * (ε / 16) := by field_simp [ne_of_gt hpos]
          rw [heq]
          nlinarith [show 0 < ε / 16 by positivity]
        linarith
    · -- K = ∅: la condición es vacua
      refine ⟨1, zero_lt_one, fun p u v hI _ _ => ?_⟩
      cases p with
      | zero => simp [hε]
      | succ m =>
        exfalso
        rcases (hI 0).2.2.2 with h | h <;> exact hKne ⟨_, h⟩
  · intro hAC1 ε hε
    obtain ⟨δ, hδ, hspec⟩ := hAC1 ε hε
    exact ⟨δ, hδ, fun p u v hI hdisj hlen =>
      hspec p u v (fun j => ⟨(hI j).1, (hI j).2.1, (hI j).2.2.1, Or.inl (hI j).2.2.2.1⟩) hdisj hlen⟩

/-! ## `TINT-LEM-00020` — Lema 14.6.3: Banach–Zarecki restringido, `ACG_*` y propiedad `(N)` de `ℋ𝒦` (`AC_omega`) -/

/-- Toda aplicación Lipschitz sobre un conjunto `S ⊆ ℝ` preserva medida exterior nula. -/
private lemma lebesgueOuter1D_image_lipschitz {S : Set ℝ} {g : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ x ∈ S, ∀ y ∈ S, |g y - g x| ≤ L * |y - x|)
    (hS0 : TINT_DEF_00022_lebesgueOuter1D S = 0) :
    TINT_DEF_00022_lebesgueOuter1D (g '' S) = 0 := by
  classical
  have hle_eps : ∀ ε : ℝ, 0 < ε → TINT_DEF_00022_lebesgueOuter1D (g '' S) ≤ ofReal ε := by
    intro ε hε
    let η : ℝ := ε / (2 * (L + 1))
    have hη : 0 < η := by positivity
    have hlt : TINT_DEF_00022_lebesgueOuter1D S < ofReal η := by
      rw [hS0, ofReal_of_nonneg (le_of_lt hη)]
      exact hη
    obtain ⟨U, hU_open, hSU, hU_lt⟩ := lebesgue1D_open_cover_of_finite hη
      (by rw [hS0]; exact finite_lt_posInf 0 le_rfl)
    rw [hS0, zero_add] at hU_lt
    -- Recubrimiento directo por cajas de la definición de medida exterior
    have hlt_outer : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' S) < ofReal η := hlt
    obtain ⟨s, ⟨cov, hcov_sub, rfl⟩, hs_lt⟩ := exists_lt_of_nnInf_lt hlt_outer
    -- Para cada k, cubrir `g '' (S ∩ box_k)` por un intervalo cerrado de longitud ≤ 2 L w_k
    let piece : ℕ → Set ℝ := fun k =>
      match cov k with
      | none => ∅
      | some box => g '' (S ∩ Set.Icc (box.lower 0) (box.upper 0))
    have hsub_u : g '' S ⊆ ⋃ k : ℕ, piece k := by
      rintro y ⟨x, hxS, rfl⟩
      have hx_em : TINT_DEF_00022_embed1D x ∈ TINT_DEF_00022_embed1D '' S := ⟨x, hxS, rfl⟩
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov_sub hx_em)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      dsimp only [piece]
      cases hck : cov k with
      | none => rw [hck] at hxk; exact False.elim hxk
      | some box =>
        rw [hck] at hxk
        exact ⟨x, ⟨hxS, ⟨le_of_lt (hxk 0).1, le_of_lt (hxk 0).2⟩⟩, rfl⟩
    have hpiece_le : ∀ k : ℕ,
        TINT_DEF_00022_lebesgueOuter1D (piece k) ≤
          ofReal (2 * L) * TINT_DEF_00022_boxVol (cov k) := by
      intro k
      dsimp only [piece]
      cases hck : cov k with
      | none => rw [TINT_DEF_00022_lebesgueOuter1D.empty]; exact zero_le _
      | some box =>
        dsimp only [TINT_DEF_00022_boxVol]
        by_cases hne : (S ∩ Set.Icc (box.lower 0) (box.upper 0)).Nonempty
        · obtain ⟨x₀, hx₀S, hx₀I⟩ := hne
          have hw_nn : 0 ≤ box.upper 0 - box.lower 0 := sub_nonneg.mpr (le_of_lt (box.lt 0))
          have hvol_eq : box.vol = box.upper 0 - box.lower 0 := by
            change (∏ i : Fin 1, (box.upper i - box.lower i)) = box.upper 0 - box.lower 0
            simp [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
          have hsub_Icc : g '' (S ∩ Set.Icc (box.lower 0) (box.upper 0)) ⊆
              Set.Icc (g x₀ - L * (box.upper 0 - box.lower 0))
                      (g x₀ + L * (box.upper 0 - box.lower 0)) := by
            rintro _ ⟨x, ⟨hxS, hxI⟩, rfl⟩
            have hdx : |x - x₀| ≤ box.upper 0 - box.lower 0 := by
              rw [abs_le]; exact ⟨by linarith [hxI.1, hx₀I.2], by linarith [hxI.2, hx₀I.1]⟩
            have hgx := le_trans (hLip x₀ hx₀S x hxS) (mul_le_mul_of_nonneg_left hdx hL)
            rw [abs_le] at hgx
            exact ⟨by linarith, by linarith⟩
          have hIcc_le : g x₀ - L * (box.upper 0 - box.lower 0) ≤
              g x₀ + L * (box.upper 0 - box.lower 0) := by nlinarith
          have hvol_Icc := (lebesgue1D_Icc_mem_and_vol hIcc_le).2
          calc TINT_DEF_00022_lebesgueOuter1D (g '' (S ∩ Set.Icc (box.lower 0) (box.upper 0)))
              ≤ TINT_DEF_00022_lebesgueOuter1D
                  (Set.Icc (g x₀ - L * (box.upper 0 - box.lower 0))
                           (g x₀ + L * (box.upper 0 - box.lower 0))) :=
                TINT_DEF_00022_lebesgueOuter1D.mono hsub_Icc
            _ = ofReal ((g x₀ + L * (box.upper 0 - box.lower 0)) -
                        (g x₀ - L * (box.upper 0 - box.lower 0))) := hvol_Icc
            _ = ofReal (2 * L) * TINT_DEF_00022_boxVol (some box) := by
                dsimp only [TINT_DEF_00022_boxVol]
                rw [ofReal_of_nonneg (by positivity : 0 ≤ 2 * L),
                    ofReal_of_nonneg (by nlinarith : 0 ≤ (g x₀ + L * (box.upper 0 - box.lower 0)) -
                      (g x₀ - L * (box.upper 0 - box.lower 0)))]
                exact ext_finite (by rw [hvol_eq]; ring)
        · have hem : S ∩ Set.Icc (box.lower 0) (box.upper 0) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          rw [hem, Set.image_empty, TINT_DEF_00022_lebesgueOuter1D.empty]
          exact zero_le _
    have hser_le : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_lebesgueOuter1D (piece k)) ≤
        ofReal (2 * L) * TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (cov k)) := by
      refine nnSup_le ?_
      rintro _ ⟨N, rfl⟩
      unfold TINT_DEF_00016_partialSum
      calc ∑ k ∈ Finset.range (N + 1), TINT_DEF_00022_lebesgueOuter1D (piece k)
          ≤ ∑ k ∈ Finset.range (N + 1),
              (ofReal (2 * L) * TINT_DEF_00022_boxVol (cov k)) :=
            TINT_DEF_00015_NNExtReal.sum_le_sum _ fun k _ => hpiece_le k
        _ = ofReal (2 * L) * ∑ k ∈ Finset.range (N + 1),
              TINT_DEF_00022_boxVol (cov k) := (Finset.mul_sum _ _ _).symm
        _ ≤ ofReal (2 * L) * TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (cov k)) :=
            mul_le_mul' le_rfl (le_nnSup ⟨N, rfl⟩)
    calc TINT_DEF_00022_lebesgueOuter1D (g '' S)
        ≤ TINT_DEF_00022_lebesgueOuter1D (⋃ k : ℕ, piece k) :=
          TINT_DEF_00022_lebesgueOuter1D.mono hsub_u
      _ ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_lebesgueOuter1D (piece k)) :=
          TINT_DEF_00022_lebesgueOuter1D.iUnion_le piece
      _ ≤ ofReal (2 * L) * TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (cov k)) := hser_le
      _ ≤ ofReal (2 * L) * ofReal η := mul_le_mul' le_rfl (le_of_lt hs_lt)
      _ ≤ ofReal ε := by
          rw [ofReal_of_nonneg (by positivity : 0 ≤ 2 * L),
              ofReal_of_nonneg (le_of_lt hη), ofReal_of_nonneg (le_of_lt hε)]
          change 2 * L * η ≤ ε
          dsimp only [η]
          have hden : (0 : ℝ) < 2 * (L + 1) := by positivity
          calc 2 * L * (ε / (2 * (L + 1)))
              ≤ 2 * (L + 1) * (ε / (2 * (L + 1))) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = ε := by field_simp [ne_of_gt hden]
  refine le_antisymm ?_ (zero_le _)
  cases hv : TINT_DEF_00022_lebesgueOuter1D (g '' S) with
  | posInf =>
    have h1 := hle_eps 1 zero_lt_one; rw [hv, ofReal_of_nonneg zero_le_one] at h1; exact (nomatch h1)
  | finite r hr =>
    change r ≤ 0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hle_eps ε hε; rw [hv, ofReal_of_nonneg (le_of_lt hε)] at h1
    change r ≤ ε at h1; linarith

/-- Subaditividad numerable de `lebesgueOuter1D` para conjuntos nulos. -/
private lemma lebesgueOuter1D_iUnion_zero_gu {E : ℕ → Set ℝ}
    (hE : ∀ n, TINT_DEF_00022_lebesgueOuter1D (E n) = 0) :
    TINT_DEF_00022_lebesgueOuter1D (⋃ n, E n) = 0 := by
  refine le_antisymm ?_ (zero_le _)
  calc TINT_DEF_00022_lebesgueOuter1D (⋃ n, E n)
      ≤ TINT_DEF_00016_extSeries (fun n => TINT_DEF_00022_lebesgueOuter1D (E n)) :=
        TINT_DEF_00022_lebesgueOuter1D.iUnion_le E
    _ = TINT_DEF_00016_extSeries (fun _ => 0) := by simp [hE]
    _ = 0 := TINT_DEF_00016_extSeries_zero

open Classical in
/-- Interpolación lineal `F̃` de `F` sobre los huecos contiguos de `(c, d) \ K`. -/
private def interpK (K : Set ℝ) (c d : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo c d \ K then
    F (gapL K x) + (F (gapR K x) - F (gapL K x)) / (gapR K x - gapL K x) * (x - gapL K x)
  else F x

private lemma interpK_eq_on_K {K : Set ℝ} {c d : ℝ} {F : ℝ → ℝ} {x : ℝ} (hx : x ∈ K) :
    interpK K c d F x = F x := by
  unfold interpK; rw [if_neg (fun h => h.2 hx)]

private lemma interpK_on_gap {K : Set ℝ} {c d α β : ℝ} {F : ℝ → ℝ}
    (_hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K)
    (hαK : α ∈ K) (hβK : β ∈ K) (hαβ : α < β) (hsub : Set.Ioo α β ⊆ Set.Ioo c d \ K)
    {x : ℝ} (hx : x ∈ Set.Icc α β) :
    interpK K c d F x = F α + (F β - F α) / (β - α) * (x - α) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hαx
  · rw [interpK_eq_on_K hαK]; simp
  · rcases eq_or_lt_of_le hx.2 with rfl | hxβ
    · rw [interpK_eq_on_K hβK]; field_simp [ne_of_gt (sub_pos.mpr hαβ)]; ring
    · have hxo : x ∈ Set.Ioo c d \ K := hsub ⟨hαx, hxβ⟩
      unfold interpK; rw [if_pos hxo]
      have hL : gapL K x = α := by
        apply le_antisymm
        · refine csSup_le ⟨c, hc, hxo.1.1⟩ fun z hz => ?_
          by_contra hgt; push Not at hgt
          exact (hsub ⟨hgt, lt_trans hz.2 hxβ⟩).2 hz.1
        · exact le_csSup ⟨x, fun _ hz => le_of_lt hz.2⟩ ⟨hαK, hαx⟩
      have hR : gapR K x = β := by
        apply le_antisymm
        · exact csInf_le ⟨x, fun _ hz => le_of_lt hz.2⟩ ⟨hβK, hxβ⟩
        · refine le_csInf ⟨d, hd, hxo.1.2⟩ fun z hz => ?_
          by_contra hlt; push Not at hlt
          exact (hsub ⟨lt_trans hαx hz.2, hlt⟩).2 hz.1
      rw [hL, hR]

private lemma interpK_continuousOn {a b c d : ℝ} {K : Set ℝ} {F : ℝ → ℝ}
    (hK_sub : K ⊆ Set.Icc a b) (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K)
    (hF : ContinuousOn F (Set.Icc a b)) :
    ContinuousOn (interpK K c d F) (Set.Icc c d) := by
  have hcd_sub : Set.Icc c d ⊆ Set.Icc a b := fun t ht =>
    ⟨le_trans (hK_sub hc).1 ht.1, le_trans ht.2 (hK_sub hd).2⟩
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  by_cases hxK : x₀ ∈ K
  · obtain ⟨σ₁, hσ₁, hFc⟩ := Metric.continuousWithinAt_iff.mp (hF x₀ (hK_sub hxK)) ε hε
    -- Control del lado derecho: si x₀ es extremo izquierdo de algún hueco, o no lo es
    have hright : ∃ δR > 0, ∀ x ∈ Set.Icc c d, x₀ ≤ x → x < x₀ + δR →
        |interpK K c d F x - F x₀| < ε := by
      by_cases hgap : ∃ x₁ ∈ Set.Ioo c d \ K, gapL K x₁ = x₀
      · obtain ⟨x₁, hx₁, hL₁⟩ := hgap
        have hp₁ := gap_basic_props hK_closed hc hd hx₁
        set β := gapR K x₁
        have hltβ : x₀ < β := hL₁ ▸ lt_trans hp₁.2.2.2.1 hp₁.2.2.2.2.1
        let slope := |F β - F x₀| / (β - x₀)
        let δR := min (β - x₀) (ε / (slope + 1))
        refine ⟨δR, lt_min (sub_pos.mpr hltβ) (by positivity), fun x _ hx1 hx2 => ?_⟩
        have hxI : x ∈ Set.Icc x₀ β := ⟨hx1, le_of_lt (lt_of_lt_of_le hx2 (by linarith [min_le_left (β - x₀) (ε / (slope + 1))]))⟩
        rw [interpK_on_gap hK_closed hc hd hxK hp₁.2.1 hltβ (hL₁ ▸ hp₁.2.2.2.2.2.2) hxI]
        rw [add_sub_cancel_left, abs_mul, abs_div, abs_of_pos (sub_pos.mpr hltβ),
            abs_of_nonneg (sub_nonneg.mpr hx1)]
        have hlt_s : x - x₀ < ε / (slope + 1) := by linarith [min_le_right (β - x₀) (ε / (slope + 1))]
        calc slope * (x - x₀)
            ≤ slope * (ε / (slope + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hlt_s) (by positivity)
          _ < (slope + 1) * (ε / (slope + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε := by field_simp [show slope + 1 ≠ 0 by positivity]
      · -- x₀ no es extremo izquierdo de ningún hueco: si existe un hueco con x₀ < α < x₀ + σ₁ ≤ β,
        -- recortar δR ≤ α - x₀; si no, todo hueco encontrado en (x₀, x₀ + σ₁) queda dentro de (x₀, x₀ + σ₁)
        by_cases hcross : ∃ x₁ ∈ Set.Ioo c d \ K, x₀ < gapL K x₁ ∧ gapL K x₁ < x₀ + σ₁ ∧ x₀ + σ₁ ≤ gapR K x₁
        · obtain ⟨x₁, hx₁, hLgt, _, hRge⟩ := hcross
          refine ⟨gapL K x₁ - x₀, sub_pos.mpr hLgt, fun x hxI hx1 hx2 => ?_⟩
          by_cases hxinK : x ∈ K
          · rw [interpK_eq_on_K hxinK]
            have hltσ : x - x₀ < σ₁ := by linarith
            have hd1 : dist x x₀ < σ₁ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx1)]; exact hltσ
            have := hFc (hcd_sub hxI) hd1; rwa [Real.dist_eq] at this
          · rcases eq_or_lt_of_le hx1 with rfl | hlt_x
            · exact (hxinK hxK).elim
            · rcases eq_or_lt_of_le hxI.2 with rfl | hxd
              · exact (hxinK hd).elim
              · have hxo : x ∈ Set.Ioo c d \ K := ⟨⟨lt_of_le_of_lt hx₀.1 hlt_x, hxd⟩, hxinK⟩
                have hp := gap_basic_props hK_closed hc hd hxo
                have hα_ge : x₀ < gapL K x := by
                  have hge : x₀ ≤ gapL K x := le_csSup ⟨x, fun _ h => le_of_lt h.2⟩ ⟨hxK, hlt_x⟩
                  exact lt_of_le_of_ne hge (fun heq => hgap ⟨x, hxo, heq.symm⟩)
                have hβ_le : gapR K x ≤ gapL K x₁ := by
                  have h1 := gap_basic_props hK_closed hc hd hx₁
                  exact csInf_le ⟨x, fun _ h => le_of_lt h.2⟩ ⟨h1.1, by linarith⟩
                have hβ_lt : gapR K x < x₀ + σ₁ := lt_of_le_of_lt hβ_le (by linarith)
                have hFα : |F (gapL K x) - F x₀| < ε := by
                  have h := hFc (hK_sub hp.1) (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hα_ge)]; linarith [hp.2.2.2.1])
                  rwa [Real.dist_eq] at h
                have hFβ : |F (gapR K x) - F x₀| < ε := by
                  have h := hFc (hK_sub hp.2.1) (by rw [Real.dist_eq, abs_of_pos (by linarith [hp.2.2.2.1, hp.2.2.2.2.1])]; linarith)
                  rwa [Real.dist_eq] at h
                -- Convex combination between F(α) and F(β)
                let t := (x - gapL K x) / (gapR K x - gapL K x)
                have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (le_of_lt hp.2.2.2.1))
                  (sub_nonneg.mpr (le_of_lt (lt_trans hp.2.2.2.1 hp.2.2.2.2.1)))
                have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr (lt_trans hp.2.2.2.1 hp.2.2.2.2.1))).mpr
                  (by linarith [hp.2.2.2.2.1])
                have hrew : interpK K c d F x - F x₀ =
                    (1 - t) * (F (gapL K x) - F x₀) + t * (F (gapR K x) - F x₀) := by
                  unfold interpK; rw [if_pos hxo]; dsimp only [t]
                  have hne : gapR K x - gapL K x ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans hp.2.2.2.1 hp.2.2.2.2.1))
                  field_simp [hne]; ring
                rw [hrew]
                calc |(1 - t) * (F (gapL K x) - F x₀) + t * (F (gapR K x) - F x₀)|
                    ≤ |(1 - t) * (F (gapL K x) - F x₀)| + |t * (F (gapR K x) - F x₀)| := abs_add_le _ _
                  _ = (1 - t) * |F (gapL K x) - F x₀| + t * |F (gapR K x) - F x₀| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
                  _ < (1 - t) * ε + t * ε := by
                      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
                      · rw [← ht0']; linarith
                      · rcases eq_or_lt_of_le ht1 with ht1' | ht1'
                        · rw [ht1']; linarith
                        · linarith [mul_lt_mul_of_pos_left hFα (show 0 < 1 - t by linarith),
                                    mul_lt_mul_of_pos_left hFβ ht0']
                  _ = ε := by ring
        · refine ⟨σ₁, hσ₁, fun x hxI hx1 hx2 => ?_⟩
          by_cases hxinK : x ∈ K
          · rw [interpK_eq_on_K hxinK]
            have hd1 : dist x x₀ < σ₁ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx1)]; linarith
            have := hFc (hcd_sub hxI) hd1; rwa [Real.dist_eq] at this
          · rcases eq_or_lt_of_le hx1 with rfl | hlt_x
            · exact (hxinK hxK).elim
            · rcases eq_or_lt_of_le hxI.2 with rfl | hxd
              · exact (hxinK hd).elim
              · have hxo : x ∈ Set.Ioo c d \ K := ⟨⟨lt_of_le_of_lt hx₀.1 hlt_x, hxd⟩, hxinK⟩
                have hp := gap_basic_props hK_closed hc hd hxo
                have hα_ge : x₀ < gapL K x := by
                  have hge : x₀ ≤ gapL K x := le_csSup ⟨x, fun _ h => le_of_lt h.2⟩ ⟨hxK, hlt_x⟩
                  exact lt_of_le_of_ne hge (fun heq => hgap ⟨x, hxo, heq.symm⟩)
                have hβ_lt : gapR K x < x₀ + σ₁ := by
                  by_contra hge; push Not at hge
                  exact hcross ⟨x, hxo, hα_ge, lt_trans hp.2.2.2.1 hx2, hge⟩
                have hFα : |F (gapL K x) - F x₀| < ε := by
                  have h := hFc (hK_sub hp.1) (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hα_ge)]; linarith [hp.2.2.2.1])
                  rwa [Real.dist_eq] at h
                have hFβ : |F (gapR K x) - F x₀| < ε := by
                  have h := hFc (hK_sub hp.2.1) (by rw [Real.dist_eq, abs_of_pos (by linarith [hp.2.2.2.1, hp.2.2.2.2.1])]; linarith)
                  rwa [Real.dist_eq] at h
                let t := (x - gapL K x) / (gapR K x - gapL K x)
                have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (le_of_lt hp.2.2.2.1))
                  (sub_nonneg.mpr (le_of_lt (lt_trans hp.2.2.2.1 hp.2.2.2.2.1)))
                have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr (lt_trans hp.2.2.2.1 hp.2.2.2.2.1))).mpr
                  (by linarith [hp.2.2.2.2.1])
                have hrew : interpK K c d F x - F x₀ =
                    (1 - t) * (F (gapL K x) - F x₀) + t * (F (gapR K x) - F x₀) := by
                  unfold interpK; rw [if_pos hxo]; dsimp only [t]
                  have hne : gapR K x - gapL K x ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans hp.2.2.2.1 hp.2.2.2.2.1))
                  field_simp [hne]; ring
                rw [hrew]
                calc |(1 - t) * (F (gapL K x) - F x₀) + t * (F (gapR K x) - F x₀)|
                    ≤ |(1 - t) * (F (gapL K x) - F x₀)| + |t * (F (gapR K x) - F x₀)| := abs_add_le _ _
                  _ = (1 - t) * |F (gapL K x) - F x₀| + t * |F (gapR K x) - F x₀| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
                  _ < (1 - t) * ε + t * ε := by
                      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
                      · rw [← ht0']; linarith
                      · rcases eq_or_lt_of_le ht1 with ht1' | ht1'
                        · rw [ht1']; linarith
                        · linarith [mul_lt_mul_of_pos_left hFα (show 0 < 1 - t by linarith),
                                    mul_lt_mul_of_pos_left hFβ ht0']
                  _ = ε := by ring
    -- Control del lado izquierdo (simétrico)
    have hleft : ∃ δL > 0, ∀ x ∈ Set.Icc c d, x ≤ x₀ → x₀ - δL < x →
        |interpK K c d F x - F x₀| < ε := by
      by_cases hgap : ∃ x₁ ∈ Set.Ioo c d \ K, gapR K x₁ = x₀
      · obtain ⟨x₁, hx₁, hR₁⟩ := hgap
        have hp₁ := gap_basic_props hK_closed hc hd hx₁
        set α := gapL K x₁
        have hltα : α < x₀ := hR₁ ▸ lt_trans hp₁.2.2.2.1 hp₁.2.2.2.2.1
        let slope := |F x₀ - F α| / (x₀ - α)
        let δL := min (x₀ - α) (ε / (slope + 1))
        refine ⟨δL, lt_min (sub_pos.mpr hltα) (by positivity), fun x _ hx1 hx2 => ?_⟩
        have hxI : x ∈ Set.Icc α x₀ := ⟨le_of_lt (by linarith [min_le_left (x₀ - α) (ε / (slope + 1))]), hx1⟩
        rw [interpK_on_gap hK_closed hc hd hp₁.1 hxK hltα (hR₁ ▸ hp₁.2.2.2.2.2.2) hxI]
        have hrew : F α + (F x₀ - F α) / (x₀ - α) * (x - α) - F x₀ =
            -((F x₀ - F α) / (x₀ - α) * (x₀ - x)) := by
          field_simp [ne_of_gt (sub_pos.mpr hltα)]; ring
        rw [hrew, abs_neg, abs_mul, abs_div, abs_of_pos (sub_pos.mpr hltα),
            abs_of_nonneg (sub_nonneg.mpr hx1)]
        have hlt_s : x₀ - x < ε / (slope + 1) := by linarith [min_le_right (x₀ - α) (ε / (slope + 1))]
        calc slope * (x₀ - x)
            ≤ slope * (ε / (slope + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hlt_s) (by positivity)
          _ < (slope + 1) * (ε / (slope + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε := by field_simp [show slope + 1 ≠ 0 by positivity]
      · by_cases hcross : ∃ x₁ ∈ Set.Ioo c d \ K, gapL K x₁ ≤ x₀ - σ₁ ∧ x₀ - σ₁ < gapR K x₁ ∧ gapR K x₁ < x₀
        · obtain ⟨x₁, hx₁, _, _, hRlt⟩ := hcross
          refine ⟨x₀ - gapR K x₁, sub_pos.mpr hRlt, fun x hxI hx1 hx2 => ?_⟩
          by_cases hxinK : x ∈ K
          · rw [interpK_eq_on_K hxinK]
            have hd1 : dist x x₀ < σ₁ := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx1)]; linarith
            have := hFc (hcd_sub hxI) hd1; rwa [Real.dist_eq] at this
          · rcases eq_or_lt_of_le hx1 with rfl | hlt_x
            · exact (hxinK hxK).elim
            · rcases eq_or_lt_of_le hxI.1 with rfl | hcx
              · exact (hxinK hc).elim
              · have hxo : x ∈ Set.Ioo c d \ K := ⟨⟨hcx, lt_of_lt_of_le hlt_x hx₀.2⟩, hxinK⟩
                have hp := gap_basic_props hK_closed hc hd hxo
                have hβ_lt : gapR K x < x₀ := by
                  have hle : gapR K x ≤ x₀ := csInf_le ⟨x, fun _ h => le_of_lt h.2⟩ ⟨hxK, hlt_x⟩
                  exact lt_of_le_of_ne hle (fun heq => hgap ⟨x, hxo, heq⟩)
                have hα_ge : gapR K x₁ ≤ gapL K x := by
                  have h1 := gap_basic_props hK_closed hc hd hx₁
                  exact le_csSup ⟨x, fun _ h => le_of_lt h.2⟩ ⟨h1.2.1, by linarith⟩
                have hα_gt : x₀ - σ₁ < gapL K x := lt_of_lt_of_le (by linarith) hα_ge
                have hFα : |F (gapL K x) - F x₀| < ε := by
                  have h := hFc (hK_sub hp.1) (by rw [Real.dist_eq, abs_of_neg (by linarith [hp.2.2.2.1, hp.2.2.2.2.1])]; linarith)
                  rwa [Real.dist_eq] at h
                have hFβ : |F (gapR K x) - F x₀| < ε := by
                  have h := hFc (hK_sub hp.2.1) (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ_lt)]; linarith [hp.2.2.2.2.1])
                  rwa [Real.dist_eq] at h
                let t := (x - gapL K x) / (gapR K x - gapL K x)
                have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (le_of_lt hp.2.2.2.1))
                  (sub_nonneg.mpr (le_of_lt (lt_trans hp.2.2.2.1 hp.2.2.2.2.1)))
                have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr (lt_trans hp.2.2.2.1 hp.2.2.2.2.1))).mpr
                  (by linarith [hp.2.2.2.2.1])
                have hrew : interpK K c d F x - F x₀ =
                    (1 - t) * (F (gapL K x) - F x₀) + t * (F (gapR K x) - F x₀) := by
                  unfold interpK; rw [if_pos hxo]; dsimp only [t]
                  have hne : gapR K x - gapL K x ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans hp.2.2.2.1 hp.2.2.2.2.1))
                  field_simp [hne]; ring
                rw [hrew]
                calc |(1 - t) * (F (gapL K x) - F x₀) + t * (F (gapR K x) - F x₀)|
                    ≤ |(1 - t) * (F (gapL K x) - F x₀)| + |t * (F (gapR K x) - F x₀)| := abs_add_le _ _
                  _ = (1 - t) * |F (gapL K x) - F x₀| + t * |F (gapR K x) - F x₀| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
                  _ < (1 - t) * ε + t * ε := by
                      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
                      · rw [← ht0']; linarith
                      · rcases eq_or_lt_of_le ht1 with ht1' | ht1'
                        · rw [ht1']; linarith
                        · linarith [mul_lt_mul_of_pos_left hFα (show 0 < 1 - t by linarith),
                                    mul_lt_mul_of_pos_left hFβ ht0']
                  _ = ε := by ring
        · refine ⟨σ₁, hσ₁, fun x hxI hx1 hx2 => ?_⟩
          by_cases hxinK : x ∈ K
          · rw [interpK_eq_on_K hxinK]
            have hd1 : dist x x₀ < σ₁ := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx1)]; linarith
            have := hFc (hcd_sub hxI) hd1; rwa [Real.dist_eq] at this
          · rcases eq_or_lt_of_le hx1 with rfl | hlt_x
            · exact (hxinK hxK).elim
            · rcases eq_or_lt_of_le hxI.1 with rfl | hcx
              · exact (hxinK hc).elim
              · have hxo : x ∈ Set.Ioo c d \ K := ⟨⟨hcx, lt_of_lt_of_le hlt_x hx₀.2⟩, hxinK⟩
                have hp := gap_basic_props hK_closed hc hd hxo
                have hβ_lt : gapR K x < x₀ := by
                  have hle : gapR K x ≤ x₀ := csInf_le ⟨x, fun _ h => le_of_lt h.2⟩ ⟨hxK, hlt_x⟩
                  exact lt_of_le_of_ne hle (fun heq => hgap ⟨x, hxo, heq⟩)
                have hα_gt : x₀ - σ₁ < gapL K x := by
                  by_contra hle; push Not at hle
                  exact hcross ⟨x, hxo, hle, lt_trans hx2 hp.2.2.2.2.1, hβ_lt⟩
                have hFα : |F (gapL K x) - F x₀| < ε := by
                  have h := hFc (hK_sub hp.1) (by rw [Real.dist_eq, abs_of_neg (by linarith [hp.2.2.2.1, hp.2.2.2.2.1])]; linarith)
                  rwa [Real.dist_eq] at h
                have hFβ : |F (gapR K x) - F x₀| < ε := by
                  have h := hFc (hK_sub hp.2.1) (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ_lt)]; linarith [hp.2.2.2.2.1])
                  rwa [Real.dist_eq] at h
                let t := (x - gapL K x) / (gapR K x - gapL K x)
                have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (le_of_lt hp.2.2.2.1))
                  (sub_nonneg.mpr (le_of_lt (lt_trans hp.2.2.2.1 hp.2.2.2.2.1)))
                have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr (lt_trans hp.2.2.2.1 hp.2.2.2.2.1))).mpr
                  (by linarith [hp.2.2.2.2.1])
                have hrew : interpK K c d F x - F x₀ =
                    (1 - t) * (F (gapL K x) - F x₀) + t * (F (gapR K x) - F x₀) := by
                  unfold interpK; rw [if_pos hxo]; dsimp only [t]
                  have hne : gapR K x - gapL K x ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans hp.2.2.2.1 hp.2.2.2.2.1))
                  field_simp [hne]; ring
                rw [hrew]
                calc |(1 - t) * (F (gapL K x) - F x₀) + t * (F (gapR K x) - F x₀)|
                    ≤ |(1 - t) * (F (gapL K x) - F x₀)| + |t * (F (gapR K x) - F x₀)| := abs_add_le _ _
                  _ = (1 - t) * |F (gapL K x) - F x₀| + t * |F (gapR K x) - F x₀| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
                  _ < (1 - t) * ε + t * ε := by
                      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
                      · rw [← ht0']; linarith
                      · rcases eq_or_lt_of_le ht1 with ht1' | ht1'
                        · rw [ht1']; linarith
                        · linarith [mul_lt_mul_of_pos_left hFα (show 0 < 1 - t by linarith),
                                    mul_lt_mul_of_pos_left hFβ ht0']
                  _ = ε := by ring
    obtain ⟨δR, hδR, hR⟩ := hright
    obtain ⟨δL, hδL, hL⟩ := hleft
    refine ⟨min δL δR, lt_min hδL hδR, fun x hx hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rw [interpK_eq_on_K hxK]
    rcases le_total x₀ x with hle | hge
    · exact hR x hx hle (by linarith [(abs_lt.mp hdist).2, min_le_right δL δR])
    · exact hL x hx hge (by linarith [(abs_lt.mp hdist).1, min_le_left δL δR])
  · -- x₀ ∈ (c, d) \ K: afín en el hueco abierto (α, β)
    have hx₀_o : x₀ ∈ Set.Ioo c d \ K := by
      refine ⟨⟨lt_of_le_of_ne hx₀.1 (fun h => hxK (h ▸ hc)),
               lt_of_le_of_ne hx₀.2 (fun h => hxK (h ▸ hd))⟩, hxK⟩
    have hp := gap_basic_props hK_closed hc hd hx₀_o
    set α := gapL K x₀; set β := gapR K x₀
    have hαβ : α < β := lt_trans hp.2.2.2.1 hp.2.2.2.2.1
    let slope := |F β - F α| / (β - α)
    let δ := min (min (x₀ - α) (β - x₀)) (ε / (slope + 1))
    refine ⟨δ, lt_min (lt_min (sub_pos.mpr hp.2.2.2.1) (sub_pos.mpr hp.2.2.2.2.1)) (by positivity), fun x _ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hxI : x ∈ Set.Icc α β :=
      ⟨by linarith [(abs_lt.mp hdist).1, min_le_left (x₀ - α) (β - x₀), min_le_left (min (x₀ - α) (β - x₀)) (ε / (slope + 1))],
       by linarith [(abs_lt.mp hdist).2, min_le_right (x₀ - α) (β - x₀), min_le_left (min (x₀ - α) (β - x₀)) (ε / (slope + 1))]⟩
    have hx₀I : x₀ ∈ Set.Icc α β := ⟨le_of_lt hp.2.2.2.1, le_of_lt hp.2.2.2.2.1⟩
    rw [interpK_on_gap hK_closed hc hd hp.1 hp.2.1 hαβ hp.2.2.2.2.2.2 hxI,
        interpK_on_gap hK_closed hc hd hp.1 hp.2.1 hαβ hp.2.2.2.2.2.2 hx₀I]
    have hrew : F α + (F β - F α) / (β - α) * (x - α) - (F α + (F β - F α) / (β - α) * (x₀ - α)) =
        (F β - F α) / (β - α) * (x - x₀) := by ring
    rw [hrew, abs_mul, abs_div, abs_of_pos (sub_pos.mpr hαβ)]
    have hlt_s : |x - x₀| < ε / (slope + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    calc slope * |x - x₀|
        ≤ slope * (ε / (slope + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hlt_s) (by positivity)
      _ < (slope + 1) * (ε / (slope + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := by field_simp [show slope + 1 ≠ 0 by positivity]

/-- Para toda familia finita no solapada en `[c, d]`, la variación de `interpK` queda controlada
por la variación de `F` en `K` más la suma de las variaciones en huecos. -/
private lemma interpK_isBV {a b c d : ℝ} (hcd : c < d) {K : Set ℝ} {F : ℝ → ℝ}
    (hK_sub : K ⊆ Set.Icc a b) (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K)
    (hF : ContinuousOn F (Set.Icc a b)) (hVB : TINT_DEF_00055_VBStar a b K F) :
    TINT_DEF_00011_IsBV hcd (interpK K c d F) := by
  classical
  obtain ⟨M, hM0, hM⟩ := hVB
  refine ⟨M, ?_⟩
  rintro _ ⟨P, rfl⟩
  -- Construir una colección de intervalos no solapados con extremos en K que cubra la variación de P:
  -- refinamos P insertando para cada nodo en un hueco los dos extremos del hueco (o más simple:
  -- sustituimos P por P' añadiendo los extremos en K de los huecos tocados por los nodos de P).
  let extNodes : Finset ℝ := P.nodes.filter (fun x => x ∈ K) ∪
    (P.nodes.filter (fun x => x ∈ Set.Ioo c d \ K)).image (gapL K) ∪
    (P.nodes.filter (fun x => x ∈ Set.Ioo c d \ K)).image (gapR K)
  have hP'_sub : ∀ x ∈ extNodes, x ∈ Set.Icc c d ∧ x ∈ K := by
    intro x hx
    simp only [extNodes, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hx
    rcases hx with (⟨hxP, hxK⟩ | ⟨y, ⟨_, hy⟩, rfl⟩) | ⟨y, ⟨_, hy⟩, rfl⟩
    · exact ⟨P.subset_Icc x hxP, hxK⟩
    · have hp := gap_basic_props hK_closed hc hd hy
      exact ⟨⟨hp.2.2.1, le_trans (le_of_lt (lt_trans hp.2.2.2.1 hp.2.2.2.2.1)) hp.2.2.2.2.2.1⟩, hp.1⟩
    · have hp := gap_basic_props hK_closed hc hd hy
      exact ⟨⟨le_trans hp.2.2.1 (le_of_lt (lt_trans hp.2.2.2.1 hp.2.2.2.2.1)), hp.2.2.2.2.2.1⟩, hp.2.1⟩
  let Q : TINT_DEF_00003_Partition c d hcd :=
    { nodes := P.nodes ∪ extNodes
      left_mem := Finset.mem_union_left _ P.left_mem
      right_mem := Finset.mem_union_left _ P.right_mem
      subset_Icc := fun x hx => by
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact P.subset_Icc x h1
        · exact (hP'_sub x h2).1 }
  have hRef : P.Refines Q := Finset.subset_union_left
  -- Partición K-reducida R con nodos = extNodes (contiene c y d, y todos en K)
  let R : TINT_DEF_00003_Partition c d hcd :=
    { nodes := extNodes
      left_mem := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨P.left_mem, hc⟩))
      right_mem := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨P.right_mem, hd⟩))
      subset_Icc := fun x hx => (hP'_sub x hx).1 }
  have hRefRQ : R.Refines Q := Finset.subset_union_right
  -- En cada subintervalo [R.leftPt k, R.rightPt k] de R:
  -- Si contiene nodos interiores de Q, todos esos nodos están en (c, d) \ K, luego están en un ÚNICO hueco,
  -- y interpK es monótona (afín) en ese subintervalo! Por tanto la suma de |Δ interpK| sobre los
  -- subintervalos de Q en la fibra de k es IGUAL a |interpK (R.rightPt k) - interpK (R.leftPt k)|!
  have hfiber_eq : ∀ k : Fin R.n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => TINT_LEM_00003_coverIdx hRefRQ j = k),
        |interpK K c d F (Q.rightPt j) - interpK K c d F (Q.leftPt j)| ≤
      TINT_DEF_00055_osc F (R.leftPt k) (R.rightPt k) := by
    intro k
    let Fk := Finset.univ.filter (fun j : Fin Q.n => TINT_LEM_00003_coverIdx hRefRQ j = k)
    have hRL_K : R.leftPt k ∈ K := (hP'_sub _ (R.pts_mem k.castSucc)).2
    have hRR_K : R.rightPt k ∈ K := (hP'_sub _ (R.pts_mem k.succ)).2
    have hRL_I : R.leftPt k ∈ Set.Icc a b := hK_sub hRL_K
    have hRR_I : R.rightPt k ∈ Set.Icc a b := hK_sub hRR_K
    -- Si Fk tiene 1 solo elemento (ningún nodo de Q estrictamente entre R.leftPt k y R.rightPt k):
    by_cases hall_in_gap : Set.Ioo (R.leftPt k) (R.rightPt k) ⊆ Set.Ioo c d \ K
    · -- interpK es afín en [R.leftPt k, R.rightPt k], así que |interpK v - interpK u| = |slope| * (v - u)
      have hlin_j : ∀ j ∈ Fk,
          |interpK K c d F (Q.rightPt j) - interpK K c d F (Q.leftPt j)| =
            (|F (R.rightPt k) - F (R.leftPt k)| / (R.rightPt k - R.leftPt k)) * Q.width j := by
        intro j hj
        have hcov : TINT_LEM_00003_coverIdx hRefRQ j = k := (Finset.mem_filter.mp hj).2
        have hsp := TINT_LEM_00003_coverIdx_spec hRefRQ j
        rw [hcov] at hsp
        have hL_I : Q.leftPt j ∈ Set.Icc (R.leftPt k) (R.rightPt k) :=
          ⟨hsp.1, le_trans (le_of_lt (Q.leftPt_lt_rightPt j)) hsp.2⟩
        have hR_I : Q.rightPt j ∈ Set.Icc (R.leftPt k) (R.rightPt k) :=
          ⟨le_trans hsp.1 (le_of_lt (Q.leftPt_lt_rightPt j)), hsp.2⟩
        rw [interpK_on_gap hK_closed hc hd hRL_K hRR_K (R.leftPt_lt_rightPt k) hall_in_gap hR_I,
            interpK_on_gap hK_closed hc hd hRL_K hRR_K (R.leftPt_lt_rightPt k) hall_in_gap hL_I]
        have hrew : F (R.leftPt k) + (F (R.rightPt k) - F (R.leftPt k)) / (R.rightPt k - R.leftPt k) *
              (Q.rightPt j - R.leftPt k) -
            (F (R.leftPt k) + (F (R.rightPt k) - F (R.leftPt k)) / (R.rightPt k - R.leftPt k) *
              (Q.leftPt j - R.leftPt k)) =
            (F (R.rightPt k) - F (R.leftPt k)) / (R.rightPt k - R.leftPt k) * Q.width j := by
          unfold TINT_DEF_00003_Partition.width; ring
        rw [hrew, abs_mul, abs_div, abs_of_pos (sub_pos.mpr (R.leftPt_lt_rightPt k)),
            abs_of_pos (Q.width_pos j)]
      have hsum_w : ∑ j ∈ Fk, Q.width j = R.rightPt k - R.leftPt k := by
        have hreg := TINT_LEM_00003_sum_regroup hRefRQ (fun i : Fin R.n => if i = k then (1 : ℝ) else 0)
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hreg
        rw [← Finset.sum_filter] at hreg
        exact hreg.symm
      calc ∑ j ∈ Fk, |interpK K c d F (Q.rightPt j) - interpK K c d F (Q.leftPt j)|
          = ∑ j ∈ Fk, (|F (R.rightPt k) - F (R.leftPt k)| / (R.rightPt k - R.leftPt k)) * Q.width j :=
            Finset.sum_congr rfl hlin_j
        _ = (|F (R.rightPt k) - F (R.leftPt k)| / (R.rightPt k - R.leftPt k)) * ∑ j ∈ Fk, Q.width j :=
            (Finset.mul_sum _ _ _).symm
        _ = |F (R.rightPt k) - F (R.leftPt k)| := by
            rw [hsum_w, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr (R.leftPt_lt_rightPt k)))]
        _ ≤ TINT_DEF_00055_osc F (R.leftPt k) (R.rightPt k) :=
            abs_sub_le_osc hF hRL_I.1 (le_of_lt (R.leftPt_lt_rightPt k)) hRR_I.2
              ⟨le_rfl, le_of_lt (R.leftPt_lt_rightPt k)⟩ ⟨le_of_lt (R.leftPt_lt_rightPt k), le_rfl⟩
    · -- Si (R.leftPt k, R.rightPt k) NO está contenido en (c, d) \ K, entonces NO puede contener
      -- ningún nodo de Q (pues si y ∈ P.nodes ∩ (R.leftPt k, R.rightPt k): si y ∈ K entonces y ∈ R.nodes,
      -- contradicción; si y ∉ K entonces gapL K y y gapR K y están en R.nodes, y como algún punto de K
      -- está en (R.leftPt k, R.rightPt k), al menos uno de gapL K y o gapR K y está estrictamente dentro,
      -- contradicción!). Por tanto Fk tiene 1 solo elemento j con [Q.leftPt j, Q.rightPt j] = [R.leftPt k, R.rightPt k]!
      have hno_inner : ∀ y ∈ Q.nodes, ¬ (R.leftPt k < y ∧ y < R.rightPt k) := by
        intro y hy ⟨hy1, hy2⟩
        rcases Finset.mem_union.mp hy with hyP | hyR
        · by_cases hyK : y ∈ K
          · exact R.no_node_strictly_between k
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyP, hyK⟩))) ⟨hy1, hy2⟩
          · have hyo : y ∈ Set.Ioo c d \ K :=
              ⟨⟨lt_of_le_of_lt (R.subset_Icc _ (R.pts_mem k.castSucc)).1 hy1,
                lt_of_lt_of_le hy2 (R.subset_Icc _ (R.pts_mem k.succ)).2⟩, hyK⟩
            have hL_R : gapL K y ∈ R.nodes :=
              Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyP, hyo⟩, rfl⟩))
            have hR_R : gapR K y ∈ R.nodes :=
              Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyP, hyo⟩, rfl⟩)
            have hp := gap_basic_props hK_closed hc hd hyo
            have hL_le : gapL K y ≤ R.leftPt k := by
              by_contra hgt; push Not at hgt
              exact R.no_node_strictly_between k hL_R ⟨hgt, lt_trans hp.2.2.2.1 hy2⟩
            have hR_ge : R.rightPt k ≤ gapR K y := by
              by_contra hlt; push Not at hlt
              exact R.no_node_strictly_between k hR_R ⟨lt_trans hy1 hp.2.2.2.2.1, hlt⟩
            exact hall_in_gap fun z hz => hp.2.2.2.2.2.2 ⟨lt_of_le_of_lt hL_le hz.1, lt_of_lt_of_le hz.2 hR_ge⟩
        · exact R.no_node_strictly_between k hyR ⟨hy1, hy2⟩
      -- Como no hay nodos de Q entre R.leftPt k y R.rightPt k, Fk tiene a lo sumo 1 elemento
      -- y para todo j ∈ Fk, Q.leftPt j = R.leftPt k y Q.rightPt j = R.rightPt k
      have hj_eq : ∀ j ∈ Fk, Q.leftPt j = R.leftPt k ∧ Q.rightPt j = R.rightPt k := by
        intro j hj
        have hcov : TINT_LEM_00003_coverIdx hRefRQ j = k := (Finset.mem_filter.mp hj).2
        have hsp := TINT_LEM_00003_coverIdx_spec hRefRQ j
        rw [hcov] at hsp
        refine ⟨le_antisymm ?_ hsp.1, le_antisymm hsp.2 ?_⟩
        · by_contra hgt; push Not at hgt
          exact hno_inner (Q.leftPt j) (Q.pts_mem j.castSucc) ⟨hgt, lt_of_lt_of_le (Q.leftPt_lt_rightPt j) hsp.2⟩
        · by_contra hlt; push Not at hlt
          exact hno_inner (Q.rightPt j) (Q.pts_mem j.succ) ⟨lt_of_le_of_lt hsp.1 (Q.leftPt_lt_rightPt j), hlt⟩
      have hFk_card : Fk.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
        have h1 := (hj_eq j₁ hj₁).1
        have h2 := (hj_eq j₂ hj₂).1
        have hEq : Q.pts j₁.castSucc = Q.pts j₂.castSucc := h1.trans h2.symm
        have := Q.pts_strictMono.injective hEq
        exact Fin.ext (by simpa using congrArg Fin.val this)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hFk_card with hc0 | hc1
      · change ∑ j ∈ Fk, |interpK K c d F (Q.rightPt j) - interpK K c d F (Q.leftPt j)| ≤ _
        rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty]
        exact osc_nonneg_of_cont hF hRL_I.1 (le_of_lt (R.leftPt_lt_rightPt k)) hRR_I.2
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hc1
        change ∑ j ∈ Fk, |interpK K c d F (Q.rightPt j) - interpK K c d F (Q.leftPt j)| ≤ _
        rw [hj₀, Finset.sum_singleton]
        have heq := hj_eq j₀ (by rw [hj₀]; exact Finset.mem_singleton_self j₀)
        rw [heq.1, heq.2, interpK_eq_on_K hRL_K, interpK_eq_on_K hRR_K]
        exact abs_sub_le_osc hF hRL_I.1 (le_of_lt (R.leftPt_lt_rightPt k)) hRR_I.2
          ⟨le_rfl, le_of_lt (R.leftPt_lt_rightPt k)⟩ ⟨le_of_lt (R.leftPt_lt_rightPt k), le_rfl⟩
  calc TINT_DEF_00011_partitionVar (interpK K c d F) P
      ≤ TINT_DEF_00011_partitionVar (interpK K c d F) Q := partitionVar_mono_refines hRef
    _ = ∑ k : Fin R.n, ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => TINT_LEM_00003_coverIdx hRefRQ j = k),
          |interpK K c d F (Q.rightPt j) - interpK K c d F (Q.leftPt j)| := by
        unfold TINT_DEF_00011_partitionVar
        exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ ≤ ∑ k : Fin R.n, TINT_DEF_00055_osc F (R.leftPt k) (R.rightPt k) :=
        Finset.sum_le_sum fun k _ => hfiber_eq k
    _ ≤ M := hM R.n R.leftPt R.rightPt
        (fun k => ⟨(hK_sub (hP'_sub _ (R.pts_mem k.castSucc)).2).1, R.leftPt_lt_rightPt k,
          (hK_sub (hP'_sub _ (R.pts_mem k.succ)).2).2,
          (hP'_sub _ (R.pts_mem k.castSucc)).2, (hP'_sub _ (R.pts_mem k.succ)).2⟩)
        (fun i j hne => partition_Ioo_disjoint R hne)

private lemma interpK_lusinN {c d : ℝ} {K : Set ℝ} {F : ℝ → ℝ}
    (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K)
    (hNK : ∀ Z : Set ℝ, Z ⊆ K → TINT_DEF_00022_lebesgueOuter1D Z = 0 →
      TINT_DEF_00022_lebesgueOuter1D (F '' Z) = 0) :
    TINT_DEF_00045_HasLusinN c d (interpK K c d F) := by
  classical
  intro Z hZsub hZ0
  have hgp := gapRep_props hK_closed hc hd
  let Z0 : Set ℝ := Z ∩ K
  let Zn : ℕ → Set ℝ := fun n =>
    if isGapRep K c d n then Z ∩ Set.Ioo (gapEndL K n) (gapEndR K n) else ∅
  have hZ_cov : Z ⊆ Z0 ∪ ⋃ n : ℕ, Zn n := fun x hx => by
    by_cases hxK : x ∈ K
    · exact Or.inl ⟨hx, hxK⟩
    · right
      have hxo : x ∈ Set.Ioo c d \ K :=
        ⟨⟨lt_of_le_of_ne (hZsub hx).1 (fun h => hxK (h ▸ hc)),
          lt_of_le_of_ne (hZsub hx).2 (fun h => hxK (h ▸ hd))⟩, hxK⟩
      obtain ⟨n, hrep, hxn, _, _⟩ := hgp.2.2 x hxo
      exact Set.mem_iUnion.mpr ⟨n, by dsimp only [Zn]; rw [if_pos hrep]; exact ⟨hx, hxn⟩⟩
  have hZ0_img : TINT_DEF_00022_lebesgueOuter1D (interpK K c d F '' Z0) = 0 := by
    have heq : interpK K c d F '' Z0 = F '' Z0 := by
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨x, hx, hy⟩ => ⟨x, hx, by rwa [interpK_eq_on_K hx.2] at hy⟩,
             fun ⟨x, hx, hy⟩ => ⟨x, hx, by rw [interpK_eq_on_K hx.2]; exact hy⟩⟩
    rw [heq]
    exact hNK Z0 Set.inter_subset_right
      (le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left) (le_of_eq hZ0)) (zero_le _))
  have hZn_img : ∀ n : ℕ, TINT_DEF_00022_lebesgueOuter1D (interpK K c d F '' Zn n) = 0 := fun n => by
    dsimp only [Zn]
    by_cases hrep : isGapRep K c d n
    · rw [if_pos hrep]
      have hp := hgp.1 n hrep
      set α := gapEndL K n; set β := gapEndR K n
      have hαβ : α < β := hp.2.2.2.1
      refine lebesgueOuter1D_image_lipschitz (L := |F β - F α| / (β - α)) (by positivity) ?_ ?_
      · intro x hx y hy
        rw [interpK_on_gap hK_closed hc hd hp.1 hp.2.1 hαβ hp.2.2.2.2.2 ⟨le_of_lt hx.2.1, le_of_lt hx.2.2⟩,
            interpK_on_gap hK_closed hc hd hp.1 hp.2.1 hαβ hp.2.2.2.2.2 ⟨le_of_lt hy.2.1, le_of_lt hy.2.2⟩]
        have hrew : F α + (F β - F α) / (β - α) * (y - α) - (F α + (F β - F α) / (β - α) * (x - α)) =
            (F β - F α) / (β - α) * (y - x) := by ring
        rw [hrew, abs_mul, abs_div, abs_of_pos (sub_pos.mpr hαβ)]
      · exact le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left) (le_of_eq hZ0)) (zero_le _)
    · rw [if_neg hrep, Set.image_empty, TINT_DEF_00022_lebesgueOuter1D.empty]
  refine le_antisymm ?_ (zero_le _)
  calc TINT_DEF_00022_lebesgueOuter1D (interpK K c d F '' Z)
      ≤ TINT_DEF_00022_lebesgueOuter1D (interpK K c d F '' Z0 ∪ ⋃ n, interpK K c d F '' Zn n) := by
        rw [← Set.image_iUnion, ← Set.image_union]
        exact TINT_DEF_00022_lebesgueOuter1D.mono (Set.image_mono hZ_cov)
    _ ≤ TINT_DEF_00022_lebesgueOuter1D (interpK K c d F '' Z0) +
        TINT_DEF_00022_lebesgueOuter1D (⋃ n, interpK K c d F '' Zn n) := lebesgue1D_union_le _ _
    _ = 0 := by rw [hZ0_img, lebesgueOuter1D_iUnion_zero_gu hZn_img, add_zero]

private lemma acStar_of_interpK_isAC {a b c d : ℝ} {K : Set ℝ} {F : ℝ → ℝ}
    (hK_sub : K ⊆ Set.Icc a b) (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K)
    (hK_Icc : K ⊆ Set.Icc c d) (hF : ContinuousOn F (Set.Icc a b))
    (hVB : TINT_DEF_00055_VBStar a b K F)
    (hAC_tilde : TINT_DEF_00045_IsACOnIcc c d (interpK K c d F)) :
    TINT_DEF_00055_ACStar a b K F := by
  classical
  have hgp := gapRep_props hK_closed hc hd
  intro ε hε
  have hsum_osc := gap_osc_summable hK_sub hK_closed hc hd hF hVB
  obtain ⟨N, hN_tail⟩ := summable_tail_finset_lt
    (fun n => by
      split_ifs with h
      · have hp := hgp.1 n h
        exact osc_nonneg_of_cont hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
      · exact le_rfl)
    hsum_osc (by positivity : 0 < ε / 6)
  obtain ⟨δ₁, hδ₁, hAC1⟩ := hAC_tilde (ε / 3) (by positivity)
  let R1 := (Finset.range N).filter (isGapRep K c d)
  have hδ₂_ex : ∃ δ₂ > 0, ∀ n ∈ R1, δ₂ ≤ gapEndR K n - gapEndL K n := by
    by_cases hne : R1.Nonempty
    · let m := (R1.image fun n => gapEndR K n - gapEndL K n).min' (hne.image _)
      have hm_pos : 0 < m := by
        obtain ⟨n, hn, heq⟩ := Finset.mem_image.mp (Finset.min'_mem (R1.image fun n => gapEndR K n - gapEndL K n) (hne.image _))
        dsimp only [m]; rw [← heq]; exact sub_pos.mpr (hgp.1 n (Finset.mem_filter.mp hn).2).2.2.2.1
      exact ⟨m, hm_pos, fun n hn => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hn)⟩
    · exact ⟨1, zero_lt_one, fun n hn => absurd hn (by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact Finset.notMem_empty n)⟩
  obtain ⟨δ₂, hδ₂, hδ₂_le⟩ := hδ₂_ex
  let δ := min δ₁ δ₂
  refine ⟨δ, lt_min hδ₁ hδ₂, fun p u v hI hdisj hlen => ?_⟩
  -- Para cada j, alcanzar la oscilación en x_j, y_j ∈ [u j, v j], proyectarlos a x'_j, y'_j ∈ K ∩ [u j, v j]
  have hstep : ∀ j : Fin p, ∃ x' y' : ℝ,
      u j ≤ x' ∧ x' ≤ y' ∧ y' ≤ v j ∧ x' ∈ K ∧ y' ∈ K ∧
      ∃ (sx sy : Option ℕ),
        (∀ n, sx = some n → isGapRep K c d n ∧ N ≤ n ∧ u j ≤ gapEndL K n ∧ gapEndR K n ≤ v j) ∧
        (∀ n, sy = some n → isGapRep K c d n ∧ N ≤ n ∧ u j ≤ gapEndL K n ∧ gapEndR K n ≤ v j) ∧
        TINT_DEF_00055_osc F (u j) (v j) ≤ |interpK K c d F y' - interpK K c d F x'| +
          (match sx with | none => 0 | some n => TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n)) +
          (match sy with | none => 0 | some n => TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n)) := by
    intro j
    obtain ⟨x₀, hx₀, y₀, hy₀, hosc_eq⟩ := osc_attained_of_cont hF (hI j).1 (le_of_lt (hI j).2.1) (hI j).2.2.1
    have hvj_len : v j - u j < δ₂ := lt_of_le_of_lt
      (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (le_of_lt (hI i).2.1)) (Finset.mem_univ j))
      (lt_of_lt_of_le hlen (min_le_right _ _))
    have hproj : ∀ z ∈ Set.Icc (u j) (v j), ∃ z' ∈ K, z' ∈ Set.Icc (u j) (v j) ∧
        ∃ s : Option ℕ,
          (∀ n, s = some n → isGapRep K c d n ∧ N ≤ n ∧ u j ≤ gapEndL K n ∧ gapEndR K n ≤ v j) ∧
          |F z - F z'| ≤ match s with | none => 0 | some n => TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) := by
      intro z hz
      by_cases hzK : z ∈ K
      · refine ⟨z, hzK, hz, none, ?_, ?_⟩
        · intro _ h; cases h
        · rw [sub_self, abs_zero]
      · have hzo : z ∈ Set.Ioo c d \ K := by
          have huI := hK_Icc (hI j).2.2.2.1
          have hvI := hK_Icc (hI j).2.2.2.2
          exact ⟨⟨lt_of_le_of_lt huI.1 (lt_of_le_of_ne hz.1 (fun h => hzK (h ▸ (hI j).2.2.2.1))),
                  lt_of_lt_of_le (lt_of_le_of_ne hz.2 (fun h => hzK (h ▸ (hI j).2.2.2.2))) hvI.2⟩, hzK⟩
        obtain ⟨n, hrep, hzg, hL_eq, hR_eq⟩ := hgp.2.2 z hzo
        have hp := hgp.1 n hrep
        have hLu : u j ≤ gapEndL K n := by
          rw [hL_eq]; exact le_csSup ⟨z, fun _ h => le_of_lt h.2⟩ ⟨(hI j).2.2.2.1, lt_of_le_of_ne hz.1 (fun h => hzK (h ▸ (hI j).2.2.2.1))⟩
        have hRv : gapEndR K n ≤ v j := by
          rw [hR_eq]; exact csInf_le ⟨z, fun _ h => le_of_lt h.2⟩ ⟨(hI j).2.2.2.2, lt_of_le_of_ne hz.2 (fun h => hzK (h ▸ (hI j).2.2.2.2))⟩
        have hn_ge : N ≤ n := by
          by_contra hlt; push Not at hlt
          have hmem : n ∈ R1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hrep⟩
          have h1 := hδ₂_le n hmem
          linarith
        refine ⟨gapEndL K n, hp.1, ⟨hLu, le_trans (le_of_lt hp.2.2.2.1) hRv⟩, some n,
          fun m hm => by cases hm; exact ⟨hrep, hn_ge, hLu, hRv⟩, ?_⟩
        exact abs_sub_le_osc hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
          ⟨le_rfl, le_of_lt hp.2.2.2.1⟩ ⟨le_of_lt hzg.1, le_of_lt hzg.2⟩
    obtain ⟨x', hx'K, hx'I, sx, hsx_p, hFx⟩ := hproj x₀ hx₀
    obtain ⟨y', hy'K, hy'I, sy, hsy_p, hFy⟩ := hproj y₀ hy₀
    have htri : |F y₀ - F x₀| ≤ |F y' - F x'| + |F x₀ - F x'| + |F y₀ - F y'| := by
      have h1 : F y₀ - F x₀ = (F y' - F x') + (F y₀ - F y') - (F x₀ - F x') := by ring
      rw [h1]
      linarith [abs_sub ((F y' - F x') + (F y₀ - F y')) (F x₀ - F x'),
                abs_add_le (F y' - F x') (F y₀ - F y')]
    rcases le_total x' y' with hle | hge
    · refine ⟨x', y', hx'I.1, hle, hy'I.2, hx'K, hy'K, sx, sy, hsx_p, hsy_p, ?_⟩
      rw [interpK_eq_on_K hx'K, interpK_eq_on_K hy'K, ← hosc_eq]; linarith
    · refine ⟨y', x', hy'I.1, hge, hx'I.2, hy'K, hx'K, sx, sy, hsx_p, hsy_p, ?_⟩
      rw [interpK_eq_on_K hx'K, interpK_eq_on_K hy'K, abs_sub_comm (F x') (F y'), ← hosc_eq]; linarith
  choose x' y' hx'_ge hxy' hy'_le hx'K hy'K sx sy hsx_p hsy_p hosc_bd using hstep
  -- 1) Suma de |interpK y' - interpK x'| < ε / 3
  have hmain_lt : ∑ j : Fin p, |interpK K c d F (y' j) - interpK K c d F (x' j)| < ε / 3 := by
    let Sp := Finset.univ.filter fun j : Fin p => x' j < y' j
    have hrew : ∑ j : Fin p, |interpK K c d F (y' j) - interpK K c d F (x' j)| =
        ∑ j ∈ Sp, |interpK K c d F (y' j) - interpK K c d F (x' j)| := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
      have heq : x' j = y' j := le_antisymm (hxy' j)
        (le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [heq, sub_self, abs_zero]
    rw [hrew]
    let eqp : Fin Sp.card ≃ { j : Fin p // j ∈ Sp } := (Fintype.equivFinOfCardEq (by simp)).symm
    have hlen_p : ∑ t : Fin Sp.card, (y' (eqp t).1 - x' (eqp t).1) < δ₁ := by
      rw [Equiv.sum_comp eqp (fun z : { j : Fin p // j ∈ Sp } => y' z.1 - x' z.1),
          Finset.sum_coe_sort Sp (fun j => y' j - x' j)]
      calc ∑ j ∈ Sp, (y' j - x' j)
          ≤ ∑ j ∈ Sp, (v j - u j) := Finset.sum_le_sum fun j _ => by linarith [hx'_ge j, hy'_le j]
        _ ≤ ∑ j : Fin p, (v j - u j) := Finset.sum_le_univ_sum_of_nonneg fun j => sub_nonneg.mpr (le_of_lt (hI j).2.1)
        _ < δ := hlen
        _ ≤ δ₁ := min_le_left _ _
    have hAC := hAC1 Sp.card (fun t => x' (eqp t).1) (fun t => y' (eqp t).1)
      (fun t => ⟨(hK_Icc (hx'K _)).1, (Finset.mem_filter.mp (eqp t).2).2, (hK_Icc (hy'K _)).2⟩)
      (fun t₁ t₂ hne => (hdisj _ _ (fun h => hne (eqp.injective (Subtype.ext h)))).mono
        (Set.Ioo_subset_Ioo (hx'_ge _) (hy'_le _))
        (Set.Ioo_subset_Ioo (hx'_ge _) (hy'_le _)))
      hlen_p
    rwa [Equiv.sum_comp eqp (fun z : { j : Fin p // j ∈ Sp } => |interpK K c d F (y' z.1) - interpK K c d F (x' z.1)|),
        Finset.sum_coe_sort Sp (fun j => |interpK K c d F (y' j) - interpK K c d F (x' j)|)] at hAC
  -- 2) Cada colección de huecos (sx y sy) es inyectiva y cae en índices ≥ N, luego cada suma < ε / 6
  have hopt_lt : ∀ (s : Fin p → Option ℕ),
      (∀ j n, s j = some n → isGapRep K c d n ∧ N ≤ n ∧ u j ≤ gapEndL K n ∧ gapEndR K n ≤ v j) →
      ∑ j : Fin p, (match s j with | none => 0 | some n => TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n)) < ε / 6 := by
    intro s hs
    let Ss := Finset.univ.filter fun j : Fin p => (s j).isSome
    let gidx : Fin p → ℕ := fun j => (s j).getD 0
    have hinj : Set.InjOn gidx (Ss : Set (Fin p)) := fun i hi j hj heq => by
      by_contra hne
      have hi' : (s i).isSome := (Finset.mem_filter.mp hi).2
      have hj' : (s j).isSome := (Finset.mem_filter.mp hj).2
      obtain ⟨ni, hsi⟩ := Option.isSome_iff_exists.mp hi'
      obtain ⟨nj, hsj⟩ := Option.isSome_iff_exists.mp hj'
      have hni_eq : ni = nj := by dsimp only [gidx] at heq; rw [hsi, hsj] at heq; exact heq
      subst hni_eq
      have hpi := hs i ni hsi
      have hpj := hs j ni hsj
      have hlt := (hgp.1 ni hpi.1).2.2.2.1
      let z := (gapEndL K ni + gapEndR K ni) / 2
      have hz1 : z ∈ Set.Ioo (u i) (v i) :=
        ⟨by dsimp only [z]; linarith [hpi.2.2.1], by dsimp only [z]; linarith [hpi.2.2.2]⟩
      have hz2 : z ∈ Set.Ioo (u j) (v j) :=
        ⟨by dsimp only [z]; linarith [hpj.2.2.1], by dsimp only [z]; linarith [hpj.2.2.2]⟩
      exact Set.disjoint_left.mp (hdisj i j hne) hz1 hz2
    have hrew : ∑ j : Fin p, (match s j with | none => 0 | some n => TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n)) =
        ∑ j ∈ Ss, (if isGapRep K c d (gidx j) then TINT_DEF_00055_osc F (gapEndL K (gidx j)) (gapEndR K (gidx j)) else 0) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin p => (s j).isSome) Finset.univ)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨n, hsn⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
        dsimp only [gidx]; simp only [hsn, Option.getD_some, if_pos (hs j n hsn).1]
      · intro j _ hnot
        have hn : s j = none := by
          cases h : s j with
          | none => rfl
          | some n => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩) hnot
        rw [hn]
    rw [hrew, ← Finset.sum_image (f := fun n => if isGapRep K c d n then TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) else 0)
        (fun i hi j hj h => hinj hi hj h)]
    refine hN_tail (Ss.image gidx) fun n hn => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨m, hsm⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
    dsimp only [gidx]; rw [hsm, Option.getD_some]; exact (hs j m hsm).2.1
  have htot : ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) ≤
      (∑ j : Fin p, |interpK K c d F (y' j) - interpK K c d F (x' j)|) +
      (∑ j : Fin p, (match sx j with | none => 0 | some n => TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n))) +
      (∑ j : Fin p, (match sy j with | none => 0 | some n => TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hosc_bd j
  linarith [hopt_lt sx hsx_p, hopt_lt sy hsy_p]

/-- Recíproco: si `F ∈ AC_*(K)` con `K` cerrado y `c = min K < d = max K`, entonces `interpK ∈ AC([c, d])`. -/
private lemma interpK_isAC_of_acStar {a b c d : ℝ} (hab : a < b) (_hcd : c < d) {K : Set ℝ} {F : ℝ → ℝ}
    (hK_sub : K ⊆ Set.Icc a b) (hK_closed : IsClosed K) (hc : c ∈ K) (hd : d ∈ K)
    (hF : ContinuousOn F (Set.Icc a b)) (hAC : TINT_DEF_00055_ACStar a b K F) :
    TINT_DEF_00045_IsACOnIcc c d (interpK K c d F) := by
  classical
  have hVB := acStar_imp_vbStar hab hF hAC
  have hgp := gapRep_props hK_closed hc hd
  intro ε hε
  have hsum_osc := gap_osc_summable hK_sub hK_closed hc hd hF hVB
  obtain ⟨N, hN_tail⟩ := summable_tail_finset_lt
    (fun n => by
      split_ifs with h
      · have hp := hgp.1 n h
        exact osc_nonneg_of_cont hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
      · exact le_rfl)
    hsum_osc (by positivity : 0 < ε / 3)
  obtain ⟨δ₀, hδ₀, hAC0⟩ := hAC (ε / 3) (by positivity)
  -- Pendiente acotada superiormente por L en todos los huecos con n < N
  let R1 := (Finset.range N).filter (isGapRep K c d)
  let slope : ℕ → ℝ := fun n => |F (gapEndR K n) - F (gapEndL K n)| / (gapEndR K n - gapEndL K n)
  let L : ℝ := ∑ n ∈ R1, slope n
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun n hn => by
    have hlt := (hgp.1 n (Finset.mem_filter.mp hn).2).2.2.2.1
    exact div_nonneg (abs_nonneg _) (sub_nonneg.mpr (le_of_lt hlt))
  have hslope_le : ∀ n ∈ R1, slope n ≤ L := fun n hn =>
    Finset.single_le_sum (f := slope) (fun m hm => div_nonneg (abs_nonneg _) (sub_nonneg.mpr (le_of_lt (hgp.1 m (Finset.mem_filter.mp hm).2).2.2.2.1))) hn
  let δ := min δ₀ (ε / (3 * (L + 1)))
  refine ⟨δ, lt_min hδ₀ (by positivity), fun p u v hI hdisj hlen => ?_⟩
  let K_in : Fin p → Set ℝ := fun j => K ∩ Set.Icc (u j) (v j)
  have hgap_inc : ∀ n, isGapRep K c d n → ∀ s t,
      gapEndL K n ≤ s → s ≤ t → t ≤ gapEndR K n →
      |interpK K c d F t - interpK K c d F s| = slope n * (t - s) := by
    intro n hrep s t hs1 hst ht2
    have hp := hgp.1 n hrep
    rw [interpK_on_gap hK_closed hc hd hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2 ⟨le_trans hs1 hst, ht2⟩,
        interpK_on_gap hK_closed hc hd hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2 ⟨hs1, le_trans hst ht2⟩]
    have hrew : F (gapEndL K n) + (F (gapEndR K n) - F (gapEndL K n)) / (gapEndR K n - gapEndL K n) * (t - gapEndL K n) -
        (F (gapEndL K n) + (F (gapEndR K n) - F (gapEndL K n)) / (gapEndR K n - gapEndL K n) * (s - gapEndL K n)) =
        (F (gapEndR K n) - F (gapEndL K n)) / (gapEndR K n - gapEndL K n) * (t - s) := by ring
    rw [hrew, abs_mul, abs_div, abs_of_pos (sub_pos.mpr hp.2.2.2.1), abs_of_nonneg (sub_nonneg.mpr hst)]
  have hdecomp : ∀ j : Fin p, ∃ u' v' : ℝ,
      u j ≤ u' ∧ u' ≤ v' ∧ v' ≤ v j ∧
      (u' < v' → u' ∈ K ∧ v' ∈ K) ∧
      (u j < u' → ∃ n : ℕ, isGapRep K c d n ∧ gapEndL K n ≤ u j ∧ u' ≤ gapEndR K n) ∧
      (v' < v j → ∃ n : ℕ, isGapRep K c d n ∧ gapEndL K n ≤ v' ∧ v j ≤ gapEndR K n) := by
    intro j
    by_cases hne : (K_in j).Nonempty
    · have hcl : IsClosed (K_in j) := hK_closed.inter isClosed_Icc
      let u' := sInf (K_in j)
      let v' := sSup (K_in j)
      have hu' := hcl.csInf_mem hne ⟨u j, fun _ h => h.2.1⟩
      have hv' := hcl.csSup_mem hne ⟨v j, fun _ h => h.2.2⟩
      have huv' : u' ≤ v' := le_trans (csInf_le ⟨u j, fun _ h => h.2.1⟩ hu') (le_csSup ⟨v j, fun _ h => h.2.2⟩ hu')
      refine ⟨u', v', hu'.2.1, huv', hv'.2.2, fun _ => ⟨hu'.1, hv'.1⟩, fun hltL => ?_, fun hltR => ?_⟩
      · let mid := (u j + u') / 2
        have hmid : mid ∈ Set.Ioo c d \ K := by
          refine ⟨⟨lt_of_le_of_lt (hI j).1 (by dsimp only [mid]; linarith),
                   lt_of_lt_of_le (by dsimp only [mid]; linarith [hu'.2.2]) (hI j).2.2⟩, fun hK => ?_⟩
          have hle := csInf_le ⟨u j, fun _ h => h.2.1⟩
            (show mid ∈ K_in j from ⟨hK, by dsimp only [mid]; linarith, le_trans (by dsimp only [mid]; linarith) hu'.2.2⟩)
          change u' ≤ mid at hle; dsimp only [mid] at hle; linarith
        obtain ⟨n, hrep, hmg, hL_eq, hR_eq⟩ := hgp.2.2 mid hmid
        refine ⟨n, hrep, ?_, ?_⟩
        · by_contra hgt; push Not at hgt
          have hp := hgp.1 n hrep
          have hle := csInf_le ⟨u j, fun _ h => h.2.1⟩
            (show gapEndL K n ∈ K_in j from ⟨hp.1, le_of_lt hgt, le_trans (le_of_lt (lt_trans hmg.1 (by dsimp only [mid]; linarith))) hu'.2.2⟩)
          change u' ≤ gapEndL K n at hle; linarith [hmg.1, show mid < u' by dsimp only [mid]; linarith]
        · rw [hR_eq]
          by_contra hlt; push Not at hlt
          have hp := hgp.1 n hrep
          have hle := csInf_le ⟨u j, fun _ h => h.2.1⟩
            (show gapR K mid ∈ K_in j from ⟨hR_eq ▸ hp.2.1, le_of_lt (lt_trans (by dsimp only [mid]; linarith) (hR_eq ▸ hmg.2)),
              le_trans (le_of_lt hlt) hu'.2.2⟩)
          change u' ≤ gapR K mid at hle; linarith
      · let mid := (v' + v j) / 2
        have hmid : mid ∈ Set.Ioo c d \ K := by
          refine ⟨⟨lt_of_le_of_lt (le_trans (hI j).1 hv'.2.1) (by dsimp only [mid]; linarith),
                   lt_of_lt_of_le (by dsimp only [mid]; linarith) (hI j).2.2⟩, fun hK => ?_⟩
          have hle := le_csSup ⟨v j, fun _ h => h.2.2⟩
            (show mid ∈ K_in j from ⟨hK, le_trans hv'.2.1 (by dsimp only [mid]; linarith), by dsimp only [mid]; linarith⟩)
          change mid ≤ v' at hle; dsimp only [mid] at hle; linarith
        obtain ⟨n, hrep, hmg, hL_eq, hR_eq⟩ := hgp.2.2 mid hmid
        refine ⟨n, hrep, ?_, ?_⟩
        · rw [hL_eq]
          by_contra hgt; push Not at hgt
          have hp := hgp.1 n hrep
          have hle := le_csSup ⟨v j, fun _ h => h.2.2⟩
            (show gapL K mid ∈ K_in j from ⟨hL_eq ▸ hp.1, le_trans hv'.2.1 (le_of_lt hgt),
              le_of_lt (lt_trans (hL_eq ▸ hmg.1) (by dsimp only [mid]; linarith))⟩)
          change gapL K mid ≤ v' at hle; linarith
        · by_contra hlt; push Not at hlt
          have hp := hgp.1 n hrep
          have hle := le_csSup ⟨v j, fun _ h => h.2.2⟩
            (show gapEndR K n ∈ K_in j from ⟨hp.2.1, le_trans hv'.2.1 (le_of_lt (lt_trans (by dsimp only [mid]; linarith) hmg.2)), le_of_lt hlt⟩)
          change gapEndR K n ≤ v' at hle; linarith [hmg.2, show v' < mid by dsimp only [mid]; linarith]
    · refine ⟨v j, v j, le_of_lt (hI j).2.1, le_rfl, le_rfl, fun h => absurd h (lt_irrefl _), fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩
      let mid := (u j + v j) / 2
      have hmid : mid ∈ Set.Ioo c d \ K :=
        ⟨⟨lt_of_le_of_lt (hI j).1 (by dsimp only [mid]; linarith [(hI j).2.1]),
          lt_of_lt_of_le (by dsimp only [mid]; linarith [(hI j).2.1]) (hI j).2.2⟩,
         fun hK => hne ⟨mid, hK, by dsimp only [mid]; linarith [(hI j).2.1], by dsimp only [mid]; linarith [(hI j).2.1]⟩⟩
      obtain ⟨n, hrep, hmg, _, _⟩ := hgp.2.2 mid hmid
      have hp := hgp.1 n hrep
      refine ⟨n, hrep, ?_, ?_⟩
      · by_contra hgt; push Not at hgt
        exact hne ⟨gapEndL K n, hp.1, le_of_lt hgt, le_of_lt (lt_trans hmg.1 (by dsimp only [mid]; linarith [(hI j).2.1]))⟩
      · by_contra hlt; push Not at hlt
        exact hne ⟨gapEndR K n, hp.2.1, le_of_lt (lt_trans (by dsimp only [mid]; linarith [(hI j).2.1]) hmg.2), le_of_lt hlt⟩
  choose u' v' hu'_ge huv' hv'_le hcoreK hgapL_ex hgapR_ex using hdecomp
  have htri_j : ∀ j : Fin p,
      |interpK K c d F (v j) - interpK K c d F (u j)| ≤
        |interpK K c d F (u' j) - interpK K c d F (u j)| +
        |interpK K c d F (v' j) - interpK K c d F (u' j)| +
        |interpK K c d F (v j) - interpK K c d F (v' j)| := fun j => by
    have h1 : interpK K c d F (v j) - interpK K c d F (u j) =
        (interpK K c d F (u' j) - interpK K c d F (u j)) +
        (interpK K c d F (v' j) - interpK K c d F (u' j)) +
        (interpK K c d F (v j) - interpK K c d F (v' j)) := by ring
    rw [h1]
    linarith [abs_add_le ((interpK K c d F (u' j) - interpK K c d F (u j)) +
        (interpK K c d F (v' j) - interpK K c d F (u' j))) (interpK K c d F (v j) - interpK K c d F (v' j)),
      abs_add_le (interpK K c d F (u' j) - interpK K c d F (u j))
        (interpK K c d F (v' j) - interpK K c d F (u' j))]
  have hcore_lt : ∑ j : Fin p, |interpK K c d F (v' j) - interpK K c d F (u' j)| < ε / 3 := by
    let Sc := Finset.univ.filter fun j : Fin p => u' j < v' j
    have hrew : ∑ j : Fin p, |interpK K c d F (v' j) - interpK K c d F (u' j)| =
        ∑ j ∈ Sc, |F (v' j) - F (u' j)| := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin p => u' j < v' j) Finset.univ)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hK2 := hcoreK j (Finset.mem_filter.mp hj).2
        rw [interpK_eq_on_K hK2.1, interpK_eq_on_K hK2.2]
      · intro j _ hnot
        have heq : u' j = v' j := le_antisymm (huv' j)
          (le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        rw [heq, sub_self, abs_zero]
    rw [hrew]
    let eqc : Fin Sc.card ≃ { j : Fin p // j ∈ Sc } := (Fintype.equivFinOfCardEq (by simp)).symm
    have hlen_c : ∑ t : Fin Sc.card, (v' (eqc t).1 - u' (eqc t).1) < δ₀ := by
      rw [Equiv.sum_comp eqc (fun x : { j : Fin p // j ∈ Sc } => v' x.1 - u' x.1),
          Finset.sum_coe_sort Sc (fun j => v' j - u' j)]
      calc ∑ j ∈ Sc, (v' j - u' j)
          ≤ ∑ j ∈ Sc, (v j - u j) := Finset.sum_le_sum fun j _ => by linarith [hu'_ge j, hv'_le j]
        _ ≤ ∑ j : Fin p, (v j - u j) := Finset.sum_le_univ_sum_of_nonneg fun j => sub_nonneg.mpr (le_of_lt (hI j).2.1)
        _ < δ := hlen
        _ ≤ δ₀ := min_le_left _ _
    have hAC := hAC0 Sc.card (fun t => u' (eqc t).1) (fun t => v' (eqc t).1)
      (fun t => by
        have hK2 := hcoreK _ (Finset.mem_filter.mp (eqc t).2).2
        exact ⟨(hK_sub hK2.1).1, (Finset.mem_filter.mp (eqc t).2).2, (hK_sub hK2.2).2, hK2.1, hK2.2⟩)
      (fun t₁ t₂ hne => (hdisj _ _ (fun h => hne (eqc.injective (Subtype.ext h)))).mono
        (Set.Ioo_subset_Ioo (hu'_ge _) (hv'_le _))
        (Set.Ioo_subset_Ioo (hu'_ge _) (hv'_le _)))
      hlen_c
    rw [Equiv.sum_comp eqc (fun x : { j : Fin p // j ∈ Sc } => TINT_DEF_00055_osc F (u' x.1) (v' x.1)),
        Finset.sum_coe_sort Sc (fun j => TINT_DEF_00055_osc F (u' j) (v' j))] at hAC
    refine lt_of_le_of_lt (Finset.sum_le_sum fun j hj => ?_) hAC
    have hK2 := hcoreK j (Finset.mem_filter.mp hj).2
    exact abs_sub_le_osc hF (hK_sub hK2.1).1 (le_of_lt (Finset.mem_filter.mp hj).2) (hK_sub hK2.2).2
      ⟨le_rfl, le_of_lt (Finset.mem_filter.mp hj).2⟩ ⟨le_of_lt (Finset.mem_filter.mp hj).2, le_rfl⟩
  let segs : Fin (p + p) → ℝ × ℝ := fun t =>
    if h : t.val < p then (u ⟨t.val, h⟩, u' ⟨t.val, h⟩)
    else (v' ⟨t.val - p, by omega⟩, v ⟨t.val - p, by omega⟩)
  have hsegs_disj : ∀ t₁ t₂ : Fin (p + p), t₁ ≠ t₂ →
      Disjoint (Set.Ioo (segs t₁).1 (segs t₁).2) (Set.Ioo (segs t₂).1 (segs t₂).2) := by
    intro t₁ t₂ hne
    dsimp only [segs]
    split_ifs with h1 h2 h2
    · exact (hdisj ⟨t₁.val, h1⟩ ⟨t₂.val, h2⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))).mono
        (Set.Ioo_subset_Ioo le_rfl (le_trans (huv' _) (hv'_le _)))
        (Set.Ioo_subset_Ioo le_rfl (le_trans (huv' _) (hv'_le _)))
    · by_cases hjeq : t₁.val = t₂.val - p
      · have hidx : (⟨t₁.val, h1⟩ : Fin p) = ⟨t₂.val - p, by omega⟩ := Fin.ext hjeq
        rw [hidx]; rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1, huv' ⟨t₂.val - p, by omega⟩]
      · exact (hdisj ⟨t₁.val, h1⟩ ⟨t₂.val - p, by omega⟩ (fun h => hjeq (by simpa using congrArg Fin.val h))).mono
          (Set.Ioo_subset_Ioo le_rfl (le_trans (huv' _) (hv'_le _)))
          (Set.Ioo_subset_Ioo (le_trans (hu'_ge _) (huv' _)) le_rfl)
    · by_cases hjeq : t₁.val - p = t₂.val
      · have hidx : (⟨t₂.val, h2⟩ : Fin p) = ⟨t₁.val - p, by omega⟩ := Fin.ext hjeq.symm
        rw [hidx]; rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.1, hx2.2, huv' ⟨t₁.val - p, by omega⟩]
      · exact (hdisj ⟨t₁.val - p, by omega⟩ ⟨t₂.val, h2⟩ (fun h => hjeq (by simpa using congrArg Fin.val h))).mono
          (Set.Ioo_subset_Ioo (le_trans (hu'_ge _) (huv' _)) le_rfl)
          (Set.Ioo_subset_Ioo le_rfl (le_trans (huv' _) (hv'_le _)))
    · exact (hdisj ⟨t₁.val - p, by omega⟩ ⟨t₂.val - p, by omega⟩ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))).mono
        (Set.Ioo_subset_Ioo (le_trans (hu'_ge _) (huv' _)) le_rfl)
        (Set.Ioo_subset_Ioo (le_trans (hu'_ge _) (huv' _)) le_rfl)
  let Spos := Finset.univ.filter fun t : Fin (p + p) => (segs t).1 < (segs t).2
  have hSpos_gap : ∀ t ∈ Spos, ∃ n : ℕ, isGapRep K c d n ∧
      gapEndL K n ≤ (segs t).1 ∧ (segs t).2 ≤ gapEndR K n := fun t ht => by
    have hlt := (Finset.mem_filter.mp ht).2
    dsimp only [segs] at hlt ⊢
    split_ifs at hlt ⊢ with h1
    · exact hgapL_ex ⟨t.val, h1⟩ hlt
    · exact hgapR_ex ⟨t.val - p, by omega⟩ hlt
  let gOf : Fin (p + p) → ℕ := fun t => if h : t ∈ Spos then (hSpos_gap t h).choose else 0
  let S_small := Spos.filter fun t => gOf t < N
  let S_tail := Spos.filter fun t => N ≤ gOf t
  have hsegs_len_lt : ∑ t ∈ Spos, ((segs t).2 - (segs t).1) < δ := by
    have h1 : ∑ t ∈ Spos, ((segs t).2 - (segs t).1) ≤ ∑ t : Fin (p + p), ((segs t).2 - (segs t).1) :=
      Finset.sum_le_univ_sum_of_nonneg fun t => by
        dsimp only [segs]; split_ifs with h1
        · exact sub_nonneg.mpr (hu'_ge _)
        · exact sub_nonneg.mpr (hv'_le _)
    have h2 : ∑ t : Fin (p + p), ((segs t).2 - (segs t).1) =
        (∑ j : Fin p, (u' j - u j)) + (∑ j : Fin p, (v j - v' j)) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [segs, Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [segs, Fin.val_natAdd, show ¬ (p + j.val < p) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    have h3 : (∑ j : Fin p, (u' j - u j)) + (∑ j : Fin p, (v j - v' j)) ≤ ∑ j : Fin p, (v j - u j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by linarith [huv' j]
    linarith
  have hsmall_lt : ∑ t ∈ S_small, |interpK K c d F (segs t).2 - interpK K c d F (segs t).1| < ε / 3 := by
    have hterm : ∀ t ∈ S_small,
        |interpK K c d F (segs t).2 - interpK K c d F (segs t).1| ≤ L * ((segs t).2 - (segs t).1) := by
      intro t ht
      have htS := (Finset.mem_filter.mp ht).1
      have htlt := (Finset.mem_filter.mp ht).2
      have hsp := (hSpos_gap t htS).choose_spec
      have hg_eq : gOf t = (hSpos_gap t htS).choose := by dsimp only [gOf]; rw [dif_pos htS]
      rw [hgap_inc _ hsp.1 _ _ hsp.2.1 (le_of_lt (Finset.mem_filter.mp htS).2) hsp.2.2]
      have hmemR1 : (hSpos_gap t htS).choose ∈ R1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hg_eq ▸ htlt), hsp.1⟩
      exact mul_le_mul_of_nonneg_right (hslope_le _ hmemR1) (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp htS).2))
    calc ∑ t ∈ S_small, |interpK K c d F (segs t).2 - interpK K c d F (segs t).1|
        ≤ ∑ t ∈ S_small, L * ((segs t).2 - (segs t).1) := Finset.sum_le_sum hterm
      _ = L * ∑ t ∈ S_small, ((segs t).2 - (segs t).1) := (Finset.mul_sum _ _ _).symm
      _ ≤ L * ∑ t ∈ Spos, ((segs t).2 - (segs t).1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun t ht _ => sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp ht).2))) hL_nn
      _ ≤ L * δ := mul_le_mul_of_nonneg_left (le_of_lt hsegs_len_lt) hL_nn
      _ ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_nn
      _ < (L + 1) * (ε / (3 * (L + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 3 := by field_simp [show L + 1 ≠ 0 by positivity]
  have htail_lt : ∑ t ∈ S_tail, |interpK K c d F (segs t).2 - interpK K c d F (segs t).1| < ε / 3 := by
    let St := S_tail.image gOf
    rw [← Finset.sum_fiberwise_of_maps_to (g := gOf) (t := St) (fun t ht => Finset.mem_image_of_mem gOf ht)]
    have hfib : ∀ n ∈ St,
        ∑ t ∈ S_tail.filter (fun t => gOf t = n),
          |interpK K c d F (segs t).2 - interpK K c d F (segs t).1| ≤
        if isGapRep K c d n then TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) else 0 := by
      intro n hn
      obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hn
      have ht₀S := (Finset.mem_filter.mp ht₀).1
      have hrep : isGapRep K c d (gOf t₀) := by
        dsimp only [gOf]; rw [dif_pos ht₀S]; exact (hSpos_gap t₀ ht₀S).choose_spec.1
      rw [if_pos hrep]
      set m := gOf t₀
      let Fm := S_tail.filter fun t => gOf t = m
      have hterm_m : ∀ t ∈ Fm,
          |interpK K c d F (segs t).2 - interpK K c d F (segs t).1| =
            slope m * ((segs t).2 - (segs t).1) := fun t ht => by
        have htT := (Finset.mem_filter.mp ht).1
        have htS := (Finset.mem_filter.mp htT).1
        have hgm : gOf t = m := (Finset.mem_filter.mp ht).2
        have hsp := (hSpos_gap t htS).choose_spec
        have hg_eq : gOf t = (hSpos_gap t htS).choose := by dsimp only [gOf]; rw [dif_pos htS]
        have hEqm : (hSpos_gap t htS).choose = m := hg_eq.symm.trans hgm
        rw [hEqm] at hsp
        exact hgap_inc m hsp.1 _ _ hsp.2.1 (le_of_lt (Finset.mem_filter.mp htS).2) hsp.2.2
      have hlen_m : ∑ t ∈ Fm, ((segs t).2 - (segs t).1) ≤ gapEndR K m - gapEndL K m := by
        let eqm : Fin Fm.card ≃ { t : Fin (p + p) // t ∈ Fm } := (Fintype.equivFinOfCardEq (by simp)).symm
        have hp := hgp.1 m hrep
        have hle := sum_disjoint_Ioo_le (le_of_lt hp.2.2.2.1)
          (fun j : Fin Fm.card => (segs (eqm j).1).1) (fun j : Fin Fm.card => (segs (eqm j).1).2)
          (fun j => by
            have htT := (Finset.mem_filter.mp (eqm j).2).1
            have htS := (Finset.mem_filter.mp htT).1
            have hgm : gOf (eqm j).1 = m := (Finset.mem_filter.mp (eqm j).2).2
            have hsp := (hSpos_gap _ htS).choose_spec
            have hg_eq : gOf (eqm j).1 = (hSpos_gap _ htS).choose := by dsimp only [gOf]; rw [dif_pos htS]
            rw [hg_eq.symm.trans hgm] at hsp
            exact ⟨hsp.2.1, (Finset.mem_filter.mp htS).2, hsp.2.2⟩)
          (fun i j hne => hsegs_disj _ _ (fun h => hne (eqm.injective (Subtype.ext h))))
        rwa [Equiv.sum_comp eqm (fun x : { t : Fin (p + p) // t ∈ Fm } => (segs x.1).2 - (segs x.1).1),
            Finset.sum_coe_sort Fm (fun t => (segs t).2 - (segs t).1)] at hle
      have hp := hgp.1 m hrep
      calc ∑ t ∈ Fm, |interpK K c d F (segs t).2 - interpK K c d F (segs t).1|
          = ∑ t ∈ Fm, slope m * ((segs t).2 - (segs t).1) := Finset.sum_congr rfl hterm_m
        _ = slope m * ∑ t ∈ Fm, ((segs t).2 - (segs t).1) := (Finset.mul_sum _ _ _).symm
        _ ≤ slope m * (gapEndR K m - gapEndL K m) :=
            mul_le_mul_of_nonneg_left hlen_m (div_nonneg (abs_nonneg _) (sub_nonneg.mpr (le_of_lt hp.2.2.2.1)))
        _ = |F (gapEndR K m) - F (gapEndL K m)| :=
            div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hp.2.2.2.1))
        _ ≤ TINT_DEF_00055_osc F (gapEndL K m) (gapEndR K m) :=
            abs_sub_le_osc hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
              ⟨le_rfl, le_of_lt hp.2.2.2.1⟩ ⟨le_of_lt hp.2.2.2.1, le_rfl⟩
    refine lt_of_le_of_lt (Finset.sum_le_sum hfib) ?_
    exact hN_tail St fun n hn => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
      exact (Finset.mem_filter.mp ht).2
  have hsegs_sum_eq : (∑ j : Fin p, |interpK K c d F (u' j) - interpK K c d F (u j)|) +
      (∑ j : Fin p, |interpK K c d F (v j) - interpK K c d F (v' j)|) =
      (∑ t ∈ S_small, |interpK K c d F (segs t).2 - interpK K c d F (segs t).1|) +
      (∑ t ∈ S_tail, |interpK K c d F (segs t).2 - interpK K c d F (segs t).1|) := by
    have h1 : (∑ j : Fin p, |interpK K c d F (u' j) - interpK K c d F (u j)|) +
        (∑ j : Fin p, |interpK K c d F (v j) - interpK K c d F (v' j)|) =
        ∑ t : Fin (p + p), |interpK K c d F (segs t).2 - interpK K c d F (segs t).1| := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [segs, Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [segs, Fin.val_natAdd, show ¬ (p + j.val < p) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    have h2 : ∑ t : Fin (p + p), |interpK K c d F (segs t).2 - interpK K c d F (segs t).1| =
        ∑ t ∈ Spos, |interpK K c d F (segs t).2 - interpK K c d F (segs t).1| := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot => ?_
      have hle : (segs t).1 ≤ (segs t).2 := by
        dsimp only [segs]; split_ifs with h1; exact hu'_ge _; exact hv'_le _
      have heq : (segs t).1 = (segs t).2 := le_antisymm hle
        (le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [heq, sub_self, abs_zero]
    rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not Spos (fun t => gOf t < N)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext t; simp [S_tail]
  have htot : ∑ j : Fin p, |interpK K c d F (v j) - interpK K c d F (u j)| ≤
      (∑ j : Fin p, |interpK K c d F (u' j) - interpK K c d F (u j)|) +
      (∑ j : Fin p, |interpK K c d F (v' j) - interpK K c d F (u' j)|) +
      (∑ j : Fin p, |interpK K c d F (v j) - interpK K c d F (v' j)|) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => htri_j j
  linarith

/-- Si `K ⊆ [a, b]` es cerrado y `F ∈ C([a, b]) ∩ AC_*(K)`, entonces `F` cumple `(N)` en `K`
y es derivable en `λ₁`-c.t.p. punto de `K`. -/
private lemma acStar_closed_lusinN_and_diff_ae {a b : ℝ} (hab : a < b) {K : Set ℝ} {F : ℝ → ℝ}
    (hK_sub : K ⊆ Set.Icc a b) (hK_closed : IsClosed K)
    (hF : ContinuousOn F (Set.Icc a b)) (hAC : TINT_DEF_00055_ACStar a b K F) :
    (∀ Z : Set ℝ, Z ⊆ K → TINT_DEF_00022_lebesgueOuter1D Z = 0 →
      TINT_DEF_00022_lebesgueOuter1D (F '' Z) = 0) ∧
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ K → ∃ L : ℝ, HasDerivAt F L x) := by
  classical
  by_cases hKne : K.Nonempty
  · have hK_bddB : BddBelow K := ⟨a, fun _ hx => (hK_sub hx).1⟩
    have hK_bddA : BddAbove K := ⟨b, fun _ hx => (hK_sub hx).2⟩
    let c := sInf K
    let d := sSup K
    have hcK : c ∈ K := hK_closed.csInf_mem hKne hK_bddB
    have hdK : d ∈ K := hK_closed.csSup_mem hKne hK_bddA
    have hcd_le : c ≤ d := le_trans (csInf_le hK_bddB hcK) (le_csSup hK_bddA hcK)
    rcases eq_or_lt_of_le hcd_le with hcd_eq | hcd_lt
    · have hK_eq : K = {c} := by
        ext x; exact ⟨fun hx => le_antisymm (hcd_eq ▸ le_csSup hK_bddA hx) (csInf_le hK_bddB hx),
          fun h => h ▸ hcK⟩
      refine ⟨fun Z hZ _ => ?_, ?_⟩
      · have hsub : F '' Z ⊆ {F c} := by
          rintro _ ⟨x, hx, rfl⟩; rw [hK_eq] at hZ; rw [Set.mem_singleton_iff.mp (hZ hx)]; exact rfl
        exact le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hsub)
          (le_of_eq (lebesgue1D_singleton (F c)).2)) (zero_le _)
      · refine ⟨{c}, (lebesgue1D_singleton c).1, (lebesgue1D_singleton c).2, fun x hxc hxK => ?_⟩
        rw [hK_eq] at hxK; exact absurd hxK hxc
    · have hAC_t := interpK_isAC_of_acStar hab hcd_lt hK_sub hK_closed hcK hdK hF hAC
      have hBZ := (TINT_THM_00055_banach_zarecki hcd_lt (interpK K c d F)).mp hAC_t
      have hK_Icc : K ⊆ Set.Icc c d := fun x hx => ⟨csInf_le hK_bddB hx, le_csSup hK_bddA hx⟩
      refine ⟨fun Z hZ hZ0 => ?_, ?_⟩
      · have heq : F '' Z = interpK K c d F '' Z := by
          ext y; simp only [Set.mem_image]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [interpK_eq_on_K (hZ hx)]; exact h⟩,
                 fun ⟨x, hx, h⟩ => ⟨x, hx, by rwa [interpK_eq_on_K (hZ hx)] at h⟩⟩
        rw [heq]; exact hBZ.2.2 Z (Set.Subset.trans hZ hK_Icc) hZ0
      · have hgp := gapRep_props hK_closed hcK hdK
        have hVB := acStar_imp_vbStar hab hF hAC
        have hsum_osc := gap_osc_summable hK_sub hK_closed hcK hdK hF hVB
        have hdiff_t := TINT_THM_00054_bv_diff_and_var_deriv hcd_lt hBZ.2.1
        let s : ℕ → ℝ → ℝ := fun n x =>
          if isGapRep K c d n then
            if gapEndL K n ≤ x then TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) else 0
          else 0
        let t : ℕ → ℝ → ℝ := fun n x =>
          if isGapRep K c d n then
            if gapEndR K n ≤ x then TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) else 0
          else 0
        have hs_mono : ∀ n, MonotoneOn (s n) (Set.Icc c d) := fun n x _ y _ hxy => by
          dsimp only [s]; split_ifs with h1 h2 h3
          · exact le_rfl
          · exfalso; exact h3 (le_trans h2 hxy)
          · have hp := hgp.1 n h1
            exact osc_nonneg_of_cont hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
          · exact le_rfl
          · exact le_rfl
        have ht_mono : ∀ n, MonotoneOn (t n) (Set.Icc c d) := fun n x _ y _ hxy => by
          dsimp only [t]; split_ifs with h1 h2 h3
          · exact le_rfl
          · exfalso; exact h3 (le_trans h2 hxy)
          · have hp := hgp.1 n h1
            exact osc_nonneg_of_cont hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
          · exact le_rfl
          · exact le_rfl
        have hs_sum : ∀ x ∈ Set.Icc c d, Summable (fun n => s n x) := fun x _ =>
          Summable.of_nonneg_of_le
            (fun n => by
              dsimp only [s]; split_ifs with h1 _
              · have hp := hgp.1 n h1
                exact osc_nonneg_of_cont hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
              · exact le_rfl
              · exact le_rfl)
            (fun n => by
              dsimp only [s]; split_ifs with h1 _
              · exact le_rfl
              · have hp := hgp.1 n h1
                exact osc_nonneg_of_cont hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
              · exact le_rfl)
            hsum_osc
        have ht_sum : ∀ x ∈ Set.Icc c d, Summable (fun n => t n x) := fun x _ =>
          Summable.of_nonneg_of_le
            (fun n => by
              dsimp only [t]; split_ifs with h1 _
              · have hp := hgp.1 n h1
                exact osc_nonneg_of_cont hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
              · exact le_rfl
              · exact le_rfl)
            (fun n => by
              dsimp only [t]; split_ifs with h1 _
              · exact le_rfl
              · have hp := hgp.1 n h1
                exact osc_nonneg_of_cont hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
              · exact le_rfl)
            hsum_osc
        obtain ⟨_, Np, hNp_m, hNp_0, hNp_c⟩ := TINT_COR_00019_fubini_1915_monotone_series hcd_lt s hs_mono hs_sum
        obtain ⟨_, Nm, hNm_m, hNm_0, hNm_c⟩ := TINT_COR_00019_fubini_1915_monotone_series hcd_lt t ht_mono ht_sum
        let Eend : Set ℝ := {c, d} ∪ (⋃ n : ℕ, {gapEndL K n, gapEndR K n})
        have hEend_cnt : Eend.Countable :=
          (Set.to_countable _).union (Set.countable_iUnion fun _ => Set.to_countable _)
        have hEend_0 : TINT_DEF_00022_lebesgueOuter1D Eend = 0 := by
          have himg : (TINT_DEF_00022_embed1D '' Eend).Countable := hEend_cnt.image _
          exact (TINT_PRO_00027_countable_null (n := 1) le_rfl himg).1
        have hEend_pair := lebesgue1D_mem_of_outer_zero hEend_0
        let Nt : Set ℝ := { x ∈ Set.Icc c d | ¬ ∃ L : ℝ, HasDerivAt (interpK K c d F) L x }
        let Nall : Set ℝ := Nt ∪ Np ∪ Nm ∪ Eend
        have hNall_m : Nall ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
          TINT_DEF_00022_lebesgueSigma1D.union_mem
            (TINT_DEF_00022_lebesgueSigma1D.union_mem
              (TINT_DEF_00022_lebesgueSigma1D.union_mem hdiff_t.1 hNp_m) hNm_m) hEend_pair.1
        have hNall_0 : TINT_DEF_00022_lebesgueMeasure1D Nall = 0 := by
          refine le_antisymm ?_ (zero_le _)
          change TINT_DEF_00022_lebesgueOuter1D (Nt ∪ Np ∪ Nm ∪ Eend) ≤ 0
          calc TINT_DEF_00022_lebesgueOuter1D (Nt ∪ Np ∪ Nm ∪ Eend)
              ≤ TINT_DEF_00022_lebesgueOuter1D (Nt ∪ Np ∪ Nm) + TINT_DEF_00022_lebesgueOuter1D Eend := lebesgue1D_union_le _ _
            _ ≤ (TINT_DEF_00022_lebesgueOuter1D (Nt ∪ Np) + TINT_DEF_00022_lebesgueOuter1D Nm) + TINT_DEF_00022_lebesgueOuter1D Eend :=
                add_le_add' (lebesgue1D_union_le _ _) le_rfl
            _ ≤ ((TINT_DEF_00022_lebesgueOuter1D Nt + TINT_DEF_00022_lebesgueOuter1D Np) + TINT_DEF_00022_lebesgueOuter1D Nm) +
                  TINT_DEF_00022_lebesgueOuter1D Eend :=
                add_le_add' (add_le_add' (lebesgue1D_union_le _ _) le_rfl) le_rfl
            _ = 0 := by
                change ((TINT_DEF_00022_lebesgueMeasure1D Nt + TINT_DEF_00022_lebesgueMeasure1D Np) +
                  TINT_DEF_00022_lebesgueMeasure1D Nm) + TINT_DEF_00022_lebesgueMeasure1D Eend = 0
                rw [hdiff_t.2.1, hNp_0, hNm_0, hEend_pair.2]; simp
        refine ⟨Nall, hNall_m, hNall_0, fun x hxN hxK => ?_⟩
        have hxI : x ∈ Set.Icc c d := hK_Icc hxK
        have hx_not_Nt : x ∉ Nt := fun h => hxN (Or.inl (Or.inl (Or.inl h)))
        have hx_not_Np : x ∉ Np := fun h => hxN (Or.inl (Or.inl (Or.inr h)))
        have hx_not_Nm : x ∉ Nm := fun h => hxN (Or.inl (Or.inr h))
        have hx_not_Eend : x ∉ Eend := fun h => hxN (Or.inr h)
        have hx_Ioo : x ∈ Set.Ioo c d :=
          ⟨lt_of_le_of_ne hxI.1 (fun h => hx_not_Eend (Or.inl (Or.inl h.symm))),
           lt_of_le_of_ne hxI.2 (fun h => hx_not_Eend (Or.inl (Or.inr h)))⟩
        obtain ⟨L, hFL⟩ : ∃ L : ℝ, HasDerivAt (interpK K c d F) L x := by
          by_contra h; exact hx_not_Nt ⟨hxI, h⟩
        have hMp_d : HasDerivAt (fun z => ∑' n, s n z) 0 x := by
          have hd := (hNp_c x hx_not_Np hxI).2
          have hzero : ∀ n, deriv (s n) x = 0 := fun n => by
            dsimp only [s]
            by_cases hr : isGapRep K c d n
            · simp only [hr, ↓reduceIte]
              have hne : x ≠ gapEndL K n := fun heq =>
                hx_not_Eend (Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inl heq⟩))
              have hev : Filter.EventuallyEq (𝓝 x)
                  (fun z => if gapEndL K n ≤ z then TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) else 0)
                  (fun _ => if gapEndL K n ≤ x then TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) else 0) := by
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · filter_upwards [isOpen_Iio.mem_nhds hlt] with z hz
                  rw [if_neg (not_le_of_gt hz), if_neg (not_le_of_gt hlt)]
                · filter_upwards [isOpen_Ioi.mem_nhds hgt] with z hz
                  rw [if_pos (le_of_lt hz), if_pos (le_of_lt hgt)]
              rw [hev.deriv_eq, deriv_const]
            · simp only [hr, ↓reduceIte, deriv_const]
          simp_rw [hzero, tsum_zero] at hd; exact hd
        have hMm_d : HasDerivAt (fun z => ∑' n, t n z) 0 x := by
          have hd := (hNm_c x hx_not_Nm hxI).2
          have hzero : ∀ n, deriv (t n) x = 0 := fun n => by
            dsimp only [t]
            by_cases hr : isGapRep K c d n
            · simp only [hr, ↓reduceIte]
              have hne : x ≠ gapEndR K n := fun heq =>
                hx_not_Eend (Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inr heq⟩))
              have hev : Filter.EventuallyEq (𝓝 x)
                  (fun z => if gapEndR K n ≤ z then TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) else 0)
                  (fun _ => if gapEndR K n ≤ x then TINT_DEF_00055_osc F (gapEndL K n) (gapEndR K n) else 0) := by
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · filter_upwards [isOpen_Iio.mem_nhds hlt] with z hz
                  rw [if_neg (not_le_of_gt hz), if_neg (not_le_of_gt hlt)]
                · filter_upwards [isOpen_Ioi.mem_nhds hgt] with z hz
                  rw [if_pos (le_of_lt hz), if_pos (le_of_lt hgt)]
              rw [hev.deriv_eq, deriv_const]
            · simp only [hr, ↓reduceIte, deriv_const]
          simp_rw [hzero, tsum_zero] at hd; exact hd
        refine ⟨L, ?_⟩
        rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hFL) (ε / 2) (half_pos hε)
        obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hMp_d) (ε / 4) (by positivity)
        obtain ⟨δ₃, hδ₃, h3⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hMm_d) (ε / 4) (by positivity)
        let δ := min (min (x - c) (d - x)) (min δ₁ (min δ₂ δ₃))
        refine ⟨δ, lt_min (lt_min (sub_pos.mpr hx_Ioo.1) (sub_pos.mpr hx_Ioo.2)) (lt_min hδ₁ (lt_min hδ₂ hδ₃)),
          fun y hy hdist => ?_⟩
        have hy_ne : y ≠ x := hy
        have hy_Ioo : y ∈ Set.Ioo c d := by
          rw [Real.dist_eq, abs_lt] at hdist
          have h1' : δ ≤ x - c := le_trans (min_le_left _ _) (min_le_left _ _)
          have h2' : δ ≤ d - x := le_trans (min_le_left _ _) (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        have hF_x : interpK K c d F x = F x := interpK_eq_on_K hxK
        have hd1 := h1 hy (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
        have hd2 := h2 hy (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
        have hd3 := h3 hy (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
        rw [Real.dist_eq] at hd1 hd2 hd3 ⊢
        by_cases hyK : y ∈ K
        · have hF_y : interpK K c d F y = F y := interpK_eq_on_K hyK
          change |(y - x)⁻¹ * (F y - F x) - L| < ε
          rw [← hF_x, ← hF_y]
          exact lt_of_lt_of_le hd1 (by linarith)
        · obtain ⟨n, hrep, hyg, _, _⟩ := hgp.2.2 y ⟨hy_Ioo, hyK⟩
          have hp := hgp.1 n hrep
          set α := gapEndL K n; set β := gapEndR K n
          have hFy_diff : |F y - interpK K c d F y| ≤ 2 * TINT_DEF_00055_osc F α β := by
            have h1' : |F y - F α| ≤ TINT_DEF_00055_osc F α β :=
              abs_sub_le_osc hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
                ⟨le_rfl, le_of_lt hp.2.2.2.1⟩ ⟨le_of_lt hyg.1, le_of_lt hyg.2⟩
            have h2' : |interpK K c d F y - F α| ≤ TINT_DEF_00055_osc F α β := by
              rw [interpK_on_gap hK_closed hcK hdK hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2 ⟨le_of_lt hyg.1, le_of_lt hyg.2⟩,
                  add_sub_cancel_left, abs_mul, abs_div, abs_of_pos (sub_pos.mpr hp.2.2.2.1),
                  abs_of_pos (sub_pos.mpr hyg.1)]
              have hle1 : (y - α) / (β - α) ≤ 1 := (div_le_one (sub_pos.mpr hp.2.2.2.1)).mpr (by linarith [hyg.2])
              calc |F β - F α| / (β - α) * (y - α)
                  = |F β - F α| * ((y - α) / (β - α)) := by ring
                _ ≤ |F β - F α| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
                _ = |F β - F α| := mul_one _
                _ ≤ TINT_DEF_00055_osc F α β :=
                    abs_sub_le_osc hF (hK_sub hp.1).1 (le_of_lt hp.2.2.2.1) (hK_sub hp.2.1).2
                      ⟨le_rfl, le_of_lt hp.2.2.2.1⟩ ⟨le_of_lt hp.2.2.2.1, le_rfl⟩
            have htri : |F y - interpK K c d F y| ≤ |F y - F α| + |interpK K c d F y - F α| := by
              have : F y - interpK K c d F y = (F y - F α) - (interpK K c d F y - F α) := by ring
              rw [this]; exact abs_sub _ _
            linarith
          have htri_sl : |(y - x)⁻¹ * (F y - F x) - L| ≤
              |(y - x)⁻¹ * (interpK K c d F y - interpK K c d F x) - L| +
              |F y - interpK K c d F y| / |y - x| := by
            have hrew : (y - x)⁻¹ * (F y - F x) - L =
                ((y - x)⁻¹ * (interpK K c d F y - interpK K c d F x) - L) +
                (y - x)⁻¹ * (F y - interpK K c d F y) := by rw [hF_x]; ring
            rw [hrew]
            calc |((y - x)⁻¹ * (interpK K c d F y - interpK K c d F x) - L) +
                    (y - x)⁻¹ * (F y - interpK K c d F y)|
                ≤ |(y - x)⁻¹ * (interpK K c d F y - interpK K c d F x) - L| +
                    |(y - x)⁻¹ * (F y - interpK K c d F y)| := abs_add_le _ _
              _ = |(y - x)⁻¹ * (interpK K c d F y - interpK K c d F x) - L| +
                    |F y - interpK K c d F y| / |y - x| := by
                  rw [abs_mul, abs_inv, div_eq_inv_mul]
          rcases lt_or_gt_of_ne hy_ne with hylt | hygt
          · have hβ_lt_x : β < x := by
              have hle : β ≤ x := by
                by_contra hgt; push Not at hgt
                exact (hp.2.2.2.2.2 ⟨lt_trans hyg.1 hylt, hgt⟩).2 hxK
              exact lt_of_le_of_ne hle (fun heq => hx_not_Eend (Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inr heq.symm⟩)))
            have hjump : TINT_DEF_00055_osc F α β ≤ (∑' k, t k x) - (∑' k, t k y) := by
              have htsub : (∑' k, t k x) - (∑' k, t k y) = ∑' k, (t k x - t k y) :=
                ((ht_sum x hxI).tsum_sub (ht_sum y ⟨le_of_lt hy_Ioo.1, le_of_lt hy_Ioo.2⟩)).symm
              rw [htsub]
              have hnn_d : ∀ k, 0 ≤ t k x - t k y := fun k =>
                sub_nonneg.mpr (ht_mono k ⟨le_of_lt hy_Ioo.1, le_of_lt hy_Ioo.2⟩ hxI (le_of_lt hylt))
              have hle_n := ((ht_sum x hxI).sub (ht_sum y ⟨le_of_lt hy_Ioo.1, le_of_lt hy_Ioo.2⟩)).le_tsum n (fun k _ => hnn_d k)
              have hval_n : t n x - t n y = TINT_DEF_00055_osc F α β := by
                dsimp only [t]; rw [if_pos hrep, if_pos hrep]
                change (if β ≤ x then TINT_DEF_00055_osc F α β else 0) -
                    (if β ≤ y then TINT_DEF_00055_osc F α β else 0) = TINT_DEF_00055_osc F α β
                rw [if_pos (le_of_lt hβ_lt_x), if_neg (not_le_of_gt hyg.2), sub_zero]
              linarith
            have hMm_sl : ((∑' k, t k x) - (∑' k, t k y)) / (x - y) < ε / 4 := by
              change |(y - x)⁻¹ * ((∑' k, t k y) - (∑' k, t k x)) - 0| < ε / 4 at hd3
              rw [sub_zero] at hd3
              have hrew : (y - x)⁻¹ * ((∑' k, t k y) - (∑' k, t k x)) =
                  ((∑' k, t k x) - (∑' k, t k y)) / (x - y) := by
                have hne1 : x - y ≠ 0 := ne_of_gt (sub_pos.mpr hylt)
                have hne2 : y - x ≠ 0 := ne_of_lt (sub_neg.mpr hylt)
                field_simp [hne1, hne2]; ring
              rw [hrew] at hd3
              exact lt_of_le_of_lt (le_abs_self _) hd3
            have hdiv_le : |F y - interpK K c d F y| / |y - x| ≤
                2 * (((∑' k, t k x) - (∑' k, t k y)) / (x - y)) := by
              rw [abs_of_neg (sub_neg.mpr hylt), show -(y - x) = x - y by ring]
              have h1' : |F y - interpK K c d F y| / (x - y) ≤ (2 * TINT_DEF_00055_osc F α β) / (x - y) :=
                div_le_div_of_nonneg_right hFy_diff (sub_nonneg.mpr (le_of_lt hylt))
              have h2' : (2 * TINT_DEF_00055_osc F α β) / (x - y) ≤
                  (2 * ((∑' k, t k x) - (∑' k, t k y))) / (x - y) :=
                div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr (le_of_lt hylt))
              linarith [show (2 * ((∑' k, t k x) - (∑' k, t k y))) / (x - y) =
                2 * (((∑' k, t k x) - (∑' k, t k y)) / (x - y)) by ring]
            change |(y - x)⁻¹ * (F y - F x) - L| < ε
            change |(y - x)⁻¹ * (interpK K c d F y - interpK K c d F x) - L| < ε / 2 at hd1
            linarith
          · have hx_lt_α : x < α := by
              have hle : x ≤ α := by
                by_contra hgt; push Not at hgt
                exact (hp.2.2.2.2.2 ⟨hgt, lt_trans hygt hyg.2⟩).2 hxK
              exact lt_of_le_of_ne hle (fun heq => hx_not_Eend (Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inl heq⟩)))
            have hjump : TINT_DEF_00055_osc F α β ≤ (∑' k, s k y) - (∑' k, s k x) := by
              have htsub : (∑' k, s k y) - (∑' k, s k x) = ∑' k, (s k y - s k x) :=
                ((hs_sum y ⟨le_of_lt hy_Ioo.1, le_of_lt hy_Ioo.2⟩).tsum_sub (hs_sum x hxI)).symm
              rw [htsub]
              have hnn_d : ∀ k, 0 ≤ s k y - s k x := fun k =>
                sub_nonneg.mpr (hs_mono k hxI ⟨le_of_lt hy_Ioo.1, le_of_lt hy_Ioo.2⟩ (le_of_lt hygt))
              have hle_n := ((hs_sum y ⟨le_of_lt hy_Ioo.1, le_of_lt hy_Ioo.2⟩).sub (hs_sum x hxI)).le_tsum n (fun k _ => hnn_d k)
              have hval_n : s n y - s n x = TINT_DEF_00055_osc F α β := by
                dsimp only [s]; rw [if_pos hrep, if_pos hrep]
                change (if α ≤ y then TINT_DEF_00055_osc F α β else 0) -
                    (if α ≤ x then TINT_DEF_00055_osc F α β else 0) = TINT_DEF_00055_osc F α β
                rw [if_pos (le_of_lt hyg.1), if_neg (not_le_of_gt hx_lt_α), sub_zero]
              linarith
            have hMp_sl : ((∑' k, s k y) - (∑' k, s k x)) / (y - x) < ε / 4 := by
              change |(y - x)⁻¹ * ((∑' k, s k y) - (∑' k, s k x)) - 0| < ε / 4 at hd2
              rw [sub_zero, ← div_eq_inv_mul] at hd2
              exact lt_of_le_of_lt (le_abs_self _) hd2
            have hdiv_le : |F y - interpK K c d F y| / |y - x| ≤
                2 * (((∑' k, s k y) - (∑' k, s k x)) / (y - x)) := by
              rw [abs_of_pos (sub_pos.mpr hygt)]
              have h1' : |F y - interpK K c d F y| / (y - x) ≤ (2 * TINT_DEF_00055_osc F α β) / (y - x) :=
                div_le_div_of_nonneg_right hFy_diff (sub_nonneg.mpr (le_of_lt hygt))
              have h2' : (2 * TINT_DEF_00055_osc F α β) / (y - x) ≤
                  (2 * ((∑' k, s k y) - (∑' k, s k x))) / (y - x) :=
                div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr (le_of_lt hygt))
              linarith [show (2 * ((∑' k, s k y) - (∑' k, s k x))) / (y - x) =
                2 * (((∑' k, s k y) - (∑' k, s k x)) / (y - x)) by ring]
            change |(y - x)⁻¹ * (F y - F x) - L| < ε
            change |(y - x)⁻¹ * (interpK K c d F y - interpK K c d F x) - L| < ε / 2 at hd1
            linarith
  · have hKe : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    refine ⟨fun Z hZ _ => ?_, ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty,
      fun x _ hxK => by rw [hKe] at hxK; exact False.elim hxK⟩⟩
    have hZe : Z = ∅ := Set.subset_eq_empty hZ hKe
    rw [hZe, Set.image_empty, TINT_DEF_00022_lebesgueOuter1D.empty]

/-- `TINT-LEM-00020` Parte (1) (`choice-use: AC_omega`): teorema de Banach–Zarecki restringido
en cerrados `K ⊆ [a, b]`, y consecuencias para `ACG_*([a, b])` (propiedad `(N)` de Lusin y
diferenciabilidad `λ₁`-c.t.p. en `[a, b]`). -/
theorem TINT_LEM_00020_banach_zarecki_restricted {a b : ℝ} (hab : a < b) (F : ℝ → ℝ) :
    (∀ K : Set ℝ, K ⊆ Set.Icc a b → IsClosed K → ContinuousOn F (Set.Icc a b) →
      TINT_DEF_00055_VBStar a b K F →
      (∀ Z : Set ℝ, Z ⊆ K → TINT_DEF_00022_lebesgueOuter1D Z = 0 →
        TINT_DEF_00022_lebesgueOuter1D (F '' Z) = 0) →
      TINT_DEF_00055_ACStar a b K F) ∧
    (TINT_DEF_00055_ACGStar a b F →
      TINT_DEF_00045_HasLusinN a b F ∧
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → ∃ L : ℝ, HasDerivAt F L x)) := by
  constructor
  · intro K hK_sub hK_closed hF hVB hNK
    by_cases hKne : K.Nonempty
    · have hK_bddB : BddBelow K := ⟨a, fun _ hx => (hK_sub hx).1⟩
      have hK_bddA : BddAbove K := ⟨b, fun _ hx => (hK_sub hx).2⟩
      let c := sInf K; let d := sSup K
      have hcK : c ∈ K := hK_closed.csInf_mem hKne hK_bddB
      have hdK : d ∈ K := hK_closed.csSup_mem hKne hK_bddA
      have hcd_le : c ≤ d := le_trans (csInf_le hK_bddB hcK) (le_csSup hK_bddA hcK)
      rcases eq_or_lt_of_le hcd_le with hcd_eq | hcd_lt
      · intro ε hε; refine ⟨1, zero_lt_one, fun p u v hI _ _ => ?_⟩
        cases p with
        | zero => simp [hε]
        | succ m =>
          exfalso
          have hu : u 0 = c := le_antisymm
            (by have := le_csSup hK_bddA (hI 0).2.2.2.1; change u 0 ≤ d at this; linarith)
            (csInf_le hK_bddB (hI 0).2.2.2.1)
          have hv : v 0 = c := le_antisymm
            (by have := le_csSup hK_bddA (hI 0).2.2.2.2; change v 0 ≤ d at this; linarith)
            (csInf_le hK_bddB (hI 0).2.2.2.2)
          linarith [(hI 0).2.1]
      · have hcont_t := interpK_continuousOn hK_sub hK_closed hcK hdK hF
        have hbv_t := interpK_isBV hcd_lt hK_sub hK_closed hcK hdK hF hVB
        have hN_t := interpK_lusinN hK_closed hcK hdK hNK
        have hAC_t := (TINT_THM_00055_banach_zarecki hcd_lt (interpK K c d F)).mpr ⟨hcont_t, hbv_t, hN_t⟩
        exact acStar_of_interpK_isAC hK_sub hK_closed hcK hdK
          (fun x hx => ⟨csInf_le hK_bddB hx, le_csSup hK_bddA hx⟩) hF hVB hAC_t
    · intro ε hε; refine ⟨1, zero_lt_one, fun p u v hI _ _ => ?_⟩
      cases p with
      | zero => simp [hε]
      | succ m => exfalso; exact hKne ⟨u 0, (hI 0).2.2.2.1⟩
  · rintro ⟨hF, E, hcov, hE⟩
    let K : ℕ → Set ℝ := fun k => closure (E k) ∩ Set.Icc a b
    have hK_props : ∀ k, K k ⊆ Set.Icc a b ∧ IsClosed (K k) ∧ TINT_DEF_00055_ACStar a b (K k) F := fun k =>
      ⟨Set.inter_subset_right, isClosed_closure.inter isClosed_Icc,
       (TINT_LEM_00019_acStar_closure hab (hE k).1 hF).2 (hE k).2⟩
    have hEach := fun k => acStar_closed_lusinN_and_diff_ae hab (hK_props k).1 (hK_props k).2.1 hF (hK_props k).2.2
    constructor
    · intro Z hZsub hZ0
      have hZ_cov : Z ⊆ ⋃ k : ℕ, (Z ∩ K k) := fun x hx => by
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov (hZsub hx))
        exact Set.mem_iUnion.mpr ⟨k, hx, subset_closure hxk, hZsub hx⟩
      refine le_antisymm ?_ (zero_le _)
      calc TINT_DEF_00022_lebesgueOuter1D (F '' Z)
          ≤ TINT_DEF_00022_lebesgueOuter1D (⋃ k, F '' (Z ∩ K k)) := by
            rw [← Set.image_iUnion]; exact TINT_DEF_00022_lebesgueOuter1D.mono (Set.image_mono hZ_cov)
        _ = 0 := lebesgueOuter1D_iUnion_zero_gu fun k =>
            (hEach k).1 (Z ∩ K k) Set.inter_subset_right
              (le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left) (le_of_eq hZ0)) (zero_le _))
    · choose Nk hNk_m hNk_0 hNk_c using fun k => (hEach k).2
      have hU_m : (⋃ k, Nk k) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        TINT_DEF_00022_lebesgueSigma1D.iUnion_mem Nk hNk_m
      have hU_0 : TINT_DEF_00022_lebesgueMeasure1D (⋃ k, Nk k) = 0 :=
        lebesgueOuter1D_iUnion_zero_gu hNk_0
      refine ⟨⋃ k, Nk k, hU_m, hU_0, fun x hxU hxI => ?_⟩
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hxI)
      exact hNk_c k x (fun h => hxU (Set.mem_iUnion.mpr ⟨k, h⟩)) ⟨subset_closure hxk, hxI⟩

/-- Auxiliar unilateral derecho para `TINT-LEM-00020` Parte (2): vía radio determinista `d(t)`
y Vitali `5r` (`TINT-COR-00015`, `AC_omega`). -/
private lemma hk_primitive_lusin_N_right {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f) {Z : Set ℝ}
    (hZsub : Z ⊆ Set.Icc a b) (hZ0 : TINT_DEF_00022_lebesgueOuter1D Z = 0) :
    let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
    TINT_DEF_00022_lebesgueOuter1D
      (F '' { t ∈ Z | ∀ η : ℝ, 0 < η → ∃ s ∈ Set.Icc a b, t < s ∧ s < t + η ∧ F s ≠ F t }) = 0 := by
  classical
  intro F
  have hF_cont : ContinuousOn F (Set.Icc a b) := (TINT_THM_00069_indef_continuous_and_ftc1_cont hab hf).1
  have hF_diff : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      F v - F u = TINT_DEF_00054_hkIntegral u v f := fun {u v} hau huv hvb => by
    have hadd := TINT_PRO_00063_add_le (TINT_PRO_00063_subinterval hf le_rfl (le_trans hau huv) hvb) hau huv
    dsimp only [F]; linarith
  let Zpos := { t ∈ Z | ∀ η : ℝ, 0 < η → ∃ s ∈ Set.Icc a b, t < s ∧ s < t + η ∧ F s ≠ F t }
  let Zk : ℕ → Set ℝ := fun k => { t ∈ Zpos | |f t| < (k : ℝ) + 1 }
  have hcov : Zpos ⊆ ⋃ k : ℕ, Zk k := fun t ht => by
    obtain ⟨k, hk⟩ := exists_nat_gt |f t|
    exact Set.mem_iUnion.mpr ⟨k, ht, by linarith⟩
  suffices hEach : ∀ k : ℕ, TINT_DEF_00022_lebesgueOuter1D (F '' Zk k) = 0 by
    refine le_antisymm ?_ (zero_le _)
    calc TINT_DEF_00022_lebesgueOuter1D (F '' Zpos)
        ≤ TINT_DEF_00022_lebesgueOuter1D (⋃ k, F '' Zk k) := by
          rw [← Set.image_iUnion]; exact TINT_DEF_00022_lebesgueOuter1D.mono (Set.image_mono hcov)
      _ = 0 := lebesgueOuter1D_iUnion_zero_gu hEach
  intro k
  have hle_eps : ∀ ε : ℝ, 0 < ε → TINT_DEF_00022_lebesgueOuter1D (F '' Zk k) ≤ ofReal (5 * ε) := by
    intro ε hε
    have hspec := TINT_DEF_00054_hkIntegral_spec hf
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab] at hspec
    obtain ⟨δ₀, hδ₀_gauge, hδ₀_spec⟩ := hspec (ε / 8) (by positivity)
    have hZk0 : TINT_DEF_00022_lebesgueOuter1D (Zk k) = 0 :=
      le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono (fun _ h => h.1.1)) (le_of_eq hZ0)) (zero_le _)
    obtain ⟨U, hU_open, hZk_U, hU_lt⟩ := lebesgue1D_open_cover_of_finite
      (ε := ε / (4 * ((k : ℝ) + 1))) (by positivity) (by rw [hZk0]; exact finite_lt_posInf 0 le_rfl)
    rw [hZk0, zero_add] at hU_lt
    -- Radio determinista d(t) := (1/2) sup {r ∈ (0, 1] : (t - r, t + r) ⊆ U} sin AC pleno
    let radSet : ℝ → Set ℝ := fun t => { r : ℝ | 0 < r ∧ r ≤ 1 ∧ Set.Ioo (t - r) (t + r) ⊆ U }
    let dDet : ℝ → ℝ := fun t => (1 / 2 : ℝ) * sSup (radSet t)
    have hdDet_props : ∀ t ∈ Zk k, 0 < dDet t ∧ Set.Ioo (t - dDet t) (t + dDet t) ⊆ U := by
      intro t ht
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU_open t (hZk_U ht)
      let r₁ := min r₀ 1
      have hr₁_mem : r₁ ∈ radSet t :=
        ⟨lt_min hr₀ zero_lt_one, min_le_right _ _, fun x hx =>
          hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1, min_le_left r₀ 1], by linarith [hx.2, min_le_left r₀ 1]⟩)⟩
      have hbdd : BddAbove (radSet t) := ⟨1, fun _ h => h.2.1⟩
      have hpos : 0 < dDet t := by
        have := le_csSup hbdd hr₁_mem
        dsimp only [dDet]; linarith [lt_min hr₀ zero_lt_one]
      have hlt_sup : dDet t < sSup (radSet t) := by dsimp only [dDet] at hpos ⊢; linarith
      obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup ⟨r₁, hr₁_mem⟩ hlt_sup
      exact ⟨hpos, fun x hx => hr_mem.2.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    let δ : ℝ → ℝ := fun t => if t ∈ Zk k then min (δ₀ t) (dDet t) else δ₀ t
    let ℱ : Set ((Fin 1 → ℝ) × ℝ) :=
      { p | ∃ t ∈ Zk k, ∃ u : ℝ, t < u ∧ u < min b (t + δ t) ∧
          p.1 = (fun _ : Fin 1 => F t) ∧ p.2 = |F u - F t| ∧ 0 < p.2 ∧ p.2 < 1 / 5 ∧
          ∀ s ∈ Set.Ico t u, |F s - F t| < p.2 }
    -- Todo t ∈ Zk k produce una bola centrada en F t perteneciente a ℱ
    have hball_of_mem : ∀ t ∈ Zk k, ∃ p ∈ ℱ,
        TINT_DEF_00022_embed1D (F t) ∈ TINT_DEF_00039_euclidBall p.1 p.2 := by
      intro t ht
      have htI : t ∈ Set.Icc a b := hZsub ht.1.1
      have ht_lt_b : t < b := by
        obtain ⟨s₀, hs₀I, hts₀, _, _⟩ := ht.1.2 1 zero_lt_one
        exact lt_of_lt_of_le hts₀ hs₀I.2
      have hδt_pos : 0 < δ t := by
        dsimp only [δ]; rw [if_pos ht]; exact lt_min (hδ₀_gauge t htI) (hdDet_props t ht).1
      obtain ⟨η₁, hη₁, hcont_t⟩ := Metric.continuousWithinAt_iff.mp (hF_cont t htI) (1 / 5) (by norm_num)
      let η := min (δ t) (min η₁ (b - t))
      have hη_pos : 0 < η := lt_min hδt_pos (lt_min hη₁ (sub_pos.mpr ht_lt_b))
      obtain ⟨u₀, hu₀I, htu₀, hu₀_lt, hFne⟩ := ht.1.2 η hη_pos
      have hr_pos : 0 < |F u₀ - F t| := abs_pos.mpr (sub_ne_zero.mpr hFne)
      have hr_lt : |F u₀ - F t| < 1 / 5 := by
        have hd : dist u₀ t < η₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htu₀)]
          exact lt_of_lt_of_le (by linarith) (le_trans (min_le_right _ _) (min_le_left _ _))
        have h := hcont_t hu₀I hd; rwa [Real.dist_eq] at h
      let r := |F u₀ - F t|
      let Tset : Set ℝ := { s ∈ Set.Icc t u₀ | |F s - F t| = r }
      have hT_closed : IsClosed Tset := by
        have hF_sub : ContinuousOn (fun s => |F s - F t|) (Set.Icc t u₀) :=
          ((hF_cont.mono (fun s hs => ⟨le_trans htI.1 hs.1, le_trans hs.2 hu₀I.2⟩)).sub continuousOn_const).abs
        exact hF_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      let u := sInf Tset
      have hu_mem : u ∈ Tset := hT_closed.csInf_mem ⟨u₀, ⟨le_of_lt htu₀, le_rfl⟩, rfl⟩ ⟨t, fun _ h => h.1.1⟩
      have htu : t < u := lt_of_le_of_ne hu_mem.1.1 (fun heq => by
        have h0 := hu_mem.2; rw [← heq, sub_self, abs_zero] at h0; linarith)
      have hu_lt_min : u < min b (t + δ t) := by
        refine lt_min ?_ ?_
        · have h1 : u₀ - t < b - t := lt_of_lt_of_le (by linarith) (le_trans (min_le_right _ _) (min_le_right _ _))
          linarith [hu_mem.1.2]
        · have h1 : u₀ - t < δ t := lt_of_lt_of_le (by linarith) (min_le_left _ _)
          linarith [hu_mem.1.2]
      have hstrict : ∀ s ∈ Set.Ico t u, |F s - F t| < r := by
        intro s hs
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hs_mem : s ∈ Tset := ⟨⟨hs.1, le_trans (le_of_lt hs.2) hu_mem.1.2⟩, heq.symm⟩
          linarith [csInf_le ⟨t, fun _ h => h.1.1⟩ hs_mem, hs.2]
        · -- Por TVI en [t, s], como |F t - F t| = 0 < r < |F s - F t|, existe w ∈ [t, s] con |F w - F t| = r
          have hcont_ts : ContinuousOn (fun w => |F w - F t|) (Set.Icc t s) :=
            ((hF_cont.mono (fun w hw => ⟨le_trans htI.1 hw.1, le_trans hw.2 (le_trans (le_of_lt hs.2) (le_trans hu_mem.1.2 hu₀I.2))⟩)).sub continuousOn_const).abs
          have hr_in : r ∈ Set.Icc (|F t - F t|) (|F s - F t|) := ⟨by rw [sub_self, abs_zero]; exact le_of_lt hr_pos, le_of_lt hgt⟩
          obtain ⟨w, hwI, hwr⟩ := intermediate_value_Icc hs.1 hcont_ts hr_in
          have hw_mem : w ∈ Tset := ⟨⟨hwI.1, le_trans hwI.2 (le_trans (le_of_lt hs.2) hu_mem.1.2)⟩, hwr⟩
          linarith [csInf_le ⟨t, fun _ h => h.1.1⟩ hw_mem, hwI.2, hs.2]
      refine ⟨((fun _ : Fin 1 => F t), r), ⟨t, ht, u, htu, hu_lt_min, rfl, hu_mem.2.symm, hr_pos, hr_lt, hstrict⟩, ?_⟩
      show TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D (F t)) (fun _ : Fin 1 => F t) < r
      have heq1 : TINT_DEF_00022_embed1D (F t) = (fun _ : Fin 1 => F t) := funext fun i => by fin_cases i; rfl
      rw [heq1, euclidDist_self]; exact hr_pos
    by_cases hZk_ne : (Zk k).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hZk_ne
      obtain ⟨p₀, hp₀, _⟩ := hball_of_mem t₀ ht₀
      -- Vitali 5r para familias arbitrarias (TINT-COR-00015, AC_omega)
      obtain ⟨J, sel, hsel_mem, hJ_disj, hJ_cov⟩ :=
        TINT_COR_00015_vitali_arbitrary_5r (n := 1) ℱ ⟨p₀, hp₀⟩ (1 / 5)
          (fun p hp => by rcases hp with ⟨_, _, _, _, _, _, _, hpos, _, _⟩; exact hpos)
          (fun p hp => by rcases hp with ⟨_, _, _, _, _, _, _, _, hlt, _⟩; exact le_of_lt hlt)
      -- Por elección numerable (j ∈ J ⊆ ℕ), extraer el testigo (t_j, u_j) de cada sel j
      have hex_wit : ∀ j : ℕ, j ∈ J → ∃ t u : ℝ, t ∈ Zk k ∧ t < u ∧ u < min b (t + δ t) ∧
          (sel j).1 = (fun _ : Fin 1 => F t) ∧ (sel j).2 = |F u - F t| ∧
          ∀ s ∈ Set.Ico t u, |F s - F t| < (sel j).2 := fun j hj => by
        obtain ⟨t, ht, u, htu, hu_lt, hc1, hr1, _, _, hstr⟩ := hsel_mem j hj
        exact ⟨t, u, ht, htu, hu_lt, hc1, hr1, hstr⟩
      let tj : ℕ → ℝ := fun j => if h : j ∈ J then (hex_wit j h).choose else a
      let uj : ℕ → ℝ := fun j => if h : j ∈ J then (hex_wit j h).choose_spec.choose else a
      have hwit_spec : ∀ j ∈ J, tj j ∈ Zk k ∧ tj j < uj j ∧ uj j < min b (tj j + δ (tj j)) ∧
          (sel j).1 = (fun _ : Fin 1 => F (tj j)) ∧ (sel j).2 = |F (uj j) - F (tj j)| ∧
          ∀ s ∈ Set.Ico (tj j) (uj j), |F s - F (tj j)| < (sel j).2 := fun j hj => by
        dsimp only [tj, uj]; rw [dif_pos hj, dif_pos hj]
        exact (hex_wit j hj).choose_spec.choose_spec
      -- Disjunción de las bolas implica disjunción de los intervalos [t_j, u_j)
      have hIco_disj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Set.Ico (tj i) (uj i)) (Set.Ico (tj j) (uj j)) := by
        intro i hi j hj hne
        rw [Set.disjoint_left]
        intro s hsi hsj
        have hwi := hwit_spec i hi
        have hwj := hwit_spec j hj
        have h1 : TINT_DEF_00022_embed1D (F s) ∈ TINT_DEF_00039_euclidBall (sel i).1 (sel i).2 := by
          show TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D (F s)) (sel i).1 < (sel i).2
          rw [hwi.2.2.2.1]
          have hdist : TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D (F s)) (fun _ : Fin 1 => F (tj i)) = |F s - F (tj i)| := by
            unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm TINT_DEF_00022_embed1D
            simp [Finset.univ_unique, Fin.default_eq_zero, Real.sqrt_sq_eq_abs]
          rw [hdist]; exact hwi.2.2.2.2.2 s hsi
        have h2 : TINT_DEF_00022_embed1D (F s) ∈ TINT_DEF_00039_euclidBall (sel j).1 (sel j).2 := by
          show TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D (F s)) (sel j).1 < (sel j).2
          rw [hwj.2.2.2.1]
          have hdist : TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D (F s)) (fun _ : Fin 1 => F (tj j)) = |F s - F (tj j)| := by
            unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm TINT_DEF_00022_embed1D
            simp [Finset.univ_unique, Fin.default_eq_zero, Real.sqrt_sq_eq_abs]
          rw [hdist]; exact hwj.2.2.2.2.2 s hsj
        exact Set.disjoint_left.mp (hJ_disj i hi j hj hne) h1 h2
      -- Para toda subfamilia finita S ⊆ J, ∑_{j ∈ S} (sel j).2 ≤ ε / 2
      have hfin_r : ∀ S : Finset ℕ, (∀ j ∈ S, j ∈ J) → ∑ j ∈ S, (sel j).2 ≤ ε / 2 := by
        intro S hSJ
        let eqS : Fin S.card ≃ { j : ℕ // j ∈ S } := (Fintype.equivFinOfCardEq (by simp)).symm
        let Q : TINT_DEF_00053_TaggedSubpartition a b :=
          { m := S.card
            u := fun r => tj (eqS r).1
            v := fun r => uj (eqS r).1
            ξ := fun r => tj (eqS r).1
            left_ge := fun r => (hZsub (hwit_spec _ (hSJ _ (eqS r).2)).1.1.1).1
            lt_right := fun r => (hwit_spec _ (hSJ _ (eqS r).2)).2.1
            right_le := fun r => le_of_lt (lt_of_lt_of_le (hwit_spec _ (hSJ _ (eqS r).2)).2.2.1 (min_le_left _ _))
            tag_mem := fun r => ⟨le_rfl, le_of_lt (hwit_spec _ (hSJ _ (eqS r).2)).2.1⟩
            disjoint_Ioo := fun r₁ r₂ hne => (hIco_disj _ (hSJ _ (eqS r₁).2) _ (hSJ _ (eqS r₂).2)
              (fun h => hne (eqS.injective (Subtype.ext h)))).mono Set.Ioo_subset_Ico_self Set.Ioo_subset_Ico_self }
        have hQ_fine : TINT_DEF_00053_IsDeltaFineSub δ₀ Q := fun r => by
          have hw := hwit_spec (eqS r).1 (hSJ _ (eqS r).2)
          have hδ_le : δ (tj (eqS r).1) ≤ δ₀ (tj (eqS r).1) := by
            dsimp only [δ]; rw [if_pos hw.1]; exact min_le_left _ _
          have hδ0_pos := hδ₀_gauge (tj (eqS r).1) (hZsub hw.1.1.1)
          have hu_lt : uj (eqS r).1 < tj (eqS r).1 + δ (tj (eqS r).1) := lt_of_lt_of_le hw.2.2.1 (min_le_right _ _)
          dsimp only [Q]; exact ⟨by linarith, by linarith⟩
        have hHS := (TINT_LEM_00018_henstock_saks hab (TINT_DEF_00054_hkIntegral_spec hf)
          (by positivity : 0 < ε / 8) hδ₀_gauge hδ₀_spec Q hQ_fine).2
        -- Suma de longitudes de (t_j, u_j) ≤ λ₁(U) < ε / (4(k + 1))
        have hlen_U : ∑ j ∈ S, (uj j - tj j) < ε / (4 * ((k : ℝ) + 1)) := by
          have hdisj_S : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Set.Ioo (tj i) (uj i)) (Set.Ioo (tj j) (uj j)) :=
            fun i hi j hj hne => (hIco_disj i (hSJ i hi) j (hSJ j hj) hne).mono Set.Ioo_subset_Ico_self Set.Ioo_subset_Ico_self
          have hsub_U : (⋃ j ∈ S, Set.Ioo (tj j) (uj j)) ⊆ U := by
            rintro x hx
            obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
            have hw := hwit_spec j (hSJ j hj)
            have hδ_d : δ (tj j) ≤ dDet (tj j) := by dsimp only [δ]; rw [if_pos hw.1]; exact min_le_right _ _
            have hd := (hdDet_props (tj j) hw.1).2
            have hu_lt : uj j < tj j + δ (tj j) := lt_of_lt_of_le hw.2.2.1 (min_le_right _ _)
            exact hd ⟨by linarith [hxj.1, (hdDet_props (tj j) hw.1).1], by linarith [hxj.2]⟩
          have hmeas_bi := (lebesgue1D_measure_biUnion_finset S (fun j => Set.Ioo (tj j) (uj j))
            (fun j hj => (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hwit_spec j (hSJ j hj)).2.1)).1) hdisj_S).2
          have hsum_nn : ∑ j ∈ S, TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (tj j) (uj j)) =
              ofReal (∑ j ∈ S, (uj j - tj j)) := by
            have h1 : ∀ T : Finset ℕ, (∀ j ∈ T, j ∈ J) →
                ∑ j ∈ T, TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (tj j) (uj j)) =
                ofReal (∑ j ∈ T, (uj j - tj j)) := fun T hT => by
              induction T using Finset.induction_on with
              | empty => simp; rfl
              | @insert j T hj ih =>
                have hjJ := hT j (Finset.mem_insert_self j T)
                have hlt := (hwit_spec j hjJ).2.1
                rw [Finset.sum_insert hj, Finset.sum_insert hj, ih (fun i hi => hT i (Finset.mem_insert_of_mem hi)),
                    (lebesgue1D_Ioo_mem_and_vol (le_of_lt hlt)).2,
                    ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt hlt)),
                    ofReal_of_nonneg (Finset.sum_nonneg fun i hi => sub_nonneg.mpr (le_of_lt (hwit_spec i (hT i (Finset.mem_insert_of_mem hi))).2.1)),
                    ofReal_of_nonneg (add_nonneg (sub_nonneg.mpr (le_of_lt hlt))
                      (Finset.sum_nonneg fun i hi => sub_nonneg.mpr (le_of_lt (hwit_spec i (hT i (Finset.mem_insert_of_mem hi))).2.1)))]
                rfl
            exact h1 S hSJ
          have hlt_nn : ofReal (∑ j ∈ S, (uj j - tj j)) < ofReal (ε / (4 * ((k : ℝ) + 1))) := by
            rw [← hsum_nn, ← hmeas_bi]
            exact lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono hsub_U) hU_lt
          rw [ofReal_of_nonneg (Finset.sum_nonneg fun j hj => sub_nonneg.mpr (le_of_lt (hwit_spec j (hSJ j hj)).2.1)),
              ofReal_of_nonneg (by positivity : 0 ≤ ε / (4 * ((k : ℝ) + 1)))] at hlt_nn
          exact hlt_nn
        have hrew_HS : ∑ r : Fin Q.m, |f (Q.ξ r) * (Q.v r - Q.u r) - TINT_DEF_00054_hkIntegral (Q.u r) (Q.v r) f| =
            ∑ j ∈ S, |f (tj j) * (uj j - tj j) - (F (uj j) - F (tj j))| := by
          dsimp only [Q]
          rw [Equiv.sum_comp eqS (fun x : { j : ℕ // j ∈ S } =>
              |f (tj x.1) * (uj x.1 - tj x.1) - TINT_DEF_00054_hkIntegral (tj x.1) (uj x.1) f|),
              Finset.sum_coe_sort S (fun j => |f (tj j) * (uj j - tj j) - TINT_DEF_00054_hkIntegral (tj j) (uj j) f|)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hw := hwit_spec j (hSJ j hj)
          rw [hF_diff (hZsub hw.1.1.1).1 (le_of_lt hw.2.1) (le_of_lt (lt_of_lt_of_le hw.2.2.1 (min_le_left _ _)))]
        rw [hrew_HS] at hHS
        calc ∑ j ∈ S, (sel j).2
            = ∑ j ∈ S, |F (uj j) - F (tj j)| := Finset.sum_congr rfl fun j hj => (hwit_spec j (hSJ j hj)).2.2.2.2.1
          _ ≤ ∑ j ∈ S, (|f (tj j) * (uj j - tj j) - (F (uj j) - F (tj j))| + |f (tj j)| * (uj j - tj j)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hlt := (hwit_spec j (hSJ j hj)).2.1
              have hrew : F (uj j) - F (tj j) = f (tj j) * (uj j - tj j) - (f (tj j) * (uj j - tj j) - (F (uj j) - F (tj j))) := by ring
              have h1 := abs_sub (f (tj j) * (uj j - tj j)) (f (tj j) * (uj j - tj j) - (F (uj j) - F (tj j)))
              rw [← hrew, abs_mul, abs_of_pos (sub_pos.mpr hlt)] at h1; linarith
          _ = (∑ j ∈ S, |f (tj j) * (uj j - tj j) - (F (uj j) - F (tj j))|) +
              (∑ j ∈ S, |f (tj j)| * (uj j - tj j)) := Finset.sum_add_distrib
          _ ≤ 2 * (ε / 8) + ((k : ℝ) + 1) * ∑ j ∈ S, (uj j - tj j) := by
              have h2 : ∑ j ∈ S, |f (tj j)| * (uj j - tj j) ≤ ((k : ℝ) + 1) * ∑ j ∈ S, (uj j - tj j) := by
                rw [Finset.mul_sum]
                exact Finset.sum_le_sum fun j hj =>
                  mul_le_mul_of_nonneg_right (le_of_lt (hwit_spec j (hSJ j hj)).1.2)
                    (sub_nonneg.mpr (le_of_lt (hwit_spec j (hSJ j hj)).2.1))
              linarith
          _ ≤ 2 * (ε / 8) + ((k : ℝ) + 1) * (ε / (4 * ((k : ℝ) + 1))) := by
              linarith [mul_le_mul_of_nonneg_left (le_of_lt hlen_U) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
          _ = ε / 2 := by
              have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hkpos]; ring
      -- Subaditividad numerable sobre las bolas dilatadas 5r_j (medida 10 r_j en ℝ)
      let dilSet : ℕ → Set ℝ := fun j =>
        if j ∈ J then Set.Ioo ((sel j).1 0 - 5 * (sel j).2) ((sel j).1 0 + 5 * (sel j).2) else ∅
      have hcov_dil : F '' Zk k ⊆ ⋃ j : ℕ, dilSet j := by
        rintro y ⟨t, ht, rfl⟩
        obtain ⟨p, hpℱ, htp⟩ := hball_of_mem t ht
        have hmem := hJ_cov (Set.mem_iUnion₂.mpr ⟨p, hpℱ, htp⟩)
        obtain ⟨j, hjJ, hjdil⟩ := Set.mem_iUnion₂.mp hmem
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        dsimp only [dilSet]; rw [if_pos hjJ]
        change TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D (F t)) (sel j).1 < 5 * (sel j).2 at hjdil
        have hdist : TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D (F t)) (sel j).1 = |F t - (sel j).1 0| := by
          unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm TINT_DEF_00022_embed1D
          simp [Finset.univ_unique, Fin.default_eq_zero, Real.sqrt_sq_eq_abs]
        rw [hdist, abs_lt] at hjdil
        exact ⟨by linarith, by linarith⟩
      have hser_le : TINT_DEF_00016_extSeries (fun j => TINT_DEF_00022_lebesgueOuter1D (dilSet j)) ≤ ofReal (5 * ε) := by
        refine nnSup_le ?_
        rintro _ ⟨M, rfl⟩
        unfold TINT_DEF_00016_partialSum
        let SJ := (Finset.range (M + 1)).filter fun j : ℕ => j ∈ J
        have hsum_eq : ∑ j ∈ Finset.range (M + 1), TINT_DEF_00022_lebesgueOuter1D (dilSet j) =
            ∑ j ∈ SJ, ofReal (10 * (sel j).2) := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun j : ℕ => j ∈ J) (Finset.range (M + 1)))]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjJ : j ∈ J := (Finset.mem_filter.mp hj).2
            dsimp only [dilSet]; rw [if_pos hjJ]
            have hr_nn : 0 ≤ (sel j).2 := by
              rw [(hwit_spec j hjJ).2.2.2.2.1]; exact abs_nonneg _
            have hle : (sel j).1 0 - 5 * (sel j).2 ≤ (sel j).1 0 + 5 * (sel j).2 := by linarith
            change TINT_DEF_00022_lebesgueMeasure1D _ = _
            rw [(lebesgue1D_Ioo_mem_and_vol hle).2]
            congr 1; ring
          · intro j hj hnot
            have hjnot : j ∉ J := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
            dsimp only [dilSet]; rw [if_neg hjnot, TINT_DEF_00022_lebesgueOuter1D.empty]
        rw [hsum_eq]
        have hconv : ∀ T : Finset ℕ, (∀ j ∈ T, j ∈ J) →
            ∑ j ∈ T, ofReal (10 * (sel j).2) = ofReal (10 * ∑ j ∈ T, (sel j).2) := fun T hT => by
          induction T using Finset.induction_on with
          | empty => simp; rfl
          | @insert j T hj ih =>
            have hjJ := hT j (Finset.mem_insert_self j T)
            have hr_nn : 0 ≤ (sel j).2 := by rw [(hwit_spec j hjJ).2.2.2.2.1]; exact abs_nonneg _
            have hT_nn : 0 ≤ ∑ i ∈ T, (sel i).2 := Finset.sum_nonneg fun i hi => by
              rw [(hwit_spec i (hT i (Finset.mem_insert_of_mem hi))).2.2.2.2.1]; exact abs_nonneg _
            rw [Finset.sum_insert hj, Finset.sum_insert hj, ih (fun i hi => hT i (Finset.mem_insert_of_mem hi)),
                ofReal_of_nonneg (by linarith : 0 ≤ 10 * (sel j).2),
                ofReal_of_nonneg (by linarith : 0 ≤ 10 * ∑ i ∈ T, (sel i).2),
                ofReal_of_nonneg (by linarith : 0 ≤ 10 * ((sel j).2 + ∑ i ∈ T, (sel i).2))]
            exact ext_finite (by ring)
        rw [hconv SJ fun j hj => (Finset.mem_filter.mp hj).2]
        have hr_bd := hfin_r SJ fun j hj => (Finset.mem_filter.mp hj).2
        have hSJ_nn : 0 ≤ ∑ j ∈ SJ, (sel j).2 := Finset.sum_nonneg fun j hj => by
          rw [(hwit_spec j (Finset.mem_filter.mp hj).2).2.2.2.2.1]; exact abs_nonneg _
        rw [ofReal_of_nonneg (by linarith : 0 ≤ 10 * ∑ j ∈ SJ, (sel j).2),
            ofReal_of_nonneg (by positivity : 0 ≤ 5 * ε)]
        change 10 * ∑ j ∈ SJ, (sel j).2 ≤ 5 * ε; linarith
      calc TINT_DEF_00022_lebesgueOuter1D (F '' Zk k)
          ≤ TINT_DEF_00022_lebesgueOuter1D (⋃ j, dilSet j) := TINT_DEF_00022_lebesgueOuter1D.mono hcov_dil
        _ ≤ TINT_DEF_00016_extSeries (fun j => TINT_DEF_00022_lebesgueOuter1D (dilSet j)) :=
            TINT_DEF_00022_lebesgueOuter1D.iUnion_le dilSet
        _ ≤ ofReal (5 * ε) := hser_le
    · have hem : Zk k = ∅ := Set.not_nonempty_iff_eq_empty.mp hZk_ne
      rw [hem, Set.image_empty, TINT_DEF_00022_lebesgueOuter1D.empty]
      exact zero_le _
  refine le_antisymm ?_ (zero_le _)
  cases hv : TINT_DEF_00022_lebesgueOuter1D (F '' Zk k) with
  | posInf =>
    have h1 := hle_eps 1 zero_lt_one; rw [hv, ofReal_of_nonneg (by norm_num)] at h1; exact (nomatch h1)
  | finite r hr =>
    change r ≤ 0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hle_eps (ε / 5) (by positivity)
    rw [hv, show 5 * (ε / 5) = ε by ring, ofReal_of_nonneg (le_of_lt hε)] at h1
    change r ≤ ε at h1; linarith

/-- `TINT-LEM-00020` Parte (2) (`choice-use: AC_omega`): toda primitiva indefinida
`F(x) := ℋ𝒦∫_a^x f` de una función `f ∈ ℋ𝒦([a, b])` satisface la propiedad `(N)` de Lusin
en `[a, b]` y es derivable `λ₁`-c.t.p. con derivada igual a `f` `λ₁`-c.t.p. -/
theorem TINT_LEM_00020_hk_primitive_lusin_N {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f) :
    let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
    TINT_DEF_00045_HasLusinN a b F ∧
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → HasDerivAt F (f x) x) := by
  classical
  intro F
  refine ⟨?_, (TINT_THM_00071_hk_ftc1_ae_and_measurable hab hf).1⟩
  intro Z hZsub hZ0
  let Zpos := { t ∈ Z | ∀ η : ℝ, 0 < η → ∃ s ∈ Set.Icc a b, t < s ∧ s < t + η ∧ F s ≠ F t }
  let Zneg := { t ∈ Z | ∀ η : ℝ, 0 < η → ∃ s ∈ Set.Icc a b, s < t ∧ t - η < s ∧ F s ≠ F t }
  let Zplat := Z \ (Zpos ∪ Zneg)
  have hZ_split : Z ⊆ Zpos ∪ Zneg ∪ Zplat := fun t ht => by
    by_cases h1 : t ∈ Zpos ∪ Zneg
    · rcases h1 with hp | hn; exact Or.inl (Or.inl hp); exact Or.inl (Or.inr hn)
    · exact Or.inr ⟨ht, h1⟩
  -- 1) Parte derecha Zpos
  have hpos0 : TINT_DEF_00022_lebesgueOuter1D (F '' Zpos) = 0 :=
    hk_primitive_lusin_N_right hab hf hZsub hZ0
  -- 2) Parte izquierda Zneg (por reflexión g(x) = f(a + b - x))
  have hneg0 : TINT_DEF_00022_lebesgueOuter1D (F '' Zneg) = 0 := by
    let g : ℝ → ℝ := fun x => f (a + b - x)
    have hba : a + b - b = a := by ring
    have hab' : a + b - a = b := by ring
    have hg : TINT_DEF_00054_HKIntegrable a b g := by
      have hiff := hkIntegrable_reflect_iff (a + b) hab f
      rw [hba, hab'] at hiff; exact hiff.mpr hf
    let G : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x g
    have hG_eq : ∀ x ∈ Set.Icc a b, G x = F b - F (a + b - x) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · dsimp only [G, F]; rw [TINT_DEF_00054_hkIntegral_self, hab', sub_self]
      · have hsub_f : TINT_DEF_00054_HKIntegrable (a + b - x) b f :=
          TINT_PRO_00063_subinterval hf (by linarith [hx.2]) (by linarith [hx.1]) le_rfl
        have h1 := hkIntegral_reflect_eq (a + b) hax (f := f) (by rwa [hab'])
        rw [hab'] at h1
        have hadd := TINT_PRO_00063_add_le hf (by linarith [hx.2] : a ≤ a + b - x) (by linarith [hx.1] : a + b - x ≤ b)
        dsimp only [G, F]; linarith
    let Zref : Set ℝ := (fun t => a + b - t) '' Z
    have hZref_sub : Zref ⊆ Set.Icc a b := by
      rintro _ ⟨t, ht, rfl⟩; have h := hZsub ht; exact ⟨by linarith [h.2], by linarith [h.1]⟩
    have hZref0 : TINT_DEF_00022_lebesgueOuter1D Zref = 0 :=
      lebesgueOuter1D_image_lipschitz (L := 1) zero_le_one
        (fun x _ y _ => by rw [one_mul, show a + b - y - (a + b - x) = -(y - x) by ring, abs_neg]) hZ0
    have hGr0 := hk_primitive_lusin_N_right hab hg hZref_sub hZref0
    have himg_sub : F '' Zneg ⊆ (fun y => F b - y) ''
        (G '' { t ∈ Zref | ∀ η : ℝ, 0 < η → ∃ s ∈ Set.Icc a b, t < s ∧ s < t + η ∧ G s ≠ G t }) := by
      rintro _ ⟨t, ht, rfl⟩
      have htI := hZsub ht.1
      refine ⟨G (a + b - t), ⟨a + b - t, ⟨⟨t, ht.1, rfl⟩, fun η hη => ?_⟩, rfl⟩, ?_⟩
      · obtain ⟨s, hsI, hst, hsη, hFne⟩ := ht.2 η hη
        refine ⟨a + b - s, ⟨by linarith [hsI.2], by linarith [hsI.1]⟩, by linarith, by linarith, ?_⟩
        rw [hG_eq (a + b - s) ⟨by linarith [hsI.2], by linarith [hsI.1]⟩,
            hG_eq (a + b - t) ⟨by linarith [htI.2], by linarith [htI.1]⟩,
            show a + b - (a + b - s) = s by ring, show a + b - (a + b - t) = t by ring]
        intro heq; apply hFne; linarith
      · rw [hG_eq (a + b - t) ⟨by linarith [htI.2], by linarith [htI.1]⟩,
            show a + b - (a + b - t) = t by ring]; ring
    exact le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono himg_sub)
      (le_of_eq (lebesgueOuter1D_image_lipschitz (L := 1) zero_le_one
        (fun x _ y _ => by rw [one_mul, show F b - y - (F b - x) = -(y - x) by ring, abs_neg]) hGr0))) (zero_le _)
  -- 3) Parte de mesetas Zplat: F '' Zplat es a lo sumo numerable (cada meseta contiene un racional)
  have hplat0 : TINT_DEF_00022_lebesgueOuter1D (F '' Zplat) = 0 := by
    have hsub_rat : F '' Zplat ⊆ Set.range (fun q : ℚ => F (q : ℝ)) := by
      rintro _ ⟨t, ⟨htZ, hnot⟩, rfl⟩
      have htI := hZsub htZ
      simp only [Set.mem_union, not_or] at hnot
      have h1 : ∃ η₁ > 0, ∀ s ∈ Set.Icc a b, t < s → s < t + η₁ → F s = F t := by
        have := hnot.1; simp only [Zpos, Set.mem_setOf_eq, htZ, true_and, not_forall, not_exists, not_and, not_not] at this
        obtain ⟨η₁, hη₁, hs⟩ := this; exact ⟨η₁, hη₁, hs⟩
      have h2 : ∃ η₂ > 0, ∀ s ∈ Set.Icc a b, s < t → t - η₂ < s → F s = F t := by
        have := hnot.2; simp only [Zneg, Set.mem_setOf_eq, htZ, true_and, not_forall, not_exists, not_and, not_not] at this
        obtain ⟨η₂, hη₂, hs⟩ := this; exact ⟨η₂, hη₂, hs⟩
      obtain ⟨η₁, hη₁, hs₁⟩ := h1
      obtain ⟨η₂, hη₂, hs₂⟩ := h2
      rcases lt_or_eq_of_le htI.2 with htb | htb_eq
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min htb (by linarith : t < t + η₁))
        refine ⟨q, hs₁ (q : ℝ) ⟨le_trans htI.1 (le_of_lt hq1), le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))⟩
          hq1 (lt_of_lt_of_le hq2 (min_le_right _ _))⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hab (by linarith : b - η₂ < b))
        refine ⟨q, hs₂ (q : ℝ) ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1), le_of_lt hq2⟩
          (htb_eq.symm ▸ hq2) (by linarith [le_max_right a (b - η₂), htb_eq])⟩
    have hcnt : (TINT_DEF_00022_embed1D '' (F '' Zplat)).Countable :=
      ((Set.countable_range _).mono hsub_rat).image _
    exact (TINT_PRO_00027_countable_null (n := 1) le_rfl hcnt).1
  refine le_antisymm ?_ (zero_le _)
  calc TINT_DEF_00022_lebesgueOuter1D (F '' Z)
      ≤ TINT_DEF_00022_lebesgueOuter1D (F '' Zpos ∪ F '' Zneg ∪ F '' Zplat) := by
        rw [← Set.image_union, ← Set.image_union]
        exact TINT_DEF_00022_lebesgueOuter1D.mono (Set.image_mono hZ_split)
    _ ≤ TINT_DEF_00022_lebesgueOuter1D (F '' Zpos ∪ F '' Zneg) + TINT_DEF_00022_lebesgueOuter1D (F '' Zplat) :=
        lebesgue1D_union_le _ _
    _ ≤ (TINT_DEF_00022_lebesgueOuter1D (F '' Zpos) + TINT_DEF_00022_lebesgueOuter1D (F '' Zneg)) +
          TINT_DEF_00022_lebesgueOuter1D (F '' Zplat) := add_le_add' (lebesgue1D_union_le _ _) le_rfl
    _ = 0 := by rw [hpos0, hneg0, hplat0]; simp

/-! ## Auxiliares locales para `ExtReal`, derivados de Dini y sumas telescópicas -/

private lemma gu_ext_finite_le_iff {r s : ℝ} :
    TINT_DEF_00015_ExtReal.finite r ≤ .finite s ↔ r ≤ s := Iff.rfl

private lemma gu_ext_finite_lt_iff {r s : ℝ} :
    TINT_DEF_00015_ExtReal.finite r < .finite s ↔ r < s := Iff.rfl

private lemma gu_ext_le_posInf (u : TINT_DEF_00015_ExtReal) :
    u ≤ TINT_DEF_00015_ExtReal.posInf := by
  cases u <;> simp [LE.le, TINT_DEF_00015_ExtReal.le]

private lemma gu_ext_negInf_le (u : TINT_DEF_00015_ExtReal) :
    TINT_DEF_00015_ExtReal.negInf ≤ u := by
  cases u <;> simp [LE.le, TINT_DEF_00015_ExtReal.le]

private lemma gu_ext_le_extSup_of_mem {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal}
    (hx : x ∈ A) : x ≤ TINT_PRO_00023_extSup A :=
  (TINT_PRO_00023_isLUB_extSup A).1 hx

private lemma gu_extSup_le_of_ub {A : Set TINT_DEF_00015_ExtReal} {u : TINT_DEF_00015_ExtReal}
    (h : ∀ x ∈ A, x ≤ u) : TINT_PRO_00023_extSup A ≤ u :=
  (TINT_PRO_00023_isLUB_extSup A).2 h

private lemma gu_extInf_le_of_mem {A : Set TINT_DEF_00015_ExtReal} {x : TINT_DEF_00015_ExtReal}
    (hx : x ∈ A) : TINT_PRO_00023_extInf A ≤ x :=
  (TINT_PRO_00023_isGLB_extInf A).1 hx

private lemma gu_le_extInf_of_lb {A : Set TINT_DEF_00015_ExtReal} {l : TINT_DEF_00015_ExtReal}
    (h : ∀ x ∈ A, l ≤ x) : l ≤ TINT_PRO_00023_extInf A :=
  (TINT_PRO_00023_isGLB_extInf A).2 h

private lemma gu_finite_lt_diniLowerRight_exists {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (hr : TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00043_diniLowerRight a b f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < min δ (b - x) → r < (f (x + h) - f x) / h := by
  have hex : ∃ u ∈ { u | ∃ δ : ℝ, 0 < δ ∧
      u = TINT_PRO_00023_extInf { v | ∃ h : ℝ, 0 < h ∧ h < min δ (b - x) ∧
        v = .finite ((f (x + h) - f x) / h) } }, TINT_DEF_00015_ExtReal.finite r < u := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (gu_extSup_le_of_ub hno) hr
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ := hex
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  exact gu_ext_finite_lt_iff.mp (lt_of_lt_of_le hlt (gu_extInf_le_of_mem ⟨h, hh, hhδ, rfl⟩))

private lemma gu_diniUpperRight_lt_finite_exists {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (hr : TINT_DEF_00043_diniUpperRight a b f x < TINT_DEF_00015_ExtReal.finite r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < min δ (b - x) → (f (x + h) - f x) / h < r := by
  have hex : ∃ u ∈ { u | ∃ δ : ℝ, 0 < δ ∧
      u = TINT_PRO_00023_extSup { v | ∃ h : ℝ, 0 < h ∧ h < min δ (b - x) ∧
        v = .finite ((f (x + h) - f x) / h) } }, u < TINT_DEF_00015_ExtReal.finite r := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (gu_le_extInf_of_lb hno) hr
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ := hex
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  have hmem : TINT_DEF_00015_ExtReal.finite ((f (x + h) - f x) / h) ∈
      { v | ∃ h' : ℝ, 0 < h' ∧ h' < min δ (b - x) ∧
        v = .finite ((f (x + h') - f x) / h') } := ⟨h, hh, hhδ, rfl⟩
  exact gu_ext_finite_lt_iff.mp (lt_of_le_of_lt (gu_ext_le_extSup_of_mem hmem) hlt)

private lemma gu_finite_lt_diniLowerLeft_exists {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (hr : TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00043_diniLowerLeft a b f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < min δ (x - a) → r < (f x - f (x - h)) / h := by
  have hex : ∃ u ∈ { u | ∃ δ : ℝ, 0 < δ ∧
      u = TINT_PRO_00023_extInf { v | ∃ h : ℝ, 0 < h ∧ h < min δ (x - a) ∧
        v = .finite ((f x - f (x - h)) / h) } }, TINT_DEF_00015_ExtReal.finite r < u := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (gu_extSup_le_of_ub hno) hr
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ := hex
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  exact gu_ext_finite_lt_iff.mp (lt_of_lt_of_le hlt (gu_extInf_le_of_mem ⟨h, hh, hhδ, rfl⟩))

private lemma gu_diniUpperLeft_lt_finite_exists {a b : ℝ} {f : ℝ → ℝ} {x r : ℝ}
    (hr : TINT_DEF_00043_diniUpperLeft a b f x < TINT_DEF_00015_ExtReal.finite r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < min δ (x - a) → (f x - f (x - h)) / h < r := by
  have hex : ∃ u ∈ { u | ∃ δ : ℝ, 0 < δ ∧
      u = TINT_PRO_00023_extSup { v | ∃ h : ℝ, 0 < h ∧ h < min δ (x - a) ∧
        v = .finite ((f x - f (x - h)) / h) } }, u < TINT_DEF_00015_ExtReal.finite r := by
    by_contra hno; push Not at hno
    exact not_lt_of_ge (gu_le_extInf_of_lb hno) hr
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hlt⟩ := hex
  refine ⟨δ, hδ, fun h hh hhδ => ?_⟩
  have hmem : TINT_DEF_00015_ExtReal.finite ((f x - f (x - h)) / h) ∈
      { v | ∃ h' : ℝ, 0 < h' ∧ h' < min δ (x - a) ∧
        v = .finite ((f x - f (x - h')) / h') } := ⟨h, hh, hhδ, rfl⟩
  exact gu_ext_finite_lt_iff.mp (lt_of_le_of_lt (gu_ext_le_extSup_of_mem hmem) hlt)

private lemma gu_le_diniLowerRight_of_eventually {a b : ℝ} {f : ℝ → ℝ} {x r δ : ℝ}
    (hδ : 0 < δ) (hprop : ∀ h : ℝ, 0 < h → h < min δ (b - x) → r ≤ (f (x + h) - f x) / h) :
    TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerRight a b f x := by
  refine le_trans ?_ (gu_ext_le_extSup_of_mem ⟨δ, hδ, rfl⟩)
  refine gu_le_extInf_of_lb ?_
  rintro _ ⟨h, hh, hhδ, rfl⟩
  exact gu_ext_finite_le_iff.mpr (hprop h hh hhδ)

private lemma gu_le_diniLowerLeft_of_eventually {a b : ℝ} {f : ℝ → ℝ} {x r δ : ℝ}
    (hδ : 0 < δ) (hprop : ∀ h : ℝ, 0 < h → h < min δ (x - a) → r ≤ (f x - f (x - h)) / h) :
    TINT_DEF_00015_ExtReal.finite r ≤ TINT_DEF_00043_diniLowerLeft a b f x := by
  refine le_trans ?_ (gu_ext_le_extSup_of_mem ⟨δ, hδ, rfl⟩)
  refine gu_le_extInf_of_lb ?_
  rintro _ ⟨h, hh, hhδ, rfl⟩
  exact gu_ext_finite_le_iff.mpr (hprop h hh hhδ)

private lemma gu_diniUpperRight_le_of_eventually {a b : ℝ} {f : ℝ → ℝ} {x r δ : ℝ}
    (hδ : 0 < δ) (hprop : ∀ h : ℝ, 0 < h → h < min δ (b - x) → (f (x + h) - f x) / h ≤ r) :
    TINT_DEF_00043_diniUpperRight a b f x ≤ TINT_DEF_00015_ExtReal.finite r := by
  refine le_trans (gu_extInf_le_of_mem ⟨δ, hδ, rfl⟩) ?_
  refine gu_extSup_le_of_ub ?_
  rintro _ ⟨h, hh, hhδ, rfl⟩
  exact gu_ext_finite_le_iff.mpr (hprop h hh hhδ)

private lemma gu_diniUpperLeft_le_of_eventually {a b : ℝ} {f : ℝ → ℝ} {x r δ : ℝ}
    (hδ : 0 < δ) (hprop : ∀ h : ℝ, 0 < h → h < min δ (x - a) → (f x - f (x - h)) / h ≤ r) :
    TINT_DEF_00043_diniUpperLeft a b f x ≤ TINT_DEF_00015_ExtReal.finite r := by
  refine le_trans (gu_extInf_le_of_mem ⟨δ, hδ, rfl⟩) ?_
  refine gu_extSup_le_of_ub ?_
  rintro _ ⟨h, hh, hhδ, rfl⟩
  exact gu_ext_finite_le_iff.mpr (hprop h hh hhδ)

private lemma gu_partition_telescope {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (G : ℝ → ℝ) :
    ∑ j : Fin P.n, (G (P.rightPt j) - G (P.leftPt j)) = G b - G a := by
  have h1 : ∀ m : ℕ, ∀ g : Fin (m + 1) → ℝ,
      ∑ j : Fin m, (g j.succ - g j.castSucc) = g (Fin.last m) - g 0 := by
    intro m; induction m with
    | zero => intro g; simp
    | succ m ih =>
      intro g
      rw [Fin.sum_univ_castSucc]
      have hsub : ∑ j : Fin m, (g j.castSucc.succ - g j.castSucc.castSucc) =
          g (Fin.last m).castSucc - g 0 := by
        have hrew : (∑ j : Fin m, (g j.castSucc.succ - g j.castSucc.castSucc)) =
            ∑ j : Fin m, (g j.succ.castSucc - g j.castSucc.castSucc) :=
          Finset.sum_congr rfl fun j _ => by rw [Fin.succ_castSucc]
        rw [hrew]; exact ih (fun i => g i.castSucc)
      rw [hsub]
      have heq : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      rw [heq]; ring
  have ht := h1 P.n (fun i => G (P.pts i))
  change ∑ j : Fin P.n, (G (P.rightPt j) - G (P.leftPt j)) = G (P.pts (Fin.last P.n)) - G (P.pts 0) at ht
  rw [ht, P.pts_last, P.pts_zero]

/-! ## `TINT-THM-00078` — Teorema 14.6.4: Inclusiones `𝒫([a, b]) ⊆ ℋ𝒦([a, b]) ⊆ 𝒟_*([a, b])` -/

/-- `TINT-THM-00078` Parte (1) (`choice-use: none`): toda función Perron-integrable
`f ∈ 𝒫([a, b])` pertenece a `ℋ𝒦([a, b])` y ambas integrales coinciden (vía calibre
determinista `δ_±` sin axioma de elección). -/
theorem TINT_THM_00078_perron_subset_hk {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00052_PerronIntegrable a b f) :
    TINT_DEF_00054_HKIntegrable a b f ∧
    TINT_DEF_00054_hkIntegral a b f = TINT_DEF_00052_perronIntegral a b f := by
  obtain ⟨_, _, I, hlo, hhi⟩ := hf
  have hPI : TINT_DEF_00052_perronIntegral a b f = I := by
    unfold TINT_DEF_00052_perronIntegral; rw [if_neg hab.ne, hhi]
  suffices hHK : TINT_DEF_00054_HasHKIntegral a b f I by
    exact ⟨⟨I, hHK⟩, (TINT_DEF_00054_hkIntegral_eq hHK).trans hPI.symm⟩
  simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab]
  intro ε hε
  -- Extraer mayorante M con M b < I + ε/2 y minorante m con I - ε/2 < m b
  have hexM : ∃ M : ℝ → ℝ, TINT_DEF_00052_IsMajorant a b f M ∧ M b < I + ε / 2 := by
    have hex : ∃ v ∈ { v | ∃ M, TINT_DEF_00052_IsMajorant a b f M ∧ v = .finite (M b) },
        v < TINT_DEF_00015_ExtReal.finite (I + ε / 2) := by
      by_contra hno; push Not at hno
      have hle := gu_le_extInf_of_lb hno
      change TINT_DEF_00015_ExtReal.finite (I + ε / 2) ≤ TINT_DEF_00052_upperPerron a b f at hle
      rw [hhi] at hle
      exact not_le_of_gt (by linarith : I < I + ε / 2) (gu_ext_finite_le_iff.mp hle)
    obtain ⟨_, ⟨M, hM, rfl⟩, hlt⟩ := hex
    exact ⟨M, hM, gu_ext_finite_lt_iff.mp hlt⟩
  have hexm : ∃ m : ℝ → ℝ, TINT_DEF_00052_IsMinorant a b f m ∧ I - ε / 2 < m b := by
    have hex : ∃ v ∈ { v | ∃ m, TINT_DEF_00052_IsMinorant a b f m ∧ v = .finite (m b) },
        TINT_DEF_00015_ExtReal.finite (I - ε / 2) < v := by
      by_contra hno; push Not at hno
      have hle := gu_extSup_le_of_ub hno
      change TINT_DEF_00052_lowerPerron a b f ≤ TINT_DEF_00015_ExtReal.finite (I - ε / 2) at hle
      rw [hlo] at hle
      exact not_le_of_gt (by linarith : I - ε / 2 < I) (gu_ext_finite_le_iff.mp hle)
    obtain ⟨_, ⟨m, hm, rfl⟩, hlt⟩ := hex
    exact ⟨m, hm, gu_ext_finite_lt_iff.mp hlt⟩
  obtain ⟨M, hM, hMb⟩ := hexM
  obtain ⟨m, hm, hmb⟩ := hexm
  let η : ℝ := ε / (2 * (b - a))
  have hη : 0 < η := by
    have hba : 0 < b - a := sub_pos.mpr hab; positivity
  -- Calibres unilaterales deterministas sin elección
  let Rplus : ℝ → Set ℝ := fun x =>
    { r : ℝ | 0 < r ∧ r ≤ 1 ∧ ∀ h : ℝ, 0 < h → h < min r (b - x) →
        m (x + h) - m x - η * h < f x * h ∧ f x * h < M (x + h) - M x + η * h }
  let Rminus : ℝ → Set ℝ := fun x =>
    { r : ℝ | 0 < r ∧ r ≤ 1 ∧ ∀ h : ℝ, 0 < h → h < min r (x - a) →
        m x - m (x - h) - η * h < f x * h ∧ f x * h < M x - M (x - h) + η * h }
  let δplus : ℝ → ℝ := fun x => (1 / 2 : ℝ) * sSup (Rplus x)
  let δminus : ℝ → ℝ := fun x => (1 / 2 : ℝ) * sSup (Rminus x)
  have hδplus_props : ∀ x ∈ Set.Ico a b, 0 < δplus x ∧
      ∀ h : ℝ, 0 < h → h < min (δplus x) (b - x) →
        m (x + h) - m x - η * h < f x * h ∧ f x * h < M (x + h) - M x + η * h := by
    intro x hx
    obtain ⟨δ₁, hδ₁, hp₁⟩ := gu_finite_lt_diniLowerRight_exists
      (lt_of_lt_of_le (gu_ext_finite_lt_iff.mpr (by linarith : f x - η < f x)) (hM.2.2.1 x hx).2)
    obtain ⟨δ₂, hδ₂, hp₂⟩ := gu_diniUpperRight_lt_finite_exists
      (lt_of_le_of_lt (hm.2.2.1 x hx).2 (gu_ext_finite_lt_iff.mpr (by linarith : f x < f x + η)))
    let r₀ := min (min δ₁ δ₂) 1
    have hr₀_mem : r₀ ∈ Rplus x := by
      refine ⟨lt_min (lt_min hδ₁ hδ₂) zero_lt_one, min_le_right _ _, fun h hh hh_lt => ?_⟩
      have h1 := hp₁ h hh (lt_of_lt_of_le hh_lt (min_le_min_right _ (le_trans (min_le_left _ _) (min_le_left _ _))))
      have h2 := hp₂ h hh (lt_of_lt_of_le hh_lt (min_le_min_right _ (le_trans (min_le_left _ _) (min_le_right _ _))))
      rw [lt_div_iff₀ hh] at h1
      rw [div_lt_iff₀ hh] at h2
      exact ⟨by linarith, by linarith⟩
    have hbdd : BddAbove (Rplus x) := ⟨1, fun _ hr => hr.2.1⟩
    have hpos : 0 < δplus x := by
      have := le_csSup hbdd hr₀_mem
      dsimp only [δplus]; linarith [lt_min (lt_min hδ₁ hδ₂) zero_lt_one]
    have hlt_sup : δplus x < sSup (Rplus x) := by dsimp only [δplus] at hpos ⊢; linarith
    obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀_mem⟩ hlt_sup
    exact ⟨hpos, fun h hh hhδ => hr_mem.2.2 h hh
      (lt_min (lt_trans (lt_of_lt_of_le hhδ (min_le_left _ _)) hr_gt) (lt_of_lt_of_le hhδ (min_le_right _ _)))⟩
  have hδminus_props : ∀ x ∈ Set.Ioc a b, 0 < δminus x ∧
      ∀ h : ℝ, 0 < h → h < min (δminus x) (x - a) →
        m x - m (x - h) - η * h < f x * h ∧ f x * h < M x - M (x - h) + η * h := by
    intro x hx
    obtain ⟨δ₁, hδ₁, hp₁⟩ := gu_finite_lt_diniLowerLeft_exists
      (lt_of_lt_of_le (gu_ext_finite_lt_iff.mpr (by linarith : f x - η < f x)) (hM.2.2.2 x hx).2)
    obtain ⟨δ₂, hδ₂, hp₂⟩ := gu_diniUpperLeft_lt_finite_exists
      (lt_of_le_of_lt (hm.2.2.2 x hx).2 (gu_ext_finite_lt_iff.mpr (by linarith : f x < f x + η)))
    let r₀ := min (min δ₁ δ₂) 1
    have hr₀_mem : r₀ ∈ Rminus x := by
      refine ⟨lt_min (lt_min hδ₁ hδ₂) zero_lt_one, min_le_right _ _, fun h hh hh_lt => ?_⟩
      have h1 := hp₁ h hh (lt_of_lt_of_le hh_lt (min_le_min_right _ (le_trans (min_le_left _ _) (min_le_left _ _))))
      have h2 := hp₂ h hh (lt_of_lt_of_le hh_lt (min_le_min_right _ (le_trans (min_le_left _ _) (min_le_right _ _))))
      rw [lt_div_iff₀ hh] at h1
      rw [div_lt_iff₀ hh] at h2
      exact ⟨by linarith, by linarith⟩
    have hbdd : BddAbove (Rminus x) := ⟨1, fun _ hr => hr.2.1⟩
    have hpos : 0 < δminus x := by
      have := le_csSup hbdd hr₀_mem
      dsimp only [δminus]; linarith [lt_min (lt_min hδ₁ hδ₂) zero_lt_one]
    have hlt_sup : δminus x < sSup (Rminus x) := by dsimp only [δminus] at hpos ⊢; linarith
    obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀_mem⟩ hlt_sup
    exact ⟨hpos, fun h hh hhδ => hr_mem.2.2 h hh
      (lt_min (lt_trans (lt_of_lt_of_le hhδ (min_le_left _ _)) hr_gt) (lt_of_lt_of_le hhδ (min_le_right _ _)))⟩
  classical
  let δ : ℝ → ℝ := fun x =>
    if x = a then min (δplus a) (b - a)
    else if x = b then min (δminus b) (b - a)
    else min (min (δplus x) (b - x)) (min (δminus x) (x - a))
  have hδ_gauge : TINT_DEF_00053_IsGauge a b δ := by
    intro x hx
    dsimp only [δ]
    split_ifs with h1 h2
    · exact lt_min (hδplus_props a ⟨le_rfl, hab⟩).1 (sub_pos.mpr hab)
    · exact lt_min (hδminus_props b ⟨hab, le_rfl⟩).1 (sub_pos.mpr hab)
    · have hax : a < x := lt_of_le_of_ne hx.1 (Ne.symm h1)
      have hxb : x < b := lt_of_le_of_ne hx.2 h2
      exact lt_min (lt_min (hδplus_props x ⟨hx.1, hxb⟩).1 (sub_pos.mpr hxb))
        (lt_min (hδminus_props x ⟨hax, hx.2⟩).1 (sub_pos.mpr hax))
  refine ⟨δ, hδ_gauge, fun P tag hfine => ?_⟩
  have hsub_bd : ∀ j : Fin P.n,
      m (P.rightPt j) - m (P.leftPt j) - η * P.width j ≤ f (tag.ξ j) * P.width j ∧
      f (tag.ξ j) * P.width j ≤ M (P.rightPt j) - M (P.leftPt j) + η * P.width j := by
    intro j
    set u := P.leftPt j; set v := P.rightPt j; set t := tag.ξ j
    have htu : u ≤ t := (tag.mem_sub j).1
    have htv : t ≤ v := (tag.mem_sub j).2
    have htI : t ∈ Set.Icc a b :=
      ⟨le_trans (P.subset_Icc _ (P.pts_mem j.castSucc)).1 htu,
       le_trans htv (P.subset_Icc _ (P.pts_mem j.succ)).2⟩
    have hf_j := hfine j
    have hleft : m t - m u - η * (t - u) ≤ f t * (t - u) ∧
        f t * (t - u) ≤ M t - M u + η * (t - u) := by
      rcases eq_or_lt_of_le htu with heq | hut
      · rw [heq]; simp
      · have hat : a < t := lt_of_le_of_lt (P.subset_Icc _ (P.pts_mem j.castSucc)).1 hut
        have hδ_le : δ t ≤ min (δminus t) (t - a) := by
          dsimp only [δ]
          rw [if_neg (ne_of_gt hat)]
          by_cases htb : t = b
          · rw [if_pos htb, htb]
          · rw [if_neg htb]; exact min_le_right _ _
        have hspec := (hδminus_props t ⟨hat, htI.2⟩).2 (t - u) (sub_pos.mpr hut)
          (lt_of_lt_of_le (by linarith [hf_j.1]) hδ_le)
        rw [show t - (t - u) = u by ring] at hspec
        exact ⟨le_of_lt hspec.1, le_of_lt hspec.2⟩
    have hright : m v - m t - η * (v - t) ≤ f t * (v - t) ∧
        f t * (v - t) ≤ M v - M t + η * (v - t) := by
      rcases eq_or_lt_of_le htv with heq | htv_lt
      · rw [heq]; simp
      · have htb : t < b := lt_of_lt_of_le htv_lt (P.subset_Icc _ (P.pts_mem j.succ)).2
        have hδ_le : δ t ≤ min (δplus t) (b - t) := by
          dsimp only [δ]
          by_cases hta : t = a
          · rw [if_pos hta, hta]
          · rw [if_neg hta, if_neg (ne_of_lt htb)]; exact min_le_left _ _
        have hspec := (hδplus_props t ⟨htI.1, htb⟩).2 (v - t) (sub_pos.mpr htv_lt)
          (lt_of_lt_of_le (by linarith [hf_j.2]) hδ_le)
        rw [show t + (v - t) = v by ring] at hspec
        exact ⟨le_of_lt hspec.1, le_of_lt hspec.2⟩
    have hw : P.width j = (t - u) + (v - t) := by
      unfold TINT_DEF_00003_Partition.width; change v - u = (t - u) + (v - t); ring
    rw [hw]
    exact ⟨by linarith, by linarith⟩
  have hsum_lo : m b - ε / 2 ≤ TINT_DEF_00003_riemannSum f P tag := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hsub_bd j).1
    rw [Finset.sum_sub_distrib, gu_partition_telescope P m, hm.2.1, sub_zero,
        ← Finset.mul_sum, TINT_LEM_00003_sum_widths P] at h1
    have hη_mul : η * (b - a) = ε / 2 := by
      dsimp only [η]; field_simp [ne_of_gt (sub_pos.mpr hab)]
    rw [hη_mul] at h1; exact h1
  have hsum_hi : TINT_DEF_00003_riemannSum f P tag ≤ M b + ε / 2 := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hsub_bd j).2
    rw [Finset.sum_add_distrib, gu_partition_telescope P M, hM.2.1, sub_zero,
        ← Finset.mul_sum, TINT_LEM_00003_sum_widths P] at h1
    have hη_mul : η * (b - a) = ε / 2 := by
      dsimp only [η]; field_simp [ne_of_gt (sub_pos.mpr hab)]
    rw [hη_mul] at h1; exact h1
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- `TINT-THM-00078` Parte (2) (`choice-use: AC_omega`): toda función `f ∈ ℋ𝒦([a, b])`
pertenece a `𝒟_*([a, b])` con su primitiva indefinida `F(x) := ℋ𝒦∫_a^x f ∈ ACG_*([a, b])`. -/
theorem TINT_THM_00078_hk_subset_denjoyStar {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f) :
    let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
    TINT_DEF_00055_ACGStar a b F ∧
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → HasDerivAt F (f x) x) ∧
    TINT_DEF_00055_DenjoyStarIntegrable a b f ∧
    F b - F a = TINT_DEF_00054_hkIntegral a b f := by
  classical
  intro F
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    (TINT_THM_00069_indef_continuous_and_ftc1_cont hab hf).1
  have hF_lusin := TINT_LEM_00020_hk_primitive_lusin_N hab hf
  have hF_diff : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      F v - F u = TINT_DEF_00054_hkIntegral u v f := fun {u v} hau huv hvb => by
    have hadd := TINT_PRO_00063_add_le (TINT_PRO_00063_subinterval hf le_rfl (le_trans hau huv) hvb) hau huv
    dsimp only [F]; linarith
  have hspec := TINT_DEF_00054_hkIntegral_spec hf
  simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab] at hspec
  obtain ⟨δ, hδ_gauge, hδ_spec⟩ := hspec (1 / 2) (by norm_num)
  -- E_k := {x ∈ [a, b] : |f x| ≤ k + 1 ∧ 1 / (k + 1) ≤ δ x}
  let E : ℕ → Set ℝ := fun k =>
    { x ∈ Set.Icc a b | |f x| ≤ (k : ℝ) + 1 ∧ 1 / ((k : ℝ) + 1) ≤ δ x }
  let K : ℕ → Set ℝ := fun k => closure (E k) ∩ Set.Icc a b
  have hE_cov : Set.Icc a b ⊆ ⋃ k : ℕ, E k := fun x hx => by
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt |f x|
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / δ x)
    let k := max k₁ k₂
    refine Set.mem_iUnion.mpr ⟨k, hx, ?_, ?_⟩
    · have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₁ k₂
      linarith
    · have hδpos := hδ_gauge x hx
      have h2 : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ k₂
      have hgt : 1 / δ x < (k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hδpos] at hgt
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
  have hK_cov : Set.Icc a b ⊆ ⋃ k : ℕ, K k := fun x hx => by
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hE_cov hx)
    exact Set.mem_iUnion.mpr ⟨k, subset_closure hxk, hx⟩
  -- Cota uniforme de oscilación en [a, b]
  have hOsc_ab : 0 ≤ TINT_DEF_00055_osc F a b :=
    osc_nonneg_of_cont hF_cont le_rfl (le_of_lt hab) le_rfl
  -- Paso 1: F ∈ VB_*(E k) para todo k
  have hVB_E : ∀ k : ℕ, TINT_DEF_00055_VBStar a b (E k) F := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨((k : ℝ) + 1) * (b - a) * TINT_DEF_00055_osc F a b + 2 + 2 * ((k : ℝ) + 1) * (b - a),
      by have : 0 < b - a := sub_pos.mpr hab; positivity, fun p u v hI hdisj => ?_⟩
    let J1 := Finset.univ.filter fun j : Fin p => 1 / ((k : ℝ) + 1) ≤ v j - u j
    let J2 := Finset.univ.filter fun j : Fin p => v j - u j < 1 / ((k : ℝ) + 1)
    have hsplit : ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) =
        (∑ j ∈ J1, TINT_DEF_00055_osc F (u j) (v j)) +
        (∑ j ∈ J2, TINT_DEF_00055_osc F (u j) (v j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p => 1 / ((k : ℝ) + 1) ≤ v j - u j)]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp [J2]
    -- Cota para J1
    have hJ1_card : (J1.card : ℝ) ≤ ((k : ℝ) + 1) * (b - a) := by
      have hsum_l : (J1.card : ℝ) * (1 / ((k : ℝ) + 1)) ≤ b - a := by
        calc (J1.card : ℝ) * (1 / ((k : ℝ) + 1))
            = ∑ _j ∈ J1, (1 / ((k : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ J1, (v j - u j) := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
          _ ≤ ∑ j : Fin p, (v j - u j) := Finset.sum_le_univ_sum_of_nonneg fun j => sub_nonneg.mpr (le_of_lt (hI j).2.1)
          _ ≤ b - a := sum_disjoint_Ioo_le (le_of_lt hab) u v (fun j => ⟨(hI j).1, (hI j).2.1, (hI j).2.2.1⟩) hdisj
      have hrew : (J1.card : ℝ) * (1 / ((k : ℝ) + 1)) = (J1.card : ℝ) / ((k : ℝ) + 1) := by ring
      rw [hrew, div_le_iff₀ hk_pos] at hsum_l
      linarith
    have hJ1_le : ∑ j ∈ J1, TINT_DEF_00055_osc F (u j) (v j) ≤
        ((k : ℝ) + 1) * (b - a) * TINT_DEF_00055_osc F a b := by
      calc ∑ j ∈ J1, TINT_DEF_00055_osc F (u j) (v j)
          ≤ ∑ _j ∈ J1, TINT_DEF_00055_osc F a b := Finset.sum_le_sum fun j _ =>
              osc_mono hF_cont le_rfl (hI j).1 (le_of_lt (hI j).2.1) (hI j).2.2.1 le_rfl
        _ = (J1.card : ℝ) * TINT_DEF_00055_osc F a b := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k : ℝ) + 1) * (b - a) * TINT_DEF_00055_osc F a b :=
            mul_le_mul_of_nonneg_right hJ1_card hOsc_ab
    -- Cota para J2: por Henstock–Saks sobre Q_x y Q_y
    have hHS_pt : ∀ (w : Fin p → ℝ), (∀ j ∈ J2, w j ∈ Set.Icc (u j) (v j)) →
        ∑ j ∈ J2, |F (w j) - F (u j)| ≤ 1 + ((k : ℝ) + 1) * (b - a) := by
      intro w hw
      let S := J2.filter fun j => u j < w j
      have hrew : ∑ j ∈ J2, |F (w j) - F (u j)| = ∑ j ∈ S, |F (w j) - F (u j)| := by
        symm; refine Finset.sum_subset (Finset.filter_subset (fun j => u j < w j) J2) fun j hj hnot => ?_
        have heq : w j = u j := le_antisymm
          (le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)) (hw j hj).1
        rw [heq, sub_self, abs_zero]
      rw [hrew]
      let eqS : Fin S.card ≃ { j : Fin p // j ∈ S } := (Fintype.equivFinOfCardEq (by simp)).symm
      let Q : TINT_DEF_00053_TaggedSubpartition a b :=
        { m := S.card
          u := fun r => u (eqS r).1
          v := fun r => w (eqS r).1
          ξ := fun r => u (eqS r).1
          left_ge := fun r => (hI (eqS r).1).1
          lt_right := fun r => (Finset.mem_filter.mp (eqS r).2).2
          right_le := fun r => le_trans (hw _ (Finset.mem_filter.mp (eqS r).2).1).2 (hI (eqS r).1).2.2.1
          tag_mem := fun r => ⟨le_rfl, le_of_lt (Finset.mem_filter.mp (eqS r).2).2⟩
          disjoint_Ioo := fun r₁ r₂ hne =>
            (hdisj _ _ (fun h => hne (eqS.injective (Subtype.ext h)))).mono
              (Set.Ioo_subset_Ioo le_rfl (hw _ (Finset.mem_filter.mp (eqS r₁).2).1).2)
              (Set.Ioo_subset_Ioo le_rfl (hw _ (Finset.mem_filter.mp (eqS r₂).2).1).2) }
      have hQ_fine : TINT_DEF_00053_IsDeltaFineSub δ Q := fun r => by
        have hjJ2 := (Finset.mem_filter.mp (eqS r).2).1
        have hlen_j : v (eqS r).1 - u (eqS r).1 < 1 / ((k : ℝ) + 1) := (Finset.mem_filter.mp hjJ2).2
        have huE := (hI (eqS r).1).2.2.2.1
        have hδ_ge : 1 / ((k : ℝ) + 1) ≤ δ (u (eqS r).1) := huE.2.2
        have hδ_pos := hδ_gauge (u (eqS r).1) huE.1
        dsimp only [Q]
        exact ⟨by linarith, by linarith [(hw _ hjJ2).2]⟩
      have hHS := (TINT_LEM_00018_henstock_saks hab (TINT_DEF_00054_hkIntegral_spec hf)
        (by norm_num : (0 : ℝ) < 1 / 2) hδ_gauge hδ_spec Q hQ_fine).2
      have hHS_rew : ∑ r : Fin Q.m, |f (Q.ξ r) * (Q.v r - Q.u r) - TINT_DEF_00054_hkIntegral (Q.u r) (Q.v r) f| =
          ∑ j ∈ S, |f (u j) * (w j - u j) - (F (w j) - F (u j))| := by
        dsimp only [Q]
        rw [Equiv.sum_comp eqS (fun x : { j : Fin p // j ∈ S } =>
            |f (u x.1) * (w x.1 - u x.1) - TINT_DEF_00054_hkIntegral (u x.1) (w x.1) f|),
            Finset.sum_coe_sort S (fun j => |f (u j) * (w j - u j) - TINT_DEF_00054_hkIntegral (u j) (w j) f|)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjJ2 := (Finset.mem_filter.mp hj).1
        rw [hF_diff (hI j).1 (hw j hjJ2).1 (le_trans (hw j hjJ2).2 (hI j).2.2.1)]
      rw [hHS_rew] at hHS
      calc ∑ j ∈ S, |F (w j) - F (u j)|
          ≤ ∑ j ∈ S, (|f (u j) * (w j - u j) - (F (w j) - F (u j))| + |f (u j)| * (w j - u j)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt := (Finset.mem_filter.mp hj).2
            have h1 := abs_sub (f (u j) * (w j - u j)) (f (u j) * (w j - u j) - (F (w j) - F (u j)))
            rw [show f (u j) * (w j - u j) - (f (u j) * (w j - u j) - (F (w j) - F (u j))) = F (w j) - F (u j) by ring,
                abs_mul, abs_of_pos (sub_pos.mpr hlt)] at h1
            linarith
        _ = (∑ j ∈ S, |f (u j) * (w j - u j) - (F (w j) - F (u j))|) +
            (∑ j ∈ S, |f (u j)| * (w j - u j)) := Finset.sum_add_distrib
        _ ≤ 1 + ((k : ℝ) + 1) * ∑ j ∈ S, (w j - u j) := by
            have h2 : ∑ j ∈ S, |f (u j)| * (w j - u j) ≤ ((k : ℝ) + 1) * ∑ j ∈ S, (w j - u j) := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun j hj =>
                mul_le_mul_of_nonneg_right (hI j).2.2.2.1.2.1 (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hj).2))
            linarith
        _ ≤ 1 + ((k : ℝ) + 1) * (b - a) := by
            have hlen_S : ∑ j ∈ S, (w j - u j) ≤ b - a :=
              calc ∑ j ∈ S, (w j - u j)
                  ≤ ∑ j ∈ S, (v j - u j) := Finset.sum_le_sum fun j hj => by linarith [(hw j (Finset.mem_filter.mp hj).1).2]
                _ ≤ ∑ j : Fin p, (v j - u j) := Finset.sum_le_univ_sum_of_nonneg fun j => sub_nonneg.mpr (le_of_lt (hI j).2.1)
                _ ≤ b - a := sum_disjoint_Ioo_le (le_of_lt hab) u v (fun j => ⟨(hI j).1, (hI j).2.1, (hI j).2.2.1⟩) hdisj
            linarith [mul_le_mul_of_nonneg_left hlen_S (le_of_lt hk_pos)]
    have hex_xy : ∀ j : Fin p, ∃ x y : ℝ, x ∈ Set.Icc (u j) (v j) ∧ y ∈ Set.Icc (u j) (v j) ∧
        TINT_DEF_00055_osc F (u j) (v j) = |F y - F x| := fun j => by
      obtain ⟨x, hx, y, hy, heq⟩ := osc_attained_of_cont hF_cont (hI j).1 (le_of_lt (hI j).2.1) (hI j).2.2.1
      exact ⟨x, y, hx, hy, heq.symm⟩
    choose x y hxI hyI hosc_eq using hex_xy
    have hJ2_le : ∑ j ∈ J2, TINT_DEF_00055_osc F (u j) (v j) ≤ 2 + 2 * ((k : ℝ) + 1) * (b - a) := by
      have htri : ∑ j ∈ J2, TINT_DEF_00055_osc F (u j) (v j) ≤
          (∑ j ∈ J2, |F (y j) - F (u j)|) + (∑ j ∈ J2, |F (x j) - F (u j)|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hosc_eq j]
        have h1 : F (y j) - F (x j) = (F (y j) - F (u j)) - (F (x j) - F (u j)) := by ring
        rw [h1]; exact abs_sub _ _
      linarith [hHS_pt y (fun j _ => hyI j), hHS_pt x (fun j _ => hxI j)]
    linarith
  -- Paso 2: Pasar a K_k = closure(E_k) ∩ [a, b] y aplicar Banach–Zarecki restringido (TINT-LEM-00020)
  have hAC_K : ∀ k : ℕ, TINT_DEF_00055_ACStar a b (K k) F := fun k => by
    have hVB_K : TINT_DEF_00055_VBStar a b (K k) F :=
      (TINT_LEM_00019_acStar_closure hab (fun _ hx => hx.1) hF_cont).1 (hVB_E k)
    exact (TINT_LEM_00020_banach_zarecki_restricted hab F).1 (K k) Set.inter_subset_right
      (isClosed_closure.inter isClosed_Icc) hF_cont hVB_K
      (fun Z hZK hZ0 => hF_lusin.1 Z (Set.Subset.trans hZK Set.inter_subset_right) hZ0)
  have hACG : TINT_DEF_00055_ACGStar a b F :=
    ⟨hF_cont, K, hK_cov, fun k => ⟨Set.inter_subset_right, hAC_K k⟩⟩
  have hFb_Fa : F b - F a = TINT_DEF_00054_hkIntegral a b f := by
    dsimp only [F]; rw [TINT_DEF_00054_hkIntegral_self, sub_zero]
  exact ⟨hACG, hF_lusin.2, ⟨F, hACG, hF_lusin.2⟩, hFb_Fa⟩

/-! ## `TINT-THM-00079` — Teorema 14.6.5: `𝒟_* ⊆ 𝒫`, unicidad y gran unificación (`AC_omega`) -/

/-- Auxiliar: conjunto de sumas de oscilación admisibles para `θ^+` en `[a, x]`. -/
private def thetaPlusSet (a : ℝ) (F : ℝ → ℝ) (N U : Set ℝ) (x : ℝ) : Set ℝ :=
  { s : ℝ | ∃ (p : ℕ) (u v : Fin p → ℝ),
      (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ x ∧ u j ∈ N ∧ Set.Icc (u j) (v j) ⊆ U) ∧
      (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) ∧
      s = ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) }

/-- Función auxiliar monótona `θ^+(x)` asociada a `(F, N, U)` en `[a, b]`. -/
private def thetaPlus (a : ℝ) (F : ℝ → ℝ) (N U : Set ℝ) (x : ℝ) : ℝ :=
  sSup (thetaPlusSet a F N U x)

private lemma thetaPlusSet_zero_mem (a : ℝ) (F : ℝ → ℝ) (N U : Set ℝ) (x : ℝ) :
    (0 : ℝ) ∈ thetaPlusSet a F N U x :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0, by simp⟩

/-- Si una colección finita de intervalos abiertos disjuntos cabe en un abierto `U` con `λ₁(U) < δ`,
entonces su suma de longitudes es `< δ`. -/
private lemma sum_Ioo_lt_of_subset_open {U : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hU_lt : TINT_DEF_00022_lebesgueMeasure1D U < ofReal δ)
    {p : ℕ} (u v : Fin p → ℝ) (hlt : ∀ j : Fin p, u j < v j)
    (hsub : ∀ j : Fin p, Set.Ioo (u j) (v j) ⊆ U)
    (hdisj : ∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) :
    ∑ j : Fin p, (v j - u j) < δ := by
  have hU_sub : (⋃ j ∈ (Finset.univ : Finset (Fin p)), Set.Ioo (u j) (v j)) ⊆ U := by
    rintro x hx; obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hx; exact hsub j hxj
  have hmeas := (lebesgue1D_measure_biUnion_finset (Finset.univ : Finset (Fin p))
    (fun j => Set.Ioo (u j) (v j))
    (fun j _ => (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hlt j))).1)
    (fun i _ j _ hne => hdisj i j hne)).2
  have hsum_nn : ∀ S : Finset (Fin p),
      ∑ j ∈ S, TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) =
        ofReal (∑ j ∈ S, (v j - u j)) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp; rfl
    | @insert j T hj ih =>
      have hj_nn : 0 ≤ v j - u j := sub_nonneg.mpr (le_of_lt (hlt j))
      have hT_nn : 0 ≤ ∑ i ∈ T, (v i - u i) := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (le_of_lt (hlt i))
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hlt j))).2,
          ofReal_of_nonneg hj_nn, ofReal_of_nonneg hT_nn, ofReal_of_nonneg (add_nonneg hj_nn hT_nn)]
      rfl
  have hlt_nn : ofReal (∑ j : Fin p, (v j - u j)) < ofReal δ := by
    rw [← hsum_nn Finset.univ, ← hmeas]
    exact lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono hU_sub) hU_lt
  rw [ofReal_of_nonneg (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (le_of_lt (hlt j))),
      ofReal_of_nonneg (le_of_lt hδ)] at hlt_nn
  exact hlt_nn

/-- Propiedades completas de `θ^+`: acotación, valor en `a`, monotonía, continuidad y dominación. -/
private lemma thetaPlus_props {a b η δ : ℝ} (hab : a < b) (_hη : 0 < η) (_hδ : 0 < δ)
    {F : ℝ → ℝ} {N U : Set ℝ}
    (hF : ContinuousOn F (Set.Icc a b))
    (hAC1 : TINT_DEF_00055_ACStar1 a b N F)
    (hδ_spec : ∀ (p : ℕ) (u v : Fin p → ℝ),
      (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ b ∧ (u j ∈ N ∨ v j ∈ N)) →
      (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
      (∑ j : Fin p, (v j - u j)) < δ →
      ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) < η)
    (hU_len : ∀ (p : ℕ) (u v : Fin p → ℝ),
      (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ b ∧ Set.Icc (u j) (v j) ⊆ U) →
      (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
      ∑ j : Fin p, (v j - u j) < δ) :
    let θ := thetaPlus a F N U
    θ a = 0 ∧
    (∀ x ∈ Set.Icc a b, 0 ≤ θ x ∧ θ x ≤ η) ∧
    MonotoneOn θ (Set.Icc a b) ∧
    ContinuousOn θ (Set.Icc a b) ∧
    (∀ x ∈ Set.Icc a b, x ∈ N → ∀ h : ℝ, 0 < h → x + h ≤ b → Set.Icc x (x + h) ⊆ U →
      TINT_DEF_00055_osc F x (x + h) ≤ θ (x + h) - θ x) := by
  classical
  intro θ
  have hbdd : ∀ x ∈ Set.Icc a b, ∀ s ∈ thetaPlusSet a F N U x, s ≤ η := by
    intro x hx; rintro s ⟨p, u, v, hI, hdisj, rfl⟩
    have hlen := hU_len p u v (fun j => ⟨(hI j).1, (hI j).2.1, le_trans (hI j).2.2.1 hx.2, (hI j).2.2.2.2⟩) hdisj
    exact le_of_lt (hδ_spec p u v
      (fun j => ⟨(hI j).1, (hI j).2.1, le_trans (hI j).2.2.1 hx.2, Or.inl (hI j).2.2.2.1⟩) hdisj hlen)
  have hbddA : ∀ x ∈ Set.Icc a b, BddAbove (thetaPlusSet a F N U x) := fun x hx => ⟨η, hbdd x hx⟩
  have hθ_a : θ a = 0 := by
    apply le_antisymm
    · refine csSup_le ⟨0, thetaPlusSet_zero_mem a F N U a⟩ ?_
      rintro s ⟨p, u, v, hI, _, rfl⟩
      cases p with
      | zero => simp
      | succ m => exfalso; linarith [(hI 0).1, (hI 0).2.1, (hI 0).2.2.1]
    · exact le_csSup (hbddA a ⟨le_rfl, le_of_lt hab⟩) (thetaPlusSet_zero_mem a F N U a)
  have hθ_bd : ∀ x ∈ Set.Icc a b, 0 ≤ θ x ∧ θ x ≤ η := fun x hx =>
    ⟨le_csSup (hbddA x hx) (thetaPlusSet_zero_mem a F N U x),
     csSup_le ⟨0, thetaPlusSet_zero_mem a F N U x⟩ (hbdd x hx)⟩
  have hθ_mono : MonotoneOn θ (Set.Icc a b) := fun x hx y hy hxy => by
    refine csSup_le ⟨0, thetaPlusSet_zero_mem a F N U x⟩ ?_
    rintro s ⟨p, u, v, hI, hdisj, rfl⟩
    exact le_csSup (hbddA y hy)
      ⟨p, u, v, fun j => ⟨(hI j).1, (hI j).2.1, le_trans (hI j).2.2.1 hxy, (hI j).2.2.2.1, (hI j).2.2.2.2⟩,
       hdisj, rfl⟩
  have hθ_dom : ∀ x ∈ Set.Icc a b, x ∈ N → ∀ h : ℝ, 0 < h → x + h ≤ b → Set.Icc x (x + h) ⊆ U →
      TINT_DEF_00055_osc F x (x + h) ≤ θ (x + h) - θ x := by
    intro x hx hxN h hh hxh hIccU
    have hxhI : x + h ∈ Set.Icc a b := ⟨by linarith [hx.1], hxh⟩
    suffices hle : θ x ≤ θ (x + h) - TINT_DEF_00055_osc F x (x + h) by linarith
    refine csSup_le ⟨0, thetaPlusSet_zero_mem a F N U x⟩ ?_
    rintro s ⟨p, u, v, hI, hdisj, rfl⟩
    let u' : Fin (p + 1) → ℝ := Fin.snoc u x
    let v' : Fin (p + 1) → ℝ := Fin.snoc v (x + h)
    have hmem : (∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j)) + TINT_DEF_00055_osc F x (x + h) ∈
        thetaPlusSet a F N U (x + h) := by
      refine ⟨p + 1, u', v', fun j => ?_, fun i j => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [u', v', Fin.snoc_last]; exact ⟨hx.1, by linarith, le_rfl, hxN, hIccU⟩
        · simp only [u', v', Fin.snoc_castSucc]
          exact ⟨(hI i).1, (hI i).2.1, by linarith [(hI i).2.2.1], (hI i).2.2.2.1, (hI i).2.2.2.2⟩
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [u', v', Fin.snoc_last, Fin.snoc_castSucc]
          rw [Set.disjoint_left]; intro z hz1 hz2; linarith [hz1.1, hz2.2, (hI j').2.2.1]
        · refine Fin.lastCases (fun _ => ?_) (fun j' hne' => ?_) j
          · simp only [u', v', Fin.snoc_last, Fin.snoc_castSucc]
            rw [Set.disjoint_left]; intro z hz1 hz2; linarith [hz1.2, hz2.1, (hI i').2.2.1]
          · simp only [u', v', Fin.snoc_castSucc]
            exact hdisj i' j' (fun h => hne' (congrArg Fin.castSucc h))
      · rw [Fin.sum_univ_castSucc]
        simp only [u', v', Fin.snoc_castSucc, Fin.snoc_last]
    have hle' : (∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j)) + TINT_DEF_00055_osc F x (x + h) ≤ θ (x + h) :=
      le_csSup (hbddA (x + h) hxhI) hmem
    linarith
  have hθ_cont : ContinuousOn θ (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro c hc γ hγ
    have hright : ∃ σR > 0, ∀ x ∈ Set.Icc a b, c ≤ x → x < c + σR → θ x - θ c < γ := by
      obtain ⟨σ₁, hσ₁, hAC_γ⟩ := hAC1 (γ / 4) (by positivity)
      obtain ⟨σ₂, hσ₂, hFc⟩ := Metric.continuousWithinAt_iff.mp (hF c hc) (γ / 8) (by positivity)
      refine ⟨min σ₁ σ₂, lt_min hσ₁ hσ₂, fun x hx hcx hlt => ?_⟩
      have hosc_cx : TINT_DEF_00055_osc F c x ≤ γ / 4 := by
        refine osc_le_of_forall hcx fun t₁ ht₁ t₂ ht₂ => ?_
        have hd1 : dist t₁ c < σ₂ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁.1)]
          linarith [ht₁.2, hlt, min_le_right σ₁ σ₂]
        have hd2 : dist t₂ c < σ₂ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₂.1)]
          linarith [ht₂.2, hlt, min_le_right σ₁ σ₂]
        have hF1 := hFc ⟨le_trans hc.1 ht₁.1, le_trans ht₁.2 hx.2⟩ hd1
        have hF2 := hFc ⟨le_trans hc.1 ht₂.1, le_trans ht₂.2 hx.2⟩ hd2
        rw [Real.dist_eq] at hF1 hF2
        have htri : |F t₂ - F t₁| ≤ |F t₂ - F c| + |F t₁ - F c| := by
          have : F t₂ - F t₁ = (F t₂ - F c) - (F t₁ - F c) := by ring
          rw [this]; exact abs_sub _ _
        linarith
      suffices hle : θ x ≤ θ c + 3 * γ / 4 by linarith
      refine csSup_le ⟨0, thetaPlusSet_zero_mem a F N U x⟩ ?_
      rintro s ⟨p, u, v, hI, hdisj, rfl⟩
      let SL := Finset.univ.filter fun j : Fin p => u j < c
      let SR := Finset.univ.filter fun j : Fin p => c ≤ u j
      have hsplit : ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) =
          (∑ j ∈ SL, TINT_DEF_00055_osc F (u j) (v j)) +
          (∑ j ∈ SR, TINT_DEF_00055_osc F (u j) (v j)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p => u j < c)]
        congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp [SR]
      have hSR_le : ∑ j ∈ SR, TINT_DEF_00055_osc F (u j) (v j) ≤ γ / 4 := by
        let eqR : Fin SR.card ≃ { j : Fin p // j ∈ SR } := (Fintype.equivFinOfCardEq (by simp)).symm
        have hlenR : ∑ t : Fin SR.card, (v (eqR t).1 - u (eqR t).1) < σ₁ := by
          rw [Equiv.sum_comp eqR (fun z : { j : Fin p // j ∈ SR } => v z.1 - u z.1),
              Finset.sum_coe_sort SR (fun j => v j - u j)]
          have hle_cx := sum_disjoint_Ioo_le hcx (fun t : Fin SR.card => u (eqR t).1) (fun t => v (eqR t).1)
            (fun t => ⟨(Finset.mem_filter.mp (eqR t).2).2, (hI _).2.1, (hI _).2.2.1⟩)
            (fun t₁ t₂ hne => hdisj _ _ (fun h => hne (eqR.injective (Subtype.ext h))))
          rw [Equiv.sum_comp eqR (fun z : { j : Fin p // j ∈ SR } => v z.1 - u z.1),
              Finset.sum_coe_sort SR (fun j => v j - u j)] at hle_cx
          exact lt_of_le_of_lt hle_cx (lt_of_lt_of_le (by linarith) (min_le_left _ _))
        have hAC := hAC_γ SR.card (fun t => u (eqR t).1) (fun t => v (eqR t).1)
          (fun t => ⟨(hI _).1, (hI _).2.1, le_trans (hI _).2.2.1 hx.2, Or.inl (hI _).2.2.2.1⟩)
          (fun t₁ t₂ hne => hdisj _ _ (fun h => hne (eqR.injective (Subtype.ext h)))) hlenR
        rw [Equiv.sum_comp eqR (fun z : { j : Fin p // j ∈ SR } => TINT_DEF_00055_osc F (u z.1) (v z.1)),
            Finset.sum_coe_sort SR (fun j => TINT_DEF_00055_osc F (u j) (v j))] at hAC
        exact le_of_lt hAC
      let SM := SL.filter fun j => c < v j
      have hSM_card : SM.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
        by_contra hne
        have hui : u i < c := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have huj : u j < c := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hvi : c < v i := (Finset.mem_filter.mp hi).2
        have hvj : c < v j := (Finset.mem_filter.mp hj).2
        exact Set.disjoint_left.mp (hdisj i j hne) ⟨hui, hvi⟩ ⟨huj, hvj⟩
      have hSL_trim : ∑ j ∈ SL, TINT_DEF_00055_osc F (u j) (min (v j) c) ≤ θ c := by
        let eqL : Fin SL.card ≃ { j : Fin p // j ∈ SL } := (Fintype.equivFinOfCardEq (by simp)).symm
        have hmem : ∑ j ∈ SL, TINT_DEF_00055_osc F (u j) (min (v j) c) ∈ thetaPlusSet a F N U c := by
          refine ⟨SL.card, fun t => u (eqL t).1, fun t => min (v (eqL t).1) c, fun t => ?_, fun t₁ t₂ hne => ?_, ?_⟩
          · have hu_lt_c : u (eqL t).1 < c := (Finset.mem_filter.mp (eqL t).2).2
            exact ⟨(hI _).1, lt_min (hI _).2.1 hu_lt_c, min_le_right _ _, (hI _).2.2.2.1,
              fun z hz => (hI _).2.2.2.2 ⟨hz.1, le_trans hz.2 (min_le_left _ _)⟩⟩
          · exact (hdisj _ _ (fun h => hne (eqL.injective (Subtype.ext h)))).mono
              (Set.Ioo_subset_Ioo le_rfl (min_le_left _ _))
              (Set.Ioo_subset_Ioo le_rfl (min_le_left _ _))
          · rw [Equiv.sum_comp eqL (fun z : { j : Fin p // j ∈ SL } => TINT_DEF_00055_osc F (u z.1) (min (v z.1) c)),
                Finset.sum_coe_sort SL (fun j => TINT_DEF_00055_osc F (u j) (min (v j) c))]
        exact le_csSup (hbddA c hc) hmem
      have hSL_diff : ∑ j ∈ SL, TINT_DEF_00055_osc F (u j) (v j) ≤
          (∑ j ∈ SL, TINT_DEF_00055_osc F (u j) (min (v j) c)) + γ / 4 := by
        have hterm : ∀ j ∈ SL, TINT_DEF_00055_osc F (u j) (v j) ≤
            TINT_DEF_00055_osc F (u j) (min (v j) c) + (if c < v j then γ / 4 else 0) := fun j hj => by
          by_cases hcv : c < v j
          · rw [if_pos hcv, min_eq_right (le_of_lt hcv)]
            have hsp := osc_split hF (hI j).1 (le_of_lt (Finset.mem_filter.mp hj).2) (le_of_lt hcv) (le_trans (hI j).2.2.1 hx.2)
            have hmo := osc_mono hF hc.1 le_rfl (le_of_lt hcv) (hI j).2.2.1 hx.2
            linarith
          · rw [if_neg hcv, add_zero, min_eq_left (le_of_not_gt hcv)]
        have hsum1 := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum1
        have hSM_le : ∑ _j ∈ SM, (γ / 4) ≤ γ / 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          calc (SM.card : ℝ) * (γ / 4) ≤ 1 * (γ / 4) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hSM_card) (by positivity)
            _ = γ / 4 := one_mul _
        linarith
      linarith
    have hleft : ∃ σL > 0, ∀ x ∈ Set.Icc a b, x ≤ c → c - σL < x → θ c - θ x < γ := by
      by_cases hθ0 : θ c = 0
      · refine ⟨1, zero_lt_one, fun x hx _ _ => ?_⟩
        linarith [(hθ_bd x hx).1]
      · obtain ⟨s, ⟨p, u, v, hI, hdisj, rfl⟩, hs_gt⟩ :=
          exists_lt_of_lt_csSup ⟨0, thetaPlusSet_zero_mem a F N U c⟩ (by linarith : θ c - γ / 4 < θ c)
        let Slt := Finset.univ.filter fun j : Fin p => v j < c
        let pts : Finset ℝ := (Finset.univ.image u) ∪ (Slt.image v)
        have hpts_lt : ∀ w ∈ pts, w < c := fun w hw => by
          rcases Finset.mem_union.mp hw with h1 | h2
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; exact lt_of_lt_of_le (hI j).2.1 (hI j).2.2.1
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hj).2
        have hσ₁_ex : ∃ σ₁ > 0, ∀ w ∈ pts, w < c - σ₁ := by
          by_cases hne : pts.Nonempty
          · let wMax := pts.max' hne
            have hwMax_lt : wMax < c := hpts_lt wMax (pts.max'_mem hne)
            refine ⟨(c - wMax) / 2, by linarith, fun w hw => ?_⟩
            have hle : w ≤ wMax := pts.le_max' w hw
            linarith
          · refine ⟨1, zero_lt_one, fun w hw => ?_⟩
            rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hw; exact False.elim (Finset.notMem_empty _ hw)
        obtain ⟨σ₁, hσ₁, hσ₁_sep⟩ := hσ₁_ex
        obtain ⟨σ₂, hσ₂, hFc⟩ := Metric.continuousWithinAt_iff.mp (hF c hc) (γ / 8) (by positivity)
        refine ⟨min σ₁ σ₂, lt_min hσ₁ hσ₂, fun x hx hxc hx_gt => ?_⟩
        let Seq := Finset.univ.filter fun j : Fin p => v j = c
        have hSeq_card : Seq.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
          by_contra hne
          have hvi : v i = c := (Finset.mem_filter.mp hi).2
          have hvj : v j = c := (Finset.mem_filter.mp hj).2
          have hui : u i < c := hvi ▸ (hI i).2.1
          have huj : u j < c := hvj ▸ (hI j).2.1
          let z := (max (u i) (u j) + c) / 2
          have hz1 : z ∈ Set.Ioo (u i) (v i) :=
            ⟨by dsimp only [z]; linarith [le_max_left (u i) (u j), max_lt hui huj],
             by rw [hvi]; dsimp only [z]; linarith [max_lt hui huj]⟩
          have hz2 : z ∈ Set.Ioo (u j) (v j) :=
            ⟨by dsimp only [z]; linarith [le_max_right (u i) (u j), max_lt hui huj],
             by rw [hvj]; dsimp only [z]; linarith [max_lt hui huj]⟩
          exact Set.disjoint_left.mp (hdisj i j hne) hz1 hz2
        have hmem_x : ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (min (v j) x) ∈ thetaPlusSet a F N U x := by
          refine ⟨p, u, fun j => min (v j) x, fun j => ?_, fun i j hne => ?_, rfl⟩
          · have hu_lt_x : u j < x := by
              have h1 := hσ₁_sep (u j) (Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ j)))
              linarith [min_le_left σ₁ σ₂]
            exact ⟨(hI j).1, lt_min (hI j).2.1 hu_lt_x, min_le_right _ _, (hI j).2.2.2.1,
              fun z hz => (hI j).2.2.2.2 ⟨hz.1, le_trans hz.2 (min_le_left _ _)⟩⟩
          · exact (hdisj i j hne).mono
              (Set.Ioo_subset_Ioo le_rfl (min_le_left _ _))
              (Set.Ioo_subset_Ioo le_rfl (min_le_left _ _))
        have hosc_xc : TINT_DEF_00055_osc F x c ≤ γ / 4 := by
          refine osc_le_of_forall hxc fun t₁ ht₁ t₂ ht₂ => ?_
          have hd1 : dist t₁ c < σ₂ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht₁.2)]
            linarith [ht₁.1, min_le_right σ₁ σ₂]
          have hd2 : dist t₂ c < σ₂ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht₂.2)]
            linarith [ht₂.1, min_le_right σ₁ σ₂]
          have hF1 := hFc ⟨le_trans hx.1 ht₁.1, le_trans ht₁.2 hc.2⟩ hd1
          have hF2 := hFc ⟨le_trans hx.1 ht₂.1, le_trans ht₂.2 hc.2⟩ hd2
          rw [Real.dist_eq] at hF1 hF2
          have htri : |F t₂ - F t₁| ≤ |F t₂ - F c| + |F t₁ - F c| := by
            have : F t₂ - F t₁ = (F t₂ - F c) - (F t₁ - F c) := by ring
            rw [this]; exact abs_sub _ _
          linarith
        have hsum_cmp : ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) ≤
            (∑ j : Fin p, TINT_DEF_00055_osc F (u j) (min (v j) x)) + γ / 4 := by
          have hterm : ∀ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) ≤
              TINT_DEF_00055_osc F (u j) (min (v j) x) + (if v j = c then γ / 4 else 0) := fun j => by
            by_cases hvc : v j = c
            · rw [if_pos hvc, hvc, min_eq_right hxc]
              have hu_lt_x : u j < x := by
                have h1 := hσ₁_sep (u j) (Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ j)))
                linarith [min_le_left σ₁ σ₂]
              have hsp := osc_split hF (hI j).1 (le_of_lt hu_lt_x) hxc hc.2
              linarith
            · rw [if_neg hvc, add_zero]
              have hv_lt : v j < c := lt_of_le_of_ne (hI j).2.2.1 hvc
              have hv_lt_x : v j < x := by
                have h1 := hσ₁_sep (v j) (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_lt⟩, rfl⟩))
                linarith [min_le_left σ₁ σ₂]
              rw [min_eq_left (le_of_lt hv_lt_x)]
          have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) fun j _ => hterm j
          rw [Finset.sum_add_distrib, ← Finset.sum_filter] at h1
          have hSeq_le : ∑ _j ∈ Seq, (γ / 4) ≤ γ / 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            calc (Seq.card : ℝ) * (γ / 4) ≤ 1 * (γ / 4) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hSeq_card) (by positivity)
              _ = γ / 4 := one_mul _
          linarith
        have hle_θx : ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (min (v j) x) ≤ θ x :=
          le_csSup (hbddA x hx) hmem_x
        linarith
    obtain ⟨σR, hσR, hR⟩ := hright
    obtain ⟨σL, hσL, hL⟩ := hleft
    refine ⟨min σR σL, lt_min hσR hσL, fun x hx hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total c x with hcx | hxc
    · rw [abs_of_nonneg (sub_nonneg.mpr (hθ_mono hc hx hcx))]
      exact hR x hx hcx (by rw [abs_of_nonneg (sub_nonneg.mpr hcx)] at hdist; linarith [min_le_left σR σL])
    · rw [abs_of_nonpos (sub_nonpos.mpr (hθ_mono hx hc hxc)), neg_sub]
      exact hL x hx hxc (by rw [abs_of_nonpos (sub_nonpos.mpr hxc)] at hdist; linarith [min_le_right σR σL])
  exact ⟨hθ_a, hθ_bd, hθ_mono, hθ_cont, hθ_dom⟩

/-- Reflexión afín preserva `osc` y `AC_*^{(1)}`. -/
private lemma acStar1_reflect {a b : ℝ} {N : Set ℝ} {F : ℝ → ℝ}
    (hAC1 : TINT_DEF_00055_ACStar1 a b N F) :
    let G : ℝ → ℝ := fun y => F (a + b - y)
    let N' : Set ℝ := (fun t => a + b - t) '' N
    TINT_DEF_00055_ACStar1 a b N' G ∧
    (∀ u v : ℝ, TINT_DEF_00055_osc G u v = TINT_DEF_00055_osc F (a + b - v) (a + b - u)) := by
  intro G N'
  have hosc_eq : ∀ u v : ℝ, TINT_DEF_00055_osc G u v = TINT_DEF_00055_osc F (a + b - v) (a + b - u) := by
    intro u v
    unfold TINT_DEF_00055_osc
    congr 1; ext r; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨a + b - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
              a + b - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨a + b - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
              a + b - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
      dsimp only [G]; rw [show a + b - (a + b - y) = y by ring, show a + b - (a + b - x) = x by ring]
  refine ⟨fun ε hε => ?_, hosc_eq⟩
  obtain ⟨δ, hδ, hspec⟩ := hAC1 ε hε
  refine ⟨δ, hδ, fun p u v hI hdisj hlen => ?_⟩
  have hspec' := hspec p (fun j => a + b - v j) (fun j => a + b - u j)
    (fun j => ⟨by linarith [(hI j).2.2.1], by linarith [(hI j).2.1], by linarith [(hI j).1], by
      rcases (hI j).2.2.2 with ⟨t, htN, hteq⟩ | ⟨t, htN, hteq⟩
      · right; rw [← hteq, show a + b - (a + b - t) = t by ring]; exact htN
      · left; rw [← hteq, show a + b - (a + b - t) = t by ring]; exact htN⟩)
    (fun i j hne => by
      rw [Set.disjoint_left]; intro z hzi hzj
      have hz1 : a + b - z ∈ Set.Ioo (u i) (v i) := ⟨by linarith [hzi.2], by linarith [hzi.1]⟩
      have hz2 : a + b - z ∈ Set.Ioo (u j) (v j) := ⟨by linarith [hzj.2], by linarith [hzj.1]⟩
      exact Set.disjoint_left.mp (hdisj i j hne) hz1 hz2)
    (by
      have heq : ∑ j : Fin p, ((a + b - u j) - (a + b - v j)) = ∑ j : Fin p, (v j - u j) :=
        Finset.sum_congr rfl fun j _ => by ring
      rwa [heq])
  have heq_osc : ∑ j : Fin p, TINT_DEF_00055_osc G (u j) (v j) =
      ∑ j : Fin p, TINT_DEF_00055_osc F (a + b - v j) (a + b - u j) :=
    Finset.sum_congr rfl fun j _ => hosc_eq (u j) (v j)
  rwa [heq_osc]

/-- Función auxiliar de medida `λ_{U, m}(x) := 2^(m+1) λ₁(U ∩ [a, x])` y sus propiedades. -/
private def lambdaMeas (a : ℝ) (U : Set ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (m + 1) * (TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x)).toReal

private lemma lambdaMeas_props {a b η : ℝ} (_hab : a < b) (_hη : 0 < η) {U : Set ℝ} (m : ℕ)
    (hU_open : IsOpen U) (hU_lt : TINT_DEF_00022_lebesgueMeasure1D U < ofReal (η / (4 : ℝ) ^ (m + 1))) :
    let lam := lambdaMeas a U m
    lam a = 0 ∧
    (∀ x ∈ Set.Icc a b, 0 ≤ lam x ∧ lam x ≤ η / (2 : ℝ) ^ (m + 1)) ∧
    MonotoneOn lam (Set.Icc a b) ∧
    ContinuousOn lam (Set.Icc a b) ∧
    (∀ x ∈ Set.Icc a b, ∀ h : ℝ, 0 < h → x + h ≤ b → Set.Ioo x (x + h) ⊆ U →
      (2 : ℝ) ^ (m + 1) * h ≤ lam (x + h) - lam x) ∧
    (∀ x ∈ Set.Icc a b, ∀ h : ℝ, 0 < h → a ≤ x - h → Set.Ioo (x - h) x ⊆ U →
      (2 : ℝ) ^ (m + 1) * h ≤ lam x - lam (x - h)) := by
  intro lam
  have hU_m : U ∈ TINT_DEF_00022_lebesgueSigma1D.sets := lebesgue1D_open_mem hU_open
  have hfin_Icc : ∀ x ∈ Set.Icc a b,
      TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x) < posInf := fun x hx =>
    lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right)
      (by rw [show TINT_DEF_00022_lebesgueOuter1D (Set.Icc a x) = TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) from rfl,
              (lebesgue1D_Icc_mem_and_vol hx.1).2]; exact finite_lt_posInf _ _)
  have htoReal_le : ∀ {u v : TINT_DEF_00015_NNExtReal}, u ≤ v → v < posInf → u.toReal ≤ v.toReal := by
    intro u v huv hv
    cases hv_eq : v with
    | posInf => rw [hv_eq] at hv; exact (lt_irrefl _ hv).elim
    | finite r hr =>
      cases hu_eq : u with
      | posInf => rw [hu_eq, hv_eq] at huv; exact (nomatch huv)
      | finite s hs => rw [hu_eq, hv_eq] at huv; exact huv
  have htoReal_add : ∀ {u v : TINT_DEF_00015_NNExtReal}, u < posInf → v < posInf →
      (u + v).toReal = u.toReal + v.toReal := by
    intro u v hu hv
    cases hu_eq : u with
    | posInf => rw [hu_eq] at hu; exact (lt_irrefl _ hu).elim
    | finite r hr =>
      cases hv_eq : v with
      | posInf => rw [hv_eq] at hv; exact (lt_irrefl _ hv).elim
      | finite s hs => rfl
  have hlam_a : lam a = 0 := by
    dsimp only [lam, lambdaMeas]
    have h0 : TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a a) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      calc TINT_DEF_00022_lebesgueOuter1D (U ∩ Set.Icc a a)
          ≤ TINT_DEF_00022_lebesgueOuter1D {a} := TINT_DEF_00022_lebesgueOuter1D.mono (by rw [Set.Icc_self]; exact Set.inter_subset_right)
        _ = 0 := (lebesgue1D_singleton a).2
    rw [h0]; simp [TINT_DEF_00015_NNExtReal.toReal]
  have hlam_bd : ∀ x ∈ Set.Icc a b, 0 ≤ lam x ∧ lam x ≤ η / (2 : ℝ) ^ (m + 1) := fun x _ => by
    dsimp only [lam, lambdaMeas]
    have hnn : 0 ≤ (TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x)).toReal :=
      TINT_DEF_00015_NNExtReal.toReal_nonneg _
    refine ⟨mul_nonneg (by positivity) hnn, ?_⟩
    have hle_U : TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x) ≤ ofReal (η / (4 : ℝ) ^ (m + 1)) :=
      le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left) (le_of_lt hU_lt)
    have htr := htoReal_le hle_U (by rw [ofReal_of_nonneg (by positivity)]; exact finite_lt_posInf _ _)
    rw [ofReal_of_nonneg (by positivity : 0 ≤ η / (4 : ℝ) ^ (m + 1))] at htr
    have htr' : (TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x)).toReal ≤ η / (4 : ℝ) ^ (m + 1) := htr
    calc (2 : ℝ) ^ (m + 1) * (TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x)).toReal
        ≤ (2 : ℝ) ^ (m + 1) * (η / (4 : ℝ) ^ (m + 1)) := mul_le_mul_of_nonneg_left htr' (by positivity)
      _ = η / (2 : ℝ) ^ (m + 1) := by
          have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
            rw [← mul_pow]; norm_num
          rw [h4]; field_simp [show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]
  have hlam_mono : MonotoneOn lam (Set.Icc a b) := fun x _ y hy hxy => by
    dsimp only [lam, lambdaMeas]
    refine mul_le_mul_of_nonneg_left (htoReal_le ?_ (hfin_Icc y hy)) (by positivity)
    exact TINT_DEF_00022_lebesgueOuter1D.mono (Set.inter_subset_inter_right U (Set.Icc_subset_Icc_right hxy))
  have hlam_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      lam y - lam x ≤ (2 : ℝ) ^ (m + 1) * (y - x) := by
    intro x hx y hy hxy
    dsimp only [lam, lambdaMeas]
    have hcov : U ∩ Set.Icc a y ⊆ (U ∩ Set.Icc a x) ∪ Set.Icc x y := by
      rintro z ⟨hzU, hza, hzy⟩
      by_cases hzx : z ≤ x
      · exact Or.inl ⟨hzU, hza, hzx⟩
      · exact Or.inr ⟨le_of_not_ge hzx, hzy⟩
    have hle : TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a y) ≤
        TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x) + ofReal (y - x) := by
      calc TINT_DEF_00022_lebesgueOuter1D (U ∩ Set.Icc a y)
          ≤ TINT_DEF_00022_lebesgueOuter1D ((U ∩ Set.Icc a x) ∪ Set.Icc x y) :=
            TINT_DEF_00022_lebesgueOuter1D.mono hcov
        _ ≤ TINT_DEF_00022_lebesgueOuter1D (U ∩ Set.Icc a x) + TINT_DEF_00022_lebesgueOuter1D (Set.Icc x y) :=
            lebesgue1D_union_le _ _
        _ = TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x) + ofReal (y - x) := by
            rw [show TINT_DEF_00022_lebesgueOuter1D (Set.Icc x y) = TINT_DEF_00022_lebesgueMeasure1D (Set.Icc x y) from rfl,
                (lebesgue1D_Icc_mem_and_vol hxy).2]; rfl
    have hfin_rhs : TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x) + ofReal (y - x) < posInf := by
      cases hμ : TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x) with
      | posInf => have := hfin_Icc x hx; rw [hμ] at this; exact (lt_irrefl _ this).elim
      | finite r hr =>
        rw [ofReal_of_nonneg (sub_nonneg.mpr hxy)]; exact finite_lt_posInf _ _
    have htr := htoReal_le hle hfin_rhs
    rw [htoReal_add (hfin_Icc x hx) (by rw [ofReal_of_nonneg (sub_nonneg.mpr hxy)]; exact finite_lt_posInf _ _),
        ofReal_of_nonneg (sub_nonneg.mpr hxy)] at htr
    have htr' : (TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a y)).toReal -
        (TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a x)).toReal ≤ y - x := by
      change _ ≤ _ + (y - x) at htr; linarith
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left htr' (by positivity)
  have hlam_cont : ContinuousOn lam (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    refine ⟨ε / ((2 : ℝ) ^ (m + 1) + 1), by positivity, fun x hx hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x₀ x with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (hlam_mono hx₀ hx hle))]
      have h1 := hlam_lip x₀ hx₀ x hx hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
      calc lam x - lam x₀ ≤ (2 : ℝ) ^ (m + 1) * (x - x₀) := h1
        _ ≤ (2 : ℝ) ^ (m + 1) * (ε / ((2 : ℝ) ^ (m + 1) + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hdist) (by positivity)
        _ < ((2 : ℝ) ^ (m + 1) + 1) * (ε / ((2 : ℝ) ^ (m + 1) + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := by field_simp [show (2 : ℝ) ^ (m + 1) + 1 ≠ 0 by positivity]
    · rw [abs_of_nonpos (sub_nonpos.mpr (hlam_mono hx hx₀ hle)), neg_sub]
      have h1 := hlam_lip x hx x₀ hx₀ hle
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdist
      calc lam x₀ - lam x ≤ (2 : ℝ) ^ (m + 1) * (x₀ - x) := h1
        _ ≤ (2 : ℝ) ^ (m + 1) * (ε / ((2 : ℝ) ^ (m + 1) + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hdist) (by positivity)
        _ < ((2 : ℝ) ^ (m + 1) + 1) * (ε / ((2 : ℝ) ^ (m + 1) + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := by field_simp [show (2 : ℝ) ^ (m + 1) + 1 ≠ 0 by positivity]
  have hlam_inc : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v → Set.Ioo u v ⊆ U →
      (2 : ℝ) ^ (m + 1) * (v - u) ≤ lam v - lam u := by
    intro u v hu hv huv hIoo
    dsimp only [lam, lambdaMeas]
    have hdisj : Disjoint (U ∩ Set.Icc a u) (Set.Ioo u v) :=
      Set.disjoint_left.mpr fun z hz1 hz2 => not_lt_of_ge hz1.2.2 hz2.1
    have hsub : (U ∩ Set.Icc a u) ∪ Set.Ioo u v ⊆ U ∩ Set.Icc a v := by
      rintro z (⟨hzU, hza, hzu⟩ | hzo)
      · exact ⟨hzU, hza, le_trans hzu (le_of_lt huv)⟩
      · exact ⟨hIoo hzo, le_trans hu.1 (le_of_lt hzo.1), le_of_lt hzo.2⟩
    have hm1 : (U ∩ Set.Icc a u) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
      TINT_DEF_00022_lebesgueSigma1D.inter_mem hU_m (lebesgue1D_Icc_mem_and_vol hu.1).1
    have hm2 := lebesgue1D_Ioo_mem_and_vol (le_of_lt huv)
    have hadd := TINT_PRO_00026_union_disjoint TINT_DEF_00022_lebesgueMeasure1D hm1 hm2.1 hdisj
    have hle : TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a u) + ofReal (v - u) ≤
        TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a v) := by
      rw [← hm2.2, ← hadd]; exact TINT_DEF_00022_lebesgueOuter1D.mono hsub
    have htr := htoReal_le hle (hfin_Icc v hv)
    rw [htoReal_add (hfin_Icc u hu) (by rw [ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt huv))]; exact finite_lt_posInf _ _),
        ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt huv))] at htr
    have htr' : v - u ≤ (TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a v)).toReal -
        (TINT_DEF_00022_lebesgueMeasure1D (U ∩ Set.Icc a u)).toReal := by
      change _ + (v - u) ≤ _ at htr; linarith
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left htr' (by positivity)
  refine ⟨hlam_a, hlam_bd, hlam_mono, hlam_cont, fun x hx h hh hxh hIoo => ?_, fun x hx h hh hxa hIoo => ?_⟩
  · have := hlam_inc x (x + h) hx ⟨by linarith [hx.1], hxh⟩ (by linarith) hIoo
    rwa [show x + h - x = h by ring] at this
  · have := hlam_inc (x - h) x ⟨hxa, by linarith [hx.2]⟩ hx (by linarith) hIoo
    rwa [show x - (x - h) = h by ring] at this

/-- Restricción de `ACG_*([a, b])` a todo subintervalo `[a, c]` con `a < c ≤ b`. -/
private lemma acgStar_restrict_right {a b c : ℝ} (_hac : a < c) (hcb : c ≤ b) {F : ℝ → ℝ}
    (hACG : TINT_DEF_00055_ACGStar a b F) :
    TINT_DEF_00055_ACGStar a c F := by
  obtain ⟨hF, E, hcov, hE⟩ := hACG
  refine ⟨hF.mono (Set.Icc_subset_Icc_right hcb), fun k => E k ∩ Set.Icc a c, fun x hx => ?_, fun k => ?_⟩
  · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov ⟨hx.1, le_trans hx.2 hcb⟩)
    exact Set.mem_iUnion.mpr ⟨k, hxk, hx⟩
  · refine ⟨Set.inter_subset_right, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hspec⟩ := (hE k).2 ε hε
    exact ⟨δ, hδ, fun p u v hI hdisj hlen =>
      hspec p u v (fun j => ⟨(hI j).1, (hI j).2.1, le_trans (hI j).2.2.1 hcb, (hI j).2.2.2.1.1, (hI j).2.2.2.2.1⟩)
        hdisj hlen⟩

/-- `TINT-THM-00079` Partes (1)–(2) (`choice-use: AC_omega`): toda `f ∈ 𝒟_*([a, b])`
pertenece a `𝒫([a, b])` con `𝒫∫_a^b f = F(b) - F(a)` para cualquier primitiva
`F ∈ ACG_*([a, b])`, y dos primitivas `ACG_*` de `f` difieren en una constante en `[a, b]`. -/
theorem TINT_THM_00079_denjoyStar_subset_perron {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00055_DenjoyStarIntegrable a b f) :
    TINT_DEF_00052_PerronIntegrable a b f ∧
    TINT_DEF_00052_perronIntegral a b f = TINT_DEF_00055_denjoyStarIntegral a b f ∧
    (∀ F : ℝ → ℝ, TINT_DEF_00055_ACGStar a b F →
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → HasDerivAt F (f x) x) →
      F b - F a = TINT_DEF_00052_perronIntegral a b f) ∧
    (∀ F₁ F₂ : ℝ → ℝ, TINT_DEF_00055_ACGStar a b F₁ → TINT_DEF_00055_ACGStar a b F₂ →
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → HasDerivAt F₁ (f x) x) →
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → HasDerivAt F₂ (f x) x) →
      ∀ x ∈ Set.Icc a b, F₁ x - F₂ x = F₁ a - F₂ a) := by
  classical
  have hcore : ∀ {c : ℝ}, a < c → ∀ F : ℝ → ℝ, TINT_DEF_00055_ACGStar a c F →
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a c → HasDerivAt F (f x) x) →
      TINT_DEF_00052_PerronIntegrable a c f ∧ TINT_DEF_00052_perronIntegral a c f = F c - F a := by
    intro c hac F0 hACG0 hae0
    let F : ℝ → ℝ := fun x => F0 x - F0 a
    have hFa : F a = 0 := sub_self _
    have hosc_shift : ∀ u v : ℝ, TINT_DEF_00055_osc F u v = TINT_DEF_00055_osc F0 u v := by
      intro u v; unfold TINT_DEF_00055_osc; congr 1; ext r; simp only [Set.mem_setOf_eq]
      constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨x, hx, y, hy, by dsimp only [F]; congr 1; ring⟩
    obtain ⟨hF0_cont, E, hcov, hE⟩ := hACG0
    have hF_cont : ContinuousOn F (Set.Icc a c) := hF0_cont.sub continuousOn_const
    let K : ℕ → Set ℝ := fun k => closure (E k) ∩ Set.Icc a c
    have hK_AC1 : ∀ k : ℕ, TINT_DEF_00055_ACStar1 a c (K k) F := fun k => by
      have hAC_E : TINT_DEF_00055_ACStar a c (E k) F := fun ε hε => by
        obtain ⟨δ, hδ, hsp⟩ := (hE k).2 ε hε
        exact ⟨δ, hδ, fun p u v hI hdisj hlen => by simp_rw [hosc_shift]; exact hsp p u v hI hdisj hlen⟩
      have hAC_K := (TINT_LEM_00019_acStar_closure hac (hE k).1 hF_cont).2 hAC_E
      exact (TINT_LEM_00019_acStar_iff_acStar1_closed hac Set.inter_subset_right
        (isClosed_closure.inter isClosed_Icc) hF_cont).mp hAC_K
    obtain ⟨N0, _, hN0_0, hN0_c⟩ := hae0
    let N : Set ℝ := N0 ∩ Set.Icc a c
    let Nk : ℕ → Set ℝ := fun k => N ∩ K k
    have hN_cov : N ⊆ ⋃ k : ℕ, Nk k := fun x hx => by
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hx.2)
      exact Set.mem_iUnion.mpr ⟨k, hx, subset_closure hxk, hx.2⟩
    have hNk_0 : ∀ k, TINT_DEF_00022_lebesgueOuter1D (Nk k) = 0 := fun k =>
      le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono (fun _ h => h.1.1)) (le_of_eq hN0_0)) (zero_le _)
    have hNk_AC1 : ∀ k, TINT_DEF_00055_ACStar1 a c (Nk k) F := fun k ε hε => by
      obtain ⟨δ, hδ, hsp⟩ := hK_AC1 k ε hε
      exact ⟨δ, hδ, fun p u v hI hdisj hlen =>
        hsp p u v (fun j => ⟨(hI j).1, (hI j).2.1, (hI j).2.2.1,
          (hI j).2.2.2.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩) hdisj hlen⟩
    have hmaj_min : ∀ ε : ℝ, 0 < ε → ∃ M m : ℝ → ℝ,
        TINT_DEF_00052_IsMajorant a c f M ∧ TINT_DEF_00052_IsMinorant a c f m ∧
        M c ≤ F c + ε ∧ F c - ε ≤ m c := by
      intro ε hε
      let η : ℕ → ℝ := fun k => ε / (5 * (2 : ℝ) ^ (k + 1))
      have hη_pos : ∀ k, 0 < η k := fun k => by positivity
      have hex_pair : ∀ k m : ℕ, ∃ (δ : ℝ) (U : Set ℝ),
          0 < δ ∧ IsOpen U ∧ Nk k ⊆ U ∧
          TINT_DEF_00022_lebesgueMeasure1D U < ofReal (min δ (η k / (4 : ℝ) ^ (m + 1))) ∧
          (∀ (p : ℕ) (u v : Fin p → ℝ),
            (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ c ∧ (u j ∈ Nk k ∨ v j ∈ Nk k)) →
            (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
            (∑ j : Fin p, (v j - u j)) < δ →
            ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) < η k / (2 : ℝ) ^ (m + 1)) := by
        intro k m
        obtain ⟨δ, hδ, hsp⟩ := hNk_AC1 k (η k / (2 : ℝ) ^ (m + 1)) (by positivity)
        have hmin_pos : 0 < min δ (η k / (4 : ℝ) ^ (m + 1)) := lt_min hδ (by positivity)
        obtain ⟨U, hU_open, hNkU, hU_lt⟩ := lebesgue1D_open_cover_of_finite hmin_pos
          (by rw [hNk_0 k]; exact finite_lt_posInf 0 le_rfl)
        rw [hNk_0 k, zero_add] at hU_lt
        exact ⟨δ, U, hδ, hU_open, hNkU, hU_lt, hsp⟩
      let δkm : ℕ → ℕ → ℝ := fun k m => (hex_pair k m).choose
      let Ukm : ℕ → ℕ → Set ℝ := fun k m => (hex_pair k m).choose_spec.choose
      have hkm_spec : ∀ k m, 0 < δkm k m ∧ IsOpen (Ukm k m) ∧ Nk k ⊆ Ukm k m ∧
          TINT_DEF_00022_lebesgueMeasure1D (Ukm k m) < ofReal (min (δkm k m) (η k / (4 : ℝ) ^ (m + 1))) ∧
          (∀ (p : ℕ) (u v : Fin p → ℝ),
            (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ c ∧ (u j ∈ Nk k ∨ v j ∈ Nk k)) →
            (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
            (∑ j : Fin p, (v j - u j)) < δkm k m →
            ∑ j : Fin p, TINT_DEF_00055_osc F (u j) (v j) < η k / (2 : ℝ) ^ (m + 1)) := fun k m =>
        (hex_pair k m).choose_spec.choose_spec
      let G : ℝ → ℝ := fun y => F (a + c - y)
      have hG_cont : ContinuousOn G (Set.Icc a c) :=
        hF_cont.comp (continuousOn_const.sub continuousOn_id) fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
      let Nk' : ℕ → Set ℝ := fun k => (fun t => a + c - t) '' Nk k
      let Ukm' : ℕ → ℕ → Set ℝ := fun k m => (fun t => a + c - t) '' Ukm k m
      let θP : ℕ → ℕ → ℝ → ℝ := fun k m x => thetaPlus a F (Nk k) (Ukm k m) x
      let θM : ℕ → ℕ → ℝ → ℝ := fun k m x =>
        thetaPlus a G (Nk' k) (Ukm' k m) c - thetaPlus a G (Nk' k) (Ukm' k m) (a + c - x)
      let lam : ℕ → ℕ → ℝ → ℝ := fun k m x => lambdaMeas a (Ukm k m) m x
      have hθP_props : ∀ k m,
          θP k m a = 0 ∧
          (∀ x ∈ Set.Icc a c, 0 ≤ θP k m x ∧ θP k m x ≤ η k / (2 : ℝ) ^ (m + 1)) ∧
          MonotoneOn (θP k m) (Set.Icc a c) ∧
          ContinuousOn (θP k m) (Set.Icc a c) ∧
          (∀ x ∈ Set.Icc a c, x ∈ Nk k → ∀ h : ℝ, 0 < h → x + h ≤ c → Set.Icc x (x + h) ⊆ Ukm k m →
            TINT_DEF_00055_osc F x (x + h) ≤ θP k m (x + h) - θP k m x) := fun k m => by
        have hs := hkm_spec k m
        have hU_lt1 : TINT_DEF_00022_lebesgueMeasure1D (Ukm k m) < ofReal (δkm k m) := by
          have hmin_nn : 0 ≤ min (δkm k m) (η k / (4 : ℝ) ^ (m + 1)) := le_of_lt (lt_min hs.1 (by positivity))
          refine lt_of_lt_of_le hs.2.2.2.1 ?_
          rw [ofReal_of_nonneg hmin_nn, ofReal_of_nonneg (le_of_lt hs.1)]
          exact min_le_left (δkm k m) (η k / (4 : ℝ) ^ (m + 1))
        exact thetaPlus_props hac (by positivity) hs.1 hF_cont (hNk_AC1 k) hs.2.2.2.2
          (fun p u v hI hdisj => sum_Ioo_lt_of_subset_open hs.1 hU_lt1 u v
            (fun j => (hI j).2.1) (fun j => Set.Subset.trans Set.Ioo_subset_Icc_self (hI j).2.2.2) hdisj)
      have hθM_props : ∀ k m,
          θM k m a = 0 ∧
          (∀ x ∈ Set.Icc a c, 0 ≤ θM k m x ∧ θM k m x ≤ η k / (2 : ℝ) ^ (m + 1)) ∧
          MonotoneOn (θM k m) (Set.Icc a c) ∧
          ContinuousOn (θM k m) (Set.Icc a c) ∧
          (∀ x ∈ Set.Icc a c, x ∈ Nk k → ∀ h : ℝ, 0 < h → a ≤ x - h → Set.Icc (x - h) x ⊆ Ukm k m →
            TINT_DEF_00055_osc F (x - h) x ≤ θM k m x - θM k m (x - h)) := fun k m => by
        have hs := hkm_spec k m
        have href := acStar1_reflect (hNk_AC1 k)
        have hU_lt1 : TINT_DEF_00022_lebesgueMeasure1D (Ukm k m) < ofReal (δkm k m) := by
          have hmin_nn : 0 ≤ min (δkm k m) (η k / (4 : ℝ) ^ (m + 1)) := le_of_lt (lt_min hs.1 (by positivity))
          refine lt_of_lt_of_le hs.2.2.2.1 ?_
          rw [ofReal_of_nonneg hmin_nn, ofReal_of_nonneg (le_of_lt hs.1)]
          exact min_le_left (δkm k m) (η k / (4 : ℝ) ^ (m + 1))
        have hδ_G : ∀ (p : ℕ) (u v : Fin p → ℝ),
            (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ c ∧ (u j ∈ Nk' k ∨ v j ∈ Nk' k)) →
            (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
            (∑ j : Fin p, (v j - u j)) < δkm k m →
            ∑ j : Fin p, TINT_DEF_00055_osc G (u j) (v j) < η k / (2 : ℝ) ^ (m + 1) := by
          intro p u v hI hdisj hlen
          have h1 := hs.2.2.2.2 p (fun j => a + c - v j) (fun j => a + c - u j)
            (fun j => ⟨by linarith [(hI j).2.2.1], by linarith [(hI j).2.1], by linarith [(hI j).1], by
              rcases (hI j).2.2.2 with ⟨t, htN, hteq⟩ | ⟨t, htN, hteq⟩
              · right; rw [← hteq, show a + c - (a + c - t) = t by ring]; exact htN
              · left; rw [← hteq, show a + c - (a + c - t) = t by ring]; exact htN⟩)
            (fun i j hne => Set.disjoint_left.mpr fun z hzi hzj => by
              have hz1 : a + c - z ∈ Set.Ioo (u i) (v i) := ⟨by linarith [hzi.2], by linarith [hzi.1]⟩
              have hz2 : a + c - z ∈ Set.Ioo (u j) (v j) := ⟨by linarith [hzj.2], by linarith [hzj.1]⟩
              exact Set.disjoint_left.mp (hdisj i j hne) hz1 hz2)
            (by have heq : ∑ j : Fin p, ((a + c - u j) - (a + c - v j)) = ∑ j : Fin p, (v j - u j) :=
                  Finset.sum_congr rfl fun j _ => by ring
                rwa [heq])
          have heq_osc : ∑ j : Fin p, TINT_DEF_00055_osc G (u j) (v j) =
              ∑ j : Fin p, TINT_DEF_00055_osc F (a + c - v j) (a + c - u j) :=
            Finset.sum_congr rfl fun j _ => href.2 (u j) (v j)
          rwa [heq_osc]
        have hU'_len : ∀ (p : ℕ) (u v : Fin p → ℝ),
            (∀ j : Fin p, a ≤ u j ∧ u j < v j ∧ v j ≤ c ∧ Set.Icc (u j) (v j) ⊆ Ukm' k m) →
            (∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
            ∑ j : Fin p, (v j - u j) < δkm k m := by
          intro p u v hI hdisj
          have h1 := sum_Ioo_lt_of_subset_open hs.1 hU_lt1 (fun j => a + c - v j) (fun j => a + c - u j)
            (fun j => by linarith [(hI j).2.1])
            (fun j z hz => by
              have hmem : a + c - z ∈ Set.Icc (u j) (v j) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
              obtain ⟨t, htU, hteq⟩ := (hI j).2.2.2 hmem
              have : t = z := by linarith
              rwa [← this])
            (fun i j hne => Set.disjoint_left.mpr fun z hzi hzj => by
              have hz1 : a + c - z ∈ Set.Ioo (u i) (v i) := ⟨by linarith [hzi.2], by linarith [hzi.1]⟩
              have hz2 : a + c - z ∈ Set.Ioo (u j) (v j) := ⟨by linarith [hzj.2], by linarith [hzj.1]⟩
              exact Set.disjoint_left.mp (hdisj i j hne) hz1 hz2)
          have heq : ∑ j : Fin p, ((a + c - u j) - (a + c - v j)) = ∑ j : Fin p, (v j - u j) :=
            Finset.sum_congr rfl fun j _ => by ring
          rwa [heq] at h1
        have hP := thetaPlus_props hac (by positivity) hs.1 hG_cont href.1 hδ_G hU'_len
        refine ⟨by dsimp only [θM]; rw [show a + c - a = c by ring, sub_self], fun x hx => ?_,
          fun x hx y hy hxy => ?_, ?_, fun x hx hxN h hh hxa hIcc => ?_⟩
        · have hrx : a + c - x ∈ Set.Icc a c := ⟨by linarith [hx.2], by linarith [hx.1]⟩
          have hle1 := hP.2.2.1 hrx ⟨le_of_lt hac, le_rfl⟩ hrx.2
          have hbd1 := hP.2.1 c ⟨le_of_lt hac, le_rfl⟩
          have hbd2 := hP.2.1 (a + c - x) hrx
          dsimp only [θM]; exact ⟨by linarith, by linarith⟩
        · have hrx : a + c - x ∈ Set.Icc a c := ⟨by linarith [hx.2], by linarith [hx.1]⟩
          have hry : a + c - y ∈ Set.Icc a c := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          have hle := hP.2.2.1 hry hrx (by linarith)
          dsimp only [θM]; linarith
        · exact continuousOn_const.sub (hP.2.2.2.1.comp (continuousOn_const.sub continuousOn_id)
            fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)
        · have hrx : a + c - x ∈ Set.Icc a c := ⟨by linarith [hx.2], by linarith [hx.1]⟩
          have hrxN : a + c - x ∈ Nk' k := ⟨x, hxN, rfl⟩
          have hdom := hP.2.2.2.2 (a + c - x) hrx hrxN h hh (by linarith) (fun z hz => by
            refine ⟨a + c - z, hIcc ⟨by linarith [hz.2], by linarith [hz.1]⟩, by ring⟩)
          have hosc_eq := href.2 (a + c - x) (a + c - x + h)
          rw [show a + c - (a + c - x + h) = x - h by ring, show a + c - (a + c - x) = x by ring] at hosc_eq
          dsimp only [θM]
          rw [show a + c - (x - h) = a + c - x + h by ring]
          linarith
      have hlam_p : ∀ k m,
          lam k m a = 0 ∧
          (∀ x ∈ Set.Icc a c, 0 ≤ lam k m x ∧ lam k m x ≤ η k / (2 : ℝ) ^ (m + 1)) ∧
          MonotoneOn (lam k m) (Set.Icc a c) ∧
          ContinuousOn (lam k m) (Set.Icc a c) ∧
          (∀ x ∈ Set.Icc a c, ∀ h : ℝ, 0 < h → x + h ≤ c → Set.Ioo x (x + h) ⊆ Ukm k m →
            (2 : ℝ) ^ (m + 1) * h ≤ lam k m (x + h) - lam k m x) ∧
          (∀ x ∈ Set.Icc a c, ∀ h : ℝ, 0 < h → a ≤ x - h → Set.Ioo (x - h) x ⊆ Ukm k m →
            (2 : ℝ) ^ (m + 1) * h ≤ lam k m x - lam k m (x - h)) := fun k m => by
        have hs := hkm_spec k m
        have hU_lt2 : TINT_DEF_00022_lebesgueMeasure1D (Ukm k m) < ofReal (η k / (4 : ℝ) ^ (m + 1)) := by
          have hmin_nn : 0 ≤ min (δkm k m) (η k / (4 : ℝ) ^ (m + 1)) := le_of_lt (lt_min hs.1 (by positivity))
          have h4_nn : 0 ≤ η k / (4 : ℝ) ^ (m + 1) := by positivity
          refine lt_of_lt_of_le hs.2.2.2.1 ?_
          rw [ofReal_of_nonneg hmin_nn, ofReal_of_nonneg h4_nn]
          exact min_le_right (δkm k m) (η k / (4 : ℝ) ^ (m + 1))
        exact lambdaMeas_props hac (hη_pos k) m hs.2.1 hU_lt2
      have hgeom_sum : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) ∧
          (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
        have hs : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        have hshift : (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) = fun m => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          ext m; rw [pow_succ']
        rw [hshift]
        refine ⟨hs.mul_left (1 / 2), ?_⟩
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      let term : ℕ → ℕ → ℝ → ℝ := fun k m x => θP k m x + θM k m x + lam k m x
      let phiK : ℕ → ℝ → ℝ := fun k x => ∑' m : ℕ, term k m x
      let phi : ℝ → ℝ := fun x => ∑' k : ℕ, phiK k x
      have hterm_bd : ∀ k m, ∀ x ∈ Set.Icc a c, 0 ≤ term k m x ∧ term k m x ≤ (3 * η k) * (1 / 2 : ℝ) ^ (m + 1) :=
        fun k m x hx => by
          have h1 := (hθP_props k m).2.1 x hx
          have h2 := (hθM_props k m).2.1 x hx
          have h3 := (hlam_p k m).2.1 x hx
          have heq : (3 * η k) * (1 / 2 : ℝ) ^ (m + 1) = 3 * (η k / (2 : ℝ) ^ (m + 1)) := by
            rw [one_div, inv_pow]; ring
          dsimp only [term]; constructor <;> linarith
      have hterm_sum : ∀ k, ∀ x ∈ Set.Icc a c, Summable (fun m => term k m x) := fun k x hx =>
        Summable.of_nonneg_of_le (fun m => (hterm_bd k m x hx).1) (fun m => (hterm_bd k m x hx).2)
          (hgeom_sum.1.mul_left (3 * η k))
      have hphiK_a : ∀ k, phiK k a = 0 := fun k => by
        dsimp only [phiK, term]
        have h0 : ∀ m, θP k m a + θM k m a + lam k m a = 0 := fun m => by
          rw [(hθP_props k m).1, (hθM_props k m).1, (hlam_p k m).1]; ring
        simp_rw [h0, tsum_zero]
      have hphiK_bd : ∀ k, ∀ x ∈ Set.Icc a c, 0 ≤ phiK k x ∧ phiK k x ≤ (3 * ε / 5) * (1 / 2 : ℝ) ^ (k + 1) :=
        fun k x hx => by
          have hnn : 0 ≤ phiK k x := tsum_nonneg fun m => (hterm_bd k m x hx).1
          have hle : phiK k x ≤ ∑' m, (3 * η k) * (1 / 2 : ℝ) ^ (m + 1) :=
            (hterm_sum k x hx).tsum_le_tsum (fun m => (hterm_bd k m x hx).2) (hgeom_sum.1.mul_left (3 * η k))
          rw [tsum_mul_left, hgeom_sum.2, mul_one] at hle
          have heq : 3 * η k = (3 * ε / 5) * (1 / 2 : ℝ) ^ (k + 1) := by
            dsimp only [η]; rw [one_div, inv_pow]; ring
          exact ⟨hnn, heq ▸ hle⟩
      have hphiK_mono : ∀ k, MonotoneOn (phiK k) (Set.Icc a c) := fun k x hx y hy hxy =>
        (hterm_sum k x hx).tsum_le_tsum (fun m => by
          dsimp only [term]
          linarith [(hθP_props k m).2.2.1 hx hy hxy, (hθM_props k m).2.2.1 hx hy hxy, (hlam_p k m).2.2.1 hx hy hxy])
          (hterm_sum k y hy)
      have hphiK_cont : ∀ k, ContinuousOn (phiK k) (Set.Icc a c) := fun k =>
        continuousOn_tsum (fun m => ((hθP_props k m).2.2.2.1.add (hθM_props k m).2.2.2.1).add (hlam_p k m).2.2.2.1)
          (hgeom_sum.1.mul_left (3 * η k))
          (fun m x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (hterm_bd k m x hx).1]; exact (hterm_bd k m x hx).2)
      have hphi_sum : ∀ x ∈ Set.Icc a c, Summable (fun k => phiK k x) := fun x hx =>
        Summable.of_nonneg_of_le (fun k => (hphiK_bd k x hx).1) (fun k => (hphiK_bd k x hx).2)
          (hgeom_sum.1.mul_left (3 * ε / 5))
      have hphi_a : phi a = 0 := by dsimp only [phi]; simp_rw [hphiK_a, tsum_zero]
      have hphi_c : phi c ≤ 3 * ε / 5 := by
        have hle := (hphi_sum c ⟨le_of_lt hac, le_rfl⟩).tsum_le_tsum
          (fun k => (hphiK_bd k c ⟨le_of_lt hac, le_rfl⟩).2) (hgeom_sum.1.mul_left (3 * ε / 5))
        rwa [tsum_mul_left, hgeom_sum.2, mul_one] at hle
      have hphi_mono : MonotoneOn phi (Set.Icc a c) := fun x hx y hy hxy =>
        (hphi_sum x hx).tsum_le_tsum (fun k => hphiK_mono k hx hy hxy) (hphi_sum y hy)
      have hphi_cont : ContinuousOn phi (Set.Icc a c) :=
        continuousOn_tsum hphiK_cont (hgeom_sum.1.mul_left (3 * ε / 5))
          (fun k x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (hphiK_bd k x hx).1]; exact (hphiK_bd k x hx).2)
      have hphi_dom_R : ∀ k, ∀ x ∈ Set.Icc a c, x ∈ Nk k → ∀ L : ℝ,
          ∃ ρ > 0, ∀ h : ℝ, 0 < h → h < ρ → x + h ≤ c →
            |F (x + h) - F x| + L * h ≤ phi (x + h) - phi x := by
        intro k x hx hxN L
        let M₀ : ℕ := max 1 (Nat.ceil |L| + 1)
        have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
        have hM₀_L : L ≤ (M₀ : ℝ) := by
          have h1 : |L| ≤ (Nat.ceil |L| : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil |L| + 1 : ℕ) ≤ M₀ := le_max_right _ _
          have h3 : (Nat.ceil |L| : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast h2
          linarith [le_abs_self L]
        have hopen_inter : IsOpen (⋂ m ∈ Finset.range M₀, Ukm k m) :=
          isOpen_biInter_finset fun m _ => (hkm_spec k m).2.1
        have hx_inter : x ∈ ⋂ m ∈ Finset.range M₀, Ukm k m :=
          Set.mem_iInter₂.mpr fun m _ => (hkm_spec k m).2.2.1 hxN
        obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen_inter x hx_inter
        refine ⟨ρ, hρ, fun h hh hhρ hxh => ?_⟩
        have hxhI : x + h ∈ Set.Icc a c := ⟨by linarith [hx.1], hxh⟩
        have hIcc_U : ∀ m ∈ Finset.range M₀, Set.Icc x (x + h) ⊆ Ukm k m := fun m hm z hz => by
          have hdist : dist z x < ρ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2]
          exact Set.mem_iInter₂.mp (hball hdist) m hm
        have hphi_ge_k : phiK k (x + h) - phiK k x ≤ phi (x + h) - phi x := by
          rw [show phi (x + h) - phi x = ∑' j, (phiK j (x + h) - phiK j x) from
            ((hphi_sum (x + h) hxhI).tsum_sub (hphi_sum x hx)).symm]
          exact ((hphi_sum (x + h) hxhI).sub (hphi_sum x hx)).le_tsum k
            (fun j _ => sub_nonneg.mpr (hphiK_mono j hx hxhI (by linarith)))
        have hphiK_ge_sum : ∑ m ∈ Finset.range M₀, (term k m (x + h) - term k m x) ≤ phiK k (x + h) - phiK k x := by
          rw [show phiK k (x + h) - phiK k x = ∑' m, (term k m (x + h) - term k m x) from
            ((hterm_sum k (x + h) hxhI).tsum_sub (hterm_sum k x hx)).symm]
          exact ((hterm_sum k (x + h) hxhI).sub (hterm_sum k x hx)).sum_le_tsum (Finset.range M₀)
            (fun m _ => by
              dsimp only [term]
              linarith [(hθP_props k m).2.2.1 hx hxhI (by linarith),
                        (hθM_props k m).2.2.1 hx hxhI (by linarith),
                        (hlam_p k m).2.2.1 hx hxhI (by linarith)])
        have hterm_ge : ∀ m ∈ Finset.range M₀, |F (x + h) - F x| + h ≤ term k m (x + h) - term k m x := fun m hm => by
          have h1 := (hθP_props k m).2.2.2.2 x hx hxN h hh hxh (hIcc_U m hm)
          have h1' : |F (x + h) - F x| ≤ TINT_DEF_00055_osc F x (x + h) :=
            abs_sub_le_osc hF_cont hx.1 (by linarith) hxh ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
          have h2 : 0 ≤ θM k m (x + h) - θM k m x := sub_nonneg.mpr ((hθM_props k m).2.2.1 hx hxhI (by linarith))
          have h3 := (hlam_p k m).2.2.2.2.1 x hx h hh hxh (Set.Subset.trans Set.Ioo_subset_Icc_self (hIcc_U m hm))
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          dsimp only [term]; nlinarith
        have hsum_ge : (M₀ : ℝ) * (|F (x + h) - F x| + h) ≤ ∑ m ∈ Finset.range M₀, (term k m (x + h) - term k m x) := by
          calc (M₀ : ℝ) * (|F (x + h) - F x| + h)
              = ∑ _m ∈ Finset.range M₀, (|F (x + h) - F x| + h) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ ∑ m ∈ Finset.range M₀, (term k m (x + h) - term k m x) := Finset.sum_le_sum hterm_ge
        have hM₀_real : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
        nlinarith [abs_nonneg (F (x + h) - F x)]
      have hphi_dom_L : ∀ k, ∀ x ∈ Set.Icc a c, x ∈ Nk k → ∀ L : ℝ,
          ∃ ρ > 0, ∀ h : ℝ, 0 < h → h < ρ → a ≤ x - h →
            |F x - F (x - h)| + L * h ≤ phi x - phi (x - h) := by
        intro k x hx hxN L
        let M₀ : ℕ := max 1 (Nat.ceil |L| + 1)
        have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
        have hM₀_L : L ≤ (M₀ : ℝ) := by
          have h1 : |L| ≤ (Nat.ceil |L| : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil |L| + 1 : ℕ) ≤ M₀ := le_max_right _ _
          have h3 : (Nat.ceil |L| : ℝ) + 1 ≤ (M₀ : ℝ) := by exact_mod_cast h2
          linarith [le_abs_self L]
        have hopen_inter : IsOpen (⋂ m ∈ Finset.range M₀, Ukm k m) :=
          isOpen_biInter_finset fun m _ => (hkm_spec k m).2.1
        have hx_inter : x ∈ ⋂ m ∈ Finset.range M₀, Ukm k m :=
          Set.mem_iInter₂.mpr fun m _ => (hkm_spec k m).2.2.1 hxN
        obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen_inter x hx_inter
        refine ⟨ρ, hρ, fun h hh hhρ hxa => ?_⟩
        have hxhI : x - h ∈ Set.Icc a c := ⟨hxa, by linarith [hx.2]⟩
        have hIcc_U : ∀ m ∈ Finset.range M₀, Set.Icc (x - h) x ⊆ Ukm k m := fun m hm z hz => by
          have hdist : dist z x < ρ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2)]; linarith [hz.1]
          exact Set.mem_iInter₂.mp (hball hdist) m hm
        have hphi_ge_k : phiK k x - phiK k (x - h) ≤ phi x - phi (x - h) := by
          rw [show phi x - phi (x - h) = ∑' j, (phiK j x - phiK j (x - h)) from
            ((hphi_sum x hx).tsum_sub (hphi_sum (x - h) hxhI)).symm]
          exact ((hphi_sum x hx).sub (hphi_sum (x - h) hxhI)).le_tsum k
            (fun j _ => sub_nonneg.mpr (hphiK_mono j hxhI hx (by linarith)))
        have hphiK_ge_sum : ∑ m ∈ Finset.range M₀, (term k m x - term k m (x - h)) ≤ phiK k x - phiK k (x - h) := by
          rw [show phiK k x - phiK k (x - h) = ∑' m, (term k m x - term k m (x - h)) from
            ((hterm_sum k x hx).tsum_sub (hterm_sum k (x - h) hxhI)).symm]
          exact ((hterm_sum k x hx).sub (hterm_sum k (x - h) hxhI)).sum_le_tsum (Finset.range M₀)
            (fun m _ => by
              dsimp only [term]
              linarith [(hθP_props k m).2.2.1 hxhI hx (by linarith),
                        (hθM_props k m).2.2.1 hxhI hx (by linarith),
                        (hlam_p k m).2.2.1 hxhI hx (by linarith)])
        have hterm_ge : ∀ m ∈ Finset.range M₀, |F x - F (x - h)| + h ≤ term k m x - term k m (x - h) := fun m hm => by
          have h1 := (hθM_props k m).2.2.2.2 x hx hxN h hh hxa (hIcc_U m hm)
          have h1' : |F x - F (x - h)| ≤ TINT_DEF_00055_osc F (x - h) x :=
            abs_sub_le_osc hF_cont hxa (by linarith) hx.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
          have h2 : 0 ≤ θP k m x - θP k m (x - h) := sub_nonneg.mpr ((hθP_props k m).2.2.1 hxhI hx (by linarith))
          have h3 := (hlam_p k m).2.2.2.2.2 x hx h hh hxa (Set.Subset.trans Set.Ioo_subset_Icc_self (hIcc_U m hm))
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          dsimp only [term]; nlinarith
        have hsum_ge : (M₀ : ℝ) * (|F x - F (x - h)| + h) ≤ ∑ m ∈ Finset.range M₀, (term k m x - term k m (x - h)) := by
          calc (M₀ : ℝ) * (|F x - F (x - h)| + h)
              = ∑ _m ∈ Finset.range M₀, (|F x - F (x - h)| + h) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ ∑ m ∈ Finset.range M₀, (term k m x - term k m (x - h)) := Finset.sum_le_sum hterm_ge
        have hM₀_real : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
        nlinarith [abs_nonneg (F x - F (x - h))]
      let M : ℝ → ℝ := fun x => F x + phi x
      let m : ℝ → ℝ := fun x => F x - phi x
      have hM_maj : TINT_DEF_00052_IsMajorant a c f M := by
        refine ⟨hF_cont.add hphi_cont, by dsimp only [M]; rw [hFa, hphi_a, add_zero], fun x hx => ?_, fun x hx => ?_⟩
        · have hge : TINT_DEF_00015_ExtReal.finite (f x) ≤ TINT_DEF_00043_diniLowerRight a c M x := by
            by_cases hxN : x ∈ N
            · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hN_cov hxN)
              obtain ⟨ρ, hρ, hdom⟩ := hphi_dom_R k x ⟨hx.1, le_of_lt hx.2⟩ hxk (f x)
              refine gu_le_diniLowerRight_of_eventually hρ fun h hh hhδ => ?_
              have hd := hdom h hh (lt_of_lt_of_le hhδ (min_le_left _ _)) (by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)])
              rw [le_div_iff₀ hh]
              dsimp only [M]; linarith [neg_abs_le (F (x + h) - F x)]
            · have hxN0 : x ∉ N0 := fun h => hxN ⟨h, hx.1, le_of_lt hx.2⟩
              have hderiv : HasDerivAt F (f x) x := (hN0_c x hxN0 ⟨hx.1, le_of_lt hx.2⟩).sub_const (F0 a)
              cases hv : TINT_DEF_00043_diniLowerRight a c M x with
              | posInf => exact gu_ext_le_posInf _
              | negInf =>
                obtain ⟨ρ, hρ, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) 1 zero_lt_one
                have hle := gu_le_diniLowerRight_of_eventually (a := a) (b := c) (f := M) (x := x) (r := f x - 1) hρ fun h hh hhδ => by
                  have hne : x + h ≠ x := by linarith
                  have h1 := hsl hne (by rw [Real.dist_eq, show x + h - x = h by ring, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
                  rw [Real.dist_eq] at h1
                  have h1' := (abs_lt.mp h1).1
                  change -1 < (x + h - x)⁻¹ * (F (x + h) - F x) - f x at h1'
                  rw [show x + h - x = h by ring, ← div_eq_inv_mul] at h1'
                  have hph : 0 ≤ phi (x + h) - phi x :=
                    sub_nonneg.mpr (hphi_mono ⟨hx.1, le_of_lt hx.2⟩ ⟨by linarith [hx.1], by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)]⟩ (by linarith))
                  have hMrew : (M (x + h) - M x) / h = (F (x + h) - F x) / h + (phi (x + h) - phi x) / h := by dsimp only [M]; ring
                  rw [hMrew]; linarith [div_nonneg hph (le_of_lt hh)]
                rw [hv] at hle; exact (nomatch hle)
              | finite s =>
                refine gu_ext_finite_le_iff.mpr (le_of_forall_pos_le_add fun γ hγ => ?_)
                obtain ⟨ρ, hρ, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) γ hγ
                have hle := gu_le_diniLowerRight_of_eventually (a := a) (b := c) (f := M) (x := x) (r := f x - γ) hρ fun h hh hhδ => by
                  have hne : x + h ≠ x := by linarith
                  have h1 := hsl hne (by rw [Real.dist_eq, show x + h - x = h by ring, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
                  rw [Real.dist_eq] at h1
                  have h1' := (abs_lt.mp h1).1
                  change -γ < (x + h - x)⁻¹ * (F (x + h) - F x) - f x at h1'
                  rw [show x + h - x = h by ring, ← div_eq_inv_mul] at h1'
                  have hph : 0 ≤ phi (x + h) - phi x :=
                    sub_nonneg.mpr (hphi_mono ⟨hx.1, le_of_lt hx.2⟩ ⟨by linarith [hx.1], by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)]⟩ (by linarith))
                  have hMrew : (M (x + h) - M x) / h = (F (x + h) - F x) / h + (phi (x + h) - phi x) / h := by dsimp only [M]; ring
                  rw [hMrew]; linarith [div_nonneg hph (le_of_lt hh)]
                rw [hv] at hle; have hle' := gu_ext_finite_le_iff.mp hle; linarith
          exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hge, hge⟩
        · have hge : TINT_DEF_00015_ExtReal.finite (f x) ≤ TINT_DEF_00043_diniLowerLeft a c M x := by
            by_cases hxN : x ∈ N
            · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hN_cov hxN)
              obtain ⟨ρ, hρ, hdom⟩ := hphi_dom_L k x ⟨le_of_lt hx.1, hx.2⟩ hxk (f x)
              refine gu_le_diniLowerLeft_of_eventually hρ fun h hh hhδ => ?_
              have hd := hdom h hh (lt_of_lt_of_le hhδ (min_le_left _ _)) (by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)])
              rw [le_div_iff₀ hh]
              dsimp only [M]; linarith [neg_abs_le (F x - F (x - h))]
            · have hxN0 : x ∉ N0 := fun h => hxN ⟨h, le_of_lt hx.1, hx.2⟩
              have hderiv : HasDerivAt F (f x) x := (hN0_c x hxN0 ⟨le_of_lt hx.1, hx.2⟩).sub_const (F0 a)
              cases hv : TINT_DEF_00043_diniLowerLeft a c M x with
              | posInf => exact gu_ext_le_posInf _
              | negInf =>
                obtain ⟨ρ, hρ, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) 1 zero_lt_one
                have hle := gu_le_diniLowerLeft_of_eventually (a := a) (b := c) (f := M) (x := x) (r := f x - 1) hρ fun h hh hhδ => by
                  have hne : x - h ≠ x := by linarith
                  have h1 := hsl hne (by rw [Real.dist_eq, show x - h - x = -h by ring, abs_neg, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
                  rw [Real.dist_eq] at h1
                  have h1' := (abs_lt.mp h1).1
                  change -1 < (x - h - x)⁻¹ * (F (x - h) - F x) - f x at h1'
                  have hrew : (x - h - x)⁻¹ * (F (x - h) - F x) = (F x - F (x - h)) / h := by
                    have hne1 : h ≠ 0 := ne_of_gt hh
                    have hne2 : x - h - x ≠ 0 := by linarith
                    field_simp [hne1, hne2]; ring
                  rw [hrew] at h1'
                  have hph : 0 ≤ phi x - phi (x - h) :=
                    sub_nonneg.mpr (hphi_mono ⟨by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)], by linarith [hx.2]⟩ ⟨le_of_lt hx.1, hx.2⟩ (by linarith))
                  have hMrew : (M x - M (x - h)) / h = (F x - F (x - h)) / h + (phi x - phi (x - h)) / h := by dsimp only [M]; ring
                  rw [hMrew]; linarith [div_nonneg hph (le_of_lt hh)]
                rw [hv] at hle; exact (nomatch hle)
              | finite s =>
                refine gu_ext_finite_le_iff.mpr (le_of_forall_pos_le_add fun γ hγ => ?_)
                obtain ⟨ρ, hρ, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) γ hγ
                have hle := gu_le_diniLowerLeft_of_eventually (a := a) (b := c) (f := M) (x := x) (r := f x - γ) hρ fun h hh hhδ => by
                  have hne : x - h ≠ x := by linarith
                  have h1 := hsl hne (by rw [Real.dist_eq, show x - h - x = -h by ring, abs_neg, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
                  rw [Real.dist_eq] at h1
                  have h1' := (abs_lt.mp h1).1
                  change -γ < (x - h - x)⁻¹ * (F (x - h) - F x) - f x at h1'
                  have hrew : (x - h - x)⁻¹ * (F (x - h) - F x) = (F x - F (x - h)) / h := by
                    have hne1 : h ≠ 0 := ne_of_gt hh
                    have hne2 : x - h - x ≠ 0 := by linarith
                    field_simp [hne1, hne2]; ring
                  rw [hrew] at h1'
                  have hph : 0 ≤ phi x - phi (x - h) :=
                    sub_nonneg.mpr (hphi_mono ⟨by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)], by linarith [hx.2]⟩ ⟨le_of_lt hx.1, hx.2⟩ (by linarith))
                  have hMrew : (M x - M (x - h)) / h = (F x - F (x - h)) / h + (phi x - phi (x - h)) / h := by dsimp only [M]; ring
                  rw [hMrew]; linarith [div_nonneg hph (le_of_lt hh)]
                rw [hv] at hle; have hle' := gu_ext_finite_le_iff.mp hle; linarith
          exact ⟨lt_of_lt_of_le (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]) hge, hge⟩
      have hm_min : TINT_DEF_00052_IsMinorant a c f m := by
        refine ⟨hF_cont.sub hphi_cont, by dsimp only [m]; rw [hFa, hphi_a, sub_zero], fun x hx => ?_, fun x hx => ?_⟩
        · have hle : TINT_DEF_00043_diniUpperRight a c m x ≤ TINT_DEF_00015_ExtReal.finite (f x) := by
            by_cases hxN : x ∈ N
            · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hN_cov hxN)
              obtain ⟨ρ, hρ, hdom⟩ := hphi_dom_R k x ⟨hx.1, le_of_lt hx.2⟩ hxk (-f x)
              refine gu_diniUpperRight_le_of_eventually hρ fun h hh hhδ => ?_
              have hd := hdom h hh (lt_of_lt_of_le hhδ (min_le_left _ _)) (by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)])
              rw [div_le_iff₀ hh]
              dsimp only [m]; linarith [le_abs_self (F (x + h) - F x)]
            · have hxN0 : x ∉ N0 := fun h => hxN ⟨h, hx.1, le_of_lt hx.2⟩
              have hderiv : HasDerivAt F (f x) x := (hN0_c x hxN0 ⟨hx.1, le_of_lt hx.2⟩).sub_const (F0 a)
              cases hv : TINT_DEF_00043_diniUpperRight a c m x with
              | negInf => exact gu_ext_negInf_le _
              | posInf =>
                obtain ⟨ρ, hρ, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) 1 zero_lt_one
                have hle' := gu_diniUpperRight_le_of_eventually (a := a) (b := c) (f := m) (x := x) (r := f x + 1) hρ fun h hh hhδ => by
                  have hne : x + h ≠ x := by linarith
                  have h1 := hsl hne (by rw [Real.dist_eq, show x + h - x = h by ring, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
                  rw [Real.dist_eq] at h1
                  have h1' := (abs_lt.mp h1).2
                  change (x + h - x)⁻¹ * (F (x + h) - F x) - f x < 1 at h1'
                  rw [show x + h - x = h by ring, ← div_eq_inv_mul] at h1'
                  have hph : 0 ≤ phi (x + h) - phi x :=
                    sub_nonneg.mpr (hphi_mono ⟨hx.1, le_of_lt hx.2⟩ ⟨by linarith [hx.1], by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)]⟩ (by linarith))
                  have hmrew : (m (x + h) - m x) / h = (F (x + h) - F x) / h - (phi (x + h) - phi x) / h := by dsimp only [m]; ring
                  rw [hmrew]; linarith [div_nonneg hph (le_of_lt hh)]
                rw [hv] at hle'; exact (nomatch hle')
              | finite s =>
                refine gu_ext_finite_le_iff.mpr (le_of_forall_pos_le_add fun γ hγ => ?_)
                obtain ⟨ρ, hρ, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) γ hγ
                have hle' := gu_diniUpperRight_le_of_eventually (a := a) (b := c) (f := m) (x := x) (r := f x + γ) hρ fun h hh hhδ => by
                  have hne : x + h ≠ x := by linarith
                  have h1 := hsl hne (by rw [Real.dist_eq, show x + h - x = h by ring, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
                  rw [Real.dist_eq] at h1
                  have h1' := (abs_lt.mp h1).2
                  change (x + h - x)⁻¹ * (F (x + h) - F x) - f x < γ at h1'
                  rw [show x + h - x = h by ring, ← div_eq_inv_mul] at h1'
                  have hph : 0 ≤ phi (x + h) - phi x :=
                    sub_nonneg.mpr (hphi_mono ⟨hx.1, le_of_lt hx.2⟩ ⟨by linarith [hx.1], by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)]⟩ (by linarith))
                  have hmrew : (m (x + h) - m x) / h = (F (x + h) - F x) / h - (phi (x + h) - phi x) / h := by dsimp only [m]; ring
                  rw [hmrew]; linarith [div_nonneg hph (le_of_lt hh)]
                rw [hv] at hle'; exact gu_ext_finite_le_iff.mp hle'
          exact ⟨lt_of_le_of_lt hle (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]), hle⟩
        · have hle : TINT_DEF_00043_diniUpperLeft a c m x ≤ TINT_DEF_00015_ExtReal.finite (f x) := by
            by_cases hxN : x ∈ N
            · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hN_cov hxN)
              obtain ⟨ρ, hρ, hdom⟩ := hphi_dom_L k x ⟨le_of_lt hx.1, hx.2⟩ hxk (-f x)
              refine gu_diniUpperLeft_le_of_eventually hρ fun h hh hhδ => ?_
              have hd := hdom h hh (lt_of_lt_of_le hhδ (min_le_left _ _)) (by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)])
              rw [div_le_iff₀ hh]
              dsimp only [m]; linarith [le_abs_self (F x - F (x - h))]
            · have hxN0 : x ∉ N0 := fun h => hxN ⟨h, le_of_lt hx.1, hx.2⟩
              have hderiv : HasDerivAt F (f x) x := (hN0_c x hxN0 ⟨le_of_lt hx.1, hx.2⟩).sub_const (F0 a)
              cases hv : TINT_DEF_00043_diniUpperLeft a c m x with
              | negInf => exact gu_ext_negInf_le _
              | posInf =>
                obtain ⟨ρ, hρ, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) 1 zero_lt_one
                have hle' := gu_diniUpperLeft_le_of_eventually (a := a) (b := c) (f := m) (x := x) (r := f x + 1) hρ fun h hh hhδ => by
                  have hne : x - h ≠ x := by linarith
                  have h1 := hsl hne (by rw [Real.dist_eq, show x - h - x = -h by ring, abs_neg, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
                  rw [Real.dist_eq] at h1
                  have h1' := (abs_lt.mp h1).2
                  change (x - h - x)⁻¹ * (F (x - h) - F x) - f x < 1 at h1'
                  have hrew : (x - h - x)⁻¹ * (F (x - h) - F x) = (F x - F (x - h)) / h := by
                    have hne1 : h ≠ 0 := ne_of_gt hh
                    have hne2 : x - h - x ≠ 0 := by linarith
                    field_simp [hne1, hne2]; ring
                  rw [hrew] at h1'
                  have hph : 0 ≤ phi x - phi (x - h) :=
                    sub_nonneg.mpr (hphi_mono ⟨by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)], by linarith [hx.2]⟩ ⟨le_of_lt hx.1, hx.2⟩ (by linarith))
                  have hmrew : (m x - m (x - h)) / h = (F x - F (x - h)) / h - (phi x - phi (x - h)) / h := by dsimp only [m]; ring
                  rw [hmrew]; linarith [div_nonneg hph (le_of_lt hh)]
                rw [hv] at hle'; exact (nomatch hle')
              | finite s =>
                refine gu_ext_finite_le_iff.mpr (le_of_forall_pos_le_add fun γ hγ => ?_)
                obtain ⟨ρ, hρ, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv) γ hγ
                have hle' := gu_diniUpperLeft_le_of_eventually (a := a) (b := c) (f := m) (x := x) (r := f x + γ) hρ fun h hh hhδ => by
                  have hne : x - h ≠ x := by linarith
                  have h1 := hsl hne (by rw [Real.dist_eq, show x - h - x = -h by ring, abs_neg, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
                  rw [Real.dist_eq] at h1
                  have h1' := (abs_lt.mp h1).2
                  change (x - h - x)⁻¹ * (F (x - h) - F x) - f x < γ at h1'
                  have hrew : (x - h - x)⁻¹ * (F (x - h) - F x) = (F x - F (x - h)) / h := by
                    have hne1 : h ≠ 0 := ne_of_gt hh
                    have hne2 : x - h - x ≠ 0 := by linarith
                    field_simp [hne1, hne2]; ring
                  rw [hrew] at h1'
                  have hph : 0 ≤ phi x - phi (x - h) :=
                    sub_nonneg.mpr (hphi_mono ⟨by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)], by linarith [hx.2]⟩ ⟨le_of_lt hx.1, hx.2⟩ (by linarith))
                  have hmrew : (m x - m (x - h)) / h = (F x - F (x - h)) / h - (phi x - phi (x - h)) / h := by dsimp only [m]; ring
                  rw [hmrew]; linarith [div_nonneg hph (le_of_lt hh)]
                rw [hv] at hle'; exact gu_ext_finite_le_iff.mp hle'
          exact ⟨lt_of_le_of_lt hle (by simp [LT.lt, TINT_DEF_00015_ExtReal.lt]), hle⟩
      exact ⟨M, m, hM_maj, hm_min, by dsimp only [M]; linarith, by dsimp only [m]; linarith⟩
    obtain ⟨M₁, m₁, hM₁, hm₁, _, _⟩ := hmaj_min 1 zero_lt_one
    have hlo_eq : TINT_DEF_00052_lowerPerron a c f = .finite (F c) := by
      have hsep := (TINT_PRO_00059_separation hac (f := f)).2
      have hhi_le : TINT_DEF_00052_upperPerron a c f ≤ .finite (F c) := by
        cases hv : TINT_DEF_00052_upperPerron a c f with
        | negInf => exact gu_ext_negInf_le _
        | posInf =>
          have h1 : TINT_DEF_00052_upperPerron a c f ≤ .finite (M₁ c) :=
            gu_extInf_le_of_mem ⟨M₁, hM₁, rfl⟩
          rw [hv] at h1; exact (nomatch h1)
        | finite r =>
          refine gu_ext_finite_le_iff.mpr (le_of_forall_pos_le_add fun ε hε => ?_)
          obtain ⟨M, _, hM, _, hMc, _⟩ := hmaj_min ε hε
          have h1 : TINT_DEF_00052_upperPerron a c f ≤ .finite (M c) := gu_extInf_le_of_mem ⟨M, hM, rfl⟩
          rw [hv] at h1; linarith [gu_ext_finite_le_iff.mp h1]
      have hlo_ge : .finite (F c) ≤ TINT_DEF_00052_lowerPerron a c f := by
        cases hv : TINT_DEF_00052_lowerPerron a c f with
        | posInf => exact gu_ext_le_posInf _
        | negInf =>
          have h1 : .finite (m₁ c) ≤ TINT_DEF_00052_lowerPerron a c f :=
            gu_ext_le_extSup_of_mem ⟨m₁, hm₁, rfl⟩
          rw [hv] at h1; exact (nomatch h1)
        | finite r =>
          refine gu_ext_finite_le_iff.mpr (le_of_forall_pos_le_add fun ε hε => ?_)
          obtain ⟨_, m, _, hm, _, hmc⟩ := hmaj_min ε hε
          have h1 : .finite (m c) ≤ TINT_DEF_00052_lowerPerron a c f := gu_ext_le_extSup_of_mem ⟨m, hm, rfl⟩
          rw [hv] at h1; linarith [gu_ext_finite_le_iff.mp h1]
      exact le_antisymm (le_trans hsep hhi_le) hlo_ge
    have hhi_eq : TINT_DEF_00052_upperPerron a c f = .finite (F c) := by
      have hsep := (TINT_PRO_00059_separation hac (f := f)).2
      have hhi_le : TINT_DEF_00052_upperPerron a c f ≤ .finite (F c) := by
        cases hv : TINT_DEF_00052_upperPerron a c f with
        | negInf => exact gu_ext_negInf_le _
        | posInf =>
          have h1 : TINT_DEF_00052_upperPerron a c f ≤ .finite (M₁ c) := gu_extInf_le_of_mem ⟨M₁, hM₁, rfl⟩
          rw [hv] at h1; exact (nomatch h1)
        | finite r =>
          refine gu_ext_finite_le_iff.mpr (le_of_forall_pos_le_add fun ε hε => ?_)
          obtain ⟨M, _, hM, _, hMc, _⟩ := hmaj_min ε hε
          have h1 : TINT_DEF_00052_upperPerron a c f ≤ .finite (M c) := gu_extInf_le_of_mem ⟨M, hM, rfl⟩
          rw [hv] at h1; linarith [gu_ext_finite_le_iff.mp h1]
      exact le_antisymm hhi_le (hlo_eq ▸ hsep)
    refine ⟨⟨⟨M₁, hM₁⟩, ⟨m₁, hm₁⟩, F c, hlo_eq, hhi_eq⟩, ?_⟩
    unfold TINT_DEF_00052_perronIntegral
    rw [if_neg hac.ne, hhi_eq]
  obtain ⟨F_w, hACG_w, hae_w⟩ := hf
  have hP := hcore hab F_w hACG_w hae_w
  have hD_val : TINT_DEF_00055_denjoyStarIntegral a b f = TINT_DEF_00052_perronIntegral a b f := by
    unfold TINT_DEF_00055_denjoyStarIntegral
    rw [if_neg hab.ne, dif_pos ⟨F_w, hACG_w, hae_w⟩]
    have hsp := (⟨F_w, hACG_w, hae_w⟩ : TINT_DEF_00055_DenjoyStarIntegrable a b f).choose_spec
    exact (hcore hab _ hsp.1 hsp.2).2.symm
  refine ⟨hP.1, hD_val.symm, fun F hACG hae => (hcore hab F hACG hae).2.symm,
    fun F₁ F₂ hACG₁ hACG₂ hae₁ hae₂ x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  · have hae₁' : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun t => t ∈ Set.Icc a x → HasDerivAt F₁ (f t) t) := by
      obtain ⟨N, hNm, hN0, hNc⟩ := hae₁
      exact ⟨N, hNm, hN0, fun t htN htI => hNc t htN ⟨htI.1, le_trans htI.2 hx.2⟩⟩
    have hae₂' : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun t => t ∈ Set.Icc a x → HasDerivAt F₂ (f t) t) := by
      obtain ⟨N, hNm, hN0, hNc⟩ := hae₂
      exact ⟨N, hNm, hN0, fun t htN htI => hNc t htN ⟨htI.1, le_trans htI.2 hx.2⟩⟩
    have h1 := (hcore hax F₁ (acgStar_restrict_right hax hx.2 hACG₁) hae₁').2
    have h2 := (hcore hax F₂ (acgStar_restrict_right hax hx.2 hACG₂) hae₂').2
    linarith

/-- `TINT-THM-00079` Parte (3) (`choice-use: AC_omega`): Gran unificación de las cinco
integrales sobre `[a, b]`:
`ℛ([a, b]) ⊂neq ℒ¹([a, b], λ₁) ⊂neq ℋ𝒦([a, b]) = 𝒫([a, b]) = 𝒟_*([a, b])`,
con coincidencia exacta de los cinco valores integrales en sus dominios respectivos. -/
theorem TINT_THM_00079_grand_unification {a b : ℝ} (hab : a < b) :
    -- (1) ℛ([a, b]) ⊆ ℒ¹([a, b], λ₁) con igualdad de integrales
    (∀ f : ℝ → ℝ, f ∈ TINT_NOT_00002_RiemannSet hab →
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) ∧
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun f) =
        TINT_NOT_00002_integral hab f) ∧
    -- (2) ℒ¹([a, b], λ₁) ⊆ ℋ𝒦([a, b]) con igualdad de integrales
    (∀ f : ℝ → ℝ,
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) →
      TINT_DEF_00054_HKIntegrable a b f ∧
      TINT_DEF_00054_hkIntegral a b f =
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun f)) ∧
    -- (3) Ambas inclusiones son estrictas: ℛ ⊂neq ℒ¹ y ℒ¹ ⊂neq ℋ𝒦
    (∃ f : ℝ → ℝ,
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) ∧
      f ∉ TINT_NOT_00002_RiemannSet hab) ∧
    (∃ g : ℝ → ℝ,
      TINT_DEF_00054_HKIntegrable a b g ∧
      ¬ TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (Set.Icc a b) x))) ∧
    -- (4) Igualdad de espacios ℋ𝒦([a, b]) = 𝒫([a, b]) = 𝒟_*([a, b]) y coincidencia exacta de integrales
    (∀ f : ℝ → ℝ,
      (TINT_DEF_00054_HKIntegrable a b f ↔ TINT_DEF_00052_PerronIntegrable a b f) ∧
      (TINT_DEF_00052_PerronIntegrable a b f ↔ TINT_DEF_00055_DenjoyStarIntegrable a b f) ∧
      (TINT_DEF_00054_HKIntegrable a b f →
        TINT_DEF_00054_hkIntegral a b f = TINT_DEF_00052_perronIntegral a b f ∧
        TINT_DEF_00052_perronIntegral a b f = TINT_DEF_00055_denjoyStarIntegral a b f)) := by
  have hchain := TINT_THM_00075_strict_chain hab
  refine ⟨fun f hfR => ?_, fun f hfL1 => TINT_THM_00075_lebesgue_subset_hk hab hfL1,
    hchain.1, hchain.2, fun f => ?_⟩
  · have hRL := TINT_THM_00032_riemann_subset_lebesgue hab hfR
    have heq_fn : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a b) x)) =
        ofRealFun (fun x => f x * TINT_DEF_00024_indicator (Set.Icc a b) x) := by
      ext x; unfold TINT_CNV_00002_mulMeasure ofRealFun extIndicator
      simp [TINT_DEF_00015_mulPartial]
    exact ⟨heq_fn ▸ hRL.2.1, hRL.2.2⟩
  · have hHK_to_D : TINT_DEF_00054_HKIntegrable a b f → TINT_DEF_00055_DenjoyStarIntegrable a b f :=
      fun hf => (TINT_THM_00078_hk_subset_denjoyStar hab hf).2.2.1
    have hD_to_P : TINT_DEF_00055_DenjoyStarIntegrable a b f → TINT_DEF_00052_PerronIntegrable a b f :=
      fun hf => (TINT_THM_00079_denjoyStar_subset_perron hab hf).1
    have hP_to_HK : TINT_DEF_00052_PerronIntegrable a b f → TINT_DEF_00054_HKIntegrable a b f :=
      fun hf => (TINT_THM_00078_perron_subset_hk hab hf).1
    refine ⟨⟨fun h => hD_to_P (hHK_to_D h), hP_to_HK⟩,
            ⟨fun h => hHK_to_D (hP_to_HK h), hD_to_P⟩,
            fun hfHK => ?_⟩
    have hfD := hHK_to_D hfHK
    have hDP := TINT_THM_00079_denjoyStar_subset_perron hab hfD
    have hPHK := TINT_THM_00078_perron_subset_hk hab hDP.1
    exact ⟨hPHK.2, hDP.2.1⟩

end TratadoIntegracion.Chapter14.GrandUnification

