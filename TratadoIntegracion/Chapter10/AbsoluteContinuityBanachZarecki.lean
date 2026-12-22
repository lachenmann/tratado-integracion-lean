import TratadoIntegracion.Chapter1.Fermat
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter3.RiemannStieltjes
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter9.VitaliCovering
import TratadoIntegracion.Chapter10.BoundedVariationLebesgue

/-!
# Capítulo 10, Sección 10.4 — Continuidad absoluta `AC([a, b])`, propiedad `(N)` y Banach–Zarecki

Certificación en nivel `lean-structural` sobre `ℝ` de los siete nodos de §10.4 de
`TINT-C10 v1.0.0` (100 % libre de elección plena y de elección dependiente, sin importar el
conjunto no medible del Capítulo 5 ni atajos externos):

- `TINT-DEF-00045` (`choice-use: none`): Funciones Lipschitz `Lip([a, b])`, continuidad absoluta
  `AC([a, b])` (Vitali 1905) y propiedad `(N)` de Lusin (1915).
- `TINT-PRO-00051` (`choice-use: none`): Inclusiones `Lip ⊆ AC ⊆ C ∩ BV`, subálgebra vectorial
  cerrada y completitud de Banach de `(AC([a, b]), ‖·‖_{BV})`, y equivalencia con `T_F`, `P_F, N_F`.
- `TINT-CEX-00029` (`choice-use: none`): Separación estricta `Lip([0, 1]) ⊊ AC([0, 1])` vía `√x`.
- `TINT-PRO-00052` (`choice-use: AC_omega`): Continuidad absoluta de la integral de Lebesgue y de
  la integral indefinida.
- `TINT-LEM-00014` (`choice-use: AC_omega`): Cota exterior `λ₁*(F(B)) ≤ 5 M λ₁*(B)` (familia
  definida por comprensión sin selección simultánea + Vitali `5r`) y cota integral `5 ∫_E |F'|`.
- `TINT-THM-00055` (`choice-use: AC_omega`): Teorema de Banach–Zarecki (1925).
- `TINT-COR-00020` (`choice-use: AC_omega`): Constancia bajo propiedad `(N)` y `F' = 0` c.t.p.
-/

namespace TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki

open Filter Topology
open TratadoIntegracion.Chapter1.Fermat
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter3.RiemannStieltjes
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter9.VitaliCovering
open TratadoIntegracion.Chapter10.BoundedVariationLebesgue

/-! ## `TINT-DEF-00045` — `Lip([a, b])`, `AC([a, b])` y propiedad `(N)` de Lusin -/

/-- `TINT-DEF-00045` (Parte 1): Función Lipschitz sobre `[a, b]`. -/
def TINT_DEF_00045_IsLipOnIcc (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |F y - F x| ≤ L * |y - x|

/-- `TINT-DEF-00045` (Parte 2): Continuidad absoluta de Vitali (1905) sobre `[a, b]`,
formulada sobre colecciones finitas de subintervalos abiertos disjuntos dos a dos `(u_j, v_j)`. -/
def TINT_DEF_00045_IsACOnIcc (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (m : ℕ) (u v : Fin m → ℝ),
      (∀ j : Fin m, a ≤ u j ∧ u j < v j ∧ v j ≤ b) →
      (∀ i j : Fin m, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
      (∑ j : Fin m, (v j - u j)) < δ →
      (∑ j : Fin m, |F (v j) - F (u j)|) < ε

/-- `TINT-DEF-00045` (Parte 3): Propiedad `(N)` de Lusin (1915) sobre `[a, b]`. -/
def TINT_DEF_00045_HasLusinN (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ E : Set ℝ, E ⊆ Set.Icc a b →
    TINT_DEF_00022_lebesgueOuter1D E = 0 →
    TINT_DEF_00022_lebesgueOuter1D (F '' E) = 0

/-! ### Auxiliares reutilizables de medida unidimensional -/

lemma nn_toExt_nonneg (v : TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00015_ExtReal.finite 0 ≤ v.toExtReal := by
  cases v with
  | finite _ hv => exact hv
  | posInf => trivial

lemma lebesgue1D_mem_of_outer_zero {E : Set ℝ} (h0 : TINT_DEF_00022_lebesgueOuter1D E = 0) :
    E ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧ TINT_DEF_00022_lebesgueMeasure1D E = 0 := by
  refine ⟨fun A => le_antisymm ?_ ?_, h0⟩
  · have hsp : A = (A ∩ E) ∪ (A \ E) := (Set.inter_union_sdiff A E).symm
    have hle := TINT_DEF_00022_lebesgueOuter1D.union_le (A ∩ E) (A \ E)
    rwa [← hsp] at hle
  · have h1 : TINT_DEF_00022_lebesgueOuter1D (A ∩ E) = 0 :=
      le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right) (le_of_eq h0))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    rw [h1, zero_add]
    exact TINT_DEF_00022_lebesgueOuter1D.mono Set.sdiff_subset

lemma lebesgue1D_union_le (A B : Set ℝ) :
    TINT_DEF_00022_lebesgueOuter1D (A ∪ B) ≤
      TINT_DEF_00022_lebesgueOuter1D A + TINT_DEF_00022_lebesgueOuter1D B :=
  TINT_DEF_00022_lebesgueOuter1D.union_le A B

lemma lebesgue1D_Icc_mem_and_vol {u v : ℝ} (huv : u ≤ v) :
    Set.Icc u v ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) = ofReal (v - u) := by
  have heq : TINT_DEF_00022_embed1D '' Set.Icc u v =
      TINT_DEF_00018_closedBox (fun _ : Fin 1 => u) (fun _ => v) := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩ i; fin_cases i; exact hx
    · intro hz; exact ⟨z 0, hz 0, funext fun i => by fin_cases i; rfl⟩
  have hcl : TINT_DEF_00018_IsClosedN (TINT_DEF_00022_embed1D '' Set.Icc u v) := by
    intro z hz
    have hnot : z 0 < u ∨ v < z 0 := by
      by_contra hn; push Not at hn; exact hz ⟨z 0, hn, funext fun i => by fin_cases i; rfl⟩
    rcases hnot with h1 | h2
    · exact ⟨u - z 0, by linarith, fun y hy ⟨w, hw, hwy⟩ => by
        have := (abs_lt.mp (hy 0)).2; have : y 0 = w := congrFun hwy.symm 0; linarith [hw.1]⟩
    · exact ⟨z 0 - v, by linarith, fun y hy ⟨w, hw, hwy⟩ => by
        have := (abs_lt.mp (hy 0)).1; have : y 0 = w := congrFun hwy.symm 0; linarith [hw.2]⟩
  have hm : TINT_DEF_00022_embed1D '' Set.Icc u v ∈ (TINT_DEF_00022_lebesgueSigma 1).sets :=
    TINT_THM_00025_borel_subset_lebesgue 1 (by
      rw [← (TINT_PRO_00025_borel_generators_Rn 1).1]; exact fun _ hN => hN hcl)
  refine ⟨fun A => ?_, ?_⟩
  · have hI : TINT_DEF_00022_embed1D '' (A ∩ Set.Icc u v) =
        (TINT_DEF_00022_embed1D '' A) ∩ (TINT_DEF_00022_embed1D '' Set.Icc u v) := by
      ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, ⟨x, h2, hxz⟩⟩,
        fun ⟨⟨x, h1, hxz⟩, ⟨y, h2, hyz⟩⟩ => ⟨x, ⟨h1, by
          have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ h2⟩, hxz⟩⟩
    have hD : TINT_DEF_00022_embed1D '' (A \ Set.Icc u v) =
        (TINT_DEF_00022_embed1D '' A) \ (TINT_DEF_00022_embed1D '' Set.Icc u v) := by
      ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, fun ⟨y, hy, hyz⟩ => h2 (by
          have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ hy)⟩,
        fun ⟨⟨x, h1, hxz⟩, hnot⟩ => ⟨x, ⟨h1, fun h2 => hnot ⟨x, h2, hxz⟩⟩, hxz⟩⟩
    change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' A) =
      (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∩ Set.Icc u v)) +
      (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A \ Set.Icc u v))
    rw [hI, hD]; exact hm (TINT_DEF_00022_embed1D '' A)
  · change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Icc u v) = ofReal (v - u)
    rw [heq]
    have hv := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => u) (fun _ => v) (fun _ => huv)
    simpa [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] using hv

lemma lebesgue1D_singleton (c : ℝ) :
    ({c} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D {c} = 0 := by
  have h := lebesgue1D_Icc_mem_and_vol (u := c) (v := c) le_rfl
  have heq : Set.Icc c c = {c} := Set.Icc_self c
  rw [heq, sub_self, ofReal_of_nonneg le_rfl] at h
  exact h

lemma lebesgue1D_Ioo_mem_and_vol {u v : ℝ} (huv : u ≤ v) :
    Set.Ioo u v ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo u v) = ofReal (v - u) := by
  have hcc := lebesgue1D_Icc_mem_and_vol huv
  have hsu := lebesgue1D_singleton u
  have hsv := lebesgue1D_singleton v
  have hpair_m : ({u, v} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    rw [show ({u, v} : Set ℝ) = {u} ∪ {v} by ext x; simp [or_comm]]
    exact TINT_DEF_00022_lebesgueSigma1D.union_mem hsu.1 hsv.1
  have hpair_0 : TINT_DEF_00022_lebesgueMeasure1D {u, v} = 0 := by
    refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
    calc TINT_DEF_00022_lebesgueOuter1D ({u} ∪ {v})
        ≤ TINT_DEF_00022_lebesgueOuter1D {u} + TINT_DEF_00022_lebesgueOuter1D {v} :=
          lebesgue1D_union_le _ _
      _ = 0 := by
          change TINT_DEF_00022_lebesgueMeasure1D {u} + TINT_DEF_00022_lebesgueMeasure1D {v} = 0
          rw [hsu.2, hsv.2, add_zero]
  have heq : Set.Ioo u v = Set.Icc u v ∩ ({u, v}ᶜ) := by
    ext x; simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Icc, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro h; exact ⟨⟨le_of_lt h.1, le_of_lt h.2⟩, ne_of_gt h.1, ne_of_lt h.2⟩
    · rintro ⟨⟨h1, h2⟩, hne1, hne2⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne1), lt_of_le_of_ne h2 hne2⟩
  have hm : Set.Ioo u v ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.inter_mem hcc.1
      (TINT_DEF_00022_lebesgueSigma1D.compl_mem hpair_m)
  refine ⟨hm, le_antisymm ?_ ?_⟩
  · calc TINT_DEF_00022_lebesgueOuter1D (Set.Ioo u v)
        ≤ TINT_DEF_00022_lebesgueOuter1D (Set.Icc u v) :=
          TINT_DEF_00022_lebesgueOuter1D.mono Set.Ioo_subset_Icc_self
      _ = ofReal (v - u) := hcc.2
  · have hsub : Set.Icc u v ⊆ Set.Ioo u v ∪ {u, v} := fun x hx => by
      by_cases hx1 : x = u
      · exact Or.inr (Or.inl hx1)
      · by_cases hx2 : x = v
        · exact Or.inr (Or.inr hx2)
        · exact Or.inl ⟨lt_of_le_of_ne hx.1 (Ne.symm hx1), lt_of_le_of_ne hx.2 hx2⟩
    calc ofReal (v - u)
        = TINT_DEF_00022_lebesgueOuter1D (Set.Icc u v) := hcc.2.symm
      _ ≤ TINT_DEF_00022_lebesgueOuter1D (Set.Ioo u v ∪ {u, v}) :=
          TINT_DEF_00022_lebesgueOuter1D.mono hsub
      _ ≤ TINT_DEF_00022_lebesgueOuter1D (Set.Ioo u v) + TINT_DEF_00022_lebesgueOuter1D {u, v} :=
          lebesgue1D_union_le _ _
      _ = TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo u v) := by
          change TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo u v) + TINT_DEF_00022_lebesgueMeasure1D {u, v} = _
          rw [hpair_0, add_zero]

lemma lebesgue1D_open_mem {U : Set ℝ} (hU : IsOpen U) :
    U ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
  have hmem_n : TINT_DEF_00022_embed1D '' U ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := by
    have hop : TINT_DEF_00018_IsOpenN (TINT_DEF_00022_embed1D '' U) := by
      rintro z ⟨x, hxU, rfl⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      refine ⟨r, hr, fun y hy => ⟨y 0, hball (by
        rw [Metric.mem_ball, Real.dist_eq]; exact hy 0), funext fun i => by fin_cases i; rfl⟩⟩
    exact TINT_THM_00025_borel_subset_lebesgue 1 (TINT_DEF_00019_open_mem_borel hop)
  intro A
  have hI : TINT_DEF_00022_embed1D '' (A ∩ U) =
      (TINT_DEF_00022_embed1D '' A) ∩ (TINT_DEF_00022_embed1D '' U) := by
    ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, ⟨x, h2, hxz⟩⟩,
      fun ⟨⟨x, h1, hxz⟩, ⟨y, h2, hyz⟩⟩ => ⟨x, ⟨h1, by
        have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ h2⟩, hxz⟩⟩
  have hD : TINT_DEF_00022_embed1D '' (A \ U) =
      (TINT_DEF_00022_embed1D '' A) \ (TINT_DEF_00022_embed1D '' U) := by
    ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, fun ⟨y, hy, hyz⟩ => h2 (by
        have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ hy)⟩,
      fun ⟨⟨x, h1, hxz⟩, hnot⟩ => ⟨x, ⟨h1, fun h2 => hnot ⟨x, h2, hxz⟩⟩, hxz⟩⟩
  change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' A) =
    (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∩ U)) +
    (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A \ U))
  rw [hI, hD]; exact hmem_n (TINT_DEF_00022_embed1D '' A)

lemma lebesgue1D_open_cover_of_finite {B : Set ℝ} {ε : ℝ} (hε : 0 < ε)
    (hfin : TINT_DEF_00022_lebesgueOuter1D B < posInf) :
    ∃ U : Set ℝ, IsOpen U ∧ B ⊆ U ∧
      TINT_DEF_00022_lebesgueMeasure1D U < TINT_DEF_00022_lebesgueOuter1D B + ofReal ε := by
  have hlt : TINT_DEF_00022_lebesgueOuter1D B <
      TINT_DEF_00022_lebesgueOuter1D B + ofReal (ε / 2) := by
    cases hb : TINT_DEF_00022_lebesgueOuter1D B with
    | finite r hr =>
      rw [ofReal_of_nonneg (by linarith : 0 ≤ ε / 2)]
      change r < r + ε / 2; linarith
    | posInf => rw [hb] at hfin; exact (lt_irrefl _ hfin).elim
  obtain ⟨s, ⟨cov, hsub, rfl⟩, hs⟩ := exists_lt_of_nnInf_lt hlt
  let pad : ℕ → ℝ := fun k => ε / (4 * (2 : ℝ) ^ (k + 1))
  let J : ℕ → Set ℝ := fun k =>
    match cov k with
    | none => ∅
    | some r => Set.Ioo (r.lower 0 - pad k) (r.upper 0 + pad k)
  let U : Set ℝ := ⋃ k : ℕ, J k
  have hU_open : IsOpen U := isOpen_iUnion fun k => by
    dsimp only [J]; cases cov k with
    | none => exact isOpen_empty
    | some r => exact isOpen_Ioo
  have hBU : B ⊆ U := fun x hx => by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hsub ⟨x, hx, rfl⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    dsimp only [J]
    cases hc : cov k with
    | none => dsimp only at hk; rw [hc] at hk; exact hk.elim
    | some r =>
      dsimp only at hk; rw [hc] at hk
      have h0 : r.lower 0 < x ∧ x < r.upper 0 := hk 0
      have hp : 0 < pad k := by dsimp [pad]; positivity
      exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have hJ_le : ∀ k : ℕ,
      TINT_DEF_00022_lebesgueOuter1D (J k) ≤
        TINT_DEF_00022_boxVol (cov k) + ofReal (2 * pad k) := fun k => by
    dsimp only [J]
    cases hc : cov k with
    | none =>
      rw [TINT_DEF_00022_lebesgueOuter1D.empty]
      exact TINT_DEF_00015_NNExtReal.zero_le _
    | some r =>
      have hle : r.lower 0 - pad k ≤ r.upper 0 + pad k := by
        have hp : 0 < pad k := by dsimp [pad]; positivity
        linarith [r.lt 0]
      have hv := (lebesgue1D_Ioo_mem_and_vol hle).2
      change TINT_DEF_00022_lebesgueOuter1D (Set.Ioo (r.lower 0 - pad k) (r.upper 0 + pad k)) ≤ _
      rw [show TINT_DEF_00022_lebesgueOuter1D (Set.Ioo (r.lower 0 - pad k) (r.upper 0 + pad k)) =
            TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (r.lower 0 - pad k) (r.upper 0 + pad k)) from rfl, hv]
      have hbv : TINT_DEF_00022_boxVol (some r) = ofReal (r.upper 0 - r.lower 0) := by
        unfold TINT_DEF_00022_boxVol TratadoIntegracion.Chapter3.MultipleRiemann.TINT_DEF_00008_Rect.vol
        rw [ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt (r.lt 0)))]
        simp [Finset.univ_unique, Fin.default_eq_zero]
      rw [hbv, ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt (r.lt 0))),
          ofReal_of_nonneg (by dsimp [pad]; positivity : 0 ≤ 2 * pad k),
          ofReal_of_nonneg (by linarith)]
      change (r.upper 0 + pad k) - (r.lower 0 - pad k) ≤ (r.upper 0 - r.lower 0) + 2 * pad k
      linarith
  have hpad_sum : TINT_DEF_00016_extSeries (fun k => ofReal (2 * pad k)) ≤ ofReal (ε / 2) := by
    refine nnSup_le ?_
    rintro _ ⟨K, rfl⟩
    have hfin_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ofReal (2 * pad k) =
        ofReal (∑ k ∈ Finset.range N, 2 * pad k) := fun N => by
      induction N with
      | zero => simp [TINT_DEF_00015_NNExtReal.ofReal]; rfl
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
            ofReal_of_nonneg (Finset.sum_nonneg fun k _ => by dsimp [pad]; positivity),
            ofReal_of_nonneg (by dsimp [pad]; positivity),
            ofReal_of_nonneg (add_nonneg (Finset.sum_nonneg fun k _ => by dsimp [pad]; positivity)
              (by dsimp [pad]; positivity))]
        rfl
    change ∑ k ∈ Finset.range (K + 1), ofReal (2 * pad k) ≤ ofReal (ε / 2)
    rw [hfin_sum (K + 1)]
    have hgeom : ∀ N : ℕ, ∑ k ∈ Finset.range N, 2 * pad k = (ε / 2) * (1 - (1 / 2 : ℝ) ^ N) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        dsimp only [pad]
        have hp : (2 : ℝ) ^ N ≠ 0 := by positivity
        rw [show (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ N * 2 by rw [pow_succ],
            show (1 / 2 : ℝ) ^ N = ((2 : ℝ) ^ N)⁻¹ by rw [one_div, inv_pow]]
        field_simp [hp]; ring
    rw [hgeom (K + 1), ofReal_of_nonneg (by
      have : (1 / 2 : ℝ) ^ (K + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_nonneg (by linarith) (by linarith)),
      ofReal_of_nonneg (by linarith : 0 ≤ ε / 2)]
    change (ε / 2) * (1 - (1 / 2 : ℝ) ^ (K + 1)) ≤ ε / 2
    nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) by positivity]
  have hU_le : TINT_DEF_00022_lebesgueMeasure1D U ≤
      TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (cov k)) + ofReal (ε / 2) := by
    calc TINT_DEF_00022_lebesgueOuter1D (⋃ k, J k)
        ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_lebesgueOuter1D (J k)) :=
          TINT_DEF_00022_lebesgueOuter1D.iUnion_le J
      _ ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (cov k) + ofReal (2 * pad k)) := by
          refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
          exact le_trans (TINT_DEF_00015_NNExtReal.sum_le_sum (Finset.range (K + 1)) fun k _ => hJ_le k)
            (le_nnSup (A := Set.range (TINT_DEF_00016_partialSum fun k =>
              TINT_DEF_00022_boxVol (cov k) + ofReal (2 * pad k))) ⟨K, rfl⟩)
      _ ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (cov k)) +
            TINT_DEF_00016_extSeries (fun k => ofReal (2 * pad k)) := by
          refine nnSup_le ?_
          rintro _ ⟨K, rfl⟩
          change ∑ k ∈ Finset.range (K + 1), (TINT_DEF_00022_boxVol (cov k) + ofReal (2 * pad k)) ≤ _
          rw [Finset.sum_add_distrib]
          exact add_le_add' (le_nnSup ⟨K, rfl⟩) (le_nnSup ⟨K, rfl⟩)
      _ ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (cov k)) + ofReal (ε / 2) :=
          add_le_add' le_rfl hpad_sum
  refine ⟨U, hU_open, hBU, lt_of_le_of_lt hU_le ?_⟩
  cases hb : TINT_DEF_00022_lebesgueOuter1D B with
  | posInf => rw [hb] at hfin; exact (lt_irrefl _ hfin).elim
  | finite r hr =>
    rw [hb] at hs
    cases hcov : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (cov k)) with
    | posInf => rw [hcov] at hs; exact (not_lt_of_ge (by cases ofReal (ε / 2) <;> trivial) hs).elim
    | finite q hq =>
      rw [hcov, ofReal_of_nonneg (by linarith : 0 ≤ ε / 2)] at hs
      rw [ofReal_of_nonneg (by linarith : 0 ≤ ε / 2), ofReal_of_nonneg (le_of_lt hε)]
      change q < r + ε / 2 at hs
      change q + ε / 2 < r + ε
      linarith

lemma lebesgue1D_measure_biUnion_finset {ι : Type*} (s : Finset ι) (E : ι → Set ℝ)
    (hEm : ∀ i ∈ s, E i ∈ TINT_DEF_00022_lebesgueSigma1D.sets)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) :
    (⋃ i ∈ s, E i) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D (⋃ i ∈ s, E i) =
      ∑ i ∈ s, TINT_DEF_00022_lebesgueMeasure1D (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty]
  | @insert a s ha ih =>
    have hrest := ih (fun i hi => hEm i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have ha_m := hEm a (Finset.mem_insert_self a s)
    have hdisj_a : Disjoint (E a) (⋃ i ∈ s, E i) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx2
      exact Set.disjoint_left.mp (hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))) hx1 hxi
    have hseq : (⋃ i ∈ insert a s, E i) = E a ∪ (⋃ i ∈ s, E i) := by
      ext x; simp [Finset.mem_insert]
    rw [hseq, Finset.sum_insert ha]
    refine ⟨TINT_DEF_00022_lebesgueSigma1D.union_mem ha_m hrest.1, ?_⟩
    have hpair_add : TINT_DEF_00022_lebesgueMeasure1D (E a ∪ (⋃ i ∈ s, E i)) =
        TINT_DEF_00022_lebesgueMeasure1D (E a) + TINT_DEF_00022_lebesgueMeasure1D (⋃ i ∈ s, E i) := by
      let seq : ℕ → Set ℝ := fun k => match k with | 0 => E a | 1 => ⋃ i ∈ s, E i | _ + 2 => ∅
      have hm_eq := TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint seq
        (fun k => match k with | 0 => ha_m | 1 => hrest.1 | _ + 2 => TINT_DEF_00022_lebesgueSigma1D.empty_mem)
        (fun i j hij => match i, j with
          | 0, 0 => (hij rfl).elim
          | 0, 1 => hdisj_a
          | 1, 0 => hdisj_a.symm
          | 1, 1 => (hij rfl).elim
          | 0, _ + 2 => Set.disjoint_empty _
          | 1, _ + 2 => Set.disjoint_empty _
          | _ + 2, _ => Set.empty_disjoint _)
      have hunion_eq : (⋃ k : ℕ, seq k) = E a ∪ (⋃ i ∈ s, E i) := by
        ext x; constructor
        · rintro ⟨_, ⟨k, rfl⟩, hk⟩
          match k with
          | 0 => exact Or.inl hk
          | 1 => exact Or.inr hk
          | _ + 2 => exact hk.elim
        · rintro (h1 | h2)
          · exact Set.mem_iUnion.mpr ⟨0, h1⟩
          · exact Set.mem_iUnion.mpr ⟨1, h2⟩
      have hser_eq : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_lebesgueMeasure1D (seq k)) =
          TINT_DEF_00022_lebesgueMeasure1D (E a) + TINT_DEF_00022_lebesgueMeasure1D (⋃ i ∈ s, E i) := by
        refine le_antisymm ?_ ?_
        · refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
          change ∑ k ∈ Finset.range (K + 1), TINT_DEF_00022_lebesgueMeasure1D (seq k) ≤ _
          cases K with
          | zero =>
            simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, seq]
            exact le_trans (by rw [add_zero]) (add_le_add' le_rfl (TINT_DEF_00015_NNExtReal.zero_le _))
          | succ K =>
            have hps : ∀ d : ℕ,
                ∑ k ∈ Finset.range (2 + d), TINT_DEF_00022_lebesgueMeasure1D (seq k) =
                TINT_DEF_00022_lebesgueMeasure1D (E a) + TINT_DEF_00022_lebesgueMeasure1D (⋃ i ∈ s, E i) := by
              intro d; induction d with
              | zero =>
                rw [Nat.add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
              | succ d ihd =>
                rw [show 2 + (d + 1) = (2 + d) + 1 by omega, Finset.sum_range_succ, ihd]
                have hseq0 : seq (2 + d) = ∅ := by dsimp [seq]; rw [show 2 + d = d + 2 by omega]
                rw [hseq0, TINT_DEF_00022_lebesgueMeasure1D.empty, add_zero]
            rw [show K + 1 + 1 = 2 + K by omega, hps K]
        · have hle := le_nnSup (A := Set.range (TINT_DEF_00016_partialSum fun k => TINT_DEF_00022_lebesgueMeasure1D (seq k))) ⟨1, rfl⟩
          have heq1 : TINT_DEF_00016_partialSum (fun k => TINT_DEF_00022_lebesgueMeasure1D (seq k)) 1 =
              TINT_DEF_00022_lebesgueMeasure1D (E a) + TINT_DEF_00022_lebesgueMeasure1D (⋃ i ∈ s, E i) := by
            unfold TINT_DEF_00016_partialSum
            rw [show (1 : ℕ) + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_zero, zero_add]
          rwa [heq1] at hle
      rw [← hunion_eq, hm_eq, hser_eq]
    rw [hpair_add, hrest.2]

private lemma nnMeasurable_nnIndicator_ac {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00023_NNMeasurable M (TINT_DEF_00024_nnIndicator E) := fun r => by
  classical
  have heq : { x : X | TINT_DEF_00015_ExtReal.finite r < (TINT_DEF_00024_nnIndicator E x).toExtReal } =
      if r < 0 then Set.univ else if r < 1 then E else ∅ := by
    ext x
    by_cases hx : x ∈ E
    · simp only [Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator, if_pos hx]
      by_cases h0 : r < 0
      · rw [if_pos h0]; exact ⟨fun _ => trivial, fun _ => show r < 1 by linarith⟩
      · rw [if_neg h0]; by_cases h1 : r < 1
        · rw [if_pos h1]; exact ⟨fun _ => hx, fun _ => show r < 1 from h1⟩
        · rw [if_neg h1]; exact ⟨fun h => h1 h, False.elim⟩
    · simp only [Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator, if_neg hx]
      by_cases h0 : r < 0
      · rw [if_pos h0]; exact ⟨fun _ => trivial, fun _ => show r < 0 from h0⟩
      · rw [if_neg h0]; by_cases h1 : r < 1
        · rw [if_pos h1]; exact ⟨fun h => (h0 h).elim, fun h => (hx h).elim⟩
        · rw [if_neg h1]; exact ⟨fun h => h0 h, False.elim⟩
  rw [heq]; split_ifs
  · exact M.univ_mem
  · exact hE
  · exact M.empty_mem

private lemma extMeasurable_extIndicator_ac {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00023_ExtMeasurable M (extIndicator E) := fun r => by
  classical
  have heq : { x : X | TINT_DEF_00015_ExtReal.finite r < extIndicator E x } =
      if r < 0 then Set.univ else if r < 1 then E else ∅ := by
    ext x
    by_cases hx : x ∈ E
    · simp only [Set.mem_setOf_eq, extIndicator, TINT_DEF_00024_indicator, if_pos hx]
      by_cases h0 : r < 0
      · rw [if_pos h0]; exact ⟨fun _ => trivial, fun _ => show r < 1 by linarith⟩
      · rw [if_neg h0]; by_cases h1 : r < 1
        · rw [if_pos h1]; exact ⟨fun _ => hx, fun _ => show r < 1 from h1⟩
        · rw [if_neg h1]; exact ⟨fun h => h1 h, False.elim⟩
    · simp only [Set.mem_setOf_eq, extIndicator, TINT_DEF_00024_indicator, if_neg hx]
      by_cases h0 : r < 0
      · rw [if_pos h0]; exact ⟨fun _ => trivial, fun _ => show r < 0 from h0⟩
      · rw [if_neg h0]; by_cases h1 : r < 1
        · rw [if_pos h1]; exact ⟨fun h => (h0 h).elim, fun h => (hx h).elim⟩
        · rw [if_neg h1]; exact ⟨fun h => h0 h, False.elim⟩
  rw [heq]; split_ifs
  · exact M.univ_mem
  · exact hE
  · exact M.empty_mem

open scoped Classical in
private lemma mulMeasure_extIndicator_ac {X : Type*} (a : TINT_DEF_00015_ExtReal)
    (E : Set X) (x : X) :
    TINT_CNV_00002_mulMeasure a (extIndicator E x) = if x ∈ E then a else .finite 0 := by
  by_cases hx : x ∈ E
  · simp only [if_pos hx, extIndicator, TINT_DEF_00024_indicator]
    cases a with
    | negInf => norm_num [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    | finite r => change TINT_DEF_00015_ExtReal.finite (r * 1) = .finite r; rw [mul_one]
    | posInf => norm_num [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
  · simp only [if_neg hx, extIndicator, TINT_DEF_00024_indicator]
    cases a with
    | negInf => norm_num [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    | finite r => change TINT_DEF_00015_ExtReal.finite (r * 0) = .finite 0; rw [mul_zero]
    | posInf => norm_num [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]

lemma l1IntegralOn_real_eq_pos_sub_neg {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (E : Set X) (f : X → TINT_DEF_00015_ExtReal) :
    TINT_DEF_00028_l1IntegralOn μ E f =
      (TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f x))).toReal -
      (TINT_DEF_00026_nnIntegralOn μ E (fun x => extNegPart (f x))).toReal := by
  unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral TINT_DEF_00026_nnIntegralOn
  congr 1 <;> congr 1 <;> congr 1 <;> funext x
  · dsimp only; rw [mulMeasure_extIndicator_ac]
    by_cases hx : x ∈ E
    · simp only [if_pos hx, TINT_DEF_00024_nnIndicator, mul_one]
    · simp only [if_neg hx, TINT_DEF_00024_nnIndicator, mul_zero]; exact ext_finite (by simp)
  · dsimp only; rw [mulMeasure_extIndicator_ac]
    by_cases hx : x ∈ E
    · simp only [if_pos hx, TINT_DEF_00024_nnIndicator, mul_one]
    · simp only [if_neg hx, TINT_DEF_00024_nnIndicator, mul_zero]; exact ext_finite (by simp)

lemma l1IntegralOn_add_disjoint_fin {_a _b : ℝ} {f : ℝ → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D f)
    {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u w) f =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) f +
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc v w) f := by
  have h1 := lebesgue1D_Icc_mem_and_vol huv
  have h2 := lebesgue1D_Ioo_mem_and_vol hvw
  have hdisj : Disjoint (Set.Icc u v) (Set.Ioo v w) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
  have hIoo_Icc : ∀ {p q : ℝ}, p ≤ q →
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo p q) f =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc p q) f := fun {p q} hpq => by
    have hsm : ({p, q} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
      rw [show ({p, q} : Set ℝ) = {p} ∪ {q} by ext x; simp [or_comm]]
      exact TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_singleton p).1 (lebesgue1D_singleton q).1
    have hs0 : TINT_DEF_00022_lebesgueMeasure1D {p, q} = 0 := by
      refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
      calc TINT_DEF_00022_lebesgueOuter1D ({p} ∪ {q})
          ≤ TINT_DEF_00022_lebesgueOuter1D {p} + TINT_DEF_00022_lebesgueOuter1D {q} :=
            lebesgue1D_union_le _ _
        _ = 0 := by
            change TINT_DEF_00022_lebesgueMeasure1D {p} + TINT_DEF_00022_lebesgueMeasure1D {q} = 0
            rw [(lebesgue1D_singleton p).2, (lebesgue1D_singleton q).2, add_zero]
    have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Ioo p q) x) =
          TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc p q) x)) :=
      ⟨{p, q}, hsm, hs0, fun x hx => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
        have hmem_eq : x ∈ Set.Ioo p q ↔ x ∈ Set.Icc p q :=
          ⟨fun h => ⟨le_of_lt h.1, le_of_lt h.2⟩,
           fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hx.1), lt_of_le_of_ne h.2 hx.2⟩⟩
        simp [extIndicator, TINT_DEF_00024_indicator, hmem_eq]⟩
    have hm_ind : ∀ {E : Set ℝ}, E ∈ TINT_DEF_00022_lebesgueSigma1D.sets →
        TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (extIndicator E) := fun {E} hE r => by
      have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < extIndicator E x } =
          if r < 0 then Set.univ else if r < 1 then E else ∅ := by
        ext x; by_cases hx : x ∈ E <;> by_cases h0 : r < 0 <;> by_cases h1 : r < 1 <;>
          simp [extIndicator, TINT_DEF_00024_indicator, hx, h0, h1]; linarith
      rw [heq]; split_ifs
      · exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
      · exact hE
      · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
    have hm1 : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D
        (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Ioo p q) x)) :=
      (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
        (hm_ind (lebesgue1D_Ioo_mem_and_vol hpq).1)).2.2.1
    have hm2 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc p q) x)) := by
      have hsub : ∀ x, extPosPart (TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc p q) x)) ≤ extPosPart (f x) :=
        fun x => by
          rw [mulMeasure_extIndicator_ac]
          by_cases hx : x ∈ Set.Icc p q
          · rw [if_pos hx]
          · rw [if_neg hx, show extPosPart (.finite 0) = 0 from ext_finite (by simp)]
            exact TINT_DEF_00015_NNExtReal.zero_le _
      have hsubn : ∀ x, extNegPart (TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc p q) x)) ≤ extNegPart (f x) :=
        fun x => by
          rw [mulMeasure_extIndicator_ac]
          by_cases hx : x ∈ Set.Icc p q
          · rw [if_pos hx]
          · rw [if_neg hx, show extNegPart (.finite 0) = 0 from ext_finite (by simp)]
            exact TINT_DEF_00015_NNExtReal.zero_le _
      exact ⟨(TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
        (hm_ind (lebesgue1D_Icc_mem_and_vol hpq).1)).2.2.1,
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hsub) hf.2.1,
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hsubn) hf.2.2⟩
    exact (TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hm2 hm1 hae).2
  let seq : ℕ → Set ℝ := fun k => match k with | 0 => Set.Icc u v | 1 => Set.Ioo v w | _ + 2 => ∅
  have hadd := (TINT_PRO_00033_countable_additivity TINT_DEF_00022_lebesgueMeasure1D hf
    (E := seq)
    (fun k => match k with | 0 => h1.1 | 1 => h2.1 | _ + 2 => TINT_DEF_00022_lebesgueSigma1D.empty_mem)
    (fun i j hij => match i, j with
      | 0, 0 => (hij rfl).elim
      | 0, 1 => hdisj
      | 1, 0 => hdisj.symm
      | 1, 1 => (hij rfl).elim
      | 0, _ + 2 => Set.disjoint_empty _
      | 1, _ + 2 => Set.disjoint_empty _
      | _ + 2, _ => Set.empty_disjoint _)).2.2.2
  have hfin_sum : HasSum
      (fun k : ℕ => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (seq k) f)
      (TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) f +
       TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo v w) f) := by
    have h0 : ∀ k : ℕ, k ∉ ({0, 1} : Finset ℕ) →
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (seq k) f = 0 := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      match k with
      | 0 => exact (hk.1 rfl).elim
      | 1 => exact (hk.2 rfl).elim
      | _ + 2 =>
        unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        have hpos0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun x => extPosPart (TINT_CNV_00002_mulMeasure (f x) (extIndicator ∅ x))) = 0 :=
          ((TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D (by
            have : (fun x => extPosPart (TINT_CNV_00002_mulMeasure (f x) (extIndicator ∅ x))) = fun _ => 0 :=
              funext fun x => by
                rw [mulMeasure_extIndicator_ac, if_neg (Set.notMem_empty x)]
                exact ext_finite (by simp)
            rw [this]; exact fun r => by
              have : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (0 : TINT_DEF_00015_NNExtReal).toExtReal } =
                  if r < 0 then Set.univ else ∅ := by
                ext x; by_cases hr : r < 0
                · simp [hr]; exact hr
                · simp [hr]; exact le_of_not_gt hr
              rw [this]; split_ifs
              · exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
              · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem)).1).mpr
            ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty,
              fun x _ => by
                dsimp only; rw [mulMeasure_extIndicator_ac, if_neg (Set.notMem_empty x)]
                exact ext_finite (by simp)⟩
        have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun x => extNegPart (TINT_CNV_00002_mulMeasure (f x) (extIndicator ∅ x))) = 0 :=
          ((TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D (by
            have : (fun x => extNegPart (TINT_CNV_00002_mulMeasure (f x) (extIndicator ∅ x))) = fun _ => 0 :=
              funext fun x => by
                rw [mulMeasure_extIndicator_ac, if_neg (Set.notMem_empty x)]
                exact ext_finite (by simp)
            rw [this]; exact fun r => by
              have : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (0 : TINT_DEF_00015_NNExtReal).toExtReal } =
                  if r < 0 then Set.univ else ∅ := by
                ext x; by_cases hr : r < 0
                · simp [hr]; exact hr
                · simp [hr]; exact le_of_not_gt hr
              rw [this]; split_ifs
              · exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
              · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem)).1).mpr
            ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty,
              fun x _ => by
                dsimp only; rw [mulMeasure_extIndicator_ac, if_neg (Set.notMem_empty x)]
                exact ext_finite (by simp)⟩
        change (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D _).toReal -
          (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D _).toReal = 0
        rw [hpos0, hneg0]; simp
    simpa [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), seq] using hasSum_sum_of_ne_finset_zero h0
  have heq_u := hadd.unique hfin_sum
  have hU_eq : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (⋃ k : ℕ, seq k) f =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u w) f := by
    have hUset : (⋃ k : ℕ, seq k) = Set.Icc u v ∪ Set.Ioo v w := by
      ext x; constructor
      · rintro ⟨_, ⟨k, rfl⟩, hk⟩
        match k with
        | 0 => exact Or.inl hk
        | 1 => exact Or.inr hk
        | _ + 2 => exact hk.elim
      · rintro (ha' | hb')
        · exact Set.mem_iUnion.mpr ⟨0, ha'⟩
        · exact Set.mem_iUnion.mpr ⟨1, hb'⟩
    rw [hUset]
    have hm_ind : ∀ {E : Set ℝ}, E ∈ TINT_DEF_00022_lebesgueSigma1D.sets →
        TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D (extIndicator E) := fun {E} hE r => by
      have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < extIndicator E x } =
          if r < 0 then Set.univ else if r < 1 then E else ∅ := by
        ext x; by_cases hx : x ∈ E <;> by_cases h0 : r < 0 <;> by_cases h1 : r < 1 <;>
          simp [extIndicator, TINT_DEF_00024_indicator, hx, h0, h1]; linarith
      rw [heq]; split_ifs
      · exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
      · exact hE
      · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
    have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc u v ∪ Set.Ioo v w) x) =
          TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc u w) x)) :=
      ⟨{w}, (lebesgue1D_singleton w).1, (lebesgue1D_singleton w).2, fun x hx => by
        have hmem_eq : x ∈ Set.Icc u v ∪ Set.Ioo v w ↔ x ∈ Set.Icc u w := by
          constructor
          · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
            · exact ⟨h1', le_trans h2' hvw⟩
            · exact ⟨le_trans huv (le_of_lt h1'), le_of_lt h2'⟩
          · intro h
            rcases le_or_gt x v with hle | hgt
            · exact Or.inl ⟨h.1, hle⟩
            · exact Or.inr ⟨hgt, lt_of_le_of_ne h.2 hx⟩
        simp [extIndicator, TINT_DEF_00024_indicator, hmem_eq]⟩
    have hm1 := (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
      (hm_ind (TINT_DEF_00022_lebesgueSigma1D.union_mem h1.1 h2.1))).2.2.1
    have hm2 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc u w) x)) := by
      have hsub : ∀ x, extPosPart (TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc u w) x)) ≤ extPosPart (f x) :=
        fun x => by
          rw [mulMeasure_extIndicator_ac]
          by_cases hx : x ∈ Set.Icc u w
          · rw [if_pos hx]
          · rw [if_neg hx, show extPosPart (.finite 0) = 0 from ext_finite (by simp)]
            exact TINT_DEF_00015_NNExtReal.zero_le _
      have hsubn : ∀ x, extNegPart (TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc u w) x)) ≤ extNegPart (f x) :=
        fun x => by
          rw [mulMeasure_extIndicator_ac]
          by_cases hx : x ∈ Set.Icc u w
          · rw [if_pos hx]
          · rw [if_neg hx, show extNegPart (.finite 0) = 0 from ext_finite (by simp)]
            exact TINT_DEF_00015_NNExtReal.zero_le _
      exact ⟨(TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
        (hm_ind (lebesgue1D_Icc_mem_and_vol (le_trans huv hvw)).1)).2.2.1,
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hsub) hf.2.1,
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hsubn) hf.2.2⟩
    exact (TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hm2 hm1 hae).2
  rw [← hU_eq, heq_u, hIoo_Icc hvw]

/-! ## `TINT-PRO-00051` — Estructura algebraica, Banach y equivalencia con `T_F, P_F, N_F` -/

private lemma disjoint_sum_le_totalVar {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : TINT_DEF_00011_IsBV hab F) {m : ℕ} (u v : Fin m → ℝ)
    (hI : ∀ j : Fin m, a ≤ u j ∧ u j < v j ∧ v j ≤ b)
    (hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) :
    ∑ j : Fin m, |F (v j) - F (u j)| ≤ TINT_DEF_00011_totalVar a b F := by
  classical
  let nd : Finset ℝ := insert a (insert b ((Finset.univ.image u) ∪ (Finset.univ.image v)))
  have hP_ex : ∃ P : TINT_DEF_00003_Partition a b hab, P.nodes = nd :=
    ⟨{ nodes := nd
       left_mem := by simp [nd]
       right_mem := by simp [nd]
       subset_Icc := fun z hz => by
         simp only [nd, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
           true_and] at hz
         rcases hz with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
         · exact ⟨le_rfl, le_of_lt hab⟩
         · exact ⟨le_of_lt hab, le_rfl⟩
         · exact ⟨(hI j).1, le_of_lt (lt_of_lt_of_le (hI j).2.1 (hI j).2.2)⟩
         · exact ⟨le_trans (hI j).1 (le_of_lt (hI j).2.1), (hI j).2.2⟩ }, rfl⟩
  obtain ⟨P, hPn⟩ := hP_ex
  have hmem_pts : ∀ z ∈ P.nodes, ∃ i : Fin (P.n + 1), P.pts i = z := fun z hz => by
    have hrange : Set.range P.pts = (P.nodes : Set ℝ) := by
      change Set.range (P.nodes.orderEmbOfFin P.card_eq) = _
      exact Finset.range_orderEmbOfFin P.nodes P.card_eq
    have : z ∈ Set.range P.pts := by rw [hrange]; exact hz
    exact this
  let S : Fin m → Finset (Fin P.n) := fun j =>
    Finset.univ.filter fun k : Fin P.n => u j ≤ P.leftPt k ∧ P.rightPt k ≤ v j
  have htel : ∀ j : Fin m, |F (v j) - F (u j)| ≤ ∑ k ∈ S j, |F (P.rightPt k) - F (P.leftPt k)| := by
    intro j
    have hu_m : u j ∈ P.nodes := by rw [hPn]; simp [nd]
    have hv_m : v j ∈ P.nodes := by rw [hPn]; simp [nd]
    obtain ⟨iL, hiL⟩ := hmem_pts (u j) hu_m
    obtain ⟨iR, hiR⟩ := hmem_pts (v j) hv_m
    have hiLR : iL.val < iR.val := P.pts.lt_iff_lt.mp (by rw [hiL, hiR]; exact (hI j).2.1)
    have hS_eq : S j = Finset.univ.filter fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iR.val := by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : P.pts iL ≤ P.pts ⟨k.val, by omega⟩ := by rw [hiL]; exact h1
        have h2' : P.pts ⟨k.val + 1, by omega⟩ ≤ P.pts iR := by rw [hiR]; exact h2
        exact ⟨P.pts.le_iff_le.mp h1', P.pts.le_iff_le.mp h2'⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← hiL]; exact P.pts.monotone h1, by rw [← hiR]; exact P.pts.monotone h2⟩
    have hsum_eq : ∑ k ∈ S j, (F (P.rightPt k) - F (P.leftPt k)) = F (v j) - F (u j) := by
      rw [hS_eq]
      have haux : ∀ d : ℕ, (hd : iL.val + d ≤ P.n) →
          ∑ k ∈ Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iL.val + d),
            (F (P.rightPt k) - F (P.leftPt k)) = F (P.pts ⟨iL.val + d, by omega⟩) - F (P.pts iL) := by
        intro d hd; induction d with
        | zero =>
          have : Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iL.val + 0) = ∅ := by
            ext k; simp
          rw [this, Finset.sum_empty]; simp
        | succ d ih =>
          have hins : Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iL.val + (d + 1)) =
              insert ⟨iL.val + d, by omega⟩
                (Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iL.val + d)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnot : (⟨iL.val + d, by omega⟩ : Fin P.n) ∉
              Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iL.val + d) := by simp
          rw [hins, Finset.sum_insert hnot, ih (by omega)]
          change (F (P.pts ⟨iL.val + d + 1, by omega⟩) - F (P.pts ⟨iL.val + d, by omega⟩)) +
            (F (P.pts ⟨iL.val + d, by omega⟩) - F (P.pts iL)) = _
          have : iL.val + (d + 1) = iL.val + d + 1 := by omega
          simp only [this]; ring
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hiLR)
      have := haux d (by have := Nat.le_of_lt_succ iR.isLt; omega)
      have hpts_eq : P.pts ⟨iL.val + d, by have := Nat.le_of_lt_succ iR.isLt; omega⟩ = P.pts iR :=
        congrArg P.pts (Fin.ext hd.symm)
      have hfilt_eq : Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iR.val) =
          Finset.univ.filter (fun k : Fin P.n => iL.val ≤ k.val ∧ k.val < iL.val + d) := by
        ext k; simp [hd]
      rw [hfilt_eq, this, hpts_eq, hiR, hiL]
    rw [← hsum_eq]; exact Finset.abs_sum_le_sum_abs _ _
  have hS_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m)) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]; intro k hki hkj
    have hi := (Finset.mem_filter.mp hki).2
    have hj := (Finset.mem_filter.mp hkj).2
    let mid := (P.leftPt k + P.rightPt k) / 2
    have hlt := P.leftPt_lt_rightPt k
    have hmid1 : mid = (P.leftPt k + P.rightPt k) / 2 := rfl
    exact Set.disjoint_left.mp (hdisj i j hij)
      ⟨by linarith [hi.1, hlt, hmid1], by linarith [hi.2, hlt, hmid1]⟩
      ⟨by linarith [hj.1, hlt, hmid1], by linarith [hj.2, hlt, hmid1]⟩
  calc ∑ j : Fin m, |F (v j) - F (u j)|
      ≤ ∑ j : Fin m, ∑ k ∈ S j, |F (P.rightPt k) - F (P.leftPt k)| :=
        Finset.sum_le_sum fun j _ => htel j
    _ = ∑ k ∈ Finset.univ.biUnion S, |F (P.rightPt k) - F (P.leftPt k)| :=
        (Finset.sum_biUnion hS_disj).symm
    _ ≤ TINT_DEF_00011_partitionVar F P := by
        unfold TINT_DEF_00011_partitionVar
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    _ ≤ TINT_DEF_00011_totalVar a b F := partitionVar_le_totalVar hF P

/-- `TINT-PRO-00051` (Parte 1): `Lip([a, b]) ⊆ AC([a, b]) ⊆ C([a, b]) ∩ BV([a, b])`. -/
theorem TINT_PRO_00051_lip_subset_ac_subset_cont_bv {a b : ℝ} (hab : a < b) (F : ℝ → ℝ) :
    (TINT_DEF_00045_IsLipOnIcc a b F → TINT_DEF_00045_IsACOnIcc a b F) ∧
    (TINT_DEF_00045_IsACOnIcc a b F →
      UniformContinuousOn F (Set.Icc a b) ∧
      ContinuousOn F (Set.Icc a b) ∧
      TINT_DEF_00011_IsBV hab F) := by
  constructor
  · rintro ⟨L, hL, hlip⟩ ε hε
    refine ⟨ε / (L + 1), by positivity, fun m u v hI _ hsum => ?_⟩
    calc ∑ j : Fin m, |F (v j) - F (u j)|
        ≤ ∑ j : Fin m, L * (v j - u j) := Finset.sum_le_sum fun j _ => by
          have := hlip (u j) ⟨(hI j).1, le_trans (le_of_lt (hI j).2.1) (hI j).2.2⟩
            (v j) ⟨le_trans (hI j).1 (le_of_lt (hI j).2.1), (hI j).2.2⟩
          rwa [abs_of_pos (sub_pos.mpr (hI j).2.1)] at this
      _ = L * ∑ j : Fin m, (v j - u j) := (Finset.mul_sum _ _ _).symm
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hsum) hL
      _ < ε := by
          rw [← mul_div_assoc, div_lt_iff₀ (by linarith : (0 : ℝ) < L + 1)]; linarith
  · intro hAC
    have hunif : UniformContinuousOn F (Set.Icc a b) := by
      rw [Metric.uniformContinuousOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδc⟩ := hAC ε hε
      refine ⟨δ, hδ, fun x hx y hy hd => ?_⟩
      rw [Real.dist_eq] at hd ⊢
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have := hδc 1 (fun _ => x) (fun _ => y) (fun _ => ⟨hx.1, hlt, hy.2⟩)
          (fun i j hij => (hij (Subsingleton.elim i j)).elim)
          (by rw [Fin.sum_univ_one]; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hd; exact hd)
        simpa [abs_sub_comm] using this
      · simpa using hε
      · have := hδc 1 (fun _ => y) (fun _ => x) (fun _ => ⟨hy.1, hgt, hx.2⟩)
          (fun i j hij => (hij (Subsingleton.elim i j)).elim)
          (by simpa [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)] using hd)
        simpa using this
    refine ⟨hunif, hunif.continuousOn, ?_⟩
    obtain ⟨δ, hδ, hδc⟩ := hAC 1 zero_lt_one
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    let M : ℕ := max N 1
    have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_right N 1)
    have hM_real : (0 : ℝ) < M := by exact_mod_cast hM_pos
    have hstep_lt : (b - a) / M < δ := by
      have h1 : (b - a) / δ < M := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      exact (div_lt_iff₀ hM_real).mpr (by have := (div_lt_iff₀ hδ).mp h1; linarith)
    refine ⟨M, ?_⟩
    rintro _ ⟨P, rfl⟩
    let z : ℕ → ℝ := fun r => a + (r : ℝ) * ((b - a) / M)
    have hz_mono : ∀ r₁ r₂ : ℕ, r₁ < r₂ → z r₁ < z r₂ := fun r₁ r₂ h => by
      dsimp only [z]
      have : (r₁ : ℝ) < r₂ := by exact_mod_cast h
      have hba : 0 < (b - a) / M := div_pos (sub_pos.mpr hab) hM_real
      nlinarith
    let ndQ : Finset ℝ := P.nodes ∪ (Finset.range (M + 1)).image z
    have hQ_ex : ∃ Q : TINT_DEF_00003_Partition a b hab, Q.nodes = ndQ :=
      ⟨{ nodes := ndQ
         left_mem := Finset.mem_union_left _ P.left_mem
         right_mem := Finset.mem_union_left _ P.right_mem
         subset_Icc := fun x hx => by
           rcases Finset.mem_union.mp hx with hxP | hxz
           · exact P.subset_Icc x hxP
           · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxz
             have hrM : (r : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hr)
             dsimp only [z]; refine ⟨by nlinarith [div_pos (sub_pos.mpr hab) hM_real], ?_⟩
             have : (r : ℝ) * ((b - a) / M) ≤ M * ((b - a) / M) :=
               mul_le_mul_of_nonneg_right hrM (le_of_lt (div_pos (sub_pos.mpr hab) hM_real))
             have hcancel : (M : ℝ) * ((b - a) / M) = b - a := mul_div_cancel₀ _ hM_real.ne'
             linarith }, rfl⟩
    obtain ⟨Q, hQn⟩ := hQ_ex
    have hPQ : TINT_DEF_00011_partitionVar F P ≤ TINT_DEF_00011_partitionVar F Q := by
      have hRef : P.Refines Q := by rw [TINT_DEF_00003_Partition.Refines, hQn]; exact Finset.subset_union_left
      classical
      have hsum_k : ∀ k : Fin P.n,
          ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => TINT_LEM_00003_coverIdx hRef j = k),
            (F (Q.rightPt j) - F (Q.leftPt j)) = F (P.rightPt k) - F (P.leftPt k) := by
        intro k
        have hmem_Q : ∀ w ∈ Q.nodes, ∃ i : Fin (Q.n + 1), Q.pts i = w := fun w hw => by
          have hrange : Set.range Q.pts = (Q.nodes : Set ℝ) := by
            change Set.range (Q.nodes.orderEmbOfFin Q.card_eq) = _
            exact Finset.range_orderEmbOfFin Q.nodes Q.card_eq
          have : w ∈ Set.range Q.pts := by rw [hrange]; exact hw
          exact this
        obtain ⟨iL, hiL⟩ := hmem_Q (P.leftPt k) (hRef (P.pts_mem ⟨k.val, by omega⟩))
        obtain ⟨iR, hiR⟩ := hmem_Q (P.rightPt k) (hRef (P.pts_mem ⟨k.val + 1, by omega⟩))
        have hiLR : iL.val < iR.val := Q.pts.lt_iff_lt.mp (by rw [hiL, hiR]; exact P.leftPt_lt_rightPt k)
        have hfilt : Finset.univ.filter (fun j : Fin Q.n => TINT_LEM_00003_coverIdx hRef j = k) =
            Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iR.val) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hcov := TINT_LEM_00003_coverIdx_spec hRef j
          constructor
          · intro hj; rw [hj] at hcov
            exact ⟨Q.pts.le_iff_le.mp (show Q.pts iL ≤ Q.pts ⟨j.val, by omega⟩ by rw [hiL]; exact hcov.1),
                   Nat.lt_of_succ_le (Q.pts.le_iff_le.mp (show Q.pts ⟨j.val + 1, by omega⟩ ≤ Q.pts iR by rw [hiR]; exact hcov.2))⟩
          · rintro ⟨h1, h2⟩
            have h1' : P.leftPt k ≤ Q.leftPt j := by rw [← hiL]; exact Q.pts.monotone h1
            have h2' : Q.rightPt j ≤ P.rightPt k := by rw [← hiR]; exact Q.pts.monotone (Nat.succ_le_of_lt h2)
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hp : P.rightPt (TINT_LEM_00003_coverIdx hRef j) ≤ P.leftPt k :=
                P.pts.monotone (Nat.succ_le_of_lt hlt)
              linarith [hcov.2, Q.leftPt_lt_rightPt j]
            · have hp : P.rightPt k ≤ P.leftPt (TINT_LEM_00003_coverIdx hRef j) :=
                P.pts.monotone (Nat.succ_le_of_lt hgt)
              linarith [hcov.1, Q.leftPt_lt_rightPt j]
        rw [hfilt]
        have htel : ∀ d : ℕ, (hd : iL.val + d ≤ Q.n) →
            ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + d),
              (F (Q.rightPt j) - F (Q.leftPt j)) = F (Q.pts ⟨iL.val + d, by omega⟩) - F (Q.pts iL) := by
          intro d hd; induction d with
          | zero =>
            have : Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + 0) = ∅ := by
              ext j; simp
            rw [this, Finset.sum_empty]; simp
          | succ d ih =>
            have hins : Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + (d + 1)) =
                insert ⟨iL.val + d, by omega⟩
                  (Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + d)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
              omega
            have hnot : (⟨iL.val + d, by omega⟩ : Fin Q.n) ∉
                Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + d) := by simp
            rw [hins, Finset.sum_insert hnot, ih (by omega)]
            change (F (Q.pts ⟨iL.val + d + 1, by omega⟩) - F (Q.pts ⟨iL.val + d, by omega⟩)) +
              (F (Q.pts ⟨iL.val + d, by omega⟩) - F (Q.pts iL)) = _
            have : iL.val + (d + 1) = iL.val + d + 1 := by omega
            simp only [this]; ring
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hiLR)
        have := htel d (by have := Nat.le_of_lt_succ iR.isLt; omega)
        have hpts_eq : Q.pts ⟨iL.val + d, by have := Nat.le_of_lt_succ iR.isLt; omega⟩ = Q.pts iR :=
          congrArg Q.pts (Fin.ext hd.symm)
        have hfilt_eq : Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iR.val) =
            Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + d) := by
          ext j; simp [hd]
        rw [hfilt_eq, this, hpts_eq, hiR, hiL]
      unfold TINT_DEF_00011_partitionVar
      rw [← Finset.sum_fiberwise_of_maps_to (g := TINT_LEM_00003_coverIdx hRef) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_le_sum fun k _ => by rw [← hsum_k k]; exact Finset.abs_sum_le_sum_abs _ _
    let Peq : TINT_DEF_00003_Partition a b hab := TINT_LEM_00003_equidistant hab M hM_pos
    have hz_in_Q : ∀ r : ℕ, r ≤ M → z r ∈ Q.nodes := fun r hr => by
      rw [hQn]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩)
    have hbucket : ∀ r : Fin M,
        ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => z r.val ≤ Q.leftPt j ∧ Q.rightPt j ≤ z (r.val + 1)),
          |F (Q.rightPt j) - F (Q.leftPt j)| ≤ 1 := by
      intro r
      let B := Finset.univ.filter fun j : Fin Q.n => z r.val ≤ Q.leftPt j ∧ Q.rightPt j ≤ z (r.val + 1)
      let e := B.equivFin
      have hsum_len : ∑ k : Fin B.card, (Q.rightPt (e.symm k).val - Q.leftPt (e.symm k).val) < δ := by
        have hsum_eq : ∑ k : Fin B.card, (Q.rightPt (e.symm k).val - Q.leftPt (e.symm k).val) =
            ∑ j ∈ B, (Q.rightPt j - Q.leftPt j) := by
          rw [← Finset.sum_coe_sort B]
          exact Equiv.sum_comp e.symm (fun j : B => Q.rightPt j.val - Q.leftPt j.val)
        rw [hsum_eq]
        have hmem_Q : ∀ w ∈ Q.nodes, ∃ i : Fin (Q.n + 1), Q.pts i = w := fun w hw => by
          have hrange : Set.range Q.pts = (Q.nodes : Set ℝ) := by
            change Set.range (Q.nodes.orderEmbOfFin Q.card_eq) = _
            exact Finset.range_orderEmbOfFin Q.nodes Q.card_eq
          have : w ∈ Set.range Q.pts := by rw [hrange]; exact hw
          exact this
        obtain ⟨iL, hiL⟩ := hmem_Q (z r.val) (hz_in_Q r.val (le_of_lt r.isLt))
        obtain ⟨iR, hiR⟩ := hmem_Q (z (r.val + 1)) (hz_in_Q (r.val + 1) r.isLt)
        have hB_eq : B = Finset.univ.filter fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iR.val := by
          ext j; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨Q.pts.le_iff_le.mp (show Q.pts iL ≤ Q.pts ⟨j.val, by omega⟩ by rw [hiL]; exact h1),
                   Nat.lt_of_succ_le (Q.pts.le_iff_le.mp (show Q.pts ⟨j.val + 1, by omega⟩ ≤ Q.pts iR by rw [hiR]; exact h2))⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by rw [← hiL]; exact Q.pts.monotone h1, by rw [← hiR]; exact Q.pts.monotone (Nat.succ_le_of_lt h2)⟩
        have htel : ∑ j ∈ B, (Q.rightPt j - Q.leftPt j) = z (r.val + 1) - z r.val := by
          rw [hB_eq]
          have hiLR : iL.val < iR.val := Q.pts.lt_iff_lt.mp (by rw [hiL, hiR]; exact hz_mono r.val (r.val + 1) (Nat.lt_succ_self _))
          have haux : ∀ d : ℕ, (hd : iL.val + d ≤ Q.n) →
              ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + d),
                (Q.rightPt j - Q.leftPt j) = Q.pts ⟨iL.val + d, by omega⟩ - Q.pts iL := by
            intro d hd; induction d with
            | zero =>
              have : Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + 0) = ∅ := by
                ext j; simp
              rw [this, Finset.sum_empty]; simp
            | succ d ih =>
              have hins : Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + (d + 1)) =
                  insert ⟨iL.val + d, by omega⟩
                    (Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + d)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
                omega
              have hnot : (⟨iL.val + d, by omega⟩ : Fin Q.n) ∉
                  Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + d) := by simp
              rw [hins, Finset.sum_insert hnot, ih (by omega)]
              change (Q.pts ⟨iL.val + d + 1, by omega⟩ - Q.pts ⟨iL.val + d, by omega⟩) +
                (Q.pts ⟨iL.val + d, by omega⟩ - Q.pts iL) = _
              have : iL.val + (d + 1) = iL.val + d + 1 := by omega
              simp only [this]; ring
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hiLR)
          have := haux d (by have := Nat.le_of_lt_succ iR.isLt; omega)
          have hpts_eq : Q.pts ⟨iL.val + d, by have := Nat.le_of_lt_succ iR.isLt; omega⟩ = Q.pts iR :=
            congrArg Q.pts (Fin.ext hd.symm)
          have hfilt_eq : Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iR.val) =
              Finset.univ.filter (fun j : Fin Q.n => iL.val ≤ j.val ∧ j.val < iL.val + d) := by
            ext j; simp [hd]
          rw [hfilt_eq, this, hpts_eq, hiR, hiL]
        rw [htel]
        have hdiff : z (r.val + 1) - z r.val = (b - a) / M := by dsimp [z]; push_cast; ring
        rw [hdiff]; exact hstep_lt
      have hlt1 := hδc B.card (fun k => Q.leftPt (e.symm k).val) (fun k => Q.rightPt (e.symm k).val)
        (fun k => ⟨(Q.subset_Icc _ (Q.pts_mem ⟨(e.symm k).val.val, by omega⟩)).1,
                   Q.leftPt_lt_rightPt (e.symm k).val,
                   (Q.subset_Icc _ (Q.pts_mem ⟨(e.symm k).val.val + 1, by omega⟩)).2⟩)
        (fun k₁ k₂ hne => by
          have hne' : (e.symm k₁).val ≠ (e.symm k₂).val := fun h => hne (e.symm.injective (Subtype.ext h))
          rw [Set.disjoint_left]; intro x hx1 hx2
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have hp : Q.rightPt (e.symm k₁).val ≤ Q.leftPt (e.symm k₂).val :=
              Q.pts.monotone (Nat.succ_le_of_lt hlt)
            linarith [hx1.2, hx2.1]
          · have hp : Q.rightPt (e.symm k₂).val ≤ Q.leftPt (e.symm k₁).val :=
              Q.pts.monotone (Nat.succ_le_of_lt hgt)
            linarith [hx1.1, hx2.2])
        hsum_len
      have hsum_f : ∑ k : Fin B.card, |F (Q.rightPt (e.symm k).val) - F (Q.leftPt (e.symm k).val)| =
          ∑ j ∈ B, |F (Q.rightPt j) - F (Q.leftPt j)| := by
        rw [← Finset.sum_coe_sort B]
        exact Equiv.sum_comp e.symm (fun j : B => |F (Q.rightPt j.val) - F (Q.leftPt j.val)|)
      rw [hsum_f] at hlt1; exact le_of_lt hlt1
    have hQ_cov : (Finset.univ : Finset (Fin Q.n)) =
        Finset.univ.biUnion fun r : Fin M =>
          Finset.univ.filter fun j : Fin Q.n => z r.val ≤ Q.leftPt j ∧ Q.rightPt j ≤ z (r.val + 1) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      let S : Finset (Fin M) := Finset.univ.filter fun r : Fin M => z r.val ≤ Q.leftPt j
      have hS_ne : S.Nonempty := ⟨⟨0, hM_pos⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp [z]; simp; exact (Q.subset_Icc _ (Q.pts_mem ⟨j.val, by omega⟩)).1⟩⟩
      let r0 := S.max' hS_ne
      refine ⟨r0, (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, ?_⟩
      by_contra hgt; push Not at hgt
      by_cases hlast : r0.val + 1 < M
      · have hmem_next : z (r0.val + 1) ∈ Q.nodes := hz_in_Q (r0.val + 1) (le_of_lt hlast)
        have hrange : Set.range Q.pts = (Q.nodes : Set ℝ) := by
          change Set.range (Q.nodes.orderEmbOfFin Q.card_eq) = _
          exact Finset.range_orderEmbOfFin Q.nodes Q.card_eq
        obtain ⟨i, hi⟩ : ∃ i : Fin (Q.n + 1), Q.pts i = z (r0.val + 1) := by
          have : z (r0.val + 1) ∈ Set.range Q.pts := by rw [hrange]; exact hmem_next
          exact this
        have hle_j : z (r0.val + 1) ≤ Q.leftPt j := by
          have hi_lt : i.val < j.val + 1 := Q.pts.lt_iff_lt.mp (show Q.pts i < Q.pts ⟨j.val + 1, by omega⟩ by rw [hi]; exact hgt)
          exact hi ▸ Q.pts.monotone (Nat.le_of_lt_succ hi_lt)
        have hmemS : (⟨r0.val + 1, hlast⟩ : Fin M) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_j⟩
        have := Finset.le_max' S _ hmemS; change r0.val + 1 ≤ r0.val at this; omega
      · have heq : r0.val + 1 = M := by omega
        have hzb : z (r0.val + 1) = b := by
          rw [heq]; dsimp only [z]; rw [mul_div_cancel₀ _ hM_real.ne']; ring
        rw [hzb] at hgt
        exact absurd (not_lt_of_ge (Q.subset_Icc _ (Q.pts_mem ⟨j.val + 1, by omega⟩)).2) (not_not.mpr hgt)
    have hdisj_b : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M))
        (fun r : Fin M => Finset.univ.filter fun j : Fin Q.n => z r.val ≤ Q.leftPt j ∧ Q.rightPt j ≤ z (r.val + 1)) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : z (r₁.val + 1) ≤ z r₂.val := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
          · exact le_of_eq (congrArg z heq)
          · exact le_of_lt (hz_mono _ _ hlt')
        linarith [Q.leftPt_lt_rightPt j]
      · have : z (r₂.val + 1) ≤ z r₁.val := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
          · exact le_of_eq (congrArg z heq)
          · exact le_of_lt (hz_mono _ _ hlt')
        linarith [Q.leftPt_lt_rightPt j]
    calc TINT_DEF_00011_partitionVar F P
        ≤ TINT_DEF_00011_partitionVar F Q := hPQ
      _ = ∑ r : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin Q.n => z r.val ≤ Q.leftPt j ∧ Q.rightPt j ≤ z (r.val + 1)),
            |F (Q.rightPt j) - F (Q.leftPt j)| := by
          unfold TINT_DEF_00011_partitionVar
          rw [← Finset.sum_biUnion hdisj_b, ← hQ_cov]
      _ ≤ ∑ _r : Fin M, (1 : ℝ) := Finset.sum_le_sum fun r _ => hbucket r
      _ = (M : ℝ) := by simp

/-- Subtipo `AC([a, b])` dentro de `BV([a, b])` (normalizado a `0` fuera de `[a, b]`). -/
def TINT_PRO_00051_ACSpace (a b : ℝ) (hab : a < b) : Type :=
  { f : TINT_DEF_00044_BVSpace a b hab // TINT_DEF_00045_IsACOnIcc a b f.val }

/-- `TINT-PRO-00051` (Parte 2): `AC([a, b])` es una subálgebra vectorial cerrada de
`(BV([a, b]), ‖·‖_{BV})` y por consiguiente un espacio de Banach real. -/
theorem TINT_PRO_00051_ac_algebra_and_closed_banach {a b : ℝ} (hab : a < b) :
    (∀ F G : ℝ → ℝ, TINT_DEF_00045_IsACOnIcc a b F → TINT_DEF_00045_IsACOnIcc a b G →
      (∀ α β : ℝ, TINT_DEF_00045_IsACOnIcc a b (fun x => α * F x + β * G x)) ∧
      TINT_DEF_00045_IsACOnIcc a b (fun x => F x * G x)) ∧
    TINT_DEF_00035_IsClosedSet (TINT_PRO_00049_bvNormedSpace a b hab)
      { f : TINT_DEF_00044_BVSpace a b hab | TINT_DEF_00045_IsACOnIcc a b f.val } ∧
    (∀ (u : ℕ → TINT_DEF_00044_BVSpace a b hab),
      (∀ k, TINT_DEF_00045_IsACOnIcc a b (u k).val) →
      TINT_DEF_00035_IsCauchy (TINT_PRO_00049_bvNormedSpace a b hab) u →
      ∃ v : TINT_DEF_00044_BVSpace a b hab,
        TINT_DEF_00045_IsACOnIcc a b v.val ∧
        TINT_DEF_00035_TendstoNorm (TINT_PRO_00049_bvNormedSpace a b hab) u v) := by
  have hlin : ∀ F G : ℝ → ℝ, TINT_DEF_00045_IsACOnIcc a b F → TINT_DEF_00045_IsACOnIcc a b G →
      ∀ α β : ℝ, TINT_DEF_00045_IsACOnIcc a b (fun x => α * F x + β * G x) := by
    intro F G hF hG α β ε hε
    obtain ⟨δF, hδF, hFc⟩ := hF (ε / (2 * (|α| + 1))) (by positivity)
    obtain ⟨δG, hδG, hGc⟩ := hG (ε / (2 * (|β| + 1))) (by positivity)
    refine ⟨min δF δG, lt_min hδF hδG, fun m u v hI hdisj hsum => ?_⟩
    have h1 := hFc m u v hI hdisj (lt_of_lt_of_le hsum (min_le_left _ _))
    have h2 := hGc m u v hI hdisj (lt_of_lt_of_le hsum (min_le_right _ _))
    calc ∑ j : Fin m, |(α * F (v j) + β * G (v j)) - (α * F (u j) + β * G (u j))|
        ≤ ∑ j : Fin m, (|α| * |F (v j) - F (u j)| + |β| * |G (v j) - G (u j)|) :=
          Finset.sum_le_sum fun j _ => by
            rw [show (α * F (v j) + β * G (v j)) - (α * F (u j) + β * G (u j)) =
                α * (F (v j) - F (u j)) + β * (G (v j) - G (u j)) by ring]
            exact le_trans (abs_add_le _ _) (by rw [abs_mul, abs_mul])
      _ = |α| * ∑ j : Fin m, |F (v j) - F (u j)| + |β| * ∑ j : Fin m, |G (v j) - G (u j)| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ |α| * (ε / (2 * (|α| + 1))) + |β| * (ε / (2 * (|β| + 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_of_lt h1) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg _))
      _ < ε / 2 + ε / 2 := add_lt_add
          (by rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [abs_nonneg α])
          (by rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [abs_nonneg β])
      _ = ε := by ring
  have hmul : ∀ F G : ℝ → ℝ, TINT_DEF_00045_IsACOnIcc a b F → TINT_DEF_00045_IsACOnIcc a b G →
      TINT_DEF_00045_IsACOnIcc a b (fun x => F x * G x) := by
    intro F G hF hG ε hε
    have hFbv := (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab F).2 hF |>.2.2
    have hGbv := (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab G).2 hG |>.2.2
    let MF := |F a| + TINT_DEF_00011_totalVar a b F
    let MG := |G a| + TINT_DEF_00011_totalVar a b G
    have hMF : 0 ≤ MF := le_trans (abs_nonneg _) (TINT_PRO_00018_bounded hab hFbv ⟨le_rfl, le_of_lt hab⟩).2
    have hMG : 0 ≤ MG := le_trans (abs_nonneg _) (TINT_PRO_00018_bounded hab hGbv ⟨le_rfl, le_of_lt hab⟩).2
    obtain ⟨δF, hδF, hFc⟩ := hF (ε / (2 * (MG + 1))) (by positivity)
    obtain ⟨δG, hδG, hGc⟩ := hG (ε / (2 * (MF + 1))) (by positivity)
    refine ⟨min δF δG, lt_min hδF hδG, fun m u v hI hdisj hsum => ?_⟩
    have h1 := hFc m u v hI hdisj (lt_of_lt_of_le hsum (min_le_left _ _))
    have h2 := hGc m u v hI hdisj (lt_of_lt_of_le hsum (min_le_right _ _))
    calc ∑ j : Fin m, |F (v j) * G (v j) - F (u j) * G (u j)|
        ≤ ∑ j : Fin m, (MF * |G (v j) - G (u j)| + MG * |F (v j) - F (u j)|) :=
          Finset.sum_le_sum fun j _ => by
            have hFv : |F (v j)| ≤ MF := (TINT_PRO_00018_bounded hab hFbv
              ⟨le_trans (hI j).1 (le_of_lt (hI j).2.1), (hI j).2.2⟩).2
            have hGu : |G (u j)| ≤ MG := (TINT_PRO_00018_bounded hab hGbv
              ⟨(hI j).1, le_trans (le_of_lt (hI j).2.1) (hI j).2.2⟩).2
            rw [show F (v j) * G (v j) - F (u j) * G (u j) =
                F (v j) * (G (v j) - G (u j)) + G (u j) * (F (v j) - F (u j)) by ring]
            exact le_trans (abs_add_le _ _) (by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul_of_nonneg_right hFv (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hGu (abs_nonneg _)))
      _ = MF * ∑ j : Fin m, |G (v j) - G (u j)| + MG * ∑ j : Fin m, |F (v j) - F (u j)| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ MF * (ε / (2 * (MF + 1))) + MG * (ε / (2 * (MG + 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_of_lt h2) hMF)
            (mul_le_mul_of_nonneg_left (le_of_lt h1) hMG)
      _ < ε / 2 + ε / 2 := add_lt_add
          (by rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
          (by rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
      _ = ε := by ring
  have hclosed : TINT_DEF_00035_IsClosedSet (TINT_PRO_00049_bvNormedSpace a b hab)
      { f : TINT_DEF_00044_BVSpace a b hab | TINT_DEF_00045_IsACOnIcc a b f.val } := by
    intro u hu v htend ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (by linarith)
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
        abs_of_nonneg ((TINT_PRO_00049_bvNormedSpace a b hab).norm_nonneg _)] at hlt
    have htv_lt : TINT_DEF_00011_totalVar a b (fun x => v.val x - (u N).val x) < ε / 2 := by
      have hbd : TINT_DEF_00011_totalVar a b (fun x => (u N).val x + (-1) * v.val x) < ε / 2 := by
        change |(u N).val a + (-1) * v.val a| +
          TINT_DEF_00011_totalVar a b (fun x => (u N).val x + (-1) * v.val x) < ε / 2 at hlt
        linarith [abs_nonneg ((u N).val a + (-1) * v.val a)]
      have heq_tv : TINT_DEF_00011_totalVar a b (fun x => v.val x - (u N).val x) =
          TINT_DEF_00011_totalVar a b (fun x => (u N).val x + (-1) * v.val x) := by
        unfold TINT_DEF_00011_totalVar; rw [dif_pos hab, dif_pos hab]
        congr 1; ext r; simp only [Set.mem_range]; constructor
        · rintro ⟨P, rfl⟩; refine ⟨P, Finset.sum_congr rfl fun j _ => ?_⟩
          rw [show (u N).val (P.rightPt j) + (-1) * v.val (P.rightPt j) -
                ((u N).val (P.leftPt j) + (-1) * v.val (P.leftPt j)) =
              -(v.val (P.rightPt j) - (u N).val (P.rightPt j) -
                (v.val (P.leftPt j) - (u N).val (P.leftPt j))) by ring, abs_neg]
        · rintro ⟨P, rfl⟩; refine ⟨P, Finset.sum_congr rfl fun j _ => ?_⟩
          rw [show v.val (P.rightPt j) - (u N).val (P.rightPt j) -
                (v.val (P.leftPt j) - (u N).val (P.leftPt j)) =
              -((u N).val (P.rightPt j) + (-1) * v.val (P.rightPt j) -
                ((u N).val (P.leftPt j) + (-1) * v.val (P.leftPt j))) by ring, abs_neg]
      rwa [heq_tv]
    have hdiff_bv : TINT_DEF_00011_IsBV hab (fun x => v.val x - (u N).val x) := by
      have heq : (fun x => v.val x - (u N).val x) = fun x => v.val x + (-1) * (u N).val x :=
        funext fun x => by ring
      rw [heq]; exact (TINT_PRO_00018_add hab v.prop.1 (TINT_PRO_00018_smul hab (-1) (u N).prop.1).1).1
    obtain ⟨δ, hδ, hδc⟩ := hu N (ε / 2) (by linarith)
    refine ⟨δ, hδ, fun m u' v' hI hdisj hsum => ?_⟩
    have h1 := disjoint_sum_le_totalVar hab hdiff_bv u' v' hI hdisj
    have h2 := hδc m u' v' hI hdisj hsum
    calc ∑ j : Fin m, |v.val (v' j) - v.val (u' j)|
        ≤ ∑ j : Fin m, (|(v.val (v' j) - (u N).val (v' j)) - (v.val (u' j) - (u N).val (u' j))| +
            |(u N).val (v' j) - (u N).val (u' j)|) :=
          Finset.sum_le_sum fun j _ => by
            rw [show v.val (v' j) - v.val (u' j) =
                ((v.val (v' j) - (u N).val (v' j)) - (v.val (u' j) - (u N).val (u' j))) +
                ((u N).val (v' j) - (u N).val (u' j)) by ring]
            exact abs_add_le _ _
      _ = ∑ j : Fin m, |(v.val (v' j) - (u N).val (v' j)) - (v.val (u' j) - (u N).val (u' j))| +
            ∑ j : Fin m, |(u N).val (v' j) - (u N).val (u' j)| := Finset.sum_add_distrib
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 htv_lt) h2
      _ = ε := by ring
  refine ⟨fun F G hF hG => ⟨hlin F G hF hG, hmul F G hF hG⟩, hclosed, fun u hu hcau => ?_⟩
  obtain ⟨v, htend⟩ := (TINT_PRO_00049_bv_algebra_and_banach hab).2 u hcau
  exact ⟨v, hclosed u hu v htend, htend⟩

/-- `TINT-PRO-00051` (Parte 3): Para `F ∈ BV([a, b])`, son equivalentes `F ∈ AC([a, b])`,
`T_F ∈ AC([a, b])` y `P_F, N_F ∈ AC([a, b])`. -/
theorem TINT_PRO_00051_ac_iff_varCum_and_jordan {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : TINT_DEF_00011_IsBV hab F) :
    (TINT_DEF_00045_IsACOnIcc a b F ↔ TINT_DEF_00045_IsACOnIcc a b (TINT_DEF_00044_varCum a F)) ∧
    (TINT_DEF_00045_IsACOnIcc a b (TINT_DEF_00044_varCum a F) ↔
      TINT_DEF_00045_IsACOnIcc a b (TINT_DEF_00044_posVar a F) ∧
      TINT_DEF_00045_IsACOnIcc a b (TINT_DEF_00044_negVar a F)) := by
  have hlin := (TINT_PRO_00051_ac_algebra_and_closed_banach hab).1
  have hconst : ∀ c : ℝ, TINT_DEF_00045_IsACOnIcc a b (fun _ => c) := fun c ε hε =>
    ⟨1, zero_lt_one, fun m u v _ _ _ => by simpa using hε⟩
  have hT_sub : ∀ {u v : ℝ}, a ≤ u → u < v → v ≤ b →
      TINT_DEF_00044_varCum a F v - TINT_DEF_00044_varCum a F u = TINT_DEF_00011_totalVar u v F := by
    intro u v hu huv hv
    have hbv_v : TINT_DEF_00011_IsBV (lt_of_le_of_lt hu huv) F := by
      rcases eq_or_lt_of_le hv with rfl | hvb
      · exact hF
      · exact (TINT_PRO_00018_interval_additivity (lt_of_le_of_lt hu huv) hvb hF).1
    unfold TINT_DEF_00044_varCum
    rcases eq_or_lt_of_le hu with rfl | hau
    · rw [TINT_DEF_00011_totalVar_self, sub_zero]
    · linarith [(TINT_PRO_00018_interval_additivity hau huv hbv_v).2.2]
  have hsub_bv : ∀ {u v : ℝ}, a ≤ u → (huv : u < v) → v ≤ b → TINT_DEF_00011_IsBV huv F := by
    intro u v hu huv hv
    rcases eq_or_lt_of_le hu with rfl | hau
    · rcases eq_or_lt_of_le hv with rfl | hvb
      · exact hF
      · exact (TINT_PRO_00018_interval_additivity huv hvb hF).1
    · have h1 := (TINT_PRO_00018_interval_additivity hau (lt_of_lt_of_le huv hv) hF).2.1
      rcases eq_or_lt_of_le hv with rfl | hvb
      · exact h1
      · exact (TINT_PRO_00018_interval_additivity huv hvb h1).1
  have hT_imp_F : TINT_DEF_00045_IsACOnIcc a b (TINT_DEF_00044_varCum a F) →
      TINT_DEF_00045_IsACOnIcc a b F := fun hT ε hε => by
    obtain ⟨δ, hδ, hδc⟩ := hT ε hε
    refine ⟨δ, hδ, fun m u v hI hdisj hsum => lt_of_le_of_lt ?_ (hδc m u v hI hdisj hsum)⟩
    refine Finset.sum_le_sum fun j _ => ?_
    have hdj := hT_sub (hI j).1 (hI j).2.1 (hI j).2.2
    have hbvj := hsub_bv (hI j).1 (hI j).2.1 (hI j).2.2
    let P0 : TINT_DEF_00003_Partition (u j) (v j) (hI j).2.1 :=
      { nodes := {u j, v j}, left_mem := by simp, right_mem := by simp,
        subset_Icc := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ⟨le_rfl, le_of_lt (hI j).2.1⟩
          · exact ⟨le_of_lt (hI j).2.1, le_rfl⟩ }
    have hpair : TINT_DEF_00011_partitionVar F P0 = |F (v j) - F (u j)| := by
      have hcard : P0.nodes.card = 2 := Finset.card_pair (ne_of_lt (hI j).2.1)
      have hn : P0.n = 1 := by dsimp [TINT_DEF_00003_Partition.n]; omega
      unfold TINT_DEF_00011_partitionVar
      have heq : (Finset.univ : Finset (Fin P0.n)) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
      rw [heq, Finset.sum_singleton]
      have hr : Set.range P0.pts = ({u j, v j} : Set ℝ) := by
        change Set.range (P0.nodes.orderEmbOfFin P0.card_eq) = _
        rw [Finset.range_orderEmbOfFin P0.nodes P0.card_eq]; simp [P0]
      have h0 : P0.pts ⟨0, by omega⟩ = u j := by
        obtain ⟨i, hi⟩ : ∃ i, P0.pts i = u j := by
          have : u j ∈ Set.range P0.pts := by rw [hr]; simp
          exact this
        have hle := P0.pts.monotone (show (⟨0, by omega⟩ : Fin (P0.n + 1)) ≤ i from Nat.zero_le _)
        exact le_antisymm (by rwa [hi] at hle) (P0.subset_Icc _ (P0.pts_mem ⟨0, by omega⟩)).1
      have h1 : P0.pts ⟨1, by omega⟩ = v j := by
        obtain ⟨i, hi⟩ : ∃ i, P0.pts i = v j := by
          have : v j ∈ Set.range P0.pts := by rw [hr]; simp
          exact this
        have hle := P0.pts.monotone (show i ≤ ⟨1, by omega⟩ from Fin.le_def.mpr (by
          have hi : i.val < P0.n + 1 := i.isLt
          have h2 : P0.n + 1 = 2 := by rw [hn]
          exact Nat.le_of_lt_succ (lt_of_lt_of_eq hi h2)))
        exact le_antisymm (P0.subset_Icc _ (P0.pts_mem ⟨1, by omega⟩)).2 (by rwa [hi] at hle)
      change |F (P0.pts ⟨1, by omega⟩) - F (P0.pts ⟨0, by omega⟩)| = _
      rw [h0, h1]
    have hle := partitionVar_le_totalVar hbvj P0
    rw [hpair, ← hdj] at hle
    exact le_trans hle (le_abs_self _)
  have hF_imp_T : TINT_DEF_00045_IsACOnIcc a b F →
      TINT_DEF_00045_IsACOnIcc a b (TINT_DEF_00044_varCum a F) := fun hAC ε hε => by
    obtain ⟨δ, hδ, hδc⟩ := hAC (ε / 2) (by linarith)
    refine ⟨δ, hδ, fun m u v hI hdisj hsum => ?_⟩
    rcases m with _ | m
    · simpa using hε
    have hchoice : ∀ j : Fin (m + 1), ∃ P : TINT_DEF_00003_Partition (u j) (v j) (hI j).2.1,
        TINT_DEF_00011_totalVar (u j) (v j) F - ε / (2 * ((m + 1 : ℕ) : ℝ)) <
          TINT_DEF_00011_partitionVar F P := fun j => by
      have hlt : TINT_DEF_00011_totalVar (u j) (v j) F - ε / (2 * ((m + 1 : ℕ) : ℝ)) <
          sSup (Set.range (TINT_DEF_00011_partitionVar (hab := (hI j).2.1) F)) := by
        rw [TINT_DEF_00011_totalVar, dif_pos (hI j).2.1]; linarith [show (0 : ℝ) < ε / (2 * ((m + 1 : ℕ) : ℝ)) by positivity]
      let P0 := TINT_LEM_00003_equidistant (hI j).2.1 1 Nat.one_pos
      have hne : (Set.range (TINT_DEF_00011_partitionVar (hab := (hI j).2.1) F)).Nonempty := ⟨_, P0, rfl⟩
      obtain ⟨_, ⟨P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup hne hlt
      exact ⟨P, hP⟩
    let Pj : ∀ j : Fin (m + 1), TINT_DEF_00003_Partition (u j) (v j) (hI j).2.1 := fun j => (hchoice j).choose
    have hPj : ∀ j : Fin (m + 1),
        TINT_DEF_00011_totalVar (u j) (v j) F - ε / (2 * ((m + 1 : ℕ) : ℝ)) <
          TINT_DEF_00011_partitionVar F (Pj j) := fun j => (hchoice j).choose_spec
    let idx := Σ j : Fin (m + 1), Fin (Pj j).n
    let e := Fintype.equivFin idx
    let U : Fin (Fintype.card idx) → ℝ := fun k => (Pj (e.symm k).1).leftPt (e.symm k).2
    let V : Fin (Fintype.card idx) → ℝ := fun k => (Pj (e.symm k).1).rightPt (e.symm k).2
    have hUV_len : ∑ k : Fin (Fintype.card idx), (V k - U k) = ∑ j : Fin (m + 1), (v j - u j) := by
      have h1 : ∑ k : Fin (Fintype.card idx), (V k - U k) =
          ∑ p : idx, ((Pj p.1).rightPt p.2 - (Pj p.1).leftPt p.2) :=
        Equiv.sum_comp e.symm (fun p : idx => (Pj p.1).rightPt p.2 - (Pj p.1).leftPt p.2)
      rw [h1, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ => TINT_LEM_00003_sum_widths (Pj j)
    have hUV_F : ∑ k : Fin (Fintype.card idx), |F (V k) - F (U k)| =
        ∑ j : Fin (m + 1), TINT_DEF_00011_partitionVar F (Pj j) := by
      have h1 : ∑ k : Fin (Fintype.card idx), |F (V k) - F (U k)| =
          ∑ p : idx, |F ((Pj p.1).rightPt p.2) - F ((Pj p.1).leftPt p.2)| :=
        Equiv.sum_comp e.symm (fun p : idx => |F ((Pj p.1).rightPt p.2) - F ((Pj p.1).leftPt p.2)|)
      rw [h1, Fintype.sum_sigma]; rfl
    have hF_sum : ∑ j : Fin (m + 1), TINT_DEF_00011_partitionVar F (Pj j) < ε / 2 := by
      rw [← hUV_F]
      refine hδc (Fintype.card idx) U V
        (fun k =>
          ⟨le_trans (hI (e.symm k).1).1 ((Pj (e.symm k).1).subset_Icc _ ((Pj (e.symm k).1).pts_mem ⟨(e.symm k).2.val, by omega⟩)).1,
           (Pj (e.symm k).1).leftPt_lt_rightPt (e.symm k).2,
           le_trans ((Pj (e.symm k).1).subset_Icc _ ((Pj (e.symm k).1).pts_mem ⟨(e.symm k).2.val + 1, by omega⟩)).2 (hI (e.symm k).1).2.2⟩)
        (fun k₁ k₂ hne => by
          have hp_ne : e.symm k₁ ≠ e.symm k₂ := fun h => hne (e.symm.injective h)
          by_cases hj_eq : (e.symm k₁).1 = (e.symm k₂).1
          · cases h1 : e.symm k₁ with
            | mk j₁ i₁ =>
              cases h2 : e.symm k₂ with
              | mk j₂ i₂ =>
                rw [h1, h2] at hj_eq hp_ne; dsimp only at hj_eq; subst hj_eq
                have hi_ne : i₁ ≠ i₂ := fun h => hp_ne (by subst h; rfl)
                rw [Set.disjoint_left]; intro x hx1 hx2
                dsimp only [U, V] at hx1 hx2; rw [h1] at hx1; rw [h2] at hx2
                rcases lt_or_gt_of_ne hi_ne with hlt | hgt
                · have hp : (Pj j₁).rightPt i₁ ≤ (Pj j₁).leftPt i₂ :=
                    (Pj j₁).pts.monotone (show (⟨i₁.val + 1, by omega⟩ : Fin ((Pj j₁).n + 1)) ≤
                      ⟨i₂.val, by omega⟩ from Nat.succ_le_of_lt hlt)
                  linarith [hx1.2, hx2.1]
                · have hp : (Pj j₁).rightPt i₂ ≤ (Pj j₁).leftPt i₁ :=
                    (Pj j₁).pts.monotone (show (⟨i₂.val + 1, by omega⟩ : Fin ((Pj j₁).n + 1)) ≤
                      ⟨i₁.val, by omega⟩ from Nat.succ_le_of_lt hgt)
                  linarith [hx1.1, hx2.2]
          · rw [Set.disjoint_left]; intro x hx1 hx2
            dsimp only [U, V] at hx1 hx2
            exact Set.disjoint_left.mp (hdisj _ _ hj_eq)
              ⟨lt_of_le_of_lt ((Pj (e.symm k₁).1).subset_Icc _ ((Pj (e.symm k₁).1).pts_mem ⟨(e.symm k₁).2.val, by omega⟩)).1 hx1.1,
               lt_of_lt_of_le hx1.2 ((Pj (e.symm k₁).1).subset_Icc _ ((Pj (e.symm k₁).1).pts_mem ⟨(e.symm k₁).2.val + 1, by omega⟩)).2⟩
              ⟨lt_of_le_of_lt ((Pj (e.symm k₂).1).subset_Icc _ ((Pj (e.symm k₂).1).pts_mem ⟨(e.symm k₂).2.val, by omega⟩)).1 hx2.1,
               lt_of_lt_of_le hx2.2 ((Pj (e.symm k₂).1).subset_Icc _ ((Pj (e.symm k₂).1).pts_mem ⟨(e.symm k₂).2.val + 1, by omega⟩)).2⟩)
        (by rw [hUV_len]; exact hsum)
    calc ∑ j : Fin (m + 1), |TINT_DEF_00044_varCum a F (v j) - TINT_DEF_00044_varCum a F (u j)|
        = ∑ j : Fin (m + 1), TINT_DEF_00011_totalVar (u j) (v j) F := Finset.sum_congr rfl fun j _ => by
          rw [hT_sub (hI j).1 (hI j).2.1 (hI j).2.2]
          exact abs_of_nonneg (le_trans (partitionVar_nonneg F (Pj j)) (partitionVar_le_totalVar (hsub_bv (hI j).1 (hI j).2.1 (hI j).2.2) (Pj j)))
      _ < ∑ j : Fin (m + 1), (TINT_DEF_00011_partitionVar F (Pj j) + ε / (2 * ((m + 1 : ℕ) : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) fun j _ => by linarith [hPj j]
      _ = ∑ j : Fin (m + 1), TINT_DEF_00011_partitionVar F (Pj j) + ε / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1; have hp : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hp]
      _ < ε := by linarith
  refine ⟨⟨hF_imp_T, hT_imp_F⟩, ⟨fun hT => ?_, fun ⟨hP, hN⟩ => ?_⟩⟩
  · have hF_ac := hT_imp_F hT
    have h1 := (hlin (TINT_DEF_00044_varCum a F) F hT hF_ac).1 (1 / 2) (1 / 2)
    have h2 := (hlin (TINT_DEF_00044_varCum a F) F hT hF_ac).1 (1 / 2) (-(1 / 2))
    refine ⟨?_, ?_⟩
    · have heq : TINT_DEF_00044_posVar a F = fun x =>
          1 * ((1 / 2) * TINT_DEF_00044_varCum a F x + (1 / 2) * F x) + (-(F a / 2)) * 1 := by
        funext x; unfold TINT_DEF_00044_posVar; ring
      rw [heq]; exact (hlin _ _ h1 (hconst 1)).1 1 (-(F a / 2))
    · have heq : TINT_DEF_00044_negVar a F = fun x =>
          1 * ((1 / 2) * TINT_DEF_00044_varCum a F x + (-(1 / 2)) * F x) + (F a / 2) * 1 := by
        funext x; unfold TINT_DEF_00044_negVar; ring
      rw [heq]; exact (hlin _ _ h2 (hconst 1)).1 1 (F a / 2)
  · have heq : TINT_DEF_00044_varCum a F = fun x =>
        1 * TINT_DEF_00044_posVar a F x + 1 * TINT_DEF_00044_negVar a F x := by
      funext x; unfold TINT_DEF_00044_posVar TINT_DEF_00044_negVar; ring
    rw [heq]; exact (hlin _ _ hP hN).1 1 1

/-! ## `TINT-CEX-00029` — Separación estricta `Lip([0, 1]) ⊊ AC([0, 1])` vía `√x` -/

/-- `TINT-CEX-00029`: La función `x ↦ √x` pertenece a `AC([0, 1])`, pero no a `Lip([0, 1])`. -/
theorem TINT_CEX_00029_sqrt_ac_not_lip :
    TINT_DEF_00045_IsACOnIcc 0 1 Real.sqrt ∧
    ¬ TINT_DEF_00045_IsLipOnIcc 0 1 Real.sqrt := by
  have hAC : TINT_DEF_00045_IsACOnIcc 0 1 Real.sqrt := by
    intro ε hε
    refine ⟨ε ^ 2, by positivity, fun m u v hI hdisj hsum => ?_⟩
    -- Ordenar los intervalos por su extremo izquierdo (todos distintos por disjunción)
    have hu_inj : Function.Injective u := fun i j heq => by
      by_contra hne
      let w := min (v i) (v j)
      have hlt : u i < w := lt_min (hI i).2.1 (heq ▸ (hI j).2.1)
      let x := (u i + w) / 2
      have hxu : u i < x := by dsimp [x]; linarith
      have hxw : x < w := by dsimp [x]; linarith
      exact Set.disjoint_left.mp (hdisj i j hne)
        ⟨hxu, lt_of_lt_of_le hxw (min_le_left (v i) (v j))⟩
        ⟨by rw [← heq]; exact hxu, lt_of_lt_of_le hxw (min_le_right (v i) (v j))⟩
    let S : Finset ℝ := Finset.univ.image u
    have hcard : S.card = m := by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
    let e := S.orderEmbOfFin hcard
    let idxOf : Fin m → Fin m := fun k =>
      (Finset.mem_image.mp (show e k ∈ S by
        have : e k ∈ (S : Set ℝ) := by rw [← Finset.range_orderEmbOfFin S hcard]; exact ⟨k, rfl⟩
        exact this)).choose
    have hidx_u : ∀ k : Fin m, u (idxOf k) = e k := fun k =>
      (Finset.mem_image.mp (show e k ∈ S by
        have : e k ∈ (S : Set ℝ) := by rw [← Finset.range_orderEmbOfFin S hcard]; exact ⟨k, rfl⟩
        exact this)).choose_spec.2
    have hidx_inj : Function.Injective idxOf := fun k₁ k₂ h =>
      e.injective (by rw [← hidx_u k₁, ← hidx_u k₂, h])
    have hidx_bij : Function.Bijective idxOf := (Fintype.bijective_iff_injective_and_card idxOf).mpr ⟨hidx_inj, rfl⟩
    let eqv : Fin m ≃ Fin m := Equiv.ofBijective idxOf hidx_bij
    let U : Fin m → ℝ := fun k => u (eqv k)
    let V : Fin m → ℝ := fun k => v (eqv k)
    have hord : ∀ k₁ k₂ : Fin m, k₁ < k₂ → V k₁ ≤ U k₂ := fun k₁ k₂ hlt => by
      by_contra hgt; push Not at hgt
      have hne : eqv k₁ ≠ eqv k₂ := fun h => ne_of_lt hlt (eqv.injective h)
      have hu_lt : U k₁ < U k₂ := by
        change u (idxOf k₁) < u (idxOf k₂); rw [hidx_u k₁, hidx_u k₂]; exact e.strictMono hlt
      let x := (U k₂ + min (V k₁) (V k₂)) / 2
      have hx1 : U k₂ < min (V k₁) (V k₂) := lt_min hgt (hI (eqv k₂)).2.1
      exact Set.disjoint_left.mp (hdisj (eqv k₁) (eqv k₂) hne)
        ⟨by change u (eqv k₁) < x; linarith [show x = (U k₂ + min (V k₁) (V k₂)) / 2 from rfl],
         by change x < v (eqv k₁); linarith [show x = (U k₂ + min (V k₁) (V k₂)) / 2 from rfl, show min (V k₁) (V k₂) ≤ v (eqv k₁) from min_le_left _ _]⟩
        ⟨by change u (eqv k₂) < x; linarith [show x = (U k₂ + min (V k₁) (V k₂)) / 2 from rfl],
         by change x < v (eqv k₂); linarith [show x = (U k₂ + min (V k₁) (V k₂)) / 2 from rfl, show min (V k₁) (V k₂) ≤ v (eqv k₂) from min_le_right _ _]⟩
    -- Desigualdad de traslación hacia la izquierda por inducción
    have hshift : ∀ r : ℕ, (hr : r ≤ m) →
        ∑ k : Fin r, (Real.sqrt (V ⟨k.val, by omega⟩) - Real.sqrt (U ⟨k.val, by omega⟩)) ≤
          Real.sqrt (∑ k : Fin r, (V ⟨k.val, by omega⟩ - U ⟨k.val, by omega⟩)) ∧
        ∑ k : Fin r, (V ⟨k.val, by omega⟩ - U ⟨k.val, by omega⟩) ≤
          (if h : r < m then U ⟨r, h⟩ else 1) := by
      intro r hr; induction r with
      | zero =>
        simp only [Fin.sum_univ_zero, Real.sqrt_zero, le_refl, true_and]
        split_ifs with h
        · exact (hI (eqv ⟨0, h⟩)).1
        · exact zero_le_one
      | succ r ih =>
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        let s : ℝ := ∑ k : Fin r, (V ⟨k.val, by omega⟩ - U ⟨k.val, by omega⟩)
        let h : ℝ := V ⟨r, by omega⟩ - U ⟨r, by omega⟩
        have hs_nn : 0 ≤ s := Finset.sum_nonneg fun k _ => le_of_lt (sub_pos.mpr (hI (eqv ⟨k.val, by omega⟩)).2.1)
        have hh_pos : 0 < h := sub_pos.mpr (hI (eqv ⟨r, by omega⟩)).2.1
        have hs_le_U : s ≤ U ⟨r, by omega⟩ := by
          have := ih2; rw [dif_pos (show r < m by omega)] at this; exact this
        have hstep : Real.sqrt (V ⟨r, by omega⟩) - Real.sqrt (U ⟨r, by omega⟩) ≤
            Real.sqrt (s + h) - Real.sqrt s := by
          have hr1 : (Real.sqrt (V ⟨r, by omega⟩) - Real.sqrt (U ⟨r, by omega⟩)) *
              (Real.sqrt (V ⟨r, by omega⟩) + Real.sqrt (U ⟨r, by omega⟩)) = h := by
            have h1 := Real.mul_self_sqrt (le_trans (hI (eqv ⟨r, by omega⟩)).1 (le_of_lt (hI (eqv ⟨r, by omega⟩)).2.1))
            have h2 := Real.mul_self_sqrt (hI (eqv ⟨r, by omega⟩)).1
            dsimp [h]; nlinarith
          have hr2 : (Real.sqrt (s + h) - Real.sqrt s) * (Real.sqrt (s + h) + Real.sqrt s) = h := by
            have h1 := Real.mul_self_sqrt (by linarith : 0 ≤ s + h)
            have h2 := Real.mul_self_sqrt hs_nn
            nlinarith
          have hd_pos : 0 < Real.sqrt (s + h) + Real.sqrt s := by
            have : 0 < Real.sqrt (s + h) := Real.sqrt_pos.mpr (by linarith)
            linarith [Real.sqrt_nonneg s]
          have hd_le : Real.sqrt (s + h) + Real.sqrt s ≤
              Real.sqrt (V ⟨r, by omega⟩) + Real.sqrt (U ⟨r, by omega⟩) :=
            add_le_add (Real.sqrt_le_sqrt (by dsimp [h]; linarith)) (Real.sqrt_le_sqrt hs_le_U)
          have hnn1 : 0 ≤ Real.sqrt (V ⟨r, by omega⟩) - Real.sqrt (U ⟨r, by omega⟩) :=
            sub_nonneg.mpr (Real.sqrt_le_sqrt (le_of_lt (hI (eqv ⟨r, by omega⟩)).2.1))
          nlinarith
        refine ⟨?_, ?_⟩
        · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          change ∑ k : Fin r, (Real.sqrt (V ⟨k.val, by omega⟩) - Real.sqrt (U ⟨k.val, by omega⟩)) +
            (Real.sqrt (V ⟨r, by omega⟩) - Real.sqrt (U ⟨r, by omega⟩)) ≤ Real.sqrt (s + h)
          linarith
        · rw [Fin.sum_univ_castSucc]
          change s + h ≤ _
          have hsh : s + h ≤ V ⟨r, by omega⟩ := by dsimp [h]; linarith
          split_ifs with hlt
          · exact le_trans hsh (hord ⟨r, by omega⟩ ⟨r + 1, hlt⟩ (Nat.lt_succ_self r))
          · exact le_trans hsh (hI (eqv ⟨r, by omega⟩)).2.2
    have hre1 : ∑ j : Fin m, |Real.sqrt (v j) - Real.sqrt (u j)| =
        ∑ k : Fin m, (Real.sqrt (V k) - Real.sqrt (U k)) := by
      rw [← Equiv.sum_comp eqv (fun j => |Real.sqrt (v j) - Real.sqrt (u j)|)]
      exact Finset.sum_congr rfl fun k _ => abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (le_of_lt (hI (eqv k)).2.1)))
    have hre2 : ∑ k : Fin m, (V k - U k) = ∑ j : Fin m, (v j - u j) :=
      Equiv.sum_comp eqv (fun j => v j - u j)
    rw [hre1]
    refine lt_of_le_of_lt (hshift m le_rfl).1 ?_
    rw [hre2]
    have hs_nn : 0 ≤ ∑ j : Fin m, (v j - u j) := Finset.sum_nonneg fun j _ => le_of_lt (sub_pos.mpr (hI j).2.1)
    calc Real.sqrt (∑ j : Fin m, (v j - u j))
        < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt hs_nn hsum
      _ = ε := Real.sqrt_sq (le_of_lt hε)
  have hnot_lip : ¬ TINT_DEF_00045_IsLipOnIcc 0 1 Real.sqrt := by
    rintro ⟨L, hL, hlip⟩
    let y := 1 / (L + 1) ^ 2
    have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_le_one (by positivity)]; nlinarith⟩
    have h := hlip 0 ⟨le_rfl, zero_le_one⟩ y hy_mem
    have hsq : Real.sqrt y = 1 / (L + 1) := by
      dsimp [y]; rw [show (1 : ℝ) / (L + 1) ^ 2 = ((L + 1) ^ 2)⁻¹ by rw [one_div],
        Real.sqrt_inv, Real.sqrt_sq (by positivity), one_div]
    rw [Real.sqrt_zero, sub_zero, sub_zero, hsq, abs_of_pos (by positivity : (0 : ℝ) < 1 / (L + 1)),
        abs_of_pos (by positivity : (0 : ℝ) < y)] at h
    dsimp [y] at h
    have hpos : (0 : ℝ) < L + 1 := by linarith
    have := mul_le_mul_of_nonneg_right h (sq_nonneg (L + 1))
    field_simp [hpos.ne'] at this
    linarith
  exact ⟨hAC, hnot_lip⟩

/-! ## `TINT-PRO-00052` — Continuidad absoluta de la integral de Lebesgue -/

private lemma nnIntegral_nnIndicator_ac {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator E) = μ E := by
  let sA : TINT_DEF_00024_SimpleNNFun M :=
    { toFun := TINT_DEF_00024_indicator E
      nonneg := fun x => by unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num
      measurable := fun r => by
        change { x : X | TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite (TINT_DEF_00024_indicator E x) } ∈ M.sets
        rw [show { x : X | TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.finite (TINT_DEF_00024_indicator E x) } =
            if r < 0 then Set.univ else if r < 1 then E else ∅ by
          ext x; by_cases hx : x ∈ E <;> by_cases h0 : r < 0 <;> by_cases h1 : r < 1 <;>
            simp [TINT_DEF_00024_indicator, hx, h0, h1]; linarith]
        split_ifs
        · exact M.univ_mem
        · exact hE
        · exact M.empty_mem
      finite_range := ((Set.finite_singleton (0 : ℝ)).insert 1).subset (by
        rintro _ ⟨x, rfl⟩; unfold TINT_DEF_00024_indicator; split_ifs
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)) }
  have hsEq : sA.toNNFun = TINT_DEF_00024_nnIndicator E := by
    ext x; unfold TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ E
    · rw [if_pos hx]; exact ext_finite (by simp [sA, TINT_DEF_00024_indicator, hx])
    · rw [if_neg hx]; exact ext_finite (by simp [sA, TINT_DEF_00024_indicator, hx])
  rw [← hsEq, TINT_PRO_00032_consistent_simple]
  have hrepr : ∀ x : X, sA x = ∑ _ ∈ ({()} : Finset Unit), (1 : ℝ) * TINT_DEF_00024_indicator E x := fun x => by
    simp [sA]
  rw [TINT_PRO_00031_repr_independent μ sA ({()} : Finset Unit) (fun _ => 1) (fun _ => E)
    (fun _ _ => zero_le_one) (fun _ _ => hE) hrepr]
  simp only [Finset.sum_singleton, ofReal_of_nonneg zero_le_one]
  exact one_mul (μ E)

/-- `TINT-PRO-00052`: Para toda `f ∈ ℒ¹([a, b], λ₁)`, (1) la integral de `|f|` es uniformemente
pequeña sobre conjuntos medibles `E ⊆ [a, b]` de medida suficientemente pequeña, y (2) la
integral indefinida `F(x) := c₀ + ∫_{[a, x]} f dλ₁` pertenece a `AC([a, b])`. -/
theorem TINT_PRO_00052_lebesgue_integral_ac {a b : ℝ} (hab : a < b)
    {f : ℝ → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc a b) x))) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ E : Set ℝ, E ∈ TINT_DEF_00022_lebesgueSigma1D.sets → E ⊆ Set.Icc a b →
        TINT_DEF_00022_lebesgueMeasure1D E < ofReal δ →
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (f x)) < ofReal ε) ∧
    (∀ c₀ : ℝ, TINT_DEF_00045_IsACOnIcc a b
      (fun x => c₀ + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) f)) := by
  let _ := hab
  let fI : ℝ → TINT_DEF_00015_ExtReal := fun x =>
    TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Icc a b) x)
  have hI_meas : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fun x => extAbs (fI x)) :=
    (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1 hf.1).2.2.2.1
  have hI_fin : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (fI x)) < posInf :=
    (TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D fI).mp hf |>.2
  have hpart1 : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ E : Set ℝ, E ∈ TINT_DEF_00022_lebesgueSigma1D.sets → E ⊆ Set.Icc a b →
        TINT_DEF_00022_lebesgueMeasure1D E < ofReal δ →
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (f x)) < ofReal ε := by
    intro ε hε
    let g : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun M x =>
      min (extAbs (fI x)) (finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _))
    have hg_meas : ∀ M : ℕ, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (g M) := fun M r => by
      have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (g M x).toExtReal } =
          { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (extAbs (fI x)).toExtReal } ∩
          { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)).toExtReal } := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, g]
        cases extAbs (fI x) with
        | posInf =>
          rw [min_eq_right (show finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) ≤ posInf by trivial)]
          exact ⟨fun h => ⟨by trivial, h⟩, fun h => h.2⟩
        | finite v hv =>
          by_cases hle : v ≤ ((M + 1 : ℕ) : ℝ)
          · rw [min_eq_left (show finite v hv ≤ finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) from hle)]
            exact ⟨fun h => ⟨h, lt_of_lt_of_le h hle⟩, fun h => h.1⟩
          · have hgt : ((M + 1 : ℕ) : ℝ) ≤ v := le_of_not_ge hle
            rw [min_eq_right (show finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) ≤ finite v hv from hgt)]
            exact ⟨fun h => ⟨lt_of_lt_of_le h hgt, h⟩, fun h => h.2⟩
      rw [heq]
      refine TINT_DEF_00022_lebesgueSigma1D.inter_mem (hI_meas r) ?_
      by_cases hr : r < ((M + 1 : ℕ) : ℝ)
      · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)).toExtReal } = Set.univ := by
          ext; exact ⟨fun _ => trivial, fun _ => hr⟩
        rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
      · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)).toExtReal } = ∅ := by
          ext; exact ⟨fun h => (hr h).elim, fun h => h.elim⟩
        rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
    have hg_mono : ∀ M x, g M x ≤ g (M + 1) x := fun M x =>
      min_le_min_left _ (show ((M + 1 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ (M + 1))
    have hmct := TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D g hg_meas hg_mono
    have hsup_eq_fI : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (nnSeqSup g) =
        TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (fI x)) := by
      congr 1; funext x
      refine le_antisymm (nnSup_le (A := Set.range fun M => g M x) fun _ ⟨M, hM⟩ => hM ▸ min_le_left _ _) ?_
      cases hv : extAbs (fI x) with
      | finite r hr =>
        obtain ⟨M, hM⟩ := exists_nat_ge r
        have hle : finite r hr ≤ g M x := by
          dsimp [g]; rw [hv]
          exact le_min le_rfl (show r ≤ ((M + 1 : ℕ) : ℝ) from le_trans hM (by exact_mod_cast Nat.le_succ M))
        exact le_trans hle (le_nnSup (A := Set.range fun M => g M x) ⟨M, rfl⟩)
      | posInf =>
        refine le_of_forall_lt fun c hc => ?_
        cases c with
        | posInf => exact (lt_irrefl _ hc).elim
        | finite r hr =>
          obtain ⟨M, hM⟩ := exists_nat_gt r
          have hlt_g : finite r hr < g M x := by
            dsimp [g]; rw [hv, min_eq_right (by trivial)]
            exact show r < ((M + 1 : ℕ) : ℝ) from lt_trans hM (by exact_mod_cast Nat.lt_succ_self M)
          exact lt_of_lt_of_le hlt_g (le_nnSup (A := Set.range fun M => g M x) ⟨M, rfl⟩)
    rw [hsup_eq_fI] at hmct
    let Ival : ℝ := (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (fI x))).toReal
    have hIval_eq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (fI x)) =
        ofReal Ival := by
      cases hv : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (fI x)) with
      | finite r hr => simp [Ival, hv, ofReal_of_nonneg hr]
      | posInf => rw [hv] at hI_fin; exact (lt_irrefl _ hI_fin).elim
    by_cases hsmall : Ival < ε / 2
    · refine ⟨1, zero_lt_one, fun E hEm hEsub _ => ?_⟩
      have hle : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (f x)) ≤
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (fI x)) :=
        (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
          by_cases hxE : x ∈ E
          · have hxI : x ∈ Set.Icc a b := hEsub hxE
            simp only [TINT_DEF_00024_nnIndicator, if_pos hxE, mul_one, fI]
            rw [mulMeasure_extIndicator_ac, if_pos hxI]
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hxE, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _
      refine lt_of_le_of_lt hle ?_
      rw [hIval_eq]
      have hIval_nn : 0 ≤ Ival := by
        cases hv : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (fI x)) with
        | finite r hr => dsimp only [Ival]; rw [hv]; exact hr
        | posInf => rw [hv] at hI_fin; exact (lt_irrefl _ hI_fin).elim
      rw [ofReal_of_nonneg hIval_nn, ofReal_of_nonneg (le_of_lt hε)]
      change Ival < ε; linarith
    · have hbig : 0 ≤ Ival - ε / 2 := by linarith
      have hlt_sup : ofReal (Ival - ε / 2) <
          TINT_PRO_00023_nnSup (Set.range fun M =>
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (g M)) := by
        rw [← hmct.2, hIval_eq, ofReal_of_nonneg hbig, ofReal_of_nonneg (by linarith : 0 ≤ Ival)]
        change Ival - ε / 2 < Ival; linarith
      obtain ⟨_, ⟨M, rfl⟩, hM_gt⟩ := exists_lt_of_lt_nnSup hlt_sup
      have hM_fin : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (g M) < posInf :=
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1
          fun x => min_le_left _ _) hI_fin
      obtain ⟨IM, hIM_nn, hIM_eq⟩ := (lt_posInf_iff_exists_finite _).mp hM_fin
      have hIM_gt : Ival - ε / 2 < IM := by
        dsimp only at hM_gt; rw [hIM_eq, ofReal_of_nonneg hbig] at hM_gt; exact hM_gt
      have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      refine ⟨ε / (2 * ((M + 1 : ℕ) : ℝ)), by positivity, fun E hEm hEsub hE_lt => ?_⟩
      let diff : ℝ → TINT_DEF_00015_NNExtReal := fun x =>
        match extAbs (fI x) with
        | .posInf => .posInf
        | .finite r _ => ofReal (max (r - ((M + 1 : ℕ) : ℝ)) 0)
      have hsplit : ∀ x, extAbs (fI x) = diff x + g M x := fun x => by
        dsimp only [diff, g]
        cases hx : extAbs (fI x) with
        | posInf =>
          rw [min_eq_right (show finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) ≤ posInf by trivial)]
          rfl
        | finite r hr =>
          dsimp only
          by_cases hle : r ≤ ((M + 1 : ℕ) : ℝ)
          · rw [min_eq_left (show finite r hr ≤ finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) from hle),
                max_eq_right (by linarith : r - ((M + 1 : ℕ) : ℝ) ≤ 0),
                ofReal_of_nonneg le_rfl]
            exact (zero_add (finite r hr)).symm
          · have hgt : ((M + 1 : ℕ) : ℝ) < r := lt_of_not_ge hle
            rw [min_eq_right (show finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) ≤ finite r hr from le_of_lt hgt),
                max_eq_left (by linarith : 0 ≤ r - ((M + 1 : ℕ) : ℝ)),
                ofReal_of_nonneg (by linarith)]
            exact ext_finite (by ring)
      have hdiff_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D diff := fun r => by
        have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (diff x).toExtReal } =
            if r < 0 then Set.univ
            else { x : ℝ | TINT_DEF_00015_ExtReal.finite (r + ((M + 1 : ℕ) : ℝ)) < (extAbs (fI x)).toExtReal } := by
          ext x; simp only [Set.mem_setOf_eq, diff]
          by_cases hr : r < 0
          · rw [if_pos hr]; simp only [Set.mem_univ, iff_true]
            cases extAbs (fI x) with
            | posInf => trivial
            | finite v hv =>
              dsimp only
              rw [ofReal_of_nonneg (le_max_right _ _)]
              exact show r < max (v - ((M + 1 : ℕ) : ℝ)) 0 from lt_of_lt_of_le hr (le_max_right _ _)
          · rw [if_neg hr]
            cases hfx : extAbs (fI x) with
            | posInf =>
              dsimp only
              exact ⟨fun _ => by change TINT_DEF_00015_ExtReal.finite (r + ((M + 1 : ℕ) : ℝ)) < (extAbs (fI x)).toExtReal; rw [hfx]; trivial,
                fun _ => by change TINT_DEF_00015_ExtReal.finite r < TINT_DEF_00015_ExtReal.posInf; trivial⟩
            | finite v hv =>
              dsimp only
              rw [ofReal_of_nonneg (le_max_right _ _)]
              have hxr : x ∈ { x : ℝ | TINT_DEF_00015_ExtReal.finite (r + ((M + 1 : ℕ) : ℝ)) < (extAbs (fI x)).toExtReal } ↔
                  r + ((M + 1 : ℕ) : ℝ) < v := by
                change TINT_DEF_00015_ExtReal.finite (r + ((M + 1 : ℕ) : ℝ)) < (extAbs (fI x)).toExtReal ↔ _
                rw [hfx]; exact Iff.rfl
              rw [hxr]
              change r < max (v - ((M + 1 : ℕ) : ℝ)) 0 ↔ r + ((M + 1 : ℕ) : ℝ) < v
              constructor
              · intro h; rcases lt_max_iff.mp h with h1 | h2
                · linarith
                · linarith
              · intro h; exact lt_max_of_lt_left (by linarith)
        rw [heq]; split_ifs
        · exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
        · exact hI_meas (r + ((M + 1 : ℕ) : ℝ))
      have hdiff_int_lt : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D diff < ofReal (ε / 2) := by
        have hadd := (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D hdiff_m (hg_meas M)).1
        have hsum_eq : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => diff x + g M x) =
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => extAbs (fI x)) := by
          congr 1; funext x; exact (hsplit x).symm
        rw [hsum_eq, hIval_eq, hIM_eq] at hadd
        cases hd : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D diff with
        | posInf =>
          rw [hd] at hadd
          have : TINT_DEF_00015_NNExtReal.posInf = ofReal Ival := hadd.symm
          have hIval_nn : 0 ≤ Ival := by linarith
          rw [ofReal_of_nonneg hIval_nn] at this; exact (nomatch this)
        | finite rd hrd =>
          rw [hd] at hadd
          have hadd' : Ival = rd + IM := by
            have := congrArg TINT_DEF_00015_NNExtReal.toReal hadd
            rw [ofReal_of_nonneg (by linarith : 0 ≤ Ival)] at this
            exact this
          rw [ofReal_of_nonneg (by linarith : 0 ≤ ε / 2)]
          change rd < ε / 2; linarith
      have hE_ind_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (TINT_DEF_00024_nnIndicator E) :=
        fun r => by
          have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (TINT_DEF_00024_nnIndicator E x).toExtReal } =
              if r < 0 then Set.univ else if r < 1 then E else ∅ := by
            ext x
            by_cases hx : x ∈ E
            · simp only [Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator, if_pos hx]
              by_cases h0 : r < 0
              · rw [if_pos h0]; exact ⟨fun _ => trivial, fun _ => show r < 1 by linarith⟩
              · rw [if_neg h0]; by_cases h1 : r < 1
                · rw [if_pos h1]; exact ⟨fun _ => hx, fun _ => show r < 1 from h1⟩
                · rw [if_neg h1]; exact ⟨fun h => h1 h, False.elim⟩
            · simp only [Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator, if_neg hx]
              by_cases h0 : r < 0
              · rw [if_pos h0]; exact ⟨fun _ => trivial, fun _ => show r < 0 from h0⟩
              · rw [if_neg h0]; by_cases h1 : r < 1
                · rw [if_pos h1]; exact ⟨fun h => (h0 h).elim, fun h => (hx h).elim⟩
                · rw [if_neg h1]; exact ⟨fun h => h0 h, False.elim⟩
          rw [heq]; split_ifs
          · exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
          · exact hEm
          · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
      have hdecomp : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (f x)) =
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => diff x * TINT_DEF_00024_nnIndicator E x) +
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => g M x * TINT_DEF_00024_nnIndicator E x) := by
        have hfun : (fun x => extAbs (f x) * TINT_DEF_00024_nnIndicator E x) =
            fun x => diff x * TINT_DEF_00024_nnIndicator E x + g M x * TINT_DEF_00024_nnIndicator E x := by
          funext x; by_cases hxE : x ∈ E
          · have hxI : x ∈ Set.Icc a b := hEsub hxE
            have hfI_eq : extAbs (fI x) = extAbs (f x) := by
              dsimp only [fI]; rw [mulMeasure_extIndicator_ac, if_pos hxI]
            simp only [TINT_DEF_00024_nnIndicator, if_pos hxE, mul_one, ← hfI_eq]; exact hsplit x
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hxE, mul_zero, add_zero]
        unfold TINT_DEF_00026_nnIntegralOn; rw [hfun]
        exact (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D
          (nnMeasurable_mul hdiff_m hE_ind_m) (nnMeasurable_mul (hg_meas M) hE_ind_m)).1
      have hterm1 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => diff x * TINT_DEF_00024_nnIndicator E x) <
          ofReal (ε / 2) :=
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
          by_cases hx : x ∈ E <;> simp [TINT_DEF_00024_nnIndicator, hx, TINT_DEF_00015_NNExtReal.zero_le]) hdiff_int_lt
      have hterm2 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => g M x * TINT_DEF_00024_nnIndicator E x) <
          ofReal (ε / 2) := by
        have hle1 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => g M x * TINT_DEF_00024_nnIndicator E x) ≤
            finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) * TINT_DEF_00022_lebesgueMeasure1D E := by
          calc TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => g M x * TINT_DEF_00024_nnIndicator E x)
              ≤ TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
                  (fun x => finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) * TINT_DEF_00024_nnIndicator E x) :=
                (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x =>
                  mul_le_mul' (min_le_right _ _) le_rfl
            _ = finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) *
                  TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00024_nnIndicator E) := by
                have hconst := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
                  (TINT_DEF_00024_nnIndicator E) (TINT_DEF_00024_nnIndicator E)).2.2.1
                  ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
                rwa [ofReal_of_nonneg (Nat.cast_nonneg (M + 1))] at hconst
            _ = finite ((M + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) * TINT_DEF_00022_lebesgueMeasure1D E := by
                congr 1; exact nnIntegral_nnIndicator_ac TINT_DEF_00022_lebesgueMeasure1D hEm
        refine lt_of_le_of_lt hle1 ?_
        cases hme : TINT_DEF_00022_lebesgueMeasure1D E with
        | posInf =>
          rw [hme, ofReal_of_nonneg (by positivity)] at hE_lt; exact (nomatch hE_lt)
        | finite me hme_nn =>
          rw [hme, ofReal_of_nonneg (by positivity : 0 ≤ ε / (2 * ((M + 1 : ℕ) : ℝ)))] at hE_lt
          rw [ofReal_of_nonneg (by linarith : 0 ≤ ε / 2)]
          change ((M + 1 : ℕ) : ℝ) * me < ε / 2
          change me < ε / (2 * ((M + 1 : ℕ) : ℝ)) at hE_lt
          have := mul_lt_mul_of_pos_left hE_lt hM_pos
          field_simp [hM_pos.ne'] at this ⊢; linarith
      rw [hdecomp]
      cases ht1 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => diff x * TINT_DEF_00024_nnIndicator E x) with
      | posInf => rw [ht1, ofReal_of_nonneg (by linarith : 0 ≤ ε / 2)] at hterm1; exact (nomatch hterm1)
      | finite r1 hr1 =>
        cases ht2 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => g M x * TINT_DEF_00024_nnIndicator E x) with
        | posInf => rw [ht2, ofReal_of_nonneg (by linarith : 0 ≤ ε / 2)] at hterm2; exact (nomatch hterm2)
        | finite r2 hr2 =>
          rw [ht1, ofReal_of_nonneg (by linarith : 0 ≤ ε / 2)] at hterm1
          rw [ht2, ofReal_of_nonneg (by linarith : 0 ≤ ε / 2)] at hterm2
          rw [ofReal_of_nonneg (le_of_lt hε)]
          change r1 + r2 < ε
          change r1 < ε / 2 at hterm1
          change r2 < ε / 2 at hterm2
          linarith
  refine ⟨hpart1, fun c₀ ε hε => ?_⟩
  obtain ⟨δ, hδ, hδc⟩ := hpart1 ε hε
  refine ⟨δ, hδ, fun m u v hI hdisj hsum => ?_⟩
  let E : Set ℝ := ⋃ j : Fin m, Set.Ioo (u j) (v j)
  have hE_eq : E = ⋃ j ∈ (Finset.univ : Finset (Fin m)), Set.Ioo (u j) (v j) := by simp [E]
  have hE_pair := lebesgue1D_measure_biUnion_finset (Finset.univ : Finset (Fin m))
    (fun j => Set.Ioo (u j) (v j))
    (fun j _ => (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hI j).2.1)).1)
    (fun i _ j _ hij => hdisj i j hij)
  rw [← hE_eq] at hE_pair
  have hE_sub : E ⊆ Set.Icc a b := fun x hx => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact ⟨le_trans (hI j).1 (le_of_lt hj.1), le_trans (le_of_lt hj.2) (hI j).2.2⟩
  have hE_vol : TINT_DEF_00022_lebesgueMeasure1D E = ofReal (∑ j : Fin m, (v j - u j)) := by
    rw [hE_pair.2]
    have hs_eq : ∀ S : Finset (Fin m),
        ∑ j ∈ S, TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) =
        ofReal (∑ j ∈ S, (v j - u j)) := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => simp; rfl
      | @insert j S hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, ih,
            (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hI j).2.1)).2,
            ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt (hI j).2.1)),
            ofReal_of_nonneg (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (le_of_lt (hI k).2.1)),
            ofReal_of_nonneg (add_nonneg (sub_nonneg.mpr (le_of_lt (hI j).2.1))
              (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (le_of_lt (hI k).2.1)))]
        rfl
    exact hs_eq Finset.univ
  have hE_lt : TINT_DEF_00022_lebesgueMeasure1D E < ofReal δ := by
    rw [hE_vol, ofReal_of_nonneg (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (le_of_lt (hI j).2.1)),
        ofReal_of_nonneg (le_of_lt hδ)]
    exact hsum
  have hInt_lt := hδc E hE_pair.1 hE_sub hE_lt
  have hsub_int : ∀ j : Fin m,
      (c₀ + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (v j)) f) -
      (c₀ + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (u j)) f) =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) f := fun j => by
    have h1 := l1IntegralOn_add_disjoint_fin (_a := a) (_b := b) hf (hI j).1 (le_of_lt (hI j).2.1)
    have hIoo_Icc : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) f =
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (u j) (v j)) f := by
      have hsm : ({u j, v j} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
        rw [show ({u j, v j} : Set ℝ) = {u j} ∪ {v j} by ext x; simp [or_comm]]
        exact TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_singleton _).1 (lebesgue1D_singleton _).1
      have hs0 : TINT_DEF_00022_lebesgueMeasure1D {u j, v j} = 0 := by
        refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
        calc TINT_DEF_00022_lebesgueOuter1D ({u j} ∪ {v j})
            ≤ TINT_DEF_00022_lebesgueOuter1D {u j} + TINT_DEF_00022_lebesgueOuter1D {v j} :=
              lebesgue1D_union_le _ _
          _ = 0 := by
              change TINT_DEF_00022_lebesgueMeasure1D {u j} + TINT_DEF_00022_lebesgueMeasure1D {v j} = 0
              rw [(lebesgue1D_singleton _).2, (lebesgue1D_singleton _).2, add_zero]
      have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
          (fun x => TINT_CNV_00002_mulMeasure (fI x) (extIndicator (Set.Ioo (u j) (v j)) x) =
            TINT_CNV_00002_mulMeasure (fI x) (extIndicator (Set.Icc (u j) (v j)) x)) :=
        ⟨{u j, v j}, hsm, hs0, fun x hx => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
          have : x ∈ Set.Ioo (u j) (v j) ↔ x ∈ Set.Icc (u j) (v j) :=
            ⟨fun h => ⟨le_of_lt h.1, le_of_lt h.2⟩,
             fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hx.1), lt_of_le_of_ne h.2 hx.2⟩⟩
          simp [extIndicator, TINT_DEF_00024_indicator, this]⟩
      have hL1_ind : ∀ {S : Set ℝ}, S ∈ TINT_DEF_00022_lebesgueSigma1D.sets →
          TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
            (fun x => TINT_CNV_00002_mulMeasure (fI x) (extIndicator S x)) := fun {S} hSm => by
        have hpos_le : ∀ x, extPosPart (TINT_CNV_00002_mulMeasure (fI x) (extIndicator S x)) ≤ extPosPart (fI x) :=
          fun x => by
            rw [mulMeasure_extIndicator_ac]
            by_cases hx : x ∈ S
            · rw [if_pos hx]
            · rw [if_neg hx, show extPosPart (.finite 0) = 0 from ext_finite (by simp)]
              exact TINT_DEF_00015_NNExtReal.zero_le _
        have hneg_le : ∀ x, extNegPart (TINT_CNV_00002_mulMeasure (fI x) (extIndicator S x)) ≤ extNegPart (fI x) :=
          fun x => by
            rw [mulMeasure_extIndicator_ac]
            by_cases hx : x ∈ S
            · rw [if_pos hx]
            · rw [if_neg hx, show extNegPart (.finite 0) = 0 from ext_finite (by simp)]
              exact TINT_DEF_00015_NNExtReal.zero_le _
        exact ⟨(TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1 (extMeasurable_extIndicator_ac hSm)).2.2.1,
          lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hpos_le) hf.2.1,
          lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hneg_le) hf.2.2⟩
      have heq_sub : ∀ (S : Set ℝ), S ⊆ Set.Icc a b →
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D S f =
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D S fI := fun S hS => by
        unfold TINT_DEF_00028_l1IntegralOn; congr 1; funext x
        rw [mulMeasure_extIndicator_ac, mulMeasure_extIndicator_ac]
        by_cases hx : x ∈ S
        · simp only [if_pos hx, fI]; rw [mulMeasure_extIndicator_ac, if_pos (hS hx)]
        · simp only [if_neg hx]
      rw [heq_sub _ (fun x hx => ⟨le_trans (hI j).1 (le_of_lt hx.1), le_trans (le_of_lt hx.2) (hI j).2.2⟩),
          heq_sub _ (fun x hx => ⟨le_trans (hI j).1 hx.1, le_trans hx.2 (hI j).2.2⟩)]
      have hm1 := (hL1_ind (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hI j).2.1)).1).1
      have hm2 := hL1_ind (lebesgue1D_Icc_mem_and_vol (le_of_lt (hI j).2.1)).1
      exact (TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hm2 hm1 hae).2
    have heq_fI : ∀ {x : ℝ}, x ≤ b →
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) f =
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) fI := fun {x} hx => by
      unfold TINT_DEF_00028_l1IntegralOn; congr 1; funext t
      rw [mulMeasure_extIndicator_ac, mulMeasure_extIndicator_ac]
      by_cases ht : t ∈ Set.Icc a x
      · simp only [if_pos ht, fI]; rw [mulMeasure_extIndicator_ac, if_pos ⟨ht.1, le_trans ht.2 hx⟩]
      · simp only [if_neg ht]
    have heq_uv : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (u j) (v j)) f =
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (u j) (v j)) fI := by
      unfold TINT_DEF_00028_l1IntegralOn; congr 1; funext t
      rw [mulMeasure_extIndicator_ac, mulMeasure_extIndicator_ac]
      by_cases ht : t ∈ Set.Icc (u j) (v j)
      · simp only [if_pos ht, fI]; rw [mulMeasure_extIndicator_ac, if_pos ⟨le_trans (hI j).1 ht.1, le_trans ht.2 (hI j).2.2⟩]
      · simp only [if_neg ht]
    rw [heq_fI (hI j).2.2, heq_fI (le_trans (le_of_lt (hI j).2.1) (hI j).2.2), hIoo_Icc, heq_uv]
    linarith
  have htri_j : ∀ j : Fin m,
      |TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) f| ≤
      (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (f x))).toReal := fun j => by
    have hL1j : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Ioo (u j) (v j)) x)) := by
      have heq : (fun x => TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Ioo (u j) (v j)) x)) =
          fun x => TINT_CNV_00002_mulMeasure (fI x) (extIndicator (Set.Ioo (u j) (v j)) x) := funext fun x => by
        rw [mulMeasure_extIndicator_ac, mulMeasure_extIndicator_ac]
        by_cases hx : x ∈ Set.Ioo (u j) (v j)
        · simp only [if_pos hx, fI]; rw [mulMeasure_extIndicator_ac,
            if_pos ⟨le_trans (hI j).1 (le_of_lt hx.1), le_trans (le_of_lt hx.2) (hI j).2.2⟩]
        · simp only [if_neg hx]
      rw [heq]
      have hpos_le : ∀ x, extPosPart (TINT_CNV_00002_mulMeasure (fI x) (extIndicator (Set.Ioo (u j) (v j)) x)) ≤ extPosPart (fI x) :=
        fun x => by
          rw [mulMeasure_extIndicator_ac]
          by_cases hx : x ∈ Set.Ioo (u j) (v j)
          · rw [if_pos hx]
          · rw [if_neg hx, show extPosPart (.finite 0) = 0 from ext_finite (by simp)]
            exact TINT_DEF_00015_NNExtReal.zero_le _
      have hneg_le : ∀ x, extNegPart (TINT_CNV_00002_mulMeasure (fI x) (extIndicator (Set.Ioo (u j) (v j)) x)) ≤ extNegPart (fI x) :=
        fun x => by
          rw [mulMeasure_extIndicator_ac]
          by_cases hx : x ∈ Set.Ioo (u j) (v j)
          · rw [if_pos hx]
          · rw [if_neg hx, show extNegPart (.finite 0) = 0 from ext_finite (by simp)]
            exact TINT_DEF_00015_NNExtReal.zero_le _
      exact ⟨(TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
          (extMeasurable_extIndicator_ac (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hI j).2.1)).1)).2.2.1,
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hpos_le) hf.2.1,
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hneg_le) hf.2.2⟩
    have htri := (TINT_PRO_00033_mono_and_triangle TINT_DEF_00022_lebesgueMeasure1D hL1j hL1j).2
    have heq_a : (fun x => extAbs (TINT_CNV_00002_mulMeasure (f x) (extIndicator (Set.Ioo (u j) (v j)) x))) =
        fun x => extAbs (f x) * TINT_DEF_00024_nnIndicator (Set.Ioo (u j) (v j)) x := funext fun x => by
      rw [mulMeasure_extIndicator_ac]
      by_cases hx : x ∈ Set.Ioo (u j) (v j)
      · rw [if_pos hx, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
      · rw [if_neg hx, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
        exact ext_finite (by simp)
    rw [heq_a] at htri
    exact htri
  have hsum_nn : ∑ j : Fin m,
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (f x)) =
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (f x)) := by
    have hadd_f : ∀ S : Finset (Fin m),
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (⋃ j ∈ S, Set.Ioo (u j) (v j)) (fun x => extAbs (f x)) =
        ∑ j ∈ S, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (f x)) := by
      classical
      intro S; induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
        unfold TINT_DEF_00026_nnIntegralOn
        have h0 : (fun x => extAbs (f x) * TINT_DEF_00024_nnIndicator (∅ : Set ℝ) x) =
            fun x => ofReal 0 * TINT_DEF_00024_nnIndicator (∅ : Set ℝ) x := funext fun x => by
          have he : TINT_DEF_00024_nnIndicator (∅ : Set ℝ) x = 0 := if_neg (Set.notMem_empty x)
          rw [he, mul_zero, mul_zero]
        rw [h0, (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
              (TINT_DEF_00024_nnIndicator ∅) (TINT_DEF_00024_nnIndicator ∅)).2.2.1 0 le_rfl,
            nnIntegral_nnIndicator_ac TINT_DEF_00022_lebesgueMeasure1D TINT_DEF_00022_lebesgueSigma1D.empty_mem,
            TINT_DEF_00022_lebesgueMeasure1D.empty, mul_zero]
      | @insert j S hj ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hj, ← ih]
        have hm_ind_nn : ∀ {A : Set ℝ}, A ∈ TINT_DEF_00022_lebesgueSigma1D.sets →
            TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (TINT_DEF_00024_nnIndicator A) :=
          fun {A} hAm r => by
            have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (TINT_DEF_00024_nnIndicator A x).toExtReal } =
                if r < 0 then Set.univ else if r < 1 then A else ∅ := by
              ext x
              by_cases hx : x ∈ A
              · simp only [Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator, if_pos hx]
                by_cases h0 : r < 0
                · rw [if_pos h0]; exact ⟨fun _ => trivial, fun _ => show r < 1 by linarith⟩
                · rw [if_neg h0]; by_cases h1 : r < 1
                  · rw [if_pos h1]; exact ⟨fun _ => hx, fun _ => show r < 1 from h1⟩
                  · rw [if_neg h1]; exact ⟨fun h => h1 h, False.elim⟩
              · simp only [Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator, if_neg hx]
                by_cases h0 : r < 0
                · rw [if_pos h0]; exact ⟨fun _ => trivial, fun _ => show r < 0 from h0⟩
                · rw [if_neg h0]; by_cases h1 : r < 1
                  · rw [if_pos h1]; exact ⟨fun h => (h0 h).elim, fun h => (hx h).elim⟩
                  · rw [if_neg h1]; exact ⟨fun h => h0 h, False.elim⟩
            rw [heq]; split_ifs
            · exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
            · exact hAm
            · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
        have hm_j : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
            (fun x => extAbs (f x) * TINT_DEF_00024_nnIndicator (Set.Ioo (u j) (v j)) x) := by
          have : (fun x => extAbs (f x) * TINT_DEF_00024_nnIndicator (Set.Ioo (u j) (v j)) x) =
              fun x => extAbs (fI x) * TINT_DEF_00024_nnIndicator (Set.Ioo (u j) (v j)) x := funext fun x => by
            by_cases hx : x ∈ Set.Ioo (u j) (v j)
            · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, fI]
              rw [mulMeasure_extIndicator_ac, if_pos ⟨le_trans (hI j).1 (le_of_lt hx.1), le_trans (le_of_lt hx.2) (hI j).2.2⟩]
            · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
          rw [this]
          exact nnMeasurable_mul hI_meas (hm_ind_nn (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hI j).2.1)).1)
        have hm_S : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
            (fun x => extAbs (f x) * TINT_DEF_00024_nnIndicator (⋃ k ∈ S, Set.Ioo (u k) (v k)) x) := by
          have : (fun x => extAbs (f x) * TINT_DEF_00024_nnIndicator (⋃ k ∈ S, Set.Ioo (u k) (v k)) x) =
              fun x => extAbs (fI x) * TINT_DEF_00024_nnIndicator (⋃ k ∈ S, Set.Ioo (u k) (v k)) x := funext fun x => by
            by_cases hx : x ∈ ⋃ k ∈ S, Set.Ioo (u k) (v k)
            · obtain ⟨k, _, hxk⟩ := Set.mem_iUnion₂.mp hx
              simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, fI]
              rw [mulMeasure_extIndicator_ac, if_pos ⟨le_trans (hI k).1 (le_of_lt hxk.1), le_trans (le_of_lt hxk.2) (hI k).2.2⟩]
            · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
          rw [this]
          have hSm := (lebesgue1D_measure_biUnion_finset S (fun k => Set.Ioo (u k) (v k))
            (fun k _ => (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hI k).2.1)).1)
            (fun i _ k _ hik => hdisj i k hik)).1
          exact nnMeasurable_mul hI_meas (hm_ind_nn hSm)
        have hdisj_jS : Disjoint (Set.Ioo (u j) (v j)) (⋃ k ∈ S, Set.Ioo (u k) (v k)) := by
          rw [Set.disjoint_left]; intro x hx1 hx2
          obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx2
          exact Set.disjoint_left.mp (hdisj j k fun h => hj (h ▸ hk)) hx1 hxk
        have hpt : (fun x => extAbs (f x) * TINT_DEF_00024_nnIndicator (Set.Ioo (u j) (v j) ∪ ⋃ k ∈ S, Set.Ioo (u k) (v k)) x) =
            fun x => extAbs (f x) * TINT_DEF_00024_nnIndicator (Set.Ioo (u j) (v j)) x +
              extAbs (f x) * TINT_DEF_00024_nnIndicator (⋃ k ∈ S, Set.Ioo (u k) (v k)) x := funext fun x => by
          by_cases h1 : x ∈ Set.Ioo (u j) (v j)
          · have h2 : x ∉ ⋃ k ∈ S, Set.Ioo (u k) (v k) := Set.disjoint_left.mp hdisj_jS h1
            simp [TINT_DEF_00024_nnIndicator, h1, h2]
          · by_cases h2 : x ∈ ⋃ k ∈ S, Set.Ioo (u k) (v k)
            · simp [TINT_DEF_00024_nnIndicator, h1, h2]
            · simp [TINT_DEF_00024_nnIndicator, h1, h2]
        unfold TINT_DEF_00026_nnIntegralOn; rw [hpt]
        exact (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D hm_j hm_S).1
    rw [hE_eq, hadd_f Finset.univ]
  have hsum_toReal : ∑ j : Fin m,
      (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (f x))).toReal =
      (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (f x))).toReal := by
    have hfin_j : ∀ j : Fin m,
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (f x)) < posInf := fun j =>
      lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
        by_cases hx : x ∈ Set.Ioo (u j) (v j)
        · have hxI : x ∈ Set.Icc a b := ⟨le_trans (hI j).1 (le_of_lt hx.1), le_trans (le_of_lt hx.2) (hI j).2.2⟩
          simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, fI]
          rw [mulMeasure_extIndicator_ac, if_pos hxI]
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _) hI_fin
    rw [← hsum_nn]
    have haux : ∀ S : Finset (Fin m),
        (∑ j ∈ S, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (f x))).toReal =
        ∑ j ∈ S, (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (f x))).toReal ∧
        ∑ j ∈ S, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (f x)) < posInf := by
      classical
      intro S; induction S using Finset.induction_on with
      | empty => exact ⟨rfl, finite_lt_posInf 0 le_rfl⟩
      | @insert j S hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        obtain ⟨rj, hrj, hjeq⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_j j)
        obtain ⟨rS, hrS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp ih.2
        refine ⟨?_, by rw [hjeq, hSeq]; exact finite_lt_posInf (rj + rS) (add_nonneg hrj hrS)⟩
        have h1 : (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (f x)) +
            ∑ k ∈ S, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u k) (v k)) (fun x => extAbs (f x))).toReal = rj + rS := by
          rw [hjeq, hSeq]; rfl
        rw [h1, hjeq, ← ih.1, hSeq]; rfl
    exact (haux Finset.univ).1.symm
  calc ∑ j : Fin m, |(c₀ + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (v j)) f) -
        (c₀ + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a (u j)) f)|
      = ∑ j : Fin m, |TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) f| :=
        Finset.sum_congr rfl fun j _ => by rw [hsub_int j]
    _ ≤ ∑ j : Fin m, (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (f x))).toReal :=
        Finset.sum_le_sum fun j _ => htri_j j
    _ = (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (f x))).toReal := hsum_toReal
    _ < ε := by
        cases hv : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (f x)) with
        | posInf => rw [hv, ofReal_of_nonneg (le_of_lt hε)] at hInt_lt; exact (nomatch hInt_lt)
        | finite r hr =>
          rw [hv, ofReal_of_nonneg (le_of_lt hε)] at hInt_lt; exact hInt_lt

/-! ## `TINT-LEM-00014` — Cota de Vitali para la imagen de un conjunto diferenciable -/

/-- `TINT-LEM-00014`: (1) Si `B ⊆ (a, b)` y `F` es derivable en todo `x ∈ B` con `|F'(x)| ≤ M`,
entonces `λ₁*(F(B)) ≤ 5 M λ₁*(B)` (vía familia `ℱ` definida por comprensión sin selección
simultánea y `TINT_COR_00015_vitali_arbitrary_5r`). (2) Si además `F ∈ BV([a, b])` y `E ⊆ D` es
medible en `(a, b)`, entonces `λ₁*(F(E)) ≤ 5 ∫_E |F'| dλ₁`. -/
theorem TINT_LEM_00014_image_outer_measure_bound {a b : ℝ} (hab : a < b) (F : ℝ → ℝ) :
    (∀ (B : Set ℝ) (M : ℝ), B ⊆ Set.Ioo a b → 0 ≤ M →
      (∀ x ∈ B, ∃ L : ℝ, HasDerivAt F L x ∧ |L| ≤ M) →
      TINT_DEF_00022_lebesgueOuter1D (F '' B) ≤
        ofReal (5 * M) * TINT_DEF_00022_lebesgueOuter1D B) ∧
    (TINT_DEF_00011_IsBV hab F →
      ∀ E : Set ℝ, E ∈ TINT_DEF_00022_lebesgueSigma1D.sets →
      E ⊆ Set.Ioo a b → (∀ x ∈ E, ∃ L : ℝ, HasDerivAt F L x) →
      TINT_DEF_00022_lebesgueOuter1D (F '' E) ≤
        ofReal 5 * TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E
          (fun x => ofReal |deriv F x|)) := by
  have hpart1 : ∀ (B : Set ℝ) (M : ℝ), B ⊆ Set.Ioo a b → 0 ≤ M →
      (∀ x ∈ B, ∃ L : ℝ, HasDerivAt F L x ∧ |L| ≤ M) →
      TINT_DEF_00022_lebesgueOuter1D (F '' B) ≤
        ofReal (5 * M) * TINT_DEF_00022_lebesgueOuter1D B := by
    intro B M hBsub hM hderiv
    by_cases hBempty : B = ∅
    · subst hBempty
      simp [TINT_DEF_00022_lebesgueOuter1D.empty]
    have hBfin : TINT_DEF_00022_lebesgueOuter1D B < posInf :=
      lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono hBsub)
        (by rw [show TINT_DEF_00022_lebesgueOuter1D (Set.Ioo a b) = TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo a b) from rfl,
            (lebesgue1D_Ioo_mem_and_vol (le_of_lt hab)).2, ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt hab))]; trivial)
    obtain ⟨bval, hbval_nn, hbval_eq⟩ := (lt_posInf_iff_exists_finite _).mp hBfin
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        TINT_DEF_00022_lebesgueOuter1D (F '' B) ≤ ofReal (5 * (M + ε) * (bval + ε)) := fun ε hε => by
      obtain ⟨U₀, hU₀_open, hBU₀, hU₀_lt⟩ := lebesgue1D_open_cover_of_finite hε hBfin
      let U : Set ℝ := Set.Ioo a b ∩ U₀
      have hU_open : IsOpen U := isOpen_Ioo.inter hU₀_open
      have hBU : B ⊆ U := fun x hx => ⟨hBsub hx, hBU₀ hx⟩
      have hU_m : U ∈ TINT_DEF_00022_lebesgueSigma1D.sets := lebesgue1D_open_mem hU_open
      have hU_lt : TINT_DEF_00022_lebesgueMeasure1D U < ofReal (bval + ε) := by
        refine lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right) ?_
        have hb1 : TINT_DEF_00022_lebesgueOuter1D U₀ < ofReal bval + ofReal ε := by
          rw [ofReal_of_nonneg hbval_nn]; exact hbval_eq ▸ hU₀_lt
        have heq_b : ofReal bval + ofReal ε = ofReal (bval + ε) := by
          rw [ofReal_of_nonneg hbval_nn, ofReal_of_nonneg (le_of_lt hε),
              ofReal_of_nonneg (by linarith : 0 ≤ bval + ε)]; rfl
        rwa [heq_b] at hb1
      -- Familia `ℱ` definida por comprensión (cero selección simultánea no numerable)
      let ℱ : Set ((Fin 1 → ℝ) × ℝ) :=
        { p | p.1 0 ∈ B ∧ 0 < p.2 ∧ p.2 < 1 / 5 ∧
              Set.Ioo (p.1 0 - 5 * p.2) (p.1 0 + 5 * p.2) ⊆ U ∧
              ∀ t ∈ Set.Ioo (p.1 0 - 5 * p.2) (p.1 0 + 5 * p.2),
                |F t - F (p.1 0)| ≤ (M + ε) * |t - p.1 0| }
      have hB_cov : TINT_DEF_00022_embed1D '' B ⊆ ⋃ p ∈ ℱ, TINT_DEF_00039_euclidBall p.1 p.2 := by
        rintro _ ⟨x, hxB, rfl⟩
        obtain ⟨L, hL, hLM⟩ := hderiv x hxB
        obtain ⟨δU, hδU, hballU⟩ := Metric.isOpen_iff.mp hU_open x (hBU hxB)
        obtain ⟨δD, hδD, hballD⟩ := Metric.tendsto_nhdsWithin_nhds.mp
          (hasDerivAt_iff_tendsto_slope_zero.mp hL) ε hε
        let ρ : ℝ := min (min δU δD) 1 / 6
        have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
        have hρ_lt : ρ < 1 / 5 := by
          have : min (min δU δD) 1 ≤ 1 := min_le_right _ _
          dsimp [ρ]; linarith
        have h5ρ_U : Set.Ioo (x - 5 * ρ) (x + 5 * ρ) ⊆ U := fun t ht =>
          hballU (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have h1 : 5 * ρ < δU := by
              have : min (min δU δD) 1 ≤ δU := le_trans (min_le_left _ _) (min_le_left _ _)
              dsimp [ρ]; linarith
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have h5ρ_D : ∀ t ∈ Set.Ioo (x - 5 * ρ) (x + 5 * ρ), |F t - F x| ≤ (M + ε) * |t - x| := fun t ht => by
          by_cases htx : t = x
          · simp [htx]
          · have h1 : |t - x| < δD := by
              have hle : min (min δU δD) 1 ≤ δD := le_trans (min_le_left _ _) (min_le_right _ _)
              rw [abs_lt]; dsimp [ρ] at ht ⊢
              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hd := hballD (sub_ne_zero.mpr htx) (by rwa [Real.dist_eq, sub_zero])
            rw [Real.dist_eq] at hd
            simp only [smul_eq_mul, add_sub_cancel] at hd
            have hpos : 0 < |t - x| := abs_pos.mpr (sub_ne_zero.mpr htx)
            have hq : |(F t - F x) / (t - x)| ≤ M + ε := by
              have htri := abs_sub_abs_le_abs_sub ((F t - F x) / (t - x)) L
              have hslope : (t - x)⁻¹ * (F t - F x) = (F t - F x) / (t - x) := by ring
              rw [hslope] at hd
              linarith
            rw [abs_div, div_le_iff₀ hpos] at hq
            exact hq
        refine Set.mem_iUnion₂.mpr ⟨(TINT_DEF_00022_embed1D x, ρ), ⟨hxB, hρ_pos, hρ_lt, h5ρ_U, h5ρ_D⟩, ?_⟩
        show TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D x) (TINT_DEF_00022_embed1D x) < ρ
        unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm
        simpa using hρ_pos
      have hℱ_ne : ℱ.Nonempty := by
        obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hBempty
        obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (hB_cov ⟨x0, hx0, rfl⟩)
        exact ⟨p, hp⟩
      obtain ⟨J, sel, hsel_mem, hJ_disj, hJ_cov⟩ :=
        TINT_COR_00015_vitali_arbitrary_5r ℱ hℱ_ne (1 / 5)
          (fun p hp => hp.2.1) (fun p hp => le_of_lt hp.2.2.1)
      have hFB_sub : F '' B ⊆ ⋃ j ∈ J,
          Set.Icc (F ((sel j).1 0) - 5 * (M + ε) * (sel j).2)
                  (F ((sel j).1 0) + 5 * (M + ε) * (sel j).2) := by
        rintro _ ⟨x, hxB, rfl⟩
        have hmem_u : TINT_DEF_00022_embed1D x ∈ ⋃ p ∈ ℱ, TINT_DEF_00039_euclidBall p.1 p.2 :=
          hB_cov ⟨x, hxB, rfl⟩
        obtain ⟨j, hjJ, hxj⟩ := Set.mem_iUnion₂.mp (hJ_cov hmem_u)
        have hdist : |x - (sel j).1 0| < 5 * (sel j).2 := by
          change TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D x) (sel j).1 < 5 * (sel j).2 at hxj
          unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm at hxj
          simpa [Finset.univ_unique, Real.sqrt_sq_eq_abs, TINT_DEF_00022_embed1D] using hxj
        have hx_in : x ∈ Set.Ioo ((sel j).1 0 - 5 * (sel j).2) ((sel j).1 0 + 5 * (sel j).2) := by
          rw [abs_lt] at hdist; exact ⟨by linarith, by linarith⟩
        have hbound := (hsel_mem j hjJ).2.2.2.2 x hx_in
        have hle : |F x - F ((sel j).1 0)| ≤ 5 * (M + ε) * (sel j).2 :=
          le_trans hbound (by nlinarith [hdist])
        refine Set.mem_iUnion₂.mpr ⟨j, hjJ, ?_⟩
        rw [abs_le] at hle; exact ⟨by linarith, by linarith⟩
      -- Suma de medidas exteriores de los intervalos imagen
      classical
      let Iset : ℕ → Set ℝ := fun j =>
        if j ∈ J then Set.Icc (F ((sel j).1 0) - 5 * (M + ε) * (sel j).2)
                              (F ((sel j).1 0) + 5 * (M + ε) * (sel j).2)
        else ∅
      let Bset : ℕ → Set ℝ := fun j =>
        if j ∈ J then Set.Ioo ((sel j).1 0 - (sel j).2) ((sel j).1 0 + (sel j).2) else ∅
      have hFB_sub' : F '' B ⊆ ⋃ j : ℕ, Iset j := fun y hy => by
        obtain ⟨j, hjJ, hyj⟩ := Set.mem_iUnion₂.mp (hFB_sub hy)
        exact Set.mem_iUnion.mpr ⟨j, by dsimp [Iset]; rwa [if_pos hjJ]⟩
      have hBset_m : ∀ j : ℕ, Bset j ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun j => by
        dsimp [Bset]; split_ifs with hj
        · exact (lebesgue1D_Ioo_mem_and_vol (by linarith [(hsel_mem j hj).2.1])).1
        · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
      have hBset_disj : Pairwise fun i j => Disjoint (Bset i) (Bset j) := fun i j hij => by
        dsimp [Bset]; split_ifs with hi hj
        · rw [Set.disjoint_left]; intro x hx1 hx2
          have h1 : TINT_DEF_00022_embed1D x ∈ TINT_DEF_00039_euclidBall (sel i).1 (sel i).2 := by
            have hd : TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D x) (sel i).1 = |x - (sel i).1 0| := by
              unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm
              simp [TINT_DEF_00022_embed1D, Finset.univ_unique, Real.sqrt_sq_eq_abs]
            show TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D x) (sel i).1 < (sel i).2
            rw [hd, abs_lt]
            exact ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
          have h2 : TINT_DEF_00022_embed1D x ∈ TINT_DEF_00039_euclidBall (sel j).1 (sel j).2 := by
            have hd : TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D x) (sel j).1 = |x - (sel j).1 0| := by
              unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm
              simp [TINT_DEF_00022_embed1D, Finset.univ_unique, Real.sqrt_sq_eq_abs]
            show TINT_DEF_00039_euclidDist (TINT_DEF_00022_embed1D x) (sel j).1 < (sel j).2
            rw [hd, abs_lt]
            exact ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
          exact Set.disjoint_left.mp (hJ_disj i hi j hj hij) h1 h2
        · exact Set.disjoint_empty _
        · exact Set.empty_disjoint _
        · exact Set.empty_disjoint _
      have hBset_subU : (⋃ j : ℕ, Bset j) ⊆ U := fun x hx => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
        dsimp [Bset] at hj; split_ifs at hj with hjJ
        · have hρ := (hsel_mem j hjJ).2.1
          exact (hsel_mem j hjJ).2.2.2.1 ⟨by linarith [hj.1], by linarith [hj.2]⟩
        · exact hj.elim
      have hI_eq : ∀ j : ℕ, TINT_DEF_00022_lebesgueOuter1D (Iset j) =
          ofReal (5 * (M + ε)) * TINT_DEF_00022_lebesgueMeasure1D (Bset j) := fun j => by
        dsimp [Iset, Bset]; split_ifs with hj
        · have hρ := (hsel_mem j hj).2.1
          have h1 := (lebesgue1D_Icc_mem_and_vol (u := F ((sel j).1 0) - 5 * (M + ε) * (sel j).2)
            (v := F ((sel j).1 0) + 5 * (M + ε) * (sel j).2) (by nlinarith)).2
          have h2 := (lebesgue1D_Ioo_mem_and_vol (u := (sel j).1 0 - (sel j).2)
            (v := (sel j).1 0 + (sel j).2) (by linarith)).2
          change TINT_DEF_00022_lebesgueMeasure1D _ = _
          rw [h1, h2, ofReal_of_nonneg (by nlinarith), ofReal_of_nonneg (by linarith),
              ofReal_of_nonneg (by linarith)]
          exact ext_finite (by ring)
        · rw [TINT_DEF_00022_lebesgueOuter1D.empty, TINT_DEF_00022_lebesgueMeasure1D.empty, mul_zero]
      have hser_pull : TINT_DEF_00016_extSeries (fun j => ofReal (5 * (M + ε)) * TINT_DEF_00022_lebesgueMeasure1D (Bset j)) ≤
          ofReal (5 * (M + ε)) * TINT_DEF_00016_extSeries (fun j => TINT_DEF_00022_lebesgueMeasure1D (Bset j)) := by
        refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
        have hps : ∀ N : ℕ,
            ∑ j ∈ Finset.range N, ofReal (5 * (M + ε)) * TINT_DEF_00022_lebesgueMeasure1D (Bset j) =
            ofReal (5 * (M + ε)) * ∑ j ∈ Finset.range N, TINT_DEF_00022_lebesgueMeasure1D (Bset j) := fun N => by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
            exact (TINT_DEF_00015_NNExtReal.left_distrib' _ _ _).symm
        change ∑ j ∈ Finset.range (K + 1), ofReal (5 * (M + ε)) * TINT_DEF_00022_lebesgueMeasure1D (Bset j) ≤ _
        rw [hps (K + 1)]
        exact mul_le_mul' le_rfl (TINT_DEF_00016_partialSum_le_extSeries _ K)
      calc TINT_DEF_00022_lebesgueOuter1D (F '' B)
          ≤ TINT_DEF_00022_lebesgueOuter1D (⋃ j : ℕ, Iset j) := TINT_DEF_00022_lebesgueOuter1D.mono hFB_sub'
        _ ≤ TINT_DEF_00016_extSeries (fun j => TINT_DEF_00022_lebesgueOuter1D (Iset j)) :=
            TINT_DEF_00022_lebesgueOuter1D.iUnion_le Iset
        _ = TINT_DEF_00016_extSeries (fun j => ofReal (5 * (M + ε)) * TINT_DEF_00022_lebesgueMeasure1D (Bset j)) := by
            congr 1; funext j; exact hI_eq j
        _ ≤ ofReal (5 * (M + ε)) * TINT_DEF_00016_extSeries (fun j => TINT_DEF_00022_lebesgueMeasure1D (Bset j)) :=
            hser_pull
        _ = ofReal (5 * (M + ε)) * TINT_DEF_00022_lebesgueMeasure1D (⋃ j : ℕ, Bset j) := by
            rw [TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint Bset hBset_m hBset_disj]
        _ ≤ ofReal (5 * (M + ε)) * TINT_DEF_00022_lebesgueMeasure1D U :=
            mul_le_mul' le_rfl ((TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
              (TINT_DEF_00022_lebesgueSigma1D.iUnion_mem Bset hBset_m) hU_m hBset_subU).2.1)
        _ ≤ ofReal (5 * (M + ε)) * ofReal (bval + ε) :=
            mul_le_mul' le_rfl (le_of_lt hU_lt)
        _ = ofReal (5 * (M + ε) * (bval + ε)) := by
          rw [ofReal_of_nonneg (by nlinarith : 0 ≤ 5 * (M + ε)),
              ofReal_of_nonneg (by linarith : 0 ≤ bval + ε),
              ofReal_of_nonneg (by nlinarith : 0 ≤ 5 * (M + ε) * (bval + ε))]
          rfl
    rw [hbval_eq]
    have hmul_eq : ofReal (5 * M) * finite bval hbval_nn = ofReal (5 * M * bval) := by
      rw [ofReal_of_nonneg (by linarith : 0 ≤ 5 * M), ofReal_of_nonneg (by nlinarith : 0 ≤ 5 * M * bval)]; rfl
    rw [hmul_eq]
    cases hv : TINT_DEF_00022_lebesgueOuter1D (F '' B) with
    | posInf =>
      have h1 := hle_eps 1 zero_lt_one
      rw [hv, ofReal_of_nonneg (by nlinarith)] at h1; exact (nomatch h1)
    | finite r hr =>
      rw [ofReal_of_nonneg (by nlinarith : 0 ≤ 5 * M * bval)] at *
      change r ≤ 5 * M * bval
      by_contra hgt; push Not at hgt
      let η := (r - 5 * M * bval) / (10 * (M + bval + 1))
      have hη_pos : 0 < η := by positivity
      have hη_le1 : η ≤ 1 := by
        dsimp [η]; rw [div_le_one (by positivity)]
        have h1 := hle_eps 1 zero_lt_one
        rw [hv, ofReal_of_nonneg (by nlinarith)] at h1
        change r ≤ 5 * (M + 1) * (bval + 1) at h1
        nlinarith
      have hbd := hle_eps η hη_pos
      rw [hv, ofReal_of_nonneg (by nlinarith)] at hbd
      change r ≤ 5 * (M + η) * (bval + η) at hbd
      have hcalc : 5 * (M + η) * (bval + η) ≤ 5 * M * bval + 5 * η * (M + bval + 1) := by nlinarith
      have hval : 5 * η * (M + bval + 1) = (r - 5 * M * bval) / 2 := by
        dsimp [η]; have hd : (0 : ℝ) < M + bval + 1 := by linarith
        field_simp [hd.ne']; ring
      linarith
  refine ⟨hpart1, fun hbv E hEm hEsub hEderiv => ?_⟩
  have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hbv
  classical
  have hfp_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => if x ∈ Set.Icc a b ∧ ∃ L, HasDerivAt F L x then deriv F x else 0) := by
    have hEq : (fun x => if x ∈ Set.Icc a b ∧ ∃ L, HasDerivAt F L x then deriv F x else 0) =
        fun x => if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } then deriv F x else 0 :=
      funext fun x => by
        by_cases hxI : x ∈ Set.Icc a b
        · by_cases hd : ∃ L, HasDerivAt F L x
          · simp only [hxI, hd, and_self, ↓reduceIte, Set.mem_sdiff, Set.mem_setOf_eq, not_and, not_not, implies_true]
          · simp only [hxI, hd, and_false, ↓reduceIte, Set.mem_sdiff, Set.mem_setOf_eq, not_true_eq_false, not_false_eq_true, and_true]
        · simp only [hxI, false_and, ↓reduceIte, Set.mem_sdiff]
    rw [hEq]; exact h54.2.2.1
  have habs_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x) := by
    have heq : (fun x => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x) =
        fun x => extAbs (.finite (if x ∈ Set.Icc a b ∧ ∃ L, HasDerivAt F L x then deriv F x else 0)) *
          TINT_DEF_00024_nnIndicator E x := funext fun x => by
      by_cases hxE : x ∈ E
      · have hxI : x ∈ Set.Icc a b := ⟨le_of_lt (hEsub hxE).1, le_of_lt (hEsub hxE).2⟩
        have hxd := hEderiv x hxE
        simp only [TINT_DEF_00024_nnIndicator, if_pos hxE, mul_one, hxI, hxd, and_self, ↓reduceIte]
        exact (ofReal_of_nonneg (abs_nonneg _)).symm ▸ rfl
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hxE, mul_zero]
    rw [heq]
    exact nnMeasurable_mul ((TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hfp_m hfp_m).2.2.2.1)
      (nnMeasurable_nnIndicator_ac hEm)
  have hE_fin : TINT_DEF_00022_lebesgueMeasure1D E < posInf :=
    lt_of_le_of_lt ((TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hEm
      (lebesgue1D_Ioo_mem_and_vol (le_of_lt hab)).1 hEsub).2.1)
      (by rw [(lebesgue1D_Ioo_mem_and_vol (le_of_lt hab)).2,
              ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt hab))]; trivial)
  obtain ⟨eM, heM_nn, heM_eq⟩ := (lt_posInf_iff_exists_finite _).mp hE_fin
  have hI_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => ofReal |deriv F x|) < posInf := by
    have hbd : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => ofReal |deriv F x|) ≤
        ofReal (TINT_DEF_00011_totalVar a b F) := by
      refine le_trans ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => ?_) h54.2.2.2.1
      by_cases hxE : x ∈ E
      · have hxI : x ∈ Set.Icc a b := ⟨le_of_lt (hEsub hxE).1, le_of_lt (hEsub hxE).2⟩
        have hxd := hEderiv x hxE
        simp only [TINT_DEF_00024_nnIndicator, if_pos hxE, mul_one]
        have : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := ⟨hxI, fun h => h.2 hxd⟩
        rw [if_pos hxI, mul_one, if_pos this]
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hxE, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _
    exact lt_of_le_of_lt hbd (by
      rw [ofReal_of_nonneg (le_trans (partitionVar_nonneg F (TINT_LEM_00003_equidistant hab 1 Nat.one_pos))
        (partitionVar_le_totalVar hbv _))]; trivial)
  obtain ⟨Iv, hIv_nn, hIv_eq⟩ := (lt_posInf_iff_exists_finite _).mp hI_fin
  have hle_theta : ∀ θ : ℝ, 0 < θ →
      TINT_DEF_00022_lebesgueOuter1D (F '' E) ≤ ofReal (5 * Iv + 5 * θ * eM) := fun θ hθ => by
    let Em : ℕ → Set ℝ := fun m =>
      { x ∈ E | (m : ℝ) * θ ≤ |deriv F x| ∧ |deriv F x| < ((m + 1 : ℕ) : ℝ) * θ }
    have hEm_m : ∀ m : ℕ, Em m ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun m => by
      have heq : Em m =
          ({ x : ℝ | TINT_DEF_00015_ExtReal.finite ((m : ℝ) * θ) ≤
              (ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x).toExtReal } ∩
           ({ x : ℝ | TINT_DEF_00015_ExtReal.finite (((m + 1 : ℕ) : ℝ) * θ) ≤
              (ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x).toExtReal }ᶜ)) ∩ E := by
        ext x; simp only [Em, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff]
        by_cases hxE : x ∈ E
        · simp only [hxE, and_true, true_and, TINT_DEF_00024_nnIndicator]
          rw [ofReal_of_nonneg (abs_nonneg _)]
          have h1_iff : TINT_DEF_00015_ExtReal.finite ((m : ℝ) * θ) ≤
              (finite |deriv F x| (abs_nonneg _) * (if True then (1 : TINT_DEF_00015_NNExtReal) else 0)).toExtReal ↔
              (m : ℝ) * θ ≤ |deriv F x| := by simp only [↓reduceIte, mul_one]; rfl
          have h2_iff : TINT_DEF_00015_ExtReal.finite (((m + 1 : ℕ) : ℝ) * θ) ≤
              (finite |deriv F x| (abs_nonneg _) * (if True then (1 : TINT_DEF_00015_NNExtReal) else 0)).toExtReal ↔
              ((m + 1 : ℕ) : ℝ) * θ ≤ |deriv F x| := by simp only [↓reduceIte, mul_one]; rfl
          rw [h1_iff, h2_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, not_le_of_gt h2⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_of_not_ge h2⟩⟩
        · simp [hxE]
      have hge_m : ∀ c : ℝ,
          { x : ℝ | TINT_DEF_00015_ExtReal.finite c ≤
              (ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x).toExtReal } ∈
            TINT_DEF_00022_lebesgueSigma1D.sets := fun c => by
        have hEqc : { x : ℝ | TINT_DEF_00015_ExtReal.finite c ≤
              (ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x).toExtReal } =
            ⋂ k : ℕ, { x : ℝ | TINT_DEF_00015_ExtReal.finite (c - 1 / ((k + 1 : ℕ) : ℝ)) <
              (ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x).toExtReal } := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter]
          cases (ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x).toExtReal with
          | posInf => exact Iff.intro (fun _ _ => trivial) (fun _ => trivial)
          | negInf => exact Iff.intro (fun h => nomatch h) (fun h => nomatch h 0)
          | finite v =>
            change c ≤ v ↔ ∀ k : ℕ, c - 1 / ((k + 1 : ℕ) : ℝ) < v
            constructor
            · intro h k; linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity]
            · intro h; by_contra hlt; push Not at hlt
              obtain ⟨k, hk⟩ := exists_nat_gt (1 / (c - v))
              have h1 := h k
              have hp : 0 < c - v := by linarith
              have hk' : 1 / ((k + 1 : ℕ) : ℝ) < c - v := by
                rw [div_lt_iff₀ (by positivity)]
                have hk_lt : (1 : ℝ) / (c - v) < ((k + 1 : ℕ) : ℝ) :=
                  lt_trans hk (show (k : ℝ) < ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self k)
                have := (div_lt_iff₀ hp).mp hk_lt
                linarith
              linarith
        rw [hEqc]
        have heq_u : (⋂ k : ℕ, { x : ℝ | TINT_DEF_00015_ExtReal.finite (c - 1 / ((k + 1 : ℕ) : ℝ)) <
            (ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x).toExtReal }) =
            (⋃ k : ℕ, ({ x : ℝ | TINT_DEF_00015_ExtReal.finite (c - 1 / ((k + 1 : ℕ) : ℝ)) <
              (ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x).toExtReal })ᶜ)ᶜ := by
          ext x; simp
        rw [heq_u]
        exact TINT_DEF_00022_lebesgueSigma1D.compl_mem
          (TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ fun k =>
            TINT_DEF_00022_lebesgueSigma1D.compl_mem (habs_m (c - 1 / ((k + 1 : ℕ) : ℝ))))
      rw [heq]
      exact TINT_DEF_00022_lebesgueSigma1D.inter_mem
        (TINT_DEF_00022_lebesgueSigma1D.inter_mem (hge_m _) (TINT_DEF_00022_lebesgueSigma1D.compl_mem (hge_m _))) hEm
    have hEm_disj : Pairwise fun m₁ m₂ => Disjoint (Em m₁) (Em m₂) := fun m₁ m₂ hne => by
      dsimp only
      rw [Set.disjoint_left]; intro x hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((m₁ + 1 : ℕ) : ℝ) * θ ≤ (m₂ : ℝ) * θ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (le_of_lt hθ)
        linarith [hx1.2.2, hx2.2.1]
      · have hle : ((m₂ + 1 : ℕ) : ℝ) * θ ≤ (m₁ : ℝ) * θ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (le_of_lt hθ)
        linarith [hx1.2.1, hx2.2.2]
    have hEm_cov : E = ⋃ m : ℕ, Em m := by
      ext x; constructor
      · intro hxE
        let m := Nat.floor (|deriv F x| / θ)
        refine Set.mem_iUnion.mpr ⟨m, hxE, ?_, ?_⟩
        · have := Nat.floor_le (div_nonneg (abs_nonneg (deriv F x)) (le_of_lt hθ))
          rwa [le_div_iff₀ hθ] at this
        · have := Nat.lt_floor_add_one (|deriv F x| / θ)
          rw [div_lt_iff₀ hθ] at this; push_cast; exact this
      · intro hx; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; exact hm.1
    have hterm : ∀ m : ℕ,
        TINT_DEF_00022_lebesgueOuter1D (F '' Em m) ≤
          ofReal 5 * (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Em m)
            (fun x => ofReal |deriv F x|) + ofReal θ * TINT_DEF_00022_lebesgueMeasure1D (Em m)) := fun m => by
      have h1 := hpart1 (Em m) (((m + 1 : ℕ) : ℝ) * θ) (fun x hx => hEsub hx.1) (by positivity)
        (fun x hx => by
          obtain ⟨L, hL⟩ := hEderiv x hx.1
          exact ⟨L, hL, by rw [← hL.deriv]; exact le_of_lt hx.2.2⟩)
      have hstep : ofReal (((m + 1 : ℕ) : ℝ) * θ) * TINT_DEF_00022_lebesgueMeasure1D (Em m) ≤
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Em m)
            (fun x => ofReal |deriv F x|) + ofReal θ * TINT_DEF_00022_lebesgueMeasure1D (Em m) := by
        have hsplit_c : ofReal (((m + 1 : ℕ) : ℝ) * θ) = ofReal ((m : ℝ) * θ) + ofReal θ := by
          rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity),
              ofReal_of_nonneg (le_of_lt hθ)]
          exact ext_finite (by push_cast; ring)
        rw [hsplit_c, TINT_DEF_00015_NNExtReal.right_distrib']
        refine add_le_add' ?_ le_rfl
        have hterm_mono : ofReal ((m : ℝ) * θ) * TINT_DEF_00022_lebesgueMeasure1D (Em m) ≤
            TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Em m) (fun x => ofReal |deriv F x|) := by
          calc ofReal ((m : ℝ) * θ) * TINT_DEF_00022_lebesgueMeasure1D (Em m)
              = ofReal ((m : ℝ) * θ) * TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00024_nnIndicator (Em m)) := by
                  congr 1; exact (nnIntegral_nnIndicator_ac TINT_DEF_00022_lebesgueMeasure1D (hEm_m m)).symm
            _ = TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => ofReal ((m : ℝ) * θ) * TINT_DEF_00024_nnIndicator (Em m) x) :=
                  ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
                    (TINT_DEF_00024_nnIndicator (Em m)) (TINT_DEF_00024_nnIndicator (Em m))).2.2.1 ((m : ℝ) * θ) (by positivity)).symm
            _ ≤ TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Em m) (fun x => ofReal |deriv F x|) :=
                  (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
                    by_cases hx : x ∈ Em m
                    · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
                      rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (abs_nonneg _)]
                      exact hx.2.1
                    · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
                      exact TINT_DEF_00015_NNExtReal.zero_le _
        exact hterm_mono
      calc TINT_DEF_00022_lebesgueOuter1D (F '' Em m)
          ≤ ofReal (5 * (((m + 1 : ℕ) : ℝ) * θ)) * TINT_DEF_00022_lebesgueMeasure1D (Em m) := h1
        _ = ofReal 5 * (ofReal (((m + 1 : ℕ) : ℝ) * θ) * TINT_DEF_00022_lebesgueMeasure1D (Em m)) := by
            have hmul : ofReal (5 * (((m + 1 : ℕ) : ℝ) * θ)) = ofReal 5 * ofReal (((m + 1 : ℕ) : ℝ) * θ) := by
              rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by norm_num),
                  ofReal_of_nonneg (by positivity)]; rfl
            rw [hmul, TINT_DEF_00015_NNExtReal.mul_assoc']
        _ ≤ ofReal 5 * (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Em m)
              (fun x => ofReal |deriv F x|) + ofReal θ * TINT_DEF_00022_lebesgueMeasure1D (Em m)) :=
            mul_le_mul' le_rfl hstep
    have hser_int : TINT_DEF_00016_extSeries (fun m =>
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Em m) (fun x => ofReal |deriv F x|)) =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => ofReal |deriv F x|) := by
      have hm_part : ∀ m : ℕ, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
          (fun x => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Em m) x) := fun m => by
        have : (fun x => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Em m) x) =
            fun x => (ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x) * TINT_DEF_00024_nnIndicator (Em m) x :=
          funext fun x => by
            by_cases hx : x ∈ Em m
            · simp [TINT_DEF_00024_nnIndicator, hx, hx.1]
            · simp [TINT_DEF_00024_nnIndicator, hx]
        rw [this]
        exact nnMeasurable_mul habs_m (nnMeasurable_nnIndicator_ac (hEm_m m))
      have hbep := TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D
        (fun m x => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Em m) x) hm_part
      have hpt : (fun x => TINT_DEF_00016_extSeries (fun m => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Em m) x)) =
          fun x => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator E x := funext fun x => by
        by_cases hxE : x ∈ E
        · rw [hEm_cov] at hxE
          obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hxE
          have hzero : ∀ m : ℕ, m ≠ m₀ → ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Em m) x = 0 :=
            fun m hne => by
              have : x ∉ Em m := Set.disjoint_left.mp (hEm_disj hne.symm) hm₀
              simp [TINT_DEF_00024_nnIndicator, this]
          have heq_ser : TINT_DEF_00016_extSeries (fun m => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Em m) x) =
              ofReal |deriv F x| := by
            refine le_antisymm ?_ ?_
            · refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
              unfold TINT_DEF_00016_partialSum
              by_cases hK : m₀ ∈ Finset.range (K + 1)
              · rw [Finset.sum_eq_single m₀ (fun m _ hne => hzero m hne) (fun hn => (hn hK).elim)]
                simp [TINT_DEF_00024_nnIndicator, hm₀]
              · rw [Finset.sum_eq_zero fun m hm => hzero m (fun h => hK (h ▸ hm))]
                exact TINT_DEF_00015_NNExtReal.zero_le _
            · have hle := TINT_DEF_00016_partialSum_le_extSeries (fun m => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Em m) x) m₀
              have heq_ps : TINT_DEF_00016_partialSum (fun m => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Em m) x) m₀ =
                  ofReal |deriv F x| := by
                unfold TINT_DEF_00016_partialSum
                rw [Finset.sum_eq_single m₀ (fun m _ hne => hzero m hne)
                  (fun hn => (hn (Finset.mem_range.mpr (Nat.lt_succ_self m₀))).elim)]
                simp [TINT_DEF_00024_nnIndicator, hm₀]
              rwa [heq_ps] at hle
          rw [heq_ser, hEm_cov]; simp [TINT_DEF_00024_nnIndicator, Set.mem_iUnion.mpr ⟨m₀, hm₀⟩]
        · have hz : ∀ m : ℕ, ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Em m) x = 0 := fun m => by
            have hnot : x ∉ Em m := fun h => hxE h.1
            simp [TINT_DEF_00024_nnIndicator, hnot]
          simp only [TINT_DEF_00024_nnIndicator, if_neg hxE, mul_zero]
          refine le_antisymm (nnSup_le ?_) (TINT_DEF_00015_NNExtReal.zero_le _)
          rintro _ ⟨K, rfl⟩
          have heq_z : TINT_DEF_00016_partialSum (fun m => ofReal |deriv F x| * TINT_DEF_00024_nnIndicator (Em m) x) K = 0 := by
            unfold TINT_DEF_00016_partialSum
            exact Finset.sum_eq_zero fun m _ => hz m
          exact le_of_eq heq_z
      rw [hpt] at hbep; exact hbep.2.symm
    have hser_le : ∀ (u v : ℕ → TINT_DEF_00015_NNExtReal),
        TINT_DEF_00016_extSeries (fun m => ofReal 5 * (u m + ofReal θ * v m)) ≤
          ofReal 5 * (TINT_DEF_00016_extSeries u + ofReal θ * TINT_DEF_00016_extSeries v) := fun u v => by
      refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
      have hps : ∀ N : ℕ,
          ∑ m ∈ Finset.range N, ofReal 5 * (u m + ofReal θ * v m) =
          ofReal 5 * ((∑ m ∈ Finset.range N, u m) + ofReal θ * (∑ m ∈ Finset.range N, v m)) := fun N => by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
          simp only [TINT_DEF_00015_NNExtReal.left_distrib',
            add_assoc, add_left_comm, add_comm]
      change ∑ m ∈ Finset.range (K + 1), ofReal 5 * (u m + ofReal θ * v m) ≤ _
      rw [hps (K + 1)]
      exact mul_le_mul' le_rfl (add_le_add' (TINT_DEF_00016_partialSum_le_extSeries u K)
        (mul_le_mul' le_rfl (TINT_DEF_00016_partialSum_le_extSeries v K)))
    calc TINT_DEF_00022_lebesgueOuter1D (F '' E)
        = TINT_DEF_00022_lebesgueOuter1D (⋃ m : ℕ, F '' Em m) := by rw [← Set.image_iUnion, ← hEm_cov]
      _ ≤ TINT_DEF_00016_extSeries (fun m => TINT_DEF_00022_lebesgueOuter1D (F '' Em m)) :=
          TINT_DEF_00022_lebesgueOuter1D.iUnion_le _
      _ ≤ TINT_DEF_00016_extSeries (fun m => ofReal 5 * (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Em m)
            (fun x => ofReal |deriv F x|) + ofReal θ * TINT_DEF_00022_lebesgueMeasure1D (Em m))) :=
          nnSup_le fun _ ⟨K, hK⟩ => hK ▸ le_trans
            (TINT_DEF_00015_NNExtReal.sum_le_sum (Finset.range (K + 1)) fun m _ => hterm m)
            (TINT_DEF_00016_partialSum_le_extSeries _ K)
      _ ≤ ofReal 5 * (TINT_DEF_00016_extSeries (fun m => TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Em m)
            (fun x => ofReal |deriv F x|)) +
            ofReal θ * TINT_DEF_00016_extSeries (fun m => TINT_DEF_00022_lebesgueMeasure1D (Em m))) :=
          hser_le _ _
      _ = ofReal 5 * (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => ofReal |deriv F x|) +
            ofReal θ * TINT_DEF_00022_lebesgueMeasure1D E) := by
          rw [hser_int, ← TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint Em hEm_m hEm_disj, ← hEm_cov]
      _ = ofReal (5 * Iv + 5 * θ * eM) := by
          rw [hIv_eq, heM_eq, ofReal_of_nonneg (le_of_lt hθ), ofReal_of_nonneg (by norm_num),
              ofReal_of_nonneg (by nlinarith)]
          exact ext_finite (by ring)
  rw [hIv_eq, ofReal_of_nonneg (by norm_num)]
  cases hv : TINT_DEF_00022_lebesgueOuter1D (F '' E) with
  | posInf =>
    have h1 := hle_theta 1 zero_lt_one
    rw [hv, ofReal_of_nonneg (by nlinarith)] at h1; exact (nomatch h1)
  | finite r hr =>
    change r ≤ 5 * Iv
    by_contra hgt; push Not at hgt
    let θ := (r - 5 * Iv) / (10 * (eM + 1))
    have hθ_pos : 0 < θ := by positivity
    have hbd := hle_theta θ hθ_pos
    rw [hv, ofReal_of_nonneg (by nlinarith [hθ_pos])] at hbd
    change r ≤ 5 * Iv + 5 * θ * eM at hbd
    have : 5 * θ * eM ≤ (r - 5 * Iv) / 2 := by
      dsimp [θ]; have hd : (0 : ℝ) < eM + 1 := by linarith
      rw [show 5 * ((r - 5 * Iv) / (10 * (eM + 1))) * eM = (r - 5 * Iv) / 2 * (eM / (eM + 1)) by
        field_simp [hd.ne']; ring]
      exact mul_le_of_le_one_right (by linarith) ((div_le_one hd).mpr (by linarith))
    linarith

/-! ## `TINT-THM-00055` — Teorema de Banach–Zarecki (1925) -/

open scoped Classical in
/-- `TINT-THM-00055`: Una función `F : [a, b] → ℝ` pertenece a `AC([a, b])` si y sólo si es
simultáneamente continua en `[a, b]`, de variación acotada en `[a, b]` y satisface la propiedad
`(N)` de Lusin en `[a, b]`. -/
theorem TINT_THM_00055_banach_zarecki {a b : ℝ} (hab : a < b) (F : ℝ → ℝ) :
    TINT_DEF_00045_IsACOnIcc a b F ↔
      ContinuousOn F (Set.Icc a b) ∧
      TINT_DEF_00011_IsBV hab F ∧
      TINT_DEF_00045_HasLusinN a b F := by
  constructor
  · intro hAC
    have h1 := (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab F).2 hAC
    refine ⟨h1.2.1, h1.2.2, fun E hEsub hE0 => ?_⟩
    let E₀ : Set ℝ := E ∩ Set.Ioo a b
    have hE_split : E ⊆ E₀ ∪ {a, b} := fun x hx => by
      have hxI := hEsub hx
      by_cases hxa : x = a
      · exact Or.inr (Or.inl hxa)
      · by_cases hxb : x = b
        · exact Or.inr (Or.inr hxb)
        · exact Or.inl ⟨hx, lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩
    have hFab0 : TINT_DEF_00022_lebesgueOuter1D (F '' {a, b}) = 0 := by
      have himg : F '' {a, b} = {F a} ∪ {F b} := by
        ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
        constructor
        · rintro ⟨x, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨a, Or.inl rfl, rfl⟩
          · exact ⟨b, Or.inr rfl, rfl⟩
      rw [himg]
      exact le_antisymm (le_trans (lebesgue1D_union_le _ _)
        (by rw [show TINT_DEF_00022_lebesgueOuter1D {F a} = TINT_DEF_00022_lebesgueMeasure1D {F a} from rfl,
                show TINT_DEF_00022_lebesgueOuter1D {F b} = TINT_DEF_00022_lebesgueMeasure1D {F b} from rfl,
                (lebesgue1D_singleton _).2, (lebesgue1D_singleton _).2, add_zero]))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    have hE₀_0 : TINT_DEF_00022_lebesgueOuter1D E₀ = 0 :=
      le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_left) (le_of_eq hE0))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    have hFE₀_0 : TINT_DEF_00022_lebesgueOuter1D (F '' E₀) = 0 := by
      have hle_eps : ∀ ε : ℝ, 0 < ε → TINT_DEF_00022_lebesgueOuter1D (F '' E₀) ≤ ofReal ε := fun ε hε => by
        obtain ⟨δ, hδ, hδc⟩ := hAC (ε / 2) (by linarith)
        obtain ⟨U₀, hU₀_open, hE₀U, hU₀_lt⟩ := lebesgue1D_open_cover_of_finite hδ
          (by rw [hE₀_0]; trivial)
        let U : Set ℝ := Set.Ioo a b ∩ U₀
        have hU_open : IsOpen U := isOpen_Ioo.inter hU₀_open
        have hU_m : U ∈ TINT_DEF_00022_lebesgueSigma1D.sets := lebesgue1D_open_mem hU_open
        have hU_lt : TINT_DEF_00022_lebesgueMeasure1D U < ofReal δ := by
          refine lt_of_le_of_lt (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right) ?_
          change TINT_DEF_00022_lebesgueOuter1D U₀ < ofReal δ
          rw [hE₀_0, zero_add] at hU₀_lt
          exact hU₀_lt
        -- Componentes conexas abiertas de `U` indexadas canónicamente por `ℚ`
        let compL : ℚ → ℝ := fun q => sInf { t : ℝ | Set.Ioo t (q : ℝ) ⊆ U }
        let compR : ℚ → ℝ := fun q => sSup { t : ℝ | Set.Ioo (q : ℝ) t ⊆ U }
        let isGoodQ : ℚ → Prop := fun q => (q : ℝ) ∈ U
        let compI : ℚ → Set ℝ := fun q => if isGoodQ q then Set.Ioo (compL q) (compR q) else ∅
        have hcomp_props : ∀ q : ℚ, isGoodQ q →
            a ≤ compL q ∧ compL q < (q : ℝ) ∧ (q : ℝ) < compR q ∧ compR q ≤ b ∧
            Set.Ioo (compL q) (compR q) ⊆ U ∧
            compL q ∉ U ∧ compR q ∉ U := fun q hq => by
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open (q : ℝ) hq
          have hIoo_r : Set.Ioo ((q : ℝ) - r) ((q : ℝ) + r) ⊆ U := fun t ht =>
            hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          have hL_bdd : BddBelow { t : ℝ | Set.Ioo t (q : ℝ) ⊆ U } :=
            ⟨a, fun t ht => by
              by_contra hta; push Not at hta
              have hqa : a < (q : ℝ) := hq.1.1
              have : a ∈ Set.Ioo t (q : ℝ) := ⟨hta, hqa⟩
              exact (lt_irrefl a) (ht this).1.1⟩
          have hR_bdd : BddAbove { t : ℝ | Set.Ioo (q : ℝ) t ⊆ U } :=
            ⟨b, fun t ht => by
              by_contra hbt; push Not at hbt
              let s := (max b (q : ℝ) + t) / 2
              have hqb : (q : ℝ) < b := hq.1.2
              have hs_mem : s ∈ Set.Ioo (q : ℝ) t := ⟨by
                dsimp [s]; linarith [le_max_right b (q : ℝ), max_eq_left (le_of_lt hqb)],
                by dsimp [s]; linarith [le_max_left b (q : ℝ), max_eq_left (le_of_lt hqb)]⟩
              have : s < b := (ht hs_mem).1.2
              dsimp [s] at this; linarith [le_max_left b (q : ℝ), max_eq_left (le_of_lt hqb)]⟩
          have hL_ne : { t : ℝ | Set.Ioo t (q : ℝ) ⊆ U }.Nonempty :=
            ⟨(q : ℝ) - r, fun t ht => hIoo_r ⟨ht.1, by linarith [ht.2]⟩⟩
          have hR_ne : { t : ℝ | Set.Ioo (q : ℝ) t ⊆ U }.Nonempty :=
            ⟨(q : ℝ) + r, fun t ht => hIoo_r ⟨by linarith [ht.1], ht.2⟩⟩
          have hL_lt : compL q < (q : ℝ) :=
            lt_of_le_of_lt (csInf_le hL_bdd (show Set.Ioo ((q : ℝ) - r) (q : ℝ) ⊆ U from
              fun t ht => hIoo_r ⟨ht.1, by linarith [ht.2]⟩)) (by linarith)
          have hR_gt : (q : ℝ) < compR q :=
            lt_of_lt_of_le (by linarith : (q : ℝ) < (q : ℝ) + r)
              (le_csSup hR_bdd (show Set.Ioo (q : ℝ) ((q : ℝ) + r) ⊆ U from
                fun t ht => hIoo_r ⟨by linarith [ht.1], ht.2⟩))
          have hL_ge : a ≤ compL q := le_csInf hL_ne fun t ht => by
            by_contra hta; push Not at hta
            have hqa : a < (q : ℝ) := hq.1.1
            have : a ∈ Set.Ioo t (q : ℝ) := ⟨hta, hqa⟩
            exact (lt_irrefl a) (ht this).1.1
          have hR_le : compR q ≤ b := csSup_le hR_ne fun t ht => by
            by_contra hbt; push Not at hbt
            have hqb : (q : ℝ) < b := hq.1.2
            have : b ∈ Set.Ioo (q : ℝ) t := ⟨hqb, hbt⟩
            exact (lt_irrefl b) (ht this).1.2
          have hsub : Set.Ioo (compL q) (compR q) ⊆ U := fun t ht => by
            rcases lt_trichotomy t (q : ℝ) with h1 | rfl | h2
            · obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hL_ne ht.1
              exact hs ⟨hst, h1⟩
            · exact hq
            · obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hR_ne ht.2
              exact hs ⟨h2, hts⟩
          have hL_not : compL q ∉ U := fun hmem => by
            obtain ⟨δ', hδ', hb'⟩ := Metric.isOpen_iff.mp hU_open (compL q) hmem
            have hsm : Set.Ioo (compL q - δ') (q : ℝ) ⊆ U := fun t ht => by
              rcases le_or_gt t (compL q) with hle | hgt
              · exact hb' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith⟩)
              · exact hsub ⟨hgt, lt_trans ht.2 hR_gt⟩
            linarith [csInf_le hL_bdd hsm]
          have hR_not : compR q ∉ U := fun hmem => by
            obtain ⟨δ', hδ', hb'⟩ := Metric.isOpen_iff.mp hU_open (compR q) hmem
            have hsm : Set.Ioo (q : ℝ) (compR q + δ') ⊆ U := fun t ht => by
              rcases lt_or_ge t (compR q) with hlt | hge
              · exact hsub ⟨lt_trans hL_lt ht.1, hlt⟩
              · exact hb' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [ht.2]⟩)
            linarith [le_csSup hR_bdd hsm]
          exact ⟨hL_ge, hL_lt, hR_gt, hR_le, hsub, hL_not, hR_not⟩
        -- Representantes canónicos por el índice mínimo en una enumeración de `ℚ`
        let eQ : ℕ → ℚ := fun k => (Encodable.decode (α := ℚ) k).getD 0
        have heQ_surj : Function.Surjective eQ := fun q =>
          ⟨Encodable.encode q, by simp [eQ, Encodable.encodek]⟩
        let isRep : ℕ → Prop := fun k =>
          isGoodQ (eQ k) ∧ ∀ j < k, compI (eQ j) ≠ compI (eQ k)
        have hcomp_disj : ∀ k₁ k₂ : ℕ, isRep k₁ → isRep k₂ → k₁ ≠ k₂ →
            Disjoint (compI (eQ k₁)) (compI (eQ k₂)) := fun k₁ k₂ hr₁ hr₂ hne => by
          rw [Set.disjoint_left]; intro x hx1 hx2
          dsimp [compI] at hx1 hx2
          rw [if_pos hr₁.1] at hx1; rw [if_pos hr₂.1] at hx2
          obtain ⟨hL1_ge, hL1_lt, hR1_gt, hR1_le, hsub1, hL1_not, hR1_not⟩ := hcomp_props (eQ k₁) hr₁.1
          obtain ⟨hL2_ge, hL2_lt, hR2_gt, hR2_le, hsub2, hL2_not, hR2_not⟩ := hcomp_props (eQ k₂) hr₂.1
          have hL_eq : compL (eQ k₁) = compL (eQ k₂) := by
            rcases lt_trichotomy (compL (eQ k₁)) (compL (eQ k₂)) with h | h | h
            · exact (hL2_not (hsub1 ⟨h, lt_trans hx2.1 hx1.2⟩)).elim
            · exact h
            · exact (hL1_not (hsub2 ⟨h, lt_trans hx1.1 hx2.2⟩)).elim
          have hR_eq : compR (eQ k₁) = compR (eQ k₂) := by
            rcases lt_trichotomy (compR (eQ k₁)) (compR (eQ k₂)) with h | h | h
            · exact (hR1_not (hsub2 ⟨lt_trans hx2.1 hx1.2, h⟩)).elim
            · exact h
            · exact (hR2_not (hsub1 ⟨lt_trans hx1.1 hx2.2, h⟩)).elim
          have hIeq : compI (eQ k₁) = compI (eQ k₂) := by
            dsimp [compI]; rw [if_pos hr₁.1, if_pos hr₂.1, hL_eq, hR_eq]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hr₂.2 k₁ hlt hIeq
          · exact hr₁.2 k₂ hgt hIeq.symm
        have hU_cov : U ⊆ ⋃ k ∈ { k : ℕ | isRep k }, compI (eQ k) := fun x hxU => by
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - r < x + r by linarith)
          have hqU : isGoodQ q := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
          have hx_in : x ∈ compI q := by
            dsimp [compI]; rw [if_pos hqU]
            have hp := hcomp_props q hqU
            constructor
            · rcases lt_or_ge (compL q) x with h | h
              · exact h
              · exfalso
                have hIsub : Set.Ioo (x - r) (q : ℝ) ⊆ U := fun t ht => by
                  rcases lt_or_ge t (x + r) with h1 | h1
                  · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith⟩)
                  · exact hp.2.2.2.2.1 ⟨by linarith [ht.1], lt_trans ht.2 hp.2.2.1⟩
                have hL_bdd : BddBelow { t : ℝ | Set.Ioo t (q : ℝ) ⊆ U } :=
                  ⟨a, fun t ht => by
                    by_contra hta; push Not at hta
                    have : a ∈ Set.Ioo t (q : ℝ) := ⟨hta, hp.1.trans_lt hp.2.1⟩
                    exact (lt_irrefl a) (ht this).1.1⟩
                linarith [csInf_le hL_bdd hIsub]
            · rcases lt_or_ge x (compR q) with h | h
              · exact h
              · exfalso
                have hIsub : Set.Ioo (q : ℝ) (x + r) ⊆ U := fun t ht => by
                  rcases le_or_gt t (x - r) with h1 | h1
                  · exact hp.2.2.2.2.1 ⟨lt_trans hp.2.1 ht.1, by linarith⟩
                  · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [ht.2]⟩)
                have hR_bdd : BddAbove { t : ℝ | Set.Ioo (q : ℝ) t ⊆ U } :=
                  ⟨b, fun t ht => by
                    by_contra hbt; push Not at hbt
                    have : b ∈ Set.Ioo (q : ℝ) t := ⟨hp.2.2.1.trans_le hp.2.2.2.1, hbt⟩
                    exact (lt_irrefl b) (ht this).1.2⟩
                linarith [le_csSup hR_bdd hIsub]
          classical
          have hex : ∃ k : ℕ, compI (eQ k) = compI q ∧ isGoodQ (eQ k) := by
            obtain ⟨k, hk⟩ := heQ_surj q; exact ⟨k, by rw [hk], by rw [hk]; exact hqU⟩
          let k₀ := Nat.find hex
          have hk₀ := Nat.find_spec hex
          have hrep : isRep k₀ := ⟨hk₀.2, fun j hj heq => Nat.find_min hex hj ⟨heq.trans hk₀.1, by
            by_contra hn; have heq_e : compI (eQ j) = ∅ := by dsimp [compI]; rw [if_neg hn]
            have hq_e : compI q = ∅ := by rw [← hk₀.1, ← heq, heq_e]
            have : x ∈ (∅ : Set ℝ) := by rw [← hq_e]; exact hx_in
            exact this⟩⟩
          exact Set.mem_iUnion₂.mpr ⟨k₀, hrep, by rw [hk₀.1]; exact hx_in⟩
        -- Envolvente `J_k = [min F, max F]` sobre cada componente `compI (eQ k)`
        let Jimg : ℕ → Set ℝ := fun k =>
          if isRep k then
            Set.Icc (sInf (F '' Set.Icc (compL (eQ k)) (compR (eQ k))))
                    (sSup (F '' Set.Icc (compL (eQ k)) (compR (eQ k))))
          else ∅
        have hJ_cov : F '' E₀ ⊆ ⋃ k : ℕ, Jimg k := fun y hy => by
          obtain ⟨x, hxE₀, rfl⟩ := hy
          have hxU : x ∈ U := ⟨hxE₀.2, hE₀U hxE₀⟩
          obtain ⟨k, hkr, hxk⟩ := Set.mem_iUnion₂.mp (hU_cov hxU)
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          dsimp [Jimg]; rw [if_pos (show isRep k from hkr)]
          have hp := hcomp_props (eQ k) hkr.1
          have hcomp_I : IsCompact (Set.Icc (compL (eQ k)) (compR (eQ k))) := isCompact_Icc
          have hsub_ab : Set.Icc (compL (eQ k)) (compR (eQ k)) ⊆ Set.Icc a b :=
            fun t ht => ⟨le_trans hp.1 ht.1, le_trans ht.2 hp.2.2.2.1⟩
          have hFc : ContinuousOn F (Set.Icc (compL (eQ k)) (compR (eQ k))) := h1.2.1.mono hsub_ab
          have hIcc_c : IsCompact (F '' Set.Icc (compL (eQ k)) (compR (eQ k))) := hcomp_I.image_of_continuousOn hFc
          have hx_cl : x ∈ Set.Icc (compL (eQ k)) (compR (eQ k)) := by
            dsimp [compI] at hxk; rw [if_pos hkr.1] at hxk
            exact ⟨le_of_lt hxk.1, le_of_lt hxk.2⟩
          exact ⟨csInf_le hIcc_c.bddBelow ⟨x, hx_cl, rfl⟩, le_csSup hIcc_c.bddAbove ⟨x, hx_cl, rfl⟩⟩
        have hfin_bound : ∀ S : Finset ℕ,
            ∑ k ∈ S, TINT_DEF_00022_lebesgueOuter1D (Jimg k) ≤ ofReal (ε / 2) := fun S => by
          classical
          let S' := S.filter isRep
          have hsum_eq : ∑ k ∈ S, TINT_DEF_00022_lebesgueOuter1D (Jimg k) =
              ∑ k ∈ S', TINT_DEF_00022_lebesgueOuter1D (Jimg k) := by
            symm; exact Finset.sum_subset (Finset.filter_subset _ S) fun k hk hnot => by
              have hnr : ¬ isRep k := fun hr => hnot (Finset.mem_filter.mpr ⟨hk, hr⟩)
              dsimp [Jimg]; rw [if_neg hnr, TINT_DEF_00022_lebesgueOuter1D.empty]
          rw [hsum_eq]
          have hpair_pq : ∀ k ∈ S', ∃ p q : ℝ,
              compL (eQ k) ≤ p ∧ p ≤ q ∧ q ≤ compR (eQ k) ∧
              TINT_DEF_00022_lebesgueOuter1D (Jimg k) = ofReal |F q - F p| := fun k hk => by
            have hr := (Finset.mem_filter.mp hk).2
            have hp := hcomp_props (eQ k) hr.1
            have hsub_ab : Set.Icc (compL (eQ k)) (compR (eQ k)) ⊆ Set.Icc a b :=
              fun t ht => ⟨le_trans hp.1 ht.1, le_trans ht.2 hp.2.2.2.1⟩
            have hne : (Set.Icc (compL (eQ k)) (compR (eQ k))).Nonempty :=
              ⟨(eQ k : ℝ), le_of_lt hp.2.1, le_of_lt hp.2.2.1⟩
            obtain ⟨u, hu, humin⟩ := isCompact_Icc.exists_isMinOn hne (h1.2.1.mono hsub_ab)
            obtain ⟨v, hv, hvmax⟩ := isCompact_Icc.exists_isMaxOn hne (h1.2.1.mono hsub_ab)
            have hmin_eq : sInf (F '' Set.Icc (compL (eQ k)) (compR (eQ k))) = F u :=
              le_antisymm (csInf_le (isCompact_Icc.image_of_continuousOn (h1.2.1.mono hsub_ab)).bddBelow ⟨u, hu, rfl⟩)
                (le_csInf ⟨F u, u, hu, rfl⟩ fun _ ⟨t, ht, h⟩ => h ▸ humin ht)
            have hmax_eq : sSup (F '' Set.Icc (compL (eQ k)) (compR (eQ k))) = F v :=
              le_antisymm (csSup_le ⟨F v, v, hv, rfl⟩ fun _ ⟨t, ht, h⟩ => h ▸ hvmax ht)
                (le_csSup (isCompact_Icc.image_of_continuousOn (h1.2.1.mono hsub_ab)).bddAbove ⟨v, hv, rfl⟩)
            refine ⟨min u v, max u v, le_min hu.1 hv.1, min_le_max, max_le hu.2 hv.2, ?_⟩
            dsimp [Jimg]; rw [if_pos hr, hmin_eq, hmax_eq]
            change TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (F u) (F v)) = _
            rw [(lebesgue1D_Icc_mem_and_vol (humin hv)).2]
            congr 1
            rcases le_total u v with huv | hvu
            · rw [min_eq_left huv, max_eq_right huv, abs_of_nonneg (sub_nonneg.mpr (humin hv))]
            · rw [min_eq_right hvu, max_eq_left hvu, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (humin hv))]
          let pq : ℕ → ℝ × ℝ := fun k =>
            if hk : k ∈ S' then ((hpair_pq k hk).choose, (hpair_pq k hk).choose_spec.choose) else (0, 0)
          let Spos := S'.filter fun k => (pq k).1 < (pq k).2
          have hzero_eq : ∑ k ∈ S', TINT_DEF_00022_lebesgueOuter1D (Jimg k) =
              ∑ k ∈ Spos, TINT_DEF_00022_lebesgueOuter1D (Jimg k) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ S') fun k hk hnot => ?_
            have hle := (hpair_pq k hk).choose_spec.choose_spec.2.1
            have hnotlt : ¬ ((pq k).1 < (pq k).2) := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
            have heq_pq : (pq k).1 = (pq k).2 := by
              dsimp [pq] at hnotlt ⊢; rw [dif_pos hk] at hnotlt ⊢
              exact le_antisymm hle (le_of_not_gt hnotlt)
            rw [(hpair_pq k hk).choose_spec.choose_spec.2.2.2]
            have : (hpair_pq k hk).choose = (hpair_pq k hk).choose_spec.choose := by
              dsimp [pq] at heq_pq; rw [dif_pos hk] at heq_pq; exact heq_pq
            rw [← this, sub_self, abs_zero, ofReal_of_nonneg le_rfl]; rfl
          rw [hzero_eq]
          let e := Spos.equivFin
          have hlen_lt : ∑ j : Fin Spos.card, ((pq (e.symm j).val).2 - (pq (e.symm j).val).1) < δ := by
            have hsub_len : ∑ j : Fin Spos.card, ((pq (e.symm j).val).2 - (pq (e.symm j).val).1) =
                ∑ k ∈ Spos, ((pq k).2 - (pq k).1) := by
              rw [← Finset.sum_coe_sort Spos]
              exact Equiv.sum_comp e.symm (fun k : Spos => (pq k.val).2 - (pq k.val).1)
            rw [hsub_len]
            have hle_m : ofReal (∑ k ∈ Spos, ((pq k).2 - (pq k).1)) ≤ TINT_DEF_00022_lebesgueMeasure1D U := by
              have hdisj_S : ∀ i ∈ Spos, ∀ j ∈ Spos, i ≠ j →
                  Disjoint (Set.Ioo (pq i).1 (pq i).2) (Set.Ioo (pq j).1 (pq j).2) := fun i hi j hj hij => by
                have hi' := (Finset.mem_filter.mp hi).1
                have hj' := (Finset.mem_filter.mp hj).1
                have hri := (Finset.mem_filter.mp hi').2
                have hrj := (Finset.mem_filter.mp hj').2
                have hsi := (hpair_pq i hi').choose_spec.choose_spec
                have hsj := (hpair_pq j hj').choose_spec.choose_spec
                refine (hcomp_disj i j hri hrj hij).mono ?_ ?_
                · dsimp [compI]; rw [if_pos hri.1]; intro x hx
                  dsimp [pq] at hx; rw [dif_pos hi'] at hx
                  exact ⟨lt_of_le_of_lt hsi.1 hx.1, lt_of_lt_of_le hx.2 hsi.2.2.1⟩
                · dsimp [compI]; rw [if_pos hrj.1]; intro x hx
                  dsimp [pq] at hx; rw [dif_pos hj'] at hx
                  exact ⟨lt_of_le_of_lt hsj.1 hx.1, lt_of_lt_of_le hx.2 hsj.2.2.1⟩
              have hbi := lebesgue1D_measure_biUnion_finset Spos (fun k => Set.Ioo (pq k).1 (pq k).2)
                (fun k hk => (lebesgue1D_Ioo_mem_and_vol (le_of_lt (Finset.mem_filter.mp hk).2)).1) hdisj_S
              have hsum_nn : ∀ T : Finset ℕ, (∀ k ∈ T, k ∈ Spos) →
                  ∑ k ∈ T, TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (pq k).1 (pq k).2) =
                  ofReal (∑ k ∈ T, ((pq k).2 - (pq k).1)) := fun T hT => by
                induction T using Finset.induction_on with
                | empty => simp; rfl
                | @insert k T hk ih =>
                  have hkS := hT k (Finset.mem_insert_self k T)
                  rw [Finset.sum_insert hk, Finset.sum_insert hk,
                      ih (fun j hj => hT j (Finset.mem_insert_of_mem hj)),
                      (lebesgue1D_Ioo_mem_and_vol (le_of_lt (Finset.mem_filter.mp hkS).2)).2,
                      ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hkS).2)),
                      ofReal_of_nonneg (Finset.sum_nonneg fun j hj => sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp (hT j (Finset.mem_insert_of_mem hj))).2)),
                      ofReal_of_nonneg (add_nonneg (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hkS).2))
                        (Finset.sum_nonneg fun j hj => sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp (hT j (Finset.mem_insert_of_mem hj))).2)))]
                  rfl
              rw [← hsum_nn Spos (fun _ h => h), ← hbi.2]
              refine (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hbi.1 hU_m ?_).2.1
              intro x hx
              obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
              have hk' := (Finset.mem_filter.mp hk).1
              have hrk := (Finset.mem_filter.mp hk').2
              have hsk := (hpair_pq k hk').choose_spec.choose_spec
              dsimp [pq] at hxk; rw [dif_pos hk'] at hxk
              exact (hcomp_props (eQ k) hrk.1).2.2.2.2.1
                ⟨lt_of_le_of_lt hsk.1 hxk.1, lt_of_lt_of_le hxk.2 hsk.2.2.1⟩
            have hlt_nn := lt_of_le_of_lt hle_m hU_lt
            rw [ofReal_of_nonneg (Finset.sum_nonneg fun k hk => sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hk).2)),
                ofReal_of_nonneg (le_of_lt hδ)] at hlt_nn
            exact hlt_nn
          have hsum_F := hδc Spos.card (fun j => (pq (e.symm j).val).1) (fun j => (pq (e.symm j).val).2)
            (fun j => by
              have hk := (e.symm j).prop
              have hk' := (Finset.mem_filter.mp hk).1
              have hrk := (Finset.mem_filter.mp hk').2
              have hp := hcomp_props (eQ (e.symm j).val) hrk.1
              have hsk := (hpair_pq (e.symm j).val hk').choose_spec.choose_spec
              refine ⟨?_, (Finset.mem_filter.mp hk).2, ?_⟩
              · dsimp [pq]; rw [dif_pos hk']; exact le_trans hp.1 hsk.1
              · dsimp [pq]; rw [dif_pos hk']; exact le_trans hsk.2.2.1 hp.2.2.2.1)
            (fun j₁ j₂ hne => by
              have hkne : (e.symm j₁).val ≠ (e.symm j₂).val := fun h => hne (e.symm.injective (Subtype.ext h))
              have h1 := (Finset.mem_filter.mp (e.symm j₁).prop).1
              have h2 := (Finset.mem_filter.mp (e.symm j₂).prop).1
              have hr1 := (Finset.mem_filter.mp h1).2
              have hr2 := (Finset.mem_filter.mp h2).2
              have hs1 := (hpair_pq _ h1).choose_spec.choose_spec
              have hs2 := (hpair_pq _ h2).choose_spec.choose_spec
              refine (hcomp_disj _ _ hr1 hr2 hkne).mono ?_ ?_
              · dsimp [compI]; rw [if_pos hr1.1]; intro x hx; dsimp [pq] at hx; rw [dif_pos h1] at hx
                exact ⟨lt_of_le_of_lt hs1.1 hx.1, lt_of_lt_of_le hx.2 hs1.2.2.1⟩
              · dsimp [compI]; rw [if_pos hr2.1]; intro x hx; dsimp [pq] at hx; rw [dif_pos h2] at hx
                exact ⟨lt_of_le_of_lt hs2.1 hx.1, lt_of_lt_of_le hx.2 hs2.2.2.1⟩)
            hlen_lt
          have hsum_abs : ∑ k ∈ Spos, |F (pq k).2 - F (pq k).1| =
              ∑ j : Fin Spos.card, |F (pq (e.symm j).val).2 - F (pq (e.symm j).val).1| := by
            rw [← Finset.sum_coe_sort Spos]
            exact (Equiv.sum_comp e.symm (fun k : Spos => |F (pq k.val).2 - F (pq k.val).1|)).symm
          have hsum_J_eq : ∑ k ∈ Spos, TINT_DEF_00022_lebesgueOuter1D (Jimg k) =
              ofReal (∑ k ∈ Spos, |F (pq k).2 - F (pq k).1|) := by
            have hconv : ∀ T : Finset ℕ, (∀ k ∈ T, k ∈ S') →
                ∑ k ∈ T, TINT_DEF_00022_lebesgueOuter1D (Jimg k) =
                ofReal (∑ k ∈ T, |F (pq k).2 - F (pq k).1|) := fun T hT => by
              induction T using Finset.induction_on with
              | empty => simp; rfl
              | @insert k T hk ih =>
                have hkS := hT k (Finset.mem_insert_self k T)
                rw [Finset.sum_insert hk, Finset.sum_insert hk,
                    ih (fun j hj => hT j (Finset.mem_insert_of_mem hj)),
                    (hpair_pq k hkS).choose_spec.choose_spec.2.2.2]
                have heqk : |F (pq k).2 - F (pq k).1| = |F (hpair_pq k hkS).choose_spec.choose - F (hpair_pq k hkS).choose| := by
                  dsimp [pq]; rw [dif_pos hkS]
                rw [heqk, ofReal_of_nonneg (abs_nonneg _),
                    ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
                    ofReal_of_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
                rfl
            exact hconv Spos fun k hk => (Finset.mem_filter.mp hk).1
          rw [hsum_J_eq, ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
              ofReal_of_nonneg (by linarith : 0 ≤ ε / 2)]
          rw [← hsum_abs] at hsum_F; exact le_of_lt hsum_F
        have hser_le : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_lebesgueOuter1D (Jimg k)) ≤ ofReal (ε / 2) := by
          refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
          have hps_eq : ∀ N : ℕ,
              TINT_DEF_00016_partialSum (fun k => TINT_DEF_00022_lebesgueOuter1D (Jimg k)) N =
              ∑ k ∈ Finset.range (N + 1), TINT_DEF_00022_lebesgueOuter1D (Jimg k) := fun _ => rfl
          rw [hps_eq K]; exact hfin_bound (Finset.range (K + 1))
        calc TINT_DEF_00022_lebesgueOuter1D (F '' E₀)
            ≤ TINT_DEF_00022_lebesgueOuter1D (⋃ k : ℕ, Jimg k) := TINT_DEF_00022_lebesgueOuter1D.mono hJ_cov
          _ ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_lebesgueOuter1D (Jimg k)) :=
              TINT_DEF_00022_lebesgueOuter1D.iUnion_le Jimg
          _ ≤ ofReal (ε / 2) := hser_le
          _ ≤ ofReal ε := by
              rw [ofReal_of_nonneg (by linarith : 0 ≤ ε / 2), ofReal_of_nonneg (le_of_lt hε)]
              change ε / 2 ≤ ε; linarith
      refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
      cases hv : TINT_DEF_00022_lebesgueOuter1D (F '' E₀) with
      | posInf =>
        have := hle_eps 1 zero_lt_one; rw [hv, ofReal_of_nonneg zero_le_one] at this; exact (nomatch this)
      | finite r hr =>
        change r ≤ 0; by_contra hpos; push Not at hpos
        have := hle_eps (r / 2) (by linarith)
        rw [hv, ofReal_of_nonneg (by linarith : 0 ≤ r / 2)] at this
        change r ≤ r / 2 at this; linarith
    refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
    calc TINT_DEF_00022_lebesgueOuter1D (F '' E)
        ≤ TINT_DEF_00022_lebesgueOuter1D (F '' E₀ ∪ F '' {a, b}) := by
            rw [← Set.image_union]; exact TINT_DEF_00022_lebesgueOuter1D.mono (Set.image_mono hE_split)
      _ ≤ TINT_DEF_00022_lebesgueOuter1D (F '' E₀) + TINT_DEF_00022_lebesgueOuter1D (F '' {a, b}) :=
          lebesgue1D_union_le _ _
      _ = 0 := by rw [hFE₀_0, hFab0, add_zero]
  · rintro ⟨hcont, hbv, hN⟩
    have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hbv
    let D : Set ℝ := { x ∈ Set.Ioo a b | ∃ L : ℝ, HasDerivAt F L x }
    let Z : Set ℝ := Set.Icc a b \ D
    have hZ_sub : Z ⊆ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } ∪ {a, b} := fun x ⟨hxI, hxD⟩ => by
      by_cases hxa : x = a
      · exact Or.inr (Or.inl hxa)
      · by_cases hxb : x = b
        · exact Or.inr (Or.inr hxb)
        · exact Or.inl ⟨hxI, fun hd => hxD ⟨⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩, hd⟩⟩
    have hZ0 : TINT_DEF_00022_lebesgueOuter1D Z = 0 :=
      le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hZ_sub)
        (le_trans (lebesgue1D_union_le _ _) (by
          change TINT_DEF_00022_lebesgueMeasure1D _ + TINT_DEF_00022_lebesgueMeasure1D _ ≤ 0
          have hpair0 : TINT_DEF_00022_lebesgueMeasure1D {a, b} = 0 :=
            le_antisymm (le_trans (lebesgue1D_union_le {a} {b}) (by
              rw [show TINT_DEF_00022_lebesgueOuter1D {a} = TINT_DEF_00022_lebesgueMeasure1D {a} from rfl,
                  show TINT_DEF_00022_lebesgueOuter1D {b} = TINT_DEF_00022_lebesgueMeasure1D {b} from rfl,
                  (lebesgue1D_singleton a).2, (lebesgue1D_singleton b).2, add_zero]))
              (TINT_DEF_00015_NNExtReal.zero_le _)
          rw [h54.2.1, hpair0, add_zero])))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    have hZ_m : Z ∈ TINT_DEF_00022_lebesgueSigma1D.sets := (lebesgue1D_mem_of_outer_zero hZ0).1
    have hD_m : D ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
      have : D = Set.Icc a b ∩ Zᶜ := by
        ext x; exact ⟨fun h => ⟨⟨le_of_lt h.1.1, le_of_lt h.1.2⟩, fun hz => hz.2 h⟩,
          fun ⟨h1, h2⟩ => by by_contra h; exact h2 ⟨h1, h⟩⟩
      rw [this]
      exact TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1
        (TINT_DEF_00022_lebesgueSigma1D.compl_mem hZ_m)
    let fp : ℝ → TINT_DEF_00015_ExtReal := fun x =>
      .finite (if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } then deriv F x else 0)
    have hfp_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (fp x) (extIndicator (Set.Icc a b) x)) := by
      have hEq : (fun x => TINT_CNV_00002_mulMeasure (fp x) (extIndicator (Set.Icc a b) x)) = fp := funext fun x => by
        rw [mulMeasure_extIndicator_ac]
        by_cases hx : x ∈ Set.Icc a b
        · rw [if_pos hx]
        · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := fun h => hx h.1
          rw [if_neg hx]; dsimp [fp]; rw [if_neg hnot]
      rw [hEq]
      have hfp_em : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D fp := h54.2.2.1
      exact (TINT_DEF_00028_l1Integrable_iff_abs TINT_DEF_00022_lebesgueMeasure1D fp).mpr
        ⟨hfp_em, lt_of_le_of_lt (le_trans
          ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
            by_cases hx : x ∈ Set.Icc a b
            · have hi : TINT_DEF_00024_nnIndicator (Set.Icc a b) x = 1 := if_pos hx
              rw [hi, mul_one]; dsimp only [fp]
              rw [ofReal_of_nonneg (abs_nonneg _)]; exact le_rfl
            · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := fun h => hx h.1
              dsimp only [fp]; rw [if_neg hnot]
              change extAbs (.finite 0) ≤ ofReal |0| * TINT_DEF_00024_nnIndicator (Set.Icc a b) x
              rw [show TINT_DEF_00024_nnIndicator (Set.Icc a b) x = 0 from if_neg hx, mul_zero]
              exact le_of_eq (ext_finite (by simp)))
          h54.2.2.2.1)
          (by rw [ofReal_of_nonneg (le_trans (partitionVar_nonneg F (TINT_LEM_00003_equidistant hab 1 Nat.one_pos))
            (partitionVar_le_totalVar hbv _))]; trivial)⟩
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := (TINT_PRO_00052_lebesgue_integral_ac hab hfp_L1).1 (ε / 5) (by linarith)
    refine ⟨δ, hδ, fun m u v hI hdisj hsum => ?_⟩
    let E : Set ℝ := ⋃ j : Fin m, Set.Ioo (u j) (v j)
    have hE_eq : E = ⋃ j ∈ (Finset.univ : Finset (Fin m)), Set.Ioo (u j) (v j) := by simp [E]
    have hE_pair := lebesgue1D_measure_biUnion_finset (Finset.univ : Finset (Fin m))
      (fun j => Set.Ioo (u j) (v j))
      (fun j _ => (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hI j).2.1)).1)
      (fun i _ j _ hij => hdisj i j hij)
    rw [← hE_eq] at hE_pair
    have hE_sub : E ⊆ Set.Icc a b := fun x hx => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact ⟨le_trans (hI j).1 (le_of_lt hj.1), le_trans (le_of_lt hj.2) (hI j).2.2⟩
    have hE_lt : TINT_DEF_00022_lebesgueMeasure1D E < ofReal δ := by
      have hE_vol : TINT_DEF_00022_lebesgueMeasure1D E = ofReal (∑ j : Fin m, (v j - u j)) := by
        rw [hE_pair.2]
        have hs_eq : ∀ S : Finset (Fin m),
            ∑ j ∈ S, TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) =
            ofReal (∑ j ∈ S, (v j - u j)) := fun S => by
          classical
          induction S using Finset.induction_on with
          | empty => simp; rfl
          | @insert j S hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, ih,
                (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hI j).2.1)).2,
                ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt (hI j).2.1)),
                ofReal_of_nonneg (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (le_of_lt (hI k).2.1)),
                ofReal_of_nonneg (add_nonneg (sub_nonneg.mpr (le_of_lt (hI j).2.1))
                  (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (le_of_lt (hI k).2.1)))]
            rfl
        exact hs_eq Finset.univ
      rw [hE_vol, ofReal_of_nonneg (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (le_of_lt (hI j).2.1)),
          ofReal_of_nonneg (le_of_lt hδ)]
      exact hsum
    have hstep_j : ∀ j : Fin m,
        ofReal |F (v j) - F (u j)| ≤
          ofReal 5 * TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j))
            (fun x => extAbs (fp x)) := fun j => by
      have hsub_j : Set.Icc (u j) (v j) ⊆ Set.Icc a b :=
        fun x hx => ⟨le_trans (hI j).1 hx.1, le_trans hx.2 (hI j).2.2⟩
      have hIVT : Set.Icc (min (F (u j)) (F (v j))) (max (F (u j)) (F (v j))) ⊆ F '' Set.Icc (u j) (v j) := by
        intro y hy
        rcases le_total (F (u j)) (F (v j)) with hle | hge
        · rw [min_eq_left hle, max_eq_right hle] at hy
          exact intermediate_value_Icc (le_of_lt (hI j).2.1) (hcont.mono hsub_j) hy
        · rw [min_eq_right hge, max_eq_left hge] at hy
          exact intermediate_value_Icc' (le_of_lt (hI j).2.1) (hcont.mono hsub_j) hy
      have hcov_j : Set.Icc (u j) (v j) ⊆ (Set.Icc (u j) (v j) ∩ D) ∪ (Set.Icc (u j) (v j) ∩ Z) :=
        fun x hx => by by_cases hxD : x ∈ D; exact Or.inl ⟨hx, hxD⟩; exact Or.inr ⟨hx, hsub_j hx, hxD⟩
      have hZ_j : TINT_DEF_00022_lebesgueOuter1D (F '' (Set.Icc (u j) (v j) ∩ Z)) = 0 :=
        hN _ (fun x hx => hsub_j hx.1)
          (le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right) (le_of_eq hZ0))
            (TINT_DEF_00015_NNExtReal.zero_le _))
      have hlem := (TINT_LEM_00014_image_outer_measure_bound hab F).2 hbv (Set.Icc (u j) (v j) ∩ D)
        (TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt (hI j).2.1)).1 hD_m)
        (fun x hx => hx.2.1) (fun x hx => hx.2.2)
      have hvol_j : ofReal |F (v j) - F (u j)| =
          TINT_DEF_00022_lebesgueOuter1D (Set.Icc (min (F (u j)) (F (v j))) (max (F (u j)) (F (v j)))) := by
        change _ = TINT_DEF_00022_lebesgueMeasure1D _
        rw [(lebesgue1D_Icc_mem_and_vol min_le_max).2]
        congr 1; rcases le_total (F (u j)) (F (v j)) with hle | hge
        · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [min_eq_right hge, max_eq_left hge, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
      have hint_eq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (u j) (v j) ∩ D)
            (fun x => ofReal |deriv F x|) ≤
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j))
            (fun x => extAbs (fp x)) := by
        have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
            (fun x => extAbs (fp x) * TINT_DEF_00024_nnIndicator (Set.Icc (u j) (v j) ∩ D) x ≤
              extAbs (fp x) * TINT_DEF_00024_nnIndicator (Set.Ioo (u j) (v j)) x) := by
          have hpair_m : ({u j, v j} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
            rw [show ({u j, v j} : Set ℝ) = {u j} ∪ {v j} by ext x; simp [or_comm]]
            exact TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_singleton _).1 (lebesgue1D_singleton _).1
          have hpair_0 : TINT_DEF_00022_lebesgueMeasure1D {u j, v j} = 0 :=
            le_antisymm (le_trans (lebesgue1D_union_le {u j} {v j}) (by
              rw [show TINT_DEF_00022_lebesgueOuter1D {u j} = TINT_DEF_00022_lebesgueMeasure1D {u j} from rfl,
                  show TINT_DEF_00022_lebesgueOuter1D {v j} = TINT_DEF_00022_lebesgueMeasure1D {v j} from rfl,
                  (lebesgue1D_singleton _).2, (lebesgue1D_singleton _).2, add_zero]))
              (TINT_DEF_00015_NNExtReal.zero_le _)
          refine ⟨{u j, v j}, hpair_m, hpair_0, fun x hx => ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
          by_cases h1 : x ∈ Set.Icc (u j) (v j) ∩ D
          · have h2 : x ∈ Set.Ioo (u j) (v j) :=
              ⟨lt_of_le_of_ne h1.1.1 (Ne.symm hx.1), lt_of_le_of_ne h1.1.2 hx.2⟩
            simp [TINT_DEF_00024_nnIndicator, h1, h2]
          · simp [TINT_DEF_00024_nnIndicator, h1]
        have heq_l : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (u j) (v j) ∩ D)
              (fun x => ofReal |deriv F x|) =
            TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (u j) (v j) ∩ D)
              (fun x => extAbs (fp x)) := by
          unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext x
          by_cases hx : x ∈ Set.Icc (u j) (v j) ∩ D
          · have hxI := hsub_j hx.1
            have hxd := hx.2.2
            have hm : x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := ⟨hxI, fun h => h.2 hxd⟩
            simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, fp, hm, ↓reduceIte]
            rw [ofReal_of_nonneg (abs_nonneg _)]; rfl
          · simp [TINT_DEF_00024_nnIndicator, hx]
        rw [heq_l]
        exact (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).1 hae
      calc ofReal |F (v j) - F (u j)|
          = TINT_DEF_00022_lebesgueOuter1D (Set.Icc (min (F (u j)) (F (v j))) (max (F (u j)) (F (v j)))) := hvol_j
        _ ≤ TINT_DEF_00022_lebesgueOuter1D (F '' Set.Icc (u j) (v j)) := TINT_DEF_00022_lebesgueOuter1D.mono hIVT
        _ ≤ TINT_DEF_00022_lebesgueOuter1D (F '' (Set.Icc (u j) (v j) ∩ D) ∪ F '' (Set.Icc (u j) (v j) ∩ Z)) := by
            rw [← Set.image_union]; exact TINT_DEF_00022_lebesgueOuter1D.mono (Set.image_mono hcov_j)
        _ ≤ TINT_DEF_00022_lebesgueOuter1D (F '' (Set.Icc (u j) (v j) ∩ D)) +
              TINT_DEF_00022_lebesgueOuter1D (F '' (Set.Icc (u j) (v j) ∩ Z)) := lebesgue1D_union_le _ _
        _ = TINT_DEF_00022_lebesgueOuter1D (F '' (Set.Icc (u j) (v j) ∩ D)) := by rw [hZ_j, add_zero]
        _ ≤ ofReal 5 * TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (u j) (v j) ∩ D)
              (fun x => ofReal |deriv F x|) := hlem
        _ ≤ ofReal 5 * TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j))
              (fun x => extAbs (fp x)) := mul_le_mul' le_rfl hint_eq
    have hsum_int : ∑ j : Fin m, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j))
          (fun x => extAbs (fp x)) =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (fp x)) := by
      have hm_fp : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fun x => extAbs (fp x)) :=
        fun r => by
          have hm_r := h54.2.2.1
          exact ((TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hm_r hm_r).2.2.2.1) r
      have hadd_f : ∀ S : Finset (Fin m),
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (⋃ j ∈ S, Set.Ioo (u j) (v j)) (fun x => extAbs (fp x)) =
          ∑ j ∈ S, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (u j) (v j)) (fun x => extAbs (fp x)) := by
        classical
        intro S; induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
          unfold TINT_DEF_00026_nnIntegralOn
          have h0 : (fun x => extAbs (fp x) * TINT_DEF_00024_nnIndicator (∅ : Set ℝ) x) =
              fun x => ofReal 0 * TINT_DEF_00024_nnIndicator (∅ : Set ℝ) x := funext fun x => by
            have he : TINT_DEF_00024_nnIndicator (∅ : Set ℝ) x = 0 := if_neg (Set.notMem_empty x)
            rw [he, mul_zero, mul_zero]
          rw [h0, (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
                (TINT_DEF_00024_nnIndicator ∅) (TINT_DEF_00024_nnIndicator ∅)).2.2.1 0 le_rfl,
              nnIntegral_nnIndicator_ac TINT_DEF_00022_lebesgueMeasure1D TINT_DEF_00022_lebesgueSigma1D.empty_mem,
              TINT_DEF_00022_lebesgueMeasure1D.empty, mul_zero]
        | @insert j S hj ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert hj, ← ih]
          have hSm := (lebesgue1D_measure_biUnion_finset S (fun k => Set.Ioo (u k) (v k))
            (fun k _ => (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hI k).2.1)).1)
            (fun i _ k _ hik => hdisj i k hik)).1
          have hdisj_jS : Disjoint (Set.Ioo (u j) (v j)) (⋃ k ∈ S, Set.Ioo (u k) (v k)) := by
            rw [Set.disjoint_left]; intro x hx1 hx2
            obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx2
            exact Set.disjoint_left.mp (hdisj j k fun h => hj (h ▸ hk)) hx1 hxk
          have hpt : (fun x => extAbs (fp x) * TINT_DEF_00024_nnIndicator (Set.Ioo (u j) (v j) ∪ ⋃ k ∈ S, Set.Ioo (u k) (v k)) x) =
              fun x => extAbs (fp x) * TINT_DEF_00024_nnIndicator (Set.Ioo (u j) (v j)) x +
                extAbs (fp x) * TINT_DEF_00024_nnIndicator (⋃ k ∈ S, Set.Ioo (u k) (v k)) x := funext fun x => by
            by_cases h1 : x ∈ Set.Ioo (u j) (v j)
            · have h2 : x ∉ ⋃ k ∈ S, Set.Ioo (u k) (v k) := Set.disjoint_left.mp hdisj_jS h1
              simp [TINT_DEF_00024_nnIndicator, h1, h2]
            · by_cases h2 : x ∈ ⋃ k ∈ S, Set.Ioo (u k) (v k)
              · simp [TINT_DEF_00024_nnIndicator, h1, h2]
              · simp [TINT_DEF_00024_nnIndicator, h1, h2]
          unfold TINT_DEF_00026_nnIntegralOn; rw [hpt]
          exact (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D
            (nnMeasurable_mul hm_fp (nnMeasurable_nnIndicator_ac (lebesgue1D_Ioo_mem_and_vol (le_of_lt (hI j).2.1)).1))
            (nnMeasurable_mul hm_fp (nnMeasurable_nnIndicator_ac hSm))).1
      rw [hE_eq, hadd_f Finset.univ]
    have hnn_lt : ofReal (∑ j : Fin m, |F (v j) - F (u j)|) < ofReal ε := by
      have hconv : ofReal (∑ j : Fin m, |F (v j) - F (u j)|) = ∑ j : Fin m, ofReal |F (v j) - F (u j)| := by
        suffices ∀ S : Finset (Fin m),
            ofReal (∑ j ∈ S, |F (v j) - F (u j)|) = ∑ j ∈ S, ofReal |F (v j) - F (u j)| from this Finset.univ
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simp; rfl
        | @insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih,
              ofReal_of_nonneg (abs_nonneg _),
              ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
              ofReal_of_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
          rfl
      calc ofReal (∑ j : Fin m, |F (v j) - F (u j)|)
          = ∑ j : Fin m, ofReal |F (v j) - F (u j)| := hconv
        _ ≤ ∑ j : Fin m, ofReal 5 * TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
              (Set.Ioo (u j) (v j)) (fun x => extAbs (fp x)) :=
            TINT_DEF_00015_NNExtReal.sum_le_sum Finset.univ fun j _ => hstep_j j
        _ = ofReal 5 * ∑ j : Fin m, TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
              (Set.Ioo (u j) (v j)) (fun x => extAbs (fp x)) := (Finset.mul_sum _ _ _).symm
        _ = ofReal 5 * TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (fp x)) := by
            rw [hsum_int]
        _ < ofReal 5 * ofReal (ε / 5) := by
            have hlt := hδc E hE_pair.1 hE_sub hE_lt
            cases hv : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D E (fun x => extAbs (fp x)) with
            | posInf => rw [hv, ofReal_of_nonneg (by linarith : 0 ≤ ε / 5)] at hlt; exact (nomatch hlt)
            | finite r hr =>
              rw [hv, ofReal_of_nonneg (by linarith : 0 ≤ ε / 5)] at hlt
              rw [ofReal_of_nonneg (by norm_num), ofReal_of_nonneg (by linarith : 0 ≤ ε / 5)]
              change 5 * r < 5 * (ε / 5); change r < ε / 5 at hlt; linarith
        _ = ofReal ε := by
            rw [ofReal_of_nonneg (by norm_num), ofReal_of_nonneg (by linarith : 0 ≤ ε / 5),
                ofReal_of_nonneg (le_of_lt hε)]
            exact ext_finite (by ring)
    rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
        ofReal_of_nonneg (le_of_lt hε)] at hnn_lt
    exact hnn_lt

/-! ## `TINT-COR-00020` — Constancia bajo propiedad `(N)` y `F' = 0` c.t.p. -/

/-- `TINT-COR-00020`: Si `F ∈ C([a, b])` satisface la propiedad `(N)` de Lusin y `F'(x) = 0`
`λ₁`-c.t.p. en `[a, b]` (en particular si `F ∈ AC([a, b])` y `F' = 0` c.t.p.), entonces `F` es
constante en `[a, b]`. -/
theorem TINT_COR_00020_const_of_lusinN_and_deriv_zero_ae {a b : ℝ} (hab : a < b) (F : ℝ → ℝ) :
    (ContinuousOn F (Set.Icc a b) →
      TINT_DEF_00045_HasLusinN a b F →
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → HasDerivAt F 0 x) →
      ∀ x ∈ Set.Icc a b, F x = F a) ∧
    (TINT_DEF_00045_IsACOnIcc a b F →
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → HasDerivAt F 0 x) →
      ∀ x ∈ Set.Icc a b, F x = F a) := by
  have hmain : ContinuousOn F (Set.Icc a b) →
      TINT_DEF_00045_HasLusinN a b F →
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc a b → HasDerivAt F 0 x) →
      ∀ x ∈ Set.Icc a b, F x = F a := by
    intro hcont hN ⟨Z₀, hZ₀m, hZ₀0, hZ₀c⟩
    let B : Set ℝ := { x ∈ Set.Ioo a b | HasDerivAt F 0 x }
    let Z : Set ℝ := Set.Icc a b \ B
    have hZ_sub : Z ⊆ Z₀ ∪ {a, b} := fun x ⟨hxI, hxB⟩ => by
      by_cases hxa : x = a
      · exact Or.inr (Or.inl hxa)
      · by_cases hxb : x = b
        · exact Or.inr (Or.inr hxb)
        · by_contra hnot
          have hxZ₀ : x ∉ Z₀ := fun h => hnot (Or.inl h)
          exact hxB ⟨⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩, hZ₀c x hxZ₀ hxI⟩
    have hZ0 : TINT_DEF_00022_lebesgueOuter1D Z = 0 :=
      le_antisymm (le_trans (TINT_DEF_00022_lebesgueOuter1D.mono hZ_sub)
        (le_trans (lebesgue1D_union_le _ _) (by
          have hpair0 : TINT_DEF_00022_lebesgueOuter1D {a, b} = 0 :=
            le_antisymm (le_trans (lebesgue1D_union_le {a} {b}) (by
              rw [show TINT_DEF_00022_lebesgueOuter1D {a} = TINT_DEF_00022_lebesgueMeasure1D {a} from rfl,
                  show TINT_DEF_00022_lebesgueOuter1D {b} = TINT_DEF_00022_lebesgueMeasure1D {b} from rfl,
                  (lebesgue1D_singleton a).2, (lebesgue1D_singleton b).2, add_zero]))
              (TINT_DEF_00015_NNExtReal.zero_le _)
          change TINT_DEF_00022_lebesgueMeasure1D Z₀ + TINT_DEF_00022_lebesgueOuter1D {a, b} ≤ 0
          rw [hZ₀0, hpair0, add_zero])))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    have hFB0 : TINT_DEF_00022_lebesgueOuter1D (F '' B) = 0 :=
      le_antisymm (by
        have h := (TINT_LEM_00014_image_outer_measure_bound hab F).1 B 0
          (fun _ hx => hx.1) le_rfl (fun x hx => ⟨0, hx.2, by simp⟩)
        simpa [ofReal_of_nonneg le_rfl, show (finite 0 le_rfl : TINT_DEF_00015_NNExtReal) = 0 from rfl, zero_mul] using h) (TINT_DEF_00015_NNExtReal.zero_le _)
    have hFZ0 : TINT_DEF_00022_lebesgueOuter1D (F '' Z) = 0 := hN Z (fun _ hx => hx.1) hZ0
    have hF0 : TINT_DEF_00022_lebesgueOuter1D (F '' Set.Icc a b) = 0 := by
      have hsp : Set.Icc a b ⊆ B ∪ Z := fun x hx => by
        by_cases hxB : x ∈ B; exact Or.inl hxB; exact Or.inr ⟨hx, hxB⟩
      refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
      calc TINT_DEF_00022_lebesgueOuter1D (F '' Set.Icc a b)
          ≤ TINT_DEF_00022_lebesgueOuter1D (F '' B ∪ F '' Z) := by
              rw [← Set.image_union]; exact TINT_DEF_00022_lebesgueOuter1D.mono (Set.image_mono hsp)
        _ ≤ TINT_DEF_00022_lebesgueOuter1D (F '' B) + TINT_DEF_00022_lebesgueOuter1D (F '' Z) :=
            lebesgue1D_union_le _ _
        _ = 0 := by rw [hFB0, hFZ0, add_zero]
    intro x hx
    have hIVT : Set.Icc (min (F a) (F x)) (max (F a) (F x)) ⊆ F '' Set.Icc a b := fun y hy => by
      have hsub : Set.Icc a x ⊆ Set.Icc a b := fun t ht => ⟨ht.1, le_trans ht.2 hx.2⟩
      have hm : y ∈ F '' Set.Icc a x := by
        rcases le_total (F a) (F x) with hle | hge
        · rw [min_eq_left hle, max_eq_right hle] at hy
          exact intermediate_value_Icc hx.1 (hcont.mono hsub) hy
        · rw [min_eq_right hge, max_eq_left hge] at hy
          exact intermediate_value_Icc' hx.1 (hcont.mono hsub) hy
      exact Set.image_mono hsub hm
    have hle : ofReal |F x - F a| ≤ 0 := by
      rw [← hF0]
      have hvol : ofReal |F x - F a| =
          TINT_DEF_00022_lebesgueOuter1D (Set.Icc (min (F a) (F x)) (max (F a) (F x))) := by
        change _ = TINT_DEF_00022_lebesgueMeasure1D _
        rw [(lebesgue1D_Icc_mem_and_vol min_le_max).2]
        congr 1; rcases le_total (F a) (F x) with hle | hge
        · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [min_eq_right hge, max_eq_left hge, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
      rw [hvol]; exact TINT_DEF_00022_lebesgueOuter1D.mono hIVT
    rw [ofReal_of_nonneg (abs_nonneg _)] at hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  refine ⟨hmain, fun hAC hae => ?_⟩
  have hbz := (TINT_THM_00055_banach_zarecki hab F).mp hAC
  exact hmain hbz.1 hbz.2.2 hae

end TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
