/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter3.RiemannStieltjes
import TratadoIntegracion.Chapter13.CousinGauge
import TratadoIntegracion.Chapter13.HKIntegralBasic

/-!
# Capítulo 14 (§14.2) — Integrabilidad absoluta, variación acotada y retículo `HK_abs`

Certificación formal de nivel `lean-structural` sobre `ℝ` (100 % `choice-use: none`,
sin importar medida de Lebesgue ni módulos con elección numerable) para los dos
resultados de la Sección 14.2 del *Tratado de integración* (`TINT-C14 v1.0.0`):

- `TINT-THM-00072` (`Teorema 14.2.1`, `choice-use: none`): equivalencia entre
  `|f| ∈ ℋ𝒦([a, b])`, `F ∈ BV([a, b])` y `f⁺, f⁻ ∈ ℋ𝒦([a, b])`, más la identidad
  exacta `ℋ𝒦∫_a^x |f| = V_a^x(F) = T_F(x)` para todo `x ∈ [a, b]`;
- `TINT-PRO-00065` (`Proposición 14.2.2`, `choice-use: none`): criterio de comparación,
  estabilidad de `max` y `min` bajo cota común, y estructura de retículo vectorial
  seminormado sobre `TINT_PRO_00065_HKAbs a b`.

Nota de diseño: para mantener cero dependencias hacia módulos con elección numerable,
este archivo usa `TINT_DEF_00011_totalVar a x F` (definicionalmente igual a
`TINT_DEF_00044_varCum a F x` de `Chapter10/BoundedVariationLebesgue.lean`).
-/

namespace TratadoIntegracion.Chapter14.AbsoluteHKLattice

open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter3.RiemannStieltjes
open TratadoIntegracion.Chapter13.CousinGauge
open TratadoIntegracion.Chapter13.HKIntegralBasic

/-! ## Auxiliares sobre particiones, variación y anclaje finito (sin elección) -/

/-- Monotonía de la variación sobre particiones respecto del refinamiento. -/
lemma partitionVar_mono_refines {a b : ℝ} {hab : a < b} {F : ℝ → ℝ}
    {P₀ P' : TINT_DEF_00003_Partition a b hab} (hRef : P₀.Refines P') :
    TINT_DEF_00011_partitionVar F P₀ ≤ TINT_DEF_00011_partitionVar F P' := by
  classical
  -- Cada subintervalo [P₀.leftPt k, P₀.rightPt k] se descompone en los subintervalos de P'
  -- que caen en su fibra bajo `TINT_LEM_00003_coverIdx hRef`.
  have hfiber : ∀ k : Fin P₀.n,
      F (P₀.rightPt k) - F (P₀.leftPt k) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin P'.n => TINT_LEM_00003_coverIdx hRef j = k),
          (F (P'.rightPt j) - F (P'.leftPt j)) := by
    intro k
    have hLmem : P₀.leftPt k ∈ P'.nodes := hRef (P₀.pts_mem k.castSucc)
    have hRmem : P₀.rightPt k ∈ P'.nodes := hRef (P₀.pts_mem k.succ)
    obtain ⟨iL, hiL⟩ := P'.exists_pts_eq hLmem
    obtain ⟨iR, hiR⟩ := P'.exists_pts_eq hRmem
    have hLR_val : iL.val < iR.val := by
      have hlt : P'.pts iL < P'.pts iR := by
        rw [hiL, hiR]; exact P₀.leftPt_lt_rightPt k
      have : iL < iR := P'.pts_strictMono.lt_iff_lt.mp hlt
      exact this
    have hfilt : Finset.univ.filter (fun j : Fin P'.n => TINT_LEM_00003_coverIdx hRef j = k) =
        Finset.univ.filter (fun j : Fin P'.n => iL.val ≤ j.val ∧ j.val < iR.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hcov
        have hsp := TINT_LEM_00003_coverIdx_spec hRef j
        rw [hcov] at hsp
        constructor
        · by_contra hlt
          push Not at hlt
          have hle : j.succ ≤ iL := by
            change j.val + 1 ≤ iL.val; omega
          have hp : P'.rightPt j ≤ P'.pts iL := P'.pts_strictMono.monotone hle
          rw [hiL] at hp
          linarith [P'.leftPt_lt_rightPt j, hsp.1]
        · by_contra hge
          push Not at hge
          have hle : iR ≤ j.castSucc := by
            change iR.val ≤ j.val; omega
          have hp : P'.pts iR ≤ P'.leftPt j := P'.pts_strictMono.monotone hle
          rw [hiR] at hp
          linarith [P'.leftPt_lt_rightPt j, hsp.2]
      · rintro ⟨h1, h2⟩
        have hLle : P₀.leftPt k ≤ P'.leftPt j := by
          rw [← hiL]
          exact P'.pts_strictMono.monotone (show iL ≤ j.castSucc from h1)
        have hRge : P'.rightPt j ≤ P₀.rightPt k := by
          rw [← hiR]
          exact P'.pts_strictMono.monotone (show j.succ ≤ iR from by
            change j.val + 1 ≤ iR.val; omega)
        set k' := TINT_LEM_00003_coverIdx hRef j
        have hsp := TINT_LEM_00003_coverIdx_spec hRef j
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : k'.succ ≤ k.castSucc := by
            change k'.val + 1 ≤ k.val; have : k'.val < k.val := hlt; omega
          have hp : P₀.rightPt k' ≤ P₀.leftPt k := P₀.pts_strictMono.monotone hle
          linarith [P'.leftPt_lt_rightPt j, hsp.2]
        · have hle : k.succ ≤ k'.castSucc := by
            change k.val + 1 ≤ k'.val; have : k.val < k'.val := hgt; omega
          have hp : P₀.rightPt k ≤ P₀.leftPt k' := P₀.pts_strictMono.monotone hle
          linarith [P'.leftPt_lt_rightPt j, hsp.1]
    rw [hfilt]
    let g : ℕ → ℝ := fun t => if ht : t < P'.n + 1 then F (P'.pts ⟨t, ht⟩) else F b
    have hsum_range : ∑ j ∈ Finset.univ.filter (fun j : Fin P'.n => iL.val ≤ j.val ∧ j.val < iR.val),
        (F (P'.rightPt j) - F (P'.leftPt j)) =
        ∑ t ∈ Finset.Ico iL.val iR.val, (g (t + 1) - g t) := by
      refine Finset.sum_nbij (fun j : Fin P'.n => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr hj
      · intro j₁ _ j₂ _ heq
        exact Fin.ext heq
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_Ico] at ht
        have htn : t < P'.n := lt_of_lt_of_le ht.2 (Nat.le_of_lt_succ iR.isLt)
        refine ⟨⟨t, htn⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ht
      · intro j _
        have hj1 : j.val + 1 < P'.n + 1 := Nat.succ_lt_succ j.isLt
        have hj0 : j.val < P'.n + 1 := Nat.lt_succ_of_lt j.isLt
        simp only [g, dif_pos hj1, dif_pos hj0, TINT_DEF_00003_Partition.rightPt,
          TINT_DEF_00003_Partition.leftPt]
        rfl
    rw [hsum_range, Finset.sum_Ico_sub g (le_of_lt hLR_val)]
    simp only [g, dif_pos iR.isLt, dif_pos iL.isLt]
    change F (P₀.rightPt k) - F (P₀.leftPt k) = F (P'.pts iR) - F (P'.pts iL)
    rw [hiR, hiL]
  unfold TINT_DEF_00011_partitionVar
  calc ∑ k : Fin P₀.n, |F (P₀.rightPt k) - F (P₀.leftPt k)|
      = ∑ k : Fin P₀.n, |∑ j ∈ Finset.univ.filter
          (fun j : Fin P'.n => TINT_LEM_00003_coverIdx hRef j = k),
          (F (P'.rightPt j) - F (P'.leftPt j))| :=
        Finset.sum_congr rfl fun k _ => by rw [hfiber k]
    _ ≤ ∑ k : Fin P₀.n, ∑ j ∈ Finset.univ.filter
          (fun j : Fin P'.n => TINT_LEM_00003_coverIdx hRef j = k),
          |F (P'.rightPt j) - F (P'.leftPt j)| :=
        Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin P'.n, |F (P'.rightPt j) - F (P'.leftPt j)| :=
        Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ _) _

/-- Anclaje simultáneo de un calibre `δ₀` en todos los puntos de un conjunto finito `S`. -/
lemma exists_anchor_finset {a b : ℝ} (S : Finset ℝ) {δ₀ : ℝ → ℝ}
    (hδ₀ : TINT_DEF_00053_IsGauge a b δ₀) :
    ∃ δ : ℝ → ℝ, TINT_DEF_00053_IsGauge a b δ ∧
      (∀ t ∈ Set.Icc a b, δ t ≤ δ₀ t) ∧
      (∀ y ∈ S, ∀ t ∈ Set.Icc a b, t ≠ y → δ t ≤ |t - y|) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨δ₀, hδ₀, fun _ _ => le_rfl, fun _ hy => absurd hy (Finset.notMem_empty _)⟩
  | @insert y T _ ih =>
    obtain ⟨δ₁, hδ₁, hle₀, hanc⟩ := ih
    let δ : ℝ → ℝ := fun t => if t = y then δ₁ t else min (δ₁ t) |t - y|
    refine ⟨δ, ?_, ?_, ?_⟩
    · intro t ht
      dsimp only [δ]
      split_ifs with hty
      · exact hδ₁ t ht
      · exact lt_min (hδ₁ t ht) (abs_pos.mpr (sub_ne_zero.mpr hty))
    · intro t ht
      dsimp only [δ]
      split_ifs with hty
      · exact hle₀ t ht
      · exact le_trans (min_le_left _ _) (hle₀ t ht)
    · intro z hz t ht htz
      dsimp only [δ]
      rcases Finset.mem_insert.mp hz with rfl | hzT
      · rw [if_neg htz]
        exact min_le_right _ _
      · split_ifs with hty
        · exact hanc z hzT t ht htz
        · exact le_trans (min_le_left _ _) (hanc z hzT t ht htz)

/-- Todo punto interior `y ∈ (a, b)` que no sea nodo de `P` cae estrictamente dentro de un único
subintervalo `(P.leftPt i, P.rightPt i)`. -/
lemma exists_strict_subinterval_of_not_mem {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) {y : ℝ} (hya : a < y) (hyb : y < b)
    (hnot : y ∉ P.nodes) :
    ∃ i : Fin P.n, P.leftPt i < y ∧ y < P.rightPt i := by
  let S : Finset (Fin (P.n + 1)) := Finset.univ.filter (fun k => P.pts k < y)
  have h0S : (0 : Fin (P.n + 1)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P.pts_zero]
    exact hya
  let k := S.max' ⟨0, h0S⟩
  have hk_lt_y : P.pts k < y := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hk_lt_n : k.val < P.n := by
    by_contra hge
    have heq : k = Fin.last P.n := Fin.ext (by change k.val = P.n; omega)
    rw [heq, P.pts_last] at hk_lt_y
    linarith
  refine ⟨⟨k.val, hk_lt_n⟩, hk_lt_y, ?_⟩
  have hk1_not : k.val + 1 < P.n + 1 := Nat.succ_lt_succ hk_lt_n
  have hge_y : y ≤ P.pts ⟨k.val + 1, hk1_not⟩ := by
    by_contra hlt
    push Not at hlt
    have hmem : (⟨k.val + 1, hk1_not⟩ : Fin (P.n + 1)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    have hle := Finset.le_max' S ⟨k.val + 1, hk1_not⟩ hmem
    change k.val + 1 ≤ k.val at hle
    omega
  have hne : y ≠ P.pts ⟨k.val + 1, hk1_not⟩ := fun heq =>
    hnot (heq ▸ P.pts_mem ⟨k.val + 1, hk1_not⟩)
  exact lt_of_le_of_ne hge_y hne

/-- Corte iterado de una partición `δ`-fina en todos los puntos interiores de un conjunto finito `T`,
preservando `δ`-fineza y el valor de `riemannSum g` para cualquier integrando `g`. -/
lemma refine_at_finset_nodes {a b : ℝ} {hab : a < b}
    (T : Finset ℝ) {δ : ℝ → ℝ} (g : ℝ → ℝ)
    (hTint : ∀ y ∈ T, a < y ∧ y < b)
    (hanc : ∀ y ∈ T, ∀ t ∈ Set.Icc a b, t ≠ y → δ t ≤ |t - y|)
    (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
    (hfine : TINT_DEF_00053_IsDeltaFine δ P tag) :
    ∃ (P' : TINT_DEF_00003_Partition a b hab) (tag' : TINT_DEF_00003_Tag P'),
      TINT_DEF_00053_IsDeltaFine δ P' tag' ∧
      (∀ y ∈ T, y ∈ P'.nodes) ∧
      TINT_DEF_00003_riemannSum g P' tag' = TINT_DEF_00003_riemannSum g P tag := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨P, tag, hfine, fun _ hy => absurd hy (Finset.notMem_empty _), rfl⟩
  | @insert y T' _ ih =>
    obtain ⟨P₁, tag₁, hfine₁, hsub₁, hsum₁⟩ := ih
      (fun z hz => hTint z (Finset.mem_insert_of_mem hz))
      (fun z hz => hanc z (Finset.mem_insert_of_mem hz))
    by_cases hymem : y ∈ P₁.nodes
    · refine ⟨P₁, tag₁, hfine₁, ?_, hsum₁⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hymem
      · exact hsub₁ z hz'
    · have hyab := hTint y (Finset.mem_insert_self y T')
      obtain ⟨i, hLi, hRi⟩ := exists_strict_subinterval_of_not_mem P₁ hyab.1 hyab.2 hymem
      have htag_eq : tag₁.ξ i = y := by
        by_contra hne
        have hδle := hanc y (Finset.mem_insert_self y T') (tag₁.ξ i)
          (P₁.subinterval_subset_Icc i (tag₁.mem_sub i)) hne
        have hfi := hfine₁ i
        have hlt_abs : |tag₁.ξ i - y| < δ (tag₁.ξ i) := by
          rw [abs_lt]
          constructor <;> linarith [hfi.1, hfi.2]
        linarith
      have hL : P₁.leftPt i < tag₁.ξ i := by rwa [htag_eq]
      have hR : tag₁.ξ i < P₁.rightPt i := by rwa [htag_eq]
      let res := TINT_DEF_00053_cutAtTag P₁ tag₁ i hL hR
      refine ⟨res.1, res.2, ?_, ?_, ?_⟩
      · exact TINT_DEF_00053_cutAtTag_fine δ P₁ tag₁ i hL hR hfine₁
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · have := TINT_DEF_00053_cutAtTag_node_mem P₁ tag₁ i hL hR
          rwa [htag_eq] at this
        · exact Finset.mem_insert_of_mem (hsub₁ z hz')
      · rw [TINT_DEF_00053_cutAtTag_riemannSum g P₁ tag₁ i hL hR, hsum₁]

/-! ## `TINT-THM-00072` — Teorema 14.2.1: Criterio de integrabilidad absoluta en `ℋ𝒦([a, b])` -/

/-- Implicación directa `|f| ∈ ℋ𝒦([a, b]) → F ∈ BV([a, b])` y cota `V_a^b(F) ≤ ℋ𝒦∫_a^b |f|`. -/
private lemma abs_hk_imp_bv_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f)
    (habs : TINT_DEF_00054_HKIntegrable a b (fun x => |f x|)) :
    let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
    TINT_DEF_00011_IsBV hab F ∧
    TINT_DEF_00011_totalVar a b F ≤ TINT_DEF_00054_hkIntegral a b (fun x => |f x|) := by
  intro F
  have hle_sum : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00011_partitionVar F P ≤ TINT_DEF_00054_hkIntegral a b (fun x => |f x|) := by
    intro P
    have hstep : ∀ k : Fin P.n,
        |F (P.rightPt k) - F (P.leftPt k)| ≤
          TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) (fun x => |f x|) := by
      intro k
      have haL : a ≤ P.leftPt k := (P.subset_Icc _ (P.pts_mem k.castSucc)).1
      have hLR : P.leftPt k ≤ P.rightPt k := le_of_lt (P.leftPt_lt_rightPt k)
      have hRb : P.rightPt k ≤ b := (P.subset_Icc _ (P.pts_mem k.succ)).2
      have hsub_f := TINT_PRO_00063_subinterval hf haL hLR hRb
      have hsub_a := TINT_PRO_00063_subinterval habs haL hLR hRb
      have hneg_a : TINT_DEF_00054_HasHKIntegral (P.leftPt k) (P.rightPt k)
          (fun x => -|f x|) (-TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) (fun x => |f x|)) := by
        simpa using TINT_PRO_00062_linearity (α := -1) (β := 0)
          (TINT_DEF_00054_hkIntegral_spec hsub_a) (TINT_PRO_00062_zero hLR)
      have hdiff : F (P.rightPt k) - F (P.leftPt k) =
          TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) f := by
        dsimp only [F]
        have := TINT_PRO_00063_add_le (TINT_PRO_00063_subinterval hf le_rfl (le_trans haL hLR) hRb) haL hLR
        linarith
      rw [hdiff, abs_le]
      constructor
      · have := TINT_PRO_00062_mono hLR (fun x _ => neg_abs_le (f x)) ⟨_, hneg_a⟩ hsub_f
        rwa [TINT_DEF_00054_hkIntegral_eq hneg_a] at this
      · exact TINT_PRO_00062_mono hLR (fun x _ => le_abs_self (f x)) hsub_f hsub_a
    have htelescope : ∑ k : Fin P.n,
        TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) (fun x => |f x|) =
        TINT_DEF_00054_hkIntegral a b (fun x => |f x|) := by
      let G : ℕ → ℝ := fun t =>
        if ht : t < P.n + 1 then TINT_DEF_00054_hkIntegral a (P.pts ⟨t, ht⟩) (fun x => |f x|)
        else TINT_DEF_00054_hkIntegral a b (fun x => |f x|)
      have hrew : ∑ k : Fin P.n,
          TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) (fun x => |f x|) =
          ∑ t ∈ Finset.range P.n, (G (t + 1) - G t) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk1 : k.val + 1 < P.n + 1 := Nat.succ_lt_succ k.isLt
        have hk0 : k.val < P.n + 1 := Nat.lt_succ_of_lt k.isLt
        simp only [G, dif_pos hk1, dif_pos hk0]
        have haL : a ≤ P.leftPt k := (P.subset_Icc _ (P.pts_mem k.castSucc)).1
        have hLR : P.leftPt k ≤ P.rightPt k := le_of_lt (P.leftPt_lt_rightPt k)
        have hRb : P.rightPt k ≤ b := (P.subset_Icc _ (P.pts_mem k.succ)).2
        have hadd := TINT_PRO_00063_add_le
          (TINT_PRO_00063_subinterval habs le_rfl (le_trans haL hLR) hRb) haL hLR
        change TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) (fun x => |f x|) =
          TINT_DEF_00054_hkIntegral a (P.rightPt k) (fun x => |f x|) -
          TINT_DEF_00054_hkIntegral a (P.leftPt k) (fun x => |f x|)
        linarith
      rw [hrew, Finset.sum_range_sub G P.n]
      simp only [G, dif_pos (Nat.lt_succ_self P.n), dif_pos (Nat.zero_lt_succ P.n)]
      have hlast : P.pts ⟨P.n, Nat.lt_succ_self P.n⟩ = b := P.pts_last
      have hfirst : P.pts ⟨0, Nat.zero_lt_succ P.n⟩ = a := P.pts_zero
      rw [hlast, hfirst, TINT_DEF_00054_hkIntegral_self, sub_zero]
    calc TINT_DEF_00011_partitionVar F P
        ≤ ∑ k : Fin P.n, TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) (fun x => |f x|) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = TINT_DEF_00054_hkIntegral a b (fun x => |f x|) := htelescope
  have hbv : TINT_DEF_00011_IsBV hab F :=
    ⟨TINT_DEF_00054_hkIntegral a b (fun x => |f x|), by rintro _ ⟨P, rfl⟩; exact hle_sum P⟩
  have hle_tv : TINT_DEF_00011_totalVar a b F ≤ TINT_DEF_00054_hkIntegral a b (fun x => |f x|) := by
    rw [TINT_DEF_00011_totalVar, dif_pos hab]
    refine csSup_le ⟨TINT_DEF_00011_partitionVar F (singlePartition hab), singlePartition hab, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    exact hle_sum P
  exact ⟨hbv, hle_tv⟩

/-- Implicación recíproca: `F ∈ BV([a, b]) → HasHKIntegral a b |f| (V_a^b(F))`. -/
private lemma bv_imp_abs_has_hk {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f)
    (hbv : TINT_DEF_00011_IsBV hab (fun x => TINT_DEF_00054_hkIntegral a x f)) :
    TINT_DEF_00054_HasHKIntegral a b (fun x => |f x|)
      (TINT_DEF_00011_totalVar a b (fun x => TINT_DEF_00054_hkIntegral a x f)) := by
  let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
  set V := TINT_DEF_00011_totalVar a b F
  simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab]
  intro ε hε
  -- Paso 1: partición P₀ con variación > V - ε/2
  have hlt_V : V - ε / 2 < sSup (Set.range (TINT_DEF_00011_partitionVar (hab := hab) F)) := by
    have : V = sSup (Set.range (TINT_DEF_00011_partitionVar (hab := hab) F)) := by
      dsimp only [V, TINT_DEF_00011_totalVar]; rw [dif_pos hab]
    linarith
  have hne : (Set.range (TINT_DEF_00011_partitionVar (hab := hab) F)).Nonempty :=
    ⟨TINT_DEF_00011_partitionVar F (singlePartition hab), singlePartition hab, rfl⟩
  obtain ⟨_, ⟨P₀, rfl⟩, hP₀_gt⟩ := exists_lt_of_lt_csSup hne hlt_V
  -- Paso 2: calibre δ₀ de f para ε/4
  have hspec_f := TINT_DEF_00054_hkIntegral_spec hf
  simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab] at hspec_f
  obtain ⟨δ₀, hδ₀, hfine₀⟩ := hspec_f (ε / 4) (by positivity)
  -- Paso 3: anclar δ₀ en los nodos interiores de P₀
  let T : Finset ℝ := P₀.nodes.filter (fun y => a < y ∧ y < b)
  obtain ⟨δ, hδ, hδ_le, hanc⟩ := exists_anchor_finset T hδ₀
  refine ⟨δ, hδ, fun P tag hfine => ?_⟩
  have hTint : ∀ y ∈ T, a < y ∧ y < b := fun y hy => (Finset.mem_filter.mp hy).2
  obtain ⟨P', tag', hfine', hTsub, hsum_eq⟩ :=
    refine_at_finset_nodes T (fun x => |f x|) hTint hanc P tag hfine
  have hRef : P₀.Refines P' := by
    intro y hy
    have hyIcc := P₀.subset_Icc y hy
    rcases eq_or_lt_of_le hyIcc.1 with rfl | hya
    · exact P'.left_mem
    · rcases eq_or_lt_of_le hyIcc.2 with rfl | hyb
      · exact P'.right_mem
      · exact hTsub y (Finset.mem_filter.mpr ⟨hy, hya, hyb⟩)
  have hfine₀' : TINT_DEF_00053_IsDeltaFine δ₀ P' tag' := by
    intro j
    have hj := hfine' j
    have hle := hδ_le (tag'.ξ j) (P'.subinterval_subset_Icc j (tag'.mem_sub j))
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  -- Paso 4: Henstock–Saks sobre P' con error ≤ 2 * (ε/4) = ε/2
  have hHS := (TINT_LEM_00018_henstock_saks hab (TINT_DEF_00054_hkIntegral_spec hf)
    (by positivity : 0 < ε / 4) hδ₀ hfine₀
    (TINT_DEF_00053_ofPartition P' tag') hfine₀').2
  have hHS' : ∑ j : Fin P'.n,
      |f (tag'.ξ j) * (P'.rightPt j - P'.leftPt j) - (F (P'.rightPt j) - F (P'.leftPt j))| ≤ ε / 2 := by
    have heq : ∑ j : Fin P'.n,
        |f (tag'.ξ j) * (P'.rightPt j - P'.leftPt j) - (F (P'.rightPt j) - F (P'.leftPt j))| =
        ∑ j : Fin (TINT_DEF_00053_ofPartition P' tag').m,
          |f ((TINT_DEF_00053_ofPartition P' tag').ξ j) *
              ((TINT_DEF_00053_ofPartition P' tag').v j - (TINT_DEF_00053_ofPartition P' tag').u j) -
            TINT_DEF_00054_hkIntegral ((TINT_DEF_00053_ofPartition P' tag').u j)
              ((TINT_DEF_00053_ofPartition P' tag').v j) f| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have haL : a ≤ P'.leftPt j := (P'.subset_Icc _ (P'.pts_mem j.castSucc)).1
      have hLR : P'.leftPt j ≤ P'.rightPt j := le_of_lt (P'.leftPt_lt_rightPt j)
      have hRb : P'.rightPt j ≤ b := (P'.subset_Icc _ (P'.pts_mem j.succ)).2
      have hadd := TINT_PRO_00063_add_le
        (TINT_PRO_00063_subinterval hf le_rfl (le_trans haL hLR) hRb) haL hLR
      have hdiff : F (P'.rightPt j) - F (P'.leftPt j) =
          TINT_DEF_00054_hkIntegral (P'.leftPt j) (P'.rightPt j) f := by
        dsimp only [F]; linarith
      rw [hdiff]
      rfl
    rw [heq]; linarith
  -- Paso 5: desigualdad triangular inversa y acotación de la variación de P'
  have hdiff_abs : |TINT_DEF_00003_riemannSum (fun x => |f x|) P' tag' -
      TINT_DEF_00011_partitionVar F P'| ≤ ε / 2 := by
    unfold TINT_DEF_00003_riemannSum TINT_DEF_00011_partitionVar
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : Fin P'.n,
            (|f (tag'.ξ j)| * (P'.rightPt j - P'.leftPt j) - |F (P'.rightPt j) - F (P'.leftPt j)|)|
        ≤ ∑ j : Fin P'.n,
            abs ((|f (tag'.ξ j)| * (P'.rightPt j - P'.leftPt j)) - |F (P'.rightPt j) - F (P'.leftPt j)|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin P'.n,
            |f (tag'.ξ j) * (P'.rightPt j - P'.leftPt j) - (F (P'.rightPt j) - F (P'.leftPt j))| := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hwnn : 0 ≤ P'.rightPt j - P'.leftPt j := sub_nonneg.mpr (le_of_lt (P'.leftPt_lt_rightPt j))
          have hrew : |f (tag'.ξ j)| * (P'.rightPt j - P'.leftPt j) =
              |f (tag'.ξ j) * (P'.rightPt j - P'.leftPt j)| := by
            rw [abs_mul, abs_of_nonneg hwnn]
          rw [hrew]
          exact abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ ε / 2 := hHS'
  have hvar_mono : TINT_DEF_00011_partitionVar F P₀ ≤ TINT_DEF_00011_partitionVar F P' :=
    partitionVar_mono_refines hRef
  have hvar_le_V : TINT_DEF_00011_partitionVar F P' ≤ V :=
    partitionVar_le_totalVar hbv P'
  have hvar_diff : |TINT_DEF_00011_partitionVar F P' - V| < ε / 2 := by
    rw [abs_lt]; constructor <;> linarith
  rw [← hsum_eq]
  have htri : |TINT_DEF_00003_riemannSum (fun x => |f x|) P' tag' - V| ≤
      |TINT_DEF_00003_riemannSum (fun x => |f x|) P' tag' - TINT_DEF_00011_partitionVar F P'| +
      |TINT_DEF_00011_partitionVar F P' - V| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (TINT_DEF_00003_riemannSum (fun x => |f x|) P' tag' - TINT_DEF_00011_partitionVar F P')
      (TINT_DEF_00011_partitionVar F P' - V)
  linarith

/-- `TINT-THM-00072` (Teorema 14.2.1 — Criterio de integrabilidad absoluta en `ℋ𝒦([a, b])`,
`choice-use: none`):
para `a < b`, `f ∈ ℋ𝒦([a, b])` y `F(x) := ℋ𝒦∫_a^x f`, equivalen:
1. `|f| ∈ ℋ𝒦([a, b])`,
2. `F ∈ BV([a, b])`,
3. `f⁺, f⁻ ∈ ℋ𝒦([a, b])`,
y en tal caso `ℋ𝒦∫_a^x |f| = V_a^x(F)` para todo `x ∈ [a, b]` (donde `V_a^x(F)` es
definicionalmente igual a `TINT_DEF_00044_varCum a F x`). -/
theorem TINT_THM_00072_abs_hk_iff_bv {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f) :
    let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
    (TINT_DEF_00054_HKIntegrable a b (fun x => |f x|) ↔ TINT_DEF_00011_IsBV hab F) ∧
    (TINT_DEF_00011_IsBV hab F ↔
      TINT_DEF_00054_HKIntegrable a b (fun x => max (f x) 0) ∧
      TINT_DEF_00054_HKIntegrable a b (fun x => max (-f x) 0)) ∧
    (TINT_DEF_00054_HKIntegrable a b (fun x => |f x|) →
      ∀ x ∈ Set.Icc a b,
        TINT_DEF_00054_hkIntegral a x (fun t => |f t|) = TINT_DEF_00011_totalVar a x F) := by
  intro F
  have h12 : TINT_DEF_00054_HKIntegrable a b (fun x => |f x|) ↔ TINT_DEF_00011_IsBV hab F :=
    ⟨fun ha => (abs_hk_imp_bv_le hab hf ha).1, fun hb => ⟨_, bv_imp_abs_has_hk hab hf hb⟩⟩
  have h13 : TINT_DEF_00054_HKIntegrable a b (fun x => |f x|) ↔
      TINT_DEF_00054_HKIntegrable a b (fun x => max (f x) 0) ∧
      TINT_DEF_00054_HKIntegrable a b (fun x => max (-f x) 0) := by
    constructor
    · intro ha
      have hp : (fun x => max (f x) 0) = fun x => (1 / 2 : ℝ) * |f x| + (1 / 2 : ℝ) * f x := by
        ext x
        rcases le_total 0 (f x) with h | h
        · rw [max_eq_left h, abs_of_nonneg h]; ring
        · rw [max_eq_right h, abs_of_nonpos h]; ring
      have hn : (fun x => max (-f x) 0) = fun x => (1 / 2 : ℝ) * |f x| + (-(1 / 2 : ℝ)) * f x := by
        ext x
        rcases le_total 0 (f x) with h | h
        · rw [max_eq_right (by linarith), abs_of_nonneg h]; ring
        · rw [max_eq_left (by linarith), abs_of_nonpos h]; ring
      constructor
      · rw [hp]
        exact ⟨_, TINT_PRO_00062_linearity (TINT_DEF_00054_hkIntegral_spec ha)
          (TINT_DEF_00054_hkIntegral_spec hf)⟩
      · rw [hn]
        exact ⟨_, TINT_PRO_00062_linearity (TINT_DEF_00054_hkIntegral_spec ha)
          (TINT_DEF_00054_hkIntegral_spec hf)⟩
    · rintro ⟨hp, hn⟩
      have habs_eq : (fun x => |f x|) = fun x => 1 * max (f x) 0 + 1 * max (-f x) 0 := by
        ext x
        rcases le_total 0 (f x) with h | h
        · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
      rw [habs_eq]
      exact ⟨_, TINT_PRO_00062_linearity (TINT_DEF_00054_hkIntegral_spec hp)
        (TINT_DEF_00054_hkIntegral_spec hn)⟩
  refine ⟨h12, h12.symm.trans h13, ?_⟩
  intro habs x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [TINT_DEF_00054_hkIntegral_self, TINT_DEF_00011_totalVar_self]
  · have hfx := TINT_PRO_00063_subinterval hf le_rfl (le_of_lt hax) hx.2
    have hax_abs := TINT_PRO_00063_subinterval habs le_rfl (le_of_lt hax) hx.2
    have hbv_x := (abs_hk_imp_bv_le hax hfx hax_abs).1
    have hhas := bv_imp_abs_has_hk hax hfx hbv_x
    exact TINT_DEF_00054_hkIntegral_eq hhas

/-! ## `TINT-PRO-00065` — Proposición 14.2.2: Comparación, retículo y `ℋ𝒦_abs([a, b])` -/

/-- `TINT-PRO-00065` — Subespacio `ℋ𝒦_abs([a, b]) = { f ∈ ℋ𝒦([a, b]) : |f| ∈ ℋ𝒦([a, b]) }`. -/
def TINT_PRO_00065_HKAbs (a b : ℝ) : Set (ℝ → ℝ) :=
  { f | TINT_DEF_00054_HKIntegrable a b f ∧ TINT_DEF_00054_HKIntegrable a b (fun x => |f x|) }

/-- `TINT-PRO-00065` Parte (1) (`choice-use: none`): criterio de comparación `|f| ≤ g` en `ℋ𝒦`. -/
theorem TINT_PRO_00065_comparison {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f)
    (hg : TINT_DEF_00054_HKIntegrable a b g)
    (hle : ∀ x ∈ Set.Icc a b, |f x| ≤ g x) :
    TINT_DEF_00054_HKIntegrable a b (fun x => |f x|) ∧
    TINT_DEF_00054_HKIntegrable a b (fun x => max (f x) 0) ∧
    TINT_DEF_00054_HKIntegrable a b (fun x => max (-f x) 0) := by
  let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
  have hbv : TINT_DEF_00011_IsBV hab F := by
    refine ⟨TINT_DEF_00054_hkIntegral a b g, ?_⟩
    rintro _ ⟨P, rfl⟩
    have hstep : ∀ k : Fin P.n,
        |F (P.rightPt k) - F (P.leftPt k)| ≤
          TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) g := by
      intro k
      have haL : a ≤ P.leftPt k := (P.subset_Icc _ (P.pts_mem k.castSucc)).1
      have hLR : P.leftPt k ≤ P.rightPt k := le_of_lt (P.leftPt_lt_rightPt k)
      have hRb : P.rightPt k ≤ b := (P.subset_Icc _ (P.pts_mem k.succ)).2
      have hsub_f := TINT_PRO_00063_subinterval hf haL hLR hRb
      have hsub_g := TINT_PRO_00063_subinterval hg haL hLR hRb
      have hneg_g : TINT_DEF_00054_HasHKIntegral (P.leftPt k) (P.rightPt k)
          (fun x => -g x) (-TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) g) := by
        simpa using TINT_PRO_00062_linearity (α := -1) (β := 0)
          (TINT_DEF_00054_hkIntegral_spec hsub_g) (TINT_PRO_00062_zero hLR)
      have hdiff : F (P.rightPt k) - F (P.leftPt k) =
          TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) f := by
        dsimp only [F]
        have := TINT_PRO_00063_add_le (TINT_PRO_00063_subinterval hf le_rfl (le_trans haL hLR) hRb) haL hLR
        linarith
      rw [hdiff, abs_le]
      constructor
      · have hmono := TINT_PRO_00062_mono hLR
          (fun x hx => by
            have hxab : x ∈ Set.Icc a b := ⟨le_trans haL hx.1, le_trans hx.2 hRb⟩
            have := (abs_le.mp (hle x hxab)).1
            linarith)
          ⟨_, hneg_g⟩ hsub_f
        rwa [TINT_DEF_00054_hkIntegral_eq hneg_g] at hmono
      · exact TINT_PRO_00062_mono hLR
          (fun x hx => (abs_le.mp (hle x ⟨le_trans haL hx.1, le_trans hx.2 hRb⟩)).2)
          hsub_f hsub_g
    have htel : ∑ k : Fin P.n, TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) g =
        TINT_DEF_00054_hkIntegral a b g := by
      let G : ℕ → ℝ := fun t =>
        if ht : t < P.n + 1 then TINT_DEF_00054_hkIntegral a (P.pts ⟨t, ht⟩) g
        else TINT_DEF_00054_hkIntegral a b g
      have hrew : ∑ k : Fin P.n, TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) g =
          ∑ t ∈ Finset.range P.n, (G (t + 1) - G t) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk1 : k.val + 1 < P.n + 1 := Nat.succ_lt_succ k.isLt
        have hk0 : k.val < P.n + 1 := Nat.lt_succ_of_lt k.isLt
        simp only [G, dif_pos hk1, dif_pos hk0]
        have haL : a ≤ P.leftPt k := (P.subset_Icc _ (P.pts_mem k.castSucc)).1
        have hLR : P.leftPt k ≤ P.rightPt k := le_of_lt (P.leftPt_lt_rightPt k)
        have hRb : P.rightPt k ≤ b := (P.subset_Icc _ (P.pts_mem k.succ)).2
        have hadd := TINT_PRO_00063_add_le
          (TINT_PRO_00063_subinterval hg le_rfl (le_trans haL hLR) hRb) haL hLR
        change TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) g =
          TINT_DEF_00054_hkIntegral a (P.rightPt k) g -
          TINT_DEF_00054_hkIntegral a (P.leftPt k) g
        linarith
      rw [hrew, Finset.sum_range_sub G P.n]
      simp only [G, dif_pos (Nat.lt_succ_self P.n), dif_pos (Nat.zero_lt_succ P.n)]
      have hlast : P.pts ⟨P.n, Nat.lt_succ_self P.n⟩ = b := P.pts_last
      have hfirst : P.pts ⟨0, Nat.zero_lt_succ P.n⟩ = a := P.pts_zero
      rw [hlast, hfirst, TINT_DEF_00054_hkIntegral_self, sub_zero]
    calc TINT_DEF_00011_partitionVar F P
        ≤ ∑ k : Fin P.n, TINT_DEF_00054_hkIntegral (P.leftPt k) (P.rightPt k) g :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = TINT_DEF_00054_hkIntegral a b g := htel
  have hth := TINT_THM_00072_abs_hk_iff_bv hab hf
  exact ⟨hth.1.mpr hbv, (hth.2.1.mp hbv).1, (hth.2.1.mp hbv).2⟩

/-- `TINT-PRO-00065` Parte (2) (`choice-use: none`): `max` y `min` de funciones en `ℋ𝒦([a, b])`
acotadas conjuntamente por debajo o por arriba por otra función `g ∈ ℋ𝒦([a, b])`. -/
theorem TINT_PRO_00065_lattice_max_min {a b : ℝ} (hab : a < b) {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : TINT_DEF_00054_HKIntegrable a b f₁)
    (hf₂ : TINT_DEF_00054_HKIntegrable a b f₂)
    (hg : TINT_DEF_00054_HKIntegrable a b g)
    (hbound : (∀ x ∈ Set.Icc a b, g x ≤ f₁ x ∧ g x ≤ f₂ x) ∨
              (∀ x ∈ Set.Icc a b, f₁ x ≤ g x ∧ f₂ x ≤ g x)) :
    TINT_DEF_00054_HKIntegrable a b (fun x => max (f₁ x) (f₂ x)) ∧
    TINT_DEF_00054_HKIntegrable a b (fun x => min (f₁ x) (f₂ x)) := by
  have habs_diff : TINT_DEF_00054_HKIntegrable a b (fun x => |f₁ x - f₂ x|) := by
    have hdiff_hk : TINT_DEF_00054_HKIntegrable a b (fun x => f₁ x - f₂ x) := by
      have h := TINT_PRO_00062_linearity (α := 1) (β := -1)
        (TINT_DEF_00054_hkIntegral_spec hf₁) (TINT_DEF_00054_hkIntegral_spec hf₂)
      exact ⟨_, by simpa [sub_eq_add_neg] using h⟩
    rcases hbound with hlo | hhi
    · have hsum_hk : TINT_DEF_00054_HKIntegrable a b (fun x => (f₁ x - g x) + (f₂ x - g x)) := by
        have h1 : TINT_DEF_00054_HasHKIntegral a b (fun x => 1 * f₁ x + (-1) * g x) _ :=
          TINT_PRO_00062_linearity (TINT_DEF_00054_hkIntegral_spec hf₁) (TINT_DEF_00054_hkIntegral_spec hg)
        have h2 : TINT_DEF_00054_HasHKIntegral a b (fun x => 1 * f₂ x + (-1) * g x) _ :=
          TINT_PRO_00062_linearity (TINT_DEF_00054_hkIntegral_spec hf₂) (TINT_DEF_00054_hkIntegral_spec hg)
        have h3 := TINT_PRO_00062_linearity (α := 1) (β := 1) h1 h2
        exact ⟨_, by simpa [sub_eq_add_neg] using h3⟩
      refine (TINT_PRO_00065_comparison hab hdiff_hk hsum_hk ?_).1
      intro x hx
      have ⟨h1, h2⟩ := hlo x hx
      rw [abs_le]; constructor <;> linarith
    · have hsum_hk : TINT_DEF_00054_HKIntegrable a b (fun x => (g x - f₁ x) + (g x - f₂ x)) := by
        have h1 : TINT_DEF_00054_HasHKIntegral a b (fun x => 1 * g x + (-1) * f₁ x) _ :=
          TINT_PRO_00062_linearity (TINT_DEF_00054_hkIntegral_spec hg) (TINT_DEF_00054_hkIntegral_spec hf₁)
        have h2 : TINT_DEF_00054_HasHKIntegral a b (fun x => 1 * g x + (-1) * f₂ x) _ :=
          TINT_PRO_00062_linearity (TINT_DEF_00054_hkIntegral_spec hg) (TINT_DEF_00054_hkIntegral_spec hf₂)
        have h3 := TINT_PRO_00062_linearity (α := 1) (β := 1) h1 h2
        exact ⟨_, by simpa [sub_eq_add_neg] using h3⟩
      refine (TINT_PRO_00065_comparison hab hdiff_hk hsum_hk ?_).1
      intro x hx
      have ⟨h1, h2⟩ := hhi x hx
      rw [abs_le]; constructor <;> linarith
  have hsum12 : TINT_DEF_00054_HKIntegrable a b (fun x => f₁ x + f₂ x) := by
    have h := TINT_PRO_00062_linearity (α := 1) (β := 1)
      (TINT_DEF_00054_hkIntegral_spec hf₁) (TINT_DEF_00054_hkIntegral_spec hf₂)
    exact ⟨_, by simpa using h⟩
  have hmax_eq : (fun x => max (f₁ x) (f₂ x)) =
      fun x => (1 / 2 : ℝ) * (f₁ x + f₂ x) + (1 / 2 : ℝ) * |f₁ x - f₂ x| := by
    ext x
    rcases le_total (f₁ x) (f₂ x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  have hmin_eq : (fun x => min (f₁ x) (f₂ x)) =
      fun x => (1 / 2 : ℝ) * (f₁ x + f₂ x) + (-(1 / 2 : ℝ)) * |f₁ x - f₂ x| := by
    ext x
    rcases le_total (f₁ x) (f₂ x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  exact ⟨by rw [hmax_eq]; exact ⟨_, TINT_PRO_00062_linearity
            (TINT_DEF_00054_hkIntegral_spec hsum12) (TINT_DEF_00054_hkIntegral_spec habs_diff)⟩,
         by rw [hmin_eq]; exact ⟨_, TINT_PRO_00062_linearity
            (TINT_DEF_00054_hkIntegral_spec hsum12) (TINT_DEF_00054_hkIntegral_spec habs_diff)⟩⟩

/-- `TINT-PRO-00065` Parte (3) (`choice-use: none`): `ℋ𝒦_abs([a, b])` es un retículo vectorial
real y `f ↦ ℋ𝒦∫_a^b |f|` es una seminorma sobre él. -/
theorem TINT_PRO_00065_hkAbs_vector_lattice_seminorm {a b : ℝ} (hab : a < b) :
    let H := TINT_PRO_00065_HKAbs a b
    let p : (ℝ → ℝ) → ℝ := fun f => TINT_DEF_00054_hkIntegral a b (fun x => |f x|)
    (fun _ => 0) ∈ H ∧
    (∀ f₁ ∈ H, ∀ f₂ ∈ H, ∀ α β : ℝ, (fun x => α * f₁ x + β * f₂ x) ∈ H) ∧
    (∀ f ∈ H, (fun x => |f x|) ∈ H) ∧
    (∀ f₁ ∈ H, ∀ f₂ ∈ H, (fun x => max (f₁ x) (f₂ x)) ∈ H ∧ (fun x => min (f₁ x) (f₂ x)) ∈ H) ∧
    (∀ f ∈ H, (fun x => max (f x) 0) ∈ H ∧ (fun x => max (-f x) 0) ∈ H) ∧
    (∀ f ∈ H, 0 ≤ p f) ∧
    (∀ f ∈ H, ∀ α : ℝ, p (fun x => α * f x) = |α| * p f) ∧
    (∀ f₁ ∈ H, ∀ f₂ ∈ H, p (fun x => f₁ x + f₂ x) ≤ p f₁ + p f₂) := by
  intro H p
  have hzero : (fun _ : ℝ => (0 : ℝ)) ∈ H := by
    have hz : TINT_DEF_00054_HKIntegrable a b (fun _ => 0) := ⟨0, TINT_PRO_00062_zero (le_of_lt hab)⟩
    exact ⟨hz, by simpa using hz⟩
  have hlin : ∀ f₁ ∈ H, ∀ f₂ ∈ H, ∀ α β : ℝ, (fun x => α * f₁ x + β * f₂ x) ∈ H := by
    rintro f₁ ⟨hf₁, ha₁⟩ f₂ ⟨hf₂, ha₂⟩ α β
    have hcomb : TINT_DEF_00054_HKIntegrable a b (fun x => α * f₁ x + β * f₂ x) :=
      ⟨_, TINT_PRO_00062_linearity (TINT_DEF_00054_hkIntegral_spec hf₁)
        (TINT_DEF_00054_hkIntegral_spec hf₂)⟩
    have hdom : TINT_DEF_00054_HKIntegrable a b (fun x => |α| * |f₁ x| + |β| * |f₂ x|) :=
      ⟨_, TINT_PRO_00062_linearity (TINT_DEF_00054_hkIntegral_spec ha₁)
        (TINT_DEF_00054_hkIntegral_spec ha₂)⟩
    refine ⟨hcomb, (TINT_PRO_00065_comparison hab hcomb hdom ?_).1⟩
    intro x _
    calc |α * f₁ x + β * f₂ x|
        ≤ |α * f₁ x| + |β * f₂ x| := abs_add_le _ _
      _ = |α| * |f₁ x| + |β| * |f₂ x| := by rw [abs_mul, abs_mul]
  have habs_mem : ∀ f ∈ H, (fun x => |f x|) ∈ H := by
    rintro f ⟨_, ha⟩
    exact ⟨ha, by simpa [abs_abs] using ha⟩
  have hmaxmin : ∀ f₁ ∈ H, ∀ f₂ ∈ H,
      (fun x => max (f₁ x) (f₂ x)) ∈ H ∧ (fun x => min (f₁ x) (f₂ x)) ∈ H := by
    rintro f₁ hf₁ f₂ hf₂
    have hdiff := hlin f₁ hf₁ f₂ hf₂ 1 (-1)
    have hsum := hlin f₁ hf₁ f₂ hf₂ 1 1
    have hmax_eq : (fun x => max (f₁ x) (f₂ x)) =
        fun x => (1 / 2 : ℝ) * (1 * f₁ x + 1 * f₂ x) + (1 / 2 : ℝ) * |1 * f₁ x + (-1) * f₂ x| := by
      ext x
      rcases le_total (f₁ x) (f₂ x) with h | h
      · have hab : |1 * f₁ x + (-1) * f₂ x| = f₂ x - f₁ x := by
          rw [show 1 * f₁ x + (-1) * f₂ x = f₁ x - f₂ x by ring, abs_of_nonpos (by linarith)]; ring
        rw [max_eq_right h, hab]; ring
      · have hab : |1 * f₁ x + (-1) * f₂ x| = f₁ x - f₂ x := by
          rw [show 1 * f₁ x + (-1) * f₂ x = f₁ x - f₂ x by ring, abs_of_nonneg (by linarith)]
        rw [max_eq_left h, hab]; ring
    have hmin_eq : (fun x => min (f₁ x) (f₂ x)) =
        fun x => (1 / 2 : ℝ) * (1 * f₁ x + 1 * f₂ x) + (-(1 / 2 : ℝ)) * |1 * f₁ x + (-1) * f₂ x| := by
      ext x
      rcases le_total (f₁ x) (f₂ x) with h | h
      · have hab : |1 * f₁ x + (-1) * f₂ x| = f₂ x - f₁ x := by
          rw [show 1 * f₁ x + (-1) * f₂ x = f₁ x - f₂ x by ring, abs_of_nonpos (by linarith)]; ring
        rw [min_eq_left h, hab]; ring
      · have hab : |1 * f₁ x + (-1) * f₂ x| = f₁ x - f₂ x := by
          rw [show 1 * f₁ x + (-1) * f₂ x = f₁ x - f₂ x by ring, abs_of_nonneg (by linarith)]
        rw [min_eq_right h, hab]; ring
    exact ⟨by rw [hmax_eq]; exact hlin _ hsum _ (habs_mem _ hdiff) _ _,
           by rw [hmin_eq]; exact hlin _ hsum _ (habs_mem _ hdiff) _ _⟩
  refine ⟨hzero, hlin, habs_mem, hmaxmin, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hneg : (fun x => -f x) ∈ H := by
      have := hlin f hf (fun _ => 0) hzero (-1) 0
      simpa using this
    exact ⟨(hmaxmin f hf _ hzero).1, (hmaxmin _ hneg _ hzero).1⟩
  · rintro f ⟨_, ha⟩
    have hz := TINT_PRO_00062_zero (le_of_lt hab)
    have hmono := TINT_PRO_00062_mono (le_of_lt hab) (fun x _ => abs_nonneg (f x)) ⟨0, hz⟩ ha
    rwa [TINT_DEF_00054_hkIntegral_eq hz] at hmono
  · rintro f ⟨_, ha⟩ α
    have hscale : TINT_DEF_00054_HasHKIntegral a b (fun x => |α * f x|) (|α| * p f) := by
      have h := TINT_PRO_00062_linearity (α := |α|) (β := 0)
        (TINT_DEF_00054_hkIntegral_spec ha) (TINT_PRO_00062_zero (le_of_lt hab))
      simpa [abs_mul, p] using h
    exact TINT_DEF_00054_hkIntegral_eq hscale
  · rintro f₁ ⟨hf₁, ha₁⟩ f₂ ⟨hf₂, ha₂⟩
    have hadd_mem := hlin f₁ ⟨hf₁, ha₁⟩ f₂ ⟨hf₂, ha₂⟩ 1 1
    have hdom_has : TINT_DEF_00054_HasHKIntegral a b (fun x => |f₁ x| + |f₂ x|) (p f₁ + p f₂) := by
      simpa [p] using TINT_PRO_00062_linearity (α := 1) (β := 1)
        (TINT_DEF_00054_hkIntegral_spec ha₁) (TINT_DEF_00054_hkIntegral_spec ha₂)
    have hmono := TINT_PRO_00062_mono (le_of_lt hab)
      (fun x _ => abs_add_le (f₁ x) (f₂ x))
      (by simpa using hadd_mem.2) ⟨_, hdom_has⟩
    simpa [p, TINT_DEF_00054_hkIntegral_eq hdom_has] using hmono

end TratadoIntegracion.Chapter14.AbsoluteHKLattice
