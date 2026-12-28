/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter12.ImproperLebesgue
import TratadoIntegracion.Chapter13.CousinGauge
import TratadoIntegracion.Chapter13.HKIntegralBasic
import TratadoIntegracion.Chapter14.AbsoluteHKLattice
import TratadoIntegracion.Chapter14.HKConvergenceLebesgue

/-!
# Capítulo 14 (§14.5) — El teorema de Hake (1921) y absorción de integrales impropias

Certificación formal de nivel `lean-structural` sobre `ℝ` (100 % `choice-use: AC_omega`,
cero `AC` pleno y cero `DC`) para los dos resultados de la Sección 14.5 del
*Tratado de integración* (`TINT-C14 v1.0.0`):

- `TINT-THM-00077` (`Teorema 14.5.1`, `AC_omega`): teorema de Hake en el extremo derecho
  `b⁻` y en el extremo izquierdo `a⁺`, demostrado con malla geométrica `c_k ↑ b`, corte
  finito en los nodos interiores y el lema de Henstock–Saks;
- `TINT-COR-00025` (`Corolario 14.5.2`, `AC_omega`): absorción automática de toda integral
  impropia de Lebesgue sobre un compacto `[a, b]` (en `b⁻`, en `a⁺` y con singularidad
  interior `c ∈ (a, b)`).

Aislamiento fundacional (`DQA-18`): cero importaciones directas del módulo de Vitali del Cap. 5.
-/

namespace TratadoIntegracion.Chapter14.HakeImproper

open Filter Topology
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter12.ImproperLebesgue
open TratadoIntegracion.Chapter13.CousinGauge
open TratadoIntegracion.Chapter13.HKIntegralBasic
open TratadoIntegracion.Chapter14.AbsoluteHKLattice
open TratadoIntegracion.Chapter14.HKConvergenceLebesgue

/-! ## Auxiliares: suma telescópica de integrales, reflexión de particiones y suma geométrica -/

/-- Suma telescópica de `hkIntegral` sobre los subintervalos de una partición. -/
private lemma partition_sum_hkIntegral {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable a b f) :
    ∑ i : Fin P.n, TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) f =
      TINT_DEF_00054_hkIntegral a b f := by
  let F : ℝ → ℝ := fun x => TINT_DEF_00054_hkIntegral a x f
  have hdiff : ∀ i : Fin P.n,
      TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) f =
        F (P.rightPt i) - F (P.leftPt i) := by
    intro i
    have hL := P.subset_Icc _ (P.pts_mem i.castSucc)
    have hR := P.subset_Icc _ (P.pts_mem i.succ)
    have hsub := TINT_PRO_00063_subinterval hf le_rfl hR.1 hR.2
    have hadd := TINT_PRO_00063_add_le hsub hL.1 (le_of_lt (P.leftPt_lt_rightPt i))
    dsimp only [F, TINT_DEF_00003_Partition.leftPt, TINT_DEF_00003_Partition.rightPt]; linarith
  simp_rw [hdiff]
  let g : ℕ → ℝ := fun k => if hk : k < P.n + 1 then F (P.pts ⟨k, hk⟩) else F b
  have hrew : ∑ i : Fin P.n, (F (P.rightPt i) - F (P.leftPt i)) =
      ∑ k ∈ Finset.range P.n, (g (k + 1) - g k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi1 : i.val + 1 < P.n + 1 := Nat.succ_lt_succ i.isLt
    have hi0 : i.val < P.n + 1 := Nat.lt_succ_of_lt i.isLt
    simp only [g, dif_pos hi1, dif_pos hi0, TINT_DEF_00003_Partition.rightPt,
      TINT_DEF_00003_Partition.leftPt]
    rfl
  rw [hrew, Finset.sum_range_sub g P.n]
  have hgn : g P.n = F b := by
    simp only [g, dif_pos (Nat.lt_succ_self P.n)]
    change F (P.pts (Fin.last P.n)) = F b
    rw [P.pts_last]
  have hg0 : g 0 = 0 := by
    simp only [g, dif_pos (Nat.zero_lt_succ P.n)]
    change F (P.pts 0) = 0
    rw [P.pts_zero]; exact TINT_DEF_00054_hkIntegral_self a f
  rw [hgn, hg0, sub_zero]

/-- Cota elemental de la suma geométrica `∑_{k < M} 1 / 2^(k + 4) < 1 / 8`. -/
private lemma geom_sum_div_pow_lt (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (k + 4) < 1 / 8 := by
  have hval : ∑ k ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (k + 4) =
      1 / 8 - 1 / (2 : ℝ) ^ (M + 3) := by
    induction M with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (2 : ℝ) ^ (m + 4) = 2 * (2 : ℝ) ^ (m + 3) := by
        rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]; ring
      rw [h1]
      have hp : (2 : ℝ) ^ (m + 3) ≠ 0 := by positivity
      field_simp [hp]; ring
  rw [hval]
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (M + 3) := by positivity
  linarith

/-- Subpartición etiquetada obtenida filtrando los subintervalos de una partición `P`
que caen dentro de un bloque `[u₀, v₀]`. -/
private noncomputable def filterPartitionToBlock {a b u₀ v₀ : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
    (S : Finset (Fin P.n))
    (hS : ∀ i ∈ S, u₀ ≤ P.leftPt i ∧ P.rightPt i ≤ v₀) :
    TINT_DEF_00053_TaggedSubpartition u₀ v₀ :=
  let eqv : Fin S.card ≃ { i : Fin P.n // i ∈ S } :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  { m := S.card
    u := fun j => P.leftPt (eqv j).1
    v := fun j => P.rightPt (eqv j).1
    ξ := fun j => tag.ξ (eqv j).1
    left_ge := fun j => (hS _ (eqv j).2).1
    lt_right := fun j => P.leftPt_lt_rightPt (eqv j).1
    right_le := fun j => (hS _ (eqv j).2).2
    tag_mem := fun j => tag.mem_sub (eqv j).1
    disjoint_Ioo := fun j₁ j₂ hne => by
      have hne' : (eqv j₁).1 ≠ (eqv j₂).1 := fun h => hne (eqv.injective (Subtype.ext h))
      exact partition_Ioo_disjoint P hne' }

private lemma filterPartitionToBlock_sum_err {a b u₀ v₀ : ℝ} {hab : a < b}
    (f : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
    (S : Finset (Fin P.n))
    (hS : ∀ i ∈ S, u₀ ≤ P.leftPt i ∧ P.rightPt i ≤ v₀) :
    let Q := filterPartitionToBlock P tag S hS
    (∑ j : Fin Q.m, (f (Q.ξ j) * (Q.v j - Q.u j) - TINT_DEF_00054_hkIntegral (Q.u j) (Q.v j) f)) =
      ∑ i ∈ S, (f (tag.ξ i) * P.width i - TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) f) := by
  intro Q
  let eqv : Fin S.card ≃ { i : Fin P.n // i ∈ S } :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let term : Fin P.n → ℝ := fun i =>
    f (tag.ξ i) * P.width i - TINT_DEF_00054_hkIntegral (P.leftPt i) (P.rightPt i) f
  change (∑ j : Fin S.card, term (eqv j).1) = ∑ i ∈ S, term i
  rw [Equiv.sum_comp eqv (fun x : { i : Fin P.n // i ∈ S } => term x.1)]
  exact Finset.sum_coe_sort S term

/-- Si `Q.nodes = P.nodes.image (fun x => s - x)`, entonces `Q.pts k = s - P.pts (Fin.rev k)`. -/
private lemma image_sub_partition_pts (s : ℝ) {u v u' v' : ℝ} {huv : u < v} {huv' : u' < v'}
    (P : TINT_DEF_00003_Partition u v huv) (Q : TINT_DEF_00003_Partition u' v' huv')
    (hnodes : Q.nodes = P.nodes.image (fun x => s - x)) :
    ∃ hn : Q.n = P.n, ∀ k : Fin (Q.n + 1),
      Q.pts k = s - P.pts (Fin.rev (k.cast (by rw [hn]))) := by
  have hn : Q.n = P.n := by
    unfold TINT_DEF_00003_Partition.n
    rw [hnodes, Finset.card_image_of_injective _ (fun x y h => by linarith)]
  refine ⟨hn, ?_⟩
  let e : Fin (Q.n + 1) ↪o ℝ :=
    ⟨⟨fun i => s - P.pts (Fin.rev (i.cast (by rw [hn]))),
      fun i j h => by
        have h1 : P.pts (Fin.rev (i.cast (by rw [hn]))) =
            P.pts (Fin.rev (j.cast (by rw [hn]))) := by linarith
        have h2 := Fin.rev_injective (P.pts_strictMono.injective h1)
        exact Fin.ext (by simpa using congrArg Fin.val h2)⟩,
      by
        intro i j
        simp only [Function.Embedding.coeFn_mk, sub_le_sub_iff_left,
          P.pts_strictMono.le_iff_le, Fin.le_def, Fin.val_rev, Fin.val_cast]
        have hi : i.val ≤ P.n := by omega
        have hj : j.val ≤ P.n := by omega
        omega⟩
  have hQcard : Q.nodes.card = Q.n + 1 := by
    unfold TINT_DEF_00003_Partition.n
    have h2 : 1 < Q.nodes.card := Finset.one_lt_card.mpr ⟨u', Q.left_mem, v', Q.right_mem, ne_of_lt huv'⟩
    omega
  have hmem_e : ∀ i : Fin (Q.n + 1), e i ∈ Q.nodes := by
    intro i
    rw [hnodes]
    exact Finset.mem_image.mpr ⟨P.pts (Fin.rev (i.cast (by rw [hn]))), P.pts_mem _, rfl⟩
  have huniq : (Q.nodes.orderEmbOfFin hQcard : Fin (Q.n + 1) → ℝ) = e :=
    (Finset.orderEmbOfFin_unique hQcard hmem_e e.strictMono).symm
  intro k
  change (Q.nodes.orderEmbOfFin hQcard : Fin (Q.n + 1) → ℝ) k = e k
  exact congrFun huniq k

/-- Invariancia de `HasHKIntegral` bajo reflexión `x ↦ s - x`. -/
private lemma hasHKIntegral_reflect (s : ℝ) {u v A : ℝ} (huv : u < v) {f : ℝ → ℝ} :
    TINT_DEF_00054_HasHKIntegral u v (fun x => f (s - x)) A ↔
      TINT_DEF_00054_HasHKIntegral (s - v) (s - u) f A := by
  have hdir : ∀ (u' v' : ℝ) (huv' : u' < v') (g : ℝ → ℝ),
      TINT_DEF_00054_HasHKIntegral u' v' (fun x => g (s - x)) A →
      TINT_DEF_00054_HasHKIntegral (s - v') (s - u') g A := by
    intro u' v' huv' g hg
    have hsub : s - v' < s - u' := by linarith
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos huv', dif_pos hsub] at hg ⊢
    intro ε hε
    obtain ⟨δ, hδ, hspec⟩ := hg ε hε
    let δ' : ℝ → ℝ := fun t => δ (s - t)
    have hδ' : TINT_DEF_00053_IsGauge (s - v') (s - u') δ' := fun t ht =>
      hδ (s - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨δ', hδ', fun P tag hfine => ?_⟩
    let P₀ : TINT_DEF_00003_Partition u' v' huv' :=
      { nodes := P.nodes.image (fun x => s - x)
        left_mem := Finset.mem_image.mpr ⟨s - u', P.right_mem, by ring⟩
        right_mem := Finset.mem_image.mpr ⟨s - v', P.left_mem, by ring⟩
        subset_Icc := fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          have hI := P.subset_Icc x hx
          exact ⟨by linarith [hI.2], by linarith [hI.1]⟩ }
    obtain ⟨hP0_n, hP0_pts⟩ := image_sub_partition_pts s P P₀ rfl
    have hP0_left : ∀ i : Fin P₀.n,
        P₀.leftPt i = s - P.rightPt (Fin.rev (i.cast hP0_n)) := by
      intro i
      dsimp only [TINT_DEF_00003_Partition.leftPt, TINT_DEF_00003_Partition.rightPt]
      rw [hP0_pts i.castSucc]
      congr 2; ext; simp only [Fin.val_rev, Fin.val_cast, Fin.val_castSucc, Fin.val_succ]; omega
    have hP0_right : ∀ i : Fin P₀.n,
        P₀.rightPt i = s - P.leftPt (Fin.rev (i.cast hP0_n)) := by
      intro i
      dsimp only [TINT_DEF_00003_Partition.leftPt, TINT_DEF_00003_Partition.rightPt]
      rw [hP0_pts i.succ]
      congr 2; ext; simp only [Fin.val_rev, Fin.val_cast, Fin.val_castSucc, Fin.val_succ]; omega
    let tag₀ : TINT_DEF_00003_Tag P₀ :=
      { ξ := fun i => s - tag.ξ (Fin.rev (i.cast hP0_n))
        mem_sub := fun i => by
          rw [hP0_left i, hP0_right i]
          have hm := tag.mem_sub (Fin.rev (i.cast hP0_n))
          exact ⟨by linarith [hm.2], by linarith [hm.1]⟩ }
    have hfine₀ : TINT_DEF_00053_IsDeltaFine δ P₀ tag₀ := by
      intro i
      rw [hP0_left i, hP0_right i]
      dsimp only [tag₀]
      have hf := hfine (Fin.rev (i.cast hP0_n))
      dsimp only [δ'] at hf
      exact ⟨by linarith [hf.2], by linarith [hf.1]⟩
    have hsum_eq : TINT_DEF_00003_riemannSum (fun x => g (s - x)) P₀ tag₀ =
        TINT_DEF_00003_riemannSum g P tag := by
      unfold TINT_DEF_00003_riemannSum
      let eqv : Fin P₀.n ≃ Fin P.n := (Fin.castOrderIso hP0_n).toEquiv.trans Fin.revPerm
      have hterm : ∀ i : Fin P₀.n,
          g (s - tag₀.ξ i) * P₀.width i = g (tag.ξ (eqv i)) * P.width (eqv i) := by
        intro i
        dsimp only [tag₀, TINT_DEF_00003_Partition.width, eqv]
        rw [hP0_left i, hP0_right i]
        have hsub_eq : s - (s - tag.ξ (Fin.rev (i.cast hP0_n))) = tag.ξ (Fin.rev (i.cast hP0_n)) := by ring
        have hw_eq : (s - P.leftPt (Fin.rev (i.cast hP0_n))) - (s - P.rightPt (Fin.rev (i.cast hP0_n))) =
            P.rightPt (Fin.rev (i.cast hP0_n)) - P.leftPt (Fin.rev (i.cast hP0_n)) := by ring
        rw [hsub_eq, hw_eq]; rfl
      simp_rw [hterm]
      exact Equiv.sum_comp eqv (fun j => g (tag.ξ j) * P.width j)
    rw [← hsum_eq]
    exact hspec P₀ tag₀ hfine₀
  constructor
  · exact hdir u v huv f
  · intro h
    have h2 := hdir (s - v) (s - u) (by linarith) (fun x => f (s - x))
      (by
        have hfn : (fun x => f (s - (s - x))) = f := funext fun x => by ring_nf
        rwa [hfn])
    have hl : s - (s - u) = u := by ring
    have hr : s - (s - v) = v := by ring
    rwa [hl, hr] at h2

lemma hkIntegrable_reflect_iff (s : ℝ) {u v : ℝ} (huv : u < v) (f : ℝ → ℝ) :
    TINT_DEF_00054_HKIntegrable u v (fun x => f (s - x)) ↔
      TINT_DEF_00054_HKIntegrable (s - v) (s - u) f :=
  ⟨fun ⟨A, hA⟩ => ⟨A, (hasHKIntegral_reflect s huv).mp hA⟩,
   fun ⟨A, hA⟩ => ⟨A, (hasHKIntegral_reflect s huv).mpr hA⟩⟩

lemma hkIntegral_reflect_eq (s : ℝ) {u v : ℝ} (huv : u < v) {f : ℝ → ℝ}
    (hf : TINT_DEF_00054_HKIntegrable (s - v) (s - u) f) :
    TINT_DEF_00054_hkIntegral u v (fun x => f (s - x)) =
      TINT_DEF_00054_hkIntegral (s - v) (s - u) f := by
  have hspec := (hasHKIntegral_reflect s huv).mpr (TINT_DEF_00054_hkIntegral_spec hf)
  exact TINT_DEF_00054_hkIntegral_eq hspec

/-! ## `TINT-THM-00077` — Teorema 14.5.1: Teorema de Hake (1921) (`AC_omega`) -/

/-- `TINT-THM-00077` Parte (1) (`choice-use: AC_omega`): Teorema de Hake en el extremo
derecho `b⁻`: `f ∈ ℋ𝒦([a, b])` con valor `I` si y solo si `f ∈ ℋ𝒦([a, c])` para todo
`c ∈ (a, b)` y `ℋ𝒦∫_a^c f → I` cuando `c → b⁻`. -/
theorem TINT_THM_00077_hake_right {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (I : ℝ) :
    (TINT_DEF_00054_HKIntegrable a b f ∧ TINT_DEF_00054_hkIntegral a b f = I) ↔
      (∀ c ∈ Set.Ioo a b, TINT_DEF_00054_HKIntegrable a c f) ∧
      Tendsto (fun c => TINT_DEF_00054_hkIntegral a c f) (𝓝[<] b) (𝓝 I) := by
  classical
  constructor
  · rintro ⟨hf, rfl⟩
    refine ⟨fun c hc => TINT_PRO_00063_subinterval hf le_rfl (le_of_lt hc.1) (le_of_lt hc.2), ?_⟩
    have hcont := (TINT_THM_00069_indef_continuous_and_ftc1_cont hab hf).1 b ⟨le_of_lt hab, le_rfl⟩
    have hnhds : 𝓝[<] b ≤ 𝓝[Set.Icc a b] b := by
      rw [nhdsWithin_le_iff]
      have hIoi : Set.Ioi a ∈ 𝓝 b := isOpen_Ioi.mem_nhds hab
      have h1 : Set.Ioi a ∩ Set.Iio b ∈ 𝓝[<] b :=
        Filter.inter_mem (nhdsWithin_le_nhds hIoi) self_mem_nhdsWithin
      exact Filter.mem_of_superset h1 fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    exact hcont.mono_left hnhds
  · rintro ⟨hsub, htend⟩
    suffices hHas : TINT_DEF_00054_HasHKIntegral a b f I by
      exact ⟨⟨I, hHas⟩, TINT_DEF_00054_hkIntegral_eq hHas⟩
    simp only [TINT_DEF_00054_HasHKIntegral, dif_pos hab]
    intro ε hε
    -- Malla geométrica c k = b - (b - a) / 2^k ↑ b
    let c : ℕ → ℝ := fun k => b - (b - a) / (2 : ℝ) ^ k
    have hc0 : c 0 = a := by dsimp only [c]; simp
    have hba : 0 < b - a := sub_pos.mpr hab
    have hc_lt_b : ∀ k : ℕ, c k < b := fun k => by
      dsimp only [c]; have : (0 : ℝ) < (b - a) / (2 : ℝ) ^ k := by positivity
      linarith
    have hc_strict : StrictMono c := strictMono_nat_of_lt_succ fun k => by
      dsimp only [c]
      have h1 : (b - a) / (2 : ℝ) ^ (k + 1) < (b - a) / (2 : ℝ) ^ k := by
        rw [pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h2 : (b - a) / ((2 : ℝ) ^ k * 2) = ((b - a) / (2 : ℝ) ^ k) / 2 := by ring
        rw [h2]; linarith [div_pos hba hpos]
      linarith
    have hc_ge_a : ∀ k : ℕ, a ≤ c k := fun k => hc0 ▸ hc_strict.monotone (Nat.zero_le k)
    have hc_gt_a : ∀ k : ℕ, 1 ≤ k → a < c k := fun k hk =>
      hc0 ▸ hc_strict (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    -- Elección de N ≥ 1 tal que |hkIntegral a x f - I| < ε / 4 en [c N, b)
    obtain ⟨ρ, hρ, hρ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (ε / 4) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / ρ)
    let N : ℕ := max N₀ 1
    have hN_ge1 : 1 ≤ N := le_max_right N₀ 1
    have hcN_close : ∀ x : ℝ, c N ≤ x → x < b →
        |TINT_DEF_00054_hkIntegral a x f - I| < ε / 4 := by
      intro x hx1 hx2
      have hdist : dist x b < ρ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx2)]
        have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
        have hN₀_le : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N₀ 1
        have hgt : (b - a) / ρ < (2 : ℝ) ^ N := lt_of_lt_of_le hN₀ (le_trans hN₀_le (le_of_lt hpow))
        have hdiv : (b - a) / (2 : ℝ) ^ N < ρ := by
          rw [div_lt_iff₀ (by positivity)]
          have hmul := (div_lt_iff₀ hρ).mp hgt
          linarith
        dsimp only [c] at hx1; linarith
      have hres := hρ_spec hx2 hdist
      rwa [Real.dist_eq] at hres
    -- Elección numerable (AC_omega) de calibres δk en cada bloque [c k, c (k + 1)]
    have hex_δk : ∀ k : ℕ, ∃ δ_k : ℝ → ℝ,
        TINT_DEF_00053_IsGauge (c k) (c (k + 1)) δ_k ∧
        ∀ (P : TINT_DEF_00003_Partition (c k) (c (k + 1)) (hc_strict (Nat.lt_succ_self k)))
          (tag : TINT_DEF_00003_Tag P),
          TINT_DEF_00053_IsDeltaFine δ_k P tag →
          |TINT_DEF_00003_riemannSum f P tag -
            TINT_DEF_00054_hkIntegral (c k) (c (k + 1)) f| < ε / (2 : ℝ) ^ (k + 4) := by
      intro k
      have hk_int : TINT_DEF_00054_HKIntegrable (c k) (c (k + 1)) f :=
        TINT_PRO_00063_subinterval (hsub (c (k + 1)) ⟨hc_gt_a (k + 1) (by omega), hc_lt_b (k + 1)⟩)
          (hc_ge_a k) (le_of_lt (hc_strict (Nat.lt_succ_self k))) le_rfl
      have hspec := TINT_DEF_00054_hkIntegral_spec hk_int
      simp only [TINT_DEF_00054_HasHKIntegral, dif_pos (hc_strict (Nat.lt_succ_self k))] at hspec
      exact hspec (ε / (2 : ℝ) ^ (k + 4)) (by positivity)
    choose δk hδk_gauge hδk_spec using hex_δk
    -- Para cada t ∈ (a, b), existe un mínimo k con t ≤ c (k + 1)
    have hex_blk : ∀ t : ℝ, t < b → ∃ k : ℕ, t ≤ c (k + 1) := by
      intro t ht
      obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / (b - t))
      refine ⟨m, ?_⟩
      dsimp only [c]
      have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
        have h1 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
        have h2 : (2 : ℝ) ^ m < (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
        linarith
      have hgt : (b - a) / (b - t) < (2 : ℝ) ^ (m + 1) := lt_trans hm hpow
      have hdiv : (b - a) / (2 : ℝ) ^ (m + 1) < b - t := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (sub_pos.mpr ht)).mp hgt; linarith
      linarith
    -- Calibre global δ en [a, b]
    let δ : ℝ → ℝ := fun t =>
      if t = b then
        min (b - c N) (ε / (4 * (|f b| + 1)))
      else if t = a then
        min (δk 0 a) (c 1 - a)
      else if ht : a < t ∧ t < b then
        let k := Nat.find (hex_blk t ht.2)
        if t = c (k + 1) then
          min (min (δk k t) (δk (k + 1) t)) (min (t - c k) (c (k + 2) - t))
        else
          min (δk k t) (min (t - c k) (c (k + 1) - t))
      else 1
    -- Propiedades del índice k = Nat.find (hex_blk t ht.2) para t ∈ (a, b)
    have hblk_spec : ∀ t : ℝ, (ht : a < t ∧ t < b) →
        let k := Nat.find (hex_blk t ht.2)
        c k < t ∧ t ≤ c (k + 1) := by
      intro t ht k
      refine ⟨?_, Nat.find_spec (hex_blk t ht.2)⟩
      cases hk : k with
      | zero => rw [hc0]; exact ht.1
      | succ k' =>
        have hmin := Nat.find_min (hex_blk t ht.2) (m := k') (by omega)
        exact lt_of_not_ge hmin
    have hδ_gauge : TINT_DEF_00053_IsGauge a b δ := by
      intro t ht
      dsimp only [δ]
      split_ifs with htb hta hab_t htc
      · exact lt_min (sub_pos.mpr (hc_lt_b N)) (by positivity)
      · exact lt_min (hδk_gauge 0 a ⟨by rw [hc0], le_of_lt (hc_gt_a 1 le_rfl)⟩)
          (sub_pos.mpr (hc_gt_a 1 le_rfl))
      · set k := Nat.find (hex_blk t hab_t.2)
        have hsp := hblk_spec t hab_t
        have h1 : 0 < δk k t := hδk_gauge k t ⟨le_of_lt hsp.1, hsp.2⟩
        have h2 : 0 < δk (k + 1) t :=
          hδk_gauge (k + 1) t ⟨by rw [htc], by rw [htc]; exact le_of_lt (hc_strict (Nat.lt_succ_self (k + 1)))⟩
        have h3 : 0 < t - c k := sub_pos.mpr hsp.1
        have h4 : 0 < c (k + 2) - t := sub_pos.mpr (by rw [htc]; exact hc_strict (Nat.lt_succ_self (k + 1)))
        exact lt_min (lt_min h1 h2) (lt_min h3 h4)
      · set k := Nat.find (hex_blk t hab_t.2)
        have hsp := hblk_spec t hab_t
        have h1 : 0 < δk k t := hδk_gauge k t ⟨le_of_lt hsp.1, hsp.2⟩
        have h2 : 0 < t - c k := sub_pos.mpr hsp.1
        have h3 : 0 < c (k + 1) - t := sub_pos.mpr (lt_of_le_of_ne hsp.2 htc)
        exact lt_min h1 (lt_min h2 h3)
      · exact zero_lt_one
    -- Propiedad 1: para todo t ∈ [a, b), t + δ t < b
    have hδ_lt_b : ∀ t : ℝ, a ≤ t → t < b → t + δ t < b := by
      intro t hta htb
      dsimp only [δ]
      rw [if_neg (ne_of_lt htb)]
      by_cases hteq : t = a
      · rw [if_pos hteq]
        have hle : min (δk 0 a) (c 1 - a) ≤ c 1 - a := min_le_right _ _
        linarith [hc_lt_b 1]
      · rw [if_neg hteq]
        have hab_t : a < t ∧ t < b := ⟨lt_of_le_of_ne hta (Ne.symm hteq), htb⟩
        rw [dif_pos hab_t]
        set k := Nat.find (hex_blk t hab_t.2)
        split_ifs with htc
        · have hle : min (min (δk k t) (δk (k + 1) t)) (min (t - c k) (c (k + 2) - t)) ≤ c (k + 2) - t :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          linarith [hc_lt_b (k + 2)]
        · have hle : min (δk k t) (min (t - c k) (c (k + 1) - t)) ≤ c (k + 1) - t :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          linarith [hc_lt_b (k + 1)]
    -- Propiedad 2: anclaje en todo c m (m ≥ 1) para todo t ∈ [a, b) \ {c m}
    have hδ_anchor : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, a ≤ t → t < b → t ≠ c m →
        δ t ≤ |t - c m| := by
      intro m hm t hta htb hne
      dsimp only [δ]
      rw [if_neg (ne_of_lt htb)]
      by_cases hteq : t = a
      · rw [if_pos hteq]
        have hle1 : min (δk 0 a) (c 1 - a) ≤ c 1 - a := min_le_right _ _
        have hcm : c 1 ≤ c m := hc_strict.monotone hm
        rw [hteq, abs_of_neg (by linarith [hc_gt_a m hm])]
        linarith
      · rw [if_neg hteq]
        have hab_t : a < t ∧ t < b := ⟨lt_of_le_of_ne hta (Ne.symm hteq), htb⟩
        rw [dif_pos hab_t]
        set k := Nat.find (hex_blk t hab_t.2)
        have hsp := hblk_spec t hab_t
        split_ifs with htc
        · have hleL : min (min (δk k t) (δk (k + 1) t)) (min (t - c k) (c (k + 2) - t)) ≤ t - c k :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hleR : min (min (δk k t) (δk (k + 1) t)) (min (t - c k) (c (k + 2) - t)) ≤ c (k + 2) - t :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          have hmne : m ≠ k + 1 := fun h => hne (by rw [htc, h])
          rcases lt_or_gt_of_ne hmne with hlt | hgt
          · have hcm : c m ≤ c k := hc_strict.monotone (by omega)
            rw [abs_of_pos (by linarith [hsp.1])]; linarith
          · have hcm : c (k + 2) ≤ c m := hc_strict.monotone (by omega)
            rw [abs_of_neg (by rw [htc]; linarith [hc_strict (by omega : k + 1 < m)])]; linarith
        · have hleL : min (δk k t) (min (t - c k) (c (k + 1) - t)) ≤ t - c k :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hleR : min (δk k t) (min (t - c k) (c (k + 1) - t)) ≤ c (k + 1) - t :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          by_cases hmk : m ≤ k
          · have hcm : c m ≤ c k := hc_strict.monotone hmk
            rw [abs_of_pos (by linarith [hsp.1])]; linarith
          · have hcm : c (k + 1) ≤ c m := hc_strict.monotone (by omega)
            have hlt_t : t < c (k + 1) := lt_of_le_of_ne hsp.2 htc
            rw [abs_of_neg (by linarith)]; linarith
    -- Propiedad 3: en cada bloque [c m, c (m + 1)], δ t ≤ δk m t
    have hδ_le_δk : ∀ m : ℕ, ∀ t ∈ Set.Icc (c m) (c (m + 1)), δ t ≤ δk m t := by
      intro m t ht
      have htb : t < b := lt_of_le_of_lt ht.2 (hc_lt_b (m + 1))
      dsimp only [δ]
      rw [if_neg (ne_of_lt htb)]
      by_cases hteq : t = a
      · rw [if_pos hteq]
        have hm0 : m = 0 := by
          by_contra hne
          have := hc_gt_a m (by omega)
          linarith [ht.1]
        subst hm0; subst hteq; exact min_le_left _ _
      · rw [if_neg hteq]
        have hab_t : a < t ∧ t < b := ⟨lt_of_le_of_ne (le_trans (hc_ge_a m) ht.1) (Ne.symm hteq), htb⟩
        rw [dif_pos hab_t]
        set k := Nat.find (hex_blk t hab_t.2)
        have hsp := hblk_spec t hab_t
        split_ifs with htc
        · have hm_eq : m = k ∨ m = k + 1 := by
            have h1 : m ≤ k + 1 := by
              by_contra hgt; push Not at hgt
              have := hc_strict hgt; linarith [ht.1, htc]
            have h2 : k ≤ m := by
              by_contra hlt; push Not at hlt
              have := hc_strict (show m + 1 ≤ k + 1 by omega)
              have hle : c (m + 1) ≤ c k := hc_strict.monotone (by omega)
              linarith [ht.2, hsp.1]
            omega
          rcases hm_eq with rfl | rfl
          · exact le_trans (min_le_left _ _) (min_le_left _ _)
          · exact le_trans (min_le_left _ _) (min_le_right _ _)
        · have hlt_t : t < c (k + 1) := lt_of_le_of_ne hsp.2 htc
          have hm_eq : m = k := by
            have h1 : m ≤ k := by
              by_contra hgt; push Not at hgt
              have hle : c (k + 1) ≤ c m := hc_strict.monotone (by omega)
              linarith [ht.1]
            have h2 : k ≤ m := by
              by_contra hlt; push Not at hlt
              have hle : c (m + 1) ≤ c k := hc_strict.monotone (by omega)
              linarith [ht.2, hsp.1]
            omega
          subst hm_eq; exact min_le_left _ _
    -- Verificación sobre toda partición δ-fina (P, tag) de [a, b]
    refine ⟨δ, hδ_gauge, fun P tag hfine => ?_⟩
    let iLast : Fin P.n := ⟨P.n - 1, by have := P.n_pos; omega⟩
    have hiLast_R : P.rightPt iLast = b := by
      dsimp only [TINT_DEF_00003_Partition.rightPt]
      have : iLast.succ = Fin.last P.n := Fin.ext (by simp [iLast]; have := P.n_pos; omega)
      rw [this, P.pts_last]
    have htagLast_eq : tag.ξ iLast = b := by
      by_contra hne
      have htI := P.subinterval_subset_Icc iLast (tag.mem_sub iLast)
      have hlt_b : tag.ξ iLast < b := lt_of_le_of_ne htI.2 hne
      have h1 := hδ_lt_b (tag.ξ iLast) htI.1 hlt_b
      have h2 := (hfine iLast).2
      rw [hiLast_R] at h2; linarith
    let uLast : ℝ := P.leftPt iLast
    have huLast_lt_b : uLast < b := by rw [← hiLast_R]; exact P.leftPt_lt_rightPt iLast
    have hδb_eq : δ b = min (b - c N) (ε / (4 * (|f b| + 1))) := by
      dsimp only [δ]; rw [if_pos rfl]
    have huLast_gt_cN : c N < uLast := by
      have h1 := (hfine iLast).1
      rw [htagLast_eq, hδb_eq] at h1
      have hle : min (b - c N) (ε / (4 * (|f b| + 1))) ≤ b - c N := min_le_left _ _
      dsimp only [uLast]; linarith
    have ha_lt_uLast : a < uLast := lt_trans (hc_gt_a N hN_ge1) huLast_gt_cN
    -- Cotas del último subintervalo [uLast, b]
    have hlast_term : |f b * (b - uLast)| < ε / 4 := by
      have h1 := (hfine iLast).1
      rw [htagLast_eq, hδb_eq] at h1
      have hbu_lt : b - uLast < ε / (4 * (|f b| + 1)) := by
        have hle : min (b - c N) (ε / (4 * (|f b| + 1))) ≤ ε / (4 * (|f b| + 1)) := min_le_right _ _
        dsimp only [uLast]; linarith
      rw [abs_mul, abs_of_pos (sub_pos.mpr huLast_lt_b)]
      calc |f b| * (b - uLast)
          ≤ |f b| * (ε / (4 * (|f b| + 1))) := mul_le_mul_of_nonneg_left (le_of_lt hbu_lt) (abs_nonneg _)
        _ < (|f b| + 1) * (ε / (4 * (|f b| + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 4 := by field_simp [show |f b| + 1 ≠ 0 by positivity]
    have htail_I : |TINT_DEF_00054_hkIntegral a uLast f - I| < ε / 4 :=
      hcN_close uLast (le_of_lt huLast_gt_cN) huLast_lt_b
    -- Escisión de (P, tag) en el nodo uLast ∈ P.nodes
    have huLast_mem : uLast ∈ P.nodes := P.pts_mem iLast.castSucc
    obtain ⟨tag₁, tag₂, hsplit_fine, hsplit_sum⟩ := splitAtNode_spec ha_lt_uLast huLast_lt_b P tag huLast_mem
    let P₁ := TINT_LEM_00003_restrictLeft ha_lt_uLast P huLast_mem
    let P₂ := TINT_LEM_00003_restrictRight huLast_lt_b P huLast_mem
    have hP2_sum : TINT_DEF_00003_riemannSum f P₂ tag₂ = f b * (b - uLast) := by
      -- P₂ tiene únicamente el nodo uLast y b, pues no hay nodos de P entre uLast y b
      have hP2_nodes : P₂.nodes = {uLast, b} := by
        ext x
        simp only [P₂, TINT_LEM_00003_restrictRight, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hxP, hxu⟩
          obtain ⟨r, rfl⟩ := P.exists_pts_eq hxP
          have hge : iLast.castSucc ≤ r := P.pts_strictMono.le_iff_le.mp hxu
          have hrv : r.val = P.n - 1 ∨ r.val = P.n := by
            have := r.isLt; have := P.n_pos; change iLast.val ≤ r.val at hge; dsimp only [iLast] at hge; omega
          rcases hrv with h1 | h2
          · left; have : r = iLast.castSucc := Fin.ext (by simp [iLast, h1]); rw [this]; rfl
          · right; have : r = Fin.last P.n := Fin.ext (by simp [h2]); rw [this, P.pts_last]
        · rintro (rfl | rfl)
          · exact ⟨huLast_mem, le_rfl⟩
          · exact ⟨P.right_mem, le_of_lt huLast_lt_b⟩
      have hP2_n : P₂.n = 1 := by
        unfold TINT_DEF_00003_Partition.n; rw [hP2_nodes, Finset.card_pair (ne_of_lt huLast_lt_b)]
      have hsum_P2 : TINT_DEF_00003_riemannSum f P₂ tag₂ =
          f (tag₂.ξ ⟨0, P₂.n_pos⟩) * P₂.width ⟨0, P₂.n_pos⟩ := by
        unfold TINT_DEF_00003_riemannSum
        rw [Finset.sum_eq_single ⟨0, P₂.n_pos⟩]
        · intro j _ hne; exfalso; apply hne; ext; have := j.isLt; omega
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum_P2]
      have hL0 : P₂.leftPt ⟨0, P₂.n_pos⟩ = uLast := by
        dsimp only [TINT_DEF_00003_Partition.leftPt]
        change P₂.pts 0 = uLast; exact P₂.pts_zero
      have hR0 : P₂.rightPt ⟨0, P₂.n_pos⟩ = b := by
        dsimp only [TINT_DEF_00003_Partition.rightPt]
        have : (⟨0, P₂.n_pos⟩ : Fin P₂.n).succ = Fin.last P₂.n := Fin.ext (by simp [hP2_n])
        rw [this, P₂.pts_last]
      have htag2_eq : tag₂.ξ ⟨0, P₂.n_pos⟩ = b := by
        have hf2 := (hsplit_fine δ hfine).2 ⟨0, P₂.n_pos⟩
        rw [hR0] at hf2
        by_contra hne
        have ht2_mem := tag₂.mem_sub ⟨0, P₂.n_pos⟩
        rw [hL0, hR0] at ht2_mem
        have hlt_b : tag₂.ξ ⟨0, P₂.n_pos⟩ < b := lt_of_le_of_ne ht2_mem.2 hne
        have := hδ_lt_b (tag₂.ξ ⟨0, P₂.n_pos⟩) (le_trans (le_of_lt ha_lt_uLast) ht2_mem.1) hlt_b
        linarith [hf2.2]
      rw [htag2_eq]; unfold TINT_DEF_00003_Partition.width; rw [hL0, hR0]
    -- Corte de (P₁, tag₁) en todos los nodos interiores c 1, ..., c (M - 1) en (a, uLast)
    let M : ℕ := Nat.find (hex_blk uLast huLast_lt_b) + 1
    have hM_ge1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
    have huLast_le_cM : uLast ≤ c M := Nat.find_spec (hex_blk uLast huLast_lt_b)
    have hcM1_lt_uLast : c (M - 1) < uLast := by
      have hsp := hblk_spec uLast ⟨ha_lt_uLast, huLast_lt_b⟩
      simpa [M] using hsp.1
    let T : Finset ℝ := (Finset.Ico 1 M).image c
    have hTint : ∀ y ∈ T, a < y ∧ y < uLast := by
      intro y hy
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_Ico] at hm
      exact ⟨hc_gt_a m hm.1, lt_of_le_of_lt (hc_strict.monotone (by omega : m ≤ M - 1)) hcM1_lt_uLast⟩
    have hTanc : ∀ y ∈ T, ∀ t ∈ Set.Icc a uLast, t ≠ y → δ t ≤ |t - y| := by
      intro y hy t ht hne
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_Ico] at hm
      exact hδ_anchor m hm.1 t ht.1 (lt_of_le_of_lt ht.2 huLast_lt_b) hne
    obtain ⟨P₁', tag₁', hfine₁', hTsub, hsum₁'⟩ :=
      refine_at_finset_nodes T f hTint hTanc P₁ tag₁ (hsplit_fine δ hfine).1
    -- Cada subintervalo de P₁' cae dentro de un único bloque [c k, c (k + 1)] (k < M)
    have hblk_of_sub : ∀ i : Fin P₁'.n, ∃ k : Fin M,
        c k.val ≤ P₁'.leftPt i ∧ P₁'.rightPt i ≤ c (k.val + 1) := by
      intro i
      have hR_le : P₁'.rightPt i ≤ c M :=
        le_trans (P₁'.subset_Icc _ (P₁'.pts_mem i.succ)).2 huLast_le_cM
      have hR_lt_b : P₁'.rightPt i < b :=
        lt_of_le_of_lt (P₁'.subset_Icc _ (P₁'.pts_mem i.succ)).2 huLast_lt_b
      have hL_ge_a : a ≤ P₁'.leftPt i := (P₁'.subset_Icc _ (P₁'.pts_mem i.castSucc)).1
      have hR_gt_a : a < P₁'.rightPt i := lt_of_le_of_lt hL_ge_a (P₁'.leftPt_lt_rightPt i)
      let k₀ := Nat.find (hex_blk (P₁'.rightPt i) hR_lt_b)
      have hk₀_spec := hblk_spec (P₁'.rightPt i) ⟨hR_gt_a, hR_lt_b⟩
      have hk₀_lt_M : k₀ < M := by
        by_contra hge; push Not at hge
        have hle : c M ≤ c k₀ := hc_strict.monotone hge
        linarith [hk₀_spec.1, hR_le]
      refine ⟨⟨k₀, hk₀_lt_M⟩, ?_, hk₀_spec.2⟩
      by_cases hk0 : k₀ = 0
      · dsimp only; rw [hk0, hc0]; exact hL_ge_a
      · have hck_mem : c k₀ ∈ P₁'.nodes :=
          hTsub (c k₀) (Finset.mem_image.mpr ⟨k₀, Finset.mem_Ico.mpr ⟨by omega, hk₀_lt_M⟩, rfl⟩)
        by_contra hlt; push Not at hlt
        exact P₁'.no_node_strictly_between i hck_mem ⟨hlt, hk₀_spec.1⟩
    choose blk hblk_L hblk_R using hblk_of_sub
    -- Suma de errores sobre P₁' acotada por Henstock–Saks bloque por bloque
    have hP1'_err :
        |TINT_DEF_00003_riemannSum f P₁' tag₁' - TINT_DEF_00054_hkIntegral a uLast f| < ε / 4 := by
      have hf_uLast := hsub uLast ⟨ha_lt_uLast, huLast_lt_b⟩
      rw [← partition_sum_hkIntegral P₁' hf_uLast]
      unfold TINT_DEF_00003_riemannSum
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hblk_est : ∀ k : Fin M,
          |∑ i ∈ Finset.univ.filter (fun i : Fin P₁'.n => blk i = k),
            (f (tag₁'.ξ i) * P₁'.width i - TINT_DEF_00054_hkIntegral (P₁'.leftPt i) (P₁'.rightPt i) f)| ≤
            ε / (2 : ℝ) ^ (k.val + 4) := by
        intro k
        let Sk := Finset.univ.filter (fun i : Fin P₁'.n => blk i = k)
        have hSk : ∀ i ∈ Sk, c k.val ≤ P₁'.leftPt i ∧ P₁'.rightPt i ≤ c (k.val + 1) := fun i hi => by
          have hk_eq : blk i = k := (Finset.mem_filter.mp hi).2
          rw [← hk_eq]; exact ⟨hblk_L i, hblk_R i⟩
        let Qk := filterPartitionToBlock P₁' tag₁' Sk hSk
        have hQk_fine : TINT_DEF_00053_IsDeltaFineSub (δk k.val) Qk := by
          intro j
          let eqv : Fin Sk.card ≃ { i : Fin P₁'.n // i ∈ Sk } :=
            (Fintype.equivFinOfCardEq (by simp)).symm
          have hi := hfine₁' (eqv j).1
          have hsub_j := hSk (eqv j).1 (eqv j).2
          have htag_m := tag₁'.mem_sub (eqv j).1
          have hξ_blk : tag₁'.ξ (eqv j).1 ∈ Set.Icc (c k.val) (c (k.val + 1)) :=
            ⟨le_trans hsub_j.1 htag_m.1, le_trans htag_m.2 hsub_j.2⟩
          have hδ_le := hδ_le_δk k.val _ hξ_blk
          dsimp only [Qk, filterPartitionToBlock]
          exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
        have hk_int : TINT_DEF_00054_HKIntegrable (c k.val) (c (k.val + 1)) f :=
          TINT_PRO_00063_subinterval (hsub (c (k.val + 1)) ⟨hc_gt_a (k.val + 1) (by omega), hc_lt_b (k.val + 1)⟩)
            (hc_ge_a k.val) (le_of_lt (hc_strict (Nat.lt_succ_self k.val))) le_rfl
        have hHS := (TINT_LEM_00018_henstock_saks (hc_strict (Nat.lt_succ_self k.val))
          (TINT_DEF_00054_hkIntegral_spec hk_int) (by positivity : 0 < ε / (2 : ℝ) ^ (k.val + 4))
          (hδk_gauge k.val) (hδk_spec k.val) Qk hQk_fine).1
        rwa [filterPartitionToBlock_sum_err f P₁' tag₁' Sk hSk] at hHS
      calc |∑ k : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin P₁'.n => blk i = k),
              (f (tag₁'.ξ i) * P₁'.width i - TINT_DEF_00054_hkIntegral (P₁'.leftPt i) (P₁'.rightPt i) f)|
          ≤ ∑ k : Fin M, |∑ i ∈ Finset.univ.filter (fun i : Fin P₁'.n => blk i = k),
              (f (tag₁'.ξ i) * P₁'.width i - TINT_DEF_00054_hkIntegral (P₁'.leftPt i) (P₁'.rightPt i) f)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin M, ε / (2 : ℝ) ^ (k.val + 4) := Finset.sum_le_sum fun k _ => hblk_est k
        _ = ∑ k ∈ Finset.range M, ε * ((1 : ℝ) / (2 : ℝ) ^ (k + 4)) := by
            rw [Fin.sum_univ_eq_sum_range (f := fun k : ℕ => ε / (2 : ℝ) ^ (k + 4))]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ε * ∑ k ∈ Finset.range M, (1 : ℝ) / (2 : ℝ) ^ (k + 4) := (Finset.mul_sum _ _ _).symm
        _ < ε * (1 / 8) := mul_lt_mul_of_pos_left (geom_sum_div_pow_lt M) hε
        _ < ε / 4 := by linarith
    -- Reunión final de las tres cotas
    have hR_eq : TINT_DEF_00003_riemannSum f P tag - I =
        (TINT_DEF_00003_riemannSum f P₁' tag₁' - TINT_DEF_00054_hkIntegral a uLast f) +
        (TINT_DEF_00054_hkIntegral a uLast f - I) + f b * (b - uLast) := by
      rw [hsplit_sum f, hP2_sum, ← hsum₁']; ring
    rw [hR_eq]
    calc |(TINT_DEF_00003_riemannSum f P₁' tag₁' - TINT_DEF_00054_hkIntegral a uLast f) +
            (TINT_DEF_00054_hkIntegral a uLast f - I) + f b * (b - uLast)|
        ≤ |(TINT_DEF_00003_riemannSum f P₁' tag₁' - TINT_DEF_00054_hkIntegral a uLast f) +
            (TINT_DEF_00054_hkIntegral a uLast f - I)| + |f b * (b - uLast)| := abs_add_le _ _
      _ ≤ |TINT_DEF_00003_riemannSum f P₁' tag₁' - TINT_DEF_00054_hkIntegral a uLast f| +
            |TINT_DEF_00054_hkIntegral a uLast f - I| + |f b * (b - uLast)| := by
          linarith [abs_add_le (TINT_DEF_00003_riemannSum f P₁' tag₁' - TINT_DEF_00054_hkIntegral a uLast f)
            (TINT_DEF_00054_hkIntegral a uLast f - I)]
      _ < ε / 4 + ε / 4 + ε / 4 := by linarith
      _ < ε := by linarith

/-- `TINT-THM-00077` Parte (2) (`choice-use: AC_omega`): Teorema de Hake en el extremo
izquierdo `a⁺` (deducido por reflexión `x ↦ a + b - x`). -/
theorem TINT_THM_00077_hake_left {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (J : ℝ) :
    (TINT_DEF_00054_HKIntegrable a b f ∧ TINT_DEF_00054_hkIntegral a b f = J) ↔
      (∀ c ∈ Set.Ioo a b, TINT_DEF_00054_HKIntegrable c b f) ∧
      Tendsto (fun c => TINT_DEF_00054_hkIntegral c b f) (𝓝[>] a) (𝓝 J) := by
  let g : ℝ → ℝ := fun x => f (a + b - x)
  have h1 : (TINT_DEF_00054_HKIntegrable a b f ∧ TINT_DEF_00054_hkIntegral a b f = J) ↔
      (TINT_DEF_00054_HKIntegrable a b g ∧ TINT_DEF_00054_hkIntegral a b g = J) := by
    have hba : a + b - b = a := by ring
    have hab' : a + b - a = b := by ring
    have hiff := hkIntegrable_reflect_iff (a + b) hab f
    rw [hba, hab'] at hiff
    constructor
    · rintro ⟨hf, rfl⟩
      have hg : TINT_DEF_00054_HKIntegrable a b g := hiff.mpr hf
      have heq := hkIntegral_reflect_eq (a + b) hab (f := f) (by rwa [hba, hab'])
      rw [hba, hab'] at heq
      exact ⟨hg, heq⟩
    · rintro ⟨hg, rfl⟩
      have hf : TINT_DEF_00054_HKIntegrable a b f := hiff.mp hg
      have heq := hkIntegral_reflect_eq (a + b) hab (f := f) (by rwa [hba, hab'])
      rw [hba, hab'] at heq
      exact ⟨hf, heq.symm⟩
  rw [h1, TINT_THM_00077_hake_right hab g J]
  have hsub_iff : (∀ c ∈ Set.Ioo a b, TINT_DEF_00054_HKIntegrable a c g) ↔
      (∀ c ∈ Set.Ioo a b, TINT_DEF_00054_HKIntegrable c b f) := by
    constructor
    · intro h c hc
      have hc' : a + b - c ∈ Set.Ioo a b := ⟨by linarith [hc.2], by linarith [hc.1]⟩
      have hiff := hkIntegrable_reflect_iff (a + b) hc'.1 f
      have h1' : a + b - (a + b - c) = c := by ring
      have h2' : a + b - a = b := by ring
      rw [h1', h2'] at hiff
      exact hiff.mp (h (a + b - c) hc')
    · intro h c hc
      have hc' : a + b - c ∈ Set.Ioo a b := ⟨by linarith [hc.2], by linarith [hc.1]⟩
      have hiff := hkIntegrable_reflect_iff (a + b) hc.1 f
      have h2' : a + b - a = b := by ring
      rw [h2'] at hiff
      exact hiff.mpr (h (a + b - c) hc')
  constructor
  · rintro ⟨hsub_g, htend_g⟩
    have hsub_f := hsub_iff.mp hsub_g
    refine ⟨hsub_f, ?_⟩
    have hmap : Tendsto (fun c : ℝ => a + b - c) (𝓝[>] a) (𝓝[<] b) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun c : ℝ => a + b - c) := continuous_const.sub continuous_id
        simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with c hc
        change a < c at hc; change a + b - c < b; linarith
    refine (htend_g.comp hmap).congr' ?_
    have hIio : Set.Iio b ∈ 𝓝 a := isOpen_Iio.mem_nhds hab
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds hIio) self_mem_nhdsWithin] with c hc
    have hcb : c < b := hc.1
    have hac : a < c := hc.2
    have h1' : a + b - (a + b - c) = c := by ring
    have h2' : a + b - a = b := by ring
    have heq := hkIntegral_reflect_eq (a + b) (show a < a + b - c by linarith)
      (by rw [h1', h2']; exact hsub_f c ⟨hac, hcb⟩)
    rw [h1', h2'] at heq
    exact heq
  · rintro ⟨hsub_f, htend_f⟩
    have hsub_g := hsub_iff.mpr hsub_f
    refine ⟨hsub_g, ?_⟩
    have hmap : Tendsto (fun c : ℝ => a + b - c) (𝓝[<] b) (𝓝[>] a) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun c : ℝ => a + b - c) := continuous_const.sub continuous_id
        simpa using (hc.tendsto b).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with c hc
        change c < b at hc; change a < a + b - c; linarith
    refine (htend_f.comp hmap).congr' ?_
    have hIoi : Set.Ioi a ∈ 𝓝 b := isOpen_Ioi.mem_nhds hab
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds hIoi) self_mem_nhdsWithin] with c hc
    have hac : a < c := hc.1
    have hcb : c < b := hc.2
    have h2' : a + b - a = b := by ring
    have heq := hkIntegral_reflect_eq (a + b) hac
      (by rw [h2']; exact hsub_f (a + b - c) ⟨by linarith, by linarith⟩)
    rw [h2'] at heq
    exact heq.symm

/-! ## `TINT-COR-00025` — Corolario 14.5.2: Absorción de integrales impropias de Lebesgue (`AC_omega`) -/

/-- `TINT-COR-00025` Parte (1) (`choice-use: AC_omega`): toda integral impropia convergente
de Lebesgue en el extremo derecho `b⁻` de `[a, b]` pertenece a `ℋ𝒦([a, b])` con el mismo valor. -/
theorem TINT_COR_00025_improper_lebesgue_right {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {I : ℝ}
    (hL1 : ∀ c ∈ Set.Ioo a b,
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc a c) x)))
    (htend : Tendsto (fun c : ℝ =>
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a c) (ofRealFun f))
      (𝓝[<] b) (𝓝 I)) :
    TINT_DEF_00054_HKIntegrable a b f ∧ TINT_DEF_00054_hkIntegral a b f = I := by
  refine (TINT_THM_00077_hake_right hab f I).mpr ⟨?_, ?_⟩
  · intro c hc
    exact (TINT_THM_00075_lebesgue_subset_hk hc.1 (hL1 c hc)).1
  · refine htend.congr' ?_
    have hIoi : Set.Ioi a ∈ 𝓝 b := isOpen_Ioi.mem_nhds hab
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds hIoi) self_mem_nhdsWithin] with c hc
    exact ((TINT_THM_00075_lebesgue_subset_hk hc.1 (hL1 c ⟨hc.1, hc.2⟩)).2).symm

/-- `TINT-COR-00025` Parte (2) (`choice-use: AC_omega`): versión simétrica en el extremo
izquierdo `a⁺` de `[a, b]`. -/
theorem TINT_COR_00025_improper_lebesgue_left {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {J : ℝ}
    (hL1 : ∀ c ∈ Set.Ioo a b,
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun f x) (extIndicator (Set.Icc c b) x)))
    (htend : Tendsto (fun c : ℝ =>
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc c b) (ofRealFun f))
      (𝓝[>] a) (𝓝 J)) :
    TINT_DEF_00054_HKIntegrable a b f ∧ TINT_DEF_00054_hkIntegral a b f = J := by
  refine (TINT_THM_00077_hake_left hab f J).mpr ⟨?_, ?_⟩
  · intro c hc
    exact (TINT_THM_00075_lebesgue_subset_hk hc.2 (hL1 c hc)).1
  · refine htend.congr' ?_
    have hIio : Set.Iio b ∈ 𝓝 a := isOpen_Iio.mem_nhds hab
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds hIio) self_mem_nhdsWithin] with c hc
    exact ((TINT_THM_00075_lebesgue_subset_hk hc.1 (hL1 c ⟨hc.2, hc.1⟩)).2).symm

/-- `TINT-COR-00025` Parte (3) (`choice-use: AC_omega`): absorción de integrales impropias
de Lebesgue con singularidad interior `c ∈ (a, b)`. -/
theorem TINT_COR_00025_improper_lebesgue_interior {a b c : ℝ} (hac : a < c) (hcb : c < b)
    {f : ℝ → ℝ} {I₁ I₂ : ℝ}
    (hR : TINT_DEF_00050_HasImproperRight (a := a) (b := c) f I₁)
    (hL : TINT_DEF_00050_HasImproperLeft (a := c) (b := b) f I₂) :
    TINT_DEF_00054_HKIntegrable a b f ∧ TINT_DEF_00054_hkIntegral a b f = I₁ + I₂ := by
  have h1 := TINT_COR_00025_improper_lebesgue_right hac
    (fun η hη => hR.2.1 η ⟨le_of_lt hη.1, hη.2⟩) hR.2.2
  have h2 := TINT_COR_00025_improper_lebesgue_left hcb
    (fun ε hε => hL.2.1 ε ⟨hε.1, le_of_lt hε.2⟩) hL.2.2
  have hadd := TINT_PRO_00063_interval_additivity hac hcb f
  have hInt : TINT_DEF_00054_HKIntegrable a b f := hadd.1.mpr ⟨h1.1, h2.1⟩
  refine ⟨hInt, ?_⟩
  rw [hadd.2 hInt, h1.2, h2.2]

end TratadoIntegracion.Chapter14.HakeImproper
