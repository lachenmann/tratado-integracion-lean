/-
Copyright (c) 2026 A. Peña. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TratadoIntegracion.Chapter3.LebesgueVitaliCantor
import TratadoIntegracion.Chapter12.ImproperLebesgue

/-!
# Capítulo 12 (§§12.3.6 y 12.4) — Derivada con singularidades en Cantor y pasos de Denjoy

Formalización fiel (`TINT-LEAN-0013`, Fase 2/2) de:
- `TINT-CEX-00035` (§12.3.6): función `G` derivable en todo `[0, 1]` con derivada Borel-medible
  `G'` y conjunto no numerable de singularidades locales `C ∪ {m_k} ⊆ S(G')`.
- `TINT-PRO-00058` (§12.4.1): compatibilidad del paso de Cauchy (C), del paso de Harnack (H)
  con interpolación lineal por huecos en `AC([a, b])`, y caso de conjunto singular `S(F')` finito.

Aislamiento fundacional (`DQA-18`): 100 % libre de `AC` pleno y de `DC`; solo `none` y `AC_omega`.
-/

noncomputable section

open scoped Topology Classical
open Filter

namespace TratadoIntegracion.Chapter12.CantorSingularDenjoy

open TratadoIntegracion.Chapter3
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
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
open TratadoIntegracion.Chapter10.LebesgueFTC
open TratadoIntegracion.Chapter12.AbsoluteObstruction
open TratadoIntegracion.Chapter12.ImproperLebesgue

/-! ### Auxiliares locales -/

private local instance : AddLeftMono TINT_DEF_00015_NNExtReal :=
  ⟨fun _ _ _ h => add_le_add' le_rfl h⟩

private local instance : AddRightMono TINT_DEF_00015_NNExtReal :=
  ⟨fun _ _ _ h => add_le_add' h le_rfl⟩

private lemma not_summable_harmonic_csd :
    ¬ ∃ B : ℝ, ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc (1 : ℕ) m, (1 : ℝ) / (k : ℝ) ≤ B := by
  rintro ⟨B, hB⟩
  have hdyad : ∀ d : ℕ, (d : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ d), (1 : ℝ) / (k : ℝ) := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ), (1 : ℝ) / (k : ℝ) := by
        have hcard : (Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ)).card = 2 ^ d := by
          rw [Nat.card_Icc, pow_succ]; omega
        have hterm : ∀ k ∈ Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ),
            (1 : ℝ) / (2 ^ (d + 1) : ℕ) ≤ (1 : ℝ) / (k : ℝ) := fun k hk => by
          have hle : k ≤ 2 ^ (d + 1) := (Finset.mem_Icc.mp hk).2
          have hkp : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) (Finset.mem_Icc.mp hk).1
          exact one_div_le_one_div_of_le (by exact_mod_cast hkp) (by exact_mod_cast hle)
        calc (1 : ℝ) / 2
            = (2 ^ d : ℕ) * ((1 : ℝ) / (2 ^ (d + 1) : ℕ)) := by
              push_cast; rw [pow_succ]; field_simp
          _ = ∑ _k ∈ Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ), (1 : ℝ) / (2 ^ (d + 1) : ℕ) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ), (1 : ℝ) / (k : ℝ) :=
              Finset.sum_le_sum hterm
      have hdisj_d : Disjoint (Finset.Icc (1 : ℕ) (2 ^ d)) (Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ)) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 => by
          have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega
      have hunion_d : Finset.Icc (1 : ℕ) (2 ^ d) ∪ Finset.Icc (2 ^ d + 1 : ℕ) (2 ^ (d + 1) : ℕ) =
          Finset.Icc (1 : ℕ) (2 ^ (d + 1)) := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; rw [pow_succ]; omega
      rw [← hunion_d, Finset.sum_union hdisj_d]; push_cast; linarith
  obtain ⟨d, hd⟩ := exists_nat_gt (2 * max 0 B)
  have hle := le_trans (hdyad d) (hB (2 ^ d) Nat.one_le_two_pow)
  linarith [le_max_right 0 B]

private lemma not_summable_harmonic_tail (j₀ : ℕ) (hj₀ : 1 ≤ j₀) :
    ¬ ∃ B : ℝ, ∀ M : ℕ, j₀ ≤ M → ∑ j ∈ Finset.Icc j₀ M, (1 : ℝ) / (j : ℝ) ≤ B := by
  rintro ⟨B, hB⟩
  apply not_summable_harmonic_csd
  let B₀ := ∑ j ∈ Finset.Icc 1 (j₀ - 1), (1 : ℝ) / (j : ℝ)
  refine ⟨B₀ + max 0 B, fun m hm => ?_⟩
  by_cases hle : m < j₀
  · have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 (j₀ - 1) :=
      Finset.Icc_subset_Icc_right (by omega)
    have h1 : ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) ≤ B₀ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    linarith [le_max_left 0 B]
  · have hge : j₀ ≤ m := Nat.le_of_not_lt hle
    have hdisj : Disjoint (Finset.Icc 1 (j₀ - 1)) (Finset.Icc j₀ m) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 => by
        have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega
    have hunion : Finset.Icc 1 (j₀ - 1) ∪ Finset.Icc j₀ m = Finset.Icc 1 m := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
    linarith [hB m hge, le_max_right 0 B]

private lemma isOpen_mem_borelR {U : Set ℝ} (hU : IsOpen U) :
    U ∈ TINT_DEF_00019_borelSigmaR.sets :=
  fun _ hM => hM hU

private lemma isClosed_mem_borelR {F : Set ℝ} (hF : IsClosed F) :
    F ∈ TINT_DEF_00019_borelSigmaR.sets := by
  have := TINT_DEF_00019_borelSigmaR.compl_mem (isOpen_mem_borelR hF.isOpen_compl)
  simpa using this

private lemma countable_mem_borelR {A : Set ℝ} (hA : A.Countable) :
    A ∈ TINT_DEF_00019_borelSigmaR.sets := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact TINT_DEF_00019_borelSigmaR.empty_mem
  · obtain ⟨e, he⟩ := hA.exists_eq_range hne
    rw [he]
    have hEq : Set.range e = ⋃ k : ℕ, ({e k} : Set ℝ) := by
      ext x; simp [eq_comm]
    rw [hEq]
    exact TINT_DEF_00019_borelSigmaR.iUnion_mem (fun k => ({e k} : Set ℝ))
      (fun k => isClosed_mem_borelR isClosed_singleton)

private lemma countable_lebesgue1D_zero {A : Set ℝ} (hA : A.Countable) :
    A ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D.toFun A = 0 := by
  refine ⟨borelR_subset_lebesgue1D (countable_mem_borelR hA), ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact TINT_DEF_00022_lebesgueMeasure1D.empty
  · obtain ⟨e, he⟩ := hA.exists_eq_range hne
    rw [he]
    have hEq : Set.range e = ⋃ k : ℕ, ({e k} : Set ℝ) := by ext x; simp [eq_comm]
    rw [hEq]
    refine le_antisymm ?_ (zero_le _)
    have hsub := TINT_PRO_00026_countable_subadditivity TINT_DEF_00022_lebesgueMeasure1D
      (fun k => ({e k} : Set ℝ)) (fun k => isClosed_mem_lebesgueSigma1D isClosed_singleton)
    have hzero : (fun k : ℕ => TINT_DEF_00022_lebesgueMeasure1D.toFun {e k}) = fun _ => 0 :=
      funext fun k => (lebesgue1D_singleton_zero (e k)).2
    rw [hzero] at hsub
    refine le_trans hsub ?_
    refine nnSup_le ?_; rintro _ ⟨N, rfl⟩
    unfold TINT_DEF_00016_partialSum
    simp

private lemma ofReal_toExtReal {r : ℝ} (hr : 0 ≤ r) :
    (ofReal r).toExtReal = TINT_DEF_00015_ExtReal.finite r := by
  change TINT_DEF_00015_ExtReal.finite (max r 0) = .finite r
  rw [max_eq_left hr]

private lemma ofReal_mul_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal a * ofReal b = ofReal (a * b) := by
  have h1 : ofReal a = finite a ha := ofReal_of_nonneg ha
  have h2 : ofReal b = finite b hb := ofReal_of_nonneg hb
  have h3 : ofReal (a * b) = finite (a * b) (mul_nonneg ha hb) := ofReal_of_nonneg (mul_nonneg ha hb)
  rw [h1, h2, h3]; rfl

private lemma nnMeasurable_scaled_indicator {E : Set ℝ} {c : ℝ}
    (hE : E ∈ TINT_DEF_00022_lebesgueSigma1D.sets) (hc : 0 ≤ c) :
    TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => ofReal c * TINT_DEF_00024_nnIndicator E x) := fun r => by
  by_cases hr0 : r < 0
  · have heq : { x | TINT_DEF_00015_ExtReal.finite r <
        (ofReal c * TINT_DEF_00024_nnIndicator E x).toExtReal } = Set.univ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      by_cases hx : x ∈ E
      · have hv : (ofReal c * TINT_DEF_00024_nnIndicator E x).toExtReal = .finite c := by
          rw [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]; exact ofReal_toExtReal hc
        rw [hv]; exact show r < c from lt_of_lt_of_le hr0 hc
      · have hv : (ofReal c * TINT_DEF_00024_nnIndicator E x).toExtReal = .finite 0 := by
          rw [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; rfl
        rw [hv]; exact hr0
    rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
  · by_cases hrc : r < c
    · have heq : { x | TINT_DEF_00015_ExtReal.finite r <
          (ofReal c * TINT_DEF_00024_nnIndicator E x).toExtReal } = E := by
        ext x; by_cases hx : x ∈ E
        · have hv : (ofReal c * TINT_DEF_00024_nnIndicator E x).toExtReal = .finite c := by
            rw [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]; exact ofReal_toExtReal hc
          simp only [Set.mem_setOf_eq, hv, hx, iff_true]; exact hrc
        · have hv : (ofReal c * TINT_DEF_00024_nnIndicator E x).toExtReal = .finite 0 := by
            rw [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; rfl
          simp only [Set.mem_setOf_eq, hv, hx, iff_false]; exact hr0
      rw [heq]; exact hE
    · have heq : { x | TINT_DEF_00015_ExtReal.finite r <
          (ofReal c * TINT_DEF_00024_nnIndicator E x).toExtReal } = ∅ := by
        ext x; by_cases hx : x ∈ E
        · have hv : (ofReal c * TINT_DEF_00024_nnIndicator E x).toExtReal = .finite c := by
            rw [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]; exact ofReal_toExtReal hc
          simp only [Set.mem_setOf_eq, hv, Set.mem_empty_iff_false, iff_false]; exact hrc
        · have hv : (ofReal c * TINT_DEF_00024_nnIndicator E x).toExtReal = .finite 0 := by
            rw [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; rfl
          simp only [Set.mem_setOf_eq, hv, Set.mem_empty_iff_false, iff_false]; exact hr0
      rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem

private lemma nnMeasurable_add_local {f g : ℝ → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D f)
    (hg : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D g) :
    TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fun x => f x + g x) := by
  let sf := TINT_THM_00028_dyadicApprox f hf
  let sg := TINT_THM_00028_dyadicApprox g hg
  have hfp := TINT_THM_00028_simple_approximation f hf
  have hgp := TINT_THM_00028_simple_approximation g hg
  unfold TINT_DEF_00023_NNMeasurable
  intro r
  by_cases hr_neg : r < 0
  · have hEq_univ : { x | TINT_DEF_00015_ExtReal.finite r < (f x + g x).toExtReal } = Set.univ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      cases hfg : f x + g x with
      | posInf => exact show TINT_DEF_00015_ExtReal.finite r < .posInf from trivial
      | finite s hs => change r < s; exact lt_of_lt_of_le hr_neg hs
    rw [hEq_univ]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
  have hr0 : 0 ≤ r := le_of_not_gt hr_neg
  have hEq : { x | TINT_DEF_00015_ExtReal.finite r < (f x + g x).toExtReal } =
      ⋃ k : ℕ, { x | TINT_DEF_00015_ExtReal.finite r < (((sf k).add (sg k)).toNNFun x).toExtReal } := by
    ext x
    have hnn : f x + g x = TINT_PRO_00023_nnSup (Set.range fun k => ((sf k).add (sg k)).toNNFun x) := by
      have hfn : (fun k => ((sf k).add (sg k)).toNNFun x) = fun k => (sf k).toNNFun x + (sg k).toNNFun x :=
        funext fun k => rfl
      rw [hfn, nnSup_add_monotone
        (monotone_nat_of_le_succ fun k => show (sf k).toNNFun x ≤ (sf (k + 1)).toNNFun x from hfp.2.1 k x)
        (monotone_nat_of_le_succ fun k => show (sg k).toNNFun x ≤ (sg (k + 1)).toNNFun x from hgp.2.1 k x),
        hfp.2.2.2.1 x, hgp.2.2.2.1 x]
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]; rw [hnn]
    constructor
    · intro hlt
      by_contra hno; push Not at hno
      have hub : TINT_PRO_00023_nnSup (Set.range fun k => ((sf k).add (sg k)).toNNFun x) ≤ ofReal r := by
        refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
        have hle := hno k
        rw [ofReal_of_nonneg hr0]
        cases hk : ((sf k).add (sg k)).toNNFun x with
        | posInf => rw [hk] at hle; exact (nomatch hle)
        | finite s hs =>
          dsimp only at hle ⊢
          rw [hk] at hle ⊢
          exact hle
      cases hval : TINT_PRO_00023_nnSup (Set.range fun k => ((sf k).add (sg k)).toNNFun x) with
      | posInf => rw [hval] at hub; simp [ofReal, hr0] at hub
      | finite s hs =>
        rw [hval] at hlt hub
        rw [ofReal_of_nonneg hr0] at hub
        exact not_lt_of_ge (show s ≤ r from hub) (show r < s from hlt)
    · rintro ⟨k, hk⟩
      have hle : ((sf k).add (sg k)).toNNFun x ≤
          TINT_PRO_00023_nnSup (Set.range fun k => ((sf k).add (sg k)).toNNFun x) := le_nnSup ⟨k, rfl⟩
      cases h1 : ((sf k).add (sg k)).toNNFun x with
      | posInf =>
        cases h2 : TINT_PRO_00023_nnSup (Set.range fun k => ((sf k).add (sg k)).toNNFun x) with
        | posInf => exact show TINT_DEF_00015_ExtReal.finite r < .posInf from trivial
        | finite s hs => rw [h1, h2] at hle; exact (nomatch hle)
      | finite a ha =>
        cases h2 : TINT_PRO_00023_nnSup (Set.range fun k => ((sf k).add (sg k)).toNNFun x) with
        | posInf => exact show TINT_DEF_00015_ExtReal.finite r < .posInf from trivial
        | finite b hb =>
          rw [h1] at hk; rw [h1, h2] at hle
          change r < b
          exact lt_of_lt_of_le (show r < a from hk) (show a ≤ b from hle)
  rw [hEq]
  exact TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ fun k => ((sf k).add (sg k)).toNNFun_measurable r

private lemma nnIntegral_finset_sum_indicators {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (E : ι → Set ℝ) (c : ι → ℝ)
    (hEm : ∀ i ∈ s, E i ∈ TINT_DEF_00022_lebesgueSigma1D.sets)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => ∑ i ∈ s, ofReal (c i) * TINT_DEF_00024_nnIndicator (E i) x) =
      ∑ i ∈ s, ofReal (c i) * TINT_DEF_00022_lebesgueMeasure1D.toFun (E i) := by
  induction s using Finset.induction with
  | empty =>
    simp [nnIntegral_zero_1D]
  | insert i s hi ih =>
    have hEi := hEm i (Finset.mem_insert_self _ _)
    have hci := hc i (Finset.mem_insert_self _ _)
    have hEs : ∀ j ∈ s, E j ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun j hj =>
      hEm j (Finset.mem_insert_of_mem hj)
    have hcs : ∀ j ∈ s, 0 ≤ c j := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hsum_eq : (fun x => ∑ j ∈ insert i s, ofReal (c j) * TINT_DEF_00024_nnIndicator (E j) x) =
        fun x => ofReal (c i) * TINT_DEF_00024_nnIndicator (E i) x +
          ∑ j ∈ s, ofReal (c j) * TINT_DEF_00024_nnIndicator (E j) x :=
      funext fun x => Finset.sum_insert hi
    have hmeas_s : ∀ (t : Finset ι), (∀ j ∈ t, E j ∈ TINT_DEF_00022_lebesgueSigma1D.sets) →
        (∀ j ∈ t, 0 ≤ c j) →
        TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
          (fun x => ∑ j ∈ t, ofReal (c j) * TINT_DEF_00024_nnIndicator (E j) x) := by
      intro t
      induction t using Finset.induction with
      | empty =>
        intro _ _ r; simp only [Finset.sum_empty]
        by_cases hr : r < 0
        · rw [show { _x : ℝ | TINT_DEF_00015_ExtReal.finite r < (0 : TINT_DEF_00015_NNExtReal).toExtReal } = Set.univ from by
            ext; change r < 0 ↔ True; simp [hr]]
          exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
        · rw [show { _x : ℝ | TINT_DEF_00015_ExtReal.finite r < (0 : TINT_DEF_00015_NNExtReal).toExtReal } = ∅ from by
            ext; change r < 0 ↔ False; simp [hr]]
          exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
      | insert a t ha iht =>
        intro ht hct
        rw [show (fun x => ∑ j ∈ insert a t, ofReal (c j) * TINT_DEF_00024_nnIndicator (E j) x) =
            fun x => ofReal (c a) * TINT_DEF_00024_nnIndicator (E a) x +
              ∑ j ∈ t, ofReal (c j) * TINT_DEF_00024_nnIndicator (E j) x
            from funext fun x => Finset.sum_insert ha]
        exact nnMeasurable_add_local
          (nnMeasurable_scaled_indicator (ht a (Finset.mem_insert_self _ _)) (hct a (Finset.mem_insert_self _ _)))
          (iht (fun j hj => ht j (Finset.mem_insert_of_mem hj))
               (fun j hj => hct j (Finset.mem_insert_of_mem hj)))
    rw [hsum_eq, Finset.sum_insert hi]
    have hadd := TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D
      (nnMeasurable_scaled_indicator hEi hci) (hmeas_s s hEs hcs)
    rw [hadd.1, ih hEs hcs]
    have hind_meas : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
        (TINT_DEF_00024_nnIndicator (E i)) := by
      have h := nnMeasurable_scaled_indicator hEi zero_le_one
      have hfn : (fun x => ofReal 1 * TINT_DEF_00024_nnIndicator (E i) x) =
          TINT_DEF_00024_nnIndicator (E i) := funext fun x => by
        rw [ofReal_of_nonneg zero_le_one, ← one_def, one_mul]
      rwa [hfn] at h
    have hscaled := (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D
      hind_meas hind_meas).2 (c i) 0 hci le_rfl
    have hz : (fun x => ofReal (c i) * TINT_DEF_00024_nnIndicator (E i) x +
        ofReal 0 * TINT_DEF_00024_nnIndicator (E i) x) =
        fun x => ofReal (c i) * TINT_DEF_00024_nnIndicator (E i) x := by
      ext x; rw [ofReal_of_nonneg le_rfl, ← zero_def, zero_mul, add_zero]
    rw [hz, ofReal_of_nonneg le_rfl, ← zero_def, zero_mul, add_zero] at hscaled
    rw [hscaled]
    have hnn_ind := nnIntegral_nnIndicator_1D hEi
    have heq_ind : (fun x => ofReal (TINT_DEF_00024_indicator (E i) x)) = TINT_DEF_00024_nnIndicator (E i) :=
      funext fun x => by
        by_cases hx : x ∈ E i
        · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, one_def]
        · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, zero_def]
    rw [heq_ind] at hnn_ind
    rw [hnn_ind]

/-! ### `TINT-CEX-00035` (§12.3.6) — Derivada con singularidades no numerables en Cantor -/

/-- Extremo izquierdo del hueco de tercio central extraído del `j`-ésimo intervalo de `C_n`. -/
def cantorGapLeft (n : ℕ) (j : Fin (2 ^ n)) : ℝ :=
  TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ (n + 1)

/-- Extremo derecho del hueco de tercio central extraído del `j`-ésimo intervalo de `C_n`. -/
def cantorGapRight (n : ℕ) (j : Fin (2 ^ n)) : ℝ :=
  TINT_PRO_00015_cantorLeft n j.val + 2 * (1 / 3 : ℝ) ^ (n + 1)

/-- Hueco abierto de tercio central `(u_{n,j}, v_{n,j})`. -/
def cantorGap (n : ℕ) (j : Fin (2 ^ n)) : Set ℝ :=
  Set.Ioo (cantorGapLeft n j) (cantorGapRight n j)

/-- Centro `m_{n,j}` del hueco `(u_{n,j}, v_{n,j})`. -/
def cantorGapMid (n : ℕ) (j : Fin (2 ^ n)) : ℝ :=
  (cantorGapLeft n j + cantorGapRight n j) / 2

/-- Semilongitud `h_{n,j} = (1/2) * 3^{-(n+1)} > 0` del hueco `(u_{n,j}, v_{n,j})`. -/
def cantorGapHalf (n : ℕ) (j : Fin (2 ^ n)) : ℝ :=
  (cantorGapRight n j - cantorGapLeft n j) / 2

private lemma cantorGapHalf_eq (n : ℕ) (j : Fin (2 ^ n)) :
    cantorGapHalf n j = (1 / 3 : ℝ) ^ (n + 1) / 2 := by
  unfold cantorGapHalf cantorGapRight cantorGapLeft; ring

private lemma cantorGapHalf_pos (n : ℕ) (j : Fin (2 ^ n)) : 0 < cantorGapHalf n j := by
  rw [cantorGapHalf_eq]; positivity

private lemma cantorStage_subset_Icc : ∀ n : ℕ, TINT_EXA_00003_cantorStage n ⊆ Set.Icc 0 1
  | 0 => Set.Subset.rfl
  | n + 1 => (TINT_PRO_00015_cantor_structure.2.2.1 n).trans (cantorStage_subset_Icc n)

private lemma cantorLeft_bounds_local (n : ℕ) (j : Fin (2 ^ n)) :
    0 ≤ TINT_PRO_00015_cantorLeft n j.val ∧
    TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ n ≤ 1 := by
  have h0 := TINT_PRO_00015_cantor_structure.1 n
  have hsub := cantorStage_subset_Icc n
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
  have hL : TINT_PRO_00015_cantorLeft n j.val ∈ Set.Icc 0 1 :=
    hsub (by rw [h0]; exact Set.mem_iUnion.mpr ⟨j, le_rfl, by linarith⟩)
  have hR : TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ n ∈ Set.Icc 0 1 :=
    hsub (by rw [h0]; exact Set.mem_iUnion.mpr ⟨j, by linarith, le_rfl⟩)
  exact ⟨hL.1, hR.2⟩

private lemma cantorGap_bounds (n : ℕ) (j : Fin (2 ^ n)) :
    0 ≤ cantorGapLeft n j ∧ cantorGapLeft n j < cantorGapRight n j ∧ cantorGapRight n j ≤ 1 := by
  have hb := cantorLeft_bounds_local n j
  have hpow : (1 / 3 : ℝ) ^ n = 3 * (1 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (n + 1) := by positivity
  unfold cantorGapLeft cantorGapRight
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma cantorLeft_no_overlap :
    ∀ (p : ℕ) (a : Fin (2 ^ p)) (b : Fin (2 ^ (p + 1))),
      TINT_PRO_00015_cantorLeft (p + 1) b.val + (1 / 3 : ℝ) ^ (p + 1) ≤
        TINT_PRO_00015_cantorLeft p a.val + (1 / 3 : ℝ) ^ (p + 1) ∨
      TINT_PRO_00015_cantorLeft p a.val + 2 * (1 / 3 : ℝ) ^ (p + 1) ≤
        TINT_PRO_00015_cantorLeft (p + 1) b.val := by
  intro p
  induction p with
  | zero =>
    intro a b
    have hb : b.val < 2 := Nat.lt_of_lt_of_le b.isLt (by norm_num)
    have ha0 : a.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le a.isLt (by norm_num))
    have hcases : b.val = 0 ∨ b.val = 1 := by omega
    rcases hcases with hbv | hbv
    · left; rw [ha0, hbv]; norm_num [TINT_PRO_00015_cantorLeft]
    · right; rw [ha0, hbv]; norm_num [TINT_PRO_00015_cantorLeft]
  | succ p ih =>
    intro a b
    have hpow' : (1 / 3 : ℝ) ^ (p + 2) = (1 / 3 : ℝ) ^ (p + 1) / 3 := by rw [pow_succ]; ring
    by_cases ha : a.val < 2 ^ p <;> by_cases hb : b.val < 2 ^ (p + 1)
    · have hrec := ih ⟨a.val, ha⟩ ⟨b.val, hb⟩
      have hL1 : TINT_PRO_00015_cantorLeft (p + 1) a.val = TINT_PRO_00015_cantorLeft p a.val / 3 := by
        dsimp only [TINT_PRO_00015_cantorLeft]; exact if_pos ha
      have hL2 : TINT_PRO_00015_cantorLeft (p + 2) b.val = TINT_PRO_00015_cantorLeft (p + 1) b.val / 3 := by
        dsimp only [TINT_PRO_00015_cantorLeft]; exact if_pos hb
      rw [hL1, hL2, hpow']
      rcases hrec with h1 | h2
      · left; linarith
      · right; linarith
    · right
      have ha_bd := (cantorLeft_bounds_local p ⟨a.val, ha⟩).2
      have hb' : b.val - 2 ^ (p + 1) < 2 ^ (p + 1) := by
        have hlt : b.val < 2 ^ (p + 1) + 2 ^ (p + 1) := by
          calc b.val < 2 ^ (p + 2) := b.isLt
            _ = 2 ^ (p + 1) + 2 ^ (p + 1) := by ring
        omega
      have hb_nn := (cantorLeft_bounds_local (p + 1) ⟨b.val - 2 ^ (p + 1), hb'⟩).1
      have hL1 : TINT_PRO_00015_cantorLeft (p + 1) a.val = TINT_PRO_00015_cantorLeft p a.val / 3 := by
        dsimp only [TINT_PRO_00015_cantorLeft]; exact if_pos ha
      have hL2 : TINT_PRO_00015_cantorLeft (p + 2) b.val =
          (2 + TINT_PRO_00015_cantorLeft (p + 1) (b.val - 2 ^ (p + 1))) / 3 := by
        dsimp only [TINT_PRO_00015_cantorLeft]; exact if_neg hb
      rw [hL1, hL2, hpow']
      have hpow1 : (1 / 3 : ℝ) ^ (p + 1) = (1 / 3 : ℝ) ^ p / 3 := by rw [pow_succ]; ring
      have hp0 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ p := by positivity
      linarith
    · left
      have ha' : a.val - 2 ^ p < 2 ^ p := by
        have hlt : a.val < 2 ^ p + 2 ^ p := by
          calc a.val < 2 ^ (p + 1) := a.isLt
            _ = 2 ^ p + 2 ^ p := by ring
        omega
      have ha_nn := (cantorLeft_bounds_local p ⟨a.val - 2 ^ p, ha'⟩).1
      have hb_bd := (cantorLeft_bounds_local (p + 1) ⟨b.val, hb⟩).2
      have hL1 : TINT_PRO_00015_cantorLeft (p + 1) a.val =
          (2 + TINT_PRO_00015_cantorLeft p (a.val - 2 ^ p)) / 3 := by
        dsimp only [TINT_PRO_00015_cantorLeft]; exact if_neg ha
      have hL2 : TINT_PRO_00015_cantorLeft (p + 2) b.val = TINT_PRO_00015_cantorLeft (p + 1) b.val / 3 := by
        dsimp only [TINT_PRO_00015_cantorLeft]; exact if_pos hb
      rw [hL1, hL2, hpow']
      have hp1 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (p + 1) := by positivity
      linarith
    · have ha' : a.val - 2 ^ p < 2 ^ p := by
        have hlt : a.val < 2 ^ p + 2 ^ p := by
          calc a.val < 2 ^ (p + 1) := a.isLt
            _ = 2 ^ p + 2 ^ p := by ring
        omega
      have hb' : b.val - 2 ^ (p + 1) < 2 ^ (p + 1) := by
        have hlt : b.val < 2 ^ (p + 1) + 2 ^ (p + 1) := by
          calc b.val < 2 ^ (p + 2) := b.isLt
            _ = 2 ^ (p + 1) + 2 ^ (p + 1) := by ring
        omega
      have hrec := ih ⟨a.val - 2 ^ p, ha'⟩ ⟨b.val - 2 ^ (p + 1), hb'⟩
      have hL1 : TINT_PRO_00015_cantorLeft (p + 1) a.val =
          (2 + TINT_PRO_00015_cantorLeft p (a.val - 2 ^ p)) / 3 := by
        dsimp only [TINT_PRO_00015_cantorLeft]; exact if_neg ha
      have hL2 : TINT_PRO_00015_cantorLeft (p + 2) b.val =
          (2 + TINT_PRO_00015_cantorLeft (p + 1) (b.val - 2 ^ (p + 1))) / 3 := by
        dsimp only [TINT_PRO_00015_cantorLeft]; exact if_neg hb
      rw [hL1, hL2, hpow']
      rcases hrec with h1 | h2
      · left; linarith
      · right; linarith

private lemma cantorGap_disjoint_stage_succ (n : ℕ) (j : Fin (2 ^ n)) :
    Disjoint (cantorGap n j) (TINT_EXA_00003_cantorStage (n + 1)) := by
  rw [Set.disjoint_left]; intro x hx hx1
  rw [TINT_PRO_00015_cantor_structure.1 (n + 1)] at hx1
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx1
  unfold cantorGap cantorGapLeft cantorGapRight at hx
  rcases cantorLeft_no_overlap n j k with h1 | h2
  · linarith [hx.1, hk.2]
  · linarith [hx.2, hk.1]

private lemma cantorGap_disjoint_C (n : ℕ) (j : Fin (2 ^ n)) :
    Disjoint (cantorGap n j) TINT_EXA_00003_cantorSet :=
  (cantorGap_disjoint_stage_succ n j).mono_right (Set.iInter_subset _ (n + 1))

private lemma cantorGap_pairwise_disjoint {n₁ n₂ : ℕ} {j₁ : Fin (2 ^ n₁)} {j₂ : Fin (2 ^ n₂)}
    (hne : (⟨n₁, j₁⟩ : Σ n : ℕ, Fin (2 ^ n)) ≠ ⟨n₂, j₂⟩) :
    Disjoint (cantorGap n₁ j₁) (cantorGap n₂ j₂) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  have hsub_stage : ∀ n j, cantorGap n j ⊆ TINT_EXA_00003_cantorStage n := fun n j y hy => by
    rw [TINT_PRO_00015_cantor_structure.1 n]
    have hpow : (1 / 3 : ℝ) ^ n = 3 * (1 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (n + 1) := by positivity
    unfold cantorGap cantorGapLeft cantorGapRight at hy
    exact Set.mem_iUnion.mpr ⟨j, by linarith [hy.1], by linarith [hy.2]⟩
  have hanti : ∀ p q, p ≤ q → TINT_EXA_00003_cantorStage q ⊆ TINT_EXA_00003_cantorStage p := by
    intro p q hpq; induction hpq with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (TINT_PRO_00015_cantor_structure.2.2.1 _).trans ih
  rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
  · exact Set.disjoint_left.mp (cantorGap_disjoint_stage_succ n₁ j₁) hx1
      (hanti (n₁ + 1) n₂ hlt (hsub_stage n₂ j₂ hx2))
  · subst heq
    have hne_j : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    have hdisj := TINT_PRO_00015_cantor_structure.2.1 n₁ j₁ j₂ hne_j
    have hpow : (1 / 3 : ℝ) ^ n₁ = 3 * (1 / 3 : ℝ) ^ (n₁ + 1) := by rw [pow_succ]; ring
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (n₁ + 1) := by positivity
    unfold cantorGap cantorGapLeft cantorGapRight at hx1 hx2
    have hm1 : x ∈ Set.Icc (TINT_PRO_00015_cantorLeft n₁ j₁.val)
        (TINT_PRO_00015_cantorLeft n₁ j₁.val + (1 / 3 : ℝ) ^ n₁) :=
      ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
    have hm2 : x ∈ Set.Icc (TINT_PRO_00015_cantorLeft n₁ j₂.val)
        (TINT_PRO_00015_cantorLeft n₁ j₂.val + (1 / 3 : ℝ) ^ n₁) :=
      ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
    exact Set.disjoint_left.mp hdisj hm1 hm2
  · exact Set.disjoint_left.mp (cantorGap_disjoint_stage_succ n₂ j₂) hx2
      (hanti (n₂ + 1) n₁ hgt (hsub_stage n₁ j₁ hx1))

private lemma cantor_compl_eq_iUnion_gaps :
    Set.Icc (0 : ℝ) 1 \ TINT_EXA_00003_cantorSet =
      ⋃ (n : ℕ) (j : Fin (2 ^ n)), cantorGap n j := by
  ext x; constructor
  · rintro ⟨hx01, hxnotC⟩
    have hex : ∃ n : ℕ, x ∉ TINT_EXA_00003_cantorStage n := by
      by_contra hall; push Not at hall
      exact hxnotC (Set.mem_iInter.mpr hall)
    classical
    let m := Nat.find hex
    have hm_out : x ∉ TINT_EXA_00003_cantorStage m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra hz
      have h0 : m = 0 := by omega
      rw [h0] at hm_out; exact hm_out hx01
    let n := m - 1
    have hmn : m = n + 1 := by omega
    have hx_in : x ∈ TINT_EXA_00003_cantorStage n := by
      by_contra hno
      exact Nat.find_min hex (by omega : n < m) hno
    rw [TINT_PRO_00015_cantor_structure.1 n] at hx_in
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx_in
    rw [hmn] at hm_out
    have hpow : (1 / 3 : ℝ) ^ n = 3 * (1 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    have hsplit : ∀ (p : ℕ) (a : Fin (2 ^ p)),
        (∃ bL : Fin (2 ^ (p + 1)), TINT_PRO_00015_cantorLeft (p + 1) bL.val = TINT_PRO_00015_cantorLeft p a.val) ∧
        (∃ bR : Fin (2 ^ (p + 1)), TINT_PRO_00015_cantorLeft (p + 1) bR.val =
          TINT_PRO_00015_cantorLeft p a.val + 2 * (1 / 3 : ℝ) ^ (p + 1)) := by
      intro p
      induction p with
      | zero =>
        intro a
        exact ⟨⟨⟨0, by norm_num⟩, by simp [TINT_PRO_00015_cantorLeft]⟩,
               ⟨⟨1, by norm_num⟩, by simp [TINT_PRO_00015_cantorLeft]; ring⟩⟩
      | succ p ih =>
        intro a
        have hpow' : (1 / 3 : ℝ) ^ (p + 2) = (1 / 3 : ℝ) ^ (p + 1) / 3 := by rw [pow_succ]; ring
        by_cases ha : a.val < 2 ^ p
        · obtain ⟨⟨bL, hbL⟩, ⟨bR, hbR⟩⟩ := ih ⟨a.val, ha⟩
          have hbL_lt : bL.val < 2 ^ (p + 2) := lt_trans bL.isLt (Nat.pow_lt_pow_right (by norm_num) (by omega))
          have hbR_lt : bR.val < 2 ^ (p + 2) := lt_trans bR.isLt (Nat.pow_lt_pow_right (by norm_num) (by omega))
          refine ⟨⟨⟨bL.val, hbL_lt⟩, ?_⟩, ⟨⟨bR.val, hbR_lt⟩, ?_⟩⟩
          · have h1 : TINT_PRO_00015_cantorLeft (p + 2) bL.val = TINT_PRO_00015_cantorLeft (p + 1) bL.val / 3 := by
              dsimp only [TINT_PRO_00015_cantorLeft]; exact if_pos bL.isLt
            have h2 : TINT_PRO_00015_cantorLeft (p + 1) a.val = TINT_PRO_00015_cantorLeft p a.val / 3 := by
              dsimp only [TINT_PRO_00015_cantorLeft]; exact if_pos ha
            rw [h1, h2, hbL]
          · have h1 : TINT_PRO_00015_cantorLeft (p + 2) bR.val = TINT_PRO_00015_cantorLeft (p + 1) bR.val / 3 := by
              dsimp only [TINT_PRO_00015_cantorLeft]; exact if_pos bR.isLt
            have h2 : TINT_PRO_00015_cantorLeft (p + 1) a.val = TINT_PRO_00015_cantorLeft p a.val / 3 := by
              dsimp only [TINT_PRO_00015_cantorLeft]; exact if_pos ha
            rw [h1, h2, hbR, hpow']; ring
        · have ha' : a.val - 2 ^ p < 2 ^ p := by
            have hlt : a.val < 2 ^ p + 2 ^ p := by
              calc a.val < 2 ^ (p + 1) := a.isLt
                _ = 2 ^ p + 2 ^ p := by ring
            omega
          obtain ⟨⟨bL, hbL⟩, ⟨bR, hbR⟩⟩ := ih ⟨a.val - 2 ^ p, ha'⟩
          have hbL_lt : bL.val + 2 ^ (p + 1) < 2 ^ (p + 2) := by
            have := bL.isLt; rw [show 2 ^ (p + 2) = 2 ^ (p + 1) + 2 ^ (p + 1) by ring]; omega
          have hbR_lt : bR.val + 2 ^ (p + 1) < 2 ^ (p + 2) := by
            have := bR.isLt; rw [show 2 ^ (p + 2) = 2 ^ (p + 1) + 2 ^ (p + 1) by ring]; omega
          refine ⟨⟨⟨bL.val + 2 ^ (p + 1), hbL_lt⟩, ?_⟩,
                  ⟨⟨bR.val + 2 ^ (p + 1), hbR_lt⟩, ?_⟩⟩
          · have hn : ¬ (bL.val + 2 ^ (p + 1) < 2 ^ (p + 1)) := by omega
            have h1 : TINT_PRO_00015_cantorLeft (p + 2) (bL.val + 2 ^ (p + 1)) =
                (2 + TINT_PRO_00015_cantorLeft (p + 1) (bL.val + 2 ^ (p + 1) - 2 ^ (p + 1))) / 3 := by
              dsimp only [TINT_PRO_00015_cantorLeft]; exact if_neg hn
            have h2 : TINT_PRO_00015_cantorLeft (p + 1) a.val =
                (2 + TINT_PRO_00015_cantorLeft p (a.val - 2 ^ p)) / 3 := by
              dsimp only [TINT_PRO_00015_cantorLeft]; exact if_neg ha
            rw [h1, Nat.add_sub_cancel, h2, hbL]
          · have hn : ¬ (bR.val + 2 ^ (p + 1) < 2 ^ (p + 1)) := by omega
            have h1 : TINT_PRO_00015_cantorLeft (p + 2) (bR.val + 2 ^ (p + 1)) =
                (2 + TINT_PRO_00015_cantorLeft (p + 1) (bR.val + 2 ^ (p + 1) - 2 ^ (p + 1))) / 3 := by
              dsimp only [TINT_PRO_00015_cantorLeft]; exact if_neg hn
            have h2 : TINT_PRO_00015_cantorLeft (p + 1) a.val =
                (2 + TINT_PRO_00015_cantorLeft p (a.val - 2 ^ p)) / 3 := by
              dsimp only [TINT_PRO_00015_cantorLeft]; exact if_neg ha
            rw [h1, Nat.add_sub_cancel, h2, hbR, hpow']; ring
    obtain ⟨⟨bL, hbL⟩, ⟨bR, hbR⟩⟩ := hsplit n j
    have hnotL : ¬ (x ≤ TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ (n + 1)) := fun hle => by
      apply hm_out
      rw [TINT_PRO_00015_cantor_structure.1 (n + 1)]
      exact Set.mem_iUnion.mpr ⟨bL, by rw [hbL]; exact hj.1, by rw [hbL]; exact hle⟩
    have hnotR : ¬ (TINT_PRO_00015_cantorLeft n j.val + 2 * (1 / 3 : ℝ) ^ (n + 1) ≤ x) := fun hge => by
      apply hm_out
      rw [TINT_PRO_00015_cantor_structure.1 (n + 1)]
      exact Set.mem_iUnion.mpr ⟨bR, by rw [hbR]; exact hge, by rw [hbR]; linarith [hj.2]⟩
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, not_le.mp hnotL, not_le.mp hnotR⟩⟩
  · intro hx
    obtain ⟨n, hx1⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hgap⟩ := Set.mem_iUnion.mp hx1
    have hb := cantorGap_bounds n j
    exact ⟨⟨by linarith [hgap.1], by linarith [hgap.2]⟩,
      Set.disjoint_left.mp (cantorGap_disjoint_C n j) hgap⟩

/-- Núcleo universal `φ(t) = (1 - t²)² t² sin(t⁻²)` (`0` en `t = 0`). -/
def TINT_CEX_00035_kernel (t : ℝ) : ℝ :=
  if t = 0 then 0 else (1 - t ^ 2) ^ 2 * t ^ 2 * TINT_DEF_00013_sin (1 / t ^ 2)

/-- Derivada exacta `φ'(t)` del núcleo universal (`0` en `t = 0`). -/
def TINT_CEX_00035_kernelDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0
  else (-4 * t ^ 3 * (1 - t ^ 2) + 2 * t * (1 - t ^ 2) ^ 2) * TINT_DEF_00013_sin (1 / t ^ 2) -
    2 * (1 - t ^ 2) ^ 2 / t * TINT_DEF_00013_cos (1 / t ^ 2)

private lemma kernel_bounds {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |TINT_CEX_00035_kernel t| ≤ t ^ 2 ∧
    |TINT_CEX_00035_kernel t| ≤ 4 * (1 - |t|) ^ 2 := by
  by_cases h0 : t = 0
  · subst h0; simp [TINT_CEX_00035_kernel]
  · unfold TINT_CEX_00035_kernel; rw [if_neg h0]
    have ht_le : |t| ≤ 1 := abs_le.mpr ht
    have htsq_le : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
    have h1sub_nn : 0 ≤ 1 - t ^ 2 := by linarith
    have h1sub_le1 : 1 - t ^ 2 ≤ 1 := by nlinarith
    have hsin_le : |TINT_DEF_00013_sin (1 / t ^ 2)| ≤ 1 := by
      have hp := TINT_PRO_00021_pythagorean (1 / t ^ 2)
      have hsq : TINT_DEF_00013_sin (1 / t ^ 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_abs (TINT_DEF_00013_sin (1 / t ^ 2)), abs_nonneg (TINT_DEF_00013_sin (1 / t ^ 2))]
    have habs : |(1 - t ^ 2) ^ 2 * t ^ 2 * TINT_DEF_00013_sin (1 / t ^ 2)| =
        (1 - t ^ 2) ^ 2 * t ^ 2 * |TINT_DEF_00013_sin (1 / t ^ 2)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    rw [habs]
    constructor
    · calc (1 - t ^ 2) ^ 2 * t ^ 2 * |TINT_DEF_00013_sin (1 / t ^ 2)|
          ≤ 1 * t ^ 2 * 1 := by
            have h1 : (1 - t ^ 2) ^ 2 ≤ 1 := by nlinarith
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hsin_le (abs_nonneg _) (by positivity)
        _ = t ^ 2 := by ring
    · have h1sub_bd : 1 - t ^ 2 ≤ 2 * (1 - |t|) := by
        have : 1 - t ^ 2 = (1 - |t|) * (1 + |t|) := by nlinarith [sq_abs t]
        rw [this]; nlinarith [abs_nonneg t]
      have hsq_bd : (1 - t ^ 2) ^ 2 ≤ 4 * (1 - |t|) ^ 2 := by
        nlinarith [sq_nonneg (2 * (1 - |t|) - (1 - t ^ 2))]
      calc (1 - t ^ 2) ^ 2 * t ^ 2 * |TINT_DEF_00013_sin (1 / t ^ 2)|
          ≤ (4 * (1 - |t|) ^ 2) * 1 * 1 :=
            mul_le_mul (mul_le_mul hsq_bd htsq_le (sq_nonneg _) (by positivity)) hsin_le (abs_nonneg _) (by positivity)
        _ = 4 * (1 - |t|) ^ 2 := by ring

private lemma kernel_hasDerivAt (t : ℝ) :
    HasDerivAt TINT_CEX_00035_kernel (TINT_CEX_00035_kernelDeriv t) t := by
  by_cases h0 : t = 0
  · subst h0
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [TINT_CEX_00035_kernel, TINT_CEX_00035_kernelDeriv, ite_true, sub_zero]
    refine squeeze_zero_norm' ?_ (by
      exact (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).mono_left nhdsWithin_le_nhds)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1))]
      with h hh
    have hb := (kernel_bounds ⟨le_of_lt hh.1, le_of_lt hh.2⟩).1
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
    by_cases hh0 : h = 0
    · subst hh0; simp
    · rw [zero_add]
      calc |h|⁻¹ * |TINT_CEX_00035_kernel h|
          ≤ |h|⁻¹ * h ^ 2 := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = |h| := by rw [← sq_abs h]; field_simp [abs_ne_zero.mpr hh0]
  · have hEq : TINT_CEX_00035_kernel =ᶠ[𝓝 t]
        fun s => (1 - s ^ 2) ^ 2 * s ^ 2 * TINT_DEF_00013_sin (1 / s ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds h0] with s hs
      unfold TINT_CEX_00035_kernel; exact if_neg hs
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow_local 2 t)
    have h1ms : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hsq).congr_deriv (by ring)
    have h1ms2 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t := by
      have := h1ms.mul h1ms
      have heq : (fun s : ℝ => (1 - s ^ 2) ^ 2) = fun s => (1 - s ^ 2) * (1 - s ^ 2) := funext fun _ => sq _
      rw [heq]; exact this.congr_deriv (by ring)
    have hpoly : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2 * s ^ 2)
        (-4 * t ^ 3 * (1 - t ^ 2) + 2 * t * (1 - t ^ 2) ^ 2) t :=
      (h1ms2.mul hsq).congr_deriv (by ring)
    have hinv : HasDerivAt (fun s : ℝ => 1 / s ^ 2) (-2 / t ^ 3) t := by
      have hne : t ^ 2 ≠ 0 := pow_ne_zero 2 h0
      exact ((hasDerivAt_const t (1 : ℝ)).div hsq hne).congr_deriv (by field_simp [h0]; ring)
    have hsin : HasDerivAt (fun s : ℝ => TINT_DEF_00013_sin (1 / s ^ 2))
        (TINT_DEF_00013_cos (1 / t ^ 2) * (-2 / t ^ 3)) t := by
      have hd := (TINT_PRO_00021_deriv.2.2.2.1 (1 / t ^ 2)).comp t hinv
      exact hd
    have hprod := hpoly.mul hsin
    unfold TINT_CEX_00035_kernelDeriv; rw [if_neg h0]
    exact hprod.congr_deriv (by field_simp [h0]; ring)

private lemma kernelDeriv_continuousOn_ne_zero :
    ContinuousOn TINT_CEX_00035_kernelDeriv ({0}ᶜ) := by
  intro t ht
  have h0 : t ≠ 0 := ht
  have hEq : TINT_CEX_00035_kernelDeriv =ᶠ[𝓝 t]
      fun s => (-4 * s ^ 3 * (1 - s ^ 2) + 2 * s * (1 - s ^ 2) ^ 2) * TINT_DEF_00013_sin (1 / s ^ 2) -
        2 * (1 - s ^ 2) ^ 2 / s * TINT_DEF_00013_cos (1 / s ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds h0] with s hs
    unfold TINT_CEX_00035_kernelDeriv; exact if_neg hs
  have hsc : ContinuousAt (fun s : ℝ => TINT_DEF_00013_sin (1 / s ^ 2)) t :=
    ContinuousAt.comp (f := fun s : ℝ => 1 / s ^ 2) (g := TINT_DEF_00013_sin)
      (TINT_PRO_00021_deriv.2.2.2.1 (1 / t ^ 2)).continuousAt
      (continuousAt_const.div (continuous_pow 2).continuousAt (pow_ne_zero 2 h0))
  have hcc : ContinuousAt (fun s : ℝ => TINT_DEF_00013_cos (1 / s ^ 2)) t :=
    ContinuousAt.comp (f := fun s : ℝ => 1 / s ^ 2) (g := TINT_DEF_00013_cos)
      (TINT_PRO_00021_deriv.2.2.2.2 (1 / t ^ 2)).continuousAt
      (continuousAt_const.div (continuous_pow 2).continuousAt (pow_ne_zero 2 h0))
  have hcont : ContinuousAt
      (fun s => (-4 * s ^ 3 * (1 - s ^ 2) + 2 * s * (1 - s ^ 2) ^ 2) * TINT_DEF_00013_sin (1 / s ^ 2) -
        2 * (1 - s ^ 2) ^ 2 / s * TINT_DEF_00013_cos (1 / s ^ 2)) t :=
    (((continuous_const.mul (continuous_pow 3)).mul (continuous_const.sub (continuous_pow 2))).add
      ((continuous_const.mul continuous_id).mul ((continuous_const.sub (continuous_pow 2)).pow 2))).continuousAt.mul hsc |>.sub
      (((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).pow 2)).continuousAt.div
        continuousAt_id h0).mul hcc)
  exact (hcont.congr hEq.symm).continuousWithinAt

/-- Función `G(x) = ∑ g_k(x)` del Contraejemplo 12.3.6 (`a lo sumo un término no nulo`). -/
def TINT_CEX_00035_cantorSingularFun (x : ℝ) : ℝ :=
  if h : ∃ p : Σ n : ℕ, Fin (2 ^ n), x ∈ cantorGap p.1 p.2 then
    let p := h.choose
    (cantorGapHalf p.1 p.2) ^ 2 / 4 *
      TINT_CEX_00035_kernel ((x - cantorGapMid p.1 p.2) / cantorGapHalf p.1 p.2)
  else 0

/-- Derivada exacta `G'(x)` del Contraejemplo 12.3.6. -/
def TINT_CEX_00035_cantorSingularDeriv (x : ℝ) : ℝ :=
  if h : ∃ p : Σ n : ℕ, Fin (2 ^ n), x ∈ cantorGap p.1 p.2 then
    let p := h.choose
    cantorGapHalf p.1 p.2 / 4 *
      TINT_CEX_00035_kernelDeriv ((x - cantorGapMid p.1 p.2) / cantorGapHalf p.1 p.2)
  else 0

private lemma G_on_gap (n : ℕ) (j : Fin (2 ^ n)) {x : ℝ} (hx : x ∈ cantorGap n j) :
    TINT_CEX_00035_cantorSingularFun x =
      (cantorGapHalf n j) ^ 2 / 4 *
        TINT_CEX_00035_kernel ((x - cantorGapMid n j) / cantorGapHalf n j) ∧
    TINT_CEX_00035_cantorSingularDeriv x =
      cantorGapHalf n j / 4 *
        TINT_CEX_00035_kernelDeriv ((x - cantorGapMid n j) / cantorGapHalf n j) := by
  have hex : ∃ p : Σ m : ℕ, Fin (2 ^ m), x ∈ cantorGap p.1 p.2 := ⟨⟨n, j⟩, hx⟩
  have hEq : hex.choose = ⟨n, j⟩ := by
    by_contra hne
    exact Set.disjoint_left.mp (cantorGap_pairwise_disjoint hne) hex.choose_spec hx
  constructor
  · unfold TINT_CEX_00035_cantorSingularFun; rw [dif_pos hex, hEq]
  · unfold TINT_CEX_00035_cantorSingularDeriv; rw [dif_pos hex, hEq]

private lemma G_on_C {x : ℝ} (hx : x ∈ TINT_EXA_00003_cantorSet) :
    TINT_CEX_00035_cantorSingularFun x = 0 ∧ TINT_CEX_00035_cantorSingularDeriv x = 0 := by
  have hno : ¬ ∃ p : Σ m : ℕ, Fin (2 ^ m), x ∈ cantorGap p.1 p.2 := by
    rintro ⟨p, hp⟩
    exact Set.disjoint_left.mp (cantorGap_disjoint_C p.1 p.2) hp hx
  constructor
  · unfold TINT_CEX_00035_cantorSingularFun; rw [dif_neg hno]
  · unfold TINT_CEX_00035_cantorSingularDeriv; rw [dif_neg hno]

private lemma cos_ge_half_on_interval (j : ℕ) {t : ℝ}
    (ht1 : (Real.sqrt ((j : ℝ) * TINT_PRO_00021_pi + TINT_PRO_00021_pi / 4))⁻¹ ≤ t)
    (ht2 : t ≤ (Real.sqrt ((j : ℝ) * TINT_PRO_00021_pi))⁻¹)
    (hj : 1 ≤ j) :
    1 / 2 ≤ |TINT_DEF_00013_cos (1 / t ^ 2)| := by
  set π := TINT_PRO_00021_pi
  have hπ : 2 ≤ π := pi_ge_two
  have hjp : 0 < (j : ℝ) * π := by positivity
  have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) ht1
  have hu_ge : (j : ℝ) * π ≤ 1 / t ^ 2 := by
    have hmul : Real.sqrt ((j : ℝ) * π) * t ≤ Real.sqrt ((j : ℝ) * π) * (Real.sqrt ((j : ℝ) * π))⁻¹ :=
      mul_le_mul_of_nonneg_left ht2 (Real.sqrt_nonneg ((j : ℝ) * π))
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hjp).ne'] at hmul
    have hsq : Real.sqrt ((j : ℝ) * π) ^ 2 ≤ (1 / t) ^ 2 := by
      have : Real.sqrt ((j : ℝ) * π) ≤ 1 / t := (le_div_iff₀ ht_pos).mpr hmul
      nlinarith [Real.sqrt_nonneg ((j : ℝ) * π)]
    rw [Real.sq_sqrt (le_of_lt hjp)] at hsq
    simpa [div_pow] using hsq
  have hu_le : 1 / t ^ 2 ≤ (j : ℝ) * π + π / 4 := by
    have hmul := mul_le_mul_of_nonneg_left ht1 (Real.sqrt_nonneg ((j : ℝ) * π + π / 4))
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne'] at hmul
    have hsq : (1 / t) ^ 2 ≤ Real.sqrt ((j : ℝ) * π + π / 4) ^ 2 := by
      have : 1 / t ≤ Real.sqrt ((j : ℝ) * π + π / 4) := (div_le_iff₀ ht_pos).mpr hmul
      nlinarith [div_nonneg zero_le_one ht_pos.le]
    rw [Real.sq_sqrt (by linarith)] at hsq
    simpa [div_pow] using hsq
  set u := 1 / t ^ 2 - (j : ℝ) * π
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ π / 4 := by linarith
  have hrew : 1 / t ^ 2 = u + (j : ℝ) * π := by ring
  rw [hrew, (sin_cos_add_nat_pi u j).2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hcos_pos : 0 ≤ TINT_DEF_00013_cos u := le_of_lt (cos_pos_on_Ico_pi_half hu0 (by linarith))
  rw [abs_of_nonneg hcos_pos]
  -- On [0, π/4], sin u ≤ cos u so 2 cos² u ≥ sin² u + cos² u = 1 ⇒ cos u ≥ 1/√2 > 1/2
  have hsin_le_cos : TINT_DEF_00013_sin u ≤ TINT_DEF_00013_cos u := by
    have hdiff_mono : AntitoneOn (fun s => TINT_DEF_00013_cos s - TINT_DEF_00013_sin s) (Set.Icc 0 (π / 4)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact (fun s _ => ((TINT_PRO_00021_deriv.2.2.2.2 s).sub (TINT_PRO_00021_deriv.2.2.2.1 s)).continuousAt.continuousWithinAt)
      · exact (fun s _ => ((TINT_PRO_00021_deriv.2.2.2.2 s).sub (TINT_PRO_00021_deriv.2.2.2.1 s)).differentiableAt.differentiableWithinAt)
      · intro s hs; rw [interior_Icc] at hs
        have hd := ((TINT_PRO_00021_deriv.2.2.2.2 s).sub (TINT_PRO_00021_deriv.2.2.2.1 s)).deriv
        change deriv (fun r => TINT_DEF_00013_cos r - TINT_DEF_00013_sin r) s = _ at hd
        rw [hd]
        have hc := le_of_lt (cos_pos_on_Ico_pi_half hs.1.le (by linarith [hs.2]))
        have hs' := le_of_lt (sin_pos_on_Ioo_pi hs.1 (by linarith [hs.2]))
        linarith
    have hge : TINT_DEF_00013_cos (π / 4) - TINT_DEF_00013_sin (π / 4) ≤
        TINT_DEF_00013_cos u - TINT_DEF_00013_sin u :=
      hdiff_mono ⟨hu0, hu1⟩ ⟨by linarith, le_rfl⟩ hu1
    have hpi4 : TINT_DEF_00013_cos (π / 4) = TINT_DEF_00013_sin (π / 4) := by
      let E : ℝ → ℝ := fun r =>
        (TINT_DEF_00013_cos (π / 2 - r) - TINT_DEF_00013_sin r) *
          (TINT_DEF_00013_cos (π / 2 - r) - TINT_DEF_00013_sin r) +
        (TINT_DEF_00013_sin (π / 2 - r) - TINT_DEF_00013_cos r) *
          (TINT_DEF_00013_sin (π / 2 - r) - TINT_DEF_00013_cos r)
      have hEd : ∀ r : ℝ, HasDerivAt E 0 r := fun r => by
        have hd1 := ((TINT_PRO_00021_deriv.2.2.2.2 (π / 2 - r)).comp r
          ((hasDerivAt_const r (π / 2)).sub (hasDerivAt_id r))).sub (TINT_PRO_00021_deriv.2.2.2.1 r)
        have hd2 := ((TINT_PRO_00021_deriv.2.2.2.1 (π / 2 - r)).comp r
          ((hasDerivAt_const r (π / 2)).sub (hasDerivAt_id r))).sub (TINT_PRO_00021_deriv.2.2.2.2 r)
        exact ((hd1.mul hd1).add (hd2.mul hd2)).congr_deriv (by dsimp only [Function.comp_apply, Pi.sub_apply, id]; ring)
      have hconst : E (π / 4) = E 0 :=
        is_const_of_deriv_eq_zero (fun x => (hEd x).differentiableAt) (fun x => (hEd x).deriv) (π / 4) 0
      have hE0 : E 0 = 0 := by
        dsimp only [E]
        rw [sub_zero, TINT_PRO_00021_pi_and_zeros.2.2.1,
          TINT_PRO_00021_pi_and_zeros.2.2.2.1, TINT_PRO_00021_deriv.2.1, TINT_PRO_00021_deriv.2.2.1]
        ring
      rw [hE0] at hconst; dsimp only [E] at hconst
      rw [show π / 2 - π / 4 = π / 4 by ring] at hconst
      have hz1 : TINT_DEF_00013_cos (π / 4) - TINT_DEF_00013_sin (π / 4) = 0 := by nlinarith
      linarith
    linarith
  have hsin_nn : 0 ≤ TINT_DEF_00013_sin u := by
    rcases eq_or_lt_of_le hu0 with heq | hpos
    · rw [← heq, TINT_PRO_00021_deriv.2.1]
    · exact le_of_lt (sin_pos_on_Ioo_pi hpos (by linarith))
  have hp := TINT_PRO_00021_pythagorean u
  have hcos_sq : 1 / 2 ≤ TINT_DEF_00013_cos u ^ 2 := by nlinarith
  nlinarith

set_option maxHeartbeats 400000 in
/-- `TINT-CEX-00035`: Derivada en todo `[0, 1]` con conjunto no numerable de singularidades
`C ∪ {m_{n,j}} ⊆ S(G')`. -/
theorem TINT_CEX_00035_uncountable_singularities :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt TINT_CEX_00035_cantorSingularFun
        (TINT_CEX_00035_cantorSingularDeriv x) (Set.Icc 0 1) x) ∧
    (∀ x ∈ TINT_EXA_00003_cantorSet, TINT_CEX_00035_cantorSingularDeriv x = 0) ∧
    (∀ (n : ℕ) (j : Fin (2 ^ n)), TINT_CEX_00035_cantorSingularDeriv (cantorGapMid n j) = 0) ∧
    TINT_DEF_00023_BorelMeasurableR
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
        (extIndicator (Set.Icc 0 1) x)) ∧
    (TINT_EXA_00003_cantorSet ∪ (⋃ (n : ℕ) (j : Fin (2 ^ n)), {cantorGapMid n j}) ⊆
      TINT_DEF_00051_nonLocalL1Set (a := 0) (b := 1) TINT_CEX_00035_cantorSingularDeriv) ∧
    (¬ ∃ e : ℕ → TINT_DEF_00051_nonLocalL1Set (a := 0) (b := 1) TINT_CEX_00035_cantorSingularDeriv,
      Function.Surjective e) := by
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt TINT_CEX_00035_cantorSingularFun
        (TINT_CEX_00035_cantorSingularDeriv x) (Set.Icc 0 1) x := by
    intro x hx
    by_cases hxC : x ∈ TINT_EXA_00003_cantorSet
    · rw [(G_on_C hxC).2]
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine squeeze_zero_norm' ?_ (by
        have ht0 : Tendsto (fun y : ℝ => |y - x|) (𝓝[Set.Icc 0 1 \ {x}] x) (𝓝 0) :=
          ((continuous_id.sub continuous_const).abs.tendsto' x 0 (by simp)).mono_left nhdsWithin_le_nhds
        exact ht0)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := hy.1
      have hne : y ≠ x := hy.2
      rw [Real.norm_eq_abs, slope_def_field, (G_on_C hxC).1, sub_zero, abs_div]
      have hsq_bd : |TINT_CEX_00035_cantorSingularFun y| ≤ (y - x) ^ 2 := by
        by_cases hyC : y ∈ TINT_EXA_00003_cantorSet
        · rw [(G_on_C hyC).1, abs_zero]; exact sq_nonneg _
        · have hy_comp : y ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00003_cantorSet := ⟨hy01, hyC⟩
          rw [cantor_compl_eq_iUnion_gaps] at hy_comp
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy_comp
          obtain ⟨j, hgap⟩ := Set.mem_iUnion.mp hn
          rw [(G_on_gap n j hgap).1]
          set h := cantorGapHalf n j
          set m := cantorGapMid n j
          set t := (y - m) / h
          have hh_pos : 0 < h := cantorGapHalf_pos n j
          have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := by
            have hu : cantorGapLeft n j = m - h := by dsimp only [m, h, cantorGapMid, cantorGapHalf]; ring
            have hv : cantorGapRight n j = m + h := by dsimp only [m, h, cantorGapMid, cantorGapHalf]; ring
            constructor
            · exact (le_div_iff₀ hh_pos).mpr (by linarith [hgap.1])
            · exact (div_le_iff₀ hh_pos).mpr (by linarith [hgap.2])
          have h1mt : h * (1 - |t|) = min (y - cantorGapLeft n j) (cantorGapRight n j - y) := by
            rw [abs_div, abs_of_pos hh_pos]
            have hrew : h * (1 - |y - m| / h) = h - |y - m| := by field_simp [hh_pos.ne']
            rw [hrew]
            have hu : cantorGapLeft n j = m - h := by dsimp only [m, h, cantorGapMid, cantorGapHalf]; ring
            have hv : cantorGapRight n j = m + h := by dsimp only [m, h, cantorGapMid, cantorGapHalf]; ring
            by_cases hym : m ≤ y
            · rw [abs_of_nonneg (sub_nonneg.mpr hym)]
              have hmin : min (y - cantorGapLeft n j) (cantorGapRight n j - y) = cantorGapRight n j - y :=
                min_eq_right (by linarith)
              rw [hmin]; linarith
            · rw [abs_of_neg (sub_neg.mpr (not_le.mp hym))]
              have hmin : min (y - cantorGapLeft n j) (cantorGapRight n j - y) = y - cantorGapLeft n j :=
                min_eq_left (by linarith)
              rw [hmin]; linarith
          have hmin_le : min (y - cantorGapLeft n j) (cantorGapRight n j - y) ≤ |y - x| := by
            have hx_not : x ∉ cantorGap n j := Set.disjoint_left.mp (cantorGap_disjoint_C n j) |> fun f h => f h hxC
            rcases lt_or_gt_of_ne (show x ≠ y from hne.symm) with hlt | hgt
            · have hxu : x ≤ cantorGapLeft n j := by
                by_contra h1; push Not at h1
                exact hx_not ⟨h1, lt_trans hlt hgap.2⟩
              exact le_trans (min_le_left _ _) (by rw [abs_of_pos (sub_pos.mpr hlt)]; linarith)
            · have hxv : cantorGapRight n j ≤ x := by
                by_contra h1; push Not at h1
                exact hx_not ⟨lt_trans hgap.1 hgt, h1⟩
              exact le_trans (min_le_right _ _) (by rw [abs_of_neg (sub_neg.mpr hgt)]; linarith)
          have hkb := (kernel_bounds ht_Icc).2
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 4)]
          calc h ^ 2 / 4 * |TINT_CEX_00035_kernel t|
              ≤ h ^ 2 / 4 * (4 * (1 - |t|) ^ 2) := mul_le_mul_of_nonneg_left hkb (by positivity)
            _ = (h * (1 - |t|)) ^ 2 := by ring
            _ = (min (y - cantorGapLeft n j) (cantorGapRight n j - y)) ^ 2 := by rw [h1mt]
            _ ≤ |y - x| ^ 2 := by nlinarith [le_min (sub_pos.mpr hgap.1).le (sub_pos.mpr hgap.2).le]
            _ = (y - x) ^ 2 := sq_abs _
      calc |TINT_CEX_00035_cantorSingularFun y| / |y - x|
          ≤ (y - x) ^ 2 / |y - x| := div_le_div_of_nonneg_right hsq_bd (abs_nonneg _)
        _ = |y - x| := by rw [← sq_abs (y - x)]; field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hne)]
    · have hx_comp : x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00003_cantorSet := ⟨hx, hxC⟩
      rw [cantor_compl_eq_iUnion_gaps] at hx_comp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx_comp
      obtain ⟨j, hgap⟩ := Set.mem_iUnion.mp hn
      have hEq : TINT_CEX_00035_cantorSingularFun =ᶠ[𝓝 x]
          fun y => (cantorGapHalf n j) ^ 2 / 4 *
            TINT_CEX_00035_kernel ((y - cantorGapMid n j) / cantorGapHalf n j) := by
        filter_upwards [isOpen_Ioo.mem_nhds hgap] with y hy
        exact (G_on_gap n j hy).1
      have haff : HasDerivAt (fun y => (y - cantorGapMid n j) / cantorGapHalf n j)
          (1 / cantorGapHalf n j) x := by
        exact (((hasDerivAt_id x).sub (hasDerivAt_const x (cantorGapMid n j))).div_const
          (cantorGapHalf n j)).congr_deriv (by ring)
      have hd : HasDerivAt
          (fun y => (cantorGapHalf n j) ^ 2 / 4 *
            TINT_CEX_00035_kernel ((y - cantorGapMid n j) / cantorGapHalf n j))
          (cantorGapHalf n j / 4 *
            TINT_CEX_00035_kernelDeriv ((x - cantorGapMid n j) / cantorGapHalf n j)) x := by
        have hpos_h := (cantorGapHalf_pos n j).ne'
        exact (((kernel_hasDerivAt ((x - cantorGapMid n j) / cantorGapHalf n j)).comp x haff).const_mul
          ((cantorGapHalf n j) ^ 2 / 4)).congr_deriv (by field_simp [hpos_h])
      rw [(G_on_gap n j hgap).2]
      exact (hd.congr_of_eventuallyEq hEq).hasDerivWithinAt
  have hG'_on_mid : ∀ (n : ℕ) (j : Fin (2 ^ n)),
      TINT_CEX_00035_cantorSingularDeriv (cantorGapMid n j) = 0 := fun n j => by
    have hmem : cantorGapMid n j ∈ cantorGap n j := by
      have hb := cantorGap_bounds n j; unfold cantorGap cantorGapMid; constructor <;> linarith
    rw [(G_on_gap n j hmem).2]; simp [TINT_CEX_00035_kernelDeriv]
  have hBorel : TINT_DEF_00023_BorelMeasurableR
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
        (extIndicator (Set.Icc 0 1) x)) := fun c => by
    let Z : Set ℝ := TINT_EXA_00003_cantorSet ∪ ⋃ (n : ℕ) (j : Fin (2 ^ n)), {cantorGapMid n j}
    have hZ_b : Z ∈ TINT_DEF_00019_borelSigmaR.sets :=
      TINT_DEF_00019_borelSigmaR.union_mem
        (isClosed_mem_borelR TINT_PRO_00015_cantor_structure.2.2.2.2.2.1)
        (countable_mem_borelR (Set.countable_iUnion fun n => Set.to_countable _))
    have hU_all_b : (⋃ (n : ℕ) (j : Fin (2 ^ n)),
        { x ∈ cantorGap n j \ {cantorGapMid n j} | c < TINT_CEX_00035_cantorSingularDeriv x }) ∈
        TINT_DEF_00019_borelSigmaR.sets :=
      isOpen_mem_borelR (isOpen_iUnion fun n => isOpen_iUnion fun j => by
        have hU_open : IsOpen (cantorGap n j \ {cantorGapMid n j}) :=
          isOpen_Ioo.sdiff isClosed_singleton
        have hcont : ContinuousOn TINT_CEX_00035_cantorSingularDeriv (cantorGap n j \ {cantorGapMid n j}) := by
          intro x hx
          have hEq : TINT_CEX_00035_cantorSingularDeriv =ᶠ[𝓝 x]
              fun y => cantorGapHalf n j / 4 *
                TINT_CEX_00035_kernelDeriv ((y - cantorGapMid n j) / cantorGapHalf n j) := by
            filter_upwards [isOpen_Ioo.mem_nhds hx.1] with y hy
            exact (G_on_gap n j hy).2
          have hne_arg : (x - cantorGapMid n j) / cantorGapHalf n j ≠ 0 :=
            div_ne_zero (sub_ne_zero.mpr hx.2) (cantorGapHalf_pos n j).ne'
          have hka : ContinuousAt TINT_CEX_00035_kernelDeriv ((x - cantorGapMid n j) / cantorGapHalf n j) :=
            (kernelDeriv_continuousOn_ne_zero _ hne_arg).continuousAt (isOpen_compl_singleton.mem_nhds hne_arg)
          have hlin : ContinuousAt (fun y => (y - cantorGapMid n j) / cantorGapHalf n j) x :=
            (continuousAt_id.sub continuousAt_const).div_const _
          have hca : ContinuousAt
              (fun y => cantorGapHalf n j / 4 *
                TINT_CEX_00035_kernelDeriv ((y - cantorGapMid n j) / cantorGapHalf n j)) x :=
            continuousAt_const.mul (ContinuousAt.comp (g := TINT_CEX_00035_kernelDeriv) hka hlin)
          exact (hca.congr hEq.symm).continuousWithinAt
        exact hcont.isOpen_inter_preimage hU_open isOpen_Ioi)
    by_cases hc0 : c < 0
    · have hEq : { x | TINT_DEF_00015_ExtReal.finite c <
          TINT_CNV_00002_mulMeasure (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
            (extIndicator (Set.Icc 0 1) x) } =
          (Set.Icc (0 : ℝ) 1)ᶜ ∪ Z ∪ ⋃ (n : ℕ) (j : Fin (2 ^ n)),
            { x ∈ cantorGap n j \ {cantorGapMid n j} | c < TINT_CEX_00035_cantorSingularDeriv x } := by
        ext x; by_cases hx01 : x ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.mem_setOf_eq, mulMeasure_indicator_pos hx01]
          change c < TINT_CEX_00035_cantorSingularDeriv x ↔ _
          by_cases hxZ : x ∈ Z
          · have hz : TINT_CEX_00035_cantorSingularDeriv x = 0 := by
              rcases hxZ with hxC | hxm
              · exact (G_on_C hxC).2
              · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxm
                obtain ⟨j, rfl⟩ := Set.mem_iUnion.mp hn
                exact hG'_on_mid n j
            simp [hxZ, hz, hc0]
          · have hx_comp : x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00003_cantorSet :=
              ⟨hx01, fun h => hxZ (Or.inl h)⟩
            rw [cantor_compl_eq_iUnion_gaps] at hx_comp
            obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx_comp
            obtain ⟨j, hgap⟩ := Set.mem_iUnion.mp hn
            have hx_ne : x ≠ cantorGapMid n j := fun h =>
              hxZ (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, h⟩⟩))
            simp only [Set.mem_union, Set.mem_compl_iff, hx01, not_true_eq_false, hxZ, or_self,
              false_or, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · intro hlt; exact ⟨n, j, ⟨hgap, hx_ne⟩, hlt⟩
            · rintro ⟨_, _, _, hlt⟩; exact hlt
        · rw [Set.mem_setOf_eq, mulMeasure_indicator_neg hx01]
          simp [hx01, hc0]
      rw [hEq]
      exact TINT_DEF_00019_borelSigmaR.union_mem
        (TINT_DEF_00019_borelSigmaR.union_mem
          (TINT_DEF_00019_borelSigmaR.compl_mem (isClosed_mem_borelR isClosed_Icc)) hZ_b) hU_all_b
    · have hEq : { x | TINT_DEF_00015_ExtReal.finite c <
          TINT_CNV_00002_mulMeasure (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
            (extIndicator (Set.Icc 0 1) x) } =
          ⋃ (n : ℕ) (j : Fin (2 ^ n)),
            { x ∈ cantorGap n j \ {cantorGapMid n j} | c < TINT_CEX_00035_cantorSingularDeriv x } := by
        ext x; by_cases hx01 : x ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.mem_setOf_eq, mulMeasure_indicator_pos hx01]
          change c < TINT_CEX_00035_cantorSingularDeriv x ↔ _
          by_cases hxZ : x ∈ Z
          · have hz : TINT_CEX_00035_cantorSingularDeriv x = 0 := by
              rcases hxZ with hxC | hxm
              · exact (G_on_C hxC).2
              · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxm
                obtain ⟨j, rfl⟩ := Set.mem_iUnion.mp hn
                exact hG'_on_mid n j
            simp only [hz, hc0, false_iff, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_sdiff,
              Set.mem_singleton_iff, not_exists, not_and]
            rintro n j ⟨hg, hne⟩
            rcases hxZ with hxC | hxm
            · exact (Set.disjoint_left.mp (cantorGap_disjoint_C n j) hg hxC).elim
            · obtain ⟨n', hn'⟩ := Set.mem_iUnion.mp hxm
              obtain ⟨j', rfl⟩ := Set.mem_iUnion.mp hn'
              have hb' := cantorGap_bounds n' j'
              have hmem' : cantorGapMid n' j' ∈ cantorGap n' j' := by
                unfold cantorGap cantorGapMid; constructor <;> linarith
              by_cases heq : (⟨n, j⟩ : Σ m : ℕ, Fin (2 ^ m)) = ⟨n', j'⟩
              · cases heq; exact (hne rfl).elim
              · exact (Set.disjoint_left.mp (cantorGap_pairwise_disjoint heq) hg hmem').elim
          · have hx_comp : x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00003_cantorSet :=
              ⟨hx01, fun h => hxZ (Or.inl h)⟩
            rw [cantor_compl_eq_iUnion_gaps] at hx_comp
            obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx_comp
            obtain ⟨j, hgap⟩ := Set.mem_iUnion.mp hn
            have hx_ne : x ≠ cantorGapMid n j := fun h =>
              hxZ (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, h⟩⟩))
            simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨fun hlt => ⟨n, j, ⟨hgap, hx_ne⟩, hlt⟩, fun ⟨_, _, _, hlt⟩ => hlt⟩
        · rw [Set.mem_setOf_eq, mulMeasure_indicator_neg hx01]
          simp only [show ¬ (TINT_DEF_00015_ExtReal.finite c < .finite 0) from hc0, false_iff,
            Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_sdiff, not_exists, not_and]
          rintro n j ⟨hg, _⟩
          have hb := cantorGap_bounds n j
          exact (hx01 ⟨by linarith [hb.1, hg.1], by linarith [hb.2.2, hg.2]⟩).elim
      rw [hEq]; exact hU_all_b
  -- Part (3): m_{n,j} ∈ S(G') by direct harmonic lower bound on disjoint subintervals
  have hmid_in_S : ∀ (n : ℕ) (j : Fin (2 ^ n)),
      cantorGapMid n j ∈ TINT_DEF_00051_nonLocalL1Set (a := 0) (b := 1) TINT_CEX_00035_cantorSingularDeriv := by
    intro n j
    have hb := cantorGap_bounds n j
    have hmid_mem : cantorGapMid n j ∈ Set.Icc (0 : ℝ) 1 := by
      unfold cantorGapMid; constructor <;> linarith
    refine ⟨hmid_mem, fun ⟨r, hr, hL1⟩ => ?_⟩
    set h := cantorGapHalf n j
    set m := cantorGapMid n j
    set π := TINT_PRO_00021_pi
    have hh_pos : 0 < h := cantorGapHalf_pos n j
    have hπ : 2 ≤ π := pi_ge_two
    let δ : ℝ := min (1 / 2) (r / h)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr hh_pos)
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have hδh_le : δ * h ≤ r := (le_div_iff₀ hh_pos).mp (min_le_right _ _)
    let lo : ℕ → ℝ := fun k => (Real.sqrt ((k : ℝ) * π + π / 4))⁻¹
    let hi : ℕ → ℝ := fun k => (Real.sqrt ((k : ℝ) * π))⁻¹
    let j₀ : ℕ := max 400 (Nat.ceil (1 / (π * δ ^ 2)) + 1)
    have hj₀_ge : 400 ≤ j₀ := le_max_left _ _
    have hhi_lt_δ : ∀ k : ℕ, j₀ ≤ k → hi k < δ := fun k hk => by
      have hk1 : (Nat.ceil (1 / (π * δ ^ 2)) : ℝ) + 1 ≤ k := by
        have : Nat.ceil (1 / (π * δ ^ 2)) + 1 ≤ k := le_trans (le_max_right _ _) hk
        exact_mod_cast this
      have hceil := Nat.le_ceil (1 / (π * δ ^ 2))
      have hgt : 1 / (π * δ ^ 2) < (k : ℝ) := by linarith
      have hprod : 1 < (k : ℝ) * π * δ ^ 2 := by
        have := (div_lt_iff₀ (by positivity : 0 < π * δ ^ 2)).mp hgt; linarith
      have hsq : 1 < (Real.sqrt ((k : ℝ) * π) * δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      have h1lt : 1 < Real.sqrt ((k : ℝ) * π) * δ := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg ((k : ℝ) * π)) hδ_pos.le]
      dsimp only [hi]
      have hsr_pos : 0 < Real.sqrt ((k : ℝ) * π) :=
        Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast (show 0 < k by omega)) (by linarith))
      rw [inv_lt_iff_one_lt_mul₀ hsr_pos]; linarith
    have hlo_lt_hi : ∀ k : ℕ, 1 ≤ k → 0 < lo k ∧ lo k < hi k := fun k hk => by
      have hkp : 0 < (k : ℝ) * π := by positivity
      exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr (by linarith)),
        inv_strictAnti₀ (Real.sqrt_pos.mpr hkp) (Real.sqrt_lt_sqrt hkp.le (by linarith))⟩
    have hhi_succ_lt_lo : ∀ k : ℕ, 1 ≤ k → hi (k + 1) < lo k := fun k _ => by
      have h1 : 0 < (k : ℝ) * π + π / 4 := by positivity
      have h2 : (k : ℝ) * π + π / 4 < ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith
      exact inv_strictAnti₀ (Real.sqrt_pos.mpr h1) (Real.sqrt_lt_sqrt h1.le h2)
    have hdisj : ∀ k₁ k₂ : ℕ, j₀ ≤ k₁ → j₀ ≤ k₂ → k₁ ≠ k₂ →
        Disjoint (Set.Icc (m + h * lo k₁) (m + h * hi k₁))
                 (Set.Icc (m + h * lo k₂) (m + h * hi k₂)) := fun k₁ k₂ hk₁ hk₂ hne => by
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hdec : ∀ p q : ℕ, j₀ ≤ p → p < q → hi q < lo p := fun p q hp hpq => by
        have hmono : hi q ≤ hi (p + 1) :=
          inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hpq) (by linarith)))
        exact lt_of_le_of_lt hmono (hhi_succ_lt_lo p (by omega))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hdec k₁ k₂ hk₁ hlt; nlinarith [hx1.1, hx2.2]
      · have := hdec k₂ k₁ hk₂ hgt; nlinarith [hx2.1, hx1.2]
    have hlen_lb : ∀ k : ℕ, j₀ ≤ k →
        1 / (16 * Real.sqrt (2 * π) * (k : ℝ) * Real.sqrt k) ≤ hi k - lo k := fun k hk => by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hkp : 0 < (k : ℝ) * π := by positivity
      have hq : 0 < (k : ℝ) * π + π / 4 := by linarith
      have hsr1 : 0 < Real.sqrt ((k : ℝ) * π) := Real.sqrt_pos.mpr hkp
      have hsr2 : 0 < Real.sqrt ((k : ℝ) * π + π / 4) := Real.sqrt_pos.mpr hq
      have hsr_le : Real.sqrt ((k : ℝ) * π + π / 4) ≤ Real.sqrt (2 * (k : ℝ) * π) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hdiff : hi k - lo k = (π / 4) / (Real.sqrt ((k : ℝ) * π + π / 4) * Real.sqrt ((k : ℝ) * π) *
          (Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π))) := by
        dsimp only [hi, lo]
        have hsqd : (Real.sqrt ((k : ℝ) * π + π / 4) - Real.sqrt ((k : ℝ) * π)) *
            (Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π)) = π / 4 := by
          nlinarith [Real.sq_sqrt hq.le, Real.sq_sqrt hkp.le]
        rw [inv_sub_inv hsr1.ne' hsr2.ne', div_eq_div_iff (mul_ne_zero hsr1.ne' hsr2.ne') (by positivity)]
        have := congrArg (· * (Real.sqrt ((k : ℝ) * π + π / 4) * Real.sqrt ((k : ℝ) * π))) hsqd
        linarith
      rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : Real.sqrt ((k : ℝ) * π) ≤ Real.sqrt (2 * (k : ℝ) * π) := Real.sqrt_le_sqrt (by nlinarith)
      have h2 : Real.sqrt ((k : ℝ) * π + π / 4) * Real.sqrt ((k : ℝ) * π) ≤ 2 * (k : ℝ) * π := by
        calc Real.sqrt ((k : ℝ) * π + π / 4) * Real.sqrt ((k : ℝ) * π)
            ≤ Real.sqrt (2 * (k : ℝ) * π) * Real.sqrt (2 * (k : ℝ) * π) :=
              mul_le_mul hsr_le h1 hsr1.le (Real.sqrt_nonneg _)
          _ = 2 * (k : ℝ) * π := Real.mul_self_sqrt (by positivity)
      have h3 : Real.sqrt ((k : ℝ) * π + π / 4) + Real.sqrt ((k : ℝ) * π) ≤
          2 * Real.sqrt (2 * π) * Real.sqrt k := by
        have h4 : Real.sqrt (2 * (k : ℝ) * π) = Real.sqrt (2 * π) * Real.sqrt k := by
          rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]; congr 1; ring
        linarith
      have hden := mul_le_mul h2 h3 (by positivity) (by positivity)
      nlinarith
    have hval_lb : ∀ k : ℕ, j₀ ≤ k → ∀ x ∈ Set.Icc (m + h * lo k) (m + h * hi k),
        h / 4 * (9 / 32 * Real.sqrt ((k : ℝ) * π)) ≤ |TINT_CEX_00035_cantorSingularDeriv x| := by
      intro k hk x hx
      have hlh := hlo_lt_hi k (by omega)
      have hhiδ := hhi_lt_δ k hk
      have ht_ge : lo k ≤ (x - m) / h := (le_div_iff₀ hh_pos).mpr (by linarith [hx.1])
      have ht_le : (x - m) / h ≤ hi k := (div_le_iff₀ hh_pos).mpr (by linarith [hx.2])
      set t := (x - m) / h
      have ht_pos : 0 < t := lt_of_lt_of_le hlh.1 ht_ge
      have ht_lt_half : t < 1 / 2 := lt_of_lt_of_le (lt_of_le_of_lt ht_le hhiδ) hδ_le
      have hx_gap : x ∈ cantorGap n j := by
        have hu : cantorGapLeft n j = m - h := by dsimp only [m, h, cantorGapMid, cantorGapHalf]; ring
        have hv : cantorGapRight n j = m + h := by dsimp only [m, h, cantorGapMid, cantorGapHalf]; ring
        constructor
        · rw [hu]; have : 0 < h * t := mul_pos hh_pos ht_pos
          have : h * t = x - m := by dsimp only [t]; field_simp [hh_pos.ne']
          linarith
        · rw [hv]; have : h * t = x - m := by dsimp only [t]; field_simp [hh_pos.ne']
          have : h * t < h := by nlinarith
          linarith
      rw [(G_on_gap n j hx_gap).2, abs_mul, abs_of_pos (by positivity : 0 < h / 4)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold TINT_CEX_00035_kernelDeriv; rw [if_neg ht_pos.ne']
      have h1mt2_ge : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt_half]
      have h1mt2_le : 1 - t ^ 2 ≤ 1 := by nlinarith only [sq_nonneg t]
      have hsin_le : |TINT_DEF_00013_sin (1 / t ^ 2)| ≤ 1 := by
        have hp := TINT_PRO_00021_pythagorean (1 / t ^ 2)
        nlinarith only [hp, sq_nonneg (TINT_DEF_00013_cos (1 / t ^ 2)),
          sq_abs (TINT_DEF_00013_sin (1 / t ^ 2)), abs_nonneg (TINT_DEF_00013_sin (1 / t ^ 2))]
      have hsin_term : |(-4 * t ^ 3 * (1 - t ^ 2) + 2 * t * (1 - t ^ 2) ^ 2) * TINT_DEF_00013_sin (1 / t ^ 2)| ≤ 6 := by
        rw [abs_mul]
        have hcoef : |-4 * t ^ 3 * (1 - t ^ 2) + 2 * t * (1 - t ^ 2) ^ 2| ≤ 6 := by
          have ht1 : t ≤ 1 := by linarith only [ht_lt_half]
          have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht_pos.le ht1
          have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht_pos.le 3
          have h1 : |-4 * t ^ 3 * (1 - t ^ 2)| ≤ 4 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [h1mt2_ge] : 0 ≤ 1 - t ^ 2),
                abs_of_nonneg ht3_nn, show |(-4 : ℝ)| = 4 by norm_num]
            nlinarith only [ht3, ht3_nn, h1mt2_ge, h1mt2_le]
          have h2 : |2 * t * (1 - t ^ 2) ^ 2| ≤ 2 := by
            have hsq1 : (1 - t ^ 2) ^ 2 ≤ 1 := by nlinarith only [h1mt2_ge, h1mt2_le]
            rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht_pos.le) (sq_nonneg _))]
            nlinarith only [ht_pos, ht1, hsq1, sq_nonneg (1 - t ^ 2)]
          calc |-4 * t ^ 3 * (1 - t ^ 2) + 2 * t * (1 - t ^ 2) ^ 2|
              ≤ |-4 * t ^ 3 * (1 - t ^ 2)| + |2 * t * (1 - t ^ 2) ^ 2| := abs_add_le _ _
            _ ≤ 4 + 2 := add_le_add h1 h2
            _ = 6 := by norm_num
        calc |-4 * t ^ 3 * (1 - t ^ 2) + 2 * t * (1 - t ^ 2) ^ 2| * |TINT_DEF_00013_sin (1 / t ^ 2)|
            ≤ 6 * 1 := mul_le_mul hcoef hsin_le (abs_nonneg _) (by norm_num)
          _ = 6 := by norm_num
      have hcos_ge := cos_ge_half_on_interval k ht_ge ht_le (by omega)
      have hinv_t : Real.sqrt ((k : ℝ) * π) ≤ 1 / t := by
        have hkp_pos : 0 < (k : ℝ) * π :=
          mul_pos (by exact_mod_cast (show 0 < k by omega)) (by linarith only [hπ])
        have hmul := mul_le_mul_of_nonneg_left ht_le (Real.sqrt_nonneg ((k : ℝ) * π))
        rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hkp_pos).ne'] at hmul
        exact (le_div_iff₀ ht_pos).mpr hmul
      have hcos_term : 9 / 16 * Real.sqrt ((k : ℝ) * π) ≤
          |2 * (1 - t ^ 2) ^ 2 / t * TINT_DEF_00013_cos (1 / t ^ 2)| := by
        have hpos_coef : 0 < 2 * (1 - t ^ 2) ^ 2 / t :=
          div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [h1mt2_ge]))) ht_pos
        rw [abs_mul, abs_of_pos hpos_coef]
        have hsq : 9 / 16 ≤ (1 - t ^ 2) ^ 2 := by nlinarith only [h1mt2_ge]
        calc 9 / 16 * Real.sqrt ((k : ℝ) * π)
            = 2 * (9 / 16) * Real.sqrt ((k : ℝ) * π) * (1 / 2) := by ring
          _ ≤ 2 * (1 - t ^ 2) ^ 2 * (1 / t) * |TINT_DEF_00013_cos (1 / t ^ 2)| := by
              refine mul_le_mul ?_ hcos_ge (by norm_num) (by positivity)
              refine mul_le_mul ?_ hinv_t (Real.sqrt_nonneg _) (by positivity)
              linarith only [hsq]
          _ = 2 * (1 - t ^ 2) ^ 2 / t * |TINT_DEF_00013_cos (1 / t ^ 2)| := by ring
      have hsr_ge : 28 ≤ Real.sqrt ((k : ℝ) * π) := by
        have hk400 : (400 : ℝ) ≤ k := by exact_mod_cast hj₀_ge.trans hk
        rw [show (28 : ℝ) = Real.sqrt (28 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_le_sqrt (by nlinarith only [hk400, hπ])
      have hrev := abs_sub_abs_le_abs_sub
        (2 * (1 - t ^ 2) ^ 2 / t * TINT_DEF_00013_cos (1 / t ^ 2))
        ((-4 * t ^ 3 * (1 - t ^ 2) + 2 * t * (1 - t ^ 2) ^ 2) * TINT_DEF_00013_sin (1 / t ^ 2))
      rw [abs_sub_comm] at hrev
      change 9 / 32 * Real.sqrt ((k : ℝ) * π) ≤
        |(-4 * t ^ 3 * (1 - t ^ 2) + 2 * t * (1 - t ^ 2) ^ 2) * TINT_DEF_00013_sin (1 / t ^ 2) -
          2 * (1 - t ^ 2) ^ 2 / t * TINT_DEF_00013_cos (1 / t ^ 2)|
      linarith only [hsin_term, hcos_term, hsr_ge, hrev]
    have hfin := ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hL1).2
    have hofReal_mono : ∀ {x y : ℝ}, x ≤ y → ofReal x ≤ ofReal y := fun hxy =>
      max_le_max_right 0 hxy
    cases hval : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun x => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
          (extIndicator (Set.Icc 0 1 ∩ Set.Ioo (m - r) (m + r)) x))) with
    | posInf => rw [hval] at hfin; exact (lt_irrefl _ hfin)
    | finite B hrB =>
      have hc_pos : 0 < h ^ 2 / 4 * (9 / 512 / Real.sqrt 2) := by positivity
      apply not_summable_harmonic_tail j₀ (by omega)
      refine ⟨B / (h ^ 2 / 4 * (9 / 512 / Real.sqrt 2)), fun M hM => ?_⟩
      let s := Finset.Icc j₀ M
      let E : ℕ → Set ℝ := fun k => Set.Icc (m + h * lo k) (m + h * hi k)
      let c : ℕ → ℝ := fun k => h / 4 * (9 / 32 * Real.sqrt ((k : ℝ) * π))
      have hpt : ∀ x : ℝ, ∑ k ∈ s, ofReal (c k) * TINT_DEF_00024_nnIndicator (E k) x ≤
          extAbs (TINT_CNV_00002_mulMeasure (ofRealFun TINT_CEX_00035_cantorSingularDeriv x)
            (extIndicator (Set.Icc 0 1 ∩ Set.Ioo (m - r) (m + r)) x)) := fun x => by
        by_cases hex : ∃ k ∈ s, x ∈ E k
        · obtain ⟨k, hk, hxk⟩ := hex
          rw [Finset.sum_eq_single k]
          · have hlh := hlo_lt_hi k (by have := (Finset.mem_Icc.mp hk).1; omega)
            have hhiδ := hhi_lt_δ k (Finset.mem_Icc.mp hk).1
            have hx_in : x ∈ Set.Icc 0 1 ∩ Set.Ioo (m - r) (m + r) := by
              have hu : cantorGapLeft n j = m - h := by dsimp only [m, h, cantorGapMid, cantorGapHalf]; ring
              have hv : cantorGapRight n j = m + h := by dsimp only [m, h, cantorGapMid, cantorGapHalf]; ring
              have hhi_le_1 : hi k < 1 := lt_of_lt_of_le hhiδ (le_trans hδ_le (by norm_num))
              have hmul_lo_pos : 0 < h * lo k := mul_pos hh_pos hlh.1
              have hmul_hi_lt_h : h * hi k < h := by
                have := mul_lt_mul_of_pos_left hhi_le_1 hh_pos; linarith only [this]
              have hmul_hi_lt_r : h * hi k < r :=
                lt_of_lt_of_le (mul_lt_mul_of_pos_left hhiδ hh_pos) (by rw [mul_comm]; exact hδh_le)
              refine ⟨⟨by linarith only [hxk.1, hb.1, hu, hmul_lo_pos, hh_pos],
                       by linarith only [hxk.2, hb.2.2, hv, hmul_hi_lt_h]⟩,
                      by linarith only [hxk.1, hr, hmul_lo_pos],
                      by linarith only [hxk.2, hmul_hi_lt_r]⟩
            rw [TINT_DEF_00024_nnIndicator, if_pos hxk, mul_one, extAbs_mulIndicator_pos hx_in]
            rw [show extAbs (ofRealFun TINT_CEX_00035_cantorSingularDeriv x) =
                ofReal |TINT_CEX_00035_cantorSingularDeriv x| from Chapter6.DominatedConvergence.extAbs_finite _]
            exact hofReal_mono (hval_lb k (Finset.mem_Icc.mp hk).1 x hxk)
          · intro k' hk' hne
            have hnot : x ∉ E k' := Set.disjoint_left.mp
              (hdisj k k' (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk').1 hne.symm) hxk
            simp [TINT_DEF_00024_nnIndicator, hnot]
          · intro hn; exact (hn hk).elim
        · push Not at hex
          have hz : ∑ k ∈ s, ofReal (c k) * TINT_DEF_00024_nnIndicator (E k) x = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [TINT_DEF_00024_nnIndicator, hex k hk]
          rw [hz]; exact zero_le _
      have hint_le := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hpt
      rw [hval, nnIntegral_finset_sum_indicators s E c
        (fun _ _ => isClosed_mem_lebesgueSigma1D isClosed_Icc)
        (fun _ _ => by dsimp only [c]; positivity)] at hint_le
      have hterm_le : ∀ k ∈ s,
          ofReal (h ^ 2 / 4 * (9 / 512 / Real.sqrt 2) * (1 / (k : ℝ))) ≤
          ofReal (c k) * TINT_DEF_00022_lebesgueMeasure1D.toFun (E k) := fun k hk => by
        have hk_ge := (Finset.mem_Icc.mp hk).1
        have hlh := hlo_lt_hi k (by omega)
        have hle_m : m + h * lo k ≤ m + h * hi k := by nlinarith [hlh.2, hh_pos]
        have hvol := (AbsoluteObstruction.lebesgue1D_Icc_mem_and_vol hle_m).2
        have hlen_nn : 0 ≤ (m + h * hi k) - (m + h * lo k) := by linarith only [hle_m]
        have hck_nn : 0 ≤ c k := by dsimp only [c]; positivity
        rw [hvol, ofReal_mul_nn hck_nn hlen_nn]
        refine hofReal_mono ?_
        have hlen := hlen_lb k hk_ge
        have hkp_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        calc h ^ 2 / 4 * (9 / 512 / Real.sqrt 2) * (1 / (k : ℝ))
            = c k * (h * (1 / (16 * Real.sqrt (2 * π) * (k : ℝ) * Real.sqrt k))) := by
              dsimp only [c]
              have hsr_prod : Real.sqrt ((k : ℝ) * π) = Real.sqrt k * Real.sqrt π :=
                Real.sqrt_mul hkp_pos.le π
              have hsr_2pi : Real.sqrt (2 * π) = Real.sqrt 2 * Real.sqrt π :=
                Real.sqrt_mul (by norm_num) π
              rw [hsr_prod, hsr_2pi]
              field_simp [hkp_pos.ne', (Real.sqrt_pos.mpr hkp_pos).ne',
                (Real.sqrt_pos.mpr (by linarith : 0 < π)).ne',
                (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
              ring
          _ ≤ c k * (h * (hi k - lo k)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen hh_pos.le)
                (by dsimp only [c]; positivity)
          _ = c k * ((m + h * hi k) - (m + h * lo k)) := by ring
      have hsum_le : ofReal (h ^ 2 / 4 * (9 / 512 / Real.sqrt 2) * ∑ k ∈ s, (1 : ℝ) / (k : ℝ)) ≤
          TINT_DEF_00015_NNExtReal.finite B hrB := by
        refine le_trans ?_ hint_le
        have hsum_ofR : ∀ (t : Finset ℕ),
            ofReal (∑ k ∈ t, h ^ 2 / 4 * (9 / 512 / Real.sqrt 2) * (1 / (k : ℝ))) =
            ∑ k ∈ t, ofReal (h ^ 2 / 4 * (9 / 512 / Real.sqrt 2) * (1 / (k : ℝ))) := fun t => by
          induction t using Finset.induction with
          | empty => simp [zero_def]
          | insert a t ha iht =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha,
                ofReal_add_nn (by positivity) (Finset.sum_nonneg fun _ _ => by positivity), iht]
        rw [Finset.mul_sum, hsum_ofR]
        exact Finset.sum_le_sum hterm_le
      have hr_le : h ^ 2 / 4 * (9 / 512 / Real.sqrt 2) * ∑ k ∈ s, (1 : ℝ) / (k : ℝ) ≤ B := by
        have hnn_lhs : 0 ≤ h ^ 2 / 4 * (9 / 512 / Real.sqrt 2) * ∑ k ∈ s, (1 : ℝ) / (k : ℝ) :=
          mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ => by positivity)
        rw [ofReal_of_nonneg hnn_lhs] at hsum_le
        exact hsum_le
      exact (le_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hr_le)
  have hsub_S : TINT_EXA_00003_cantorSet ∪ (⋃ (n : ℕ) (j : Fin (2 ^ n)), {cantorGapMid n j}) ⊆
      TINT_DEF_00051_nonLocalL1Set (a := 0) (b := 1) TINT_CEX_00035_cantorSingularDeriv := by
    have hclosed := (TINT_PRO_00057_nonLocalL1Set_props zero_lt_one TINT_CEX_00035_cantorSingularDeriv).1.1
    intro x hx
    rcases hx with hxC | hxm
    · by_contra hxnot
      have hopen : IsOpen (TINT_DEF_00051_nonLocalL1Set (a := 0) (b := 1) TINT_CEX_00035_cantorSingularDeriv)ᶜ :=
        hclosed.isOpen_compl
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hxnot
      have hex_n : ∃ n : ℕ, (1 / 3 : ℝ) ^ n < r := by
        have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
        obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ht r hr
        exact ⟨n, by have := hn n le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this⟩
      obtain ⟨n, hpow_lt⟩ := hex_n
      have hxn : x ∈ TINT_EXA_00003_cantorStage n := Set.mem_iInter.mp hxC n
      rw [TINT_PRO_00015_cantor_structure.1 n] at hxn
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxn
      have hmid_in : cantorGapMid n j ∈ Set.Icc (TINT_PRO_00015_cantorLeft n j.val)
          (TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ n) := by
        have hpow : (1 / 3 : ℝ) ^ n = 3 * (1 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
        have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (n + 1) := by positivity
        unfold cantorGapMid cantorGapLeft cantorGapRight; constructor <;> linarith
      have hdist : dist (cantorGapMid n j) x < r := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hj.1, hj.2, hmid_in.1, hmid_in.2]
      exact hball hdist (hmid_in_S n j)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxm
      obtain ⟨j, rfl⟩ := Set.mem_iUnion.mp hn
      exact hmid_in_S n j
  have hunc : ¬ ∃ e : ℕ → TINT_DEF_00051_nonLocalL1Set (a := 0) (b := 1) TINT_CEX_00035_cantorSingularDeriv,
      Function.Surjective e := by
    rintro ⟨e, he⟩
    obtain ⟨x, hxC, hne⟩ := TINT_PRO_00015_cantor_uncountable.1 (fun k => (e k).val)
    obtain ⟨k, hk⟩ := he ⟨x, hsub_S (Or.inl hxC)⟩
    exact hne k (congrArg Subtype.val hk).symm
  exact ⟨hderiv, fun _ hx => (G_on_C hx).2, hG'_on_mid, hBorel, hsub_S, hunc⟩

/-! ### `TINT-PRO-00058` (§12.4.1) — Pasos de Cauchy (C) y Harnack (H) de Denjoy -/

/-- `TINT-PRO-00058` (Parte 1 — Paso de Cauchy): si `F` es continua en `[u, v]` y cumple el TFC
de Lebesgue en todo compacto `[α, β] ⊂ (u, v)`, entonces el límite bilateral existe y vale `F v - F u`. -/
theorem TINT_PRO_00058_cauchy_step {u v : ℝ} (huv : u < v) {F F' : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Icc u v))
    (hftc : ∀ α β : ℝ, u < α → α < β → β < v →
      TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator (Set.Icc α β) x)) ∧
      F β - F α = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc α β) (ofRealFun F')) :
    Tendsto (fun p : ℝ × ℝ =>
        TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc p.1 p.2) (ofRealFun F'))
      (𝓝[>] u ×ˢ 𝓝[<] v) (𝓝 (F v - F u)) := by
  have h1 : Tendsto (fun α : ℝ => F α) (𝓝[>] u) (𝓝 (F u)) :=
    (hcont u ⟨le_rfl, huv.le⟩).mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds huv)] with x hx1 hx2
      exact ⟨le_of_lt hx1, le_of_lt hx2⟩))
  have h2 : Tendsto (fun β : ℝ => F β) (𝓝[<] v) (𝓝 (F v)) :=
    (hcont v ⟨huv.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds huv)] with x hx1 hx2
      exact ⟨le_of_lt hx2, le_of_lt hx1⟩))
  have hlim : Tendsto (fun p : ℝ × ℝ => F p.2 - F p.1) (𝓝[>] u ×ˢ 𝓝[<] v) (𝓝 (F v - F u)) :=
    (h2.comp tendsto_snd).sub (h1.comp tendsto_fst)
  refine hlim.congr' ?_
  have hm : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  have hS1 : Set.Ioo u ((u + v) / 2) ∈ 𝓝[>] u :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hm.1))
  have hS2 : Set.Ioo ((u + v) / 2) v ∈ 𝓝[<] v :=
    Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hm.2)) self_mem_nhdsWithin
  filter_upwards [Filter.prod_mem_prod hS1 hS2] with p hp
  exact (hftc p.1 p.2 hp.1.1 (lt_trans hp.1.2 hp.2.1) hp.2.2).2

/-- Interpolación lineal `F̃` por los huecos abiertos `{(u_k, v_k)}_{k ∈ K}` de `[a, b] \ E`. -/
def TINT_PRO_00058_linearInterp (K : Set ℕ) (u v : ℕ → ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ k ∈ K, x ∈ Set.Ioo (u k) (v k) then
    let k := h.choose
    F (u k) + (F (v k) - F (u k)) / (v k - u k) * (x - u k)
  else F x

private lemma l1Integrable_restrict_meas_csd {A B : Set ℝ}
    (hAm : A ∈ TINT_DEF_00022_lebesgueSigma1D.sets) (hAB : A ⊆ B)
    {f : ℝ → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator B t))) :
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator A t)) := by
  have heq : (fun t => TINT_CNV_00002_mulMeasure (f t) (extIndicator A t)) =
      fun t => TINT_CNV_00002_mulMeasure
        (TINT_CNV_00002_mulMeasure (f t) (extIndicator B t))
        (extIndicator A t) := by
    ext t; by_cases h : t ∈ A
    · rw [mulMeasure_indicator_pos h, mulMeasure_indicator_pos h, mulMeasure_indicator_pos (hAB h)]
    · rw [mulMeasure_indicator_neg h, mulMeasure_indicator_neg h]
  rw [heq]
  refine (TINT_DEF_00028_l1Integrable_iff_abs _ _).mpr ⟨?_, ?_⟩
  · exact (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D hf.1
      (extMeasurable_indicator hAm)).2.2.1
  · refine lt_of_le_of_lt ?_ ((TINT_DEF_00028_l1Integrable_iff_abs _ _).mp hf).2
    refine (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => ?_
    by_cases h : t ∈ A
    · rw [extAbs_mulIndicator_pos h]
    · rw [extAbs_mulIndicator_neg h]; exact zero_le _

private lemma lebesgue1D_union_le (A B : Set ℝ)
    (hA : A ∈ TINT_DEF_00022_lebesgueSigma1D.sets)
    (hB : B ∈ TINT_DEF_00022_lebesgueSigma1D.sets) :
    TINT_DEF_00022_lebesgueMeasure1D.toFun (A ∪ B) ≤
      TINT_DEF_00022_lebesgueMeasure1D.toFun A + TINT_DEF_00022_lebesgueMeasure1D.toFun B := by
  have hsd : A ∪ B = A ∪ (B \ A) := (Set.union_sdiff_self).symm
  have hBmA : B \ A ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    TINT_DEF_00022_lebesgueSigma1D.inter_mem hB (TINT_DEF_00022_lebesgueSigma1D.compl_mem hA)
  rw [hsd, TINT_PRO_00026_union_disjoint TINT_DEF_00022_lebesgueMeasure1D hA hBmA disjoint_sdiff_self_right]
  have hle_B : TINT_DEF_00022_lebesgueMeasure1D.toFun (B \ A) ≤ TINT_DEF_00022_lebesgueMeasure1D.toFun B :=
    (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hBmA hB Set.sdiff_subset).2.1
  exact add_le_add' le_rfl hle_B

private lemma extMeasurable_of_ae_eq_lebesgue1D {f g : ℝ → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D f)
    (hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D (fun x => g x = f x)) :
    TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D g := fun r => by
  obtain ⟨N, hNm, hN0, hN⟩ := hae
  have hcomp : TINT_DEF_00020_IsComplete TINT_DEF_00022_lebesgueMeasure1D :=
    (TINT_THM_00024_caratheodory TINT_DEF_00022_lebesgueOuter1D).2
  have hEq : { x | TINT_DEF_00015_ExtReal.finite r < g x } =
      ({ x | TINT_DEF_00015_ExtReal.finite r < f x } \ N) ∪
      ({ x | TINT_DEF_00015_ExtReal.finite r < g x } ∩ N) := by
    ext x; by_cases hxN : x ∈ N
    · simp [hxN]
    · simp [hxN, hN x hxN]
  rw [hEq]
  exact TINT_DEF_00022_lebesgueSigma1D.union_mem
    (TINT_DEF_00022_lebesgueSigma1D.inter_mem (hf r) (TINT_DEF_00022_lebesgueSigma1D.compl_mem hNm))
    (hcomp N hNm hN0 _ Set.inter_subset_right)

private lemma isolated_points_countable (E : Set ℝ) :
    { x ∈ E | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ E, |y - x| < r → y = x }.Countable := by
  classical
  let E_iso := { x ∈ E | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ E, |y - x| < r → y = x }
  let pairOk : ℝ → ℚ × ℚ → Prop := fun x pq =>
    (pq.1 : ℝ) < x ∧ x < (pq.2 : ℝ) ∧ ∀ y ∈ E, (pq.1 : ℝ) < y → y < (pq.2 : ℝ) → y = x
  have hex : ∀ x ∈ E_iso, ∃ n : ℕ, ∃ pq : ℚ × ℚ, Encodable.decode n = some pq ∧ pairOk x pq := by
    rintro x ⟨_, r, hr, hiso⟩
    obtain ⟨p, _, hp2⟩ := exists_rat_btwn (by linarith : x - r < x)
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn (by linarith : x < x + r)
    exact ⟨Encodable.encode (p, q), (p, q), Encodable.encodek (p, q),
      hp2, hq1, fun y hy hpy hyq => hiso y hy (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  let f : ℝ → ℕ := fun x => if hx : x ∈ E_iso then Nat.find (hex x hx) else 0
  refine Set.countable_iff_exists_injOn.mpr ⟨f, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩
  dsimp only [f] at heq
  rw [dif_pos hx₁, dif_pos hx₂] at heq
  obtain ⟨pq₁, hd₁, hpq₁⟩ := Nat.find_spec (hex x₁ hx₁)
  obtain ⟨pq₂, hd₂, hpq₂⟩ := Nat.find_spec (hex x₂ hx₂)
  rw [heq, hd₂] at hd₁
  have hpq_eq : pq₁ = pq₂ := Option.some.inj hd₁.symm
  subst hpq_eq
  exact (hpq₁.2.2 x₂ hx₂.1 hpq₂.1 hpq₂.2.1).symm

/-- `TINT-PRO-00058` (Parte 2 — Paso de Harnack): si `F̃ ∈ AC([a, b])` y `F` es derivable
`λ₁`-c.t.p. en `E`, entonces `F' ∈ ℒ¹(E, λ₁)`, la serie de saltos `I_k = F(v_k) - F(u_k)`
converge absolutamente y `F b - F a = ∫_E F' dλ₁ + ∑_{k ∈ K} I_k`. -/
theorem TINT_PRO_00058_harnack_step {a b : ℝ} (hab : a < b)
    {E : Set ℝ} (hE_closed : IsClosed E) (hE_sub : E ⊆ Set.Icc a b) (haE : a ∈ E) (hbE : b ∈ E)
    {K : Set ℕ} {u v : ℕ → ℝ}
    (hgap_b : ∀ k ∈ K, a ≤ u k ∧ u k < v k ∧ v k ≤ b)
    (hgap_disj : ∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≠ k₂ → Disjoint (Set.Ioo (u k₁) (v k₁)) (Set.Ioo (u k₂) (v k₂)))
    (hcomp : Set.Icc a b \ E = ⋃ k ∈ K, Set.Ioo (u k) (v k))
    {F F' : ℝ → ℝ}
    (hF_deriv_ae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ E → HasDerivAt F (F' x) x))
    (hFtilde_ac : TINT_DEF_00045_IsACOnIcc a b (TINT_PRO_00058_linearInterp K u v F)) :
    let I : ℕ → ℝ := fun k => if k ∈ K then F (v k) - F (u k) else 0
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator E x)) ∧
    Summable (fun k : ℕ => |I k|) ∧
    F b - F a =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D E (ofRealFun F') +
      ∑' k : ℕ, I k := by
  intro I
  set Ftilde := TINT_PRO_00058_linearInterp K u v F
  have hFtilde_on_E : ∀ x ∈ E, Ftilde x = F x := fun x hx => by
    have hno : ¬ ∃ k ∈ K, x ∈ Set.Ioo (u k) (v k) := by
      rintro ⟨k, hk, hxI⟩
      have hmem : x ∈ Set.Icc a b \ E := by
        rw [hcomp]; exact Set.mem_biUnion hk hxI
      exact hmem.2 hx
    dsimp only [Ftilde, TINT_PRO_00058_linearInterp]; rw [dif_neg hno]
  have hFtilde_on_gap : ∀ k ∈ K, ∀ x ∈ Set.Ioo (u k) (v k),
      Ftilde x = F (u k) + (F (v k) - F (u k)) / (v k - u k) * (x - u k) := fun k hk x hx => by
    have hex : ∃ j ∈ K, x ∈ Set.Ioo (u j) (v j) := ⟨k, hk, hx⟩
    have heq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hgap_disj _ hex.choose_spec.1 k hk hne) hex.choose_spec.2 hx
    dsimp only [Ftilde, TINT_PRO_00058_linearInterp]; rw [dif_pos hex, heq]
  -- Apply TINT_THM_00056_lebesgue_ftc to Ftilde
  let fp : ℝ → ℝ := fun x =>
    if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt Ftilde L x } then deriv Ftilde x else 0
  have hftc := (TINT_THM_00056_lebesgue_ftc hab Ftilde).1.2.2.mp hFtilde_ac
  obtain ⟨hFtilde_dae, hfp_L1, hfp_eq⟩ := hftc
  have hFtilde_b_a : F b - F a = TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun fp) := by
    rw [← hFtilde_on_E b hbE, ← hFtilde_on_E a haE]
    exact hfp_eq b ⟨hab.le, le_rfl⟩
  -- fp(x) = (F v_k - F u_k)/(v_k - u_k) on each open gap (u_k, v_k)
  have hfp_on_gap : ∀ k ∈ K, ∀ x ∈ Set.Ioo (u k) (v k),
      fp x = (F (v k) - F (u k)) / (v k - u k) := fun k hk x hx => by
    have hEq : Ftilde =ᶠ[𝓝 x] fun y => F (u k) + (F (v k) - F (u k)) / (v k - u k) * (y - u k) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hFtilde_on_gap k hk y hy
    have hd : HasDerivAt Ftilde ((F (v k) - F (u k)) / (v k - u k)) x := by
      have := (hasDerivAt_const x (F (u k))).add
        (((hasDerivAt_id x).sub (hasDerivAt_const x (u k))).const_mul ((F (v k) - F (u k)) / (v k - u k)))
      exact (this.congr_of_eventuallyEq hEq).congr_deriv (by ring)
    have hxb : x ∈ Set.Icc a b := ⟨by linarith [(hgap_b k hk).1, hx.1], by linarith [(hgap_b k hk).2.2, hx.2]⟩
    have hmem : x ∈ Set.Icc a b \ { y ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt Ftilde L y } :=
      ⟨hxb, fun h => h.2 ⟨_, hd⟩⟩
    dsimp only [fp]; rw [if_pos hmem, hd.deriv]
  -- fp = F' λ₁-a.e. on E (outside countable E_iso and the two null sets of non-differentiability)
  let E_iso := { x ∈ E | ∃ r : ℝ, 0 < r ∧ ∀ y ∈ E, |y - x| < r → y = x }
  have hEiso_zero := countable_lebesgue1D_zero (isolated_points_countable E)
  have hae_eq : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ E → fp x = F' x) := by
    obtain ⟨N₁, hN₁m, hN₁0, hN₁⟩ := hF_deriv_ae
    obtain ⟨N₂, hN₂m, hN₂0, hN₂⟩ := hFtilde_dae
    refine ⟨E_iso ∪ N₁ ∪ N₂,
      TINT_DEF_00022_lebesgueSigma1D.union_mem
        (TINT_DEF_00022_lebesgueSigma1D.union_mem hEiso_zero.1 hN₁m) hN₂m, ?_, ?_⟩
    · refine le_antisymm ?_ (zero_le _)
      have h1 := lebesgue1D_union_le (E_iso ∪ N₁) N₂
        (TINT_DEF_00022_lebesgueSigma1D.union_mem hEiso_zero.1 hN₁m) hN₂m
      have h2 := lebesgue1D_union_le E_iso N₁ hEiso_zero.1 hN₁m
      rw [hN₂0, add_zero] at h1
      rw [hEiso_zero.2, hN₁0, add_zero] at h2
      exact le_trans h1 h2
    · intro x hnot hxE
      have hx_ni : x ∉ E_iso := fun h => hnot (Or.inl (Or.inl h))
      have hx_n1 : x ∉ N₁ := fun h => hnot (Or.inl (Or.inr h))
      have hx_n2 : x ∉ N₂ := fun h => hnot (Or.inr h)
      have hdF : HasDerivAt F (F' x) x := hN₁ x hx_n1 hxE
      obtain ⟨L, hdFtilde⟩ := hN₂ x hx_n2 (hE_sub hxE)
      have hfp_x : fp x = L := by
        dsimp only [fp]
        rw [if_pos ⟨hE_sub hxE, fun h => h.2 ⟨L, hdFtilde⟩⟩, hdFtilde.deriv]
      rw [hfp_x]
      -- x ∈ E \ E_iso ⇒ there is a sequence x_j ∈ E \ {x} converging to x
      have hseq : ∀ j : ℕ, ∃ y ∈ E, y ≠ x ∧ |y - x| < 1 / ((j : ℝ) + 1) := fun j => by
        by_contra hno; push Not at hno
        apply hx_ni
        refine ⟨hxE, 1 / ((j : ℝ) + 1), by positivity, fun y hy hlt => ?_⟩
        by_contra hne; exact not_le_of_gt hlt (hno y hy hne)
      choose y hyE hyne hydist using hseq
      have hytend : Tendsto y atTop (𝓝 x) :=
        Metric.tendsto_atTop.mpr fun ε hε => by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun j hj => ?_⟩
          rw [Real.dist_eq]
          have h1 : 1 / ((j : ℝ) + 1) < ε := by
            have : 1 / ε < (j : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ j + 1))
            exact (div_lt_iff₀ (by positivity : (0 : ℝ) < j + 1)).mpr
              (by have := (div_lt_iff₀ hε).mp this; linarith)
          exact lt_trans (hydist j) h1
      have hytend_ne : Tendsto y atTop (𝓝[≠] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hytend
          (Eventually.of_forall hyne)
      have ht1 : Tendsto (fun j => (F (y j) - F x) / (y j - x)) atTop (𝓝 (F' x)) := by
        have ht := (hasDerivAt_iff_tendsto_slope.mp hdF).comp hytend_ne
        exact ht.congr fun j => slope_def_field F x (y j)
      have ht2 : Tendsto (fun j => (Ftilde (y j) - Ftilde x) / (y j - x)) atTop (𝓝 L) := by
        have ht := (hasDerivAt_iff_tendsto_slope.mp hdFtilde).comp hytend_ne
        exact ht.congr fun j => slope_def_field Ftilde x (y j)
      have heq_fn : (fun j => (Ftilde (y j) - Ftilde x) / (y j - x)) = fun j => (F (y j) - F x) / (y j - x) :=
        funext fun j => by rw [hFtilde_on_E (y j) (hyE j), hFtilde_on_E x hxE]
      rw [heq_fn] at ht2
      exact tendsto_nhds_unique ht2 ht1
  -- Restrict fp to E and transfer to F' via a.e. equality + completeness of λ₁
  have hEm : E ∈ TINT_DEF_00022_lebesgueSigma1D.sets := isClosed_mem_lebesgueSigma1D hE_closed
  have hfp_E_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator E x)) :=
    l1Integrable_restrict_meas_csd hEm hE_sub (by
      have heq : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator (Set.Icc a b) x)) =
          ofRealFun fp := funext fun x => by
        by_cases hx : x ∈ Set.Icc a b
        · rw [mulMeasure_indicator_pos hx]
        · rw [mulMeasure_indicator_neg hx]; dsimp only [ofRealFun, fp]
          rw [if_neg (fun h => hx h.1)]
      rwa [heq])
  have hF'_E_ae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun F' x) (extIndicator E x) =
        TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator E x)) := by
    obtain ⟨N, hNm, hN0, hN⟩ := hae_eq
    refine ⟨N, hNm, hN0, fun x hx => ?_⟩
    by_cases hxE : x ∈ E
    · dsimp only; rw [mulMeasure_indicator_pos hxE, mulMeasure_indicator_pos hxE]; exact congrArg _ (hN x hx hxE).symm
    · dsimp only; rw [mulMeasure_indicator_neg hxE, mulMeasure_indicator_neg hxE]
  have hF'_E_meas := extMeasurable_of_ae_eq_lebesgue1D hfp_E_L1.1 hF'_E_ae
  have hF'_E_res := TINT_PRO_00033_ae_invariance TINT_DEF_00022_lebesgueMeasure1D hfp_E_L1 hF'_E_meas hF'_E_ae
  have hF'_E_L1 := hF'_E_res.1
  have hF'_E_eq : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D E (ofRealFun F') =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D E (ofRealFun fp) := hF'_E_res.2
  -- Gap integrals = I k
  have hgap_int : ∀ k : ℕ,
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D
        (if k ∈ K then Set.Ioo (u k) (v k) else ∅) (ofRealFun fp) = I k ∧
      TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun x => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun fp x)
          (extIndicator (if k ∈ K then Set.Ioo (u k) (v k) else ∅) x))) = ofReal |I k| := by
    intro k
    by_cases hk : k ∈ K
    · simp only [if_pos hk, I]
      have hlen : 0 < v k - u k := sub_pos.mpr (hgap_b k hk).2.1
      have hvol : TINT_DEF_00022_lebesgueMeasure1D.toFun (Set.Ioo (u k) (v k)) = ofReal (v k - u k) := by
        have hv1 := (AbsoluteObstruction.lebesgue1D_Icc_mem_and_vol (hgap_b k hk).2.1.le).2
        have hdiff : Set.Icc (u k) (v k) = Set.Ioo (u k) (v k) ∪ {u k, v k} := by
          ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | h1'
            · exact Or.inr (Or.inl rfl)
            · rcases eq_or_lt_of_le h2 with rfl | h2'
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl ⟨h1', h2'⟩
          · rintro (⟨h1, h2⟩ | rfl | rfl) <;> constructor <;> linarith
        have hdisj : Disjoint (Set.Ioo (u k) (v k)) ({u k, v k} : Set ℝ) := by
          rw [Set.disjoint_left]; rintro x ⟨h1, h2⟩ (rfl | rfl) <;> linarith
        have h0_pair : TINT_DEF_00022_lebesgueMeasure1D.toFun ({u k, v k} : Set ℝ) = 0 :=
          (countable_lebesgue1D_zero (Set.to_countable _)).2
        have hadd := TINT_PRO_00026_union_disjoint TINT_DEF_00022_lebesgueMeasure1D
          (isOpen_mem_lebesgueSigma1D isOpen_Ioo)
          (isClosed_mem_lebesgueSigma1D (Set.toFinite _).isClosed) hdisj
        rw [← hdiff, hv1, h0_pair, add_zero] at hadd
        exact hadd.symm
      set m_k := (F (v k) - F (u k)) / (v k - u k)
      have hfun_eq : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun fp x)
          (extIndicator (Set.Ioo (u k) (v k)) x)) =
          fun x => TINT_CNV_00002_mulMeasure (ofRealFun (fun _ => m_k) x)
            (extIndicator (Set.Ioo (u k) (v k)) x) := funext fun x => by
        by_cases hx : x ∈ Set.Ioo (u k) (v k)
        · rw [mulMeasure_indicator_pos hx, mulMeasure_indicator_pos hx]; dsimp only [ofRealFun]
          rw [hfp_on_gap k hk x hx]
        · rw [mulMeasure_indicator_neg hx, mulMeasure_indicator_neg hx]
      have hcalc_pos : ∀ c : ℝ, 0 ≤ c →
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun x => ofReal c * TINT_DEF_00024_nnIndicator (Set.Ioo (u k) (v k)) x) =
            ofReal (c * (v k - u k)) := fun c hc => by
        rw [show (fun x => ofReal c * TINT_DEF_00024_nnIndicator (Set.Ioo (u k) (v k)) x) =
            fun x => ∑ _i ∈ ({0} : Finset ℕ), ofReal c * TINT_DEF_00024_nnIndicator (Set.Ioo (u k) (v k)) x
            by ext x; simp]
        rw [nnIntegral_finset_sum_indicators {0} (fun _ => Set.Ioo (u k) (v k)) (fun _ => c)
            (fun _ _ => isOpen_mem_lebesgueSigma1D isOpen_Ioo) (fun _ _ => hc)]
        simp only [Finset.sum_singleton, hvol, ofReal_mul_nn hc hlen.le]
      have hmul_pos : m_k * (v k - u k) = F (v k) - F (u k) := div_mul_cancel₀ _ hlen.ne'
      constructor
      · unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        rw [hfun_eq]
        have hp_eq : (fun x => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun _ => m_k) x)
            (extIndicator (Set.Ioo (u k) (v k)) x))) =
            fun x => ofReal (max m_k 0) * TINT_DEF_00024_nnIndicator (Set.Ioo (u k) (v k)) x := funext fun x => by
          by_cases hx : x ∈ Set.Ioo (u k) (v k)
          · rw [extPosPart_mulIndicator_pos hx, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
            rw [ofReal_of_nonneg (le_max_right m_k 0)]; rfl
          · rw [extPosPart_mulIndicator_neg hx, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
        have hn_eq : (fun x => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun (fun _ => m_k) x)
            (extIndicator (Set.Ioo (u k) (v k)) x))) =
            fun x => ofReal (max (-m_k) 0) * TINT_DEF_00024_nnIndicator (Set.Ioo (u k) (v k)) x := funext fun x => by
          by_cases hx : x ∈ Set.Ioo (u k) (v k)
          · rw [extNegPart_mulIndicator_pos hx, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
            rw [ofReal_of_nonneg (le_max_right (-m_k) 0)]; rfl
          · rw [extNegPart_mulIndicator_neg hx, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
        rw [hp_eq, hn_eq, hcalc_pos _ (le_max_right _ _), hcalc_pos _ (le_max_right _ _)]
        rw [ofReal_of_nonneg (mul_nonneg (le_max_right m_k 0) hlen.le),
            ofReal_of_nonneg (mul_nonneg (le_max_right (-m_k) 0) hlen.le)]
        change max m_k 0 * (v k - u k) - max (-m_k) 0 * (v k - u k) = F (v k) - F (u k)
        calc max m_k 0 * (v k - u k) - max (-m_k) 0 * (v k - u k)
            = (max m_k 0 - max (-m_k) 0) * (v k - u k) := by ring
          _ = m_k * (v k - u k) := by congr 1; exact max_zero_sub_max_neg_zero_eq_self m_k
          _ = F (v k) - F (u k) := hmul_pos
      · have habs_eq : (fun x => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun fp x)
            (extIndicator (Set.Ioo (u k) (v k)) x))) =
            fun x => ofReal |m_k| * TINT_DEF_00024_nnIndicator (Set.Ioo (u k) (v k)) x := by
          funext x; rw [congrFun hfun_eq x]
          by_cases hx : x ∈ Set.Ioo (u k) (v k)
          · rw [extAbs_mulIndicator_pos hx, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
            exact Chapter6.DominatedConvergence.extAbs_finite m_k
          · rw [extAbs_mulIndicator_neg hx, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
        rw [habs_eq, hcalc_pos |m_k| (abs_nonneg _),
            show |m_k| * (v k - u k) = |m_k * (v k - u k)| by rw [abs_mul, abs_of_pos hlen], hmul_pos]
    · simp only [if_neg hk, I]
      have hz : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator ∅ x)) =
          fun _ => .finite 0 := funext fun x => mulMeasure_indicator_neg (Set.notMem_empty x)
      constructor
      · unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        rw [hz]
        have hp0 : (fun _ : ℝ => extPosPart (TINT_DEF_00015_ExtReal.finite 0)) = fun _ => 0 :=
          funext fun _ => extPosPart_finite_zero
        have hn0 : (fun _ : ℝ => extNegPart (TINT_DEF_00015_ExtReal.finite 0)) = fun _ => 0 :=
          funext fun _ => extNegPart_finite_zero
        rw [hp0, hn0, nnIntegral_zero_1D, sub_self]
      · have habs0 : (fun x => extAbs (TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator ∅ x))) =
            fun _ => 0 := by
          funext x; rw [congrFun hz x]
          rw [Chapter6.DominatedConvergence.extAbs_finite, abs_zero]; exact ofReal_of_nonneg le_rfl
        rw [habs0, nnIntegral_zero_1D, abs_zero, ofReal_of_nonneg le_rfl, zero_def]
  -- Partition [a, b] = E ⊔ ⋃_k G_k and apply TINT_PRO_00033_countable_additivity directly!
  let G : ℕ → Set ℝ := fun k => if k ∈ K then Set.Ioo (u k) (v k) else ∅
  have hGm : ∀ k : ℕ, G k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => by
    dsimp only [G]; split_ifs
    · exact isOpen_mem_lebesgueSigma1D isOpen_Ioo
    · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
  have hG_disj : Pairwise (Function.onFun Disjoint G) := fun k₁ k₂ hne => by
    change Disjoint (G k₁) (G k₂)
    dsimp only [G]; split_ifs with h1 h2
    · exact hgap_disj k₁ h1 k₂ h2 hne
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
  have hU_eq : (⋃ k : ℕ, G k) = Set.Icc a b \ E := by
    ext x; rw [hcomp]; simp only [Set.mem_iUnion, G]
    constructor
    · rintro ⟨k, hxk⟩; by_cases hk : k ∈ K
      · rw [if_pos hk] at hxk; exact ⟨k, hk, hxk⟩
      · rw [if_neg hk] at hxk; exact hxk.elim
    · rintro ⟨k, hk, hxk⟩; exact ⟨k, by rwa [if_pos hk]⟩
  have hca := TINT_PRO_00033_countable_additivity TINT_DEF_00022_lebesgueMeasure1D hfp_L1 hGm hG_disj
  have hI_eq : ∀ k : ℕ, TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (G k) (ofRealFun fp) = I k :=
    fun k => (hgap_int k).1
  have hsumm_abs : Summable (fun k : ℕ => |I k|) := by
    have h := hca.2.2.1; exact h.congr fun k => by rw [hI_eq k]
  have htsum_eq : ∑' k : ℕ, I k =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b \ E) (ofRealFun fp) := by
    have hhs := hca.2.2.2; rw [hU_eq] at hhs
    have hI_eq' : (fun k : ℕ => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (G k) (ofRealFun fp)) = I :=
      funext hI_eq
    rw [hI_eq'] at hhs
    exact hhs.tsum_eq
  have hEm_compl : (Set.Icc a b \ E) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    TINT_DEF_00022_lebesgueSigma1D.inter_mem (isClosed_mem_lebesgueSigma1D isClosed_Icc)
      (TINT_DEF_00022_lebesgueSigma1D.compl_mem hEm)
  have hL1_compl : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator (Set.Icc a b \ E) x)) :=
    l1Integrable_restrict_meas_csd hEm_compl Set.sdiff_subset (by
      have heq : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator (Set.Icc a b) x)) =
          ofRealFun fp := funext fun x => by
        by_cases hx : x ∈ Set.Icc a b
        · rw [mulMeasure_indicator_pos hx]
        · rw [mulMeasure_indicator_neg hx]; dsimp only [ofRealFun, fp]
          rw [if_neg (fun h => hx h.1)]
      rwa [heq])
  have hsplit_eq : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (ofRealFun fp) =
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D E (ofRealFun fp) +
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b \ E) (ofRealFun fp) := by
    have hfun_add : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator (Set.Icc a b) x)) =
        TINT_DEF_00028_l1Add
          (fun x => extSmul 1 (TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator E x)))
          (fun x => extSmul 1 (TINT_CNV_00002_mulMeasure (ofRealFun fp x) (extIndicator (Set.Icc a b \ E) x))) := by
      ext x; unfold TINT_DEF_00028_l1Add extSmul
      by_cases hxI : x ∈ Set.Icc a b
      · by_cases hxE : x ∈ E
        · dsimp only
          rw [mulMeasure_indicator_pos hxI, mulMeasure_indicator_pos hxE,
              mulMeasure_indicator_neg (show x ∉ Set.Icc a b \ E from fun h => h.2 hxE)]
          change TINT_DEF_00015_ExtReal.finite (fp x) = TINT_DEF_00015_ExtReal.finite (1 * fp x + 1 * 0)
          ring_nf
        · dsimp only
          rw [mulMeasure_indicator_pos hxI, mulMeasure_indicator_neg hxE,
              mulMeasure_indicator_pos (show x ∈ Set.Icc a b \ E from ⟨hxI, hxE⟩)]
          change TINT_DEF_00015_ExtReal.finite (fp x) = TINT_DEF_00015_ExtReal.finite (1 * 0 + 1 * fp x)
          ring_nf
      · dsimp only
        rw [mulMeasure_indicator_neg hxI,
            mulMeasure_indicator_neg (fun h => hxI (hE_sub h)),
            mulMeasure_indicator_neg (fun h => hxI h.1)]
        change TINT_DEF_00015_ExtReal.finite (0 : ℝ) = TINT_DEF_00015_ExtReal.finite (1 * 0 + 1 * 0)
        norm_num
    have hlin := (TINT_PRO_00033_linearity TINT_DEF_00022_lebesgueMeasure1D hfp_E_L1 hL1_compl 1 1).2
    simp only [one_mul] at hlin
    unfold TINT_DEF_00028_l1IntegralOn; rw [hfun_add]; exact hlin
  refine ⟨hF'_E_L1, hsumm_abs, ?_⟩
  rw [hFtilde_b_a, hsplit_eq, hF'_E_eq, htsum_eq]

/-- `TINT-PRO-00058` (Parte 3 — Conjunto singular finito): si `F` es derivable en todo `[a, b]`
y `S(F') ⊆ {c₀ < c₁ < ... < c_m}` es finito, entonces cada integral impropia bilateral en
`(c_{j-1}, c_j)` existe y su suma telescópica recompone `F b - F a`. -/
theorem TINT_PRO_00058_finite_singular_set {a b : ℝ} (hab : a < b) {F F' : ℝ → ℝ}
    (hF : ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (F' x) (Set.Icc a b) x)
    {m : ℕ} (hm : 1 ≤ m) (c : Fin (m + 1) → ℝ)
    (hc_strict : StrictMono c) (hc0 : c ⟨0, by omega⟩ = a) (hcm : c ⟨m, by omega⟩ = b)
    (hS_sub : TINT_DEF_00051_nonLocalL1Set (a := a) (b := b) F' ⊆ Set.range c) :
    ∀ (j : Fin m),
      Tendsto (fun p : ℝ × ℝ =>
          TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc p.1 p.2) (ofRealFun F'))
        (𝓝[>] (c j.castSucc) ×ˢ 𝓝[<] (c j.succ))
        (𝓝 (F (c j.succ) - F (c j.castSucc))) ∧
      ∑ j : Fin m, (F (c j.succ) - F (c j.castSucc)) = F b - F a := by
  have hcont : ContinuousOn F (Set.Icc a b) := fun x hx => (hF x hx).continuousWithinAt
  have htele : ∑ j : Fin m, (F (c j.succ) - F (c j.castSucc)) = F b - F a := by
    let g : ℕ → ℝ := fun k => if hk : k < m + 1 then F (c ⟨k, hk⟩) else F b
    have hsum : ∑ j : Fin m, (F (c j.succ) - F (c j.castSucc)) =
        ∑ k ∈ Finset.range m, (g (k + 1) - g k) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [g, dif_pos (Nat.succ_lt_succ j.isLt), dif_pos (Nat.lt_succ_of_lt j.isLt)]; rfl
    rw [hsum, Finset.sum_range_sub g m]
    simp only [g, dif_pos (Nat.lt_succ_self m), dif_pos (Nat.zero_lt_succ m), hcm, hc0]
  intro j
  refine ⟨?_, htele⟩
  have hcj_lt : c j.castSucc < c j.succ := hc_strict (Fin.castSucc_lt_succ)
  have hcj_sub : Set.Icc (c j.castSucc) (c j.succ) ⊆ Set.Icc a b := fun x hx =>
    ⟨le_trans (hc0 ▸ hc_strict.monotone (show ⟨0, by omega⟩ ≤ j.castSucc from Fin.mk_le_mk.mpr (Nat.zero_le _))) hx.1,
     le_trans hx.2 (hcm ▸ hc_strict.monotone (show j.succ ≤ ⟨m, by omega⟩ from Fin.mk_le_mk.mpr (Nat.succ_le_of_lt j.isLt)))⟩
  refine TINT_PRO_00058_cauchy_step hcj_lt (hcont.mono hcj_sub) fun α β hα hαβ hβ => ?_
  have hαβ_sub : Set.Icc α β ⊆ Set.Icc a b := fun x hx =>
    hcj_sub ⟨le_trans hα.le hx.1, le_trans hx.2 hβ.le⟩
  have hdisj : Disjoint (Set.Icc α β) (TINT_DEF_00051_nonLocalL1Set (a := a) (b := b) F') := by
    rw [Set.disjoint_left]; intro x hxI hxS
    obtain ⟨k, rfl⟩ := hS_sub hxS
    have h1 : j.castSucc < k := hc_strict.lt_iff_lt.mp (lt_of_lt_of_le hα hxI.1)
    have h2 : k < j.succ := hc_strict.lt_iff_lt.mp (lt_of_le_of_lt hxI.2 hβ)
    change j.val < k.val at h1; change k.val < j.val + 1 at h2; omega
  have hL1 := (TINT_PRO_00057_nonLocalL1Set_props hab F').2.1 (Set.Icc α β) isCompact_Icc hαβ_sub hdisj
  have heq := TINT_THM_00065_everywhere_deriv_equiv hαβ F F'
    (fun x hx => (hF x (hαβ_sub hx)).mono hαβ_sub)
  have hftc := heq.2.2 (heq.2.1.mp (heq.1.mp hL1)) β ⟨hαβ.le, le_rfl⟩
  exact ⟨hL1, hftc⟩

end TratadoIntegracion.Chapter12.CantorSingularDenjoy
