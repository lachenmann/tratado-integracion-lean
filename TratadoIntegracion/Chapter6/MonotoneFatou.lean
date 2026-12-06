import TratadoIntegracion.Chapter6.LebesgueIntegralNN

/-!
# Capítulo 6, Sección 6.4 — Convergencia monótona (Beppo Levi 1906) y el lema de Fatou (1906)

Certificación en nivel `lean-structural` sobre `ℝ` de los cuatro resultados de §6.4
de `TINT-C06 v1.0.0`:

- `TINT-THM-00029` (§6.4.1, `choice-use: none`): Teorema de convergencia monótona de
  Beppo Levi (1906) sobre un espacio de medida arbitrario `(X, ℳ, μ)`.
- `TINT-COR-00007` (§6.4.2, `choice-use: none`): Aditividad y linealidad no negativa en
  `[0, +∞]`, teorema de Beppo Levi para series y medida inducida `ν_f(E) := ∫_E f dμ`.
- `TINT-THM-00030` (§6.4.3, `choice-use: none`): Lema de Fatou (1906).
- `TINT-CEX-00014` (§6.4.4, `choice-use: AC_omega` heredado de `λ₁`): Desigualdad estricta
  en Fatou por fuga por concentración (`k · 1_{(0, 1/k]}`) y fuga al infinito (`1_{[k, k+1]}`),
  y fracaso de convergencia monótona decreciente sin integrabilidad inicial (`1_{[k, +∞)}`).

Sin importaciones de teoría de la medida, reales extendidos preconstruidos ni integración
de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter6.MonotoneFatou

open Function
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN

/-! ### `TINT-THM-00029` (§6.4.1, `choice-use: none`): Teorema de Beppo Levi (1906) -/

/-- `TINT-THM-00029`: Teorema de convergencia monótona de Beppo Levi (1906).
Si `0 ≤ f_0 ≤ f_1 ≤ ...` son `ℳ`-medibles no negativas y `f = sup_k f_k`, entonces `f` es
`ℳ`-medible y `∫_X f dμ = sup_k ∫_X f_k dμ`. -/
theorem TINT_THM_00029_monotone_convergence {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : ℕ → X → TINT_DEF_00015_NNExtReal)
    (hf : ∀ k, TINT_DEF_00023_NNMeasurable M (f k))
    (hmono : ∀ k x, f k x ≤ f (k + 1) x) :
    TINT_DEF_00023_NNMeasurable M (nnSeqSup f) ∧
    TINT_DEF_00026_nnIntegral μ (nnSeqSup f) =
      TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral μ (f k)) := by
  have hF_meas : TINT_DEF_00023_NNMeasurable M (nnSeqSup f) := nnMeasurable_nnSeqSup f hf
  have hf_mono : ∀ {m n : ℕ}, m ≤ n → ∀ x, f m x ≤ f n x := by
    intro m n hmn x
    exact monotone_nat_of_le_succ (fun k => hmono k x) hmn
  refine ⟨hF_meas, le_antisymm ?_ ?_⟩
  · set L := TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral μ (f k))
    refine nnSup_le ?_
    rintro _ ⟨s, hsle, rfl⟩
    have halpha : ∀ α : ℝ, 0 < α → α < 1 →
        ofReal α * TINT_DEF_00025_simpleIntegral μ s ≤ L := by
      intro α hα0 hα1
      have hαnn : 0 ≤ α := le_of_lt hα0
      let E : ℕ → Set X := fun k =>
        { x : X | finite (α * s x) (mul_nonneg hαnn (s.nonneg x)) ≤ f k x }
      have hE_meas : ∀ k, E k ∈ M.sets := by
        intro k
        have hEq : E k = ⋃ c ∈ s.canonicalValues,
            (s.fiber c ∩ { x : X | TINT_DEF_00015_ExtReal.finite (α * c) ≤ (f k x).toExtReal }) := by
          ext x
          simp only [E, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff,
            TINT_DEF_00024_SimpleNNFun.fiber]
          constructor
          · intro hx
            refine ⟨s x, s.finite_range.mem_toFinset.mpr ⟨x, rfl⟩, rfl, ?_⟩
            cases hfk : f k x with
            | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
            | finite r hr => rw [hfk] at hx; exact hx
          · rintro ⟨c, _, rfl, hxc⟩
            cases hfk : f k x with
            | posInf => exact le_posInf _
            | finite r hr => rw [hfk] at hxc; exact hxc
        rw [hEq]
        exact M.biUnion_finset_mem s.canonicalValues _ fun c _ =>
          M.inter_mem (s.fiber_measurable c) ((TINT_PRO_00029_ray_equivalences M _).1.mp (hf k) (α * c))
      have hE_mono : Monotone E := by
        intro m n hmn x hx
        exact le_trans hx (hf_mono hmn x)
      have hE_univ : (⋃ k, E k) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hs0 : s x = 0
        · refine ⟨0, ?_⟩
          show finite (α * s x) _ ≤ f 0 x
          have h0 : finite (α * s x) (mul_nonneg hαnn (s.nonneg x)) = 0 :=
            ext_finite (by rw [hs0, mul_zero])
          rw [h0]; exact zero_le _
        · have hspos : 0 < s x := lt_of_le_of_ne (s.nonneg x) (Ne.symm hs0)
          have hlt : finite (α * s x) (mul_nonneg hαnn (s.nonneg x)) < nnSeqSup f x := by
            refine lt_of_lt_of_le ?_ (hsle x)
            show α * s x < s x
            nlinarith
          obtain ⟨_, ⟨k, rfl⟩, hkx⟩ := exists_lt_of_lt_nnSup hlt
          exact ⟨k, le_of_lt hkx⟩
      have hstep : ∀ k, ofReal α * TINT_DEF_00025_simpleIntegralOn μ (hE_meas k) s ≤ L := by
        intro k
        have hle_fk : ∀ x, ((s.restrict (hE_meas k)).smul α hαnn).toNNFun x ≤ f k x := by
          intro x
          by_cases hxE : x ∈ E k
          · have hev : ((s.restrict (hE_meas k)).smul α hαnn) x = α * s x := by
              change α * (s x * TINT_DEF_00024_indicator (E k) x) = α * s x
              simp [TINT_DEF_00024_indicator, hxE]
            have h1 : ((s.restrict (hE_meas k)).smul α hαnn).toNNFun x =
                finite (α * s x) (mul_nonneg hαnn (s.nonneg x)) := ext_finite hev
            rw [h1]; exact hxE
          · have hev : ((s.restrict (hE_meas k)).smul α hαnn) x = 0 := by
              change α * (s x * TINT_DEF_00024_indicator (E k) x) = 0
              simp [TINT_DEF_00024_indicator, hxE]
            have h1 : ((s.restrict (hE_meas k)).smul α hαnn).toNNFun x = 0 := ext_finite hev
            rw [h1]; exact zero_le _
        calc ofReal α * TINT_DEF_00025_simpleIntegralOn μ (hE_meas k) s
            = TINT_DEF_00025_simpleIntegral μ ((s.restrict (hE_meas k)).smul α hαnn) :=
                ((TINT_PRO_00031_linearity_and_mono μ (s.restrict (hE_meas k)) s).1 α hαnn).symm
          _ ≤ TINT_DEF_00026_nnIntegral μ (f k) := le_nnSup ⟨_, hle_fk, rfl⟩
          _ ≤ L := le_nnSup ⟨k, rfl⟩
      have hcont := (TINT_PRO_00031_inducedMeasure_spec μ s).2 E hE_meas hE_mono
      have hU_int : TINT_DEF_00025_simpleIntegralOn μ (M.iUnion_mem E hE_meas) s =
          TINT_DEF_00025_simpleIntegral μ s := by
        rw [TINT_PRO_00031_simpleIntegralOn_eq, hE_univ]
        unfold TINT_DEF_00025_simpleIntegral
        refine Finset.sum_congr rfl fun c _ => by simp
      rw [hU_int] at hcont
      rw [hcont, ← nnSup_mul_pos hα0]
      refine nnSup_le ?_
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact hstep k
    cases hS : TINT_DEF_00025_simpleIntegral μ s with
    | posInf =>
      have hhalf := halpha (1 / 2) (by norm_num) (by norm_num)
      rw [hS, ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), finite_mul_posInf] at hhalf
      have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
      rw [if_neg hne] at hhalf
      exact hhalf
    | finite r hr =>
      cases hL : L with
      | posInf => exact le_posInf _
      | finite u hu =>
        show r ≤ u
        refine le_of_forall_pos_le_add fun ε hε => ?_
        by_cases hr0 : r = 0
        · linarith
        · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
          let α : ℝ := max (1 / 2) (1 - ε / (2 * r))
          have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          have hα1 : α < 1 := max_lt (by norm_num) (by
            have : 0 < ε / (2 * r) := by positivity
            linarith)
          have h1 := halpha α hα0 hα1
          rw [hS, hL, ofReal_of_nonneg (le_of_lt hα0), finite_mul_finite] at h1
          have h2 : α * r ≤ u := h1
          have h3 : (1 - ε / (2 * r)) * r ≤ α * r :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hr
          have h4 : (1 - ε / (2 * r)) * r = r - ε / 2 := by field_simp [hr0]
          linarith
  · refine nnSup_le ?_
    rintro _ ⟨k, rfl⟩
    exact (TINT_PRO_00032_mono_homog_null μ (f k) (nnSeqSup f)).1 fun x => le_nnSup ⟨k, rfl⟩

/-! ### `TINT-COR-00007` (§6.4.2, `choice-use: none`): Aditividad, Beppo Levi para series y medida inducida -/

/-- Auxiliar: para sucesiones monótonas en `[0, +∞]`, el supremo de la suma es la suma de supremos. -/
lemma nnSup_add_monotone {a b : ℕ → TINT_DEF_00015_NNExtReal}
    (ha : Monotone a) (hb : Monotone b) :
    TINT_PRO_00023_nnSup (Set.range fun k => a k + b k) =
      TINT_PRO_00023_nnSup (Set.range a) + TINT_PRO_00023_nnSup (Set.range b) := by
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_
    rintro _ ⟨k, rfl⟩
    exact add_le_add' (le_nnSup ⟨k, rfl⟩) (le_nnSup ⟨k, rfl⟩)
  · have hpair : ∀ m n : ℕ,
        a m + b n ≤ TINT_PRO_00023_nnSup (Set.range fun k => a k + b k) := fun m n =>
      le_trans (add_le_add' (ha (le_max_left m n)) (hb (le_max_right m n)))
        (le_nnSup ⟨max m n, rfl⟩)
    have hneA : (Set.range a).Nonempty := ⟨a 0, 0, rfl⟩
    have hneB : (Set.range b).Nonempty := ⟨b 0, 0, rfl⟩
    have hleft : ∀ n : ℕ,
        TINT_PRO_00023_nnSup (Set.range a) + b n ≤
          TINT_PRO_00023_nnSup (Set.range fun k => a k + b k) := fun n => by
      rw [TINT_PRO_00023_nnSup_add_const hneA]
      refine nnSup_le ?_
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      exact hpair m n
    rw [add_comm, TINT_PRO_00023_nnSup_add_const hneB]
    refine nnSup_le ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [add_comm]
    exact hleft n

/-- `TINT-COR-00007` (Parte 1): Aditividad y linealidad no negativa de la integral en `[0, +∞]`. -/
theorem TINT_COR_00007_add_and_linear {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f g : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable M f) (hg : TINT_DEF_00023_NNMeasurable M g) :
    TINT_DEF_00026_nnIntegral μ (fun x => f x + g x) =
      TINT_DEF_00026_nnIntegral μ f + TINT_DEF_00026_nnIntegral μ g ∧
    ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      TINT_DEF_00026_nnIntegral μ (fun x => ofReal α * f x + ofReal β * g x) =
        ofReal α * TINT_DEF_00026_nnIntegral μ f + ofReal β * TINT_DEF_00026_nnIntegral μ g := by
  have hadd : ∀ {u v : X → TINT_DEF_00015_NNExtReal},
      TINT_DEF_00023_NNMeasurable M u → TINT_DEF_00023_NNMeasurable M v →
      TINT_DEF_00026_nnIntegral μ (fun x => u x + v x) =
        TINT_DEF_00026_nnIntegral μ u + TINT_DEF_00026_nnIntegral μ v := by
    intro u v hu hv
    let s := TINT_THM_00028_dyadicApprox u hu
    let t := TINT_THM_00028_dyadicApprox v hv
    have hs_prop := TINT_THM_00028_simple_approximation u hu
    have ht_prop := TINT_THM_00028_simple_approximation v hv
    have hst_mono : ∀ k x, ((s k).add (t k)).toNNFun x ≤ ((s (k + 1)).add (t (k + 1))).toNNFun x :=
      fun k x => add_le_add (hs_prop.2.1 k x) (ht_prop.2.1 k x)
    have hst_sup : nnSeqSup (fun k => ((s k).add (t k)).toNNFun) = fun x => u x + v x := by
      ext x
      have hEq : (fun k => ((s k).add (t k)).toNNFun x) = fun k => (s k).toNNFun x + (t k).toNNFun x :=
        funext fun k => rfl
      unfold nnSeqSup
      rw [hEq, nnSup_add_monotone
        (monotone_nat_of_le_succ fun k => hs_prop.2.1 k x)
        (monotone_nat_of_le_succ fun k => ht_prop.2.1 k x),
        hs_prop.2.2.2.1 x, ht_prop.2.2.2.1 x]
    have hMCT_st := (TINT_THM_00029_monotone_convergence μ (fun k => ((s k).add (t k)).toNNFun)
      (fun k => ((s k).add (t k)).toNNFun_measurable) hst_mono).2
    have hMCT_s := (TINT_THM_00029_monotone_convergence μ (fun k => (s k).toNNFun)
      (fun k => (s k).toNNFun_measurable) (fun k x => hs_prop.2.1 k x)).2
    have hMCT_t := (TINT_THM_00029_monotone_convergence μ (fun k => (t k).toNNFun)
      (fun k => (t k).toNNFun_measurable) (fun k x => ht_prop.2.1 k x)).2
    rw [hst_sup] at hMCT_st
    have hs_sup_fun : nnSeqSup (fun k => (s k).toNNFun) = u := funext hs_prop.2.2.2.1
    have ht_sup_fun : nnSeqSup (fun k => (t k).toNNFun) = v := funext ht_prop.2.2.2.1
    rw [hs_sup_fun] at hMCT_s
    rw [ht_sup_fun] at hMCT_t
    have hstep : (fun k => TINT_DEF_00026_nnIntegral μ ((s k).add (t k)).toNNFun) =
        fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun +
          TINT_DEF_00026_nnIntegral μ (t k).toNNFun := by
      ext k
      rw [TINT_PRO_00032_consistent_simple, TINT_PRO_00032_consistent_simple,
        TINT_PRO_00032_consistent_simple]
      exact (TINT_PRO_00031_linearity_and_mono μ (s k) (t k)).2.1
    have hmono_int_s : Monotone (fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun) :=
      monotone_nat_of_le_succ fun k =>
        (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => hs_prop.2.1 k x
    have hmono_int_t : Monotone (fun k => TINT_DEF_00026_nnIntegral μ (t k).toNNFun) :=
      monotone_nat_of_le_succ fun k =>
        (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => ht_prop.2.1 k x
    rw [hMCT_st, hstep, nnSup_add_monotone hmono_int_s hmono_int_t, ← hMCT_s, ← hMCT_t]
  refine ⟨hadd hf hg, fun α β hα hβ => ?_⟩
  have hαf : TINT_DEF_00023_NNMeasurable M (fun x => ofReal α * f x) :=
    nnMeasurable_mul (extMeasurable_const M _) hf
  have hβg : TINT_DEF_00023_NNMeasurable M (fun x => ofReal β * g x) :=
    nnMeasurable_mul (extMeasurable_const M _) hg
  rw [hadd hαf hβg,
    (TINT_PRO_00032_mono_homog_null μ f f).2.2.1 α hα,
    (TINT_PRO_00032_mono_homog_null μ g g).2.2.1 β hβ]

/-- `TINT-COR-00007` (Parte 2): Teorema de Beppo Levi para series de funciones medibles
no negativas. -/
theorem TINT_COR_00007_beppo_levi_series {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : ℕ → X → TINT_DEF_00015_NNExtReal)
    (hf : ∀ k, TINT_DEF_00023_NNMeasurable M (f k)) :
    TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00016_extSeries (fun k => f k x)) ∧
    TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00016_extSeries (fun k => f k x)) =
      TINT_DEF_00016_extSeries (fun k => TINT_DEF_00026_nnIntegral μ (f k)) := by
  let S : ℕ → X → TINT_DEF_00015_NNExtReal := fun N x =>
    TINT_DEF_00016_partialSum (fun k => f k x) N
  have hS_meas : ∀ N, TINT_DEF_00023_NNMeasurable M (S N) := by
    intro N
    induction N with
    | zero =>
      have hEq : S 0 = f 0 := funext fun x => by simp [S, TINT_DEF_00016_partialSum]
      rw [hEq]; exact hf 0
    | succ N ih =>
      have hEq : S (N + 1) = fun x => S N x + f (N + 1) x := funext fun x => by
        simp [S, TINT_DEF_00016_partialSum, Finset.sum_range_succ]
      rw [hEq]
      exact nnMeasurable_add ih (hf (N + 1))
  have hS_mono : ∀ N x, S N x ≤ S (N + 1) x := fun N x =>
    TINT_DEF_00016_partialSum_mono (fun k => f k x) (Nat.le_succ N)
  have hS_int : ∀ N, TINT_DEF_00026_nnIntegral μ (S N) =
      TINT_DEF_00016_partialSum (fun k => TINT_DEF_00026_nnIntegral μ (f k)) N := by
    intro N
    induction N with
    | zero =>
      have hEq : S 0 = f 0 := funext fun x => by simp [S, TINT_DEF_00016_partialSum]
      rw [hEq]; simp [TINT_DEF_00016_partialSum]
    | succ N ih =>
      have hEq : S (N + 1) = fun x => S N x + f (N + 1) x := funext fun x => by
        simp [S, TINT_DEF_00016_partialSum, Finset.sum_range_succ]
      rw [hEq, (TINT_COR_00007_add_and_linear μ (hS_meas N) (hf (N + 1))).1, ih]
      simp [TINT_DEF_00016_partialSum, Finset.sum_range_succ]
  have hMCT := TINT_THM_00029_monotone_convergence μ S hS_meas hS_mono
  have hsup_eq : nnSeqSup S = fun x => TINT_DEF_00016_extSeries (fun k => f k x) := rfl
  rw [hsup_eq] at hMCT
  refine ⟨hMCT.1, ?_⟩
  rw [hMCT.2]
  unfold TINT_DEF_00016_extSeries
  congr 1
  ext v
  simp [hS_int]

/-- `TINT-COR-00007` (Parte 3): Medida inducida `ν_f(E) := ∫_E f dμ` por una densidad
medible no negativa `f : X → [0, +∞]`. -/
noncomputable def TINT_COR_00007_inducedMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable M f) : TINT_DEF_00020_Measure M where
  toFun E := TINT_DEF_00026_nnIntegralOn μ E f
  empty := (TINT_PRO_00032_mono_homog_null μ f f).2.2.2 ∅ M.empty_mem μ.empty
  iUnion_disjoint E hE hdisj := by
    have hterm_meas : ∀ k, TINT_DEF_00023_NNMeasurable M
        (fun x => f x * TINT_DEF_00024_nnIndicator (E k) x) := fun k =>
      nnMeasurable_mul hf (nnMeasurable_nnIndicator (hE k))
    have hEq : (fun x => f x * TINT_DEF_00024_nnIndicator (⋃ k, E k) x) =
        fun x => TINT_DEF_00016_extSeries (fun k => f x * TINT_DEF_00024_nnIndicator (E k) x) := by
      ext x
      by_cases hxU : x ∈ ⋃ k, E k
      · obtain ⟨k₀, hxk₀⟩ := Set.mem_iUnion.mp hxU
        have hL : TINT_DEF_00024_nnIndicator (⋃ k, E k) x = 1 := by
          unfold TINT_DEF_00024_nnIndicator; rw [if_pos hxU]
        rw [hL, mul_one]
        have hvanish : ∀ k, k ≠ k₀ → f x * TINT_DEF_00024_nnIndicator (E k) x = 0 := by
          intro k hne
          have hnot : x ∉ E k := fun hxk => Set.disjoint_left.mp (hdisj hne) hxk hxk₀
          unfold TINT_DEF_00024_nnIndicator
          rw [if_neg hnot, mul_zero]
        have hR : TINT_DEF_00016_extSeries (fun k => f x * TINT_DEF_00024_nnIndicator (E k) x) =
            f x := by
          rw [extSeries_eq_finset_sum_of_vanish (m := k₀ + 1) (fun k hk => hvanish k (by omega))]
          rw [Finset.sum_eq_single k₀]
          · unfold TINT_DEF_00024_nnIndicator; rw [if_pos hxk₀, mul_one]
          · intro k _ hne; exact hvanish k hne
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k₀)))
        exact hR.symm
      · have hL : TINT_DEF_00024_nnIndicator (⋃ k, E k) x = 0 := by
          unfold TINT_DEF_00024_nnIndicator; rw [if_neg hxU]
        rw [hL, mul_zero]
        have hzero : (fun k => f x * TINT_DEF_00024_nnIndicator (E k) x) = fun _ => 0 := by
          ext k
          have hnot : x ∉ E k := fun hxk => hxU (Set.mem_iUnion.mpr ⟨k, hxk⟩)
          unfold TINT_DEF_00024_nnIndicator
          rw [if_neg hnot, mul_zero]
        rw [hzero, TINT_DEF_00016_extSeries_zero]
    unfold TINT_DEF_00026_nnIntegralOn
    rw [hEq]
    exact (TINT_COR_00007_beppo_levi_series μ _ hterm_meas).2

/-! ### `TINT-THM-00030` (§6.4.3, `choice-use: none`): Lema de Fatou (1906) -/

/-- `TINT-THM-00030`: Lema de Fatou (1906).
Para toda sucesión `(f_k)` de funciones `ℳ`-medibles no negativas, `liminf f_k` es medible
y `∫_X (liminf f_k) dμ ≤ liminf_k ∫_X f_k dμ`. -/
theorem TINT_THM_00030_fatou {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (f : ℕ → X → TINT_DEF_00015_NNExtReal)
    (hf : ∀ k, TINT_DEF_00023_NNMeasurable M (f k)) :
    TINT_DEF_00023_NNMeasurable M (fun x => nnLimInf (fun k => f k x)) ∧
    TINT_DEF_00026_nnIntegral μ (fun x => nnLimInf (fun k => f k x)) ≤
      nnLimInf (fun k => TINT_DEF_00026_nnIntegral μ (f k)) := by
  let g : ℕ → X → TINT_DEF_00015_NNExtReal := fun m x => nnSeqInf (fun k => f (m + k)) x
  have hg_meas : ∀ m, TINT_DEF_00023_NNMeasurable M (g m) := fun m =>
    nnMeasurable_nnSeqInf (fun k => f (m + k)) (fun k => hf (m + k))
  have hg_mono : ∀ m x, g m x ≤ g (m + 1) x := by
    intro m x
    refine le_nnInf ?_
    rintro _ ⟨k, rfl⟩
    exact nnInf_le ⟨k + 1, by dsimp only; congr 1; omega⟩
  have hMCT := TINT_THM_00029_monotone_convergence μ g hg_meas hg_mono
  have hli_eq : nnSeqSup g = fun x => nnLimInf (fun k => f k x) := rfl
  rw [hli_eq] at hMCT
  refine ⟨hMCT.1, ?_⟩
  rw [hMCT.2]
  unfold nnLimInf
  refine nnSup_le ?_
  rintro _ ⟨m, rfl⟩
  refine le_trans ?_ (le_nnSup ⟨m, rfl⟩)
  refine le_nnInf ?_
  rintro _ ⟨k, rfl⟩
  exact (TINT_PRO_00032_mono_homog_null μ (g m) (f (m + k))).1 fun x => nnInf_le ⟨k, rfl⟩

/-! ### `TINT-CEX-00014` (§6.4.4, `choice-use: AC_omega`): Fugas de masa en Fatou y decrecimiento -/

/-- Auxiliar 1D: todo punto `{c}` es boreliano y tiene `λ₁({c}) = 0`. -/
lemma lebesgueMeasure1D_singleton (c : ℝ) :
    ({c} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D ({c} : Set ℝ) = 0 := by
  have h := lebesgueMeasure1D_Icc (le_refl c)
  have hEq : Set.Icc c c = {c} := Set.Icc_self c
  rw [hEq, sub_self, ofReal_of_nonneg (le_refl 0)] at h
  exact h

/-- Auxiliar 1D: medida de Lebesgue de intervalos `(a, b]`, `[a, b)` y `(a, b)` (`a ≤ b`). -/
lemma lebesgueMeasure1D_Ioc {a b : ℝ} (hab : a ≤ b) :
    Set.Ioc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D (Set.Ioc a b) = ofReal (b - a) := by
  have hIcc := lebesgueMeasure1D_Icc hab
  have ha := lebesgueMeasure1D_singleton a
  have hEq : Set.Ioc a b = Set.Icc a b \ {a} := by
    ext x; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨⟨le_of_lt h1, h2⟩, ne_of_gt h1⟩
    · intro ⟨⟨h1, h2⟩, hne⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
  have hsub : ({a} : Set ℝ) ⊆ Set.Icc a b := Set.singleton_subset_iff.mpr ⟨le_refl a, hab⟩
  have hsplit := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D ha.1 hIcc.1 hsub).1
  rw [ha.2, zero_add, ← hEq] at hsplit
  exact ⟨hEq ▸ TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hIcc.1 ha.1, hsplit.symm.trans hIcc.2⟩

lemma lebesgueMeasure1D_Ico {a b : ℝ} (hab : a ≤ b) :
    Set.Ico a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D (Set.Ico a b) = ofReal (b - a) := by
  have hIcc := lebesgueMeasure1D_Icc hab
  have hb := lebesgueMeasure1D_singleton b
  have hEq : Set.Ico a b = Set.Icc a b \ {b} := by
    ext x; simp only [Set.mem_Ico, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨⟨h1, le_of_lt h2⟩, ne_of_lt h2⟩
    · intro ⟨⟨h1, h2⟩, hne⟩; exact ⟨h1, lt_of_le_of_ne h2 hne⟩
  have hsub : ({b} : Set ℝ) ⊆ Set.Icc a b := Set.singleton_subset_iff.mpr ⟨hab, le_refl b⟩
  have hsplit := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hb.1 hIcc.1 hsub).1
  rw [hb.2, zero_add, ← hEq] at hsplit
  exact ⟨hEq ▸ TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hIcc.1 hb.1, hsplit.symm.trans hIcc.2⟩

lemma lebesgueMeasure1D_Ici (a : ℝ) :
    Set.Ici a ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D (Set.Ici a) = posInf := by
  have hborel : Set.Ici a ∈ TINT_DEF_00019_borelSigmaR.sets := by
    rw [← TINT_PRO_00025_borel_generators_R.2.2.2]
    exact fun _ hM => hM ⟨a, rfl⟩
  have hmeas : Set.Ici a ∈ TINT_DEF_00022_lebesgueSigma1D.sets := borelR_subset_lebesgue1D hborel
  refine ⟨hmeas, le_antisymm (le_posInf _) ?_⟩
  by_contra hlt
  have hfin : TINT_DEF_00022_lebesgueMeasure1D (Set.Ici a) < posInf := lt_of_not_ge hlt
  obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  obtain ⟨m, hm⟩ := exists_nat_gt S
  have hsub : Set.Icc a (a + (m : ℝ)) ⊆ Set.Ici a := fun x hx => hx.1
  have hIcc := lebesgueMeasure1D_Icc (show a ≤ a + (m : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hle := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D hIcc.1 hmeas hsub).2.1
  rw [hIcc.2, add_sub_cancel_left, ofReal_of_nonneg (Nat.cast_nonneg m), hSeq] at hle
  have hmS : (m : ℝ) ≤ S := hle
  linarith

/-- Auxiliar: integral Etapa 2 de `ofReal c * nnIndicator E` (`c ≥ 0`, `E ∈ ℳ`). -/
lemma nnIntegral_smul_indicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {c : ℝ} (hc : 0 ≤ c) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (fun x => ofReal c * TINT_DEF_00024_nnIndicator E x) =
      ofReal c * μ E := by
  let s : TINT_DEF_00024_SimpleNNFun M :=
    TINT_DEF_00024_SimpleNNFun.ofFinsetSum ({0} : Finset ℕ) (fun _ => c) (fun _ => E)
      (fun _ _ => hc) (fun _ _ => hE)
  have hEq : (fun x => ofReal c * TINT_DEF_00024_nnIndicator E x) = s.toNNFun := by
    classical
    ext x
    unfold TINT_DEF_00024_nnIndicator TINT_DEF_00024_SimpleNNFun.toNNFun
    change ofReal c * (if x ∈ E then 1 else 0) =
      finite (∑ _ ∈ ({0} : Finset ℕ), c * TINT_DEF_00024_indicator E x) _
    by_cases hx : x ∈ E
    · rw [if_pos hx, mul_one, ofReal_of_nonneg hc]
      exact ext_finite (by simp [TINT_DEF_00024_indicator, hx])
    · rw [if_neg hx, mul_zero]
      exact ext_finite (by simp [TINT_DEF_00024_indicator, hx])
  rw [hEq, TINT_PRO_00032_consistent_simple]
  have hr := TINT_PRO_00031_repr_independent μ s ({0} : Finset ℕ) (fun _ => c) (fun _ => E)
    (fun _ _ => hc) (fun _ _ => hE) (fun _ => rfl)
  simpa using hr

lemma nnIntegral_indicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator E) = μ E := by
  have h := nnIntegral_smul_indicator μ zero_le_one hE
  have h1 : ofReal (1 : ℝ) = 1 := ofReal_of_nonneg zero_le_one
  rw [h1, one_mul] at h
  have hEq : (fun x => (1 : TINT_DEF_00015_NNExtReal) * TINT_DEF_00024_nnIndicator E x) =
      TINT_DEF_00024_nnIndicator E := funext fun x => one_mul _
  rwa [hEq] at h

/-- `TINT-CEX-00014` (Parte 1): Agujas `f_k := (k+1) · 1_{(0, 1/(k+1)]}`. -/
noncomputable def TINT_CEX_00014_spike (k : ℕ) (x : ℝ) : TINT_DEF_00015_NNExtReal :=
  ofReal ((k : ℝ) + 1) * TINT_DEF_00024_nnIndicator (Set.Ioc 0 (1 / ((k : ℝ) + 1))) x

/-- `TINT-CEX-00014` (Parte 2): Bloques deslizantes `g_k := 1_{[k+1, k+2]}`. -/
noncomputable def TINT_CEX_00014_sliding (k : ℕ) (x : ℝ) : TINT_DEF_00015_NNExtReal :=
  TINT_DEF_00024_nnIndicator (Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) x

/-- `TINT-CEX-00014` (Parte 3): Colas decrecientes `h_k := 1_{[k+1, +∞)}`. -/
noncomputable def TINT_CEX_00014_tail (k : ℕ) (x : ℝ) : TINT_DEF_00015_NNExtReal :=
  TINT_DEF_00024_nnIndicator (Set.Ici ((k : ℝ) + 1)) x

/-- Auxiliar: si `a k = 0` para todo `k ≥ k₀`, entonces `nnLimInf a = 0` y `nnLimSup a = 0`. -/
lemma nnLimInf_eq_zero_of_eventually_zero {a : ℕ → TINT_DEF_00015_NNExtReal}
    (h : ∃ k₀, ∀ k ≥ k₀, a k = 0) : nnLimInf a = 0 ∧ nnLimSup a = 0 := by
  obtain ⟨k₀, hk₀⟩ := h
  have hls : nnLimSup a = 0 := by
    refine le_antisymm ?_ (zero_le _)
    refine le_trans (nnInf_le ⟨k₀, rfl⟩) ?_
    refine nnSup_le ?_
    rintro _ ⟨k, rfl⟩
    exact le_of_eq (hk₀ (k₀ + k) (by omega))
  have hli : nnLimInf a = 0 := by
    refine le_antisymm ?_ (zero_le _)
    refine nnSup_le ?_
    rintro _ ⟨m, rfl⟩
    exact le_trans (nnInf_le ⟨k₀, rfl⟩) (le_of_eq (hk₀ (m + k₀) (by omega)))
  exact ⟨hli, hls⟩

/-- `TINT-CEX-00014` (`choice-use: AC_omega`): Desigualdad estricta en Fatou por concentración
puntual y por fuga al infinito, y fracaso de convergencia monótona decreciente sin finitud. -/
theorem TINT_CEX_00014_strict_fatou_and_decreasing_failure :
    -- Parte 1: agujas
    ((∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (TINT_CEX_00014_spike k)) ∧
     (∀ x, nnLimInf (fun k => TINT_CEX_00014_spike k x) = 0 ∧
           nnLimSup (fun k => TINT_CEX_00014_spike k x) = 0) ∧
     (∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00014_spike k) = 1) ∧
     TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
       (fun x => nnLimInf (fun k => TINT_CEX_00014_spike k x)) <
       nnLimInf (fun k => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00014_spike k))) ∧
    -- Parte 2: bloques deslizantes
    ((∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (TINT_CEX_00014_sliding k)) ∧
     (∀ k x, TINT_CEX_00014_sliding k x ≤ 1) ∧
     (∀ x, nnLimInf (fun k => TINT_CEX_00014_sliding k x) = 0 ∧
           nnLimSup (fun k => TINT_CEX_00014_sliding k x) = 0) ∧
     (∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00014_sliding k) = 1) ∧
     TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
       (fun x => nnLimInf (fun k => TINT_CEX_00014_sliding k x)) <
       nnLimInf (fun k => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00014_sliding k))) ∧
    -- Parte 3: colas decrecientes
    ((∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (TINT_CEX_00014_tail k)) ∧
     (∀ k x, TINT_CEX_00014_tail (k + 1) x ≤ TINT_CEX_00014_tail k x) ∧
     (∀ x, nnLimInf (fun k => TINT_CEX_00014_tail k x) = 0 ∧
           nnLimSup (fun k => TINT_CEX_00014_tail k x) = 0) ∧
     (∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00014_tail k) = posInf) ∧
     TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
       (fun x => nnLimInf (fun k => TINT_CEX_00014_tail k x)) <
       TINT_PRO_00023_nnInf (Set.range fun k =>
         TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00014_tail k))) := by
  have hzero_int : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => 0) = 0 :=
    (TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D
      (extMeasurable_const _ _)).1.mpr (ae_of_all _ fun _ => rfl)
  have hconst_liminf : ∀ c : TINT_DEF_00015_NNExtReal, nnLimInf (fun _ => c) = c := fun c => by
    unfold nnLimInf
    have h1 : TINT_PRO_00023_nnInf (Set.range fun _ : ℕ => c) = c :=
      le_antisymm (nnInf_le ⟨0, rfl⟩) (le_nnInf (by rintro _ ⟨_, rfl⟩; exact le_refl c))
    simp only [h1]
    exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; exact le_refl c)) (le_nnSup ⟨0, rfl⟩)
  -- Parte 1
  have h1_meas : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (TINT_CEX_00014_spike k) :=
    fun k => nnMeasurable_mul (extMeasurable_const _ _)
      (nnMeasurable_nnIndicator (lebesgueMeasure1D_Ioc (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))).1)
  have h1_lim : ∀ x, nnLimInf (fun k => TINT_CEX_00014_spike k x) = 0 ∧
      nnLimSup (fun k => TINT_CEX_00014_spike k x) = 0 := by
    intro x
    refine nnLimInf_eq_zero_of_eventually_zero ?_
    by_cases hx : x ≤ 0
    · refine ⟨0, fun k _ => ?_⟩
      unfold TINT_CEX_00014_spike TINT_DEF_00024_nnIndicator
      have hnot : x ∉ Set.Ioc 0 (1 / ((k : ℝ) + 1)) := fun h => not_lt_of_ge hx h.1
      rw [if_neg hnot, mul_zero]
    · have hxpos : 0 < x := not_le.mp hx
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hxpos
      refine ⟨k₀, fun k hk => ?_⟩
      unfold TINT_CEX_00014_spike TINT_DEF_00024_nnIndicator
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hnot : x ∉ Set.Ioc 0 (1 / ((k : ℝ) + 1)) := fun h => not_lt_of_ge (le_trans h.2 hle) hk₀
      rw [if_neg hnot, mul_zero]
  have h1_int : ∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (TINT_CEX_00014_spike k) = 1 := by
    intro k
    have hIoc := lebesgueMeasure1D_Ioc (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))
    unfold TINT_CEX_00014_spike
    rw [nnIntegral_smul_indicator TINT_DEF_00022_lebesgueMeasure1D (by positivity) hIoc.1,
      hIoc.2, sub_zero, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity),
      finite_mul_finite]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    exact ext_finite (by field_simp [hne])
  have h1_lt : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => nnLimInf (fun k => TINT_CEX_00014_spike k x)) <
      nnLimInf (fun k => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00014_spike k)) := by
    have hfn : (fun x => nnLimInf (fun k => TINT_CEX_00014_spike k x)) = fun _ => 0 :=
      funext fun x => (h1_lim x).1
    rw [hfn, hzero_int]
    simp_rw [h1_int]
    rw [hconst_liminf 1]
    show (0 : ℝ) < 1; exact zero_lt_one
  -- Parte 2
  have h2_meas : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (TINT_CEX_00014_sliding k) :=
    fun k => nnMeasurable_nnIndicator (lebesgueMeasure1D_Icc (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)).1
  have h2_bdd : ∀ k x, TINT_CEX_00014_sliding k x ≤ 1 := fun k x => by
    unfold TINT_CEX_00014_sliding TINT_DEF_00024_nnIndicator
    split_ifs
    · exact le_refl 1
    · exact zero_le 1
  have h2_lim : ∀ x, nnLimInf (fun k => TINT_CEX_00014_sliding k x) = 0 ∧
      nnLimSup (fun k => TINT_CEX_00014_sliding k x) = 0 := by
    intro x
    refine nnLimInf_eq_zero_of_eventually_zero ?_
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt x
    refine ⟨k₀, fun k hk => ?_⟩
    unfold TINT_CEX_00014_sliding TINT_DEF_00024_nnIndicator
    have hnot : x ∉ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2) := by
      intro h
      have hk' : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [h.1]
    rw [if_neg hnot]
  have h2_int : ∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (TINT_CEX_00014_sliding k) = 1 := by
    intro k
    have hIcc := lebesgueMeasure1D_Icc (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2)
    unfold TINT_CEX_00014_sliding
    rw [nnIntegral_indicator TINT_DEF_00022_lebesgueMeasure1D hIcc.1, hIcc.2]
    have hsub : ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 := by ring
    rw [hsub, ofReal_of_nonneg zero_le_one]; rfl
  have h2_lt : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => nnLimInf (fun k => TINT_CEX_00014_sliding k x)) <
      nnLimInf (fun k => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00014_sliding k)) := by
    have hfn : (fun x => nnLimInf (fun k => TINT_CEX_00014_sliding k x)) = fun _ => 0 :=
      funext fun x => (h2_lim x).1
    rw [hfn, hzero_int]
    simp_rw [h2_int]
    rw [hconst_liminf 1]
    show (0 : ℝ) < 1; exact zero_lt_one
  -- Parte 3
  have h3_meas : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (TINT_CEX_00014_tail k) :=
    fun k => nnMeasurable_nnIndicator (lebesgueMeasure1D_Ici ((k : ℝ) + 1)).1
  have h3_anti : ∀ k x, TINT_CEX_00014_tail (k + 1) x ≤ TINT_CEX_00014_tail k x := by
    intro k x
    unfold TINT_CEX_00014_tail TINT_DEF_00024_nnIndicator
    by_cases h1 : x ∈ Set.Ici (((k + 1 : ℕ) : ℝ) + 1)
    · have h2 : x ∈ Set.Ici ((k : ℝ) + 1) := by
        simp only [Set.mem_Ici, Nat.cast_add, Nat.cast_one] at h1 ⊢; linarith
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; exact zero_le _
  have h3_lim : ∀ x, nnLimInf (fun k => TINT_CEX_00014_tail k x) = 0 ∧
      nnLimSup (fun k => TINT_CEX_00014_tail k x) = 0 := by
    intro x
    refine nnLimInf_eq_zero_of_eventually_zero ?_
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt x
    refine ⟨k₀, fun k hk => ?_⟩
    unfold TINT_CEX_00014_tail TINT_DEF_00024_nnIndicator
    have hnot : x ∉ Set.Ici ((k : ℝ) + 1) := by
      intro h
      have hk' : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : (k : ℝ) + 1 ≤ x := h
      linarith
    rw [if_neg hnot]
  have h3_int : ∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (TINT_CEX_00014_tail k) = posInf := by
    intro k
    have hIci := lebesgueMeasure1D_Ici ((k : ℝ) + 1)
    unfold TINT_CEX_00014_tail
    rw [nnIntegral_indicator TINT_DEF_00022_lebesgueMeasure1D hIci.1, hIci.2]
  have h3_lt : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => nnLimInf (fun k => TINT_CEX_00014_tail k x)) <
      TINT_PRO_00023_nnInf (Set.range fun k =>
        TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00014_tail k)) := by
    have hfn : (fun x => nnLimInf (fun k => TINT_CEX_00014_tail k x)) = fun _ => 0 :=
      funext fun x => (h3_lim x).1
    rw [hfn, hzero_int]
    simp_rw [h3_int]
    have hinf : TINT_PRO_00023_nnInf (Set.range fun _ : ℕ => posInf) = posInf :=
      le_antisymm (le_posInf _) (le_nnInf (by rintro _ ⟨_, rfl⟩; exact le_refl _))
    rw [hinf]
    exact finite_lt_posInf 0 (le_refl 0)
  exact ⟨⟨h1_meas, h1_lim, h1_int, h1_lt⟩,
    ⟨h2_meas, h2_bdd, h2_lim, h2_int, h2_lt⟩,
    ⟨h3_meas, h3_anti, h3_lim, h3_int, h3_lt⟩⟩

end TratadoIntegracion.Chapter6.MonotoneFatou
