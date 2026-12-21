import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter8.RieszFischer
import TratadoIntegracion.Chapter8.DensitySeparability

/-!
# Capítulo 8, Sección 8.5 — Modos de convergencia: F. Riesz (1909), Egorov (1911) y Lusin (1912)

Certificación en nivel `lean-structural` sobre `ℝ` de los cinco resultados de §8.5 de
`TINT-C08 v1.0.0` (100 % libre de elección plena, sin atajos externos y sin referencias a Vitali):

- `TINT-DEF-00037` (`choice-use: none`): Convergencia en medida `f_k →^μ f` y convergencia
  casi uniforme `f_k →^{c.u.} f`.
- `TINT-PRO-00041` (`choice-use: none`): Unicidad `μ`-c.t.p. del límite en medida,
  `L^p ⇒ en medida`, `c.u. ⇒ μ-c.t.p. y en medida`, y teorema de extracción de F. Riesz (1909).
- `TINT-THM-00045` (`choice-use: none`): Teorema de Egorov (1911) en espacios de medida finita.
- `TINT-CEX-00022` (`choice-use: AC_omega`): Separación completa de los cuatro modos:
  máquina de escribir en `[0, 1]`, deriva al infinito en `ℝ` y pico creciente en `[0, 1]`.
- `TINT-THM-00046` (`choice-use: AC_omega`): Teorema de Lusin (1912) en `ℝⁿ` y extensión
  continua explícita en `[a, b]` preservando cotas uniformes.
-/

namespace TratadoIntegracion.Chapter8.ConvergenceModesLusin

open Filter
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
open TratadoIntegracion.Chapter8.RieszFischer
open TratadoIntegracion.Chapter8.DensitySeparability

/-! ### Auxiliares locales -/

private lemma abs_diff_ge_measurable {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → ℝ} (hf : TINT_DEF_00023_RealMeasurable M f)
    (hg : TINT_DEF_00023_RealMeasurable M g) (η : ℝ) (hη : 0 ≤ η) :
    { x : X | η ≤ |f x - g x| } ∈ M.sets := by
  have hsub_m := realMeasurable_sub hf hg
  have habs_m := nnMeasurable_extAbs (f := ofRealFun (fun x => f x - g x)) hsub_m
  by_cases h0 : η = 0
  · subst h0
    have hu : { x : X | (0 : ℝ) ≤ |f x - g x| } = Set.univ := by ext x; simp [abs_nonneg]
    rw [hu]; exact M.univ_mem
  · have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm h0)
    have heq' : { x : X | η ≤ |f x - g x| } =
        ⋂ k : ℕ, { x : X | finite (max (η - 1 / ((k + 1 : ℕ) : ℝ)) 0) (le_max_right _ _) <
          extAbs (ofRealFun (fun y => f y - g y) x) } := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter, ofRealFun, extAbs_fin,
        ofReal_of_nonneg (abs_nonneg _)]
      constructor
      · intro hle k
        show max (η - 1 / ((k + 1 : ℕ) : ℝ)) 0 < |f x - g x|
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        exact max_lt (by linarith) (lt_of_lt_of_le hηpos hle)
      · intro hall
        by_contra hlt; push Not at hlt
        have hε : 0 < η - |f x - g x| := sub_pos.mpr hlt
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (η - |f x - g x|))
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        have hsmall : 1 / ((k + 1 : ℕ) : ℝ) < η - |f x - g x| := by
          have h1 : 1 / (η - |f x - g x|) < ((k + 1 : ℕ) : ℝ) :=
            lt_of_lt_of_le hk (by exact_mod_cast Nat.le_succ k)
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))).mpr
            (by have := (div_lt_iff₀ hε).mp h1; linarith)
        have hlt_k : max (η - 1 / ((k + 1 : ℕ) : ℝ)) 0 < |f x - g x| := hall k
        linarith [le_max_left (η - 1 / ((k + 1 : ℕ) : ℝ)) 0]
    rw [heq']
    exact M.iInter_mem _ fun k => habs_m (max (η - 1 / ((k + 1 : ℕ) : ℝ)) 0)

private lemma nn_finset_sum_le_sum {ι : Type*} (s : Finset ι)
    {f g : ι → TINT_DEF_00015_NNExtReal} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => exact le_rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact nn_add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma realMeasurable_abs_sub {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {f g : X → ℝ} (hf : TINT_DEF_00023_RealMeasurable M f)
    (hg : TINT_DEF_00023_RealMeasurable M g) :
    TINT_DEF_00023_RealMeasurable M (fun x => |f x - g x|) := fun c => by
  by_cases hc : c < 0
  · have hu : { x : X | TINT_DEF_00015_ExtReal.finite c < .finite |f x - g x| } = Set.univ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      have hlt : c < |f x - g x| := lt_of_lt_of_le hc (abs_nonneg _)
      exact hlt
    rw [hu]; exact M.univ_mem
  · push Not at hc
    have heq : { x : X | TINT_DEF_00015_ExtReal.finite c < .finite |f x - g x| } =
        { x : X | finite c hc < extAbs (ofRealFun (fun y => f y - g y) x) } := by
      ext x; simp only [Set.mem_setOf_eq, ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]; rfl
    rw [heq]; exact nnMeasurable_extAbs (f := ofRealFun (fun y => f y - g y)) (realMeasurable_sub hf hg) c

private lemma series_tail_geom_half (m : ℕ) :
    TINT_DEF_00016_extSeries (fun j : ℕ => ofReal ((1 / 2 : ℝ) ^ (m + j + 1))) ≤
      ofReal ((1 / 2 : ℝ) ^ m) := by
  refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
  have hsum_eq : ∀ M : ℕ, ∑ j ∈ Finset.range M, ofReal ((1 / 2 : ℝ) ^ (m + j + 1)) =
      ofReal (∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + j + 1)) := fun M => by
    induction M with
    | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, ofReal_of_nonneg le_rfl]; rfl
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
        ofReal_add_c8 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)]
  dsimp only [TINT_DEF_00016_partialSum]
  rw [hsum_eq (K + 1)]
  refine ofReal_mono_c8 ?_
  have hgeom : ∀ M : ℕ, ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + j + 1) =
      (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ M) := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, pow_add, pow_succ]; ring
  rw [hgeom (K + 1)]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
  nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]

private lemma series_lt_of_terms_lt_geom {a : ℕ → TINT_DEF_00015_NNExtReal} {ε : ℝ} (hε : 0 < ε)
    (hlt : ∀ j : ℕ, a j < ofReal (ε / (2 : ℝ) ^ (j + 1))) :
    TINT_DEF_00016_extSeries a < ofReal ε := by
  have h0_fin : a 0 < ofReal (ε / 2) := by simpa using hlt 0
  obtain ⟨r0, hr0, hr0eq⟩ := (lt_posInf_iff_exists_finite _).mp
    (lt_trans h0_fin (by rw [ofReal_of_nonneg (by linarith)]; trivial))
  have hr0_lt : r0 < ε / 2 := by
    rw [hr0eq, ofReal_of_nonneg (by linarith)] at h0_fin; exact h0_fin
  let δ := ε / 2 - r0
  have hδ : 0 < δ := sub_pos.mpr hr0_lt
  have hser_le : TINT_DEF_00016_extSeries a ≤ ofReal (ε - δ) := by
    refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
    dsimp only [TINT_DEF_00016_partialSum]
    have hterm_le : ∀ j, a j ≤ ofReal (ε / (2 : ℝ) ^ (j + 1)) := fun j => le_of_lt (hlt j)
    have hsum_le : ∑ j ∈ Finset.range (K + 1), a j ≤
        ofReal r0 + ∑ j ∈ Finset.range K, ofReal (ε / (2 : ℝ) ^ (j + 2)) := by
      rw [Finset.sum_range_succ', add_comm, hr0eq]
      refine nn_add_le_add (by rw [ofReal_of_nonneg hr0]) (nn_finset_sum_le_sum _ fun j _ => ?_)
      simpa [show j + 1 + 1 = j + 2 by omega] using hterm_le (j + 1)
    have hfin_sum : ∀ M : ℕ, ∑ j ∈ Finset.range M, ofReal (ε / (2 : ℝ) ^ (j + 2)) =
        ofReal (∑ j ∈ Finset.range M, ε / (2 : ℝ) ^ (j + 2)) := fun M => by
      induction M with
      | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, ofReal_of_nonneg le_rfl]; rfl
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
          ofReal_add_c8 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)]
    rw [hfin_sum K, ← ofReal_add_c8 hr0 (Finset.sum_nonneg fun _ _ => by positivity)] at hsum_le
    refine le_trans hsum_le (ofReal_mono_c8 ?_)
    have hg : ∑ j ∈ Finset.range K, ε / (2 : ℝ) ^ (j + 2) ≤ ε / 2 := by
      have hrew : ∀ M, ∑ j ∈ Finset.range M, ε / (2 : ℝ) ^ (j + 2) =
          (ε / 2) * (1 - (1 / 2 : ℝ) ^ M) := fun M => by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, pow_add, pow_succ]
          simp only [one_div_pow]; field_simp; ring
      rw [hrew K]; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K by positivity]
    dsimp only [δ]; linarith
  refine lt_of_le_of_lt hser_le ?_
  rw [ofReal_of_nonneg (by dsimp only [δ]; linarith), ofReal_of_nonneg (le_of_lt hε)]
  show ε - δ < ε; linarith

/-! ### `TINT-DEF-00037` (§8.5.1): Convergencia en medida y convergencia casi uniforme -/

/-- `TINT-DEF-00037` (Parte 1): Convergencia en medida `f_k →^μ f`. -/
def TINT_DEF_00037_TendstoInMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (fseq : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  ∀ η > 0, Tendsto (fun k => (μ { x | η ≤ |fseq k x - f x| }).toReal) atTop (nhds 0) ∧
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, μ { x | η ≤ |fseq k x - f x| } < ofReal ε

/-- `TINT-DEF-00037` (Parte 2): Convergencia casi uniforme `f_k →^{c.u.} f`. -/
def TINT_DEF_00037_TendstoAlmostUniform {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (fseq : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  ∀ ε > 0, ∃ E ∈ M.sets, μ (Set.univ \ E) < ofReal ε ∧
    ∀ η > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ E, |fseq k x - f x| < η

private lemma tendstoInMeasure_of_forall_lt {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {fseq : ℕ → X → ℝ} {f : X → ℝ}
    (h : ∀ η > 0, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, μ { x | η ≤ |fseq k x - f x| } < ofReal ε) :
    TINT_DEF_00037_TendstoInMeasure μ fseq f := fun η hη => by
  refine ⟨?_, h η hη⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := h η hη ε hε
  refine ⟨N, fun k hk => ?_⟩
  have hlt := hN k hk
  have hfin : ofReal ε < posInf := by rw [ofReal_of_nonneg (le_of_lt hε)]; trivial
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _)]
  obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt hfin)
  rw [hreq, ofReal_of_nonneg (le_of_lt hε)] at hlt
  rw [hreq]; exact hlt

/-! ### `TINT-PRO-00041` (§8.5.2): Relaciones entre modos y extracción de F. Riesz (1909) -/

/-- `TINT-PRO-00041` (Parte 1): Unicidad `μ`-c.t.p. del límite en medida. -/
theorem TINT_PRO_00041_limit_in_measure_ae_unique {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {fseq : ℕ → X → ℝ} {f g : X → ℝ}
    (hf_m : TINT_DEF_00023_RealMeasurable M f) (hg_m : TINT_DEF_00023_RealMeasurable M g)
    (hfseq_m : ∀ k, TINT_DEF_00023_RealMeasurable M (fseq k))
    (hf : TINT_DEF_00037_TendstoInMeasure μ fseq f)
    (hg : TINT_DEF_00037_TendstoInMeasure μ fseq g) :
    TINT_DEF_00027_AlmostEverywhere μ (fun x => f x = g x) := by
  let Am : ℕ → Set X := fun m => { x | 1 / ((m + 1 : ℕ) : ℝ) ≤ |f x - g x| }
  have hAm_m : ∀ m, Am m ∈ M.sets := fun m => abs_diff_ge_measurable hf_m hg_m _ (by positivity)
  have hAm_0 : ∀ m, μ (Am m) = 0 := fun m => by
    apply le_antisymm _ (zero_le _)
    by_contra hpos; push Not at hpos
    have hlt_ex : ∃ ε : ℝ, 0 < ε ∧ ofReal ε < μ (Am m) := by
      cases hμ : μ (Am m) with
      | posInf => exact ⟨1, zero_lt_one, by rw [ofReal_of_nonneg zero_le_one]; trivial⟩
      | finite r hr =>
        have hrp : 0 < r := by rw [hμ] at hpos; exact hpos
        exact ⟨r / 2, by linarith, by rw [ofReal_of_nonneg (by linarith)]; show r / 2 < r; linarith⟩
    obtain ⟨ε, hε, hεlt⟩ := hlt_ex
    let η := 1 / (2 * ((m + 1 : ℕ) : ℝ))
    have hη : 0 < η := by positivity
    obtain ⟨N₁, hN₁⟩ := (hf η hη).2 (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (hg η hη).2 (ε / 2) (by linarith)
    let k := max N₁ N₂
    have hsub : Am m ⊆ { x | η ≤ |fseq k x - f x| } ∪ { x | η ≤ |fseq k x - g x| } := fun x hx => by
      by_contra hno
      have h1 : |fseq k x - f x| < η := not_le.mp fun h => hno (Or.inl h)
      have h2 : |fseq k x - g x| < η := not_le.mp fun h => hno (Or.inr h)
      have htri : |f x - g x| ≤ |fseq k x - f x| + |fseq k x - g x| := by
        calc |f x - g x| = |(f x - fseq k x) + (fseq k x - g x)| := by ring_nf
          _ ≤ |f x - fseq k x| + |fseq k x - g x| := abs_add_le _ _
          _ = |fseq k x - f x| + |fseq k x - g x| := by rw [abs_sub_comm]
      have hx' : 1 / ((m + 1 : ℕ) : ℝ) ≤ |f x - g x| := hx
      dsimp only [η] at h1 h2
      have : 1 / (2 * ((m + 1 : ℕ) : ℝ)) + 1 / (2 * ((m + 1 : ℕ) : ℝ)) = 1 / ((m + 1 : ℕ) : ℝ) := by ring
      linarith
    have hm1 := abs_diff_ge_measurable (hfseq_m k) hf_m η (le_of_lt hη)
    have hm2 := abs_diff_ge_measurable (hfseq_m k) hg_m η (le_of_lt hη)
    have hle := le_trans (TINT_PRO_00026_mono_and_sdiff μ (hAm_m m) (M.union_mem hm1 hm2) hsub).2.1
      (measure_union_le μ hm1 hm2)
    have hlt_ε : μ { x | η ≤ |fseq k x - f x| } + μ { x | η ≤ |fseq k x - g x| } ≤ ofReal ε := by
      calc μ { x | η ≤ |fseq k x - f x| } + μ { x | η ≤ |fseq k x - g x| }
          ≤ ofReal (ε / 2) + ofReal (ε / 2) := nn_add_le_add (le_of_lt (hN₁ k (le_max_left _ _)))
            (le_of_lt (hN₂ k (le_max_right _ _)))
        _ = ofReal ε := by rw [← ofReal_add_c8 (by linarith) (by linarith)]; congr 1; ring
    exact not_lt.mpr (le_trans hle hlt_ε) hεlt
  refine ⟨⋃ m, Am m, M.iUnion_mem Am hAm_m, ?_, fun x hx => ?_⟩
  · have hsub := TINT_PRO_00026_countable_subadditivity μ Am hAm_m
    have hs0 : TINT_DEF_00016_extSeries (fun m => μ (Am m)) = 0 := by
      apply le_antisymm _ (zero_le _)
      refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
      dsimp only [TINT_DEF_00016_partialSum]
      simp [hAm_0]
    rw [hs0] at hsub; exact le_antisymm hsub (zero_le _)
  · by_contra hne
    have hpos : 0 < |f x - g x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / |f x - g x|)
    have hle : 1 / ((m + 1 : ℕ) : ℝ) ≤ |f x - g x| := by
      have h1 : 1 / |f x - g x| < ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast Nat.le_succ m)
      have := (div_lt_iff₀ hpos).mp h1
      exact le_of_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr (by linarith))
    exact hx (Set.mem_iUnion.mpr ⟨m, hle⟩)

/-- `TINT-PRO-00041` (Parte 2): Convergencia en `L^p` (`1 ≤ p ≤ ∞`) implica convergencia en medida. -/
theorem TINT_PRO_00041_lp_imp_in_measure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (e : TINT_DEF_00034_Exponent)
    {fseq : ℕ → X → ℝ} {f : X → ℝ}
    (hf_m : TINT_DEF_00023_RealMeasurable M f)
    (hfseq_m : ∀ k, TINT_DEF_00023_RealMeasurable M (fseq k))
    (hfin : ∀ k, TINT_DEF_00034_lpNorm μ e (ofRealFun (fun x => fseq k x - f x)) < posInf)
    (hconv : Tendsto (fun k => (TINT_DEF_00034_lpNorm μ e
      (ofRealFun (fun x => fseq k x - f x))).toReal) atTop (nhds 0)) :
    TINT_DEF_00037_TendstoInMeasure μ fseq f := by
  refine tendstoInMeasure_of_forall_lt μ fun η hη ε hε => ?_
  cases e with
  | infty =>
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) η hη
    refine ⟨N, fun k hk => ?_⟩
    have hd := hN k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _)] at hd
    have hae := TINT_PRO_00037_essSup_ae_bound μ (realMeasurable_sub (hfseq_m k) hf_m) (hfin k)
    obtain ⟨Z, hZm, hZ0, hZle⟩ := hae
    obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (hfin k)
    have hr_lt : r < η := by rw [hreq] at hd; exact hd
    have hsub : { x | η ≤ |fseq k x - f x| } ⊆ Z := fun x hx => by
      by_contra hxZ
      have h1 := hZle x hxZ
      have h1' : extAbs (.finite (fseq k x - f x)) ≤
          TINT_DEF_00034_lpNorm μ .infty (ofRealFun (fun y => fseq k y - f y)) := h1
      rw [hreq, extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at h1'
      linarith [show |fseq k x - f x| ≤ r from h1', show η ≤ |fseq k x - f x| from hx]
    have hle0 := hZ0 ▸ (TINT_PRO_00026_mono_and_sdiff μ
      (abs_diff_ge_measurable (hfseq_m k) hf_m η (le_of_lt hη)) hZm hsub).2.1
    exact lt_of_le_of_lt hle0 (by rw [ofReal_of_nonneg (le_of_lt hε)]; show (0 : ℝ) < ε; exact hε)
  | fin p hp =>
    have hp0 : 0 < p := by linarith
    let ηp := TINT_LEM_00011_rpow η p
    have hηp_pos : 0 < ηp := rpow_pos_c8 hη p
    let δ := TINT_LEM_00011_rpow (ε * ηp) (1 / p)
    have hδ_pos : 0 < δ := rpow_pos_c8 (mul_pos hε hηp_pos) _
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) δ hδ_pos
    refine ⟨N, fun k hk => ?_⟩
    have hd := hN k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _)] at hd
    let Ak := { x | η ≤ |fseq k x - f x| }
    have hAk_m : Ak ∈ M.sets := abs_diff_ge_measurable (hfseq_m k) hf_m η (le_of_lt hη)
    have hmarkov : ofReal ηp * μ Ak ≤
        TINT_DEF_00026_nnIntegral μ (fun x =>
          TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fseq k y - f y) x)) p hp0) := by
      have hpt : ∀ x, ofReal ηp * TINT_DEF_00024_nnIndicator Ak x ≤
          TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fseq k y - f y) x)) p hp0 := fun x => by
        by_cases hx : x ∈ Ak
        · rw [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, ofRealFun, extAbs_fin,
            ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]
          exact rpow_mono_c8 (le_of_lt hη) (abs_nonneg _) hp0 hx
        · rw [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; exact zero_le _
      calc ofReal ηp * μ Ak
          = ofReal ηp * TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator Ak) := by
            rw [nnIntegral_indicator_c8 μ hAk_m]
        _ = TINT_DEF_00026_nnIntegral μ (fun x => ofReal ηp * TINT_DEF_00024_nnIndicator Ak x) :=
            ((TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator Ak)
              (TINT_DEF_00024_nnIndicator Ak)).2.2.1 ηp (le_of_lt hηp_pos)).symm
        _ ≤ _ := (TINT_PRO_00032_mono_homog_null μ _ _).1 hpt
    obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (hfin k)
    have hr_lt : r < δ := by rw [hreq] at hd; exact hd
    have hpow_lt : TINT_DEF_00026_nnIntegral μ (fun x =>
        TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fseq k y - f y) x)) p hp0) <
        ofReal (ε * ηp) := by
      rw [← lpNorm_fin_pow_eq μ hp (ofRealFun (fun y => fseq k y - f y)), hreq]
      rw [ofReal_of_nonneg (le_of_lt (mul_pos hε hηp_pos))]
      show TINT_LEM_00011_rpow r p < ε * ηp
      have h1 := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 p hp0)
        (Set.mem_Ici.mpr hr0) (Set.mem_Ici.mpr (le_of_lt hδ_pos)) hr_lt
      dsimp only [δ] at h1
      rwa [rpow_mul_c8 (le_of_lt (mul_pos hε hηp_pos)) (by positivity) hp0,
        one_div_mul_cancel (ne_of_gt hp0), rpow_one_right_c8 (le_of_lt (mul_pos hε hηp_pos))] at h1
    have hmul_lt := lt_of_le_of_lt hmarkov hpow_lt
    cases hμ : μ Ak with
    | posInf =>
      rw [hμ, ofReal_of_nonneg (le_of_lt hηp_pos), finite_mul_posInf_of_pos hηp_pos,
        ofReal_of_nonneg (le_of_lt (mul_pos hε hηp_pos))] at hmul_lt
      exact absurd hmul_lt (by simp)
    | finite m hm0 =>
      rw [hμ, ofReal_of_nonneg (le_of_lt hηp_pos), finite_mul_finite,
        ofReal_of_nonneg (le_of_lt (mul_pos hε hηp_pos))] at hmul_lt
      rw [ofReal_of_nonneg (le_of_lt hε)]
      show m < ε
      nlinarith [show ηp * m < ε * ηp from hmul_lt]

/-- `TINT-PRO-00041` (Parte 3): Convergencia casi uniforme implica convergencia `μ`-c.t.p.
y convergencia en medida. -/
theorem TINT_PRO_00041_almost_uniform_imp_ae_and_measure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {fseq : ℕ → X → ℝ} {f : X → ℝ}
    (hf_m : TINT_DEF_00023_RealMeasurable M f)
    (hfseq_m : ∀ k, TINT_DEF_00023_RealMeasurable M (fseq k))
    (hcu : TINT_DEF_00037_TendstoAlmostUniform μ fseq f) :
    TINT_DEF_00027_AlmostEverywhere μ (fun x => Tendsto (fun k => fseq k x) atTop (nhds (f x))) ∧
    TINT_DEF_00037_TendstoInMeasure μ fseq f := by
  refine ⟨?_, tendstoInMeasure_of_forall_lt μ fun η hη ε hε => ?_⟩
  · let B : Set X := ⋃ m : ℕ, ⋂ N : ℕ, ⋃ k : ℕ,
      if N ≤ k then { x | 1 / ((m + 1 : ℕ) : ℝ) ≤ |fseq k x - f x| } else ∅
    have hB_m : B ∈ M.sets := M.iUnion_mem _ fun m => M.iInter_mem _ fun N =>
      M.iUnion_mem _ fun k => by
        by_cases h : N ≤ k
        · rw [if_pos h]; exact abs_diff_ge_measurable (hfseq_m k) hf_m _ (by positivity)
        · rw [if_neg h]; exact M.empty_mem
    have hB_0 : μ B = 0 := by
      apply le_antisymm _ (zero_le _)
      by_contra hpos; push Not at hpos
      have hex : ∃ ε : ℝ, 0 < ε ∧ ofReal ε < μ B := by
        cases hμ : μ B with
        | posInf => exact ⟨1, zero_lt_one, by rw [ofReal_of_nonneg zero_le_one]; trivial⟩
        | finite r hr =>
          have hrp : 0 < r := by rw [hμ] at hpos; exact hpos
          exact ⟨r / 2, by linarith, by rw [ofReal_of_nonneg (by linarith)]; show r / 2 < r; linarith⟩
      obtain ⟨ε, hε, hεlt⟩ := hex
      obtain ⟨E, hEm, hEc, hEunif⟩ := hcu ε hε
      have hsub : B ⊆ Set.univ \ E := fun x hxB => by
        refine ⟨trivial, fun hxE => ?_⟩
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hxB
        obtain ⟨N, hN⟩ := hEunif (1 / ((m + 1 : ℕ) : ℝ)) (by positivity)
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hm N)
        by_cases hle : N ≤ k
        · rw [if_pos hle] at hk; exact not_lt.mpr hk (hN k hle x hxE)
        · rw [if_neg hle] at hk; exact hk
      have hle := (TINT_PRO_00026_mono_and_sdiff μ hB_m (M.sdiff_mem M.univ_mem hEm) hsub).2.1
      exact not_lt.mpr (le_of_lt (lt_of_le_of_lt hle hEc)) hεlt
    refine ⟨B, hB_m, hB_0, fun x hx => ?_⟩
    show Tendsto (fun k => fseq k x) atTop (nhds (f x))
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
    have hsm : 1 / ((m + 1 : ℕ) : ℝ) < η := by
      have h1 : 1 / η < ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast Nat.le_succ m)
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr
        (by have := (div_lt_iff₀ hη).mp h1; linarith)
    have hnot : x ∉ ⋂ N : ℕ, ⋃ k : ℕ,
        if N ≤ k then { y | 1 / ((m + 1 : ℕ) : ℝ) ≤ |fseq k y - f y| } else ∅ :=
      fun h => hx (Set.mem_iUnion.mpr ⟨m, h⟩)
    simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hnot
    obtain ⟨N, hN⟩ := hnot
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN k; rw [if_pos hk] at h1
    rw [Real.dist_eq]; exact lt_trans (lt_of_not_ge h1) hsm
  · obtain ⟨E, hEm, hEc, hEunif⟩ := hcu ε hε
    obtain ⟨N, hN⟩ := hEunif η hη
    refine ⟨N, fun k hk => ?_⟩
    have hsub : { x | η ≤ |fseq k x - f x| } ⊆ Set.univ \ E :=
      fun x hx => ⟨trivial, fun hxE => not_lt.mpr hx (hN k hk x hxE)⟩
    exact lt_of_le_of_lt
      (TINT_PRO_00026_mono_and_sdiff μ (abs_diff_ge_measurable (hfseq_m k) hf_m η (le_of_lt hη))
        (M.sdiff_mem M.univ_mem hEm) hsub).2.1 hEc

/-- `TINT-PRO-00041` (Parte 4 — Teorema de F. Riesz, 1909): Toda sucesión que converge en medida
admite una subsucesión estrictamente creciente que converge casi uniformemente y `μ`-c.t.p. -/
theorem TINT_PRO_00041_riesz_1909_subseq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {fseq : ℕ → X → ℝ} {f : X → ℝ}
    (hf_m : TINT_DEF_00023_RealMeasurable M f)
    (hfseq_m : ∀ k, TINT_DEF_00023_RealMeasurable M (fseq k))
    (hmeas : TINT_DEF_00037_TendstoInMeasure μ fseq f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TINT_DEF_00037_TendstoAlmostUniform μ (fun j => fseq (φ j)) f ∧
      TINT_DEF_00027_AlmostEverywhere μ (fun x => Tendsto (fun j => fseq (φ j) x) atTop (nhds (f x))) := by
  classical
  have hex_ge : ∀ (j m : ℕ), ∃ n : ℕ, m ≤ n ∧
      μ { x | (1 / 2 : ℝ) ^ (j + 1) ≤ |fseq n x - f x| } < ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
    intro j m
    obtain ⟨N, hN⟩ := (hmeas ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)).2 ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)
    exact ⟨max m N, le_max_left _ _, hN (max m N) (le_max_right _ _)⟩
  let φ : ℕ → ℕ := Nat.rec
    (@Nat.find _ (Classical.decPred _) (hex_ge 0 0))
    (fun j prev => @Nat.find _ (Classical.decPred _) (hex_ge (j + 1) (prev + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
    have hsp := @Nat.find_spec _ (Classical.decPred _) (hex_ge (j + 1) (φ j + 1))
    exact Nat.lt_of_succ_le hsp.1
  have hφ_lt : ∀ j : ℕ,
      μ { x | (1 / 2 : ℝ) ^ (j + 1) ≤ |fseq (φ j) x - f x| } < ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
    intro j; cases j with
    | zero => exact (@Nat.find_spec _ (Classical.decPred _) (hex_ge 0 0)).2
    | succ j => exact (@Nat.find_spec _ (Classical.decPred _) (hex_ge (j + 1) (φ j + 1))).2
  have hcu : TINT_DEF_00037_TendstoAlmostUniform μ (fun j => fseq (φ j)) f := fun ε hε => by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hpow_lt : (1 / 2 : ℝ) ^ m < ε := by
      have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
        have h : m < 2 ^ m := Nat.lt_two_pow_self
        exact_mod_cast h
      have h1 : 1 / ε < (2 : ℝ) ^ m := lt_trans hm h2m
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [one_div_pow]
      exact (div_lt_iff₀ hpos).mpr (by have := (div_lt_iff₀ hε).mp h1; linarith)
    let Bm : Set X := ⋃ k : ℕ, { x | (1 / 2 : ℝ) ^ (m + k + 1) ≤ |fseq (φ (m + k)) x - f x| }
    have hBm_m : Bm ∈ M.sets := M.iUnion_mem _ fun k =>
      abs_diff_ge_measurable (hfseq_m (φ (m + k))) hf_m _ (by positivity)
    have hBm_lt : μ Bm < ofReal ε := by
      have hsub := TINT_PRO_00026_countable_subadditivity μ
        (fun k => { x | (1 / 2 : ℝ) ^ (m + k + 1) ≤ |fseq (φ (m + k)) x - f x| })
        (fun k => abs_diff_ge_measurable (hfseq_m (φ (m + k))) hf_m _ (by positivity))
      have hser_le : TINT_DEF_00016_extSeries (fun k =>
          μ { x | (1 / 2 : ℝ) ^ (m + k + 1) ≤ |fseq (φ (m + k)) x - f x| }) ≤
          ofReal ((1 / 2 : ℝ) ^ m) := by
        refine le_trans ?_ (series_tail_geom_half m)
        refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
        refine le_trans (nn_finset_sum_le_sum (Finset.range (K + 1)) fun k _ => le_of_lt (hφ_lt (m + k))) (le_nnSup ⟨K, rfl⟩)
      refine lt_of_le_of_lt (le_trans hsub hser_le) ?_
      rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (le_of_lt hε)]
      exact hpow_lt
    refine ⟨Set.univ \ Bm, M.sdiff_mem M.univ_mem hBm_m, ?_, fun η hη => ?_⟩
    · have heq : Set.univ \ (Set.univ \ Bm) = Bm := by ext x; simp
      rwa [heq]
    · obtain ⟨j₀, hj₀⟩ := exists_nat_gt (1 / η)
      refine ⟨max m j₀, fun j hj x hx => ?_⟩
      have hjm : m ≤ j := le_trans (le_max_left _ _) hj
      have hj0 : j₀ ≤ j := le_trans (le_max_right _ _) hj
      have hnot : x ∉ Bm := hx.2
      have hk : x ∉ { y | (1 / 2 : ℝ) ^ (m + (j - m) + 1) ≤ |fseq (φ (m + (j - m))) y - f y| } :=
        fun h => hnot (Set.mem_iUnion.mpr ⟨j - m, h⟩)
      rw [show m + (j - m) = j by omega] at hk
      have hlt1 : |fseq (φ j) x - f x| < (1 / 2 : ℝ) ^ (j + 1) := lt_of_not_ge hk
      have hlt2 : (1 / 2 : ℝ) ^ (j + 1) < η := by
        have h2j : ((j + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast Nat.lt_two_pow_self
        have h1 : 1 / η < (2 : ℝ) ^ (j + 1) :=
          lt_of_lt_of_le (lt_of_lt_of_le hj₀ (by exact_mod_cast Nat.le_trans hj0 (Nat.le_succ j)))
            (le_of_lt h2j)
        rw [one_div_pow]
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1))).mpr
          (by have := (div_lt_iff₀ hη).mp h1; linarith)
      exact lt_trans hlt1 hlt2
  exact ⟨φ, hφ_strict, hcu,
    (TINT_PRO_00041_almost_uniform_imp_ae_and_measure μ hf_m (fun j => hfseq_m (φ j)) hcu).1⟩

/-! ### `TINT-THM-00045` (§8.5.3): Teorema de Egorov (1911) -/

/-- `TINT-THM-00045`: Teorema de Egorov (1911) en espacios de medida finita (`μ(X) < +∞`). -/
theorem TINT_THM_00045_egorov {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (hfin : μ Set.univ < posInf)
    {fseq : ℕ → X → ℝ} {f : X → ℝ}
    (hf_m : TINT_DEF_00023_RealMeasurable M f)
    (hfseq_m : ∀ k, TINT_DEF_00023_RealMeasurable M (fseq k))
    (hae : TINT_DEF_00027_AlmostEverywhere μ (fun x => Tendsto (fun k => fseq k x) atTop (nhds (f x)))) :
    TINT_DEF_00037_TendstoAlmostUniform μ fseq f ∧
    TINT_DEF_00037_TendstoInMeasure μ fseq f := by
  classical
  obtain ⟨N₀, hN₀m, hN₀z, hN₀conv⟩ := hae
  let X₀ : Set X := Set.univ \ N₀
  have hX₀m : X₀ ∈ M.sets := M.sdiff_mem M.univ_mem hN₀m
  have hcu : TINT_DEF_00037_TendstoAlmostUniform μ fseq f := fun ε hε => by
    let B : ℕ → ℕ → Set X := fun m N =>
      ⋃ k : ℕ, if N ≤ k then X₀ ∩ { x | 1 / ((m + 1 : ℕ) : ℝ) ≤ |fseq k x - f x| } else ∅
    have hB_m : ∀ m N, B m N ∈ M.sets := fun m N => M.iUnion_mem _ fun k => by
      by_cases h : N ≤ k
      · rw [if_pos h]; exact M.inter_mem hX₀m (abs_diff_ge_measurable (hfseq_m k) hf_m _ (by positivity))
      · rw [if_neg h]; exact M.empty_mem
    have hB_anti : ∀ m, Antitone (B m) := fun m N₁ N₂ hN x hx => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      by_cases h2 : N₂ ≤ k
      · rw [if_pos h2] at hk; exact Set.mem_iUnion.mpr ⟨k, by rw [if_pos (le_trans hN h2)]; exact hk⟩
      · rw [if_neg h2] at hk; exact False.elim hk
    have hB_inter : ∀ m, (⋂ N : ℕ, B m N) = ∅ := fun m => by
      ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hall
      have hxX₀ : x ∈ X₀ := by
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hall 0)
        rw [if_pos (Nat.zero_le k)] at hk; exact hk.1
      have hconv := hN₀conv x hxX₀.2
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) (1 / ((m + 1 : ℕ) : ℝ)) (by positivity)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hall N)
      by_cases hle : N ≤ k
      · rw [if_pos hle] at hk
        have hd := hN k hle; rw [Real.dist_eq] at hd
        exact not_lt.mpr hk.2 hd
      · rw [if_neg hle] at hk; exact hk
    have hB_hex : ∀ m : ℕ, ∃ N : ℕ, μ (B m N) < ofReal (ε / (2 : ℝ) ^ (m + 1)) := fun m => by
      have h0_fin : μ (B m 0) < posInf :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ (hB_m m 0) M.univ_mem (Set.subset_univ _)).2.1 hfin
      have hcont := TINT_PRO_00026_continuity_from_above μ (B m) (hB_m m) (hB_anti m) h0_fin
      rw [hB_inter m, μ.empty] at hcont
      have hlt : TINT_PRO_00023_nnInf (Set.range fun N => μ (B m N)) < ofReal (ε / (2 : ℝ) ^ (m + 1)) := by
        rw [← hcont, ofReal_of_nonneg (by positivity)]
        show (0 : ℝ) < ε / (2 : ℝ) ^ (m + 1); positivity
      obtain ⟨_, ⟨N, rfl⟩, hNlt⟩ := exists_lt_of_nnInf_lt hlt
      exact ⟨N, hNlt⟩
    let Nm : ℕ → ℕ := fun m => @Nat.find _ (Classical.decPred _) (hB_hex m)
    have hNm_lt : ∀ m, μ (B m (Nm m)) < ofReal (ε / (2 : ℝ) ^ (m + 1)) :=
      fun m => @Nat.find_spec _ (Classical.decPred _) (hB_hex m)
    let bad : Set X := N₀ ∪ ⋃ m : ℕ, B m (Nm m)
    have hbad_m : bad ∈ M.sets := M.union_mem hN₀m (M.iUnion_mem _ fun m => hB_m m (Nm m))
    have hbad_lt : μ bad < ofReal ε := by
      have hu := measure_union_le μ hN₀m (M.iUnion_mem _ fun m => hB_m m (Nm m))
      rw [hN₀z, zero_add] at hu
      have hs := TINT_PRO_00026_countable_subadditivity μ (fun m => B m (Nm m)) (fun m => hB_m m (Nm m))
      exact lt_of_le_of_lt (le_trans hu hs) (series_lt_of_terms_lt_geom hε hNm_lt)
    refine ⟨Set.univ \ bad, M.sdiff_mem M.univ_mem hbad_m, ?_, fun η hη => ?_⟩
    · have heq : Set.univ \ (Set.univ \ bad) = bad := by ext x; simp
      rwa [heq]
    · obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
      have hsm : 1 / ((m + 1 : ℕ) : ℝ) < η := by
        have h1 : 1 / η < ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast Nat.le_succ m)
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr
          (by have := (div_lt_iff₀ hη).mp h1; linarith)
      refine ⟨Nm m, fun k hk x hx => ?_⟩
      have hxX₀ : x ∈ X₀ := ⟨trivial, fun h => hx.2 (Or.inl h)⟩
      have hnot : x ∉ B m (Nm m) := fun h => hx.2 (Or.inr (Set.mem_iUnion.mpr ⟨m, h⟩))
      have hnotk : ¬ (1 / ((m + 1 : ℕ) : ℝ) ≤ |fseq k x - f x|) := fun h =>
        hnot (Set.mem_iUnion.mpr ⟨k, by rw [if_pos hk]; exact ⟨hxX₀, h⟩⟩)
      exact lt_trans (lt_of_not_ge hnotk) hsm
  exact ⟨hcu, (TINT_PRO_00041_almost_uniform_imp_ae_and_measure μ hf_m hfseq_m hcu).2⟩

/-! ### `TINT-CEX-00022` (§8.5.4): Separación completa de los cuatro modos de convergencia -/

private lemma Icc01_mem_lebesgue1D_cm :
    Set.Icc (0 : ℝ) 1 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
  borelR_subset_lebesgue1D (by
    have hco : (Set.Icc (0 : ℝ) 1)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)

private lemma Icc_mem_lebesgue1D_cm (a b : ℝ) :
    Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
  borelR_subset_lebesgue1D (by
    have hco : (Set.Icc a b)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)

private lemma lebesgue1D_Icc_eq {a b : ℝ} (hab : a ≤ b) :
    TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) = ofReal (b - a) := by
  have hbox := TINT_THM_00025_box_vol.1 (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) (fun _ => hab)
  have h1 : TINT_DEF_00022_embed1D '' Set.Icc a b =
      TINT_DEF_00018_closedBox (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) := by
    ext v; simp only [Set.mem_image, Set.mem_Icc, TINT_DEF_00018_closedBox]
    constructor
    · rintro ⟨y, hy, rfl⟩ _; exact hy
    · intro hv; exact ⟨v 0, hv 0, by funext i; fin_cases i; rfl⟩
  rw [show TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) =
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Icc a b) from rfl, h1, hbox,
    Fin.prod_univ_one]

/-- `TINT-CEX-00022` (Parte 1a): Intervalo diádico `I_n = [j / 2^k, (j + 1) / 2^k]` para `n = 2^k + j`. -/
noncomputable def TINT_CEX_00022_typewriterInterval (n : ℕ) : Set ℝ :=
  if 1 ≤ n then
    let k := Nat.log 2 n
    let j := n - 2 ^ k
    Set.Icc ((j : ℝ) / (2 : ℝ) ^ k) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)
  else ∅

/-- `TINT-CEX-00022` (Parte 1b): Función de la máquina de escribir `f_n := 1_{I_n}`. -/
noncomputable def TINT_CEX_00022_typewriterFun (n : ℕ) : ℝ → ℝ :=
  TINT_DEF_00024_indicator (TINT_CEX_00022_typewriterInterval n)

/-- `TINT-CEX-00022` (Parte 1c): `‖f_n‖_p → 0` (`1 ≤ p < ∞`) y `f_n →^{λ₁} 0`, pero no converge
en ningún punto `x ∈ [0, 1]` ni casi uniformemente. -/
theorem TINT_CEX_00022_typewriter_separation {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n => (TINT_DEF_00034_lpNorm lebesgueIcc01 (.fin p hp)
      (ofRealFun (TINT_CEX_00022_typewriterFun (n + 1)))).toReal) atTop (nhds 0) ∧
    TINT_DEF_00037_TendstoInMeasure lebesgueIcc01
      (fun n => TINT_CEX_00022_typewriterFun (n + 1)) (fun _ => 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      ¬ ∃ L : ℝ, Tendsto (fun n => TINT_CEX_00022_typewriterFun (n + 1) x) atTop (nhds L)) ∧
    ¬ TINT_DEF_00037_TendstoAlmostUniform lebesgueIcc01
      (fun n => TINT_CEX_00022_typewriterFun (n + 1)) (fun _ => 0) := by
  have hp0 : 0 < p := by linarith
  have hI_sub : ∀ n : ℕ, TINT_CEX_00022_typewriterInterval (n + 1) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro n x hx
    dsimp only [TINT_CEX_00022_typewriterInterval] at hx
    rw [if_pos (Nat.succ_le_succ (Nat.zero_le n))] at hx
    set k := Nat.log 2 (n + 1)
    set j := (n + 1) - 2 ^ k
    have hj_lt : j < 2 ^ k := by
      have h1 : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      have h2 : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
      have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      omega
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine ⟨le_trans (by positivity) hx.1, le_trans hx.2 ?_⟩
    exact (div_le_one hpow_pos).mpr (by exact_mod_cast hj_lt)
  have hI_m : ∀ n : ℕ, TINT_CEX_00022_typewriterInterval (n + 1) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    intro n; dsimp only [TINT_CEX_00022_typewriterInterval]; rw [if_pos (Nat.succ_le_succ (Nat.zero_le n))]
    exact Icc_mem_lebesgue1D_cm _ _
  have hnorm_eq : ∀ n : ℕ,
      TINT_DEF_00034_lpNorm lebesgueIcc01 (.fin p hp)
        (ofRealFun (TINT_CEX_00022_typewriterFun (n + 1))) =
        ofReal (TINT_LEM_00011_rpow ((1 / 2 : ℝ) ^ (Nat.log 2 (n + 1))) (1 / p)) := by
    intro n
    rw [TINT_CEX_00022_typewriterFun, lpNorm_fin_indicator lebesgueIcc01 hp (hI_m n)]
    have hmeas : lebesgueIcc01 (TINT_CEX_00022_typewriterInterval (n + 1)) =
        ofReal ((1 / 2 : ℝ) ^ (Nat.log 2 (n + 1))) := by
      show TINT_DEF_00022_lebesgueMeasure1D (TINT_CEX_00022_typewriterInterval (n + 1) ∩ Set.Icc 0 1) = _
      rw [Set.inter_eq_left.mpr (hI_sub n)]
      dsimp only [TINT_CEX_00022_typewriterInterval]; rw [if_pos (Nat.succ_le_succ (Nat.zero_le n))]
      set k := Nat.log 2 (n + 1)
      set j := (n + 1) - 2 ^ k
      have hlen : (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) - ((j : ℝ) / (2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ k := by
        rw [one_div_pow]; push_cast; ring
      rw [lebesgue1D_Icc_eq (by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]), hlen]
    rw [hmeas, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
  have hnorm_lim : Tendsto (fun n => (TINT_DEF_00034_lpNorm lebesgueIcc01 (.fin p hp)
      (ofRealFun (TINT_CEX_00022_typewriterFun (n + 1)))).toReal) atTop (nhds 0) := by
    have heq : (fun n => (TINT_DEF_00034_lpNorm lebesgueIcc01 (.fin p hp)
        (ofRealFun (TINT_CEX_00022_typewriterFun (n + 1)))).toReal) =
        fun n => TINT_LEM_00011_rpow ((1 / 2 : ℝ) ^ (Nat.log 2 (n + 1))) (1 / p) := by
      funext n; rw [hnorm_eq n, toReal_ofReal_of_nonneg (rpow_nonneg_c8 _ _)]
    rw [heq, Metric.tendsto_atTop]; intro ε hε
    let δ := TINT_LEM_00011_rpow ε p
    have hδ : 0 < δ := rpow_pos_c8 hε p
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / δ)
    refine ⟨2 ^ k₀, fun n hn => ?_⟩
    have hlog : k₀ ≤ Nat.log 2 (n + 1) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hsmall : (1 / 2 : ℝ) ^ (Nat.log 2 (n + 1)) < δ := by
      have h1 : (k₀ : ℝ) < (2 : ℝ) ^ k₀ := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (Nat.log 2 (n + 1)) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlog
      have h3 : 1 / δ < (2 : ℝ) ^ (Nat.log 2 (n + 1)) := lt_of_lt_of_le (lt_trans hk₀ h1) h2
      rw [one_div_pow]
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 1)))).mpr
        (by have := (div_lt_iff₀ hδ).mp h3; linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (rpow_nonneg_c8 _ _)]
    have h := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (1 / p) (by positivity))
      (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (le_of_lt hδ)) hsmall
    dsimp only [δ] at h
    rwa [rpow_mul_c8 (le_of_lt hε) hp0 (by positivity), mul_one_div_cancel (ne_of_gt hp0),
      rpow_one_right_c8 (le_of_lt hε)] at h
  have hmeas_lim : TINT_DEF_00037_TendstoInMeasure lebesgueIcc01
      (fun n => TINT_CEX_00022_typewriterFun (n + 1)) (fun _ => 0) :=
    TINT_PRO_00041_lp_imp_in_measure lebesgueIcc01 (.fin p hp) (realMeasurable_const_c8 _ 0)
      (fun n => realMeasurable_indicator (hI_m n))
      (fun n => by simp_rw [sub_zero]; rw [hnorm_eq n, ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; trivial)
      (by simpa [sub_zero] using hnorm_lim)
  have hno_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ¬ ∃ L : ℝ, Tendsto (fun n => TINT_CEX_00022_typewriterFun (n + 1) x) atTop (nhds L) := by
    intro x hx ⟨L, hL⟩
    have hex1 : ∀ k ≥ 2, ∃ n ≥ 2 ^ k, TINT_CEX_00022_typewriterFun n x = 1 := by
      intro k _
      let j : ℕ := min (2 ^ k - 1) ⌊x * (2 : ℝ) ^ k⌋₊
      have hj_lt : j < 2 ^ k := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hp zero_lt_one)
      have hlog : Nat.log 2 (2 ^ k + j) = k := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) (by
            have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
            omega))
        · exact Nat.le_log_of_pow_le (by norm_num) (Nat.le_add_right _ _)
      refine ⟨2 ^ k + j, Nat.le_add_right _ _, ?_⟩
      have hIeq : TINT_CEX_00022_typewriterInterval (2 ^ k + j) =
          Set.Icc ((j : ℝ) / (2 : ℝ) ^ k) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
        dsimp only [TINT_CEX_00022_typewriterInterval]
        rw [if_pos (Nat.le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)), hlog, Nat.add_sub_cancel_left]
      dsimp only [TINT_CEX_00022_typewriterFun]
      rw [hIeq]; dsimp only [TINT_DEF_00024_indicator]
      rw [if_pos]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      constructor
      · have hle : (j : ℝ) ≤ x * (2 : ℝ) ^ k :=
          le_trans (Nat.cast_le.mpr (min_le_right (2 ^ k - 1) ⌊x * (2 : ℝ) ^ k⌋₊))
            (Nat.floor_le (mul_nonneg hx.1 (le_of_lt hpow_pos)))
        exact (div_le_iff₀ hpow_pos).mpr hle
      · by_cases hmin : ⌊x * (2 : ℝ) ^ k⌋₊ ≤ 2 ^ k - 1
        · have hjeq : j = ⌊x * (2 : ℝ) ^ k⌋₊ := min_eq_right hmin
          rw [hjeq]
          exact (le_div_iff₀ hpow_pos).mpr (by push_cast; exact le_of_lt (Nat.lt_floor_add_one _))
        · have hjeq : j = 2 ^ k - 1 := min_eq_left (le_of_not_ge hmin)
          rw [hjeq]
          have hadd : j + 1 = 2 ^ k := by rw [hjeq]; exact Nat.sub_add_cancel Nat.one_le_two_pow
          rw [show ((2 ^ k - 1 + 1 : ℕ) : ℝ) = (2 : ℝ) ^ k by
            exact_mod_cast Nat.sub_add_cancel (Nat.one_le_two_pow (n := k)), div_self (ne_of_gt hpow_pos)]
          exact hx.2
    have hex0 : ∀ k ≥ 2, ∃ n ≥ 2 ^ k, TINT_CEX_00022_typewriterFun n x = 0 := by
      intro k hk
      let j : ℕ := if x ≤ 1 / 2 then 2 ^ k - 1 else 0
      have hj_lt : j < 2 ^ k := by
        dsimp only [j]; split_ifs
        · exact Nat.sub_lt Nat.one_le_two_pow zero_lt_one
        · exact pow_pos (by norm_num) k
      have hlog : Nat.log 2 (2 ^ k + j) = k := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) (by
            have h3 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
            omega))
        · exact Nat.le_log_of_pow_le (by norm_num) (Nat.le_add_right _ _)
      refine ⟨2 ^ k + j, Nat.le_add_right _ _, ?_⟩
      have hIeq : TINT_CEX_00022_typewriterInterval (2 ^ k + j) =
          Set.Icc ((j : ℝ) / (2 : ℝ) ^ k) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
        dsimp only [TINT_CEX_00022_typewriterInterval]
        rw [if_pos (Nat.le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)), hlog, Nat.add_sub_cancel_left]
      dsimp only [TINT_CEX_00022_typewriterFun]
      rw [hIeq]; dsimp only [TINT_DEF_00024_indicator]
      rw [if_neg]
      have hpow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
        have h1 : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
        exact_mod_cast h1
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by linarith
      intro hmem
      dsimp only [j] at hmem
      by_cases hxh : x ≤ 1 / 2
      · rw [if_pos hxh] at hmem
        have h1 := (div_le_iff₀ hpow_pos).mp hmem.1
        have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
          rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
        rw [hcast] at h1; nlinarith
      · rw [if_neg hxh] at hmem
        have h2 := (le_div_iff₀ hpow_pos).mp hmem.2
        push_cast at h2; nlinarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL) (1 / 2) (by norm_num)
    let k := max 2 (N + 1)
    have hk_geN : N + 1 ≤ 2 ^ k := le_trans (le_max_right 2 (N + 1)) (le_of_lt Nat.lt_two_pow_self)
    obtain ⟨n1, hn1, hv1⟩ := hex1 k (le_max_left _ _)
    obtain ⟨n0, hn0, hv0⟩ := hex0 k (le_max_left _ _)
    have hd1 := hN (n1 - 1) (by omega)
    have hd0 := hN (n0 - 1) (by omega)
    rw [show n1 - 1 + 1 = n1 by omega, hv1, Real.dist_eq, abs_lt] at hd1
    rw [show n0 - 1 + 1 = n0 by omega, hv0, Real.dist_eq, abs_lt] at hd0
    linarith
  refine ⟨hnorm_lim, hmeas_lim, hno_pt, fun hcu => ?_⟩
  obtain ⟨Z, hZm, hZ0, hZconv⟩ := (TINT_PRO_00041_almost_uniform_imp_ae_and_measure lebesgueIcc01
    (realMeasurable_const_c8 _ 0) (fun n => realMeasurable_indicator (hI_m n)) hcu).1
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Z := fun x hx => by
    by_contra hxZ; exact hno_pt x hx ⟨0, hZconv x hxZ⟩
  have hle0 := hZ0 ▸ (TINT_PRO_00026_mono_and_sdiff lebesgueIcc01 Icc01_mem_lebesgue1D_cm hZm hsub).2.1
  have hpos1 : 0 < lebesgueIcc01 (Set.Icc (0 : ℝ) 1) := by
    show 0 < TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1 ∩ Set.Icc 0 1)
    rw [Set.inter_self, lebesgue1D_Icc_eq zero_le_one, sub_zero, ofReal_one_c8]
    show (0 : ℝ) < 1; norm_num
  exact not_lt.mpr hle0 hpos1

/-- `TINT-CEX-00022` (Parte 2a): Deriva al infinito `g_k := 1_{[k, k+1]}` en `ℝ`. -/
noncomputable def TINT_CEX_00022_slidingBlock (k : ℕ) : ℝ → ℝ :=
  TINT_DEF_00024_indicator (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ))

/-- `TINT-CEX-00022` (Parte 2b): `g_k → 0` puntualmente en todo `ℝ`, pero no converge en medida,
ni casi uniformemente, y `‖g_k‖_p = 1` para todo `1 ≤ p ≤ ∞`. -/
theorem TINT_CEX_00022_sliding_separation :
    (∀ x : ℝ, Tendsto (fun k => TINT_CEX_00022_slidingBlock k x) atTop (nhds 0)) ∧
    (∀ k : ℕ, TINT_DEF_00022_lebesgueMeasure1D
      { x | (1 / 2 : ℝ) ≤ |TINT_CEX_00022_slidingBlock k x - 0| } = 1) ∧
    (¬ TINT_DEF_00037_TendstoInMeasure TINT_DEF_00022_lebesgueMeasure1D
      TINT_CEX_00022_slidingBlock (fun _ => 0)) ∧
    (¬ TINT_DEF_00037_TendstoAlmostUniform TINT_DEF_00022_lebesgueMeasure1D
      TINT_CEX_00022_slidingBlock (fun _ => 0)) ∧
    (∀ (k : ℕ) (e : TINT_DEF_00034_Exponent),
      (TINT_DEF_00034_lpNorm TINT_DEF_00022_lebesgueMeasure1D e
        (ofRealFun (TINT_CEX_00022_slidingBlock k))).toReal = 1) := by
  have hpt : ∀ x : ℝ, Tendsto (fun k => TINT_CEX_00022_slidingBlock k x) atTop (nhds 0) := fun x => by
    obtain ⟨K, hK⟩ := exists_nat_gt x
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => ?_
    dsimp only [TINT_CEX_00022_slidingBlock, TINT_DEF_00024_indicator]
    rw [if_neg fun hm => by linarith [hm.1, show (K : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]]
  have hmeas_set : ∀ k : ℕ,
      { x | (1 / 2 : ℝ) ≤ |TINT_CEX_00022_slidingBlock k x - 0| } =
        Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun k => by
    ext x; simp only [Set.mem_setOf_eq, sub_zero, TINT_CEX_00022_slidingBlock, TINT_DEF_00024_indicator]
    by_cases h : x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)
    · simp only [h, iff_true]; norm_num
    · simp only [h, iff_false]; norm_num
  have hmeas1 : ∀ k : ℕ, TINT_DEF_00022_lebesgueMeasure1D
      { x | (1 / 2 : ℝ) ≤ |TINT_CEX_00022_slidingBlock k x - 0| } = 1 := fun k => by
    rw [hmeas_set k, lebesgue1D_Icc_eq (by push_cast; linarith),
      show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, ofReal_one_c8]
  have hnot_m : ¬ TINT_DEF_00037_TendstoInMeasure TINT_DEF_00022_lebesgueMeasure1D
      TINT_CEX_00022_slidingBlock (fun _ => 0) := fun hm => by
    obtain ⟨N, hN⟩ := (hm (1 / 2) (by norm_num)).2 (1 / 2) (by norm_num)
    have hlt := hN N le_rfl; rw [hmeas1 N] at hlt
    rw [ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hlt
    linarith [show (1 : ℝ) < 1 / 2 from hlt]
  have hnot_cu : ¬ TINT_DEF_00037_TendstoAlmostUniform TINT_DEF_00022_lebesgueMeasure1D
      TINT_CEX_00022_slidingBlock (fun _ => 0) := fun hcu =>
    hnot_m (TINT_PRO_00041_almost_uniform_imp_ae_and_measure TINT_DEF_00022_lebesgueMeasure1D
      (realMeasurable_const_c8 _ 0)
      (fun k => realMeasurable_indicator (Icc_mem_lebesgue1D_cm _ _)) hcu).2
  have hnorm1 : ∀ (k : ℕ) (e : TINT_DEF_00034_Exponent),
      (TINT_DEF_00034_lpNorm TINT_DEF_00022_lebesgueMeasure1D e
        (ofRealFun (TINT_CEX_00022_slidingBlock k))).toReal = 1 := fun k e => by
    cases e with
    | fin p hp =>
      rw [TINT_CEX_00022_slidingBlock, lpNorm_fin_indicator _ hp (Icc_mem_lebesgue1D_cm _ _),
        lebesgue1D_Icc_eq (by push_cast; linarith),
        show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, ofReal_one_c8,
        nnPow_one (by positivity)]; rfl
    | infty =>
      have hle1 : TINT_DEF_00034_essSup TINT_DEF_00022_lebesgueMeasure1D
          (ofRealFun (TINT_CEX_00022_slidingBlock k)) ≤ .finite 1 zero_le_one :=
        TINT_PRO_00037_essSup_le_of_ae_bound _ (realMeasurable_indicator (Icc_mem_lebesgue1D_cm _ _))
          zero_le_one (ae_of_all _ fun x => by
            change extAbs (.finite (TINT_CEX_00022_slidingBlock k x)) ≤ .finite 1 zero_le_one
            rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
            dsimp only [TINT_CEX_00022_slidingBlock, TINT_DEF_00024_indicator]
            split_ifs <;> show _ ≤ (1 : ℝ) <;> norm_num)
      have hge1 : .finite 1 zero_le_one ≤ TINT_DEF_00034_essSup TINT_DEF_00022_lebesgueMeasure1D
          (ofRealFun (TINT_CEX_00022_slidingBlock k)) := by
        by_contra hlt; push Not at hlt
        obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt trivial)
        rw [hreq] at hlt
        have hr_lt : r < 1 := hlt
        obtain ⟨Z, hZm, hZ0, hZle⟩ := TINT_PRO_00037_essSup_ae_bound TINT_DEF_00022_lebesgueMeasure1D
          (realMeasurable_indicator (Icc_mem_lebesgue1D_cm _ _))
          (show TINT_DEF_00034_essSup TINT_DEF_00022_lebesgueMeasure1D
            (ofRealFun (TINT_CEX_00022_slidingBlock k)) < posInf by
              rw [hreq]; exact (lt_posInf_iff_exists_finite _).mpr ⟨r, hr0, rfl⟩)
        have hsub : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Z := fun x hx => by
          by_contra hxZ
          have h1 := hZle x hxZ
          have h1' : extAbs (.finite (TINT_CEX_00022_slidingBlock k x)) ≤
              TINT_DEF_00034_essSup _ (ofRealFun (TINT_CEX_00022_slidingBlock k)) := h1
          rw [hreq, extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at h1'
          have h1'' : |TINT_CEX_00022_slidingBlock k x| ≤ r := h1'
          have : TINT_CEX_00022_slidingBlock k x = 1 := if_pos hx
          rw [this, abs_one] at h1''; linarith
        have hle0 := hZ0 ▸ (TINT_PRO_00026_mono_and_sdiff _ (Icc_mem_lebesgue1D_cm _ _) hZm hsub).2.1
        rw [lebesgue1D_Icc_eq (by push_cast; linarith),
          show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, ofReal_one_c8] at hle0
        linarith [show (1 : ℝ) ≤ 0 from hle0]
      change (TINT_DEF_00034_essSup _ _).toReal = 1
      rw [le_antisymm hle1 hge1]; rfl
  exact ⟨hpt, hmeas1, hnot_m, hnot_cu, hnorm1⟩

/-- `TINT-CEX-00022` (Parte 3a): Pico creciente `h_k := k · 1_{[0, 1/k]}` en `[0, 1]`. -/
noncomputable def TINT_CEX_00022_growingPeak (k : ℕ) (x : ℝ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * TINT_DEF_00024_indicator (Set.Icc (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))) x

/-- `TINT-CEX-00022` (Parte 3b): `h_k → 0` `λ₁`-c.t.p., casi uniformemente y en medida,
pero `‖h_k‖_p ≥ 1` para todo `k` y todo `p ∈ [1, ∞]`. -/
theorem TINT_CEX_00022_peak_separation :
    TINT_DEF_00027_AlmostEverywhere lebesgueIcc01
      (fun x => Tendsto (fun k => TINT_CEX_00022_growingPeak k x) atTop (nhds 0)) ∧
    TINT_DEF_00037_TendstoAlmostUniform lebesgueIcc01 TINT_CEX_00022_growingPeak (fun _ => 0) ∧
    TINT_DEF_00037_TendstoInMeasure lebesgueIcc01 TINT_CEX_00022_growingPeak (fun _ => 0) ∧
    (∀ (k : ℕ) (e : TINT_DEF_00034_Exponent),
      1 ≤ (TINT_DEF_00034_lpNorm lebesgueIcc01 e (ofRealFun (TINT_CEX_00022_growingPeak k))).toReal) := by
  have hfin1 : lebesgueIcc01 Set.univ < posInf := by
    show TINT_DEF_00022_lebesgueMeasure1D (Set.univ ∩ Set.Icc 0 1) < posInf
    rw [Set.univ_inter, lebesgue1D_Icc_eq zero_le_one, sub_zero, ofReal_one_c8]; trivial
  have h0_zero : lebesgueIcc01 ({0} : Set ℝ) = 0 := by
    show TINT_DEF_00022_lebesgueMeasure1D ({0} ∩ Set.Icc 0 1) = 0
    have : ({0} : Set ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 0 := by ext x; simp [le_antisymm_iff]
    rw [this, lebesgue1D_Icc_eq le_rfl, sub_self, ofReal_zero_c8]
  have hae : TINT_DEF_00027_AlmostEverywhere lebesgueIcc01
      (fun x => Tendsto (fun k => TINT_CEX_00022_growingPeak k x) atTop (nhds 0)) :=
    ⟨({0} : Set ℝ) ∪ (Set.Icc 0 1)ᶜ,
      TINT_DEF_00022_lebesgueSigma1D.union_mem (by
        have : ({0} : Set ℝ) = Set.Icc 0 0 := by ext x; simp [le_antisymm_iff]
        rw [this]; exact Icc_mem_lebesgue1D_cm 0 0)
        (TINT_DEF_00022_lebesgueSigma1D.compl_mem Icc01_mem_lebesgue1D_cm),
      by
        have h0m : ({0} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
          have : ({0} : Set ℝ) = Set.Icc 0 0 := by ext x; simp [le_antisymm_iff]
          rw [this]; exact Icc_mem_lebesgue1D_cm 0 0
        have hu := measure_union_le lebesgueIcc01 h0m
          (TINT_DEF_00022_lebesgueSigma1D.compl_mem Icc01_mem_lebesgue1D_cm)
        have hcz : lebesgueIcc01 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
          show TINT_DEF_00022_lebesgueMeasure1D ((Set.Icc 0 1)ᶜ ∩ Set.Icc 0 1) = 0
          rw [Set.compl_inter_self]; exact TINT_DEF_00022_lebesgueMeasure1D.empty
        rw [h0_zero, hcz, add_zero] at hu; exact le_antisymm hu (zero_le _),
      fun x hx => by
        have hxpos : 0 < x := by
          have h1 : x ∈ Set.Icc (0 : ℝ) 1 := by by_contra h; exact hx (Or.inr h)
          exact lt_of_le_of_ne h1.1 (Ne.symm fun h => hx (Or.inl h))
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / x)
        refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => ?_
        dsimp only [TINT_CEX_00022_growingPeak, TINT_DEF_00024_indicator]
        rw [if_neg fun hm => by
          have h1 : 1 / ((k + 1 : ℕ) : ℝ) < x :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))).mpr
              (by
                have hKk : (K : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_trans hk (Nat.le_succ k))
                have := (div_lt_iff₀ hxpos).mp (lt_of_lt_of_le hK hKk)
                linarith)
          linarith [hm.2], mul_zero]⟩
  have hEgorov := TINT_THM_00045_egorov lebesgueIcc01 hfin1 (realMeasurable_const_c8 _ 0)
    (fun k => realMeasurable_mul (realMeasurable_const_c8 _ _) (realMeasurable_indicator (Icc_mem_lebesgue1D_cm _ _))) hae
  have hge1 : ∀ (k : ℕ) (e : TINT_DEF_00034_Exponent),
      1 ≤ (TINT_DEF_00034_lpNorm lebesgueIcc01 e (ofRealFun (TINT_CEX_00022_growingPeak k))).toReal := by
    intro k e
    have hsub : Set.Icc (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
      ⟨hx.1, le_trans hx.2 (div_le_one (by positivity) |>.mpr (by exact_mod_cast Nat.succ_pos k))⟩
    have hmI : lebesgueIcc01 (Set.Icc (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ))) =
        ofReal (1 / ((k + 1 : ℕ) : ℝ)) := by
      show TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 (1 / ((k + 1 : ℕ) : ℝ)) ∩ Set.Icc 0 1) = _
      rw [Set.inter_eq_left.mpr hsub, lebesgue1D_Icc_eq (by positivity), sub_zero]
    cases e with
    | fin p hp =>
      have hp0 : 0 < p := by linarith
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 : TINT_DEF_00034_lpNorm lebesgueIcc01 (.fin p hp)
          (ofRealFun (TINT_CEX_00022_growingPeak k)) =
          ofReal (((k + 1 : ℕ) : ℝ) * TINT_LEM_00011_rpow (1 / ((k + 1 : ℕ) : ℝ)) (1 / p)) := by
        dsimp only [TINT_DEF_00034_lpNorm]
        have hpow : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_CEX_00022_growingPeak k) x)) p hp0) =
            fun x => ofReal (TINT_LEM_00011_rpow ((k + 1 : ℕ) : ℝ) p) *
              TINT_DEF_00024_nnIndicator (Set.Icc 0 (1 / ((k + 1 : ℕ) : ℝ))) x := by
          funext x; rw [ofRealFun, extAbs_fin]; dsimp only [TINT_CEX_00022_growingPeak, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator]
          split_ifs with hx
          · rw [mul_one, mul_one, abs_of_pos hkpos, ofReal_of_nonneg (le_of_lt hkpos),
              ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
          · rw [mul_zero, mul_zero, abs_zero, ofReal_zero_c8, nnPow_zero hp0]
        rw [hpow, (TINT_PRO_00032_mono_homog_null lebesgueIcc01
            (TINT_DEF_00024_nnIndicator (Set.Icc 0 (1 / ((k + 1 : ℕ) : ℝ)))) (fun _ => 0)).2.2.1
            (TINT_LEM_00011_rpow ((k + 1 : ℕ) : ℝ) p) (rpow_nonneg_c8 _ _),
          nnIntegral_indicator_c8 lebesgueIcc01 (Icc_mem_lebesgue1D_cm _ _), hmI,
          ofReal_of_nonneg (rpow_nonneg_c8 _ _), ofReal_of_nonneg (by positivity), finite_mul_finite,
          ofReal_of_nonneg (mul_nonneg (le_of_lt hkpos) (rpow_nonneg_c8 _ _))]
        apply ext_finite
        show TINT_LEM_00011_rpow (TINT_LEM_00011_rpow ((k + 1 : ℕ) : ℝ) p * (1 / ((k + 1 : ℕ) : ℝ))) (1 / p) = _
        rw [rpow_mul_base_c8 (rpow_nonneg_c8 _ _) (by positivity) (by positivity),
          rpow_mul_c8 (le_of_lt hkpos) hp0 (by positivity), mul_one_div_cancel (ne_of_gt hp0),
          rpow_one_right_c8 (le_of_lt hkpos)]
      rw [h1, toReal_ofReal_of_nonneg (mul_nonneg (le_of_lt hkpos) (rpow_nonneg_c8 _ _))]
      have hge : 1 / ((k + 1 : ℕ) : ℝ) ≤ TINT_LEM_00011_rpow (1 / ((k + 1 : ℕ) : ℝ)) (1 / p) := by
        have hle1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by exact_mod_cast Nat.succ_pos k)
        have hp_le1 : 1 / p ≤ 1 := (div_le_one hp0).mpr hp
        calc 1 / ((k + 1 : ℕ) : ℝ)
            = TINT_LEM_00011_rpow (1 / ((k + 1 : ℕ) : ℝ)) 1 := (rpow_one_right_c8 (by positivity)).symm
          _ ≤ TINT_LEM_00011_rpow (1 / ((k + 1 : ℕ) : ℝ)) (1 / p) := by
              unfold TINT_LEM_00011_rpow; rw [if_pos (by positivity), if_pos (by positivity)]
              have hln : TINT_LEM_00011_ln (1 / ((k + 1 : ℕ) : ℝ)) ≤ 0 := by
                have hm := (TINT_LEM_00011_ln_properties.2.2.2.2.1).monotoneOn
                  (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr zero_lt_one) hle1
                rwa [TINT_LEM_00011_ln_properties.2.2.1] at hm
              exact TINT_LEM_00011_exp_strictMono_bijective.1.monotone (by nlinarith)
      calc (1 : ℝ) = ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := by field_simp [ne_of_gt hkpos]
        _ ≤ ((k + 1 : ℕ) : ℝ) * TINT_LEM_00011_rpow (1 / ((k + 1 : ℕ) : ℝ)) (1 / p) :=
            mul_le_mul_of_nonneg_left hge (le_of_lt hkpos)
    | infty =>
      have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hge : .finite ((k + 1 : ℕ) : ℝ) (by positivity) ≤
          TINT_DEF_00034_essSup lebesgueIcc01 (ofRealFun (TINT_CEX_00022_growingPeak k)) := by
        by_contra hlt; push Not at hlt
        obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt trivial)
        rw [hreq] at hlt
        have hr_lt : r < ((k + 1 : ℕ) : ℝ) := hlt
        obtain ⟨Z, hZm, hZ0, hZle⟩ := TINT_PRO_00037_essSup_ae_bound lebesgueIcc01
          (realMeasurable_mul (realMeasurable_const_c8 _ _) (realMeasurable_indicator (Icc_mem_lebesgue1D_cm _ _)))
          (show TINT_DEF_00034_essSup lebesgueIcc01
            (ofRealFun (TINT_CEX_00022_growingPeak k)) < posInf by
              rw [hreq]; exact (lt_posInf_iff_exists_finite _).mpr ⟨r, hr0, rfl⟩)
        have hsub' : Set.Icc (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ)) ⊆ Z := fun x hx => by
          by_contra hxZ
          have h1 := hZle x hxZ
          have h1' : extAbs (.finite (TINT_CEX_00022_growingPeak k x)) ≤
              TINT_DEF_00034_essSup _ (ofRealFun (TINT_CEX_00022_growingPeak k)) := h1
          rw [hreq, extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at h1'
          have h1'' : |TINT_CEX_00022_growingPeak k x| ≤ r := h1'
          have hval : TINT_CEX_00022_growingPeak k x = ((k + 1 : ℕ) : ℝ) := by
            dsimp only [TINT_CEX_00022_growingPeak, TINT_DEF_00024_indicator]; rw [if_pos hx, mul_one]
          rw [hval, abs_of_pos (by positivity)] at h1''; linarith
        have hle0 := hZ0 ▸ (TINT_PRO_00026_mono_and_sdiff lebesgueIcc01 (Icc_mem_lebesgue1D_cm _ _) hZm hsub').2.1
        rw [hmI, ofReal_of_nonneg (by positivity)] at hle0
        linarith [show 1 / ((k + 1 : ℕ) : ℝ) ≤ 0 from hle0, show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity]
      have hfin : TINT_DEF_00034_essSup lebesgueIcc01 (ofRealFun (TINT_CEX_00022_growingPeak k)) < posInf :=
        lt_of_le_of_lt (TINT_PRO_00037_essSup_le_of_ae_bound lebesgueIcc01
          (realMeasurable_mul (realMeasurable_const_c8 _ _) (realMeasurable_indicator (Icc_mem_lebesgue1D_cm _ _)))
          (by positivity) (ae_of_all _ fun x => by
            change extAbs (.finite (TINT_CEX_00022_growingPeak k x)) ≤ .finite ((k + 1 : ℕ) : ℝ) (by positivity)
            rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
            show |TINT_CEX_00022_growingPeak k x| ≤ ((k + 1 : ℕ) : ℝ)
            dsimp only [TINT_CEX_00022_growingPeak, TINT_DEF_00024_indicator]
            split_ifs
            · rw [mul_one, abs_of_pos (by positivity)]
            · rw [mul_zero, abs_zero]; exact Nat.cast_nonneg _)) trivial
      change 1 ≤ (TINT_DEF_00034_essSup _ _).toReal
      exact le_trans hk_ge1 (toReal_le_toReal hfin hge)
  exact ⟨hae, hEgorov.1, hEgorov.2, hge1⟩

/-! ### `TINT-THM-00046` (§8.5.5): Teorema de Lusin (1912) en `ℝⁿ` y extensión en `[a, b]` -/

/-- Regularidad interior por compactos para `E ∈ ℒ(ℝⁿ)` con `λ_n(E) < +∞` (sin importar Vitali). -/
private lemma inner_regular_compact_finite {n : ℕ} {E : Set (Fin n → ℝ)}
    (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets)
    (hEfin : TINT_DEF_00022_lebesgueMeasure n E < posInf) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Fin n → ℝ), K ⊆ E ∧ IsCompact K ∧
      TINT_DEF_00022_lebesgueMeasure n (E \ K) < ofReal ε := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  let Bm : ℕ → Set (Fin n → ℝ) := fun m => TINT_DEF_00018_closedBox (fun _ => -((m + 1 : ℕ) : ℝ)) (fun _ => ((m + 1 : ℕ) : ℝ))
  have hBm_m : ∀ m, Bm m ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun m => closedBox_mem_lebesgue _ _
  have hmono : Monotone (fun m => E ∩ Bm m) := fun m₁ m₂ hm x ⟨hxE, hxB⟩ =>
    ⟨hxE, fun i => ⟨by linarith [(hxB i).1, show ((m₁ + 1 : ℕ) : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ hm],
      by linarith [(hxB i).2, show ((m₁ + 1 : ℕ) : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ hm]⟩⟩
  have hU : (⋃ m, E ∩ Bm m) = E := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
    by_cases hn0 : n = 0
    · exact ⟨0, hx, fun i => Fin.elim0 (hn0 ▸ i)⟩
    · let R := Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ (fun i : Fin n => |x i|)
      obtain ⟨m, hm⟩ := exists_nat_gt R
      exact ⟨m, hx, fun i => abs_le.mp (le_trans (Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i))
        (le_trans (le_of_lt hm) (by exact_mod_cast Nat.le_succ m)))⟩
  have hcont := TINT_PRO_00026_continuity_from_below μ (fun m => E ∩ Bm m)
    (fun m => (TINT_DEF_00022_lebesgueSigma n).inter_mem hE (hBm_m m)) hmono
  rw [hU] at hcont
  obtain ⟨mE, hmE0, hmEeq⟩ := (lt_posInf_iff_exists_finite _).mp hEfin
  by_cases hmE_z : mE = 0
  · refine ⟨∅, Set.empty_subset _, isCompact_empty, ?_⟩
    rw [Set.sdiff_empty, hmEeq, ofReal_of_nonneg (le_of_lt hε)]
    show mE < ε; rw [hmE_z]; exact hε
  · have hlt_s' : ofReal (max (mE - ε / 2) 0) < TINT_PRO_00023_nnSup (Set.range fun m => μ (E ∩ Bm m)) := by
      rw [← hcont, hmEeq, ofReal_of_nonneg (le_max_right _ _)]
      exact max_lt (by linarith) (lt_of_le_of_ne hmE0 (Ne.symm hmE_z))
    obtain ⟨_, ⟨m, rfl⟩, hmlt⟩ := exists_lt_of_lt_nnSup hlt_s'
    let E' := E ∩ Bm m
    have hE'm : E' ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_DEF_00022_lebesgueSigma n).inter_mem hE (hBm_m m)
    have hE'_fin : μ E' < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hE'm hE Set.inter_subset_left).2.1 hEfin
    have hEE'_lt : μ (E \ E') < ofReal (ε / 2) := by
      have hs := (TINT_PRO_00026_mono_and_sdiff μ hE'm hE Set.inter_subset_left).2.2 hE'_fin
      obtain ⟨r', hr'0, hr'eq⟩ := (lt_posInf_iff_exists_finite _).mp hE'_fin
      change ofReal (max (mE - ε / 2) 0) < μ E' at hmlt
      rw [hr'eq, ofReal_of_nonneg (le_max_right _ _)] at hmlt
      have hmlt' : max (mE - ε / 2) 0 < r' := hmlt
      rw [hs, hmEeq, hr'eq, ofReal_of_nonneg (by linarith)]
      show max (mE - r') 0 < ε / 2
      exact max_lt (by linarith [lt_of_le_of_lt (le_max_left (mE - ε / 2) 0) hmlt']) (by linarith)
    -- Cubrir `Bm m \ E'` por cajas abiertas
    let D := Bm m \ E'
    have hDm : D ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (hBm_m m) hE'm
    have hBm_fin : μ (Bm m) < posInf := by
      rw [closedBox_measure_eq _ _ (fun _ => by linarith), ofReal_of_nonneg (Finset.prod_nonneg fun _ _ => by linarith)]; trivial
    have hD_fin : μ D < posInf :=
      lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hDm (hBm_m m) Set.sdiff_subset).2.1 hBm_fin
    obtain ⟨mD, hmD0, hmDeq⟩ := (lt_posInf_iff_exists_finite _).mp hD_fin
    have houter : TINT_PRO_00027_lebesgueOuter n D < ofReal (mD + ε / 2) := by
      change μ D < _; rw [hmDeq, ofReal_of_nonneg (by linarith)]; show mD < mD + ε / 2; linarith
    obtain ⟨_, ⟨Q, hQcov, rfl⟩, hQlt⟩ := exists_lt_of_nnInf_lt houter
    let U : Set (Fin n → ℝ) := ⋃ k : ℕ, TINT_DEF_00022_boxSet (Q k)
    have hU_open : IsOpen U := isOpen_iUnion fun k => by
      cases Q k with
      | none => exact isOpen_empty
      | some R =>
        have heq : TINT_DEF_00022_boxSet (some R) = Set.univ.pi fun i => Set.Ioo (R.lower i) (R.upper i) := by
          ext x; simp [TINT_DEF_00022_boxSet, Chapter3.MultipleRiemann.TINT_DEF_00008_Rect.toOpenSet]
        rw [heq]; exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hUm : U ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun k => by
        cases Q k with
        | none => exact (TINT_DEF_00022_lebesgueSigma n).empty_mem
        | some R => exact openBox_mem_lebesgue R.lower R.upper
    have hU_le : μ U < ofReal (mD + ε / 2) := by
      have hsub := TINT_PRO_00026_countable_subadditivity μ (fun k => TINT_DEF_00022_boxSet (Q k))
        fun k => by
          cases Q k with
          | none => exact (TINT_DEF_00022_lebesgueSigma n).empty_mem
          | some R => exact openBox_mem_lebesgue R.lower R.upper
      have hser_le : TINT_DEF_00016_extSeries (fun k => μ (TINT_DEF_00022_boxSet (Q k))) ≤
          TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (Q k)) := by
        refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
        refine le_trans ?_ (le_nnSup ⟨K, rfl⟩)
        exact nn_finset_sum_le_sum _ fun k _ => by
          cases Q k with
          | none =>
            show μ ∅ ≤ 0; rw [μ.empty]
          | some R =>
            show μ (TINT_DEF_00018_openBox R.lower R.upper) ≤
              TINT_DEF_00015_NNExtReal.finite R.vol (le_of_lt R.vol_pos)
            rw [openBox_measure_eq R.lower R.upper R.lt,
              ofReal_of_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (sub_pos.mpr (R.lt i)))]
            exact le_rfl
      exact lt_of_le_of_lt (le_trans hsub hser_le) hQlt
    let K : Set (Fin n → ℝ) := Bm m \ U
    have hK_comp : IsCompact K := by
      have hBm_eq : Bm m = Set.univ.pi fun _ : Fin n => Set.Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) := by
        ext x; simp [Bm, TINT_DEF_00018_closedBox, Pi.le_def]; exact forall_and
      change IsCompact (Bm m \ U); rw [hBm_eq]
      exact (isCompact_univ_pi fun _ => isCompact_Icc).diff hU_open
    have hK_sub : K ⊆ E' := fun x ⟨hxB, hxU⟩ => by
      by_contra hnot; exact hxU (hQcov ⟨hxB, hnot⟩)
    have hK_m : K ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (hBm_m m) hUm
    have hE'K_lt : μ (E' \ K) < ofReal (ε / 2) := by
      have hsub : E' \ K ⊆ U \ D := fun x ⟨hxE', hxK⟩ => by
        refine ⟨by by_contra hno; exact hxK ⟨hxE'.2, hno⟩, fun h => h.2 hxE'⟩
      have hDU : D ⊆ U := hQcov
      have hs := (TINT_PRO_00026_mono_and_sdiff μ hDm hUm hDU).2.2 hD_fin
      have hle := (TINT_PRO_00026_mono_and_sdiff μ
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE'm hK_m)
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hUm hDm) hsub).2.1
      rw [hs] at hle
      obtain ⟨mU, hmU0, hmUeq⟩ := (lt_posInf_iff_exists_finite _).mp
        (lt_trans hU_le (by rw [ofReal_of_nonneg (by linarith)]; trivial))
      rw [hmUeq, ofReal_of_nonneg (by linarith)] at hU_le
      have hU_r : mU < mD + ε / 2 := hU_le
      rw [hmUeq, hmDeq] at hle
      exact lt_of_le_of_lt hle (by
        rw [ofReal_of_nonneg (by linarith)]
        show max (mU - mD) 0 < ε / 2
        exact max_lt (by linarith) (by linarith))
    refine ⟨K, Set.Subset.trans hK_sub Set.inter_subset_left, hK_comp, ?_⟩
    have hsub : E \ K ⊆ (E \ E') ∪ (E' \ K) := fun x ⟨hxE, hxK⟩ => by
      by_cases hxE' : x ∈ E'
      · exact Or.inr ⟨hxE', hxK⟩
      · exact Or.inl ⟨hxE, hxE'⟩
    have hle := le_trans (TINT_PRO_00026_mono_and_sdiff μ
      ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hK_m)
      ((TINT_DEF_00022_lebesgueSigma n).union_mem
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hE'm)
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE'm hK_m)) hsub).2.1
      (measure_union_le μ ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hE'm)
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE'm hK_m))
    refine lt_of_le_of_lt hle ?_
    obtain ⟨r1, hr1, hr1eq⟩ := (lt_posInf_iff_exists_finite _).mp
      (lt_trans hEE'_lt (by rw [ofReal_of_nonneg (by linarith)]; trivial))
    obtain ⟨r2, hr2, hr2eq⟩ := (lt_posInf_iff_exists_finite _).mp
      (lt_trans hE'K_lt (by rw [ofReal_of_nonneg (by linarith)]; trivial))
    rw [hr1eq, ofReal_of_nonneg (by linarith)] at hEE'_lt
    rw [hr2eq, ofReal_of_nonneg (by linarith)] at hE'K_lt
    have hr1_lt : r1 < ε / 2 := hEE'_lt
    have hr2_lt : r2 < ε / 2 := hE'K_lt
    rw [hr1eq, hr2eq, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
    show r1 + r2 < ε; linarith

/-- `TINT-THM-00046` (Parte 1): Teorema de Lusin (1912) en `ℝⁿ`. -/
theorem TINT_THM_00046_lusin_Rn {n : ℕ} {E : Set (Fin n → ℝ)}
    (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets)
    (hEfin : TINT_DEF_00022_lebesgueMeasure n E < posInf)
    {f : (Fin n → ℝ) → ℝ}
    (hf : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Fin n → ℝ), K ⊆ E ∧ IsCompact K ∧
      TINT_DEF_00022_lebesgueMeasure n (E \ K) < ofReal ε ∧
      ContinuousOn f K := by
  classical
  let μ := TINT_DEF_00022_lebesgueMeasure n
  -- Paso 1: caso de función simple real `s = s₁ - s₂`
  have hsimple : ∀ (s : (Fin n → ℝ) → ℝ) (hs_m : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) s)
      (hs_fin : (Set.range s).Finite) (η : ℝ) (hη : 0 < η),
      ∃ K : Set (Fin n → ℝ), K ⊆ E ∧ IsCompact K ∧
        μ (E \ K) < ofReal η ∧ ContinuousOn s K := fun s hs_m hs_fin η hη => by
    let V := hs_fin.toFinset
    by_cases hV : V.Nonempty
    · have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hV
      have hfib_m : ∀ c : ℝ, E ∩ { x | s x = c } ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun c => by
        have hEq : { x | s x = c } =
            { x | TINT_DEF_00015_ExtReal.finite c ≤ .finite (s x) } ∩
            { x | TINT_DEF_00015_ExtReal.finite (s x) ≤ .finite c } := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, TINT_DEF_00015_ExtReal.finite_le_finite]
          exact ⟨fun h => ⟨le_of_eq h.symm, le_of_eq h⟩, fun ⟨h1, h2⟩ => le_antisymm h2 h1⟩
        rw [hEq]
        exact (TINT_DEF_00022_lebesgueSigma n).inter_mem hE
          ((TINT_DEF_00022_lebesgueSigma n).inter_mem
            ((TINT_PRO_00029_ray_equivalences _ _).1.mp hs_m c)
            ((TINT_PRO_00029_ray_equivalences _ _).2.2.mp hs_m c))
      have hex_K : ∀ c : ℝ, ∃ Kc : Set (Fin n → ℝ), Kc ⊆ E ∩ { x | s x = c } ∧
          IsCompact Kc ∧ μ ((E ∩ { x | s x = c }) \ Kc) < ofReal (η / (V.card : ℝ)) := fun c =>
        inner_regular_compact_finite (hfib_m c)
          (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ (hfib_m c) hE Set.inter_subset_left).2.1 hEfin)
          (div_pos hη hVpos)
      choose Kc hKc_sub hKc_comp hKc_lt using hex_K
      let K : Set (Fin n → ℝ) := ⋃ c ∈ V, Kc c
      have hK_sub : K ⊆ E := fun x hx => by
        obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
        obtain ⟨_, hxc⟩ := Set.mem_iUnion.mp hc
        exact (hKc_sub c hxc).1
      have hK_comp : IsCompact K := V.isCompact_biUnion fun c _ => hKc_comp c
      have hEK_lt : μ (E \ K) < ofReal η := by
        have hsub : E \ K ⊆ ⋃ c ∈ V, ((E ∩ { x | s x = c }) \ Kc c) := fun x ⟨hxE, hxK⟩ => by
          have hmem : s x ∈ V := hs_fin.mem_toFinset.mpr ⟨x, rfl⟩
          exact Set.mem_iUnion.mpr ⟨s x, Set.mem_iUnion.mpr ⟨hmem, ⟨hxE, rfl⟩,
            fun h => hxK (Set.mem_iUnion.mpr ⟨s x, Set.mem_iUnion.mpr ⟨hmem, h⟩⟩)⟩⟩
        have hKm : K ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
          TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (by
            intro y hy; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK_comp.isClosed.isOpen_compl y hy
            exact ⟨r, hr, fun z hz => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; simpa [Real.dist_eq] using hz i)⟩))
        have hle := le_trans (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hKm)
          ((TINT_DEF_00022_lebesgueSigma n).biUnion_finset_mem V _ fun c _ =>
            (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (hfib_m c) (TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (by
              intro y hy; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hKc_comp c).isClosed.isOpen_compl y hy
              exact ⟨r, hr, fun z hz => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; simpa [Real.dist_eq] using hz i)⟩))))
          hsub).2.1
          (measure_biUnion_finset_le μ V _ fun c _ =>
            (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (hfib_m c) (TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (by
              intro y hy; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hKc_comp c).isClosed.isOpen_compl y hy
              exact ⟨r, hr, fun z hz => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; simpa [Real.dist_eq] using hz i)⟩))))
        have hsum_lt : ∑ c ∈ V, μ ((E ∩ { x | s x = c }) \ Kc c) < ofReal η := by
          have hfin_c : ∀ c ∈ V, μ ((E ∩ { x | s x = c }) \ Kc c) < posInf := fun c _ =>
            lt_trans (hKc_lt c) (by rw [ofReal_of_nonneg (by positivity)]; trivial)
          have hto_lt : ∀ c ∈ V, (μ ((E ∩ { x | s x = c }) \ Kc c)).toReal < η / (V.card : ℝ) := fun c _ => by
            obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_c c ‹_›)
            have hlt_c := hKc_lt c; rw [hreq, ofReal_of_nonneg (by positivity)] at hlt_c
            rw [hreq]; exact hlt_c
          have hsum_eq : ∑ c ∈ V, μ ((E ∩ { x | s x = c }) \ Kc c) =
              ofReal (∑ c ∈ V, (μ ((E ∩ { x | s x = c }) \ Kc c)).toReal) := by
            have haux : ∀ S : Finset ℝ, (∀ c ∈ S, μ ((E ∩ { x | s x = c }) \ Kc c) < posInf) →
                ∑ c ∈ S, μ ((E ∩ { x | s x = c }) \ Kc c) =
                  ofReal (∑ c ∈ S, (μ ((E ∩ { x | s x = c }) \ Kc c)).toReal) := fun S hS => by
              induction S using Finset.induction with
              | empty => rw [Finset.sum_empty, Finset.sum_empty, ofReal_of_nonneg le_rfl]; rfl
              | @insert c S hc ih =>
                rw [Finset.sum_insert hc, Finset.sum_insert hc,
                  ih (fun d hd => hS d (Finset.mem_insert_of_mem hd)),
                  ofReal_add_c8 (TINT_DEF_00015_NNExtReal.toReal_nonneg _)
                    (Finset.sum_nonneg fun _ _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _)]
                obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (hS c (Finset.mem_insert_self c S))
                rw [hreq, show (finite r hr0).toReal = r from rfl, ofReal_of_nonneg hr0]
            exact haux V hfin_c
          rw [hsum_eq, ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _),
            ofReal_of_nonneg (le_of_lt hη)]
          show ∑ c ∈ V, (μ ((E ∩ { x | s x = c }) \ Kc c)).toReal < η
          calc ∑ c ∈ V, (μ ((E ∩ { x | s x = c }) \ Kc c)).toReal
              < ∑ _c ∈ V, (η / (V.card : ℝ)) := Finset.sum_lt_sum_of_nonempty hV hto_lt
            _ = η := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hVpos]
        exact lt_of_le_of_lt hle hsum_lt
      have hcont : ContinuousOn s K := by
        intro x₀ hx₀
        obtain ⟨c₀, hc₀⟩ := Set.mem_iUnion.mp hx₀
        obtain ⟨hc₀V, hx₀c₀⟩ := Set.mem_iUnion.mp hc₀
        let F := ⋃ c ∈ V.erase c₀, Kc c
        have hF_cl : IsClosed F := isClosed_biUnion_finset fun c _ => (hKc_comp c).isClosed
        have hx₀_notF : x₀ ∉ F := by
          intro hmem
          obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hmem
          obtain ⟨hce, hxc⟩ := Set.mem_iUnion.mp hc
          have h1 : s x₀ = c₀ := (hKc_sub c₀ hx₀c₀).2
          have h2 : s x₀ = c := (hKc_sub c hxc).2
          exact (Finset.ne_of_mem_erase hce) (h2.symm.trans h1)
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hF_cl.isOpen_compl x₀ hx₀_notF
        rw [Metric.continuousWithinAt_iff]; intro δ hδ
        refine ⟨r, hr, fun y hyK hyd => ?_⟩
        obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hyK
        obtain ⟨hcV, hyc⟩ := Set.mem_iUnion.mp hc
        have hcc : c = c₀ := by
          by_contra hne
          exact hball hyd (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hne, hcV⟩, hyc⟩⟩)
        subst hcc
        rw [show s y = c from (hKc_sub c hyc).2, show s x₀ = c from (hKc_sub c hx₀c₀).2, dist_self]
        exact hδ
      exact ⟨K, hK_sub, hK_comp, hEK_lt, hcont⟩
    · have hEemp : E = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro _; exact hV ⟨s x, hs_fin.mem_toFinset.mpr ⟨x, rfl⟩⟩
      exact ⟨∅, by rw [hEemp], isCompact_empty, by rw [hEemp, Set.sdiff_empty, μ.empty, ofReal_of_nonneg (le_of_lt hη)]; exact hη,
        continuousOn_empty _⟩
  -- Paso 2: función medible real general vía aproximación simple diádica + Egorov
  let fp : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal := fun x => ofReal (max (f x) 0)
  let fn : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal := fun x => ofReal (max (-f x) 0)
  have hfp_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) fp :=
    nnMeasurable_congr (TINT_PRO_00030_algebra _ hf hf).2.2.2.2.1 fun x => by
      change extPosPart (.finite (f x)) = ofReal (max (f x) 0)
      rw [ofReal_of_nonneg (le_max_right _ _)]; rfl
  have hfn_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) fn :=
    nnMeasurable_congr (TINT_PRO_00030_algebra _ hf hf).2.2.2.2.2.1 fun x => by
      change extNegPart (.finite (f x)) = ofReal (max (-f x) 0)
      rw [ofReal_of_nonneg (le_max_right _ _)]; rfl
  let sp := TINT_THM_00028_dyadicApprox fp hfp_m
  let sn := TINT_THM_00028_dyadicApprox fn hfn_m
  let s : ℕ → (Fin n → ℝ) → ℝ := fun k x => (sp k).toFun x - (sn k).toFun x
  have hs_m : ∀ k, TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) (s k) := fun k =>
    realMeasurable_sub (sp k).measurable (sn k).measurable
  have hs_fin : ∀ k, (Set.range (s k)).Finite := fun k => by
    have hprod : ((Set.range (sp k).toFun) ×ˢ (Set.range (sn k).toFun)).Finite :=
      (sp k).finite_range.prod (sn k).finite_range
    exact (hprod.image fun p : ℝ × ℝ => p.1 - p.2).subset fun _ ⟨x, hx⟩ =>
      ⟨((sp k).toFun x, (sn k).toFun x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, hx⟩
  have hs_conv : ∀ x, Tendsto (fun k => s k x) atTop (nhds (f x)) := fun x => by
    have h1 := (TINT_THM_00028_simple_approximation fp hfp_m).2.2.2.2.1 x
      (max (f x) 0) (le_max_right _ _) (ofReal_of_nonneg (le_max_right _ _))
    have h2 := (TINT_THM_00028_simple_approximation fn hfn_m).2.2.2.2.1 x
      (max (-f x) 0) (le_max_right _ _) (ofReal_of_nonneg (le_max_right _ _))
    have heq : max (f x) 0 - max (-f x) 0 = f x := by
      by_cases hx : 0 ≤ f x
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    simpa [s, heq] using h1.sub h2
  have hex_Kk : ∀ k : ℕ, ∃ Kk : Set (Fin n → ℝ), Kk ⊆ E ∧ IsCompact Kk ∧
      μ (E \ Kk) < ofReal ((ε / 2) / (2 : ℝ) ^ (k + 1)) ∧ ContinuousOn (s k) Kk :=
    fun k => hsimple (s k) (hs_m k) (hs_fin k) ((ε / 2) / (2 : ℝ) ^ (k + 1)) (by positivity)
  choose Kk hKk_sub hKk_comp hKk_lt hKk_cont using hex_Kk
  -- Egorov sobre `(E, ℒ_E, λ_n|_E)` (equivalentemente sobre `s_k · 1_E → f · 1_E`)
  let μE : TINT_DEF_00020_Measure (TINT_DEF_00022_lebesgueSigma n) :=
    { toFun := fun S => μ (S ∩ E)
      empty := by simp [μ.empty]
      iUnion_disjoint := fun A hA hd => by
        rw [Set.iUnion_inter]
        exact μ.iUnion_disjoint (fun k => A k ∩ E)
          (fun k => (TINT_DEF_00022_lebesgueSigma n).inter_mem (hA k) hE)
          (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left) }
  have hE_fin_univ : μE Set.univ < posInf := by
    change μ (Set.univ ∩ E) < posInf; rwa [Set.univ_inter]
  obtain ⟨A, hAm, hAc_lt, hA_unif⟩ := (TINT_THM_00045_egorov μE hE_fin_univ hf hs_m
    (ae_of_all μE hs_conv)).1 (ε / 4) (by linarith)
  have hEA_lt : μ (E \ A) < ofReal (ε / 4) := by
    have heq : (Set.univ \ A) ∩ E = E \ A := by ext x; simp [and_comm]
    change μ ((Set.univ \ A) ∩ E) < ofReal (ε / 4) at hAc_lt
    rwa [heq] at hAc_lt
  obtain ⟨K₀, hK₀_sub, hK₀_comp, hK₀_lt⟩ := inner_regular_compact_finite
    ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hAm)
    (lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
      ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hAm) hE Set.inter_subset_left).2.1 hEfin)
    (by linarith : 0 < ε / 4)
  let K : Set (Fin n → ℝ) := K₀ ∩ ⋂ k : ℕ, Kk k
  have hK_sub : K ⊆ E := fun x ⟨hx0, _⟩ => (hK₀_sub hx0).1
  have hK_comp : IsCompact K := hK₀_comp.of_isClosed_subset
    (hK₀_comp.isClosed.inter (isClosed_iInter fun k => (hKk_comp k).isClosed)) Set.inter_subset_left
  have hK_m : K ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (by
      intro y hy; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK_comp.isClosed.isOpen_compl y hy
      exact ⟨r, hr, fun z hz => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; simpa [Real.dist_eq] using hz i)⟩))
  have hK₀m : K₀ ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (by
      intro y hy; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK₀_comp.isClosed.isOpen_compl y hy
      exact ⟨r, hr, fun z hz => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; simpa [Real.dist_eq] using hz i)⟩))
  have hKkm : ∀ k, Kk k ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun k =>
    TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (by
      intro y hy; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hKk_comp k).isClosed.isOpen_compl y hy
      exact ⟨r, hr, fun z hz => hball (by rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; simpa [Real.dist_eq] using hz i)⟩))
  have hEK₀_lt : μ (E \ K₀) < ofReal (ε / 2) := by
    have hsub : E \ K₀ ⊆ (E \ A) ∪ ((E ∩ A) \ K₀) := fun x ⟨hxE, hxK0⟩ => by
      by_cases hxA : x ∈ A
      · exact Or.inr ⟨⟨hxE, hxA⟩, hxK0⟩
      · exact Or.inl ⟨hxE, hxA⟩
    have hle := le_trans (TINT_PRO_00026_mono_and_sdiff μ
      ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hK₀m)
      ((TINT_DEF_00022_lebesgueSigma n).union_mem
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hAm)
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hAm) hK₀m))
      hsub).2.1
      (measure_union_le μ ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hAm)
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE hAm) hK₀m))
    obtain ⟨r1, hr1, hr1eq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hEA_lt (by rw [ofReal_of_nonneg (by linarith)]; trivial))
    obtain ⟨r2, hr2, hr2eq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hK₀_lt (by rw [ofReal_of_nonneg (by linarith)]; trivial))
    rw [hr1eq, ofReal_of_nonneg (by linarith)] at hEA_lt
    rw [hr2eq, ofReal_of_nonneg (by linarith)] at hK₀_lt
    refine lt_of_le_of_lt hle ?_
    rw [hr1eq, hr2eq, finite_add_finite, ofReal_of_nonneg (by linarith)]
    have hr1_lt : r1 < ε / 4 := hEA_lt
    have hr2_lt : r2 < ε / 4 := hK₀_lt
    show r1 + r2 < ε / 2; linarith
  have hEK_lt : μ (E \ K) < ofReal ε := by
    have hsub : E \ K ⊆ (E \ K₀) ∪ ⋃ k : ℕ, (E \ Kk k) := fun x ⟨hxE, hxK⟩ => by
      by_cases hx0 : x ∈ K₀
      · have hnot : ¬ ∀ k, x ∈ Kk k := fun hall => hxK ⟨hx0, Set.mem_iInter.mpr hall⟩
        push Not at hnot; obtain ⟨k, hk⟩ := hnot
        exact Or.inr (Set.mem_iUnion.mpr ⟨k, hxE, hk⟩)
      · exact Or.inl ⟨hxE, hx0⟩
    have hu := le_trans (TINT_PRO_00026_mono_and_sdiff μ
      ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hK_m)
      ((TINT_DEF_00022_lebesgueSigma n).union_mem
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hK₀m)
        ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun k => (TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE (hKkm k)))
      hsub).2.1
      (measure_union_le μ ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hK₀m)
        ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun k => (TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE (hKkm k)))
    have hser_lt : μ (⋃ k : ℕ, (E \ Kk k)) < ofReal (ε / 2) :=
      lt_of_le_of_lt (TINT_PRO_00026_countable_subadditivity μ (fun k => E \ Kk k)
        (fun k => (TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE (hKkm k)))
        (series_lt_of_terms_lt_geom (by linarith) hKk_lt)
    obtain ⟨r1, hr1, hr1eq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hEK₀_lt (by rw [ofReal_of_nonneg (by linarith)]; trivial))
    obtain ⟨r2, hr2, hr2eq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hser_lt (by rw [ofReal_of_nonneg (by linarith)]; trivial))
    rw [hr1eq, ofReal_of_nonneg (by linarith)] at hEK₀_lt
    rw [hr2eq, ofReal_of_nonneg (by linarith)] at hser_lt
    refine lt_of_le_of_lt hu ?_
    rw [hr1eq, hr2eq, finite_add_finite, ofReal_of_nonneg (le_of_lt hε)]
    have hr1_lt : r1 < ε / 2 := hEK₀_lt
    have hr2_lt : r2 < ε / 2 := hser_lt
    show r1 + r2 < ε; linarith
  have hf_cont : ContinuousOn f K := by
    intro x₀ hx₀
    rw [Metric.continuousWithinAt_iff]; intro η hη
    obtain ⟨N, hN⟩ := hA_unif (η / 3) (by linarith)
    have hcontN := (hKk_cont N).mono (show K ⊆ Kk N from fun x hx => Set.mem_iInter.mp hx.2 N)
    obtain ⟨δ, hδ, hδspec⟩ := Metric.continuousWithinAt_iff.mp (hcontN x₀ hx₀) (η / 3) (by linarith)
    refine ⟨δ, hδ, fun y hyK hyd => ?_⟩
    have h1 := hN N le_rfl y (hK₀_sub hyK.1).2
    have h2 := hδspec hyK hyd; rw [Real.dist_eq] at h2
    have h3 := hN N le_rfl x₀ (hK₀_sub hx₀.1).2
    rw [Real.dist_eq]
    calc |f y - f x₀| ≤ |f y - s N y| + |s N y - s N x₀| + |s N x₀ - f x₀| := by
            have ha1 : |f y - f x₀| ≤ |f y - s N y| + |s N y - f x₀| := by
              simpa [show (f y - s N y) + (s N y - f x₀) = f y - f x₀ by ring] using
                abs_add_le (f y - s N y) (s N y - f x₀)
            have ha2 : |s N y - f x₀| ≤ |s N y - s N x₀| + |s N x₀ - f x₀| := by
              simpa [show (s N y - s N x₀) + (s N x₀ - f x₀) = s N y - f x₀ by ring] using
                abs_add_le (s N y - s N x₀) (s N x₀ - f x₀)
            linarith
      _ = |s N y - f y| + |s N y - s N x₀| + |s N x₀ - f x₀| := by rw [abs_sub_comm (f y)]
      _ < η := by linarith
  exact ⟨K, hK_sub, hK_comp, hEK_lt, hf_cont⟩

/-- `TINT-THM-00046` (Parte 2): Extensión continua en `[a, b]` mediante interpolación afín
explícita sobre los huecos complementarios del compacto `K`, preservando cotas uniformes. -/
theorem TINT_THM_00046_lusin_extension_Icc {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set ℝ) (g : ℝ → ℝ),
      K ⊆ Set.Icc a b ∧ IsCompact K ∧
      TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b \ K) < ofReal ε ∧
      ContinuousOn g (Set.Icc a b) ∧
      (∀ x ∈ K, g x = f x) ∧
      (∀ M : ℝ, (∀ x ∈ Set.Icc a b, |f x| ≤ M) → ∀ x ∈ Set.Icc a b, |g x| ≤ M) := by
  classical
  -- Transportar a `ℝ¹` para aplicar `TINT_THM_00046_lusin_Rn`
  let E1 : Set (Fin 1 → ℝ) := TINT_DEF_00018_closedBox (fun _ => a) (fun _ => b)
  let f1 : (Fin 1 → ℝ) → ℝ := fun v => f (v 0)
  have hE1_m : E1 ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := closedBox_mem_lebesgue _ _
  have hE1_fin : TINT_DEF_00022_lebesgueMeasure 1 E1 < posInf := by
    rw [closedBox_measure_eq _ _ (fun _ => le_of_lt hab), Fin.prod_univ_one,
      ofReal_of_nonneg (by linarith)]; trivial
  have hf1_m : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma 1) f1 := fun c => by
    have hpre : { v : Fin 1 → ℝ | TINT_DEF_00015_ExtReal.finite c < .finite (f (v 0)) } =
        (fun v : Fin 1 → ℝ => v 0) ⁻¹' { x | TINT_DEF_00015_ExtReal.finite c < .finite (f x) } := rfl
    rw [hpre]
    have himg : TINT_DEF_00022_embed1D '' { x | TINT_DEF_00015_ExtReal.finite c < .finite (f x) } =
        (fun v : Fin 1 → ℝ => v 0) ⁻¹' { x | TINT_DEF_00015_ExtReal.finite c < .finite (f x) } := by
      ext v; simp only [Set.mem_image, Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hv; exact ⟨v 0, hv, by funext i; fin_cases i; rfl⟩
    rw [← himg]
    intro A
    have hA := hf c (TINT_DEF_00022_embed1D ⁻¹' A)
    dsimp only [TINT_DEF_00022_lebesgueOuter1D] at hA
    rw [TINT_DEF_00022_embed1D.image_preimage A,
      Set.image_inter TINT_DEF_00022_embed1D.injective, TINT_DEF_00022_embed1D.image_preimage A,
      Set.image_sdiff TINT_DEF_00022_embed1D.injective, TINT_DEF_00022_embed1D.image_preimage A] at hA
    exact hA
  obtain ⟨K1, hK1_sub, hK1_comp, hK1_lt, hK1_cont⟩ :=
    TINT_THM_00046_lusin_Rn hE1_m hE1_fin hf1_m hε
  let K : Set ℝ := (fun v : Fin 1 → ℝ => v 0) '' K1
  have hK_sub : K ⊆ Set.Icc a b := by rintro _ ⟨v, hv, rfl⟩; exact hK1_sub hv 0
  have hK_comp : IsCompact K := hK1_comp.image (continuous_apply 0)
  have hK_lt : TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b \ K) < ofReal ε := by
    have himg : TINT_DEF_00022_embed1D '' (Set.Icc a b \ K) = E1 \ K1 := by
      ext v; simp only [Set.mem_image, Set.mem_sdiff, E1, TINT_DEF_00018_closedBox, K]
      constructor
      · rintro ⟨y, ⟨hyI, hyK⟩, rfl⟩
        exact ⟨fun _ => hyI, fun hvK => hyK ⟨_, hvK, rfl⟩⟩
      · rintro ⟨hvE, hvK⟩
        refine ⟨v 0, ⟨hvE 0, ?_⟩, by funext i; fin_cases i; rfl⟩
        rintro ⟨w, hwK, hw0⟩
        have hwv : w = v := by funext i; fin_cases i; exact hw0
        exact hvK (hwv ▸ hwK)
    show TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (Set.Icc a b \ K)) < ofReal ε
    rwa [himg]
  have hf_contK : ContinuousOn f K := by
    have hemb_cont : ContinuousOn TINT_DEF_00022_embed1D K :=
      (continuous_pi fun _ => continuous_id).continuousOn
    have hcomp : ContinuousOn (f1 ∘ TINT_DEF_00022_embed1D) K :=
      hK1_cont.comp hemb_cont fun x ⟨v, hv, hvx⟩ => by
        have : TINT_DEF_00022_embed1D x = v := by funext i; fin_cases i; exact hvx.symm
        rwa [this]
    exact hcomp
  by_cases hKne : K.Nonempty
  · have hK_cl : IsClosed K := hK_comp.isClosed
    have hK_bdd : BddBelow K := ⟨a, fun x hx => (hK_sub hx).1⟩
    have hK_bddU : BddAbove K := ⟨b, fun x hx => (hK_sub hx).2⟩
    let α : ℝ := sInf K
    let β : ℝ := sSup K
    have hα_mem : α ∈ K := hK_cl.csInf_mem hKne hK_bdd
    have hβ_mem : β ∈ K := hK_cl.csSup_mem hKne hK_bddU
    let Lx : ℝ → Set ℝ := fun x => K ∩ Set.Icc a x
    let Rx : ℝ → Set ℝ := fun x => K ∩ Set.Icc x b
    let ux : ℝ → ℝ := fun x => sSup (Lx x)
    let vx : ℝ → ℝ := fun x => sInf (Rx x)
    let g : ℝ → ℝ := fun x =>
      if x ∈ K then f x
      else if x < α then f α
      else if β < x then f β
      else
        let u := ux x; let v := vx x
        f u + ((f v - f u) / (v - u)) * (x - u)
    have hgap : ∀ x ∈ Set.Icc a b, x ∉ K → α ≤ x → x ≤ β →
        ux x ∈ K ∧ vx x ∈ K ∧ ux x < x ∧ x < vx x ∧
        ∀ y ∈ Set.Ioo (ux x) (vx x), y ∉ K ∧ ux y = ux x ∧ vx y = vx x := by
      intro x hxI hxK hxα hxβ
      have hL_ne : (Lx x).Nonempty := ⟨α, hα_mem, (hK_sub hα_mem).1, hxα⟩
      have hR_ne : (Rx x).Nonempty := ⟨β, hβ_mem, hxβ, (hK_sub hβ_mem).2⟩
      have hL_cl : IsClosed (Lx x) := hK_cl.inter isClosed_Icc
      have hR_cl : IsClosed (Rx x) := hK_cl.inter isClosed_Icc
      have hL_b : BddAbove (Lx x) := ⟨x, fun _ h => h.2.2⟩
      have hR_b : BddBelow (Rx x) := ⟨x, fun _ h => h.2.1⟩
      have hu_mem : ux x ∈ Lx x := hL_cl.csSup_mem hL_ne hL_b
      have hv_mem : vx x ∈ Rx x := hR_cl.csInf_mem hR_ne hR_b
      have hu_lt : ux x < x := lt_of_le_of_ne hu_mem.2.2 fun heq => hxK (heq ▸ hu_mem.1)
      have hv_gt : x < vx x := lt_of_le_of_ne hv_mem.2.1 fun heq => hxK (heq.symm ▸ hv_mem.1)
      have hno : ∀ z ∈ Set.Ioo (ux x) (vx x), z ∉ K := fun z hz hzK => by
        rcases le_or_gt z x with hzx | hxz
        · have : z ≤ ux x := le_csSup hL_b ⟨hzK, le_trans (hK_sub hu_mem.1).1 (le_of_lt hz.1), hzx⟩
          linarith [hz.1]
        · have : vx x ≤ z := csInf_le hR_b ⟨hzK, le_of_lt hxz, le_trans (le_of_lt hz.2) (hK_sub hv_mem.1).2⟩
          linarith [hz.2]
      refine ⟨hu_mem.1, hv_mem.1, hu_lt, hv_gt, fun y hy => ⟨hno y hy, ?_, ?_⟩⟩
      · have hLy : Lx y = Lx x := by
          ext z; simp only [Lx, Set.mem_inter_iff, Set.mem_Icc]
          constructor
          · rintro ⟨hzK, hza, hzy⟩
            refine ⟨hzK, hza, ?_⟩
            by_contra hzx; push Not at hzx
            exact hno z ⟨lt_of_lt_of_le hu_lt (le_of_lt hzx), lt_of_le_of_lt hzy hy.2⟩ hzK
          · rintro ⟨hzK, hza, hzx⟩
            exact ⟨hzK, hza, le_trans (le_csSup hL_b ⟨hzK, hza, hzx⟩) (le_of_lt hy.1)⟩
        dsimp only [ux]; rw [hLy]
      · have hRy : Rx y = Rx x := by
          ext z; simp only [Rx, Set.mem_inter_iff, Set.mem_Icc]
          constructor
          · rintro ⟨hzK, hyz, hzb⟩
            refine ⟨hzK, ?_, hzb⟩
            by_contra hzx; push Not at hzx
            exact hno z ⟨lt_of_lt_of_le hy.1 hyz, lt_trans hzx hv_gt⟩ hzK
          · rintro ⟨hzK, hxz, hzb⟩
            exact ⟨hzK, le_trans (le_of_lt hy.2) (csInf_le hR_b ⟨hzK, hxz, hzb⟩), hzb⟩
        dsimp only [vx]; rw [hRy]
    have hg_K : ∀ x ∈ K, g x = f x := fun x hx => if_pos hx
    have hg_bd : ∀ M : ℝ, (∀ x ∈ Set.Icc a b, |f x| ≤ M) → ∀ x ∈ Set.Icc a b, |g x| ≤ M := by
      intro M hM x hx
      dsimp only [g]
      by_cases hxK : x ∈ K
      · rw [if_pos hxK]; exact hM x hx
      · rw [if_neg hxK]
        by_cases h1 : x < α
        · rw [if_pos h1]; exact hM α (hK_sub hα_mem)
        · rw [if_neg h1]
          by_cases h2 : β < x
          · rw [if_pos h2]; exact hM β (hK_sub hβ_mem)
          · rw [if_neg h2]
            obtain ⟨huK, hvK, hult, hvgt, _⟩ := hgap x hx hxK (not_lt.mp h1) (not_lt.mp h2)
            let t := (x - ux x) / (vx x - ux x)
            have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
            have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            have hconv : f (ux x) + (f (vx x) - f (ux x)) / (vx x - ux x) * (x - ux x) =
                (1 - t) * f (ux x) + t * f (vx x) := by dsimp only [t]; field_simp [show vx x - ux x ≠ 0 by linarith]; ring
            rw [hconv]
            calc |(1 - t) * f (ux x) + t * f (vx x)|
                ≤ |(1 - t) * f (ux x)| + |t * f (vx x)| := abs_add_le _ _
              _ = (1 - t) * |f (ux x)| + t * |f (vx x)| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
              _ ≤ (1 - t) * M + t * M := add_le_add
                  (mul_le_mul_of_nonneg_left (hM _ (hK_sub huK)) (by linarith))
                  (mul_le_mul_of_nonneg_left (hM _ (hK_sub hvK)) ht0)
              _ = M := by ring
    have hg_cont : ContinuousOn g (Set.Icc a b) := by
      intro x₀ hx₀
      by_cases hx₀K : x₀ ∈ K
      · -- Continuidad en `x₀ ∈ K` (derecha e izquierda simétricas)
        rw [Metric.continuousWithinAt_iff]; intro η hη
        obtain ⟨δ, hδ, hδspec⟩ := Metric.continuousWithinAt_iff.mp (hf_contK x₀ hx₀K) η hη
        have hright : ∃ δp > 0, ∀ x ∈ Set.Icc a b, x₀ ≤ x → x < x₀ + δp → |g x - g x₀| < η := by
          by_cases hβ : x₀ = β
          · refine ⟨1, zero_lt_one, fun x hx hle _ => ?_⟩
            by_cases heq : x = x₀
            · rw [heq, sub_self, abs_zero]; exact hη
            · have hgt : β < x := by linarith [lt_of_le_of_ne hle (Ne.symm heq)]
              have hxnotK : x ∉ K := fun hm => not_le.mpr hgt (le_csSup hK_bddU hm)
              rw [show g x = f β by dsimp only [g]; rw [if_neg hxnotK, if_neg (by linarith [csInf_le hK_bdd hβ_mem]), if_pos hgt],
                hg_K x₀ hx₀K, hβ, sub_self, abs_zero]; exact hη
          · have hltβ : x₀ < β := lt_of_le_of_ne (le_csSup hK_bddU hx₀K) hβ
            by_cases hgap_r : ∃ r₁ > 0, ∀ z ∈ Set.Ioo x₀ (x₀ + r₁), z ∉ K
            · obtain ⟨r₁, hr₁, hno⟩ := hgap_r
              let Rset := K ∩ Set.Icc (x₀ + r₁) b
              have hR_ne : Rset.Nonempty := ⟨β, hβ_mem, by
                by_contra hlt; push Not at hlt
                exact hno β ⟨hltβ, hlt⟩ hβ_mem, (hK_sub hβ_mem).2⟩
              have hR_cl : IsClosed Rset := hK_cl.inter isClosed_Icc
              have hR_b : BddBelow Rset := ⟨x₀ + r₁, fun _ h => h.2.1⟩
              let v := sInf Rset
              have hv_mem : v ∈ Rset := hR_cl.csInf_mem hR_ne hR_b
              have hv_gt : x₀ < v := by linarith [hv_mem.2.1]
              let δp := min (v - x₀) (η * (v - x₀) / (|f v - f x₀| + 1))
              have hδp : 0 < δp := lt_min (by linarith) (div_pos (by nlinarith) (by linarith [abs_nonneg (f v - f x₀)]))
              refine ⟨δp, hδp, fun x hx hle hlt => ?_⟩
              by_cases heq : x = x₀
              · rw [heq, sub_self, abs_zero]; exact hη
              · have hxgt : x₀ < x := lt_of_le_of_ne hle (Ne.symm heq)
                have hxv : x < v := by linarith [min_le_left (v - x₀) (η * (v - x₀) / (|f v - f x₀| + 1))]
                have hxnotK : x ∉ K := fun hm => by
                  by_cases h1 : x < x₀ + r₁
                  · exact hno x ⟨hxgt, h1⟩ hm
                  · have := csInf_le hR_b ⟨hm, not_lt.mp h1, hx.2⟩; linarith
                have hxα : α ≤ x := le_trans (csInf_le hK_bdd hx₀K) hle
                have hxβ : x ≤ β := le_trans (le_of_lt hxv) (csInf_le hR_b ⟨hβ_mem, by
                  by_contra hlt'; push Not at hlt'; exact hno β ⟨hltβ, hlt'⟩ hβ_mem, (hK_sub hβ_mem).2⟩)
                have hux : ux x = x₀ := by
                  apply le_antisymm
                  · refine csSup_le ⟨x₀, hx₀K, (hK_sub hx₀K).1, hle⟩ fun z ⟨hzK, _, hzx⟩ => ?_
                    by_contra hgt; push Not at hgt
                    by_cases h1 : z < x₀ + r₁
                    · exact hno z ⟨hgt, h1⟩ hzK
                    · have := csInf_le hR_b ⟨hzK, not_lt.mp h1, le_trans hzx hx.2⟩; linarith
                  · exact le_csSup ⟨x, fun _ h => h.2.2⟩ ⟨hx₀K, (hK_sub hx₀K).1, hle⟩
                have hvx : vx x = v := by
                  apply le_antisymm
                  · exact csInf_le ⟨x, fun _ h => h.2.1⟩ ⟨hv_mem.1, le_of_lt hxv, hv_mem.2.2⟩
                  · refine le_csInf ⟨v, hv_mem.1, le_of_lt hxv, hv_mem.2.2⟩ fun z ⟨hzK, hxz, hzb⟩ => ?_
                    by_cases h1 : z < x₀ + r₁
                    · exfalso; exact hno z ⟨lt_of_lt_of_le hxgt hxz, h1⟩ hzK
                    · exact csInf_le hR_b ⟨hzK, not_lt.mp h1, hzb⟩
                have hgx : g x = f x₀ + (f v - f x₀) / (v - x₀) * (x - x₀) := by
                  dsimp only [g]; rw [if_neg hxnotK, if_neg (not_lt.mpr hxα), if_neg (not_lt.mpr hxβ), hux, hvx]
                rw [hgx, hg_K x₀ hx₀K, add_sub_cancel_left, abs_mul, abs_div,
                  abs_of_pos (by linarith : 0 < v - x₀), abs_of_pos (by linarith : 0 < x - x₀)]
                have hbd : x - x₀ < η * (v - x₀) / (|f v - f x₀| + 1) := by
                  linarith [min_le_right (v - x₀) (η * (v - x₀) / (|f v - f x₀| + 1))]
                calc |f v - f x₀| / (v - x₀) * (x - x₀)
                    ≤ (|f v - f x₀| + 1) / (v - x₀) * (x - x₀) := by
                      apply mul_le_mul_of_nonneg_right _ (by linarith)
                      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
                  _ < (|f v - f x₀| + 1) / (v - x₀) * (η * (v - x₀) / (|f v - f x₀| + 1)) := by
                      exact mul_lt_mul_of_pos_left hbd (div_pos (by linarith [abs_nonneg (f v - f x₀)]) (by linarith))
                  _ = η := by field_simp [show v - x₀ ≠ 0 by linarith, show |f v - f x₀| + 1 ≠ 0 by linarith [abs_nonneg (f v - f x₀)]]
            · push Not at hgap_r
              obtain ⟨zp, hzp, hzpK⟩ := hgap_r δ hδ
              refine ⟨zp - x₀, by linarith [hzp.1], fun x hx hle hlt => ?_⟩
              by_cases hxK : x ∈ K
              · rw [hg_K x hxK, hg_K x₀ hx₀K]
                exact hδspec hxK (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hzp.2])
              · have hxα : α ≤ x := le_trans (csInf_le hK_bdd hx₀K) hle
                have hxβ : x ≤ β := le_trans (le_of_lt (by linarith : x < zp)) (le_csSup hK_bddU hzpK)
                obtain ⟨huK, hvK, hult, hvgt, _⟩ := hgap x hx hxK hxα hxβ
                have hu_ge : x₀ ≤ ux x := le_csSup ⟨x, fun _ h => h.2.2⟩ ⟨hx₀K, (hK_sub hx₀K).1, hle⟩
                have hv_le : vx x ≤ zp := csInf_le ⟨x, fun _ h => h.2.1⟩ ⟨hzpK, by linarith, (hK_sub hzpK).2⟩
                have hdu : |f (ux x) - f x₀| < η :=
                  hδspec huK (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hzp.2])
                have hdv : |f (vx x) - f x₀| < η :=
                  hδspec hvK (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hzp.2])
                let t := (x - ux x) / (vx x - ux x)
                have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
                have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                have hgx : g x - g x₀ = (1 - t) * (f (ux x) - f x₀) + t * (f (vx x) - f x₀) := by
                  rw [hg_K x₀ hx₀K]; dsimp only [g, t]; rw [if_neg hxK, if_neg (not_lt.mpr hxα), if_neg (not_lt.mpr hxβ)]
                  field_simp [show vx x - ux x ≠ 0 by linarith]; ring
                rw [hgx]
                calc |(1 - t) * (f (ux x) - f x₀) + t * (f (vx x) - f x₀)|
                    ≤ (1 - t) * |f (ux x) - f x₀| + t * |f (vx x) - f x₀| := by
                      have := abs_add_le ((1 - t) * (f (ux x) - f x₀)) (t * (f (vx x) - f x₀))
                      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - t by linarith), abs_of_nonneg ht0] at this
                      exact this
                  _ < (1 - t) * η + t * η := by
                      by_cases ht_z : t = 0
                      · rw [ht_z]; linarith
                      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hdu) (by linarith))
                          (mul_lt_mul_of_pos_left hdv (lt_of_le_of_ne ht0 (Ne.symm ht_z)))
                  _ = η := by ring
        have hleft : ∃ δm > 0, ∀ x ∈ Set.Icc a b, x ≤ x₀ → x₀ - δm < x → |g x - g x₀| < η := by
          by_cases hα : x₀ = α
          · refine ⟨1, zero_lt_one, fun x hx hle _ => ?_⟩
            by_cases heq : x = x₀
            · rw [heq, sub_self, abs_zero]; exact hη
            · have hlt : x < α := by linarith [lt_of_le_of_ne hle heq]
              have hxnotK : x ∉ K := fun hm => not_le.mpr hlt (csInf_le hK_bdd hm)
              rw [show g x = f α by dsimp only [g]; rw [if_neg hxnotK, if_pos hlt],
                hg_K x₀ hx₀K, hα, sub_self, abs_zero]; exact hη
          · have hgtα : α < x₀ := lt_of_le_of_ne (csInf_le hK_bdd hx₀K) (Ne.symm hα)
            by_cases hgap_l : ∃ r₁ > 0, ∀ z ∈ Set.Ioo (x₀ - r₁) x₀, z ∉ K
            · obtain ⟨r₁, hr₁, hno⟩ := hgap_l
              let Lset := K ∩ Set.Icc a (x₀ - r₁)
              have hL_ne : Lset.Nonempty := ⟨α, hα_mem, (hK_sub hα_mem).1, by
                by_contra hlt; push Not at hlt; exact hno α ⟨hlt, hgtα⟩ hα_mem⟩
              have hL_cl : IsClosed Lset := hK_cl.inter isClosed_Icc
              have hL_b : BddAbove Lset := ⟨x₀ - r₁, fun _ h => h.2.2⟩
              let u := sSup Lset
              have hu_mem : u ∈ Lset := hL_cl.csSup_mem hL_ne hL_b
              have hu_lt : u < x₀ := by linarith [hu_mem.2.2]
              let δm := min (x₀ - u) (η * (x₀ - u) / (|f x₀ - f u| + 1))
              have hδm : 0 < δm := lt_min (by linarith) (div_pos (by nlinarith) (by linarith [abs_nonneg (f x₀ - f u)]))
              refine ⟨δm, hδm, fun x hx hle hgt => ?_⟩
              by_cases heq : x = x₀
              · rw [heq, sub_self, abs_zero]; exact hη
              · have hxlt : x < x₀ := lt_of_le_of_ne hle heq
                have hux' : u < x := by linarith [min_le_left (x₀ - u) (η * (x₀ - u) / (|f x₀ - f u| + 1))]
                have hxnotK : x ∉ K := fun hm => by
                  by_cases h1 : x₀ - r₁ < x
                  · exact hno x ⟨h1, hxlt⟩ hm
                  · have := le_csSup hL_b ⟨hm, hx.1, not_lt.mp h1⟩; linarith
                have hxα : α ≤ x := le_trans (csInf_le hK_bdd hu_mem.1) (le_of_lt hux')
                have hxβ : x ≤ β := le_trans hle (le_csSup hK_bddU hx₀K)
                have hux : ux x = u := by
                  apply le_antisymm
                  · refine csSup_le ⟨u, hu_mem.1, (hK_sub hu_mem.1).1, le_of_lt hux'⟩ fun z ⟨hzK, hza, hzx⟩ => ?_
                    by_cases h1 : x₀ - r₁ < z
                    · exfalso; exact hno z ⟨h1, lt_of_le_of_lt hzx hxlt⟩ hzK
                    · exact le_csSup hL_b ⟨hzK, hza, not_lt.mp h1⟩
                  · exact le_csSup ⟨x, fun _ h => h.2.2⟩ ⟨hu_mem.1, (hK_sub hu_mem.1).1, le_of_lt hux'⟩
                have hvx : vx x = x₀ := by
                  apply le_antisymm
                  · exact csInf_le ⟨x, fun _ h => h.2.1⟩ ⟨hx₀K, hle, (hK_sub hx₀K).2⟩
                  · refine le_csInf ⟨x₀, hx₀K, hle, (hK_sub hx₀K).2⟩ fun z ⟨hzK, hxz, _⟩ => ?_
                    by_contra hlt'; push Not at hlt'
                    by_cases h1 : x₀ - r₁ < z
                    · exact hno z ⟨h1, hlt'⟩ hzK
                    · have := le_csSup hL_b ⟨hzK, (hK_sub hzK).1, not_lt.mp h1⟩; linarith
                have hgx : g x - g x₀ = -((f x₀ - f u) / (x₀ - u) * (x₀ - x)) := by
                  rw [hg_K x₀ hx₀K]; dsimp only [g]; rw [if_neg hxnotK, if_neg (not_lt.mpr hxα), if_neg (not_lt.mpr hxβ), hux, hvx]
                  field_simp [show x₀ - u ≠ 0 by linarith]; ring
                rw [hgx, abs_neg, abs_mul, abs_div, abs_of_pos (by linarith : 0 < x₀ - u), abs_of_pos (by linarith : 0 < x₀ - x)]
                have hbd : x₀ - x < η * (x₀ - u) / (|f x₀ - f u| + 1) := by
                  linarith [min_le_right (x₀ - u) (η * (x₀ - u) / (|f x₀ - f u| + 1))]
                calc |f x₀ - f u| / (x₀ - u) * (x₀ - x)
                    ≤ (|f x₀ - f u| + 1) / (x₀ - u) * (x₀ - x) := by
                      apply mul_le_mul_of_nonneg_right _ (by linarith)
                      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
                  _ < (|f x₀ - f u| + 1) / (x₀ - u) * (η * (x₀ - u) / (|f x₀ - f u| + 1)) :=
                      mul_lt_mul_of_pos_left hbd (div_pos (by linarith [abs_nonneg (f x₀ - f u)]) (by linarith))
                  _ = η := by field_simp [show x₀ - u ≠ 0 by linarith, show |f x₀ - f u| + 1 ≠ 0 by linarith [abs_nonneg (f x₀ - f u)]]
            · push Not at hgap_l
              obtain ⟨zm, hzm, hzmK⟩ := hgap_l δ hδ
              refine ⟨x₀ - zm, by linarith [hzm.2], fun x hx hle hgt => ?_⟩
              by_cases hxK : x ∈ K
              · rw [hg_K x hxK, hg_K x₀ hx₀K]
                exact hδspec hxK (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hzm.1])
              · have hxα : α ≤ x := le_trans (csInf_le hK_bdd hzmK) (by linarith)
                have hxβ : x ≤ β := le_trans hle (le_csSup hK_bddU hx₀K)
                obtain ⟨huK, hvK, hult, hvgt, _⟩ := hgap x hx hxK hxα hxβ
                have hu_ge : zm ≤ ux x := le_csSup ⟨x, fun _ h => h.2.2⟩ ⟨hzmK, (hK_sub hzmK).1, by linarith⟩
                have hv_le : vx x ≤ x₀ := csInf_le ⟨x, fun _ h => h.2.1⟩ ⟨hx₀K, hle, (hK_sub hx₀K).2⟩
                have hdu : |f (ux x) - f x₀| < η :=
                  hδspec huK (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hzm.1])
                have hdv : |f (vx x) - f x₀| < η :=
                  hδspec hvK (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hzm.1])
                let t := (x - ux x) / (vx x - ux x)
                have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
                have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                have hgx : g x - g x₀ = (1 - t) * (f (ux x) - f x₀) + t * (f (vx x) - f x₀) := by
                  rw [hg_K x₀ hx₀K]; dsimp only [g, t]; rw [if_neg hxK, if_neg (not_lt.mpr hxα), if_neg (not_lt.mpr hxβ)]
                  field_simp [show vx x - ux x ≠ 0 by linarith]; ring
                rw [hgx]
                calc |(1 - t) * (f (ux x) - f x₀) + t * (f (vx x) - f x₀)|
                    ≤ (1 - t) * |f (ux x) - f x₀| + t * |f (vx x) - f x₀| := by
                      have := abs_add_le ((1 - t) * (f (ux x) - f x₀)) (t * (f (vx x) - f x₀))
                      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - t by linarith), abs_of_nonneg ht0] at this
                      exact this
                  _ < (1 - t) * η + t * η := by
                      by_cases ht_z : t = 0
                      · rw [ht_z]; linarith
                      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hdu) (by linarith))
                          (mul_lt_mul_of_pos_left hdv (lt_of_le_of_ne ht0 (Ne.symm ht_z)))
                  _ = η := by ring
        obtain ⟨δp, hδp, hr⟩ := hright
        obtain ⟨δm, hδm, hl⟩ := hleft
        refine ⟨min δm δp, lt_min hδm hδp, fun x hx hd => ?_⟩
        rw [Real.dist_eq, abs_lt] at hd
        rw [Real.dist_eq]
        rcases le_or_gt x₀ x with hle | hlt
        · exact hr x hx hle (by linarith [min_le_right δm δp])
        · exact hl x hx (le_of_lt hlt) (by linarith [min_le_left δm δp])
      · -- Continuidad en `x₀ ∉ K`: constante o afín en un entorno abierto
        by_cases h1 : x₀ < α
        · rw [Metric.continuousWithinAt_iff]; intro η hη
          refine ⟨α - x₀, by linarith, fun x hx hd => ?_⟩
          rw [Real.dist_eq, abs_lt] at hd
          have hxl : x < α := by linarith
          have hxnotK : x ∉ K := fun hm => not_le.mpr hxl (csInf_le hK_bdd hm)
          rw [show g x = f α by dsimp only [g]; rw [if_neg hxnotK, if_pos hxl],
            show g x₀ = f α by dsimp only [g]; rw [if_neg hx₀K, if_pos h1], dist_self]; exact hη
        · by_cases h2 : β < x₀
          · rw [Metric.continuousWithinAt_iff]; intro η hη
            refine ⟨x₀ - β, by linarith, fun x hx hd => ?_⟩
            rw [Real.dist_eq, abs_lt] at hd
            have hxg : β < x := by linarith
            have hxnotK : x ∉ K := fun hm => not_le.mpr hxg (le_csSup hK_bddU hm)
            rw [show g x = f β by dsimp only [g]; rw [if_neg hxnotK, if_neg (by linarith [csInf_le hK_bdd hβ_mem]), if_pos hxg],
              show g x₀ = f β by dsimp only [g]; rw [if_neg hx₀K, if_neg h1, if_pos h2], dist_self]; exact hη
          · obtain ⟨_, _, hult, hvgt, hconst⟩ := hgap x₀ hx₀ hx₀K (not_lt.mp h1) (not_lt.mp h2)
            let m := (f (vx x₀) - f (ux x₀)) / (vx x₀ - ux x₀)
            let r := min (x₀ - ux x₀) (vx x₀ - x₀)
            have hr : 0 < r := lt_min (by linarith) (by linarith)
            have hlin_c : ContinuousAt (fun x => f (ux x₀) + m * (x - ux x₀)) x₀ := by fun_prop
            rw [Metric.continuousWithinAt_iff]; intro η hη
            obtain ⟨δ', hδ', hδ'spec⟩ := Metric.continuousAt_iff.mp hlin_c η hη
            refine ⟨min r δ', lt_min hr hδ', fun x hx hd => ?_⟩
            rw [Real.dist_eq, abs_lt] at hd
            have hx_ioo : x ∈ Set.Ioo (ux x₀) (vx x₀) :=
              ⟨by linarith [min_le_left r δ', min_le_left (x₀ - ux x₀) (vx x₀ - x₀)],
               by linarith [min_le_left r δ', min_le_right (x₀ - ux x₀) (vx x₀ - x₀)]⟩
            obtain ⟨hxnotK, hux, hvx⟩ := hconst x hx_ioo
            have hxα : α ≤ x := le_trans (csInf_le hK_bdd (hgap x₀ hx₀ hx₀K (not_lt.mp h1) (not_lt.mp h2)).1) (le_of_lt hx_ioo.1)
            have hxβ : x ≤ β := le_trans (le_of_lt hx_ioo.2) (le_csSup hK_bddU (hgap x₀ hx₀ hx₀K (not_lt.mp h1) (not_lt.mp h2)).2.1)
            have hgx : g x = f (ux x₀) + m * (x - ux x₀) := by
              dsimp only [g]; rw [if_neg hxnotK, if_neg (not_lt.mpr hxα), if_neg (not_lt.mpr hxβ), hux, hvx]
            have hgx0 : g x₀ = f (ux x₀) + m * (x₀ - ux x₀) := by
              dsimp only [g]; rw [if_neg hx₀K, if_neg h1, if_neg h2]
            rw [hgx, hgx0]
            exact hδ'spec (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_right r δ'], by linarith [min_le_right r δ']⟩)
    exact ⟨K, g, hK_sub, hK_comp, hK_lt, hg_cont, hg_K, hg_bd⟩
  · have hKemp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    exact ⟨∅, fun _ => 0, Set.empty_subset _, isCompact_empty, by rwa [← hKemp],
      continuousOn_const, fun _ h => False.elim h, fun M hM _ _ => by rw [abs_zero]; exact le_trans (abs_nonneg (f a)) (hM a ⟨le_rfl, le_of_lt hab⟩)⟩

end TratadoIntegracion.Chapter8.ConvergenceModesLusin
