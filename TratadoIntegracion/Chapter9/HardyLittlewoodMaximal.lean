import TratadoIntegracion.Chapter2.FTC
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter6.RiemannComparisonVolterra
import TratadoIntegracion.Chapter7.FubiniTonelli
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter9.VitaliCovering

/-!
# Capítulo 9, Sección 9.3 — Espacio `L¹_loc(ℝⁿ)` y la función maximal de Hardy–Littlewood

Certificación en nivel `lean-structural` de los seis resultados de §9.3 de `TINT-C09 v1.0.0`
(100 % libre de elección plena y de elección dependiente, sin importar el conjunto no medible del
Capítulo 5 ni atajos de la biblioteca estándar):

- `TINT-DEF-00040` (`choice-use: none`): Funciones localmente integrables, promedios integrales
  sobre bolas euclidianas y función maximal centrada, no centrada y truncada.
- `TINT-PRO-00044` (`choice-use: AC_omega`): Equivalencia `Mf ≤ M̃f ≤ 2^n Mf`, apertura de
  superniveles en `𝒯_n` y Borel-medibilidad (incluyendo `M_R f` vía Beppo Levi), sublinealidad,
  homogeneidad, invariancia `λ_n`-c.t.p. y cota `L^∞`.
- `TINT-THM-00050` (`choice-use: AC_omega`): Desigualdad maximal débil `(1, 1)` de
  Hardy–Littlewood–Wiener (1930, 1939) y finitud `λ_n`-c.t.p. (global en `ℒ¹` y truncada en
  `ℒ¹_loc`).
- `TINT-PRO-00045` (`choice-use: AC_omega`): Fórmula de capa (`layer-cake`) sobre cualquier
  espacio de medida `σ`-finito.
- `TINT-COR-00016` (`choice-use: AC_omega`): Acotación fuerte `(p, p)` de Hardy–Littlewood para
  `1 < p < ∞` con constante explícita `((2^p · 3^n · p) / (p - 1))^(1/p)`.
- `TINT-CEX-00024` (`choice-use: AC_omega`): Cola inferior `c / ‖x‖₂^n` e imposibilidad de la
  acotación fuerte `(1, 1)` para toda `f ∈ ℒ¹(ℝⁿ, λ_n)` no nula `λ_n`-c.t.p.
-/

namespace TratadoIntegracion.Chapter9.HardyLittlewoodMaximal

open Function
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.FTC
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter6.RiemannComparisonVolterra
open TratadoIntegracion.Chapter7.ProductMeasure
open TratadoIntegracion.Chapter7.FubiniTonelli
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter9.VitaliCovering

/-! ### Auxiliares locales (sin atajos ni dependencias prohibidas) -/

private lemma ofReal_mul_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal a * ofReal b = ofReal (a * b) := by
  rw [ofReal_of_nonneg ha, ofReal_of_nonneg hb, ofReal_of_nonneg (mul_nonneg ha hb)]
  rfl

private lemma ofReal_mono_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ofReal a ≤ ofReal b := by
  rw [ofReal_of_nonneg ha, ofReal_of_nonneg (le_trans ha hab)]
  exact hab

private lemma ofReal_zero_eq : ofReal 0 = 0 := by
  rw [ofReal_of_nonneg le_rfl]; rfl

private lemma ofReal_of_nonpos {r : ℝ} (hr : r ≤ 0) : ofReal r = 0 := by
  simp only [ofReal, max_eq_right hr]; rfl

private lemma ofReal_lt_ofReal_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ofReal a < ofReal b := by
  rw [ofReal_of_nonneg ha, ofReal_of_nonneg (le_trans ha (le_of_lt hab))]
  exact hab

private lemma nn_mul_mono_right {a b c : TINT_DEF_00015_NNExtReal} (h : b ≤ c) :
    a * b ≤ a * c :=
  mul_le_mul' le_rfl h

private lemma nn_mul_comm (a b : TINT_DEF_00015_NNExtReal) : a * b = b * a :=
  TINT_DEF_00015_NNExtReal.mul_comm' a b

private lemma nn_mul_assoc (a b c : TINT_DEF_00015_NNExtReal) : (a * b) * c = a * (b * c) :=
  TINT_DEF_00015_NNExtReal.mul_assoc' a b c

private lemma nn_add_le_add {a b c d : TINT_DEF_00015_NNExtReal} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  add_le_add' h1 h2

private lemma nn_mul_add_le (a b c : TINT_DEF_00015_NNExtReal) : a * (b + c) = a * b + a * c :=
  TINT_DEF_00015_NNExtReal.left_distrib' a b c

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

private lemma nnIntegral_zero_local {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    TINT_DEF_00026_nnIntegral μ (fun _ => 0) = 0 :=
  ((TINT_PRO_00032_zero_and_finite_ae μ (nnMeasurable_const M 0)).1).mpr
    ⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩

private lemma nnIntegral_nnIndicator {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator E) = μ E := by
  classical
  have hmeas_ind : TINT_DEF_00023_RealMeasurable M (fun x => if x ∈ E then (1 : ℝ) else 0) := by
    intro a
    by_cases h0 : a < 0
    · have : { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (if x ∈ E then (1 : ℝ) else 0) } = Set.univ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        by_cases hx : x ∈ E
        · simp only [if_pos hx]; show a < 1; exact lt_trans h0 zero_lt_one
        · simp only [if_neg hx]; exact h0
      rw [this]; exact M.univ_mem
    · by_cases h1 : a < 1
      · have : { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (if x ∈ E then (1 : ℝ) else 0) } = E := by
          ext x; simp only [Set.mem_setOf_eq]
          by_cases hx : x ∈ E
          · simp only [if_pos hx]; exact ⟨fun _ => hx, fun _ => h1⟩
          · simp only [if_neg hx]; exact ⟨fun h => (not_lt_of_ge (le_of_not_gt h0) h).elim, fun h => (hx h).elim⟩
        rw [this]; exact hE
      · have : { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (if x ∈ E then (1 : ℝ) else 0) } = ∅ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          by_cases hx : x ∈ E
          · simp only [if_pos hx]; exact not_lt_of_ge (le_of_not_gt h1)
          · simp only [if_neg hx]; exact not_lt_of_ge (by linarith [le_of_not_gt h0, le_of_not_gt h1] : (0 : ℝ) ≤ a)
        rw [this]; exact M.empty_mem
  let s : TINT_DEF_00024_SimpleNNFun M := {
    toFun := fun x => if x ∈ E then 1 else 0
    nonneg := fun x => by by_cases hx : x ∈ E <;> simp [hx]
    measurable := hmeas_ind
    finite_range := (({0, 1} : Set ℝ).toFinite).subset fun y ⟨x, hx⟩ => by
      subst hx; by_cases h : x ∈ E <;> simp [h]
  }
  have hs_eq : s.toNNFun = TINT_DEF_00024_nnIndicator E := funext fun x => by
    unfold TINT_DEF_00024_SimpleNNFun.toNNFun TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ E
    · simp only [s, if_pos hx]; rfl
    · simp only [s, if_neg hx]; rfl
  rw [← hs_eq, TINT_PRO_00032_consistent_simple μ s]
  unfold TINT_DEF_00025_simpleIntegral
  have hsub : s.canonicalValues ⊆ ({0, 1} : Finset ℝ) := fun c hc => by
    obtain ⟨x, rfl⟩ := s.finite_range.mem_toFinset.mp hc
    by_cases h : x ∈ E <;> simp [s, h]
  have hsum : ∑ c ∈ s.canonicalValues, ofReal c * μ (s.fiber c) =
      ∑ c ∈ ({0, 1} : Finset ℝ), ofReal c * μ (s.fiber c) := by
    refine Finset.sum_subset hsub fun c _ hcnot => ?_
    have hempty : s.fiber c = ∅ := by
      ext x; simp only [TINT_DEF_00024_SimpleNNFun.fiber, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx; exact hcnot (s.finite_range.mem_toFinset.mpr ⟨x, hx⟩)
    rw [hempty, μ.empty, mul_zero]
  rw [hsum, Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1)]
  rw [ofReal_of_nonneg le_rfl, ofReal_of_nonneg zero_le_one]
  have hfib1 : s.fiber 1 = E := by
    ext x; simp only [TINT_DEF_00024_SimpleNNFun.fiber, s, Set.mem_setOf_eq]
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hfib1]
  have hz : TINT_DEF_00015_NNExtReal.finite 0 le_rfl * μ (s.fiber 0) = 0 := zero_mul _
  rw [hz, zero_add]
  change (1 : TINT_DEF_00015_NNExtReal) * μ E = μ E
  exact one_mul _

private lemma nnIntegralOn_const_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets)
    {c : ℝ} (hc : 0 ≤ c) :
    TINT_DEF_00026_nnIntegralOn μ E (fun _ => ofReal c) = ofReal c * μ E := by
  unfold TINT_DEF_00026_nnIntegralOn
  rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator E) 0).2.2.1 c hc, nnIntegral_nnIndicator μ hE]

private lemma nnIntegralOn_mono_fun {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (E : Set X) {f g : X → TINT_DEF_00015_NNExtReal}
    (hfg : ∀ x ∈ E, f x ≤ g x) :
    TINT_DEF_00026_nnIntegralOn μ E f ≤ TINT_DEF_00026_nnIntegralOn μ E g := by
  refine (TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => ?_
  by_cases hx : x ∈ E
  · simp only [TINT_DEF_00024_nnIndicator, if_pos hx]
    rw [nn_mul_comm (f x) 1, nn_mul_comm (g x) 1]
    exact nn_mul_mono_right (hfg x hx)
  · simp [TINT_DEF_00024_nnIndicator, hx]

private lemma nnMeasurable_nnIndicator_of_mem {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00023_NNMeasurable M (TINT_DEF_00024_nnIndicator E) := by
  intro a
  by_cases h0 : a < 0
  · have : { x : X | TINT_DEF_00015_ExtReal.finite a < (TINT_DEF_00024_nnIndicator E x).toExtReal } = Set.univ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, TINT_DEF_00024_nnIndicator]
      by_cases hx : x ∈ E
      · rw [if_pos hx]; show a < 1; exact lt_trans h0 zero_lt_one
      · rw [if_neg hx]; exact h0
    rw [this]; exact M.univ_mem
  · by_cases h1 : a < 1
    · have : { x : X | TINT_DEF_00015_ExtReal.finite a < (TINT_DEF_00024_nnIndicator E x).toExtReal } = E := by
        ext x; simp only [Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator]
        by_cases hx : x ∈ E
        · rw [if_pos hx]; exact ⟨fun _ => hx, fun _ => h1⟩
        · rw [if_neg hx]; exact ⟨fun h => (not_lt_of_ge (le_of_not_gt h0) h).elim, fun h => (hx h).elim⟩
      rw [this]; exact hE
    · have : { x : X | TINT_DEF_00015_ExtReal.finite a < (TINT_DEF_00024_nnIndicator E x).toExtReal } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, TINT_DEF_00024_nnIndicator]
        by_cases hx : x ∈ E
        · rw [if_pos hx]; exact not_lt_of_ge (le_of_not_gt h1)
        · rw [if_neg hx]; exact not_lt_of_ge (by linarith [le_of_not_gt h0, le_of_not_gt h1] : (0 : ℝ) ≤ a)
      rw [this]; exact M.empty_mem

private lemma nnMeasurable_finset_sum {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {ι : Type*} (S : Finset ι) (f : ι → X → TINT_DEF_00015_NNExtReal)
    (hf : ∀ i ∈ S, TINT_DEF_00023_NNMeasurable M (f i)) :
    TINT_DEF_00023_NNMeasurable M (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact nnMeasurable_const M 0
  | @insert b T hb ihT =>
    have hEq : (fun x => ∑ i ∈ insert b T, f i x) = fun x => f b x + ∑ i ∈ T, f i x := by
      funext x; rw [Finset.sum_insert hb]
    rw [hEq]
    exact nnMeasurable_add (hf b (Finset.mem_insert_self b T))
      (ihT fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma nnIntegral_finset_sum {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {ι : Type*} (S : Finset ι)
    (f : ι → X → TINT_DEF_00015_NNExtReal)
    (hf : ∀ i ∈ S, TINT_DEF_00023_NNMeasurable M (f i)) :
    TINT_DEF_00026_nnIntegral μ (fun x => ∑ i ∈ S, f i x) =
      ∑ i ∈ S, TINT_DEF_00026_nnIntegral μ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact nnIntegral_zero_local μ
  | @insert a S ha ih =>
    have hsum_m := nnMeasurable_finset_sum S f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hEq : (fun x => ∑ i ∈ insert a S, f i x) = fun x => f a x + ∑ i ∈ S, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hEq, Finset.sum_insert ha,
        (TINT_COR_00007_add_and_linear μ (hf a (Finset.mem_insert_self a S)) hsum_m).1,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma nnIntegralOn_finset_biUnion_disjoint {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {ι : Type*} (S : Finset ι)
    (E : ι → Set X) (hE : ∀ i ∈ S, E i ∈ M.sets)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (E i) (E j))
    {f : X → TINT_DEF_00015_NNExtReal} (hf : TINT_DEF_00023_NNMeasurable M f) :
    ∑ i ∈ S, TINT_DEF_00026_nnIntegralOn μ (E i) f =
      TINT_DEF_00026_nnIntegralOn μ (⋃ i ∈ S, E i) f := by
  have hpoint : (fun x => ∑ i ∈ S, f x * TINT_DEF_00024_nnIndicator (E i) x) =
      fun x => f x * TINT_DEF_00024_nnIndicator (⋃ i ∈ S, E i) x := by
    funext x
    by_cases hx : ∃ i ∈ S, x ∈ E i
    · obtain ⟨i₀, hi₀S, hxi₀⟩ := hx
      have hxU : x ∈ ⋃ i ∈ S, E i := Set.mem_iUnion₂.mpr ⟨i₀, hi₀S, hxi₀⟩
      rw [Finset.sum_eq_single i₀]
      · simp [TINT_DEF_00024_nnIndicator, hxi₀, hxU]
      · intro j hjS hji₀
        have hxj : x ∉ E j := fun h => Set.disjoint_left.mp (hdisj j hjS i₀ hi₀S hji₀) h hxi₀
        simp [TINT_DEF_00024_nnIndicator, hxj]
      · intro h; exact (h hi₀S).elim
    · have hnotU : x ∉ ⋃ i ∈ S, E i := fun h =>
        let ⟨i, hiS, hxi⟩ := Set.mem_iUnion₂.mp h; hx ⟨i, hiS, hxi⟩
      have hzero : ∀ i ∈ S, f x * TINT_DEF_00024_nnIndicator (E i) x = 0 := fun i hi => by
        have : x ∉ E i := fun h => hx ⟨i, hi, h⟩
        simp [TINT_DEF_00024_nnIndicator, this]
      rw [Finset.sum_eq_zero hzero]
      simp [TINT_DEF_00024_nnIndicator, hnotU]
  unfold TINT_DEF_00026_nnIntegralOn
  rw [← hpoint]
  exact (nnIntegral_finset_sum μ S (fun i x => f x * TINT_DEF_00024_nnIndicator (E i) x)
    fun i hi => nnMeasurable_mul hf (nnMeasurable_nnIndicator_of_mem (hE i hi))).symm

private lemma closedBox_measure_eq_vol {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) :
    TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00018_closedBox a b) =
      ofReal (∏ i : Fin n, (b i - a i)) := by
  change TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox a b) = _
  exact (TINT_THM_00025_box_vol (n := n)).1 a b hab

private lemma closedBox_mem_leb {n : ℕ} (a b : Fin n → ℝ) :
    TINT_DEF_00018_closedBox a b ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
  TINT_THM_00025_borel_subset_lebesgue n
    (TINT_DEF_00019_closed_mem_borel ((TINT_THM_00023_open_basic n a b 0 1 ∅ ∅ ∅).2.2.2.2.2.2))

private lemma openBox_mem_leb {n : ℕ} (a b : Fin n → ℝ) :
    TINT_DEF_00018_openBox a b ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
  TINT_THM_00025_borel_subset_lebesgue n
    (TINT_DEF_00019_open_mem_borel ((TINT_THM_00023_open_basic n a b 0 1 ∅ ∅ ∅).2.2.2.2.2.1))

private lemma openBox_measure_eq_vol' {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
    TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00018_openBox a b) =
      ofReal (∏ i : Fin n, (b i - a i)) := by
  change TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox a b) = _
  exact (TINT_THM_00025_box_vol (n := n)).2.1 a b hab

/-- Regularidad interior por compactos para `E ∈ ℒ(ℝⁿ)` con `λ_n(E) < +∞` (sin importar el
conjunto no medible del Capítulo 5). -/
private lemma inner_regular_compact_finite_local {n : ℕ} {E : Set (Fin n → ℝ)}
    (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets)
    (hEfin : TINT_DEF_00022_lebesgueMeasure n E < posInf) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Fin n → ℝ), K ⊆ E ∧ IsCompact K ∧
      TINT_DEF_00022_lebesgueMeasure n (E \ K) < ofReal ε := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  let Bm : ℕ → Set (Fin n → ℝ) := fun m =>
    TINT_DEF_00018_closedBox (fun _ => -((m + 1 : ℕ) : ℝ)) (fun _ => ((m + 1 : ℕ) : ℝ))
  have hBm_m : ∀ m, Bm m ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun m => closedBox_mem_leb _ _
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
    let D := Bm m \ E'
    have hDm : D ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (hBm_m m) hE'm
    have hBm_fin : μ (Bm m) < posInf := by
      rw [closedBox_measure_eq_vol _ _ (fun _ => by linarith),
        ofReal_of_nonneg (Finset.prod_nonneg fun _ _ => by linarith)]; trivial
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
        | some R => exact openBox_mem_leb R.lower R.upper
    have hU_le : μ U < ofReal (mD + ε / 2) := by
      have hsub := TINT_PRO_00026_countable_subadditivity μ (fun k => TINT_DEF_00022_boxSet (Q k))
        fun k => by
          cases Q k with
          | none => exact (TINT_DEF_00022_lebesgueSigma n).empty_mem
          | some R => exact openBox_mem_leb R.lower R.upper
      have hser_le : TINT_DEF_00016_extSeries (fun k => μ (TINT_DEF_00022_boxSet (Q k))) ≤
          TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (Q k)) := by
        refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
        refine le_trans ?_ (le_nnSup ⟨K, rfl⟩)
        exact nn_finset_sum_le_sum _ fun k _ => by
          cases Q k with
          | none => show μ ∅ ≤ 0; rw [μ.empty]
          | some R =>
            show μ (TINT_DEF_00018_openBox R.lower R.upper) ≤
              TINT_DEF_00015_NNExtReal.finite R.vol (le_of_lt R.vol_pos)
            rw [openBox_measure_eq_vol' R.lower R.upper R.lt,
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
      by_contra hxE'
      exact hxU (hQcov ⟨hxB, hxE'⟩)
    have hKm : K ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (hBm_m m) hUm
    have hE'K_lt : μ (E' \ K) < ofReal (ε / 2) := by
      have hsub : E' \ K ⊆ U \ D := fun x ⟨hxE', hxK⟩ =>
        ⟨of_not_not fun hxU => hxK ⟨hxE'.2, hxU⟩, fun hxD => hxD.2 hxE'⟩
      have hDU : D ⊆ U := hQcov
      have hU_fin : μ U < posInf := lt_trans hU_le (by rw [ofReal_of_nonneg (by linarith)]; trivial)
      have hUD_fin : μ (U \ D) < posInf :=
        lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hUm hDm) hUm Set.sdiff_subset).2.1 hU_fin
      have hadd := (TINT_PRO_00026_mono_and_sdiff μ hDm hUm hDU).1
      obtain ⟨mU, _, hmUeq⟩ := (lt_posInf_iff_exists_finite _).mp hU_fin
      obtain ⟨mUD, _, hmUDeq⟩ := (lt_posInf_iff_exists_finite _).mp hUD_fin
      rw [hmUeq, hmDeq, hmUDeq] at hadd
      have heq_r : mU = mD + mUD := congrArg toReal hadd
      have hmU_lt : mU < mD + ε / 2 := by
        rw [hmUeq, ofReal_of_nonneg (by linarith)] at hU_le; exact hU_le
      have hUD_lt : μ (U \ D) < ofReal (ε / 2) := by
        rw [hmUDeq, ofReal_of_nonneg (by linarith)]
        show mUD < ε / 2; linarith
      exact lt_of_le_of_lt
        (TINT_PRO_00026_mono_and_sdiff μ
          ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE'm hKm)
          ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hUm hDm) hsub).2.1 hUD_lt
    refine ⟨K, Set.Subset.trans hK_sub Set.inter_subset_left, hK_comp, ?_⟩
    have hdecomp : E \ K ⊆ (E \ E') ∪ (E' \ K) := fun x ⟨hxE, hxK⟩ => by
      by_cases hxE' : x ∈ E'
      · exact Or.inr ⟨hxE', hxK⟩
      · exact Or.inl ⟨hxE, hxE'⟩
    have h1 := (TINT_PRO_00026_mono_and_sdiff μ
      ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hKm)
      ((TINT_DEF_00022_lebesgueSigma n).union_mem
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hE'm)
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE'm hKm)) hdecomp).2.1
    have h2 : μ ((E \ E') ∪ (E' \ K)) ≤ μ (E \ E') + μ (E' \ K) :=
      measure_union_le μ ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hE'm)
        ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE'm hKm)
    have h3 : μ (E \ E') + μ (E' \ K) < ofReal ε := by
      have hfin1 : μ (E \ E') < posInf := lt_trans hEE'_lt (by rw [ofReal_of_nonneg (by linarith)]; trivial)
      have hfin2 : μ (E' \ K) < posInf := lt_trans hE'K_lt (by rw [ofReal_of_nonneg (by linarith)]; trivial)
      obtain ⟨r₁, hr₁, hr₁eq⟩ := (lt_posInf_iff_exists_finite _).mp hfin1
      obtain ⟨r₂, hr₂, hr₂eq⟩ := (lt_posInf_iff_exists_finite _).mp hfin2
      rw [hr₁eq, ofReal_of_nonneg (by linarith)] at hEE'_lt
      rw [hr₂eq, ofReal_of_nonneg (by linarith)] at hE'K_lt
      rw [hr₁eq, hr₂eq, ofReal_of_nonneg (le_of_lt hε)]
      have hlt1 : r₁ < ε / 2 := hEE'_lt
      have hlt2 : r₂ < ε / 2 := hE'K_lt
      show r₁ + r₂ < ε; linarith
    exact lt_of_le_of_lt (le_trans h1 h2) h3

/-- Regularidad interior por compactos para todo abierto `U ⊆ ℝⁿ` (sin importar Vitali). -/
private lemma inner_regular_compact_open {n : ℕ} {U : Set (Fin n → ℝ)} (hU : TINT_DEF_00018_IsOpenN U)
    {c : ℝ} (hc : ofReal c < TINT_DEF_00022_lebesgueMeasure n U) :
    ∃ K : Set (Fin n → ℝ), K ⊆ U ∧ IsCompact K ∧ ofReal c < TINT_DEF_00022_lebesgueMeasure n K := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  let Bm : ℕ → Set (Fin n → ℝ) := fun m =>
    TINT_DEF_00018_closedBox (fun _ => -((m + 1 : ℕ) : ℝ)) (fun _ => ((m + 1 : ℕ) : ℝ))
  have hUm : U ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel hU)
  have hmono : Monotone (fun m => U ∩ Bm m) := fun m₁ m₂ hm x ⟨hxU, hxB⟩ =>
    ⟨hxU, fun i => ⟨by linarith [(hxB i).1, show ((m₁ + 1 : ℕ) : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ hm],
      by linarith [(hxB i).2, show ((m₁ + 1 : ℕ) : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ hm]⟩⟩
  have hUn : (⋃ m, U ∩ Bm m) = U := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
    by_cases hn0 : n = 0
    · exact ⟨0, hx, fun i => Fin.elim0 (hn0 ▸ i)⟩
    · let R := Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ (fun i : Fin n => |x i|)
      obtain ⟨m, hm⟩ := exists_nat_gt R
      exact ⟨m, hx, fun i => abs_le.mp (le_trans (Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i))
        (le_trans (le_of_lt hm) (by exact_mod_cast Nat.le_succ m)))⟩
  have hcont := TINT_PRO_00026_continuity_from_below μ (fun m => U ∩ Bm m)
    (fun m => (TINT_DEF_00022_lebesgueSigma n).inter_mem hUm (closedBox_mem_leb _ _)) hmono
  rw [hUn] at hcont; rw [hcont] at hc
  obtain ⟨_, ⟨m, rfl⟩, hmlt⟩ := exists_lt_of_lt_nnSup hc
  let E := U ∩ Bm m
  have hEm : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    (TINT_DEF_00022_lebesgueSigma n).inter_mem hUm (closedBox_mem_leb _ _)
  have hBm_fin : μ (Bm m) < posInf := by
    rw [closedBox_measure_eq_vol _ _ (fun _ => by linarith),
      ofReal_of_nonneg (Finset.prod_nonneg fun _ _ => by linarith)]; trivial
  have hEfin : μ E < posInf :=
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hEm (closedBox_mem_leb _ _) Set.inter_subset_right).2.1 hBm_fin
  obtain ⟨rE, hrE0, hrEeq⟩ := (lt_posInf_iff_exists_finite _).mp hEfin
  change ofReal c < μ E at hmlt
  rw [hrEeq] at hmlt
  have hcrE : max c 0 < rE := by
    by_cases hc0 : 0 ≤ c
    · rw [ofReal_of_nonneg hc0] at hmlt; rwa [max_eq_left hc0]
    · have hc_eq : ofReal c = 0 := by simp [ofReal, le_of_not_ge hc0]; rfl
      rw [hc_eq] at hmlt; rw [max_eq_right (le_of_not_ge hc0)]; exact hmlt
  obtain ⟨K, hKE, hKcomp, hEK_lt⟩ := inner_regular_compact_finite_local hEm hEfin
    (show 0 < (rE - max c 0) / 2 by linarith)
  have hKm : K ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (by
      have hUo : IsOpen Kᶜ := hKcomp.isClosed.isOpen_compl
      intro x hx
      rw [Metric.isOpen_iff] at hUo
      obtain ⟨δ, hδ, hδsub⟩ := hUo x hx
      exact ⟨δ, hδ, fun z hz => hδsub (by
        rw [Metric.mem_ball]
        exact (dist_pi_lt_iff hδ).mpr fun i => by rw [Real.dist_eq]; exact hz i)⟩))
  have hadd := (TINT_PRO_00026_mono_and_sdiff μ hKm hEm hKE).1
  have hKfin : μ K < posInf := lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hKm hEm hKE).2.1 hEfin
  obtain ⟨rK, hrK0, hrKeq⟩ := (lt_posInf_iff_exists_finite _).mp hKfin
  have hEKfin : μ (E \ K) < posInf := lt_trans hEK_lt (by rw [ofReal_of_nonneg (by linarith)]; trivial)
  obtain ⟨rD, hrD0, hrDeq⟩ := (lt_posInf_iff_exists_finite _).mp hEKfin
  rw [hrEeq, hrKeq, hrDeq] at hadd
  rw [hrDeq, ofReal_of_nonneg (by linarith)] at hEK_lt
  have hsum_eq : rE = rK + rD := congrArg toReal hadd
  refine ⟨K, Set.Subset.trans hKE Set.inter_subset_left, hKcomp, ?_⟩
  rw [hrKeq]
  by_cases hc0 : 0 ≤ c
  · rw [ofReal_of_nonneg hc0]; show c < rK
    linarith [le_max_left c 0, show rD < (rE - max c 0) / 2 from hEK_lt]
  · rw [show ofReal c = 0 by simp [ofReal, le_of_not_ge hc0]; rfl]; show 0 < rK
    linarith [le_max_right c 0, show rD < (rE - max c 0) / 2 from hEK_lt]

private lemma isOpenN_iff_isOpen {n : ℕ} (U : Set (Fin n → ℝ)) :
    TINT_DEF_00018_IsOpenN U ↔ IsOpen U := by
  constructor
  · intro hU
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨r, hr, hrU⟩ := hU x hx
    refine ⟨r, hr, fun y hy => hrU fun i => ?_⟩
    rw [Metric.mem_ball] at hy
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (dist_le_pi_dist y x i) hy
  · intro hU x hx
    rw [Metric.isOpen_iff] at hU
    obtain ⟨r, hr, hrU⟩ := hU x hx
    refine ⟨r, hr, fun y hy => hrU ?_⟩
    rw [Metric.mem_ball]
    exact (dist_pi_lt_iff hr).mpr fun i => by rw [Real.dist_eq]; exact hy i

private lemma isCompact_of_isCompactN_cover {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {ι : Type*} (U : ι → Set (Fin n → ℝ)) (hUo : ∀ i, TINT_DEF_00018_IsOpenN (U i))
    (hcov : K ⊆ ⋃ i, U i) :
    ∃ s : Finset ι, K ⊆ ⋃ i ∈ s, U i :=
  hK.elim_finite_subcover U (fun i => (isOpenN_iff_isOpen _).mp (hUo i)) hcov

private lemma lebesgue1D_Ioo_mem (a b : ℝ) : Set.Ioo a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
  borelR_subset_lebesgue1D (fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioo))

private lemma lebesgue1D_Ioi_mem (a : ℝ) : Set.Ioi a ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
  borelR_subset_lebesgue1D (fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioi))

private lemma lebesgue1D_singleton_mem (c : ℝ) : ({c} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
  have hc : ({c} : Set ℝ) = ({c} : Set ℝ)ᶜᶜ := by simp
  rw [hc]
  exact TINT_DEF_00022_lebesgueSigma1D.compl_mem
    (borelR_subset_lebesgue1D (fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_singleton.isOpen_compl)))

private lemma lebesgue1D_sigmaFinite :
    TINT_DEF_00020_IsSigmaFinite TINT_DEF_00022_lebesgueMeasure1D := by
  let W : ℕ → Set ℝ := fun k => Set.Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)
  refine ⟨W, fun k => (lebesgueMeasure1D_Icc (by linarith)).1, ?_, fun k => ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    exact ⟨k, abs_le.mp (le_trans (le_of_lt hk) (by exact_mod_cast Nat.le_succ k))⟩
  · rw [(lebesgueMeasure1D_Icc (by linarith)).2, ofReal_of_nonneg (by linarith)]; trivial

private lemma lebesgue1D_singleton_zero (c : ℝ) :
    TINT_DEF_00022_lebesgueMeasure1D {c} = 0 := by
  have h := (lebesgueMeasure1D_Icc (le_refl c)).2
  rw [Set.Icc_self, sub_self, ofReal_of_nonneg le_rfl] at h
  exact h

private lemma rpow_pos_of_pos_local {x : ℝ} (hx : 0 < x) (p : ℝ) :
    0 < TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow; rw [if_pos hx]; exact TINT_LEM_00011_exp_pos _

private lemma rpow_nonneg_local (x p : ℝ) : 0 ≤ TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow
  split_ifs
  · exact le_of_lt (TINT_LEM_00011_exp_pos _)
  · exact le_refl 0

private lemma exp_zero_eq_one_local : TINT_LEM_00011_exp 0 = 1 := by
  have h := TINT_LEM_00011_exp_add 0 0
  rw [add_zero] at h
  have hp0 := TINT_LEM_00011_exp_pos 0
  nlinarith

private lemma rpow_one_left_local (q : ℝ) : TINT_LEM_00011_rpow 1 q = 1 := by
  unfold TINT_LEM_00011_rpow
  rw [if_pos zero_lt_one, TINT_LEM_00011_ln_properties.2.2.1, mul_zero, exp_zero_eq_one_local]

private lemma rpow_one_right_local {x : ℝ} (hx : 0 < x) : TINT_LEM_00011_rpow x 1 = x := by
  unfold TINT_LEM_00011_rpow
  rw [if_pos hx, one_mul, TINT_LEM_00011_ln_properties.1 x hx]

private lemma lebesgue1D_open_mem {U : Set ℝ} (hU : IsOpen U) :
    U ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
  borelR_subset_lebesgue1D (fun _ hM => hM (Set.mem_setOf_eq.mpr hU))

private lemma nnIntegral_Ioo_rpow_deriv {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : 0 < p) :
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo a b)
      (fun t => ofReal (p * TINT_LEM_00011_rpow t (p - 1))) =
        ofReal (TINT_LEM_00011_rpow b p - TINT_LEM_00011_rpow a p) := by
  let g : ℝ → ℝ := fun t => p * TINT_LEM_00011_rpow t (p - 1)
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine ContinuousOn.mul continuousOn_const fun t ht => ?_
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    have hd := TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 t (p - 1) htp
    exact hd.continuousAt.continuousWithinAt
  have hg_nn : ∀ t ∈ Set.Icc a b, 0 ≤ g t := fun t ht =>
    mul_nonneg (le_of_lt hp) (rpow_nonneg_local t (p - 1))
  have hg_riem : g ∈ TINT_NOT_00002_RiemannSet hab :=
    (TINT_THM_00008_continuous_integrable hab hg_cont).1
  have hftc := TINT_THM_00010_ftc2 hg_riem
    (fun t ht => (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 t p (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 t p (lt_trans ha ht.1))
  have hcmp := TINT_THM_00032_riemann_subset_lebesgue hab hg_riem
  have hIcc_eq_Ioo :
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo a b) (fun t => ofReal (g t)) =
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun t => ofReal (g t)) := by
    have hsub : Set.Icc a b \ Set.Ioo a b ⊆ ({a} : Set ℝ) ∪ {b} := fun t ⟨⟨ht1, ht2⟩, hno⟩ => by
      rcases eq_or_lt_of_le ht1 with rfl | h1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht2 with rfl | h2
        · exact Or.inr rfl
        · exact (hno ⟨h1, h2⟩).elim
    have hnull : TINT_DEF_00022_lebesgueMeasure1D ({a} ∪ {b}) = 0 := by
      have hm := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
        (lebesgue1D_singleton_mem a)
        (TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_singleton_mem a) (lebesgue1D_singleton_mem b))
        Set.subset_union_left).1
      have hsd : (({a} : Set ℝ) ∪ {b}) \ {a} ⊆ {b} := fun t ⟨ht1, ht2⟩ =>
        ht1.resolve_left ht2
      have h0b : TINT_DEF_00022_lebesgueMeasure1D ((({a} : Set ℝ) ∪ {b}) \ {a}) = 0 :=
        le_antisymm (le_trans (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
          (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem
            (TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_singleton_mem a) (lebesgue1D_singleton_mem b))
            (lebesgue1D_singleton_mem a))
          (lebesgue1D_singleton_mem b) hsd).2.1 (by rw [lebesgue1D_singleton_zero])) (zero_le _)
      rw [hm, lebesgue1D_singleton_zero a, h0b, add_zero]
    refine (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 ⟨{a} ∪ {b},
      TINT_DEF_00022_lebesgueSigma1D.union_mem (lebesgue1D_singleton_mem a) (lebesgue1D_singleton_mem b),
      hnull, fun t ht => ?_⟩
    by_cases hI : t ∈ Set.Icc a b
    · have hO : t ∈ Set.Ioo a b := by
        by_contra hnO; exact ht (hsub ⟨hI, hnO⟩)
      simp [TINT_DEF_00024_nnIndicator, hI, hO]
    · have hnO : t ∉ Set.Ioo a b := fun h => hI (Set.Ioo_subset_Icc_self h)
      simp [TINT_DEF_00024_nnIndicator, hI, hnO]
  rw [hIcc_eq_Ioo]
  have hL1_eq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun t => ofReal (g t)) =
      ofReal (l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) g) := by
    let F : ℝ → TINT_DEF_00015_ExtReal := fun t =>
      TINT_DEF_00015_ExtReal.finite (g t * TINT_DEF_00024_indicator (Set.Icc a b) t)
    have hpos_eq : (fun t => extPosPart (F t)) =
        fun t => ofReal (g t) * TINT_DEF_00024_nnIndicator (Set.Icc a b) t := by
      funext t
      by_cases ht : t ∈ Set.Icc a b
      · simp only [F, extPosPart, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
          if_pos ht, mul_one, ofReal_of_nonneg (hg_nn t ht)]
      · simp only [F, extPosPart, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
          if_neg ht, mul_zero, ofReal_zero_eq]
    have hneg_eq : (fun t => extNegPart (F t)) = fun _ => 0 := by
      funext t
      by_cases ht : t ∈ Set.Icc a b
      · simp only [F, extNegPart, TINT_DEF_00024_indicator, if_pos ht, mul_one,
          ofReal_of_nonpos (by linarith [hg_nn t ht] : -g t ≤ 0)]
      · simp only [F, extNegPart, TINT_DEF_00024_indicator, if_neg ht, mul_zero, neg_zero, ofReal_zero_eq]
    have hfin : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun t => extPosPart (F t)) < posInf :=
      hcmp.2.1.2.1
    obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
    have hneg0 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun t => extNegPart (F t)) = 0 := by
      rw [hneg_eq]
      exact nnIntegral_zero_local TINT_DEF_00022_lebesgueMeasure1D
    unfold TINT_DEF_00026_nnIntegralOn
    rw [← hpos_eq, hIeq]
    have hl1 : l1IntegralOnR TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) g = I := by
      change (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun t => extPosPart (F t))).toReal -
        (TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun t => extNegPart (F t))).toReal = I
      rw [hIeq, hneg0]; simp [toReal]
    rw [hl1, ofReal_of_nonneg hI0]
  rw [hL1_eq, hcmp.2.2, hftc]; rfl

/-! ### `TINT-DEF-00040` — `ℒ¹_loc(ℝⁿ)`, promedios y función maximal -/

/-- `TINT-DEF-00040` (Parte 1): Espacio `ℒ¹_loc(ℝⁿ, λ_n)` de funciones localmente integrables. -/
def TINT_DEF_00040_InL1Loc {n : ℕ} (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) : Prop :=
  TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma n) f ∧
  ∀ N : ℕ, TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n)
    (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) (fun x => extAbs (f x)) < posInf

/-- `TINT-DEF-00040` (Parte 2): Promedio integral de `|f|` sobre la bola `B(x, r)`. -/
noncomputable def TINT_DEF_00040_ballAvgAbs {n : ℕ}
    (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) (x : Fin n → ℝ) (r : ℝ) :
    TINT_DEF_00015_NNExtReal :=
  if 0 < r then
    ofReal (1 / (TINT_PRO_00048_omegaN n * r ^ n)) *
      TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n)
        (TINT_DEF_00039_euclidBall x r) (fun y => extAbs (f y))
  else 0

/-- `TINT-DEF-00040` (Parte 2): Promedio integral con signo de `f` sobre la bola `B(x, r)`. -/
noncomputable def TINT_DEF_00040_ballAvg {n : ℕ}
    (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then
    (1 / (TINT_PRO_00048_omegaN n * r ^ n)) *
      TINT_DEF_00028_l1IntegralOn (TINT_DEF_00022_lebesgueMeasure n)
        (TINT_DEF_00039_euclidBall x r) f
  else 0

/-- `TINT-DEF-00040` (Parte 3): Función maximal centrada `Mf(x)` de Hardy–Littlewood. -/
noncomputable def TINT_DEF_00040_hlMaximal {n : ℕ}
    (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) (x : Fin n → ℝ) :
    TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnSup { v | ∃ r : ℝ, 0 < r ∧ v = TINT_DEF_00040_ballAvgAbs f x r }

/-- `TINT-DEF-00040` (Parte 3): Función maximal no centrada `M̃f(x)`. -/
noncomputable def TINT_DEF_00040_hlMaximalUncentered {n : ℕ}
    (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) (x : Fin n → ℝ) :
    TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnSup { v | ∃ (z : Fin n → ℝ) (r : ℝ),
    0 < r ∧ x ∈ TINT_DEF_00039_euclidBall z r ∧ v = TINT_DEF_00040_ballAvgAbs f z r }

/-- `TINT-DEF-00040` (Parte 3): Función maximal truncada `M_R f(x)` (`0 < r ≤ R`). -/
noncomputable def TINT_DEF_00040_hlMaximalTrunc {n : ℕ} (R : ℝ)
    (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) (x : Fin n → ℝ) :
    TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnSup { v | ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ v = TINT_DEF_00040_ballAvgAbs f x r }

private lemma inL1Loc_ball_int_finite {n : ℕ} {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00040_InL1Loc f) (x : Fin n → ℝ) (r : ℝ) :
    TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n)
      (TINT_DEF_00039_euclidBall x r) (fun y => extAbs (f y)) < posInf := by
  obtain ⟨N, hN⟩ := exists_nat_gt (TINT_DEF_00039_euclidNorm x + max r 0)
  have hsub : TINT_DEF_00039_euclidBall x r ⊆ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ) := fun y hy => by
    show TINT_DEF_00039_euclidNorm (fun i => y i - 0) < ((N + 1 : ℕ) : ℝ)
    have h1 : TINT_DEF_00039_euclidDist y x < r := hy
    have h2 : TINT_DEF_00039_euclidDist x 0 = TINT_DEF_00039_euclidNorm x := by
      unfold TINT_DEF_00039_euclidDist; congr 1; funext i; simp
    have h3 : TINT_DEF_00039_euclidDist y 0 ≤ TINT_DEF_00039_euclidDist y x + TINT_DEF_00039_euclidDist x 0 :=
      euclidDist_triangle y x 0
    have h4 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
    rw [h2] at h3
    calc TINT_DEF_00039_euclidNorm (fun i => y i - 0)
        = TINT_DEF_00039_euclidDist y 0 := rfl
      _ ≤ TINT_DEF_00039_euclidDist y x + TINT_DEF_00039_euclidNorm x := h3
      _ < r + TINT_DEF_00039_euclidNorm x := by linarith
      _ ≤ max r 0 + TINT_DEF_00039_euclidNorm x := by linarith [le_max_left r 0]
      _ < ((N + 1 : ℕ) : ℝ) := by linarith
  exact lt_of_le_of_lt
    ((TINT_PRO_00032_mono_homog_null (TINT_DEF_00022_lebesgueMeasure n) _ 0).2.1 _ _ hsub) (hf.2 N)

private lemma realRep_inL1Loc_ae {n : ℕ} {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00040_InL1Loc f) :
    TINT_DEF_00027_AlmostEverywhere (TINT_DEF_00022_lebesgueMeasure n)
      (fun y => extAbs (f y) = ofReal |TINT_PRO_00037_realRep f y|) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  let Zk : ℕ → Set (Fin n → ℝ) := fun k =>
    { y ∈ TINT_DEF_00039_euclidBall 0 ((k + 1 : ℕ) : ℝ) | extAbs (f y) = posInf }
  have hZk_null : ∀ k, μ (Zk k) = 0 := fun k => by
    have hfin := hf.2 k
    have hB_m : TINT_DEF_00039_euclidBall (0 : Fin n → ℝ) ((k + 1 : ℕ) : ℝ) ∈
        (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n
        (TINT_PRO_00043_euclidBall_open_and_borel 0 ((k + 1 : ℕ) : ℝ)).2.1
    have hmeas_g : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
        (fun y => extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((k + 1 : ℕ) : ℝ)) y) :=
      nnMeasurable_mul (nnMeasurable_extAbs hf.1) (nnMeasurable_nnIndicator_of_mem hB_m)
    obtain ⟨N, hNm, hN0, hNcov⟩ := (TINT_PRO_00032_zero_and_finite_ae μ hmeas_g).2 hfin
    have hsub : Zk k ⊆ N := fun y ⟨hyB, hyInf⟩ => by
      by_contra hnotN
      have hlt := hNcov y hnotN
      simp only [TINT_DEF_00024_nnIndicator, if_pos hyB, hyInf] at hlt
      exact (lt_irrefl posInf) (by simp at hlt)
    have hZm : Zk k ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_THM_00025_complete_and_sigmaFinite n).1 N hNm hN0 (Zk k) hsub
    exact le_antisymm (le_trans (TINT_PRO_00026_mono_and_sdiff μ hZm hNm hsub).2.1 (by rw [hN0])) (zero_le _)
  let Z : Set (Fin n → ℝ) := ⋃ k : ℕ, Zk k
  have hZm : Z ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
    have hInf_m : { y : Fin n → ℝ | extAbs (f y) = posInf } ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
      have heq : { y : Fin n → ℝ | extAbs (f y) = posInf } =
          ⋂ m : ℕ, { y : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite (m : ℝ) < (extAbs (f y)).toExtReal } := by
        ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter]
        cases extAbs (f y) with
        | posInf =>
          simp only [TINT_DEF_00015_NNExtReal.toExtReal, true_iff]
          intro m; trivial
        | finite r hr =>
          simp only [reduceCtorEq, false_iff, not_forall, not_lt]
          obtain ⟨m, hm⟩ := exists_nat_gt r
          exact ⟨m, le_of_lt hm⟩
      rw [heq]
      have hcompl : (⋂ m : ℕ, { y | TINT_DEF_00015_ExtReal.finite (m : ℝ) < (extAbs (f y)).toExtReal }) =
          (⋃ m : ℕ, { y | TINT_DEF_00015_ExtReal.finite (m : ℝ) < (extAbs (f y)).toExtReal }ᶜ)ᶜ := by
        ext y; simp
      rw [hcompl]
      exact (TINT_DEF_00022_lebesgueSigma n).compl_mem
        ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun m =>
          (TINT_DEF_00022_lebesgueSigma n).compl_mem (nnMeasurable_extAbs hf.1 m))
    exact (TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun k =>
      (TINT_DEF_00022_lebesgueSigma n).inter_mem
        (TINT_THM_00025_borel_subset_lebesgue n
          (TINT_PRO_00043_euclidBall_open_and_borel 0 ((k + 1 : ℕ) : ℝ)).2.1) hInf_m
  have hZ0 : μ Z = 0 := by
    have hsub := TINT_PRO_00026_countable_subadditivity μ Zk fun k => by
      have hfin := hf.2 k
      have hB_m : TINT_DEF_00039_euclidBall (0 : Fin n → ℝ) ((k + 1 : ℕ) : ℝ) ∈
          (TINT_DEF_00022_lebesgueSigma n).sets :=
        TINT_THM_00025_borel_subset_lebesgue n
          (TINT_PRO_00043_euclidBall_open_and_borel 0 ((k + 1 : ℕ) : ℝ)).2.1
      have hmeas_g : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
          (fun y => extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((k + 1 : ℕ) : ℝ)) y) :=
        nnMeasurable_mul (nnMeasurable_extAbs hf.1) (nnMeasurable_nnIndicator_of_mem hB_m)
      obtain ⟨N, hNm, hN0, hNcov⟩ := (TINT_PRO_00032_zero_and_finite_ae μ hmeas_g).2 hfin
      exact (TINT_THM_00025_complete_and_sigmaFinite n).1 N hNm hN0 (Zk k) fun y ⟨hyB, hyInf⟩ => by
        by_contra hnotN
        have hlt := hNcov y hnotN
        simp only [TINT_DEF_00024_nnIndicator, if_pos hyB, hyInf] at hlt
        exact (lt_irrefl posInf) (by simp at hlt)
    refine le_antisymm (le_trans hsub (nnSup_le ?_)) (zero_le _)
    rintro _ ⟨K, rfl⟩
    have hz : TINT_DEF_00016_partialSum (fun k => μ (Zk k)) K = 0 := by
      unfold TINT_DEF_00016_partialSum
      exact Finset.sum_eq_zero fun k _ => hZk_null k
    rw [hz]
  refine ⟨Z, hZm, hZ0, fun y hyZ => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (TINT_DEF_00039_euclidNorm y)
  have hyB : y ∈ TINT_DEF_00039_euclidBall 0 ((k + 1 : ℕ) : ℝ) := by
    show TINT_DEF_00039_euclidNorm (fun i => y i - 0) < ((k + 1 : ℕ) : ℝ)
    have hsub : (fun i => y i - 0) = y := by funext i; ring
    rw [hsub]
    exact lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
  have hneInf : extAbs (f y) ≠ posInf := fun hInf => hyZ (Set.mem_iUnion.mpr ⟨k, hyB, hInf⟩)
  cases hfy : f y with
  | posInf => exact (hneInf (by simp [extAbs, hfy])).elim
  | negInf => exact (hneInf (by simp [extAbs, hfy])).elim
  | finite r =>
    simp only [extAbs, TINT_PRO_00037_realRep, extToReal, hfy, ofReal_of_nonneg (abs_nonneg r)]

/-! ### `TINT-PRO-00044` — Propiedades básicas y Borel-medibilidad de `Mf` -/

/-- `TINT-PRO-00044` (Parte 1): Equivalencia `Mf(x) ≤ M̃f(x) ≤ 2^n Mf(x)`. -/
theorem TINT_PRO_00044_maximal_centered_uncentered_equiv {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) (x : Fin n → ℝ) :
    TINT_DEF_00040_hlMaximal f x ≤ TINT_DEF_00040_hlMaximalUncentered f x ∧
    TINT_DEF_00040_hlMaximalUncentered f x ≤
      ofReal ((2 : ℝ) ^ n) * TINT_DEF_00040_hlMaximal f x := by
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  have hωp : 0 < TINT_PRO_00048_omegaN n := hb.2.1.2.2
  constructor
  · refine nnSup_mono ?_
    rintro v ⟨r, hr, rfl⟩
    refine ⟨x, r, hr, ?_, rfl⟩
    show TINT_DEF_00039_euclidDist x x < r
    rw [euclidDist_self]; exact hr
  · refine nnSup_le ?_
    rintro v ⟨z, r, hr, hxz, rfl⟩
    have hsub : TINT_DEF_00039_euclidBall z r ⊆ TINT_DEF_00039_euclidBall x (2 * r) := fun y hy => by
      show TINT_DEF_00039_euclidDist y x < 2 * r
      have h1 : TINT_DEF_00039_euclidDist y z < r := hy
      have h2 : TINT_DEF_00039_euclidDist z x < r := by rw [euclidDist_comm]; exact hxz
      linarith [euclidDist_triangle y z x]
    have hcoef : ofReal (1 / (TINT_PRO_00048_omegaN n * r ^ n)) =
        ofReal ((2 : ℝ) ^ n) * ofReal (1 / (TINT_PRO_00048_omegaN n * (2 * r) ^ n)) := by
      rw [ofReal_mul_nn (by positivity) (by
        have := pow_pos hr n; positivity)]
      exact congrArg ofReal (by
        have hωn : TINT_PRO_00048_omegaN n ≠ 0 := ne_of_gt hωp
        have hrn : r ≠ 0 := ne_of_gt hr
        rw [mul_pow]; field_simp)
    have hle1 : TINT_DEF_00040_ballAvgAbs f z r ≤
        ofReal ((2 : ℝ) ^ n) * TINT_DEF_00040_ballAvgAbs f x (2 * r) := by
      unfold TINT_DEF_00040_ballAvgAbs
      rw [if_pos hr, if_pos (by linarith), hcoef, nn_mul_assoc]
      exact nn_mul_mono_right (nn_mul_mono_right
        ((TINT_PRO_00032_mono_homog_null (TINT_DEF_00022_lebesgueMeasure n) _ 0).2.1 _ _ hsub))
    have hle2 : TINT_DEF_00040_ballAvgAbs f x (2 * r) ≤ TINT_DEF_00040_hlMaximal f x :=
      le_nnSup ⟨2 * r, by linarith, rfl⟩
    exact le_trans hle1 (nn_mul_mono_right hle2)

/-- `TINT-PRO-00044` (Parte 2): Apertura de superniveles en `𝒯_n` y Borel-medibilidad de
`Mf`, `M̃f` y `M_R f` (incluyendo `sup_{0 < r ≤ R} = sup_{0 < r < R}` por Beppo Levi). -/
theorem TINT_PRO_00044_maximal_open_superlevel_and_borel {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00040_InL1Loc f) :
    (∀ α : ℝ, TINT_DEF_00018_IsOpenN { x | TINT_DEF_00015_ExtReal.finite α < (TINT_DEF_00040_hlMaximal f x).toExtReal }) ∧
    (∀ α : ℝ, TINT_DEF_00018_IsOpenN { x | TINT_DEF_00015_ExtReal.finite α < (TINT_DEF_00040_hlMaximalUncentered f x).toExtReal }) ∧
    (∀ R : ℝ, 0 < R → ∀ α : ℝ,
      TINT_DEF_00018_IsOpenN { x | TINT_DEF_00015_ExtReal.finite α < (TINT_DEF_00040_hlMaximalTrunc R f x).toExtReal }) ∧
    TINT_DEF_00023_NNMeasurable (TINT_DEF_00019_borelSigma n) (TINT_DEF_00040_hlMaximal f) ∧
    TINT_DEF_00023_NNMeasurable (TINT_DEF_00019_borelSigma n) (TINT_DEF_00040_hlMaximalUncentered f) ∧
    (∀ R : ℝ, 0 < R →
      TINT_DEF_00023_NNMeasurable (TINT_DEF_00019_borelSigma n) (TINT_DEF_00040_hlMaximalTrunc R f)) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  have hωp : 0 < TINT_PRO_00048_omegaN n := hb.2.1.2.2
  have heucl_to_openN : ∀ U : Set (Fin n → ℝ),
      (∀ x₀ ∈ U, ∃ ε : ℝ, 0 < ε ∧ TINT_DEF_00039_euclidBall x₀ ε ⊆ U) →
      TINT_DEF_00018_IsOpenN U := fun U h x₀ hx₀ => by
    obtain ⟨ε, hε, hsub⟩ := h x₀ hx₀
    have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    refine ⟨ε / Real.sqrt (n : ℝ), div_pos hε hsqn, fun y hy => hsub ?_⟩
    exact ((TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := n)).2.2.2.2.2 x₀ ε hε).1
      fun i => ⟨by linarith [(abs_lt.mp (hy i)).1], by linarith [(abs_lt.mp (hy i)).2]⟩
  have hfin_lt_toExt : ∀ (α : ℝ) (u : TINT_DEF_00015_NNExtReal), 0 ≤ α →
      (TINT_DEF_00015_ExtReal.finite α < u.toExtReal ↔ ofReal α < u) := fun α u hα => by
    cases u with
    | posInf =>
      simp only [TINT_DEF_00015_NNExtReal.toExtReal, ofReal_of_nonneg hα]
      exact ⟨fun _ => trivial, fun _ => trivial⟩
    | finite r hr =>
      rw [ofReal_of_nonneg hα]; rfl
  have hneg_univ : ∀ (α : ℝ) (g : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal), α < 0 →
      { x | TINT_DEF_00015_ExtReal.finite α < (g x).toExtReal } = Set.univ := fun α g hα => by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    cases g x with
    | posInf => trivial
    | finite r hr => show α < r; linarith
  have hball_open_step : ∀ (x₀ : Fin n → ℝ) (r α : ℝ), 0 < r → 0 ≤ α →
      ofReal α < TINT_DEF_00040_ballAvgAbs f x₀ r →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ x ∈ TINT_DEF_00039_euclidBall x₀ ε,
          ofReal α < TINT_DEF_00040_ballAvgAbs f x (r + ε) := by
    intro x₀ r α hr hα hlt
    have hIfin := inL1Loc_ball_int_finite hf x₀ r
    obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hIfin
    unfold TINT_DEF_00040_ballAvgAbs at hlt
    rw [if_pos hr, hIeq, ← ofReal_of_nonneg hI0, ofReal_mul_nn (by positivity) hI0] at hlt
    have hα_lt : α < (1 / (TINT_PRO_00048_omegaN n * r ^ n)) * I := by
      rw [ofReal_of_nonneg hα, ofReal_of_nonneg (mul_nonneg (by positivity) hI0)] at hlt
      exact hlt
    have hden : 0 < TINT_PRO_00048_omegaN n * r ^ n := mul_pos hωp (pow_pos hr n)
    have hαω_lt : α * (TINT_PRO_00048_omegaN n * r ^ n) < I := by
      have := (lt_div_iff₀ hden).mp (by rwa [one_div_mul_eq_div] at hα_lt); linarith
    have hcont : ContinuousAt (fun t : ℝ => α * (TINT_PRO_00048_omegaN n * t ^ n)) r := by fun_prop
    obtain ⟨δ, hδ, hδp⟩ := (Metric.continuousAt_iff.mp hcont) (I - α * (TINT_PRO_00048_omegaN n * r ^ n)) (by linarith)
    refine ⟨δ / 2, by linarith, fun ε hε hεle x hx => ?_⟩
    have hd := hδp (show dist (r + ε) r < δ by
      rw [Real.dist_eq]; simp [abs_of_pos hε]; linarith)
    rw [Real.dist_eq] at hd
    have hεlt : α * (TINT_PRO_00048_omegaN n * (r + ε) ^ n) < I := by linarith [(abs_lt.mp hd).2]
    have hsub : TINT_DEF_00039_euclidBall x₀ r ⊆ TINT_DEF_00039_euclidBall x (r + ε) := fun y hy => by
      show TINT_DEF_00039_euclidDist y x < r + ε
      have h1 : TINT_DEF_00039_euclidDist y x₀ < r := hy
      have h2 : TINT_DEF_00039_euclidDist x₀ x < ε := by rw [euclidDist_comm]; exact hx
      linarith [euclidDist_triangle y x₀ x]
    have hden' : 0 < TINT_PRO_00048_omegaN n * (r + ε) ^ n := mul_pos hωp (pow_pos (by linarith) n)
    have hgt : ofReal α < ofReal (1 / (TINT_PRO_00048_omegaN n * (r + ε) ^ n)) *
        TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x₀ r) (fun y => extAbs (f y)) := by
      rw [hIeq, ← ofReal_of_nonneg hI0, ofReal_mul_nn (by positivity) hI0]
      refine ofReal_lt_ofReal_nn hα ?_
      rw [one_div_mul_eq_div, lt_div_iff₀ hden']; linarith
    unfold TINT_DEF_00040_ballAvgAbs
    rw [if_pos (by linarith)]
    exact lt_of_lt_of_le hgt (nn_mul_mono_right ((TINT_PRO_00032_mono_homog_null μ _ 0).2.1 _ _ hsub))
  have hopen_M : ∀ α : ℝ,
      TINT_DEF_00018_IsOpenN { x | TINT_DEF_00015_ExtReal.finite α < (TINT_DEF_00040_hlMaximal f x).toExtReal } := by
    intro α
    by_cases hα : α < 0
    · rw [hneg_univ α _ hα]; exact (TINT_THM_00023_open_basic n 0 0 0 1 ∅ ∅ ∅).2.1
    · refine heucl_to_openN _ fun x₀ hx₀ => ?_
      have hx₀' := (hfin_lt_toExt α _ (le_of_not_gt hα)).mp hx₀
      obtain ⟨_, ⟨r, hr, rfl⟩, hlt⟩ := exists_lt_of_lt_nnSup hx₀'
      obtain ⟨ε₀, hε₀, hεsub⟩ := hball_open_step x₀ r α hr (le_of_not_gt hα) hlt
      exact ⟨ε₀, hε₀, fun x hx => (hfin_lt_toExt α _ (le_of_not_gt hα)).mpr
        (lt_of_lt_of_le (hεsub ε₀ hε₀ le_rfl x hx) (le_nnSup ⟨r + ε₀, by linarith, rfl⟩))⟩
  have hopen_Mu : ∀ α : ℝ,
      TINT_DEF_00018_IsOpenN { x | TINT_DEF_00015_ExtReal.finite α < (TINT_DEF_00040_hlMaximalUncentered f x).toExtReal } := by
    intro α
    by_cases hα : α < 0
    · rw [hneg_univ α _ hα]; exact (TINT_THM_00023_open_basic n 0 0 0 1 ∅ ∅ ∅).2.1
    · refine heucl_to_openN _ fun x₀ hx₀ => ?_
      have hx₀' := (hfin_lt_toExt α _ (le_of_not_gt hα)).mp hx₀
      obtain ⟨_, ⟨z, r, hr, hxz, rfl⟩, hlt⟩ := exists_lt_of_lt_nnSup hx₀'
      have hrem : 0 < r - TINT_DEF_00039_euclidDist x₀ z := sub_pos.mpr hxz
      refine ⟨r - TINT_DEF_00039_euclidDist x₀ z, hrem, fun x hx => ?_⟩
      have hxz' : x ∈ TINT_DEF_00039_euclidBall z r := by
        show TINT_DEF_00039_euclidDist x z < r
        linarith [euclidDist_triangle x x₀ z,
          show TINT_DEF_00039_euclidDist x x₀ < r - TINT_DEF_00039_euclidDist x₀ z from hx]
      exact (hfin_lt_toExt α _ (le_of_not_gt hα)).mpr
        (lt_of_lt_of_le hlt (le_nnSup ⟨z, r, hr, hxz', rfl⟩))
  have hopen_MR : ∀ R : ℝ, 0 < R → ∀ α : ℝ,
      TINT_DEF_00018_IsOpenN { x | TINT_DEF_00015_ExtReal.finite α < (TINT_DEF_00040_hlMaximalTrunc R f x).toExtReal } := by
    intro R hR α
    by_cases hα : α < 0
    · rw [hneg_univ α _ hα]; exact (TINT_THM_00023_open_basic n 0 0 0 1 ∅ ∅ ∅).2.1
    · have hα0 : 0 ≤ α := le_of_not_gt hα
      refine heucl_to_openN _ fun x₀ hx₀ => ?_
      have hx₀' := (hfin_lt_toExt α _ hα0).mp hx₀
      obtain ⟨_, ⟨r, hr, hrR, rfl⟩, hlt⟩ := exists_lt_of_lt_nnSup hx₀'
      have hstrict : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ofReal α < TINT_DEF_00040_ballAvgAbs f x₀ r₀ := by
        rcases lt_or_eq_of_le hrR with hltR | hr_eq
        · exact ⟨r, hr, hltR, hlt⟩
        · rw [hr_eq] at hlt
          let rk : ℕ → ℝ := fun k => R * (1 - 1 / ((k + 2 : ℕ) : ℝ))
          have hrk_pos : ∀ k, 0 < rk k := fun k => mul_pos hR (by
            have : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 2 by omega)
            have : 1 / ((k + 2 : ℕ) : ℝ) < 1 := (div_lt_one (by linarith)).mpr this
            linarith)
          have hrk_lt : ∀ k, rk k < R := fun k => by
            have : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
            nlinarith
          have hmono_k : ∀ k y,
              extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x₀ (rk k)) y ≤
              extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x₀ (rk (k + 1))) y := by
            intro k y
            have hle : rk k ≤ rk (k + 1) := by
              dsimp only [rk]
              have h1 : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) :=
                one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ (k + 2))
              nlinarith
            by_cases hy : y ∈ TINT_DEF_00039_euclidBall x₀ (rk k)
            · have hy' : y ∈ TINT_DEF_00039_euclidBall x₀ (rk (k + 1)) := lt_of_lt_of_le hy hle
              simp [TINT_DEF_00024_nnIndicator, hy, hy']
            · simp [TINT_DEF_00024_nnIndicator, hy]
          have hsup_eq : nnSeqSup (fun k y =>
              extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x₀ (rk k)) y) =
              fun y => extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x₀ R) y := by
            funext y
            by_cases hy : y ∈ TINT_DEF_00039_euclidBall x₀ R
            · have hrem : 0 < R - TINT_DEF_00039_euclidDist y x₀ := sub_pos.mpr hy
              obtain ⟨k₀, hk₀⟩ := exists_nat_gt (R / (R - TINT_DEF_00039_euclidDist y x₀))
              have hmem_k₀ : y ∈ TINT_DEF_00039_euclidBall x₀ (rk k₀) := by
                show TINT_DEF_00039_euclidDist y x₀ < R * (1 - 1 / ((k₀ + 2 : ℕ) : ℝ))
                have h1 : R / (R - TINT_DEF_00039_euclidDist y x₀) < ((k₀ + 2 : ℕ) : ℝ) :=
                  lt_trans hk₀ (by exact_mod_cast (show k₀ < k₀ + 2 by omega))
                have h2 : R / ((k₀ + 2 : ℕ) : ℝ) < R - TINT_DEF_00039_euclidDist y x₀ := by
                  have hp1 : (0 : ℝ) < ((k₀ + 2 : ℕ) : ℝ) := by positivity
                  exact (div_lt_iff₀ hp1).mpr (by have := (div_lt_iff₀ hrem).mp h1; linarith)
                have h3 : R * (1 - 1 / ((k₀ + 2 : ℕ) : ℝ)) = R - R / ((k₀ + 2 : ℕ) : ℝ) := by ring
                linarith
              refine le_antisymm (nnSup_le ?_) ?_
              · rintro _ ⟨k, rfl⟩
                by_cases hky : y ∈ TINT_DEF_00039_euclidBall x₀ (rk k)
                · simp [TINT_DEF_00024_nnIndicator, hky, hy]
                · simp [TINT_DEF_00024_nnIndicator, hky]
              · refine le_trans ?_ (le_nnSup ⟨k₀, rfl⟩)
                simp [TINT_DEF_00024_nnIndicator, hmem_k₀, hy]
            · refine le_antisymm (nnSup_le ?_) (by simp [TINT_DEF_00024_nnIndicator, hy])
              rintro _ ⟨k, rfl⟩
              have hky : y ∉ TINT_DEF_00039_euclidBall x₀ (rk k) := fun h => hy (lt_trans h (hrk_lt k))
              simp [TINT_DEF_00024_nnIndicator, hky]
          have hMCT := (TINT_THM_00029_monotone_convergence μ _
            (fun k => nnMeasurable_mul (nnMeasurable_extAbs hf.1)
              (nnMeasurable_nnIndicator_of_mem (hb.1 x₀ (rk k)).1)) hmono_k).2
          rw [hsup_eq] at hMCT
          have hIfin := inL1Loc_ball_int_finite hf x₀ R
          obtain ⟨IR, hIR0, hIReq⟩ := (lt_posInf_iff_exists_finite _).mp hIfin
          unfold TINT_DEF_00040_ballAvgAbs at hlt
          rw [if_pos hR, hIReq, ← ofReal_of_nonneg hIR0] at hlt
          rw [ofReal_mul_nn (by positivity) hIR0] at hlt
          have hdenR : 0 < TINT_PRO_00048_omegaN n * R ^ n := mul_pos hωp (pow_pos hR n)
          have hα_lt : α < IR / (TINT_PRO_00048_omegaN n * R ^ n) := by
            rw [ofReal_of_nonneg hα0, ofReal_of_nonneg (mul_nonneg (by positivity) hIR0)] at hlt
            have hlt' : α < (1 / (TINT_PRO_00048_omegaN n * R ^ n)) * IR := hlt
            rwa [one_div_mul_eq_div] at hlt'
          have hIR_gt : α * (TINT_PRO_00048_omegaN n * R ^ n) < IR := by
            have := (lt_div_iff₀ hdenR).mp hα_lt; linarith
          have hlt_sup : ofReal (α * (TINT_PRO_00048_omegaN n * R ^ n)) <
              TINT_PRO_00023_nnSup (Set.range fun k =>
                TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x₀ (rk k)) (fun y => extAbs (f y))) := by
            change _ < TINT_PRO_00023_nnSup (Set.range fun k =>
              TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y) * TINT_DEF_00024_nnIndicator _ y))
            rw [← hMCT]
            change _ < TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x₀ R) (fun y => extAbs (f y))
            rw [hIReq, ← ofReal_of_nonneg hIR0]
            exact ofReal_lt_ofReal_nn (mul_nonneg hα0 (le_of_lt hdenR)) hIR_gt
          obtain ⟨_, ⟨k, rfl⟩, hklt⟩ := exists_lt_of_lt_nnSup hlt_sup
          refine ⟨rk k, hrk_pos k, hrk_lt k, ?_⟩
          have hIk_fin := inL1Loc_ball_int_finite hf x₀ (rk k)
          obtain ⟨Ik, hIk0, hIkeq⟩ := (lt_posInf_iff_exists_finite _).mp hIk_fin
          dsimp only at hklt
          change ofReal (α * (TINT_PRO_00048_omegaN n * R ^ n)) <
            TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x₀ (rk k)) (fun y => extAbs (f y)) at hklt
          rw [hIkeq, ofReal_of_nonneg (mul_nonneg hα0 (le_of_lt hdenR))] at hklt
          have hdenk : 0 < TINT_PRO_00048_omegaN n * (rk k) ^ n := mul_pos hωp (pow_pos (hrk_pos k) n)
          have hden_le : TINT_PRO_00048_omegaN n * (rk k) ^ n ≤ TINT_PRO_00048_omegaN n * R ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt (hrk_pos k)) (le_of_lt (hrk_lt k)) n) (le_of_lt hωp)
          unfold TINT_DEF_00040_ballAvgAbs
          rw [if_pos (hrk_pos k), hIkeq, ← ofReal_of_nonneg hIk0, ofReal_mul_nn (by positivity) hIk0]
          refine ofReal_lt_ofReal_nn hα0 ?_
          rw [one_div_mul_eq_div, lt_div_iff₀ hdenk]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hden_le hα0) hklt
      obtain ⟨r₀, hr₀, hr₀R, hlt₀⟩ := hstrict
      obtain ⟨ε₀, hε₀, hεsub⟩ := hball_open_step x₀ r₀ α hr₀ hα0 hlt₀
      let ε := min ε₀ ((R - r₀) / 2)
      have hε : 0 < ε := lt_min hε₀ (by linarith)
      refine ⟨ε, hε, fun x hx => (hfin_lt_toExt α _ hα0).mpr ?_⟩
      exact lt_of_lt_of_le (hεsub ε hε (min_le_left _ _) x hx)
        (le_nnSup ⟨r₀ + ε, by linarith, by linarith [min_le_right ε₀ ((R - r₀) / 2)], rfl⟩)
  exact ⟨hopen_M, hopen_Mu, hopen_MR,
    fun α => TINT_DEF_00019_open_mem_borel (hopen_M α),
    fun α => TINT_DEF_00019_open_mem_borel (hopen_Mu α),
    fun R hR α => TINT_DEF_00019_open_mem_borel (hopen_MR R hR α)⟩

/-- `TINT-PRO-00044` (Parte 3): Homogeneidad, subaditividad e invariancia `λ_n`-c.t.p. -/
theorem TINT_PRO_00044_maximal_sublinear_homog_ae {n : ℕ} (hn : 1 ≤ n)
    {f g : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00040_InL1Loc f) (hg : TINT_DEF_00040_InL1Loc g) :
    (∀ (c : ℝ) (x : Fin n → ℝ),
      TINT_DEF_00040_hlMaximal (fun y => extSmul c (f y)) x =
        ofReal |c| * TINT_DEF_00040_hlMaximal f x) ∧
    (∀ x : Fin n → ℝ,
      TINT_DEF_00040_hlMaximal
        (fun y => TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep f y + TINT_PRO_00037_realRep g y)) x ≤
        TINT_DEF_00040_hlMaximal f x + TINT_DEF_00040_hlMaximal g x) ∧
    (∀ h : (Fin n → ℝ) → TINT_DEF_00015_ExtReal,
      TINT_DEF_00027_AlmostEverywhere (TINT_DEF_00022_lebesgueMeasure n) (fun y => f y = h y) →
      ∀ x : Fin n → ℝ, TINT_DEF_00040_hlMaximal f x = TINT_DEF_00040_hlMaximal h x) := by
  classical
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hωp : 0 < TINT_PRO_00048_omegaN n := (TINT_PRO_00048_ball_volume_and_doubling hn).2.1.2.2
  have hf_ae := realRep_inL1Loc_ae hf
  have hg_ae := realRep_inL1Loc_ae hg
  refine ⟨?_, ?_, ?_⟩
  · intro c x
    by_cases hc : c = 0
    · subst hc
      simp only [abs_zero, ofReal_of_nonneg le_rfl]
      change TINT_DEF_00040_hlMaximal (fun y => extSmul 0 (f y)) x = 0 * _
      rw [zero_mul]
      refine le_antisymm (nnSup_le ?_) (zero_le _)
      rintro _ ⟨r, hr, rfl⟩
      unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr]
      have hz : (fun y => extAbs (extSmul 0 (f y)) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y) =
          fun _ => 0 := funext fun y => by
        by_cases hy : y ∈ TINT_DEF_00039_euclidBall x r
        · cases f y <;> simp [extSmul, extAbs, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
            TINT_DEF_00024_nnIndicator, hy] <;> rfl
        · simp [TINT_DEF_00024_nnIndicator, hy]
      unfold TINT_DEF_00026_nnIntegralOn; rw [hz]
      rw [nnIntegral_zero_local μ, mul_zero]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      have havg_eq : ∀ r : ℝ, 0 < r →
          TINT_DEF_00040_ballAvgAbs (fun y => extSmul c (f y)) x r =
            ofReal |c| * TINT_DEF_00040_ballAvgAbs f x r := fun r hr => by
        unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr, if_pos hr]
        have hpt : (fun y => extAbs (extSmul c (f y)) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y) =
            fun y => ofReal |c| * (extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y) := by
          funext y
          have ha : extAbs (extSmul c (f y)) = ofReal |c| * extAbs (f y) := by
            cases hfy : f y with
            | finite t =>
              simp only [extSmul, extAbs, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
                ofReal_of_nonneg (abs_nonneg c), HMul.hMul, Mul.mul, TINT_DEF_00015_NNExtReal.mul]
              congr 1; exact abs_mul c t
            | posInf =>
              have hne : |c| ≠ 0 := ne_of_gt hc_pos
              by_cases hp : 0 < c
              · simp [extSmul, extAbs, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
                  hp, hne, HMul.hMul, Mul.mul, TINT_DEF_00015_NNExtReal.mul]
              · have hn' : c < 0 := lt_of_le_of_ne (le_of_not_gt hp) hc
                simp [extSmul, extAbs, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
                  hp, hn', hne, HMul.hMul, Mul.mul, TINT_DEF_00015_NNExtReal.mul]
            | negInf =>
              have hne : |c| ≠ 0 := ne_of_gt hc_pos
              by_cases hp : 0 < c
              · simp [extSmul, extAbs, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
                  hp, hne, HMul.hMul, Mul.mul, TINT_DEF_00015_NNExtReal.mul]
              · have hn' : c < 0 := lt_of_le_of_ne (le_of_not_gt hp) hc
                simp [extSmul, extAbs, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial,
                  hp, hn', hne, HMul.hMul, Mul.mul, TINT_DEF_00015_NNExtReal.mul]
          rw [ha, nn_mul_assoc]
        unfold TINT_DEF_00026_nnIntegralOn; rw [hpt]
        rw [(TINT_PRO_00032_mono_homog_null μ (fun y => extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall x r) y) 0).2.2.1 |c| (abs_nonneg c)]
        rw [← nn_mul_assoc, nn_mul_comm (ofReal (1 / _)) (ofReal |c|), nn_mul_assoc]
      refine le_antisymm (nnSup_le ?_) ?_
      · rintro _ ⟨r, hr, rfl⟩
        rw [havg_eq r hr]; exact nn_mul_mono_right (le_nnSup ⟨r, hr, rfl⟩)
      · have hle_inv : ofReal (1 / |c|) * TINT_DEF_00040_hlMaximal (fun y => extSmul c (f y)) x ≥
            TINT_DEF_00040_hlMaximal f x := by
          refine nnSup_le ?_
          rintro _ ⟨r, hr, rfl⟩
          have : TINT_DEF_00040_ballAvgAbs f x r =
              ofReal (1 / |c|) * TINT_DEF_00040_ballAvgAbs (fun y => extSmul c (f y)) x r := by
            rw [havg_eq r hr, ← nn_mul_assoc, ofReal_mul_nn (by positivity) (abs_nonneg c),
                one_div_mul_cancel (ne_of_gt hc_pos), ofReal_of_nonneg zero_le_one]
            exact (one_mul (TINT_DEF_00040_ballAvgAbs f x r)).symm
          rw [this]; exact nn_mul_mono_right (le_nnSup ⟨r, hr, rfl⟩)
        have := nn_mul_mono_right (a := ofReal |c|) hle_inv
        rw [← nn_mul_assoc, ofReal_mul_nn (abs_nonneg c) (by positivity),
            mul_one_div_cancel (ne_of_gt hc_pos), ofReal_of_nonneg zero_le_one] at this
        have h1 : (1 : TINT_DEF_00015_NNExtReal) * TINT_DEF_00040_hlMaximal (fun y => extSmul c (f y)) x =
            TINT_DEF_00040_hlMaximal (fun y => extSmul c (f y)) x := one_mul _
        exact le_trans this (le_of_eq h1)
  · intro x
    refine nnSup_le ?_
    rintro _ ⟨r, hr, rfl⟩
    let B := TINT_DEF_00039_euclidBall x r
    have hBm : B ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n (TINT_PRO_00043_euclidBall_open_and_borel x r).2.1
    have hrealRep_m : ∀ {u : (Fin n → ℝ) → TINT_DEF_00015_ExtReal},
        TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma n) u →
        TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
          (fun y => ofReal |TINT_PRO_00037_realRep u y| * TINT_DEF_00024_nnIndicator B y) := fun {u} hu => by
      refine nnMeasurable_mul (fun a => ?_) (nnMeasurable_nnIndicator_of_mem hBm)
      have hInf_m : { y : Fin n → ℝ | extAbs (u y) = posInf } ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
        have heqI : { y : Fin n → ℝ | extAbs (u y) = posInf } =
            (⋃ m : ℕ, { y | TINT_DEF_00015_ExtReal.finite (m : ℝ) < (extAbs (u y)).toExtReal }ᶜ)ᶜ := by
          ext y; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_not]
          cases extAbs (u y) with
          | posInf =>
            exact ⟨fun _ m => trivial, fun _ => rfl⟩
          | finite t _ =>
            simp only [reduceCtorEq, false_iff, not_forall, not_lt]
            obtain ⟨m, hm⟩ := exists_nat_gt t; exact ⟨m, le_of_lt hm⟩
        rw [heqI]
        exact (TINT_DEF_00022_lebesgueSigma n).compl_mem
          ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun m =>
            (TINT_DEF_00022_lebesgueSigma n).compl_mem (nnMeasurable_extAbs hu m))
      by_cases ha : a < 0
      · have hU : { y | TINT_DEF_00015_ExtReal.finite a < (ofReal |TINT_PRO_00037_realRep u y|).toExtReal } = Set.univ := by
          ext y; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, ofReal_of_nonneg (abs_nonneg _)]
          show a < |TINT_PRO_00037_realRep u y|; linarith [abs_nonneg (TINT_PRO_00037_realRep u y)]
        rw [hU]; exact (TINT_DEF_00022_lebesgueSigma n).univ_mem
      · have heq : { y | TINT_DEF_00015_ExtReal.finite a < (ofReal |TINT_PRO_00037_realRep u y|).toExtReal } =
            { y | TINT_DEF_00015_ExtReal.finite a < (extAbs (u y)).toExtReal } \
            { y | extAbs (u y) = posInf } := by
          ext y; simp only [Set.mem_setOf_eq, Set.mem_sdiff]
          cases huy : u y with
          | finite t =>
            simp only [TINT_PRO_00037_realRep, extToReal, extAbs, huy,
              ofReal_of_nonneg (abs_nonneg t), TINT_DEF_00015_NNExtReal.toExtReal,
              reduceCtorEq, not_false_eq_true, and_true]
          | posInf =>
            simp only [TINT_PRO_00037_realRep, extToReal, extAbs, huy, abs_zero, ofReal_zero_eq,
              TINT_DEF_00015_NNExtReal.toExtReal, not_true_eq_false, and_false, iff_false]
            exact not_lt_of_ge (le_of_not_gt ha)
          | negInf =>
            simp only [TINT_PRO_00037_realRep, extToReal, extAbs, huy, abs_zero, ofReal_zero_eq,
              TINT_DEF_00015_NNExtReal.toExtReal, not_true_eq_false, and_false, iff_false]
            exact not_lt_of_ge (le_of_not_gt ha)
        rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (nnMeasurable_extAbs hu a) hInf_m
    have hrf_m := hrealRep_m hf.1
    have hrg_m := hrealRep_m hg.1
    have htri : ∀ y,
        extAbs (TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep f y + TINT_PRO_00037_realRep g y)) *
          TINT_DEF_00024_nnIndicator B y ≤
        ofReal |TINT_PRO_00037_realRep f y| * TINT_DEF_00024_nnIndicator B y +
          ofReal |TINT_PRO_00037_realRep g y| * TINT_DEF_00024_nnIndicator B y := fun y => by
      by_cases hy : y ∈ B
      · simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one, extAbs,
          ofReal_of_nonneg (abs_nonneg _)]
        exact abs_add_le (TINT_PRO_00037_realRep f y) (TINT_PRO_00037_realRep g y)
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, add_zero, le_rfl]
    have hIf_eq : TINT_DEF_00026_nnIntegral μ
        (fun y => ofReal |TINT_PRO_00037_realRep f y| * TINT_DEF_00024_nnIndicator B y) =
        TINT_DEF_00026_nnIntegralOn μ B (fun y => extAbs (f y)) := by
      refine (TINT_PRO_00032_ae_invariance μ).2 ?_
      obtain ⟨N, hNm, hN0, hNcov⟩ := hf_ae
      exact ⟨N, hNm, hN0, fun y hy => by dsimp only; rw [hNcov y hy]⟩
    have hIg_eq : TINT_DEF_00026_nnIntegral μ
        (fun y => ofReal |TINT_PRO_00037_realRep g y| * TINT_DEF_00024_nnIndicator B y) =
        TINT_DEF_00026_nnIntegralOn μ B (fun y => extAbs (g y)) := by
      refine (TINT_PRO_00032_ae_invariance μ).2 ?_
      obtain ⟨N, hNm, hN0, hNcov⟩ := hg_ae
      exact ⟨N, hNm, hN0, fun y hy => by dsimp only; rw [hNcov y hy]⟩
    unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr]
    calc ofReal (1 / (TINT_PRO_00048_omegaN n * r ^ n)) *
            TINT_DEF_00026_nnIntegralOn μ B (fun y => extAbs (.finite (TINT_PRO_00037_realRep f y + TINT_PRO_00037_realRep g y)))
        ≤ ofReal (1 / (TINT_PRO_00048_omegaN n * r ^ n)) *
            TINT_DEF_00026_nnIntegral μ (fun y =>
              ofReal |TINT_PRO_00037_realRep f y| * TINT_DEF_00024_nnIndicator B y +
              ofReal |TINT_PRO_00037_realRep g y| * TINT_DEF_00024_nnIndicator B y) :=
          nn_mul_mono_right ((TINT_PRO_00032_mono_homog_null μ _ _).1 htri)
      _ = ofReal (1 / (TINT_PRO_00048_omegaN n * r ^ n)) *
            (TINT_DEF_00026_nnIntegralOn μ B (fun y => extAbs (f y)) +
             TINT_DEF_00026_nnIntegralOn μ B (fun y => extAbs (g y))) := by
          rw [(TINT_COR_00007_add_and_linear μ hrf_m hrg_m).1, hIf_eq, hIg_eq]
      _ = TINT_DEF_00040_ballAvgAbs f x r + TINT_DEF_00040_ballAvgAbs g x r := by
          rw [nn_mul_add_le]; unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr, if_pos hr]
      _ ≤ TINT_DEF_00040_hlMaximal f x + TINT_DEF_00040_hlMaximal g x :=
          nn_add_le_add (le_nnSup ⟨r, hr, rfl⟩) (le_nnSup ⟨r, hr, rfl⟩)
  · intro h hae x
    have heq_avg : ∀ r : ℝ, TINT_DEF_00040_ballAvgAbs f x r = TINT_DEF_00040_ballAvgAbs h x r := fun r => by
      unfold TINT_DEF_00040_ballAvgAbs
      split_ifs with hr
      · congr 1; unfold TINT_DEF_00026_nnIntegralOn
        refine (TINT_PRO_00032_ae_invariance μ).2 ?_
        obtain ⟨N, hNm, hN0, hNcov⟩ := hae
        refine ⟨N, hNm, hN0, fun y hy => by dsimp only; rw [hNcov y hy]⟩
      · rfl
    unfold TINT_DEF_00040_hlMaximal
    congr 1; ext v; simp only [Set.mem_setOf_eq, heq_avg]

/-- `TINT-PRO-00044` (Parte 4): Cota `L^∞`: si `f ∈ ℒ^∞(ℝⁿ, λ_n)`, entonces `Mf(x) ≤ ‖f‖_∞`
para todo `x` y `‖Mf‖_∞ ≤ ‖f‖_∞`. -/
theorem TINT_PRO_00044_maximal_LInf_bound {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00034_InLInf (TINT_DEF_00022_lebesgueMeasure n) f) :
    (∀ x : Fin n → ℝ,
      TINT_DEF_00040_hlMaximal f x ≤ TINT_DEF_00034_lpNorm (TINT_DEF_00022_lebesgueMeasure n) .infty f) ∧
    TINT_DEF_00034_essSup (TINT_DEF_00022_lebesgueMeasure n) (fun x => (TINT_DEF_00040_hlMaximal f x).toExtReal) ≤
      TINT_DEF_00034_lpNorm (TINT_DEF_00022_lebesgueMeasure n) .infty f := by
  classical
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  have hωp : 0 < TINT_PRO_00048_omegaN n := hb.2.1.2.2
  have hfin : TINT_DEF_00034_essSup μ f < posInf := hf.2
  have hae := TINT_PRO_00037_essSup_ae_bound μ hf.1 hfin
  obtain ⟨M, hM0, hMeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  have hpt : ∀ x : Fin n → ℝ, TINT_DEF_00040_hlMaximal f x ≤ TINT_DEF_00034_lpNorm μ .infty f := fun x => by
    refine nnSup_le ?_
    rintro _ ⟨r, hr, rfl⟩
    unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr]
    have hle_int : TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r) (fun y => extAbs (f y)) ≤
        ofReal M * μ (TINT_DEF_00039_euclidBall x r) := by
      rw [← nnIntegralOn_const_le μ (hb.1 x r).1 hM0]
      unfold TINT_DEF_00026_nnIntegralOn
      refine (TINT_PRO_00032_ae_invariance μ).1 ?_
      obtain ⟨N, hNm, hN0, hNcov⟩ := hae
      exact ⟨N, hNm, hN0, fun y hy => by
        have hyM := hNcov y hy
        rw [hMeq] at hyM
        by_cases hyB : y ∈ TINT_DEF_00039_euclidBall x r
        · simp [TINT_DEF_00024_nnIndicator, hyB, ofReal_of_nonneg hM0, hyM]
        · simp [TINT_DEF_00024_nnIndicator, hyB]⟩
    calc ofReal (1 / (TINT_PRO_00048_omegaN n * r ^ n)) *
            TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x r) (fun y => extAbs (f y))
        ≤ ofReal (1 / (TINT_PRO_00048_omegaN n * r ^ n)) *
            (ofReal M * μ (TINT_DEF_00039_euclidBall x r)) := nn_mul_mono_right hle_int
      _ = ofReal M := by
          rw [hb.2.2.1 x r hr,
              ofReal_mul_nn hM0 (mul_nonneg (le_of_lt hωp) (pow_nonneg (le_of_lt hr) n)),
              ofReal_mul_nn (by positivity) (mul_nonneg hM0 (mul_nonneg (le_of_lt hωp) (pow_nonneg (le_of_lt hr) n)))]
          congr 1
          have hωn : TINT_PRO_00048_omegaN n ≠ 0 := ne_of_gt hωp
          have hrn : r ≠ 0 := ne_of_gt hr
          field_simp
      _ = TINT_DEF_00034_lpNorm μ .infty f := by
          change ofReal M = TINT_DEF_00034_essSup μ f
          rw [hMeq, ofReal_of_nonneg hM0]
  refine ⟨hpt, ?_⟩
  have hloc : TINT_DEF_00040_InL1Loc f := ⟨hf.1, fun N => by
    have hle_int : TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) (fun y => extAbs (f y)) ≤
        ofReal M * μ (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) := by
      rw [← nnIntegralOn_const_le μ (hb.1 0 _).1 hM0]
      unfold TINT_DEF_00026_nnIntegralOn
      refine (TINT_PRO_00032_ae_invariance μ).1 ?_
      obtain ⟨N₀, hNm, hN0, hNcov⟩ := hae
      exact ⟨N₀, hNm, hN0, fun y hy => by
        have hyM := hNcov y hy; rw [hMeq] at hyM
        by_cases hyB : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hyB, mul_one, ofReal_of_nonneg hM0, hyM]
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hyB, mul_zero, le_rfl]⟩
    rw [hb.2.2.1 0 ((N + 1 : ℕ) : ℝ) (by positivity),
        ofReal_mul_nn hM0 (mul_nonneg (le_of_lt hωp) (pow_nonneg (by positivity) n))] at hle_int
    exact lt_of_le_of_lt hle_int (by rw [ofReal_of_nonneg (by positivity)]; trivial)⟩
  have hM_m : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma n)
      (fun x => (TINT_DEF_00040_hlMaximal f x).toExtReal) := fun a =>
    TINT_THM_00025_borel_subset_lebesgue n
      ((TINT_PRO_00044_maximal_open_superlevel_and_borel hn hloc).2.2.2.1 a)
  change TINT_DEF_00034_essSup μ (fun x => (TINT_DEF_00040_hlMaximal f x).toExtReal) ≤ TINT_DEF_00034_essSup μ f
  rw [hMeq]
  exact TINT_PRO_00037_essSup_le_of_ae_bound μ hM_m hM0
    ⟨∅, (TINT_DEF_00022_lebesgueSigma n).empty_mem, μ.empty, fun x _ => by
      have hx := hpt x
      change TINT_DEF_00040_hlMaximal f x ≤ TINT_DEF_00034_essSup μ f at hx
      rw [hMeq] at hx
      have heq_abs : extAbs (TINT_DEF_00040_hlMaximal f x).toExtReal = TINT_DEF_00040_hlMaximal f x := by
        cases TINT_DEF_00040_hlMaximal f x with
        | posInf => rfl
        | finite r hr =>
          simp only [TINT_DEF_00015_NNExtReal.toExtReal, extAbs, abs_of_nonneg hr]
      dsimp only; rw [heq_abs]; exact hx⟩

/-! ### `TINT-THM-00050` — Desigualdad maximal débil `(1, 1)` de Hardy–Littlewood–Wiener -/

/-- `TINT-THM-00050` (Parte 1): Desigualdad maximal débil `(1, 1)`:
`λ_n({x : Mf(x) > α}) ≤ (3^n / α) ∫ |f| dλ_n`. -/
theorem TINT_THM_00050_weak_1_1_maximal {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00034_InLp (TINT_DEF_00022_lebesgueMeasure n) (.fin 1 le_rfl) f)
    {α : ℝ} (hα : 0 < α) :
    TINT_DEF_00022_lebesgueMeasure n { x | ofReal α < TINT_DEF_00040_hlMaximal f x } ≤
      ofReal ((3 : ℝ) ^ n / α) *
        TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) (fun y => extAbs (f y)) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  have hωp : 0 < TINT_PRO_00048_omegaN n := hb.2.1.2.2
  have hIfin : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) < posInf := by
    have hnorm : TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) f < posInf := hf.2
    unfold TINT_DEF_00034_lpNorm at hnorm
    simpa [nnPow_one_right, one_div_one] using hnorm
  have hloc : TINT_DEF_00040_InL1Loc f := ⟨hf.1, fun N =>
    lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => by
      by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)
      · simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one, le_rfl]
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, zero_le]) hIfin⟩
  let Eα : Set (Fin n → ℝ) := { x | ofReal α < TINT_DEF_00040_hlMaximal f x }
  have hEα_open : TINT_DEF_00018_IsOpenN Eα := by
    have heq : Eα = { x | TINT_DEF_00015_ExtReal.finite α < (TINT_DEF_00040_hlMaximal f x).toExtReal } := by
      ext x; simp only [Eα, Set.mem_setOf_eq]
      cases TINT_DEF_00040_hlMaximal f x with
      | posInf =>
        simp only [TINT_DEF_00015_NNExtReal.toExtReal, ofReal_of_nonneg (le_of_lt hα)]
        exact ⟨fun _ => trivial, fun _ => trivial⟩
      | finite r _ => rw [ofReal_of_nonneg (le_of_lt hα)]; rfl
    rw [heq]; exact (TINT_PRO_00044_maximal_open_superlevel_and_borel hn hloc).1 α
  obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hIfin
  let rhs : ℝ := ((3 : ℝ) ^ n / α) * I
  have hrhs0 : 0 ≤ rhs := mul_nonneg (by positivity) hI0
  have hrhs_eq : ofReal ((3 : ℝ) ^ n / α) * TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) = ofReal rhs := by
    rw [hIeq, ← ofReal_of_nonneg hI0, ofReal_mul_nn (by positivity) hI0]
  rw [hrhs_eq]
  -- Probar `μ K ≤ ofReal rhs` para todo compacto `K ⊆ Eα`
  have hcompact_le : ∀ K : Set (Fin n → ℝ), K ⊆ Eα → IsCompact K → μ K ≤ ofReal rhs := by
    classical
    intro K hKE hKcomp
    have hKm : K ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (by
        intro x hx
        obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hKcomp.isClosed.isOpen_compl x hx
        exact ⟨δ, hδ, fun z hz => hδsub (by
          rw [Metric.mem_ball]
          exact (dist_pi_lt_iff hδ).mpr fun i => by rw [Real.dist_eq]; exact hz i)⟩))
    by_cases hKe : K = ∅
    · subst hKe; rw [μ.empty]; exact zero_le _
    · have hex_r : ∀ x : K, ∃ r : ℝ, 0 < r ∧
          ofReal α * μ (TINT_DEF_00039_euclidBall x.1 r) <
            TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall x.1 r) (fun y => extAbs (f y)) := fun x => by
        obtain ⟨_, ⟨r, hr, rfl⟩, hlt⟩ := exists_lt_of_lt_nnSup (hKE x.2)
        refine ⟨r, hr, ?_⟩
        unfold TINT_DEF_00040_ballAvgAbs at hlt; rw [if_pos hr] at hlt
        have hmul := nn_mul_mono_right (a := ofReal (TINT_PRO_00048_omegaN n * r ^ n)) (le_of_lt hlt)
        rw [hb.2.2.1 x.1 r hr, ofReal_mul_nn (le_of_lt hα) (mul_nonneg (le_of_lt hωp) (pow_nonneg (le_of_lt hr) n))]
        have hIf := inL1Loc_ball_int_finite hloc x.1 r
        obtain ⟨J, hJ0, hJeq⟩ := (lt_posInf_iff_exists_finite _).mp hIf
        rw [hJeq, ← ofReal_of_nonneg hJ0] at hlt ⊢
        rw [ofReal_mul_nn (by positivity) hJ0] at hlt
        have hden : 0 < TINT_PRO_00048_omegaN n * r ^ n := mul_pos hωp (pow_pos hr n)
        have hlt' : α < (1 / (TINT_PRO_00048_omegaN n * r ^ n)) * J := by
          rw [ofReal_of_nonneg (le_of_lt hα), ofReal_of_nonneg (mul_nonneg (by positivity) hJ0)] at hlt
          exact hlt
        refine ofReal_lt_ofReal_nn (mul_nonneg (le_of_lt hα) (le_of_lt hden)) ?_
        have := (lt_div_iff₀ hden).mp (by rwa [one_div_mul_eq_div] at hlt'); linarith
      choose rx hrx_pos hrx_lt using hex_r
      obtain ⟨s, hs_cov⟩ := isCompact_of_isCompactN_cover hKcomp
        (fun x : K => TINT_DEF_00039_euclidBall x.1 (rx x))
        (fun x => (TINT_PRO_00043_euclidBall_open_and_borel x.1 (rx x)).1)
        (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by
          show TINT_DEF_00039_euclidDist y y < rx ⟨y, hy⟩
          rw [euclidDist_self]; exact hrx_pos ⟨y, hy⟩⟩)
      let N := s.card
      let e : Fin N ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      let xc : Fin N → Fin n → ℝ := fun j => (e j).1.1
      let rc : Fin N → ℝ := fun j => rx (e j).1
      obtain ⟨J, hJdisj, hJcov, hJbound⟩ := TINT_PRO_00048_vitali_finite_measure_bound hn xc rc (fun j => hrx_pos _)
      have hK_sub_U : K ⊆ ⋃ j : Fin N, TINT_DEF_00039_euclidBall (xc j) (rc j) := fun y hy => by
        obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs_cov hy)
        refine Set.mem_iUnion.mpr ⟨e.symm ⟨x, hxs⟩, ?_⟩
        simpa [xc, rc] using hyx
      have hUm : (⋃ j : Fin N, TINT_DEF_00039_euclidBall (xc j) (rc j)) ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
        have hEq : (⋃ j : Fin N, TINT_DEF_00039_euclidBall (xc j) (rc j)) =
            ⋃ j ∈ (Finset.univ : Finset (Fin N)), TINT_DEF_00039_euclidBall (xc j) (rc j) := by simp
        rw [hEq]
        exact (TINT_DEF_00022_lebesgueSigma n).biUnion_finset_mem Finset.univ _ fun j _ => (hb.1 _ _).1
      have hsum_le : ofReal α * ∑ j ∈ J, μ (TINT_DEF_00039_euclidBall (xc j) (rc j)) ≤
          TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) := by
        rw [Finset.mul_sum]
        calc ∑ j ∈ J, ofReal α * μ (TINT_DEF_00039_euclidBall (xc j) (rc j))
            ≤ ∑ j ∈ J, TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall (xc j) (rc j)) (fun y => extAbs (f y)) := by
              clear hJcov hJbound hJdisj
              classical
              induction J using Finset.induction_on with
              | empty => simp
              | @insert a S ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                exact nn_add_le_add (le_of_lt (hrx_lt _)) ih
          _ = TINT_DEF_00026_nnIntegralOn μ (⋃ j ∈ J, TINT_DEF_00039_euclidBall (xc j) (rc j)) (fun y => extAbs (f y)) :=
              nnIntegralOn_finset_biUnion_disjoint μ J (fun j => TINT_DEF_00039_euclidBall (xc j) (rc j))
                (fun j _ => (hb.1 _ _).1) hJdisj (nnMeasurable_extAbs hf.1)
          _ ≤ TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) :=
              (TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => by
                by_cases hy : y ∈ ⋃ j ∈ J, TINT_DEF_00039_euclidBall (xc j) (rc j)
                · simp [TINT_DEF_00024_nnIndicator, hy]
                · simp [TINT_DEF_00024_nnIndicator, hy]
      have hK_le_U := (TINT_PRO_00026_mono_and_sdiff μ hKm hUm hK_sub_U).2.1
      have hsum_bd : ∑ j ∈ J, μ (TINT_DEF_00039_euclidBall (xc j) (rc j)) ≤
          ofReal (1 / α) * TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) := by
        have h := nn_mul_mono_right (a := ofReal (1 / α)) hsum_le
        rw [← nn_mul_assoc, ofReal_mul_nn (by positivity) (le_of_lt hα),
            one_div_mul_cancel (ne_of_gt hα), ofReal_of_nonneg zero_le_one] at h
        change (1 : TINT_DEF_00015_NNExtReal) * ∑ j ∈ J, μ (TINT_DEF_00039_euclidBall (xc j) (rc j)) ≤ _ at h
        rwa [one_mul] at h
      calc μ K ≤ μ (⋃ j : Fin N, TINT_DEF_00039_euclidBall (xc j) (rc j)) := hK_le_U
        _ ≤ ofReal ((3 : ℝ) ^ n) * ∑ j ∈ J, μ (TINT_DEF_00039_euclidBall (xc j) (rc j)) := hJbound
        _ ≤ ofReal ((3 : ℝ) ^ n) * (ofReal (1 / α) * TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y))) :=
            nn_mul_mono_right hsum_bd
        _ = ofReal ((3 : ℝ) ^ n / α) * TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) := by
            rw [← nn_mul_assoc, ofReal_mul_nn (by positivity) (by positivity), mul_one_div]
        _ = ofReal rhs := hrhs_eq
  by_contra hgt
  have hlt : ofReal rhs < μ Eα := lt_of_not_ge hgt
  obtain ⟨K, hKE, hKcomp, hKgt⟩ := inner_regular_compact_open hEα_open hlt
  exact not_lt_of_ge (hcompact_le K hKE hKcomp) hKgt

/-- `TINT-THM-00050` (Parte 2): Finitud `λ_n`-c.t.p. de `Mf` para `f ∈ ℒ¹` y de `M_R f` para
toda `f ∈ ℒ¹_loc` y todo `R > 0`. -/
theorem TINT_THM_00050_maximal_finite_ae_L1Loc {n : ℕ} (hn : 1 ≤ n) :
    (∀ f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal,
      TINT_DEF_00034_InLp (TINT_DEF_00022_lebesgueMeasure n) (.fin 1 le_rfl) f →
      TINT_DEF_00027_AlmostEverywhere (TINT_DEF_00022_lebesgueMeasure n)
        (fun x => TINT_DEF_00040_hlMaximal f x < posInf)) ∧
    (∀ (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal) (R : ℝ), 0 < R →
      TINT_DEF_00040_InL1Loc f →
      TINT_DEF_00027_AlmostEverywhere (TINT_DEF_00022_lebesgueMeasure n)
        (fun x => TINT_DEF_00040_hlMaximalTrunc R f x < posInf)) := by
  classical
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hL1 : ∀ f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal,
      TINT_DEF_00034_InLp μ (.fin 1 le_rfl) f →
      TINT_DEF_00027_AlmostEverywhere μ (fun x => TINT_DEF_00040_hlMaximal f x < posInf) := by
    intro f hf
    have hIfin : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) < posInf := by
      have h := hf.2; unfold TINT_DEF_00034_lpNorm at h
      simpa [nnPow_one_right, one_div_one] using h
    obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hIfin
    have hloc : TINT_DEF_00040_InL1Loc f := ⟨hf.1, fun N =>
      lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => by
        by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
          exact le_rfl
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, zero_le]) hIfin⟩
    let Z : Set (Fin n → ℝ) := { x | TINT_DEF_00040_hlMaximal f x = posInf }
    have hZ_eq : Z = ⋂ k : ℕ, { x | ofReal ((k + 1 : ℕ) : ℝ) < TINT_DEF_00040_hlMaximal f x } := by
      ext x; simp only [Z, Set.mem_setOf_eq, Set.mem_iInter]
      cases TINT_DEF_00040_hlMaximal f x with
      | posInf =>
        simp only [true_iff]
        intro k; rw [ofReal_of_nonneg (Nat.cast_nonneg _)]; trivial
      | finite r _ =>
        simp only [reduceCtorEq, false_iff, not_forall, not_lt]
        obtain ⟨k, hk⟩ := exists_nat_gt r
        exact ⟨k, by rw [ofReal_of_nonneg (Nat.cast_nonneg _)]; show r ≤ ((k + 1 : ℕ) : ℝ); linarith [show (k : ℝ) < ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self k]⟩
    have hEm : ∀ k : ℕ, { x | ofReal ((k + 1 : ℕ) : ℝ) < TINT_DEF_00040_hlMaximal f x } ∈
        (TINT_DEF_00022_lebesgueSigma n).sets := fun k => by
      have heq : { x | ofReal ((k + 1 : ℕ) : ℝ) < TINT_DEF_00040_hlMaximal f x } =
          { x | TINT_DEF_00015_ExtReal.finite ((k + 1 : ℕ) : ℝ) < (TINT_DEF_00040_hlMaximal f x).toExtReal } := by
        ext x; simp only [Set.mem_setOf_eq]
        cases TINT_DEF_00040_hlMaximal f x with
        | posInf =>
          rw [ofReal_of_nonneg (Nat.cast_nonneg _)]
          exact ⟨fun _ => trivial, fun _ => trivial⟩
        | finite r _ => rw [ofReal_of_nonneg (Nat.cast_nonneg _)]; rfl
      rw [heq]; exact TINT_THM_00025_borel_subset_lebesgue n
        (TINT_DEF_00019_open_mem_borel ((TINT_PRO_00044_maximal_open_superlevel_and_borel hn hloc).1 _))
    have hZm : Z ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
      rw [hZ_eq]
      have hc : (⋂ k : ℕ, { x | ofReal ((k + 1 : ℕ) : ℝ) < TINT_DEF_00040_hlMaximal f x }) =
          (⋃ k : ℕ, { x | ofReal ((k + 1 : ℕ) : ℝ) < TINT_DEF_00040_hlMaximal f x }ᶜ)ᶜ := by ext x; simp
      rw [hc]
      exact (TINT_DEF_00022_lebesgueSigma n).compl_mem
        ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun k => (TINT_DEF_00022_lebesgueSigma n).compl_mem (hEm k))
    have hZ0 : μ Z = 0 := by
      refine le_antisymm ?_ (zero_le _)
      have hle_k : ∀ k : ℕ, μ Z ≤ ofReal (((3 : ℝ) ^ n / ((k + 1 : ℕ) : ℝ)) * I) := fun k => by
        have hsub : Z ⊆ { x | ofReal ((k + 1 : ℕ) : ℝ) < TINT_DEF_00040_hlMaximal f x } := fun x hx => by
          rw [hZ_eq] at hx; exact Set.mem_iInter.mp hx k
        calc μ Z ≤ μ { x | ofReal ((k + 1 : ℕ) : ℝ) < TINT_DEF_00040_hlMaximal f x } :=
              (TINT_PRO_00026_mono_and_sdiff μ hZm (hEm k) hsub).2.1
          _ ≤ ofReal ((3 : ℝ) ^ n / ((k + 1 : ℕ) : ℝ)) * TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) :=
              TINT_THM_00050_weak_1_1_maximal hn hf (by positivity)
          _ = ofReal (((3 : ℝ) ^ n / ((k + 1 : ℕ) : ℝ)) * I) := by
              rw [hIeq, ← ofReal_of_nonneg hI0, ofReal_mul_nn (by positivity) hI0]
      cases hZval : μ Z with
      | finite r hr =>
        have hr0 : r = 0 := by
          by_contra hne
          have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hne)
          obtain ⟨k, hk⟩ := exists_nat_gt ((3 : ℝ) ^ n * I / r)
          have hlk := hle_k k
          rw [hZval, ofReal_of_nonneg (by positivity)] at hlk
          have h1 : (3 : ℝ) ^ n * I / r < ((k + 1 : ℕ) : ℝ) :=
            lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
          have h2 : ((3 : ℝ) ^ n / ((k + 1 : ℕ) : ℝ)) * I < r := by
            have hp1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            rw [div_mul_eq_mul_div, div_lt_iff₀ hp1]
            have := (div_lt_iff₀ hp).mp h1; linarith
          linarith [show r ≤ ((3 : ℝ) ^ n / ((k + 1 : ℕ) : ℝ)) * I from hlk]
        simp [hr0]; rfl
      | posInf =>
        have hlk := hle_k 0
        rw [hZval, ofReal_of_nonneg (by positivity)] at hlk
        exact False.elim hlk
    exact ⟨Z, hZm, hZ0, fun x hx => by
      cases h : TINT_DEF_00040_hlMaximal f x with
      | finite _ _ => rw [h]; trivial
      | posInf => exact (hx (by show TINT_DEF_00040_hlMaximal f x = posInf; exact h)).elim⟩
  refine ⟨hL1, fun f R hR hloc => ?_⟩
  let fN : ℕ → (Fin n → ℝ) → TINT_DEF_00015_ExtReal := fun N y =>
    TINT_CNV_00002_mulMeasure (f y) (extIndicator (TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R)) y)
  have hfN_in : ∀ N y, y ∈ TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R) → fN N y = f y := fun N y hy => by
    have h1 : extIndicator (TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R)) y = .finite 1 := by
      simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hy]
    change TINT_CNV_00002_mulMeasure (f y) (extIndicator _ y) = f y
    rw [h1]
    cases f y with
    | finite r => simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one]
    | posInf => simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, one_pos, ↓reduceIte]
    | negInf => simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, one_pos, ↓reduceIte]
  have hfN_out : ∀ N y, y ∉ TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R) → fN N y = .finite 0 := fun N y hy => by
    have h0 : extIndicator (TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R)) y = .finite 0 := by
      simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hy]
    change TINT_CNV_00002_mulMeasure (f y) (extIndicator _ y) = .finite 0
    rw [h0]
    cases f y with
    | finite r => simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero]
    | posInf => exact TINT_CNV_00002_posInf_mul_zero
    | negInf => exact TINT_CNV_00002_negInf_mul_zero
  have hfN_L1 : ∀ N, TINT_DEF_00034_InLp μ (.fin 1 le_rfl) (fN N) := fun N => by
    have hBm : TINT_DEF_00039_euclidBall (0 : Fin n → ℝ) (((N + 1 : ℕ) : ℝ) + R) ∈
        (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_PRO_00048_ball_volume_and_doubling hn).1 0 _ |>.1
    have hfNm : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma n) (fN N) := fun a => by
      by_cases ha : a < 0
      · have heq : { y | TINT_DEF_00015_ExtReal.finite a < fN N y } =
            { y | TINT_DEF_00015_ExtReal.finite a < f y } ∪ (TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R))ᶜ := by
          ext y; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
          by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R)
          · rw [hfN_in N y hy]; simp only [hy, not_true_eq_false, or_false]
          · rw [hfN_out N y hy]; simp only [hy, not_false_eq_true, or_true, iff_true]; exact ha
        rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).union_mem (hloc.1 a)
          ((TINT_DEF_00022_lebesgueSigma n).compl_mem hBm)
      · have heq : { y | TINT_DEF_00015_ExtReal.finite a < fN N y } =
            { y | TINT_DEF_00015_ExtReal.finite a < f y } ∩ TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R) := by
          ext y; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
          by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R)
          · rw [hfN_in N y hy]; simp only [hy, and_true]
          · rw [hfN_out N y hy]; simp only [hy, and_false, iff_false]; exact not_lt_of_ge (le_of_not_gt ha)
        rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).inter_mem (hloc.1 a) hBm
    refine ⟨hfNm, ?_⟩
    unfold TINT_DEF_00034_lpNorm
    simp only [nnPow_one_right, one_div_one]
    have heq_abs : (fun y => extAbs (fN N y)) =
        fun y => extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R)) y := by
      funext y; by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R)
      · rw [hfN_in N y hy]; simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
      · rw [hfN_out N y hy]; simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, extAbs, abs_zero]; rfl
    rw [heq_abs]
    exact inL1Loc_ball_int_finite hloc 0 (((N + 1 : ℕ) : ℝ) + R)
  have hN_ae : ∀ N, ∃ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets, μ E = 0 ∧
      ∀ x ∉ E, TINT_DEF_00040_hlMaximal (fN N) x < posInf := fun N => hL1 (fN N) (hfN_L1 N)
  choose EN hENm hEN0 hENc using hN_ae
  let E := ⋃ N : ℕ, EN N
  have hEm : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets := (TINT_DEF_00022_lebesgueSigma n).iUnion_mem EN hENm
  have hE0 : μ E = 0 := le_antisymm (le_trans (TINT_PRO_00026_countable_subadditivity μ EN hENm)
    (nnSup_le (by rintro _ ⟨K, rfl⟩; simp [TINT_DEF_00016_partialSum, hEN0]))) (zero_le _)
  refine ⟨E, hEm, hE0, fun x hx => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (TINT_DEF_00039_euclidNorm x)
  have hxN : x ∉ EN N := fun h => hx (Set.mem_iUnion.mpr ⟨N, h⟩)
  have hle : TINT_DEF_00040_hlMaximalTrunc R f x ≤ TINT_DEF_00040_hlMaximal (fN N) x := by
    refine nnSup_le ?_
    rintro _ ⟨r, hr, hrR, rfl⟩
    have havg : TINT_DEF_00040_ballAvgAbs f x r = TINT_DEF_00040_ballAvgAbs (fN N) x r := by
      unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos hr, if_pos hr]; congr 1
      unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext y
      by_cases hy : y ∈ TINT_DEF_00039_euclidBall x r
      · have hyBig : y ∈ TINT_DEF_00039_euclidBall 0 (((N + 1 : ℕ) : ℝ) + R) := by
          show TINT_DEF_00039_euclidDist y 0 < ((N + 1 : ℕ) : ℝ) + R
          have hd : TINT_DEF_00039_euclidDist x 0 = TINT_DEF_00039_euclidNorm x := by
            unfold TINT_DEF_00039_euclidDist; congr 1; funext i; simp
          linarith [euclidDist_triangle y x 0, show TINT_DEF_00039_euclidDist y x < r from hy,
            show (N : ℝ) < ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self N]
        dsimp only
        rw [hfN_in N y hyBig]
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
    rw [havg]; exact le_nnSup ⟨r, hr, rfl⟩
  exact lt_of_le_of_lt hle (hENc N x hxN)

/-! ### `TINT-PRO-00045` — Fórmula de capa (`layer-cake`) -/

/-- `TINT-PRO-00045`: Fórmula de capa (`layer-cake`) sobre cualquier espacio de medida `σ`-finito. -/
theorem TINT_PRO_00045_layer_cake {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (hμ : TINT_DEF_00020_IsSigmaFinite μ)
    {g : X → TINT_DEF_00015_NNExtReal} (hg : TINT_DEF_00023_NNMeasurable M g)
    {p : ℝ} (hp : 0 < p) :
    TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun t => if 0 < t then ofReal (TINT_LEM_00011_rpow t (p - 1)) * μ { x | ofReal t < g x } else 0) ∧
    TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (g x) p hp) =
      ofReal p * TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioi 0)
        (fun t => ofReal (TINT_LEM_00011_rpow t (p - 1)) * μ { x | ofReal t < g x }) := by
  classical
  let prodS := TINT_DEF_00031_productSigma M TINT_DEF_00022_lebesgueSigma1D
  let S : Set (X × ℝ) := { z | 0 < z.2 ∧ ofReal z.2 < g z.1 }
  have hS_meas : S ∈ prodS.sets := by
    have heq : S = ⋃ q : { q : ℚ // 0 < q },
        ({ x : X | ofReal (q.1 : ℝ) < g x } ×ˢ Set.Ioo (0 : ℝ) (q.1 : ℝ)) := by
      ext ⟨x, t⟩; simp only [S, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioo]
      constructor
      · rintro ⟨ht, hlt⟩
        cases hgx : g x with
        | posInf =>
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + 1 by linarith)
          exact ⟨⟨q, by exact_mod_cast lt_trans ht hq1⟩,
            by rw [ofReal_of_nonneg (le_of_lt (lt_trans ht hq1))]; trivial, ht, hq1⟩
        | finite r hr =>
          have hlt' : t < r := by
            rw [ofReal_of_nonneg (le_of_lt ht), hgx] at hlt
            exact hlt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt'
          exact ⟨⟨q, by exact_mod_cast lt_trans ht hq1⟩,
            by rw [ofReal_of_nonneg (le_of_lt (lt_trans ht hq1))]; exact hq2, ht, hq1⟩
      · rintro ⟨⟨q, hq⟩, hlt, ht, htq⟩
        exact ⟨ht, lt_trans (ofReal_lt_ofReal_nn (le_of_lt ht) htq) hlt⟩
    rw [heq]
    haveI : Countable { q : ℚ // 0 < q } := Subtype.countable
    obtain ⟨enum, henum⟩ := (Set.countable_univ : (Set.univ : Set { q : ℚ // 0 < q }).Countable).exists_eq_range
      ⟨⟨1, by norm_num⟩, Set.mem_univ _⟩
    have hEq2 : (⋃ q : { q : ℚ // 0 < q }, { x : X | ofReal (q.1 : ℝ) < g x } ×ˢ Set.Ioo (0 : ℝ) (q.1 : ℝ)) =
        ⋃ k : ℕ, { x : X | ofReal ((enum k).1 : ℝ) < g x } ×ˢ Set.Ioo (0 : ℝ) ((enum k).1 : ℝ) := by
      ext z; simp only [Set.mem_iUnion]; constructor
      · rintro ⟨q, hq⟩
        have : q ∈ Set.range enum := henum ▸ Set.mem_univ q
        obtain ⟨k, rfl⟩ := this; exact ⟨k, hq⟩
      · rintro ⟨k, hk⟩; exact ⟨enum k, hk⟩
    rw [hEq2]
    refine prodS.iUnion_mem _ fun k => ?_
    have hAm : { x : X | ofReal ((enum k).1 : ℝ) < g x } ∈ M.sets := by
      have heqA : { x : X | ofReal ((enum k).1 : ℝ) < g x } =
          { x : X | TINT_DEF_00015_ExtReal.finite ((enum k).1 : ℝ) < (g x).toExtReal } := by
        ext x; cases hgx : g x with
        | posInf =>
          simp only [Set.mem_setOf_eq, hgx, ofReal_of_nonneg (by exact_mod_cast le_of_lt (enum k).2 : (0 : ℝ) ≤ (enum k).1),
            TINT_DEF_00015_NNExtReal.toExtReal]
          exact ⟨fun _ => trivial, fun _ => trivial⟩
        | finite r _ =>
          simp only [Set.mem_setOf_eq, hgx, ofReal_of_nonneg (by exact_mod_cast le_of_lt (enum k).2 : (0 : ℝ) ≤ (enum k).1),
            TINT_DEF_00015_NNExtReal.toExtReal]; rfl
      rw [heqA]; exact hg _
    exact rect_mem_productSigma hAm (lebesgue1D_Ioo_mem _ _)
  let H : X × ℝ → TINT_DEF_00015_NNExtReal := fun z =>
    (if 0 < z.2 then ofReal (p * TINT_LEM_00011_rpow z.2 (p - 1)) else 0) * TINT_DEF_00024_nnIndicator S z
  have hwt_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun t => if 0 < t then ofReal (p * TINT_LEM_00011_rpow t (p - 1)) else 0) := by
    intro a
    by_cases ha : a < 0
    · have : { t : ℝ | TINT_DEF_00015_ExtReal.finite a <
          (if 0 < t then ofReal (p * TINT_LEM_00011_rpow t (p - 1)) else 0).toExtReal } = Set.univ := by
        ext t; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        split_ifs with ht
        · rw [ofReal_of_nonneg (mul_nonneg (le_of_lt hp) (rpow_nonneg_local t (p - 1)))]
          show a < p * TINT_LEM_00011_rpow t (p - 1)
          linarith [mul_nonneg (le_of_lt hp) (rpow_nonneg_local t (p - 1))]
        · show a < 0; exact ha
      rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
    · have hcont : ContinuousOn (fun t : ℝ => p * TINT_LEM_00011_rpow t (p - 1)) (Set.Ioi 0) := fun t ht =>
        (ContinuousAt.mul continuousAt_const
          (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 t (p - 1) ht).continuousAt).continuousWithinAt
      have hopen : IsOpen { t : ℝ | 0 < t ∧ a < p * TINT_LEM_00011_rpow t (p - 1) } :=
        hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
      have heq : { t : ℝ | TINT_DEF_00015_ExtReal.finite a <
          (if 0 < t then ofReal (p * TINT_LEM_00011_rpow t (p - 1)) else 0).toExtReal } =
          { t : ℝ | 0 < t ∧ a < p * TINT_LEM_00011_rpow t (p - 1) } := by
        ext t; simp only [Set.mem_setOf_eq]
        split_ifs with ht
        · rw [ofReal_of_nonneg (mul_nonneg (le_of_lt hp) (rpow_nonneg_local t (p - 1)))]
          exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
        · exact ⟨fun h => (not_lt_of_ge (le_of_not_gt ha) h).elim, fun h => (ht h.1).elim⟩
      rw [heq]; exact lebesgue1D_open_mem hopen
  have hH_m : TINT_DEF_00023_NNMeasurable prodS H := by
    refine nnMeasurable_mul ?_ (nnMeasurable_nnIndicator_of_mem hS_meas)
    intro a
    have heq : { z : X × ℝ | TINT_DEF_00015_ExtReal.finite a <
        (if 0 < z.2 then ofReal (p * TINT_LEM_00011_rpow z.2 (p - 1)) else 0).toExtReal } =
        Set.univ ×ˢ { t : ℝ | TINT_DEF_00015_ExtReal.finite a <
          (if 0 < t then ofReal (p * TINT_LEM_00011_rpow t (p - 1)) else 0).toExtReal } := by
      ext ⟨x, t⟩; simp
    rw [heq]; exact rect_mem_productSigma M.univ_mem (hwt_m a)
  have hTon := TINT_THM_00037_tonelli μ TINT_DEF_00022_lebesgueMeasure1D hμ lebesgue1D_sigmaFinite hH_m
  -- Sección en `t` para `x` fijo
  have hsecX : ∀ x : X,
      TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00031_funSectionX H x) =
        TINT_DEF_00034_nnPow (g x) p hp := fun x => by
    cases hgx : g x with
    | finite r hr =>
      by_cases hr0 : r = 0
      · subst hr0
        have h0 : TINT_DEF_00031_funSectionX H x = fun _ => 0 := funext fun t => by
          unfold TINT_DEF_00031_funSectionX H TINT_DEF_00024_nnIndicator
          by_cases ht : 0 < t
          · rw [if_pos ht, if_neg (fun hS => by
              have h1 := hS.2; rw [hgx, ofReal_of_nonneg (le_of_lt ht)] at h1
              exact not_lt_of_ge (le_of_lt ht) (show t < 0 from h1)), mul_zero]
          · rw [if_neg ht, zero_mul]
        rw [h0]
        rw [nnIntegral_zero_local TINT_DEF_00022_lebesgueMeasure1D]
        unfold TINT_DEF_00034_nnPow
        have : TINT_LEM_00011_rpow 0 p = 0 := by unfold TINT_LEM_00011_rpow; simp only [lt_self_iff_false, ↓reduceIte]
        have h0eq : TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow 0 p) (rpow_nonneg_local 0 p) = 0 := by
          rw [← ofReal_of_nonneg (rpow_nonneg_local 0 p), this, ofReal_zero_eq]
        exact h0eq.symm
      · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        -- Construir `a_k := r / (2 * (k + 2))` y `b_k := r * (1 - 1 / (k + 2))`: `a_k < b_k` siempre.
        let a_k : ℕ → ℝ := fun k => r / (2 * ((k + 2 : ℕ) : ℝ))
        let b_k : ℕ → ℝ := fun k => r * (1 - 1 / ((k + 2 : ℕ) : ℝ))
        have ha_pos : ∀ k, 0 < a_k k := fun k => by dsimp only [a_k]; positivity
        have hab_k : ∀ k, a_k k < b_k k := fun k => by
          dsimp only [a_k, b_k]
          have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
          have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by linarith
          have h1 : 1 / (2 * ((k + 2 : ℕ) : ℝ)) < 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
            have : 3 / (2 * ((k + 2 : ℕ) : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
            have heq : 1 / (2 * ((k + 2 : ℕ) : ℝ)) + 1 / ((k + 2 : ℕ) : ℝ) =
                3 / (2 * ((k + 2 : ℕ) : ℝ)) := by field_simp; ring
            linarith
          have : r * (1 / (2 * ((k + 2 : ℕ) : ℝ))) = r / (2 * ((k + 2 : ℕ) : ℝ)) := by ring
          nlinarith
        let fk : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun k t =>
          ofReal (p * TINT_LEM_00011_rpow t (p - 1)) * TINT_DEF_00024_nnIndicator (Set.Ioo (a_k k) (b_k k)) t
        have hfk_m : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fk k) := fun k => by
          have heq : fk k = fun t =>
              (if 0 < t then ofReal (p * TINT_LEM_00011_rpow t (p - 1)) else 0) *
              TINT_DEF_00024_nnIndicator (Set.Ioo (a_k k) (b_k k)) t := funext fun t => by
            by_cases ht : t ∈ Set.Ioo (a_k k) (b_k k)
            · simp only [fk, TINT_DEF_00024_nnIndicator, if_pos ht, if_pos (lt_trans (ha_pos k) ht.1)]
            · simp only [fk, TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero]
          rw [heq]; exact nnMeasurable_mul hwt_m (nnMeasurable_nnIndicator_of_mem (lebesgue1D_Ioo_mem _ _))
        have hfk_mono : ∀ k t, fk k t ≤ fk (k + 1) t := fun k t => by
          have ha_d : a_k (k + 1) ≤ a_k k := div_le_div_of_nonneg_left hr (by positivity)
            (by exact_mod_cast (show 2 * (k + 2) ≤ 2 * (k + 3) by omega))
          have hb_i : b_k k ≤ b_k (k + 1) := by
            dsimp only [b_k]
            have : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ (k + 2))
            nlinarith
          by_cases ht : t ∈ Set.Ioo (a_k k) (b_k k)
          · have ht' : t ∈ Set.Ioo (a_k (k + 1)) (b_k (k + 1)) := ⟨lt_of_le_of_lt ha_d ht.1, lt_of_lt_of_le ht.2 hb_i⟩
            simp only [fk, TINT_DEF_00024_nnIndicator, if_pos ht, if_pos ht', mul_one, le_rfl]
          · simp only [fk, TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero, TINT_DEF_00015_NNExtReal.zero_le]
        have hsup_eq : nnSeqSup fk = TINT_DEF_00031_funSectionX H x := funext fun t => by
          by_cases ht : t ∈ Set.Ioo 0 r
          · have h1 : ∃ k₁ : ℕ, a_k k₁ < t := by
              obtain ⟨k₁, hk₁⟩ := exists_nat_gt (r / (2 * t))
              refine ⟨k₁, ?_⟩
              dsimp only [a_k]
              have hlt1 : r / (2 * t) < ((k₁ + 2 : ℕ) : ℝ) :=
                lt_trans hk₁ (by exact_mod_cast (show k₁ < k₁ + 2 by omega))
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ (by linarith [ht.1] : 0 < 2 * t)).mp hlt1; linarith
            have h2 : ∃ k₂ : ℕ, t < b_k k₂ := by
              obtain ⟨k₂, hk₂⟩ := exists_nat_gt (r / (r - t))
              refine ⟨k₂, ?_⟩
              dsimp only [b_k]
              have hlt2 : r / (r - t) < ((k₂ + 2 : ℕ) : ℝ) :=
                lt_trans hk₂ (by exact_mod_cast (show k₂ < k₂ + 2 by omega))
              have hsub : r / ((k₂ + 2 : ℕ) : ℝ) < r - t := by
                rw [div_lt_iff₀ (by positivity)]
                have := (div_lt_iff₀ (by linarith [ht.2] : 0 < r - t)).mp hlt2; linarith
              have : r * (1 - 1 / ((k₂ + 2 : ℕ) : ℝ)) = r - r / ((k₂ + 2 : ℕ) : ℝ) := by ring
              linarith
            obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
            let k₀ := max k₁ k₂
            have hmem : t ∈ Set.Ioo (a_k k₀) (b_k k₀) :=
              ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hr (by positivity)
                (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.add_le_add_right (le_max_left k₁ k₂) 2))) hk₁,
               lt_of_lt_of_le hk₂ (by
                dsimp only [b_k]
                have : (1 : ℝ) / ((k₀ + 2 : ℕ) : ℝ) ≤ 1 / ((k₂ + 2 : ℕ) : ℝ) :=
                  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_right k₁ k₂) 2)
                nlinarith)⟩
            have hH_val : TINT_DEF_00031_funSectionX H x t = ofReal (p * TINT_LEM_00011_rpow t (p - 1)) := by
              unfold TINT_DEF_00031_funSectionX H TINT_DEF_00024_nnIndicator
              rw [if_pos ht.1, if_pos (show (x, t) ∈ S from ⟨ht.1, by rw [hgx, ofReal_of_nonneg (le_of_lt ht.1)]; exact ht.2⟩)]
              exact mul_one _
            rw [hH_val]
            refine le_antisymm (nnSup_le ?_)
              (le_trans (by simp only [fk, TINT_DEF_00024_nnIndicator, if_pos hmem, mul_one, le_rfl]) (le_nnSup ⟨k₀, rfl⟩))
            rintro _ ⟨k, rfl⟩
            by_cases hkt : t ∈ Set.Ioo (a_k k) (b_k k)
            · simp only [fk, TINT_DEF_00024_nnIndicator, if_pos hkt, mul_one, le_rfl]
            · simp only [fk, TINT_DEF_00024_nnIndicator, if_neg hkt, mul_zero, TINT_DEF_00015_NNExtReal.zero_le]
          · have hH_val : TINT_DEF_00031_funSectionX H x t = 0 := by
              unfold TINT_DEF_00031_funSectionX H TINT_DEF_00024_nnIndicator
              by_cases ht0 : 0 < t
              · rw [if_pos ht0, if_neg (fun hS => ht ⟨ht0, by
                  have := hS.2; rw [hgx, ofReal_of_nonneg (le_of_lt ht0)] at this; exact this⟩)]
                simp
              · rw [if_neg ht0]; simp
            rw [hH_val]
            refine le_antisymm (nnSup_le ?_) (TINT_DEF_00015_NNExtReal.zero_le _)
            rintro _ ⟨k, rfl⟩
            have hnot : t ∉ Set.Ioo (a_k k) (b_k k) := fun hkt => ht
              ⟨lt_trans (ha_pos k) hkt.1, lt_trans hkt.2 (by
                dsimp only [b_k]
                have hpos : 0 < r / ((k + 2 : ℕ) : ℝ) := div_pos hrp (by positivity)
                have hmul : r * (1 - 1 / ((k + 2 : ℕ) : ℝ)) = r - r / ((k + 2 : ℕ) : ℝ) := by ring
                linarith)⟩
            simp only [fk, TINT_DEF_00024_nnIndicator, if_neg hnot, mul_zero, le_refl]
        have hMCT := (TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D fk hfk_m hfk_mono).2
        rw [hsup_eq] at hMCT; rw [hMCT]
        have hval : ∀ k, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fk k) =
            ofReal (TINT_LEM_00011_rpow (b_k k) p - TINT_LEM_00011_rpow (a_k k) p) := fun k =>
          nnIntegral_Ioo_rpow_deriv (ha_pos k) (hab_k k) hp
        have hcont_p := TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.1 p hp
        have hmono_p := TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 p hp
        have hr0_val : TINT_LEM_00011_rpow 0 p = 0 := by unfold TINT_LEM_00011_rpow; simp
        refine le_antisymm (nnSup_le ?_) ?_
        · rintro _ ⟨k, rfl⟩; dsimp only; rw [hval k]
          unfold TINT_DEF_00034_nnPow
          rw [ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt (hmono_p (le_of_lt (ha_pos k)) (le_of_lt (lt_trans (ha_pos k) (hab_k k))) (hab_k k))))]
          show TINT_LEM_00011_rpow (b_k k) p - TINT_LEM_00011_rpow (a_k k) p ≤ TINT_LEM_00011_rpow r p
          have h1 : TINT_LEM_00011_rpow (b_k k) p ≤ TINT_LEM_00011_rpow r p :=
            le_of_lt (hmono_p (le_of_lt (lt_trans (ha_pos k) (hab_k k))) hr (by
              dsimp only [b_k]
              have : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
              have : r * (1 - 1 / ((k + 2 : ℕ) : ℝ)) = r - r / ((k + 2 : ℕ) : ℝ) := by ring
              have : 0 < r / ((k + 2 : ℕ) : ℝ) := div_pos hrp (by positivity)
              linarith))
          linarith [rpow_nonneg_local (a_k k) p]
        · by_contra hlt
          have hlt' : TINT_PRO_00023_nnSup (Set.range fun k =>
              TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fk k)) <
              TINT_DEF_00034_nnPow (.finite r hr) p hp := lt_of_not_ge hlt
          obtain ⟨s, hs0, hseq⟩ := (lt_posInf_iff_exists_finite _).mp
            (lt_trans hlt' (by unfold TINT_DEF_00034_nnPow; trivial))
          rw [hseq] at hlt'
          have hs_lt : s < TINT_LEM_00011_rpow r p := hlt'
          let ε := (TINT_LEM_00011_rpow r p - s) / 2
          have hε : 0 < ε := by dsimp only [ε]; linarith
          have hc0 := Metric.continuousWithinAt_iff.mp (hcont_p 0 (Set.mem_Ici.mpr le_rfl)) ε hε
          obtain ⟨δ₀, hδ₀, hδ₀p⟩ := hc0
          have hcr := Metric.continuousWithinAt_iff.mp (hcont_p r hr) ε hε
          obtain ⟨δr, hδr, hδrp⟩ := hcr
          obtain ⟨k₁, hk₁⟩ := exists_nat_gt (r / (2 * δ₀))
          obtain ⟨k₂, hk₂⟩ := exists_nat_gt (r / δr)
          let k := max k₁ k₂
          have ha_d : a_k k < δ₀ := by
            dsimp only [a_k]
            have h1 : r / (2 * δ₀) < ((k + 2 : ℕ) : ℝ) :=
              lt_trans hk₁ (by exact_mod_cast (show k₁ < k + 2 by omega))
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ (by linarith : 0 < 2 * δ₀)).mp h1; linarith
          have hb_d : r - b_k k < δr := by
            dsimp only [b_k]
            have h1 : r / δr < ((k + 2 : ℕ) : ℝ) :=
              lt_trans hk₂ (by exact_mod_cast (show k₂ < k + 2 by omega))
            have h2 : r / ((k + 2 : ℕ) : ℝ) < δr := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hδr).mp h1; linarith
            have : r - r * (1 - 1 / ((k + 2 : ℕ) : ℝ)) = r / ((k + 2 : ℕ) : ℝ) := by ring
            linarith
          have ha_sm : TINT_LEM_00011_rpow (a_k k) p < ε := by
            have := hδ₀p (le_of_lt (ha_pos k)) (by rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos k)]; exact ha_d)
            rw [Real.dist_eq, hr0_val, sub_zero, abs_of_nonneg (rpow_nonneg_local _ _)] at this; exact this
          have hb_cl : TINT_LEM_00011_rpow r p - ε < TINT_LEM_00011_rpow (b_k k) p := by
            have hbk_le : b_k k ≤ r := by
              dsimp only [b_k]
              have : 0 < r / ((k + 2 : ℕ) : ℝ) := div_pos hrp (by positivity)
              have : r * (1 - 1 / ((k + 2 : ℕ) : ℝ)) = r - r / ((k + 2 : ℕ) : ℝ) := by ring
              linarith
            have := hδrp (le_of_lt (lt_trans (ha_pos k) (hab_k k)))
              (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hbk_le)]; exact hb_d)
            rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
          have hle_s : ofReal (TINT_LEM_00011_rpow (b_k k) p - TINT_LEM_00011_rpow (a_k k) p) ≤
              TINT_DEF_00015_NNExtReal.finite s hs0 := by
            rw [← hval k, ← hseq]; exact le_nnSup ⟨k, rfl⟩
          rw [ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt (hmono_p (le_of_lt (ha_pos k))
            (le_of_lt (lt_trans (ha_pos k) (hab_k k))) (hab_k k))))] at hle_s
          have : TINT_LEM_00011_rpow (b_k k) p - TINT_LEM_00011_rpow (a_k k) p ≤ s := hle_s
          dsimp only [ε] at ha_sm hb_cl; linarith
    | posInf =>
      unfold TINT_DEF_00034_nnPow
      have hge : ∀ k : ℕ, ofReal (TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) p - 1) ≤
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00031_funSectionX H x) := fun k => by
        have h1_lt : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 2 by omega)
        have h := nnIntegral_Ioo_rpow_deriv zero_lt_one h1_lt hp
        have hr1 : TINT_LEM_00011_rpow 1 p = 1 := by
          unfold TINT_LEM_00011_rpow; rw [if_pos zero_lt_one, TINT_LEM_00011_ln_properties.2.2.1, mul_zero]
          have : TINT_LEM_00011_exp 0 = 1 := by
            have := TINT_LEM_00011_exp_add 0 0; rw [add_zero] at this
            have hp0 := TINT_LEM_00011_exp_pos 0; nlinarith
          exact this
        rw [hr1] at h; rw [← h]
        refine (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => ?_
        by_cases ht : t ∈ Set.Ioo (1 : ℝ) ((k + 2 : ℕ) : ℝ)
        · have ht0 : 0 < t := lt_trans zero_lt_one ht.1
          simp only [TINT_DEF_00031_funSectionX, H, TINT_DEF_00024_nnIndicator,
            if_pos ht, if_pos ht0,
            if_pos (show (x, t) ∈ S from ⟨ht0, by rw [hgx, ofReal_of_nonneg (le_of_lt ht0)]; trivial⟩),
            mul_one]
          exact le_rfl
        · simp only [TINT_DEF_00031_funSectionX, H, TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero,
            TINT_DEF_00015_NNExtReal.zero_le]
      cases hval : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00031_funSectionX H x) with
      | posInf => rfl
      | finite R hR0 =>
        exfalso
        -- `rpow (R + 2) (1 / p)` crece sin cota
        have htarget : 0 < TINT_LEM_00011_rpow (R + 2) (1 / p) := rpow_pos_of_pos_local (by linarith) (1 / p)
        obtain ⟨k, hk⟩ := exists_nat_gt (TINT_LEM_00011_rpow (R + 2) (1 / p))
        have hlt_k : TINT_LEM_00011_rpow (R + 2) (1 / p) < ((k + 2 : ℕ) : ℝ) :=
          lt_trans hk (by exact_mod_cast (show k < k + 2 by omega))
        have hpow_gt : R + 2 < TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) p := by
          have h := TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 p hp (le_of_lt htarget) (Set.mem_Ici.mpr (Nat.cast_nonneg _)) hlt_k
          have hcancel : TINT_LEM_00011_rpow (TINT_LEM_00011_rpow (R + 2) (1 / p)) p = R + 2 := by
            rw [TINT_LEM_00011_rpow_properties.2.2.2.2.1 (R + 2) (1 / p) p (by linarith) (by positivity) hp,
                one_div_mul_cancel (ne_of_gt hp)]
            unfold TINT_LEM_00011_rpow; rw [if_pos (by linarith), one_mul, TINT_LEM_00011_ln_properties.1 (R + 2) (by linarith)]
          dsimp only at h
          rwa [hcancel] at h
        have hg := hge k
        rw [hval, ofReal_of_nonneg (by linarith)] at hg
        linarith [show TINT_LEM_00011_rpow ((k + 2 : ℕ) : ℝ) p - 1 ≤ R from hg]
  -- Sección en `x` para `t` fijo
  have hsecY : ∀ t : ℝ,
      TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY H t) =
        ofReal p * (if 0 < t then ofReal (TINT_LEM_00011_rpow t (p - 1)) * μ { x | ofReal t < g x } else 0) := fun t => by
    by_cases ht : 0 < t
    · have hAm : { x : X | ofReal t < g x } ∈ M.sets := by
        have heqA : { x : X | ofReal t < g x } =
            { x : X | TINT_DEF_00015_ExtReal.finite t < (g x).toExtReal } := by
          ext x; cases hgx : g x with
          | posInf =>
            simp only [Set.mem_setOf_eq, hgx, ofReal_of_nonneg (le_of_lt ht), TINT_DEF_00015_NNExtReal.toExtReal]
            exact ⟨fun _ => trivial, fun _ => trivial⟩
          | finite r _ =>
            simp only [Set.mem_setOf_eq, hgx, ofReal_of_nonneg (le_of_lt ht), TINT_DEF_00015_NNExtReal.toExtReal]; rfl
        rw [heqA]; exact hg t
      have heq : TINT_DEF_00031_funSectionY H t =
          fun x => ofReal (p * TINT_LEM_00011_rpow t (p - 1)) *
            TINT_DEF_00024_nnIndicator { x : X | ofReal t < g x } x := funext fun x => by
        unfold TINT_DEF_00031_funSectionY H TINT_DEF_00024_nnIndicator
        simp only [S, Set.mem_setOf_eq, ht, true_and, if_true]
        by_cases hg' : ofReal t < g x
        · simp only [if_pos hg']
        · simp only [if_neg hg']
      rw [heq, (TINT_PRO_00032_mono_homog_null μ (fun x => TINT_DEF_00024_nnIndicator { x : X | ofReal t < g x } x) (fun _ => 0)).2.2.1 (p * TINT_LEM_00011_rpow t (p - 1)) (mul_nonneg (le_of_lt hp) (rpow_nonneg_local t (p - 1))),
          nnIntegral_nnIndicator μ hAm, ← ofReal_mul_nn (le_of_lt hp) (rpow_nonneg_local t (p - 1)),
          nn_mul_assoc, if_pos ht]
    · have heq : TINT_DEF_00031_funSectionY H t = fun _ => 0 := funext fun x => by
        simp only [TINT_DEF_00031_funSectionY, H, if_neg ht, zero_mul]
      rw [heq, if_neg ht, mul_zero]
      exact nnIntegral_zero_local μ
  have hmeas_out : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun t => if 0 < t then ofReal (TINT_LEM_00011_rpow t (p - 1)) * μ { x | ofReal t < g x } else 0) := by
    have heq : (fun t => if 0 < t then ofReal (TINT_LEM_00011_rpow t (p - 1)) * μ { x | ofReal t < g x } else 0) =
        fun t => ofReal (1 / p) * TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY H t) := funext fun t => by
      rw [hsecY t, ← nn_mul_assoc, ofReal_mul_nn (by positivity) (le_of_lt hp),
          one_div_mul_cancel (ne_of_gt hp), ofReal_of_nonneg zero_le_one]
      exact (one_mul _).symm
    rw [heq]; exact nnMeasurable_mul (nnMeasurable_const TINT_DEF_00022_lebesgueSigma1D (ofReal (1 / p))) hTon.2.1
  refine ⟨hmeas_out, ?_⟩
  have heqL : (fun x => TINT_DEF_00034_nnPow (g x) p hp) =
      fun x => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00031_funSectionX H x) :=
    funext fun x => (hsecX x).symm
  rw [heqL, ← hTon.2.2.1, hTon.2.2.2]
  have heqR : (fun t => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY H t)) =
      fun t => ofReal p * ((if 0 < t then ofReal (TINT_LEM_00011_rpow t (p - 1)) * μ { x | ofReal t < g x } else 0) *
        TINT_DEF_00024_nnIndicator (Set.Ioi 0) t) := funext fun t => by
    rw [hsecY t]; by_cases ht : 0 < t
    · simp only [TINT_DEF_00024_nnIndicator, Set.mem_Ioi, if_pos ht, mul_one]
    · simp only [TINT_DEF_00024_nnIndicator, Set.mem_Ioi, if_neg ht, mul_zero]
  rw [heqR, (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
    (fun t => (if 0 < t then ofReal (TINT_LEM_00011_rpow t (p - 1)) * μ { x | ofReal t < g x } else 0) *
      TINT_DEF_00024_nnIndicator (Set.Ioi 0) t) (fun _ => 0)).2.2.1 p (le_of_lt hp)]
  congr 1; unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext t
  by_cases ht : 0 < t
  · simp only [TINT_DEF_00024_nnIndicator, Set.mem_Ioi, if_pos ht, mul_one]
  · simp only [TINT_DEF_00024_nnIndicator, Set.mem_Ioi, if_neg ht, mul_zero]

/-! ### `TINT-COR-00016` — Acotación fuerte `(p, p)` de Hardy–Littlewood (`1 < p < ∞`) -/

/-- `TINT-COR-00016`: Acotación fuerte `(p, p)` de Hardy–Littlewood con constante explícita
`C_{n, p} = ((2^p · 3^n · p) / (p - 1))^(1/p)`. -/
theorem TINT_COR_00016_strong_pp_maximal {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 1 < p)
    {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00034_InLp (TINT_DEF_00022_lebesgueMeasure n) (.fin p (le_of_lt hp)) f) :
    let Cnp : ℝ := TINT_LEM_00011_rpow (TINT_LEM_00011_rpow 2 p * (3 : ℝ) ^ n * p / (p - 1)) (1 / p)
    TINT_DEF_00034_InLp (TINT_DEF_00022_lebesgueMeasure n) (.fin p (le_of_lt hp))
      (fun x => (TINT_DEF_00040_hlMaximal f x).toExtReal) ∧
    TINT_DEF_00034_lpNorm (TINT_DEF_00022_lebesgueMeasure n) (.fin p (le_of_lt hp))
      (fun x => (TINT_DEF_00040_hlMaximal f x).toExtReal) ≤
        ofReal Cnp * TINT_DEF_00034_lpNorm (TINT_DEF_00022_lebesgueMeasure n) (.fin p (le_of_lt hp)) f := by
  classical
  intro Cnp
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hCnp_pos : 0 < Cnp := rpow_pos_of_pos_local (by
    have := rpow_pos_of_pos_local (by norm_num : (0 : ℝ) < 2) p; positivity) (1 / p)
  have hlp_fin : TINT_DEF_00026_nnIntegral μ (fun y => TINT_DEF_00034_nnPow (extAbs (f y)) p hp_pos) < posInf := by
    have h := hf.2; unfold TINT_DEF_00034_lpNorm at h
    exact (nnPow_lt_posInf_iff _ (by positivity)).mp h
  have hμ_sf : TINT_DEF_00020_IsSigmaFinite μ := (TINT_THM_00025_complete_and_sigmaFinite n).2
  have hloc : TINT_DEF_00040_InL1Loc f := ⟨hf.1, fun N => by
    let B := TINT_DEF_00039_euclidBall (0 : Fin n → ℝ) ((N + 1 : ℕ) : ℝ)
    have hBm : B ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_PRO_00048_ball_volume_and_doubling hn).1 0 _ |>.1
    have hle : ∀ y, extAbs (f y) * TINT_DEF_00024_nnIndicator B y ≤
        TINT_DEF_00024_nnIndicator B y + TINT_DEF_00034_nnPow (extAbs (f y)) p hp_pos := fun y => by
      by_cases hy : y ∈ B
      · simp only [TINT_DEF_00024_nnIndicator, if_pos hy]
        cases extAbs (f y) with
        | posInf => simp [TINT_DEF_00034_nnPow, HAdd.hAdd, Add.add, TINT_DEF_00015_NNExtReal.add]
        | finite r hr =>
          by_cases hr1 : r ≤ 1
          · rw [mul_one]
            exact le_trans (show TINT_DEF_00015_NNExtReal.finite r hr ≤ 1 from hr1)
              (by simpa [add_zero] using nn_add_le_add le_rfl (TINT_DEF_00015_NNExtReal.zero_le _))
          · have hrp : r ≤ TINT_LEM_00011_rpow r p := by
              have h1 := TINT_LEM_00011_rpow_properties.2.2.2.1 r 1 (p - 1) (by linarith)
              have hr1' : TINT_LEM_00011_rpow r 1 = r := by
                unfold TINT_LEM_00011_rpow; rw [if_pos (by linarith), one_mul, TINT_LEM_00011_ln_properties.1 r (by linarith)]
              have hge1 : 1 ≤ TINT_LEM_00011_rpow r (p - 1) := by
                have := le_of_lt (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (p - 1) hp1_pos (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) (lt_of_not_ge hr1))
                have h1p : TINT_LEM_00011_rpow 1 (p - 1) = 1 := rpow_one_left_local (p - 1)
                linarith
              rw [show p = 1 + (p - 1) by ring, h1, hr1']; nlinarith
            rw [mul_one]
            exact le_trans (show TINT_DEF_00015_NNExtReal.finite r hr ≤ TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow r p) (rpow_nonneg_local r p) from hrp)
              (le_trans (le_of_eq (zero_add _).symm) (nn_add_le_add (TINT_DEF_00015_NNExtReal.zero_le (1 : TINT_DEF_00015_NNExtReal)) le_rfl))
      · simp [TINT_DEF_00024_nnIndicator, hy]
    have hint_le := (TINT_PRO_00032_mono_homog_null μ _ _).1 hle
    rw [(TINT_COR_00007_add_and_linear μ (nnMeasurable_nnIndicator_of_mem hBm)
      (nnMeasurable_nnPow (nnMeasurable_extAbs hf.1) hp_pos)).1,
      nnIntegral_nnIndicator μ hBm] at hint_le
    have hBfin : μ B < posInf := by
      rw [(TINT_PRO_00048_ball_volume_and_doubling hn).2.2.1 0 _ (by positivity),
          ofReal_of_nonneg (mul_nonneg (le_of_lt (TINT_PRO_00048_ball_volume_and_doubling hn).2.1.2.2) (by positivity))]
      trivial
    refine lt_of_le_of_lt hint_le ?_
    obtain ⟨rb, _, hrb⟩ := (lt_posInf_iff_exists_finite _).mp hBfin
    obtain ⟨rl, _, hrl⟩ := (lt_posInf_iff_exists_finite _).mp hlp_fin
    rw [hrb, hrl]; trivial⟩
  have hM_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) (TINT_DEF_00040_hlMaximal f) :=
    fun a => TINT_THM_00025_borel_subset_lebesgue n
      ((TINT_PRO_00044_maximal_open_superlevel_and_borel hn hloc).2.2.2.1 a)
  have hf_ae := realRep_inL1Loc_ae hloc
  let rf : (Fin n → ℝ) → ℝ := TINT_PRO_00037_realRep f
  have hrf_m : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) rf := fun a => by
    have hpos : { y | TINT_DEF_00015_ExtReal.finite a < .finite (rf y) } =
        if a < 0 then { y | TINT_DEF_00015_ExtReal.finite a < f y } ∪ { y | f y = .posInf } ∪ { y | f y = .negInf }
        else { y | TINT_DEF_00015_ExtReal.finite a < f y } \ { y | f y = .posInf } := by
      ext y; split_ifs with ha
      · simp only [Set.mem_setOf_eq, Set.mem_union]
        cases hfy : f y with
        | finite t =>
          simp only [rf, TINT_PRO_00037_realRep, hfy]
          exact ⟨fun h => Or.inl (Or.inl h), fun h => by rcases h with (h | h) | h; exact h; cases h; cases h⟩
        | posInf => simp only [rf, TINT_PRO_00037_realRep, hfy, or_true, true_or, iff_true]; exact ha
        | negInf => simp only [rf, TINT_PRO_00037_realRep, hfy, or_true, iff_true]; exact ha
      · simp only [Set.mem_setOf_eq, Set.mem_sdiff]
        cases hfy : f y with
        | finite t =>
          simp only [rf, TINT_PRO_00037_realRep, hfy]
          exact ⟨fun h => ⟨h, fun hc => nomatch hc⟩, fun h => h.1⟩
        | posInf =>
          simp only [rf, TINT_PRO_00037_realRep, hfy, not_true_eq_false, and_false, iff_false]
          exact not_lt_of_ge (le_of_not_gt ha)
        | negInf =>
          simp only [rf, TINT_PRO_00037_realRep, hfy]
          exact ⟨fun h => (not_lt_of_ge (le_of_not_gt ha) h).elim, fun h => (nomatch h.1)⟩
    have hInfP : { y : Fin n → ℝ | f y = .posInf } ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
      have heq : { y : Fin n → ℝ | f y = .posInf } =
          (⋃ m : ℕ, { y | TINT_DEF_00015_ExtReal.finite (m : ℝ) < f y }ᶜ)ᶜ := by
        ext y; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_not]
        cases f y with
        | posInf => simp only [true_iff]; intro m; exact trivial
        | negInf => simp only [reduceCtorEq, false_iff, not_forall]; exact ⟨0, by simp⟩
        | finite t => simp only [reduceCtorEq, false_iff, not_forall]; obtain ⟨m, hm⟩ := exists_nat_gt t; exact ⟨m, not_lt_of_ge (le_of_lt hm)⟩
      rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).compl_mem
        ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun m => (TINT_DEF_00022_lebesgueSigma n).compl_mem (hf.1 m))
    have hInfN : { y : Fin n → ℝ | f y = .negInf } ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
      have heq : { y : Fin n → ℝ | f y = .negInf } =
          (⋃ m : ℕ, { y | TINT_DEF_00015_ExtReal.finite (-(m : ℝ)) < f y })ᶜ := by
        ext y; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        cases f y with
        | negInf => simp only [true_iff]; intro m; exact not_lt_of_ge (by trivial)
        | posInf => simp only [reduceCtorEq, false_iff, not_forall]; exact ⟨0, not_not.mpr trivial⟩
        | finite t => simp only [reduceCtorEq, false_iff, not_forall]; obtain ⟨m, hm⟩ := exists_nat_gt (-t); exact ⟨m, not_not.mpr (by show -(m : ℝ) < t; linarith)⟩
      rw [heq]; exact (TINT_DEF_00022_lebesgueSigma n).compl_mem
        ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun m => hf.1 (-(m : ℝ)))
    rw [hpos]; split_ifs
    · exact (TINT_DEF_00022_lebesgueSigma n).union_mem ((TINT_DEF_00022_lebesgueSigma n).union_mem (hf.1 a) hInfP) hInfN
    · exact (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (hf.1 a) hInfP
  -- Cota débil por truncación en `α/2`
  have hweak_trunc : ∀ α : ℝ, 0 < α →
      μ { x | ofReal α < TINT_DEF_00040_hlMaximal f x } ≤
        ofReal (2 * (3 : ℝ) ^ n / α) *
          TINT_DEF_00026_nnIntegralOn μ { y | α / 2 < |rf y| } (fun y => ofReal |rf y|) := by
    intro α hα
    let Aα := { y : Fin n → ℝ | α / 2 < |rf y| }
    have hAα_m : Aα ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
      have h := nnMeasurable_extAbs hrf_m (α / 2)
      convert h using 1; ext y; simp [Aα, extAbs, TINT_DEF_00015_NNExtReal.toExtReal]
    let f₁ : (Fin n → ℝ) → TINT_DEF_00015_ExtReal := fun y =>
      .finite (rf y * TINT_DEF_00024_indicator Aα y)
    let f₂ : (Fin n → ℝ) → TINT_DEF_00015_ExtReal := fun y =>
      .finite (rf y * TINT_DEF_00024_indicator Aαᶜ y)
    have hsum_eq : ∀ y, TINT_PRO_00037_realRep f₁ y + TINT_PRO_00037_realRep f₂ y = rf y := fun y => by
      by_cases hy : y ∈ Aα <;> simp [f₁, f₂, TINT_PRO_00037_realRep, extToReal, TINT_DEF_00024_indicator, hy]
    have hf₁_L1 : TINT_DEF_00034_InLp μ (.fin 1 le_rfl) f₁ := by
      refine ⟨fun a => ?_, ?_⟩
      · have heq : { y | TINT_DEF_00015_ExtReal.finite a < f₁ y } =
            if a < 0 then { y | TINT_DEF_00015_ExtReal.finite a < .finite (rf y) } ∪ Aαᶜ
            else { y | TINT_DEF_00015_ExtReal.finite a < .finite (rf y) } ∩ Aα := by
          ext y; split_ifs with ha
          · by_cases hy : y ∈ Aα <;> simp [f₁, TINT_DEF_00024_indicator, hy, ha]
          · by_cases hy : y ∈ Aα <;> simp [f₁, TINT_DEF_00024_indicator, hy, not_lt_of_ge (le_of_not_gt ha)]
        rw [heq]; split_ifs
        · exact (TINT_DEF_00022_lebesgueSigma n).union_mem (hrf_m a) ((TINT_DEF_00022_lebesgueSigma n).compl_mem hAα_m)
        · exact (TINT_DEF_00022_lebesgueSigma n).inter_mem (hrf_m a) hAα_m
      · unfold TINT_DEF_00034_lpNorm; simp only [nnPow_one_right, one_div_one]
        have hle : ∀ y, extAbs (f₁ y) ≤
            ofReal (TINT_LEM_00011_rpow (2 / α) (p - 1)) * TINT_DEF_00034_nnPow (extAbs (f y)) p hp_pos := fun y => by
          by_cases hy : y ∈ Aα
          · have hgt : α / 2 < |rf y| := hy
            have hrp : 1 ≤ TINT_LEM_00011_rpow (2 * |rf y| / α) (p - 1) := by
              have h1lt : 1 < 2 * |rf y| / α := by rw [lt_div_iff₀ hα]; linarith
              have := le_of_lt (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (p - 1) hp1_pos (Set.mem_Ici.mpr zero_le_one)
                (Set.mem_Ici.mpr (by linarith)) h1lt)
              have h1p : TINT_LEM_00011_rpow 1 (p - 1) = 1 := rpow_one_left_local (p - 1)
              linarith
            have hfac : |rf y| ≤ TINT_LEM_00011_rpow (2 / α) (p - 1) * TINT_LEM_00011_rpow |rf y| p := by
              have hmul_r := TINT_LEM_00011_rpow_properties.2.2.1 (2 / α) |rf y| (p - 1) (by positivity) (abs_nonneg _) hp1_pos
              rw [show 2 / α * |rf y| = 2 * |rf y| / α by ring] at hmul_r
              have hadd_p : |rf y| * TINT_LEM_00011_rpow |rf y| (p - 1) = TINT_LEM_00011_rpow |rf y| p := by
                have hadd_r := TINT_LEM_00011_rpow_properties.2.2.2.1 |rf y| 1 (p - 1) (by linarith)
                have hr1' : TINT_LEM_00011_rpow |rf y| 1 = |rf y| := rpow_one_right_local (by linarith)
                rw [show 1 + (p - 1) = p by ring, hr1'] at hadd_r
                exact hadd_r.symm
              rw [← hadd_p]
              calc |rf y| = 1 * |rf y| := (one_mul _).symm
                _ ≤ TINT_LEM_00011_rpow (2 * |rf y| / α) (p - 1) * |rf y| :=
                    mul_le_mul_of_nonneg_right hrp (abs_nonneg _)
                _ = (TINT_LEM_00011_rpow (2 / α) (p - 1) * TINT_LEM_00011_rpow |rf y| (p - 1)) * |rf y| := by rw [hmul_r]
                _ = TINT_LEM_00011_rpow (2 / α) (p - 1) * (|rf y| * TINT_LEM_00011_rpow |rf y| (p - 1)) := by ring
            have hle_rf : ofReal |rf y| ≤ extAbs (f y) := by
              cases hfy : f y with
              | posInf => exact trivial
              | negInf => exact trivial
              | finite t => simp only [rf, TINT_PRO_00037_realRep, extToReal, extAbs, hfy, ofReal_of_nonneg (abs_nonneg t), le_rfl]
            have hf1_abs : extAbs (f₁ y) = ofReal |rf y| := by
              simp only [f₁, TINT_DEF_00024_indicator, if_pos hy, mul_one, extAbs, ofReal_of_nonneg (abs_nonneg _)]
            rw [hf1_abs]
            refine le_trans ?_ (nn_mul_mono_right (nnPow_mono hp_pos hle_rf))
            have hpow_val : TINT_DEF_00034_nnPow (ofReal |rf y|) p hp_pos = ofReal (TINT_LEM_00011_rpow |rf y| p) := by
              unfold TINT_DEF_00034_nnPow
              rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_local _ _)]
            rw [hpow_val, ofReal_mul_nn (rpow_nonneg_local _ _) (rpow_nonneg_local _ _),
                ofReal_of_nonneg (abs_nonneg _),
                ofReal_of_nonneg (mul_nonneg (rpow_nonneg_local _ _) (rpow_nonneg_local _ _))]
            exact hfac
          · simp only [f₁, TINT_DEF_00024_indicator, if_neg hy, mul_zero, extAbs, abs_zero]
            exact TINT_DEF_00015_NNExtReal.zero_le _
        have hint := (TINT_PRO_00032_mono_homog_null μ _ _).1 hle
        rw [(TINT_PRO_00032_mono_homog_null μ (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp_pos) (fun _ => 0)).2.2.1 _ (rpow_nonneg_local _ _)] at hint
        obtain ⟨rl, hrl0, hrl⟩ := (lt_posInf_iff_exists_finite _).mp hlp_fin
        rw [hrl, ← ofReal_of_nonneg hrl0, ofReal_mul_nn (rpow_nonneg_local _ _) hrl0] at hint
        exact lt_of_le_of_lt hint (by rw [ofReal_of_nonneg (mul_nonneg (rpow_nonneg_local _ _) hrl0)]; trivial)
    have hf₂_LInf : TINT_DEF_00034_InLInf μ f₂ := by
      have hf₂_m : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma n) f₂ := fun a => by
        have heq : { y | TINT_DEF_00015_ExtReal.finite a < f₂ y } =
            if a < 0 then { y | TINT_DEF_00015_ExtReal.finite a < .finite (rf y) } ∪ Aα
            else { y | TINT_DEF_00015_ExtReal.finite a < .finite (rf y) } ∩ Aαᶜ := by
          ext y; split_ifs with ha
          · by_cases hy : y ∈ Aα <;> simp [f₂, TINT_DEF_00024_indicator, hy, ha]
          · by_cases hy : y ∈ Aα <;> simp [f₂, TINT_DEF_00024_indicator, hy, not_lt_of_ge (le_of_not_gt ha)]
        rw [heq]; split_ifs
        · exact (TINT_DEF_00022_lebesgueSigma n).union_mem (hrf_m a) hAα_m
        · exact (TINT_DEF_00022_lebesgueSigma n).inter_mem (hrf_m a) ((TINT_DEF_00022_lebesgueSigma n).compl_mem hAα_m)
      have hbd : TINT_DEF_00034_essSup μ f₂ ≤ ofReal (α / 2) := by
        rw [ofReal_of_nonneg (by linarith : 0 ≤ α / 2)]
        exact TINT_PRO_00037_essSup_le_of_ae_bound μ hf₂_m (by linarith)
          ⟨∅, (TINT_DEF_00022_lebesgueSigma n).empty_mem, μ.empty, fun y _ => by
            by_cases hy : y ∈ Aα
            · simp only [f₂, TINT_DEF_00024_indicator, Set.mem_compl_iff, if_neg (not_not.mpr hy),
                mul_zero, extAbs, abs_zero]
              show 0 ≤ α / 2; linarith
            · simp only [f₂, TINT_DEF_00024_indicator, Set.mem_compl_iff, if_pos hy,
                mul_one, extAbs]
              show |rf y| ≤ α / 2; exact le_of_not_gt hy⟩
      exact ⟨hf₂_m, lt_of_le_of_lt hbd (by rw [ofReal_of_nonneg (by linarith)]; trivial)⟩
    have hf₁_loc : TINT_DEF_00040_InL1Loc f₁ := ⟨hf₁_L1.1, fun N =>
      lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => by
        by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
          exact le_rfl
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, TINT_DEF_00015_NNExtReal.zero_le])
        (by have h := hf₁_L1.2; unfold TINT_DEF_00034_lpNorm at h; simpa [nnPow_one_right, one_div_one] using h)⟩
    have hf₂_loc : TINT_DEF_00040_InL1Loc f₂ := ⟨hf₂_LInf.1, fun N => by
      have hle : TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) (fun y => extAbs (f₂ y)) ≤
          ofReal (α / 2) * μ (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) := by
        rw [← nnIntegralOn_const_le μ ((TINT_PRO_00048_ball_volume_and_doubling hn).1 0 _).1 (by linarith)]
        refine nnIntegralOn_mono_fun μ _ fun y _ => ?_
        by_cases hy : y ∈ Aα
        · simp only [f₂, TINT_DEF_00024_indicator, Set.mem_compl_iff, if_neg (not_not.mpr hy),
            mul_zero, extAbs, abs_zero, ofReal_of_nonneg (by linarith : 0 ≤ α / 2)]
          show 0 ≤ α / 2; linarith
        · simp only [f₂, TINT_DEF_00024_indicator, Set.mem_compl_iff, if_pos hy,
            mul_one, extAbs, ofReal_of_nonneg (by linarith : 0 ≤ α / 2)]
          show |rf y| ≤ α / 2; exact le_of_not_gt hy
      rw [(TINT_PRO_00048_ball_volume_and_doubling hn).2.2.1 0 _ (by positivity),
          ofReal_mul_nn (by linarith) (mul_nonneg (le_of_lt (TINT_PRO_00048_ball_volume_and_doubling hn).2.1.2.2) (by positivity))] at hle
      exact lt_of_le_of_lt hle (by rw [ofReal_of_nonneg (mul_nonneg (by linarith) (mul_nonneg (le_of_lt (TINT_PRO_00048_ball_volume_and_doubling hn).2.1.2.2) (by positivity)))]; trivial)⟩
    have hM_sub : ∀ x, TINT_DEF_00040_hlMaximal f x ≤
        TINT_DEF_00040_hlMaximal f₁ x + ofReal (α / 2) := fun x => by
      have heq_f : TINT_DEF_00040_hlMaximal f x =
          TINT_DEF_00040_hlMaximal (fun y => .finite (TINT_PRO_00037_realRep f₁ y + TINT_PRO_00037_realRep f₂ y)) x := by
        refine (TINT_PRO_00044_maximal_sublinear_homog_ae hn hloc ⟨hrf_m, fun N => by
          obtain ⟨E, hEm, hE0, hEc⟩ := hf_ae
          have h := hloc.2 N
          have heq : TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) (fun y => extAbs (.finite (rf y))) =
              TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)) (fun y => extAbs (f y)) :=
            (TINT_PRO_00032_ae_invariance μ).2 ⟨E, hEm, hE0, fun y hy => by
              have hy' := hEc y hy
              dsimp only; rw [hy']
              simp only [rf, extAbs, ofReal_of_nonneg (abs_nonneg _)]⟩
          have hfn : (fun y => extAbs (.finite (TINT_PRO_00037_realRep f₁ y + TINT_PRO_00037_realRep f₂ y))) =
              fun y => extAbs (.finite (rf y)) := funext fun y => by rw [hsum_eq]
          rw [show (fun x => extAbs (.finite (TINT_PRO_00037_realRep f₁ x + TINT_PRO_00037_realRep f₂ x))) =
            fun x => extAbs (.finite (rf x)) from hfn] at *
          rwa [heq]⟩).2.2 _ (by
            obtain ⟨E, hEm, hE0, hEc⟩ := hf_ae
            exact ⟨E, hEm, hE0, fun y hy => by
              dsimp only; rw [hsum_eq]
              cases hfy : f y with
              | finite t => simp only [rf, TINT_PRO_00037_realRep, extToReal, hfy]
              | posInf => have := hEc y hy; dsimp only at this; rw [hfy] at this; exact (nomatch this)
              | negInf => have := hEc y hy; dsimp only at this; rw [hfy] at this; exact (nomatch this)⟩) x
      rw [heq_f]
      have h2 := (TINT_PRO_00044_maximal_sublinear_homog_ae hn hf₁_loc hf₂_loc).2.1 x
      have hbd2 : TINT_DEF_00040_hlMaximal f₂ x ≤ ofReal (α / 2) := by
        refine le_trans ((TINT_PRO_00044_maximal_LInf_bound hn hf₂_LInf).1 x) ?_
        change TINT_DEF_00034_essSup μ f₂ ≤ ofReal (α / 2)
        rw [ofReal_of_nonneg (by linarith : 0 ≤ α / 2)]
        exact TINT_PRO_00037_essSup_le_of_ae_bound μ hf₂_LInf.1 (by linarith)
          ⟨∅, (TINT_DEF_00022_lebesgueSigma n).empty_mem, μ.empty, fun y _ => by
            by_cases hy : y ∈ Aα
            · simp only [f₂, TINT_DEF_00024_indicator, Set.mem_compl_iff, if_neg (not_not.mpr hy),
                mul_zero, extAbs, abs_zero]
              show 0 ≤ α / 2; linarith
            · simp only [f₂, TINT_DEF_00024_indicator, Set.mem_compl_iff, if_pos hy,
                mul_one, extAbs]
              show |rf y| ≤ α / 2; exact le_of_not_gt hy⟩
      exact le_trans h2 (nn_add_le_add le_rfl hbd2)
    have hset_sub : { x | ofReal α < TINT_DEF_00040_hlMaximal f x } ⊆
        { x | ofReal (α / 2) < TINT_DEF_00040_hlMaximal f₁ x } := fun x hx => by
      have h1 := lt_of_lt_of_le hx (hM_sub x)
      cases hval : TINT_DEF_00040_hlMaximal f₁ x with
      | posInf =>
        have hlt_inf : ofReal (α / 2) < TINT_DEF_00040_hlMaximal f₁ x := by
          rw [ofReal_of_nonneg (by linarith), hval]; trivial
        exact hlt_inf
      | finite r _ =>
        change ofReal (α / 2) < TINT_DEF_00040_hlMaximal f₁ x
        rw [hval] at h1 ⊢
        rw [ofReal_of_nonneg (le_of_lt hα)] at h1
        rw [ofReal_of_nonneg (by linarith : 0 ≤ α / 2)] at h1 ⊢
        show α / 2 < r; linarith [show α < r + α / 2 from h1]
    have hmeas1 : { x | ofReal α < TINT_DEF_00040_hlMaximal f x } ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n ((TINT_PRO_00044_maximal_open_superlevel_and_borel hn hloc).2.2.2.1 α |> fun h => by
        convert h using 1; ext x; simp only [Set.mem_setOf_eq]
        cases TINT_DEF_00040_hlMaximal f x with
        | posInf =>
          rw [ofReal_of_nonneg (le_of_lt hα)]
          exact ⟨fun _ => trivial, fun _ => trivial⟩
        | finite r _ => rw [ofReal_of_nonneg (le_of_lt hα)]; rfl)
    have hmeas2 : { x | ofReal (α / 2) < TINT_DEF_00040_hlMaximal f₁ x } ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n ((TINT_PRO_00044_maximal_open_superlevel_and_borel hn hf₁_loc).2.2.2.1 (α / 2) |> fun h => by
        convert h using 1; ext x; cases hM : TINT_DEF_00040_hlMaximal f₁ x with
        | posInf =>
          simp only [Set.mem_setOf_eq, hM, ofReal_of_nonneg (by linarith : 0 ≤ α / 2), TINT_DEF_00015_NNExtReal.toExtReal]
          exact ⟨fun _ => trivial, fun _ => trivial⟩
        | finite r _ =>
          simp only [Set.mem_setOf_eq, hM, ofReal_of_nonneg (by linarith : 0 ≤ α / 2), TINT_DEF_00015_NNExtReal.toExtReal]; rfl)
    have hweak := TINT_THM_00050_weak_1_1_maximal hn hf₁_L1 (show 0 < α / 2 by linarith)
    have hcoef : (3 : ℝ) ^ n / (α / 2) = 2 * (3 : ℝ) ^ n / α := by ring
    have hf1_int : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f₁ y)) =
        TINT_DEF_00026_nnIntegralOn μ Aα (fun y => ofReal |rf y|) := by
      unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext y
      by_cases hy : y ∈ Aα
      · simp only [f₁, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hy, mul_one, extAbs, ofReal_of_nonneg (abs_nonneg _)]
      · simp only [f₁, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, extAbs, abs_zero]; rfl
    rw [hcoef, hf1_int] at hweak
    exact le_trans (TINT_PRO_00026_mono_and_sdiff μ hmeas1 hmeas2 hset_sub).2.1 hweak
  -- Aplicar `TINT-PRO-00045` (layer-cake) y Tonelli
  have hlc := (TINT_PRO_00045_layer_cake μ hμ_sf hM_m hp_pos).2
  let K : (Fin n → ℝ) × ℝ → TINT_DEF_00015_NNExtReal := fun z =>
    if 0 < z.2 ∧ z.2 < 2 * |rf z.1| then
      ofReal (TINT_LEM_00011_rpow z.2 (p - 2)) * ofReal |rf z.1|
    else 0
  have hSK_m : { z : (Fin n → ℝ) × ℝ | 0 < z.2 ∧ z.2 < 2 * |rf z.1| } ∈
      (TINT_DEF_00031_productSigma (TINT_DEF_00022_lebesgueSigma n) TINT_DEF_00022_lebesgueSigma1D).sets := by
    let prodS := TINT_DEF_00031_productSigma (TINT_DEF_00022_lebesgueSigma n) TINT_DEF_00022_lebesgueSigma1D
    have heq : { z : (Fin n → ℝ) × ℝ | 0 < z.2 ∧ z.2 < 2 * |rf z.1| } =
        ⋃ q : { q : ℚ // 0 < q }, { y | (q.1 : ℝ) < 2 * |rf y| } ×ˢ Set.Ioo (0 : ℝ) (q.1 : ℝ) := by
      ext ⟨y, α⟩; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioo]; constructor
      · rintro ⟨hα, hlt⟩; obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        exact ⟨⟨q, by exact_mod_cast lt_trans hα hq1⟩, hq2, hα, hq1⟩
      · rintro ⟨_, hq2, hα, hq1⟩; exact ⟨hα, lt_trans hq1 hq2⟩
    rw [heq]
    obtain ⟨enum, henum⟩ := (Set.countable_univ : (Set.univ : Set { q : ℚ // 0 < q }).Countable).exists_eq_range
      ⟨⟨1, by norm_num⟩, Set.mem_univ _⟩
    have hEq2 : (⋃ q : { q : ℚ // 0 < q }, { y | (q.1 : ℝ) < 2 * |rf y| } ×ˢ Set.Ioo (0 : ℝ) (q.1 : ℝ)) =
        ⋃ k : ℕ, { y | ((enum k).1 : ℝ) < 2 * |rf y| } ×ˢ Set.Ioo (0 : ℝ) ((enum k).1 : ℝ) := by
      ext z; simp only [Set.mem_iUnion]; constructor
      · rintro ⟨q, hq⟩; obtain ⟨k, rfl⟩ := henum ▸ Set.mem_univ q; exact ⟨k, hq⟩
      · rintro ⟨k, hk⟩; exact ⟨enum k, hk⟩
    rw [hEq2]
    refine prodS.iUnion_mem _ fun k => rect_mem_productSigma ?_ (lebesgue1D_Ioo_mem _ _)
    have heqA : { y | ((enum k).1 : ℝ) < 2 * |rf y| } =
        { y | TINT_DEF_00015_ExtReal.finite (((enum k).1 : ℝ) / 2) < (extAbs (.finite (rf y))).toExtReal } := by
      ext y; simp [extAbs, TINT_DEF_00015_NNExtReal.toExtReal]; constructor <;> intro h <;> linarith
    rw [heqA]; exact nnMeasurable_extAbs hrf_m _
  have hK_m : TINT_DEF_00023_NNMeasurable
      (TINT_DEF_00031_productSigma (TINT_DEF_00022_lebesgueSigma n) TINT_DEF_00022_lebesgueSigma1D) K := by
    have heq : K = fun z =>
        ((if 0 < z.2 then ofReal (TINT_LEM_00011_rpow z.2 (p - 2)) else 0) * ofReal |rf z.1|) *
        TINT_DEF_00024_nnIndicator { z | 0 < z.2 ∧ z.2 < 2 * |rf z.1| } z := by
      funext ⟨y, α⟩; by_cases h : 0 < α ∧ α < 2 * |rf y|
      · simp [K, TINT_DEF_00024_nnIndicator, h]
      · simp [K, TINT_DEF_00024_nnIndicator, h]
    rw [heq]
    refine nnMeasurable_mul (nnMeasurable_mul ?_ ?_) (nnMeasurable_nnIndicator_of_mem hSK_m)
    · intro a
      have hsub : { z : (Fin n → ℝ) × ℝ | TINT_DEF_00015_ExtReal.finite a <
          (if 0 < z.2 then ofReal (TINT_LEM_00011_rpow z.2 (p - 2)) else 0).toExtReal } =
          Set.univ ×ˢ { α : ℝ | TINT_DEF_00015_ExtReal.finite a <
            (if 0 < α then ofReal (TINT_LEM_00011_rpow α (p - 2)) else 0).toExtReal } := by
        ext ⟨y, α⟩; simp
      rw [hsub]; refine rect_mem_productSigma (TINT_DEF_00022_lebesgueSigma n).univ_mem ?_
      by_cases ha : a < 0
      · have hU : { α : ℝ | TINT_DEF_00015_ExtReal.finite a <
            (if 0 < α then ofReal (TINT_LEM_00011_rpow α (p - 2)) else 0).toExtReal } = Set.univ := by
          ext α; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          split_ifs with hα
          · rw [ofReal_of_nonneg (rpow_nonneg_local α (p - 2))]; show a < _; linarith [rpow_nonneg_local α (p - 2)]
          · show a < 0; exact ha
        rw [hU]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
      · have hcont : ContinuousOn (fun α : ℝ => TINT_LEM_00011_rpow α (p - 2)) (Set.Ioi 0) := fun α hα =>
          (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 α (p - 2) hα).continuousAt.continuousWithinAt
        have hopen : IsOpen { α : ℝ | 0 < α ∧ a < TINT_LEM_00011_rpow α (p - 2) } :=
          hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
        have hEq : { α : ℝ | TINT_DEF_00015_ExtReal.finite a <
            (if 0 < α then ofReal (TINT_LEM_00011_rpow α (p - 2)) else 0).toExtReal } =
            { α : ℝ | 0 < α ∧ a < TINT_LEM_00011_rpow α (p - 2) } := by
          ext α; by_cases hα : 0 < α
          · simp only [Set.mem_setOf_eq, if_pos hα, ofReal_of_nonneg (rpow_nonneg_local α (p - 2))]
            exact ⟨fun h => ⟨hα, h⟩, fun h => h.2⟩
          · simp only [Set.mem_setOf_eq, if_neg hα]; exact ⟨fun h => (not_lt_of_ge (le_of_not_gt ha) h).elim, fun h => (hα h.1).elim⟩
        rw [hEq]
        exact lebesgue1D_open_mem hopen
    · intro a
      have hsub : { z : (Fin n → ℝ) × ℝ | TINT_DEF_00015_ExtReal.finite a < (ofReal |rf z.1|).toExtReal } =
          { y | TINT_DEF_00015_ExtReal.finite a < (extAbs (.finite (rf y))).toExtReal } ×ˢ Set.univ := by
        ext ⟨y, α⟩; simp [extAbs, TINT_DEF_00015_NNExtReal.toExtReal]
      rw [hsub]; exact rect_mem_productSigma (nnMeasurable_extAbs hrf_m a) TINT_DEF_00022_lebesgueSigma1D.univ_mem
  have hTon := TINT_THM_00037_tonelli μ TINT_DEF_00022_lebesgueMeasure1D hμ_sf lebesgue1D_sigmaFinite hK_m
  -- Estimación final
  have hint_bound : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (TINT_DEF_00040_hlMaximal f x) p hp_pos) ≤
      ofReal (TINT_LEM_00011_rpow 2 p * (3 : ℝ) ^ n * p / (p - 1)) *
        TINT_DEF_00026_nnIntegral μ (fun y => TINT_DEF_00034_nnPow (extAbs (f y)) p hp_pos) := by
    rw [hlc]
    have hstep1 : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioi 0)
        (fun α => ofReal (TINT_LEM_00011_rpow α (p - 1)) * μ { x | ofReal α < TINT_DEF_00040_hlMaximal f x }) ≤
        ofReal (2 * (3 : ℝ) ^ n) *
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
            (fun α => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY K α)) := by
      have hpoint : ∀ α,
          (ofReal (TINT_LEM_00011_rpow α (p - 1)) * μ { x | ofReal α < TINT_DEF_00040_hlMaximal f x }) *
            TINT_DEF_00024_nnIndicator (Set.Ioi 0) α ≤
          ofReal (2 * (3 : ℝ) ^ n) * TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY K α) := fun α => by
        by_cases hα : 0 < α
        · simp only [TINT_DEF_00024_nnIndicator, Set.mem_Ioi, if_pos hα, mul_one]
          have hwk := hweak_trunc α hα
          have hsec_eq : TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY K α) =
              ofReal (TINT_LEM_00011_rpow α (p - 2)) *
                TINT_DEF_00026_nnIntegralOn μ { y | α / 2 < |rf y| } (fun y => ofReal |rf y|) := by
            unfold TINT_DEF_00026_nnIntegralOn
            rw [← (TINT_PRO_00032_mono_homog_null μ (fun y => ofReal |rf y| * TINT_DEF_00024_nnIndicator { y | α / 2 < |rf y| } y)
              (fun _ => 0)).2.2.1 (TINT_LEM_00011_rpow α (p - 2)) (rpow_nonneg_local α (p - 2))]
            congr 1; funext y
            by_cases hy : α / 2 < |rf y|
            · have hy2 : α < 2 * |rf y| := by linarith
              simp only [TINT_DEF_00031_funSectionY, K, Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator,
                if_pos (And.intro hα hy2), if_pos hy, mul_one]
            · have hy2 : ¬ α < 2 * |rf y| := by linarith
              simp only [TINT_DEF_00031_funSectionY, K, Set.mem_setOf_eq, TINT_DEF_00024_nnIndicator,
                if_neg (fun h : 0 < α ∧ α < 2 * |rf y| => hy2 h.2), if_neg hy, mul_zero]
          rw [hsec_eq, ← nn_mul_assoc, ofReal_mul_nn (by positivity) (rpow_nonneg_local α (p - 2))]
          have hpow_eq : TINT_LEM_00011_rpow α (p - 1) * (2 * (3 : ℝ) ^ n / α) =
              2 * (3 : ℝ) ^ n * TINT_LEM_00011_rpow α (p - 2) := by
            have hr1 : TINT_LEM_00011_rpow α (p - 1) = TINT_LEM_00011_rpow α (p - 2) * α := by
              rw [show p - 1 = (p - 2) + 1 by ring, TINT_LEM_00011_rpow_properties.2.2.2.1 α (p - 2) 1 hα]
              congr 1; unfold TINT_LEM_00011_rpow; rw [if_pos hα, one_mul, TINT_LEM_00011_ln_properties.1 α hα]
            rw [hr1]; field_simp [ne_of_gt hα]
          exact le_trans (nn_mul_mono_right hwk) (by
            rw [← nn_mul_assoc, ofReal_mul_nn (rpow_nonneg_local α (p - 1)) (by positivity), hpow_eq])
        · simp only [TINT_DEF_00024_nnIndicator, Set.mem_Ioi, if_neg hα, mul_zero, TINT_DEF_00015_NNExtReal.zero_le]
      calc TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioi 0) _
          ≤ TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun α => ofReal (2 * (3 : ℝ) ^ n) * TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY K α)) :=
            (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hpoint
        _ = ofReal (2 * (3 : ℝ) ^ n) *
              TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
                (fun α => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY K α)) :=
            (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
              (fun α => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY K α)) (fun _ => 0)).2.2.1 _ (by positivity)
    have hinner : ∀ y : Fin n → ℝ,
        TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00031_funSectionX K y) ≤
          ofReal (TINT_LEM_00011_rpow 2 (p - 1) / (p - 1)) * TINT_DEF_00034_nnPow (ofReal |rf y|) p hp_pos := fun y => by
      by_cases hy0 : |rf y| = 0
      · have hz : TINT_DEF_00031_funSectionX K y = fun _ => 0 := funext fun α => by
          unfold TINT_DEF_00031_funSectionX K; split_ifs with h
          · linarith [hy0, h.1, h.2]
          · rfl
        rw [hz, nnIntegral_zero_local TINT_DEF_00022_lebesgueMeasure1D]
        exact TINT_DEF_00015_NNExtReal.zero_le _
      · have hyp : 0 < |rf y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hy0)
        have h2p : 0 < 2 * |rf y| := by linarith
        have heq_f : TINT_DEF_00031_funSectionX K y =
            fun α => ofReal (|rf y| / (p - 1)) *
              (ofReal ((p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1)) *
                TINT_DEF_00024_nnIndicator (Set.Ioo 0 (2 * |rf y|)) α) := funext fun α => by
          by_cases hα : α ∈ Set.Ioo 0 (2 * |rf y|)
          · simp only [TINT_DEF_00031_funSectionX, K, TINT_DEF_00024_nnIndicator, if_pos hα,
              show (p - 1) - 1 = p - 2 by ring]
            rw [← nn_mul_assoc, ofReal_mul_nn (by positivity) (mul_nonneg (le_of_lt hp1_pos) (rpow_nonneg_local α (p - 2))),
                ofReal_mul_nn (rpow_nonneg_local α (p - 2)) (abs_nonneg _)]
            have h1 : TINT_LEM_00011_rpow α (p - 2) * |rf y| =
                |rf y| / (p - 1) * ((p - 1) * TINT_LEM_00011_rpow α (p - 2)) := by
              field_simp [ne_of_gt hp1_pos]
            rw [h1]
            exact (by simp only [Set.mem_Ioo] at hα; rw [if_pos hα, mul_one])
          · simp only [TINT_DEF_00031_funSectionX, K, TINT_DEF_00024_nnIndicator]
            by_cases h : 0 < α ∧ α < 2 * |rf y|
            · exact (hα h).elim
            · rw [if_neg h, if_neg (by simpa [Set.mem_Ioo] using h), mul_zero, mul_zero]
        -- Evaluar `∫_{(0, 2|rf y|)} (p-1) α^{p-2} dλ₁` con Beppo Levi y `nnIntegral_Ioo_rpow_deriv`
        let r0 := 2 * |rf y|
        let a_k : ℕ → ℝ := fun k => r0 / (2 * ((k + 2 : ℕ) : ℝ))
        let b_k : ℕ → ℝ := fun k => r0 * (1 - 1 / ((k + 2 : ℕ) : ℝ))
        have ha_pos : ∀ k, 0 < a_k k := fun k => by dsimp only [a_k]; positivity
        have hab_k : ∀ k, a_k k < b_k k := fun k => by
          dsimp only [a_k, b_k]
          have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
          have : 3 / (2 * ((k + 2 : ℕ) : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
          have heq : 1 / (2 * ((k + 2 : ℕ) : ℝ)) + 1 / ((k + 2 : ℕ) : ℝ) = 3 / (2 * ((k + 2 : ℕ) : ℝ)) := by field_simp; ring
          have : r0 * (1 / (2 * ((k + 2 : ℕ) : ℝ))) = r0 / (2 * ((k + 2 : ℕ) : ℝ)) := by ring
          nlinarith
        have hint_r0 : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo 0 r0)
            (fun α => ofReal ((p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1))) ≤
            ofReal (TINT_LEM_00011_rpow r0 (p - 1)) := by
          let fk : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun k α =>
            ofReal ((p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1)) *
              TINT_DEF_00024_nnIndicator (Set.Ioo (a_k k) (b_k k)) α
          have hfk_m : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fk k) := fun k => by
            refine nnMeasurable_mul (fun c => ?_) (nnMeasurable_nnIndicator_of_mem (lebesgue1D_Ioo_mem _ _))
            by_cases hc : c < 0
            · have : { α : ℝ | TINT_DEF_00015_ExtReal.finite c < (ofReal ((p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1))).toExtReal } = Set.univ := by
                ext α; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true,
                  ofReal_of_nonneg (mul_nonneg (le_of_lt hp1_pos) (rpow_nonneg_local α _))]
                show c < _; linarith [mul_nonneg (le_of_lt hp1_pos) (rpow_nonneg_local α ((p - 1) - 1))]
              rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
            · have hcont : ContinuousOn (fun α : ℝ => (p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1)) (Set.Ioi 0) := fun α hα =>
                (ContinuousAt.mul continuousAt_const
                  (TINT_LEM_00011_rpow_properties.2.2.2.2.2.1 α _ hα).continuousAt).continuousWithinAt
              have hopen : IsOpen { α : ℝ | 0 < α ∧ c < (p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1) } :=
                hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
              have : ({ α : ℝ | 0 < α ∧ c < (p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1) }) ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
                lebesgue1D_open_mem hopen
              have hEq : { α : ℝ | TINT_DEF_00015_ExtReal.finite c < (ofReal ((p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1))).toExtReal } =
                  { α : ℝ | 0 < α ∧ c < (p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1) } := by
                ext α; simp only [Set.mem_setOf_eq]
                have hnn : 0 ≤ (p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1) := mul_nonneg (le_of_lt hp1_pos) (rpow_nonneg_local α _)
                have hlt_eq : (TINT_DEF_00015_ExtReal.finite c < (ofReal ((p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1))).toExtReal) ↔
                    c < (p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1) := by
                  rw [ofReal_of_nonneg hnn]; rfl
                rw [hlt_eq]
                constructor
                · intro h; refine ⟨?_, h⟩
                  by_contra hn0; unfold TINT_LEM_00011_rpow at h; rw [if_neg hn0, mul_zero] at h
                  exact not_lt_of_ge (le_of_not_gt hc) h
                · exact fun h => h.2
              rw [hEq]; exact this
          have hfk_mono : ∀ k α, fk k α ≤ fk (k + 1) α := fun k α => by
            have ha_d : a_k (k + 1) ≤ a_k k := div_le_div_of_nonneg_left (le_of_lt h2p) (by positivity)
              (by exact_mod_cast (show 2 * (k + 2) ≤ 2 * (k + 3) by omega))
            have hb_i : b_k k ≤ b_k (k + 1) := by
              dsimp only [b_k]
              have : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) :=
                one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ (k + 2))
              nlinarith
            by_cases hα : α ∈ Set.Ioo (a_k k) (b_k k)
            · have hα' : α ∈ Set.Ioo (a_k (k + 1)) (b_k (k + 1)) := ⟨lt_of_le_of_lt ha_d hα.1, lt_of_lt_of_le hα.2 hb_i⟩
              simp only [fk, TINT_DEF_00024_nnIndicator, if_pos hα, if_pos hα', mul_one, le_rfl]
            · simp only [fk, TINT_DEF_00024_nnIndicator, if_neg hα, mul_zero, TINT_DEF_00015_NNExtReal.zero_le]
          have hsup_eq : nnSeqSup fk = fun α =>
              ofReal ((p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1)) * TINT_DEF_00024_nnIndicator (Set.Ioo 0 r0) α := funext fun α => by
            by_cases hα : α ∈ Set.Ioo 0 r0
            · obtain ⟨k₁, hk₁⟩ := exists_nat_gt (r0 / (2 * α))
              obtain ⟨k₂, hk₂⟩ := exists_nat_gt (r0 / (r0 - α))
              let k₀ := max k₁ k₂
              have hmem : α ∈ Set.Ioo (a_k k₀) (b_k k₀) :=
                ⟨by dsimp only [a_k]; rw [div_lt_iff₀ (by positivity)]
                    have h1 : r0 / (2 * α) < ((k₀ + 2 : ℕ) : ℝ) := lt_trans hk₁ (by exact_mod_cast (show k₁ < k₀ + 2 by omega))
                    have := (div_lt_iff₀ (by linarith [hα.1] : 0 < 2 * α)).mp h1; linarith,
                 by dsimp only [b_k]
                    have h2 : r0 / (r0 - α) < ((k₀ + 2 : ℕ) : ℝ) := lt_trans hk₂ (by exact_mod_cast (show k₂ < k₀ + 2 by omega))
                    have h3 : r0 / ((k₀ + 2 : ℕ) : ℝ) < r0 - α := by
                      rw [div_lt_iff₀ (by positivity)]
                      have := (div_lt_iff₀ (by linarith [hα.2] : 0 < r0 - α)).mp h2; linarith
                    have : r0 * (1 - 1 / ((k₀ + 2 : ℕ) : ℝ)) = r0 - r0 / ((k₀ + 2 : ℕ) : ℝ) := by ring
                    linarith⟩
              refine le_antisymm (nnSup_le ?_) (le_trans (by simp only [fk, TINT_DEF_00024_nnIndicator, if_pos hmem, if_pos hα, mul_one, le_rfl]) (le_nnSup ⟨k₀, rfl⟩))
              rintro _ ⟨k, rfl⟩
              by_cases hk : α ∈ Set.Ioo (a_k k) (b_k k)
              · simp only [fk, TINT_DEF_00024_nnIndicator, if_pos hk, if_pos hα, mul_one, le_rfl]
              · simp only [fk, TINT_DEF_00024_nnIndicator, if_neg hk, mul_zero, TINT_DEF_00015_NNExtReal.zero_le]
            · refine le_antisymm (nnSup_le ?_) (by simp only [TINT_DEF_00024_nnIndicator, if_neg hα, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _)
              rintro _ ⟨k, rfl⟩
              have hn' : α ∉ Set.Ioo (a_k k) (b_k k) := fun hk => hα
                ⟨lt_trans (ha_pos k) hk.1, lt_trans hk.2 (by
                  dsimp only [b_k]
                  have hpos : 0 < r0 / ((k + 2 : ℕ) : ℝ) := div_pos h2p (by positivity)
                  have hmul : r0 * (1 - 1 / ((k + 2 : ℕ) : ℝ)) = r0 - r0 / ((k + 2 : ℕ) : ℝ) := by ring
                  linarith)⟩
              simp only [fk, TINT_DEF_00024_nnIndicator, if_neg hn', mul_zero]
              exact TINT_DEF_00015_NNExtReal.zero_le _
          have hMCT := (TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D fk hfk_m hfk_mono).2
          rw [hsup_eq] at hMCT
          unfold TINT_DEF_00026_nnIntegralOn; rw [hMCT]
          refine nnSup_le ?_
          rintro _ ⟨k, rfl⟩
          change TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (a_k k) (b_k k))
            (fun α => ofReal ((p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1))) ≤ ofReal (TINT_LEM_00011_rpow r0 (p - 1))
          rw [nnIntegral_Ioo_rpow_deriv (ha_pos k) (hab_k k) hp1_pos]
          refine ofReal_mono_nn (sub_nonneg.mpr (le_of_lt
            (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (p - 1) hp1_pos
              (le_of_lt (ha_pos k)) (le_of_lt (lt_trans (ha_pos k) (hab_k k))) (hab_k k)))) ?_
          have h1 : TINT_LEM_00011_rpow (b_k k) (p - 1) ≤ TINT_LEM_00011_rpow r0 (p - 1) :=
            le_of_lt (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (p - 1) hp1_pos
              (le_of_lt (lt_trans (ha_pos k) (hab_k k))) (le_of_lt h2p)
              (by dsimp only [b_k]
                  have : 0 < r0 / ((k + 2 : ℕ) : ℝ) := div_pos h2p (by positivity)
                  have : r0 * (1 - 1 / ((k + 2 : ℕ) : ℝ)) = r0 - r0 / ((k + 2 : ℕ) : ℝ) := by ring
                  linarith))
          linarith [rpow_nonneg_local (a_k k) (p - 1)]
        rw [heq_f,
            (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
              (fun α => ofReal ((p - 1) * TINT_LEM_00011_rpow α ((p - 1) - 1)) *
                TINT_DEF_00024_nnIndicator (Set.Ioo 0 (2 * |rf y|)) α) (fun _ => 0)).2.2.1 _ (by positivity)]
        refine le_trans (nn_mul_mono_right hint_r0) ?_
        rw [ofReal_mul_nn (by positivity) (rpow_nonneg_local r0 (p - 1))]
        unfold TINT_DEF_00034_nnPow
        rw [ofReal_of_nonneg (abs_nonneg _)]
        change ofReal (|rf y| / (p - 1) * TINT_LEM_00011_rpow r0 (p - 1)) ≤
          ofReal (TINT_LEM_00011_rpow 2 (p - 1) / (p - 1)) * TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow |rf y| p) (rpow_nonneg_local _ _)
        rw [← ofReal_of_nonneg (rpow_nonneg_local |rf y| p),
            ofReal_mul_nn (div_nonneg (rpow_nonneg_local 2 (p - 1)) (le_of_lt hp1_pos)) (rpow_nonneg_local |rf y| p)]
        refine ofReal_mono_nn (mul_nonneg (by positivity) (rpow_nonneg_local r0 (p - 1))) (le_of_eq ?_)
        have hmul_r : TINT_LEM_00011_rpow r0 (p - 1) =
            TINT_LEM_00011_rpow 2 (p - 1) * TINT_LEM_00011_rpow |rf y| (p - 1) :=
          TINT_LEM_00011_rpow_properties.2.2.1 2 |rf y| (p - 1) (by norm_num) (le_of_lt hyp) hp1_pos
        have hadd_p : |rf y| * TINT_LEM_00011_rpow |rf y| (p - 1) = TINT_LEM_00011_rpow |rf y| p := by
          have hr1 : TINT_LEM_00011_rpow |rf y| 1 = |rf y| := rpow_one_right_local hyp
          have hadd_r := TINT_LEM_00011_rpow_properties.2.2.2.1 |rf y| 1 (p - 1) hyp
          rw [show 1 + (p - 1) = p by ring, hr1] at hadd_r
          exact hadd_r.symm
        rw [hmul_r]
        calc |rf y| / (p - 1) * (TINT_LEM_00011_rpow 2 (p - 1) * TINT_LEM_00011_rpow |rf y| (p - 1))
            = TINT_LEM_00011_rpow 2 (p - 1) / (p - 1) * (|rf y| * TINT_LEM_00011_rpow |rf y| (p - 1)) := by ring
          _ = TINT_LEM_00011_rpow 2 (p - 1) / (p - 1) * TINT_LEM_00011_rpow |rf y| p := by rw [hadd_p]
    calc ofReal p * TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioi 0) _
        ≤ ofReal p * (ofReal (2 * (3 : ℝ) ^ n) *
            TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
              (fun α => TINT_DEF_00026_nnIntegral μ (TINT_DEF_00031_funSectionY K α))) :=
          nn_mul_mono_right hstep1
      _ = ofReal (2 * (3 : ℝ) ^ n * p) *
            TINT_DEF_00026_nnIntegral μ (fun y =>
              TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00031_funSectionX K y)) := by
          rw [← hTon.2.2.2, hTon.2.2.1, ← nn_mul_assoc, ofReal_mul_nn (le_of_lt hp_pos) (by positivity)]
          congr 2; ring
      _ ≤ ofReal (TINT_LEM_00011_rpow 2 p * (3 : ℝ) ^ n * p / (p - 1)) *
            TINT_DEF_00026_nnIntegral μ (fun y => TINT_DEF_00034_nnPow (extAbs (f y)) p hp_pos) := by
          have h1 : TINT_DEF_00026_nnIntegral μ (fun y =>
              TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00031_funSectionX K y)) ≤
              ofReal (TINT_LEM_00011_rpow 2 (p - 1) / (p - 1)) *
                TINT_DEF_00026_nnIntegral μ (fun y => TINT_DEF_00034_nnPow (extAbs (f y)) p hp_pos) := by
            rw [← (TINT_PRO_00032_mono_homog_null μ (fun y => TINT_DEF_00034_nnPow (extAbs (f y)) p hp_pos) (fun _ => 0)).2.2.1 _ (by have := rpow_nonneg_local 2 (p - 1); positivity)]
            refine (TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => ?_
            refine le_trans (hinner y) ?_
            refine nn_mul_mono_right (nnPow_mono hp_pos ?_)
            cases hfy : f y with
            | posInf => exact trivial
            | negInf => exact trivial
            | finite t => simp only [rf, TINT_PRO_00037_realRep, extToReal, extAbs, hfy, ofReal_of_nonneg (abs_nonneg t)]; exact le_rfl
          refine le_trans (nn_mul_mono_right h1) ?_
          rw [← nn_mul_assoc, ofReal_mul_nn (by positivity) (by have := rpow_nonneg_local 2 (p - 1); positivity)]
          have h2p_eq : 2 * TINT_LEM_00011_rpow 2 (p - 1) = TINT_LEM_00011_rpow 2 p := by
            have hadd_r := TINT_LEM_00011_rpow_properties.2.2.2.1 2 1 (p - 1) (by norm_num)
            have h21 : TINT_LEM_00011_rpow 2 1 = 2 := rpow_one_right_local (by norm_num)
            rw [show 1 + (p - 1) = p by ring, h21] at hadd_r
            exact hadd_r.symm
          exact le_of_eq (congrArg (· * _) (congrArg ofReal (by rw [← h2p_eq]; ring)))
  have hnorm_le : TINT_DEF_00034_lpNorm μ (.fin p (le_of_lt hp)) (fun x => (TINT_DEF_00040_hlMaximal f x).toExtReal) ≤
      ofReal Cnp * TINT_DEF_00034_lpNorm μ (.fin p (le_of_lt hp)) f := by
    unfold TINT_DEF_00034_lpNorm
    have heq_abs : (fun x => extAbs (TINT_DEF_00040_hlMaximal f x).toExtReal) = TINT_DEF_00040_hlMaximal f := by
      funext x; cases hM : TINT_DEF_00040_hlMaximal f x with
      | posInf => rfl
      | finite r hr =>
        change TINT_DEF_00015_NNExtReal.finite |r| (abs_nonneg r) = .finite r hr
        rw [← ofReal_of_nonneg (abs_nonneg r), ← ofReal_of_nonneg hr, abs_of_nonneg hr]
    dsimp only
    rw [show (fun x => TINT_DEF_00034_nnPow (extAbs (TINT_DEF_00040_hlMaximal f x).toExtReal) p hp_pos) =
      fun x => TINT_DEF_00034_nnPow (TINT_DEF_00040_hlMaximal f x) p hp_pos from
      funext fun x => congrArg (fun v => TINT_DEF_00034_nnPow v p hp_pos) (congrFun heq_abs x)]
    calc TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (TINT_DEF_00040_hlMaximal f x) p hp_pos))
            (1 / p) (by positivity)
        ≤ TINT_DEF_00034_nnPow
            (ofReal (TINT_LEM_00011_rpow 2 p * (3 : ℝ) ^ n * p / (p - 1)) *
              TINT_DEF_00026_nnIntegral μ (fun y => TINT_DEF_00034_nnPow (extAbs (f y)) p hp_pos))
            (1 / p) (by positivity) := nnPow_mono (by positivity) hint_bound
      _ = ofReal Cnp * TINT_DEF_00034_nnPow
            (TINT_DEF_00026_nnIntegral μ (fun y => TINT_DEF_00034_nnPow (extAbs (f y)) p hp_pos))
            (1 / p) (by positivity) := by
          rw [nnPow_mul _ _ (by positivity)]; congr 1
          unfold TINT_DEF_00034_nnPow
          rw [ofReal_of_nonneg (by have := rpow_pos_of_pos_local (by norm_num : (0 : ℝ) < 2) p; positivity),
              ofReal_of_nonneg (le_of_lt hCnp_pos)]
  refine ⟨⟨fun a => TINT_THM_00025_borel_subset_lebesgue n
      ((TINT_PRO_00044_maximal_open_superlevel_and_borel hn hloc).2.2.2.1 a), ?_⟩, hnorm_le⟩
  refine lt_of_le_of_lt hnorm_le ?_
  obtain ⟨rf_n, hrf_n0, hrf_neq⟩ := (lt_posInf_iff_exists_finite _).mp hf.2
  rw [hrf_neq, ← ofReal_of_nonneg hrf_n0, ofReal_mul_nn (le_of_lt hCnp_pos) hrf_n0]; trivial

/-! ### `TINT-CEX-00024` — Cola inferior `c / ‖x‖₂^n` y no acotación fuerte `(1, 1)` -/

/-- `TINT-CEX-00024`: Para toda `f ∈ ℒ¹(ℝⁿ, λ_n)` que no sea nula `λ_n`-c.t.p., existen `c > 0`
y `R₀ > 0` tales que `c / ‖x‖₂^n ≤ Mf(x)` para todo `‖x‖₂ ≥ R₀`, y en consecuencia
`∫_{ℝⁿ} Mf dλ_n = +∞`. -/
theorem TINT_CEX_00024_maximal_lower_tail_and_not_L1 {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00034_InLp (TINT_DEF_00022_lebesgueMeasure n) (.fin 1 le_rfl) f)
    (hnonzero : ¬ TINT_DEF_00027_AlmostEverywhere (TINT_DEF_00022_lebesgueMeasure n) (fun y => f y = .finite 0)) :
    (∃ (c R₀ : ℝ), 0 < c ∧ 0 < R₀ ∧
      ∀ x : Fin n → ℝ, R₀ ≤ TINT_DEF_00039_euclidNorm x →
        ofReal (c / (TINT_DEF_00039_euclidNorm x) ^ n) ≤ TINT_DEF_00040_hlMaximal f x) ∧
    TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) (TINT_DEF_00040_hlMaximal f) = posInf := by
  classical
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  have hωp : 0 < TINT_PRO_00048_omegaN n := hb.2.1.2.2
  have hI_ne_zero : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) ≠ 0 := fun h0 => by
    have hae := ((TINT_PRO_00032_zero_and_finite_ae μ (nnMeasurable_extAbs hf.1)).1).mp h0
    apply hnonzero
    obtain ⟨N, hNm, hN0, hNcov⟩ := hae
    refine ⟨N, hNm, hN0, fun y hy => ?_⟩
    have hy0 := hNcov y hy
    cases hfy : f y with
    | finite r =>
      have hr0 : r = 0 := by
        have h1 : extAbs (f y) = 0 := hy0
        rw [hfy] at h1
        exact abs_eq_zero.mp (congrArg (fun x => match x with | .finite t _ => t | .posInf => 0) h1)
      dsimp only; rw [hfy]
      exact congrArg TINT_DEF_00015_ExtReal.finite hr0
    | posInf => simp [extAbs, hfy] at hy0
    | negInf => simp [extAbs, hfy] at hy0
  -- Aproximar `∫ |f|` desde abajo por `∫_{B(0, k+1)} |f|` con Beppo Levi
  have hmono_k : ∀ k y,
      extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((k + 1 : ℕ) : ℝ)) y ≤
      extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((k + 2 : ℕ) : ℝ)) y := by
    intro k y
    by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((k + 1 : ℕ) : ℝ)
    · have hy' : y ∈ TINT_DEF_00039_euclidBall 0 ((k + 2 : ℕ) : ℝ) := by
        show TINT_DEF_00039_euclidDist y 0 < ((k + 2 : ℕ) : ℝ)
        exact lt_trans (show TINT_DEF_00039_euclidDist y 0 < ((k + 1 : ℕ) : ℝ) from hy) (by exact_mod_cast Nat.lt_succ_self (k + 1))
      simp only [TINT_DEF_00024_nnIndicator, if_pos hy, if_pos hy', mul_one, le_rfl]
    · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, TINT_DEF_00015_NNExtReal.zero_le]
  have hsup_eq : nnSeqSup (fun k y =>
      extAbs (f y) * TINT_DEF_00024_nnIndicator (TINT_DEF_00039_euclidBall 0 ((k + 1 : ℕ) : ℝ)) y) =
      fun y => extAbs (f y) := funext fun y => by
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (TINT_DEF_00039_euclidNorm y)
    have hmem : y ∈ TINT_DEF_00039_euclidBall 0 ((k₀ + 1 : ℕ) : ℝ) := by
      show TINT_DEF_00039_euclidNorm (fun i => y i - 0) < ((k₀ + 1 : ℕ) : ℝ)
      have : (fun i => y i - 0) = y := by funext i; ring
      rw [this]; exact lt_trans hk₀ (by exact_mod_cast Nat.lt_succ_self k₀)
    refine le_antisymm (nnSup_le ?_)
      (le_trans (by simp only [TINT_DEF_00024_nnIndicator, if_pos hmem, mul_one, le_rfl]) (le_nnSup ⟨k₀, rfl⟩))
    rintro _ ⟨k, rfl⟩
    by_cases hky : y ∈ TINT_DEF_00039_euclidBall 0 ((k + 1 : ℕ) : ℝ)
    · simp only [TINT_DEF_00024_nnIndicator, if_pos hky, mul_one, le_rfl]
    · simp only [TINT_DEF_00024_nnIndicator, if_neg hky, mul_zero, TINT_DEF_00015_NNExtReal.zero_le]
  have hMCT := (TINT_THM_00029_monotone_convergence μ _
    (fun k => nnMeasurable_mul (nnMeasurable_extAbs hf.1)
      (nnMeasurable_nnIndicator_of_mem (hb.1 0 ((k + 1 : ℕ) : ℝ)).1)) hmono_k).2
  rw [hsup_eq] at hMCT
  have h0_lt : (0 : TINT_DEF_00015_NNExtReal) < TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) := by
    cases hval : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) with
    | posInf => trivial
    | finite r hr =>
      exact lt_of_le_of_ne hr fun h0 => hI_ne_zero (by rw [hval]; simp only [← h0])
  rw [hMCT] at h0_lt
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀_pos⟩ := exists_lt_of_lt_nnSup h0_lt
  let R₀ : ℝ := ((k₀ + 1 : ℕ) : ℝ)
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hIfin : TINT_DEF_00026_nnIntegral μ (fun y => extAbs (f y)) < posInf := by
    have h := hf.2; unfold TINT_DEF_00034_lpNorm at h
    simpa [nnPow_one_right, one_div_one] using h
  have hm₀_fin : TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall 0 R₀) (fun y => extAbs (f y)) < posInf :=
    lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => by
      by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 R₀ <;> simp [TINT_DEF_00024_nnIndicator, hy]) hIfin
  obtain ⟨m₀, hm₀_nn, hm₀_eq⟩ := (lt_posInf_iff_exists_finite _).mp hm₀_fin
  have hm₀_pos : 0 < m₀ := by
    change (0 : TINT_DEF_00015_NNExtReal) < TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall 0 R₀) (fun y => extAbs (f y)) at hk₀_pos
    rw [hm₀_eq] at hk₀_pos; exact hk₀_pos
  let c : ℝ := m₀ / ((2 : ℝ) ^ n * TINT_PRO_00048_omegaN n)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have htail : ∀ x : Fin n → ℝ, R₀ ≤ TINT_DEF_00039_euclidNorm x →
      ofReal (c / (TINT_DEF_00039_euclidNorm x) ^ n) ≤ TINT_DEF_00040_hlMaximal f x := fun x hx => by
    have hxp : 0 < TINT_DEF_00039_euclidNorm x := lt_of_lt_of_le hR₀_pos hx
    have hsub : TINT_DEF_00039_euclidBall 0 R₀ ⊆ TINT_DEF_00039_euclidBall x (2 * TINT_DEF_00039_euclidNorm x) := fun y hy => by
      show TINT_DEF_00039_euclidDist y x < 2 * TINT_DEF_00039_euclidNorm x
      have h1 : TINT_DEF_00039_euclidDist y 0 < R₀ := hy
      have h2 : TINT_DEF_00039_euclidDist 0 x = TINT_DEF_00039_euclidNorm x := by
        rw [euclidDist_comm]; unfold TINT_DEF_00039_euclidDist; congr 1; funext i; simp
      linarith [euclidDist_triangle y 0 x]
    have havg_ge : ofReal (c / (TINT_DEF_00039_euclidNorm x) ^ n) ≤
        TINT_DEF_00040_ballAvgAbs f x (2 * TINT_DEF_00039_euclidNorm x) := by
      unfold TINT_DEF_00040_ballAvgAbs; rw [if_pos (by linarith)]
      calc ofReal (c / (TINT_DEF_00039_euclidNorm x) ^ n)
          = ofReal (1 / (TINT_PRO_00048_omegaN n * (2 * TINT_DEF_00039_euclidNorm x) ^ n)) *
              TINT_DEF_00026_nnIntegralOn μ (TINT_DEF_00039_euclidBall 0 R₀) (fun y => extAbs (f y)) := by
            rw [hm₀_eq, ← ofReal_of_nonneg hm₀_nn, ofReal_mul_nn (by positivity) hm₀_nn]
            congr 1; dsimp only [c]
            have hωn : TINT_PRO_00048_omegaN n ≠ 0 := ne_of_gt hωp
            have hxn : TINT_DEF_00039_euclidNorm x ≠ 0 := ne_of_gt hxp
            rw [mul_pow]; field_simp
        _ ≤ _ := nn_mul_mono_right ((TINT_PRO_00032_mono_homog_null μ (fun y => extAbs (f y)) (fun y => extAbs (f y))).2.1 _ _ hsub)
    exact le_trans havg_ge (le_nnSup (A := { v | ∃ r : ℝ, 0 < r ∧ v = TINT_DEF_00040_ballAvgAbs f x r }) ⟨2 * TINT_DEF_00039_euclidNorm x, by linarith, rfl⟩)
  refine ⟨⟨c, R₀, hc_pos, hR₀_pos, htail⟩, ?_⟩
  -- Divergencia vía coronas diádicas `A_k = B(0, 2^(k+1) R₀) \ B(0, 2^k R₀)`
  let A : ℕ → Set (Fin n → ℝ) := fun k =>
    TINT_DEF_00039_euclidBall 0 ((2 : ℝ) ^ (k + 1) * R₀) \
    TINT_DEF_00039_euclidBall 0 ((2 : ℝ) ^ k * R₀)
  have hAm : ∀ k, A k ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun k =>
    (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (hb.1 0 _).1 (hb.1 0 _).1
  have hAdisj : Pairwise (Disjoint on A) := fun i j hij => by
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : TINT_DEF_00039_euclidDist x 0 < (2 : ℝ) ^ (i + 1) * R₀ := hxi.1
      have h2 : ¬ TINT_DEF_00039_euclidDist x 0 < (2 : ℝ) ^ j * R₀ := hxj.2
      have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_of_lt hlt)
      exact h2 (lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hpow (le_of_lt hR₀_pos)))
    · have h1 : TINT_DEF_00039_euclidDist x 0 < (2 : ℝ) ^ (j + 1) * R₀ := hxj.1
      have h2 : ¬ TINT_DEF_00039_euclidDist x 0 < (2 : ℝ) ^ i * R₀ := hxi.2
      have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_of_lt hgt)
      exact h2 (lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hpow (le_of_lt hR₀_pos)))
  have hloc : TINT_DEF_00040_InL1Loc f := ⟨hf.1, fun N =>
    lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => by
      by_cases hy : y ∈ TINT_DEF_00039_euclidBall 0 ((N + 1 : ℕ) : ℝ)
      · simp only [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one, le_rfl]
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero, TINT_DEF_00015_NNExtReal.zero_le]) hIfin⟩
  have hM_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) (TINT_DEF_00040_hlMaximal f) :=
    fun a => TINT_THM_00025_borel_subset_lebesgue n
      ((TINT_PRO_00044_maximal_open_superlevel_and_borel hn hloc).2.2.2.1 a)
  let κ : ℝ := c * TINT_PRO_00048_omegaN n * ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n
  have h2n_gt1 : (1 : ℝ) < (2 : ℝ) ^ n := by
    have : 1 < 2 ^ n := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; omega
    exact_mod_cast this
  have hκ_pos : 0 < κ := by dsimp only [κ]; exact div_pos (mul_pos (mul_pos hc_pos hωp) (by linarith)) (by positivity)
  have hA_int_ge : ∀ k : ℕ, ofReal κ ≤ TINT_DEF_00026_nnIntegralOn μ (A k) (TINT_DEF_00040_hlMaximal f) := fun k => by
    have hsub : (2 : ℝ) ^ k * R₀ ≤ (2 : ℝ) ^ (k + 1) * R₀ := by
      rw [pow_succ]; linarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k) hR₀_pos]
    have hAvol : μ (A k) = ofReal (TINT_PRO_00048_omegaN n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ k * R₀) ^ n) := by
      have hs := (TINT_PRO_00026_mono_and_sdiff μ (hb.1 0 ((2 : ℝ) ^ k * R₀)).1 (hb.1 0 ((2 : ℝ) ^ (k + 1) * R₀)).1
        (fun y hy => lt_of_lt_of_le hy hsub)).2.2
        (by rw [hb.2.2.1 0 _ (by positivity), ofReal_of_nonneg (mul_nonneg (le_of_lt hωp) (by positivity))]; trivial)
      change μ (TINT_DEF_00039_euclidBall 0 ((2 : ℝ) ^ (k + 1) * R₀) \ TINT_DEF_00039_euclidBall 0 ((2 : ℝ) ^ k * R₀)) = _
      rw [hs, hb.2.2.1 0 _ (by positivity), hb.2.2.1 0 _ (by positivity)]
      rw [ofReal_of_nonneg (mul_nonneg (le_of_lt hωp) (by positivity)),
          ofReal_of_nonneg (mul_nonneg (le_of_lt hωp) (by positivity)),
          ofReal_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt hωp) (by linarith)) (by positivity))]
      have heq_vol : TINT_PRO_00048_omegaN n * ((2 : ℝ) ^ (k + 1) * R₀) ^ n -
          TINT_PRO_00048_omegaN n * ((2 : ℝ) ^ k * R₀) ^ n =
          TINT_PRO_00048_omegaN n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ k * R₀) ^ n := by
        rw [show (2 : ℝ) ^ (k + 1) * R₀ = 2 * ((2 : ℝ) ^ k * R₀) by rw [pow_succ]; ring, mul_pow]
        ring
      unfold TINT_DEF_00015_NNExtReal.sub
      have hnn : 0 ≤ TINT_PRO_00048_omegaN n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ k * R₀) ^ n :=
        mul_nonneg (mul_nonneg (le_of_lt hωp) (by linarith)) (by positivity)
      simp only [heq_vol]
      rw [ofReal_of_nonneg hnn]
    have hlow : ∀ y ∈ A k, ofReal (c / ((2 : ℝ) ^ (k + 1) * R₀) ^ n) ≤ TINT_DEF_00040_hlMaximal f y := fun y hy => by
      have hgeR : R₀ ≤ TINT_DEF_00039_euclidNorm y := by
        have h1 : (2 : ℝ) ^ k * R₀ ≤ TINT_DEF_00039_euclidDist y 0 := le_of_not_gt hy.2
        have h2 : TINT_DEF_00039_euclidDist y 0 = TINT_DEF_00039_euclidNorm y := by
          unfold TINT_DEF_00039_euclidDist; congr 1; funext i; simp
        have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have hle_y : TINT_DEF_00039_euclidNorm y ≤ (2 : ℝ) ^ (k + 1) * R₀ := by
        have h1 : TINT_DEF_00039_euclidDist y 0 < (2 : ℝ) ^ (k + 1) * R₀ := hy.1
        have h2 : TINT_DEF_00039_euclidDist y 0 = TINT_DEF_00039_euclidNorm y := by
          unfold TINT_DEF_00039_euclidDist; congr 1; funext i; simp
        linarith
      refine le_trans ?_ (htail y hgeR)
      refine ofReal_mono_nn (by positivity) ?_
      exact div_le_div_of_nonneg_left (le_of_lt hc_pos) (pow_pos (lt_of_lt_of_le hR₀_pos hgeR) n)
        (pow_le_pow_left₀ (le_of_lt (lt_of_lt_of_le hR₀_pos hgeR)) hle_y n)
    calc ofReal κ
        = ofReal (c / ((2 : ℝ) ^ (k + 1) * R₀) ^ n) * μ (A k) := by
          rw [hAvol, ofReal_mul_nn (by positivity) (mul_nonneg (mul_nonneg (le_of_lt hωp) (by linarith)) (by positivity))]
          congr 1; dsimp only [κ]
          have h2np : (2 : ℝ) ^ n ≠ 0 := by positivity
          have hRnp : ((2 : ℝ) ^ k * R₀) ^ n ≠ 0 := by positivity
          rw [show (2 : ℝ) ^ (k + 1) * R₀ = 2 * ((2 : ℝ) ^ k * R₀) by rw [pow_succ]; ring, mul_pow]
          field_simp
      _ = TINT_DEF_00026_nnIntegralOn μ (A k) (fun _ => ofReal (c / ((2 : ℝ) ^ (k + 1) * R₀) ^ n)) :=
          (nnIntegralOn_const_le μ (hAm k) (by positivity)).symm
      _ ≤ TINT_DEF_00026_nnIntegralOn μ (A k) (TINT_DEF_00040_hlMaximal f) :=
          nnIntegralOn_mono_fun μ (A k) hlow
  have hser := (TINT_COR_00007_beppo_levi_series μ
    (fun k y => TINT_DEF_00040_hlMaximal f y * TINT_DEF_00024_nnIndicator (A k) y)
    (fun k => nnMeasurable_mul hM_m (nnMeasurable_nnIndicator_of_mem (hAm k)))).2
  have hsum_le_M : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00026_nnIntegralOn μ (A k) (TINT_DEF_00040_hlMaximal f)) ≤
      TINT_DEF_00026_nnIntegral μ (TINT_DEF_00040_hlMaximal f) := by
    change TINT_DEF_00016_extSeries (fun k => TINT_DEF_00026_nnIntegral μ _) ≤ _
    rw [← hser]
    refine (TINT_PRO_00032_mono_homog_null μ _ _).1 fun y => ?_
    by_cases hy : ∃ k, y ∈ A k
    · obtain ⟨k₀, hk₀⟩ := hy
      have hps_eq : ∀ N, k₀ ≤ N → TINT_DEF_00016_partialSum
          (fun k => TINT_DEF_00040_hlMaximal f y * TINT_DEF_00024_nnIndicator (A k) y) N =
          TINT_DEF_00040_hlMaximal f y := fun N hN => by
        unfold TINT_DEF_00016_partialSum
        rw [Finset.sum_eq_single k₀]
        · simp [TINT_DEF_00024_nnIndicator, hk₀]
        · intro j _ hj; have : y ∉ A j := fun h => Set.disjoint_left.mp (hAdisj hj) h hk₀
          simp [TINT_DEF_00024_nnIndicator, this]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))).elim
      refine nnSup_le ?_; rintro _ ⟨N, rfl⟩
      by_cases hN : k₀ ≤ N
      · rw [hps_eq N hN]
      · unfold TINT_DEF_00016_partialSum
        rw [Finset.sum_eq_zero fun j hj => by
          have : j ≠ k₀ := fun h => hN (h ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hj))
          have : y ∉ A j := fun h => Set.disjoint_left.mp (hAdisj this) h hk₀
          simp [TINT_DEF_00024_nnIndicator, this]]
        exact zero_le _
    · have h0 : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00040_hlMaximal f y * TINT_DEF_00024_nnIndicator (A k) y) = 0 := by
        refine le_antisymm (nnSup_le ?_) (zero_le _); rintro _ ⟨N, rfl⟩
        unfold TINT_DEF_00016_partialSum
        rw [Finset.sum_eq_zero fun j _ => by
          have : y ∉ A j := fun h => hy ⟨j, h⟩; simp [TINT_DEF_00024_nnIndicator, this]]
      rw [h0]; exact zero_le _
  have hge_all : ∀ N : ℕ, ofReal (((N + 1 : ℕ) : ℝ) * κ) ≤
      TINT_DEF_00026_nnIntegral μ (TINT_DEF_00040_hlMaximal f) := fun N => by
    refine le_trans ?_ (le_trans (le_nnSup (A := Set.range fun m => TINT_DEF_00016_partialSum _ m) ⟨N, rfl⟩) hsum_le_M)
    unfold TINT_DEF_00016_partialSum
    calc ofReal (((N + 1 : ℕ) : ℝ) * κ)
        = ∑ _k ∈ Finset.range (N + 1), ofReal κ := by
          clear * - hκ_pos
          induction N with
          | zero => simp [ofReal_of_nonneg (le_of_lt hκ_pos)]
          | succ N ih =>
            rw [Finset.sum_range_succ, ← ih]
            have hadd : ofReal (((N + 1 : ℕ) : ℝ) * κ) + ofReal κ = ofReal (((N + 1 : ℕ) : ℝ) * κ + κ) := by
              rw [ofReal_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hκ_pos)),
                  ofReal_of_nonneg (le_of_lt hκ_pos),
                  ofReal_of_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hκ_pos)) (le_of_lt hκ_pos))]
              rfl
            rw [hadd]
            exact congrArg ofReal (by push_cast; ring)
      _ ≤ ∑ k ∈ Finset.range (N + 1), TINT_DEF_00026_nnIntegralOn μ (A k) (TINT_DEF_00040_hlMaximal f) := by
          refine nn_finset_sum_le_sum _ fun k _ => hA_int_ge k
  cases hval : TINT_DEF_00026_nnIntegral μ (TINT_DEF_00040_hlMaximal f) with
  | posInf => rfl
  | finite R _ =>
    exfalso
    obtain ⟨N, hN⟩ := exists_nat_gt (R / κ)
    have h := hge_all N
    rw [hval, ofReal_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hκ_pos))] at h
    have h1 : R / κ < ((N + 1 : ℕ) : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
    have h2 : R < ((N + 1 : ℕ) : ℝ) * κ := by have := (div_lt_iff₀ hκ_pos).mp h1; linarith
    linarith [show ((N + 1 : ℕ) : ℝ) * κ ≤ R from h]

end TratadoIntegracion.Chapter9.HardyLittlewoodMaximal

