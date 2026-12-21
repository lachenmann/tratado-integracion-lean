import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter7.LinearLebesgue

/-!
# Capítulo 9, Sección 9.6 — El lema del sol naciente de F. Riesz (1932) y diferenciabilidad
  c.t.p. de funciones monótonas (Lebesgue 1904)

Certificación en nivel `lean-structural` sobre `ℝ` de los siete resultados de §9.6 de
`TINT-C09 v1.0.0` (100 % libre de elección plena y de elección dependiente, sin importar el
conjunto no medible del Capítulo 5 ni atajos externos):

- `TINT-DEF-00043` (`choice-use: none`): Los cuatro derivados de Dini y su caracterización
  de derivabilidad finita.
- `TINT-PRO-00046` (`choice-use: none`): Límites laterales, continuidad lateral de `f(·⁺)`,
  cota de suma de saltos e inyección explícita de `D_f` en `ℚ`.
- `TINT-LEM-00013` (`choice-use: none`): Lema del sol naciente de F. Riesz (1932) para funciones
  continuas.
- `TINT-PRO-00047` (`choice-use: none`): Lema del sol naciente bilateral para funciones no
  decrecientes (bisección determinista, sin elección).
- `TINT-THM-00053` (`choice-use: AC_omega`): Teorema de Lebesgue (1904) sobre diferenciabilidad
  c.t.p. e integrabilidad de `f'` con `∫_{[a, b]} f' dλ₁ ≤ f(b) - f(a)`.
- `TINT-COR-00019` (`choice-use: AC_omega`): Teorema de Fubini (1915) sobre derivación
  término a término de series de funciones monótonas.
- `TINT-CEX-00026` (`choice-use: AC_omega`): Serie de saltos sobre `ℚ ∩ (0, 1]` estrictamente
  creciente con derivada nula c.t.p. y desigualdad estricta `0 < 1`.
-/

namespace TratadoIntegracion.Chapter9.MonotoneDifferentiation

open Function
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter7.LinearLebesgue

/-! ### Auxiliares locales -/

private theorem ofReal_of_nonneg_md {r : ℝ} (hr : 0 ≤ r) :
    ofReal r = TINT_DEF_00015_NNExtReal.finite r hr :=
  ofReal_of_nonneg hr

private theorem ofReal_zero_md : ofReal 0 = 0 := by
  rw [ofReal_of_nonneg le_rfl]; rfl

private theorem ofReal_mul_md {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal a * ofReal b = ofReal (a * b) := by
  rw [ofReal_of_nonneg_md ha, ofReal_of_nonneg_md hb, ofReal_of_nonneg_md (mul_nonneg ha hb)]
  rfl

private theorem ofReal_mono_md {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ofReal a ≤ ofReal b := by
  rw [ofReal_of_nonneg_md ha, ofReal_of_nonneg_md (le_trans ha hab)]
  exact hab

private theorem ext_finite_lt_finite {a b : ℝ} :
    TINT_DEF_00015_ExtReal.finite a < .finite b ↔ a < b := Iff.rfl

private theorem ext_finite_le_finite {a b : ℝ} :
    TINT_DEF_00015_ExtReal.finite a ≤ .finite b ↔ a ≤ b := Iff.rfl

private theorem lebesgue1D_mem_iff_n1 {E : Set ℝ} :
    E ∈ TINT_DEF_00022_lebesgueSigma1D.sets ↔
      TINT_DEF_00022_embed1D '' E ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := by
  have himg_inter : ∀ A : Set ℝ, TINT_DEF_00022_embed1D '' (A ∩ E) =
      (TINT_DEF_00022_embed1D '' A) ∩ (TINT_DEF_00022_embed1D '' E) := fun A => by
    ext z; constructor
    · rintro ⟨x, ⟨hA, hE⟩, rfl⟩; exact ⟨⟨x, hA, rfl⟩, ⟨x, hE, rfl⟩⟩
    · rintro ⟨⟨x, hA, rfl⟩, ⟨y, hE, hy⟩⟩
      have hyx : y = x := congrFun hy 0
      exact ⟨x, ⟨hA, hyx ▸ hE⟩, rfl⟩
  have himg_diff : ∀ A : Set ℝ, TINT_DEF_00022_embed1D '' (A \ E) =
      (TINT_DEF_00022_embed1D '' A) \ (TINT_DEF_00022_embed1D '' E) := fun A => by
    ext z; constructor
    · rintro ⟨x, ⟨hA, hE⟩, rfl⟩
      exact ⟨⟨x, hA, rfl⟩, fun ⟨y, hyE, hy⟩ => by
        have hyx : y = x := congrFun hy 0
        exact hE (hyx ▸ hyE)⟩
    · rintro ⟨⟨x, hA, rfl⟩, hnot⟩; exact ⟨x, ⟨hA, fun hE => hnot ⟨x, hE, rfl⟩⟩, rfl⟩
  have hsurj : ∀ B : Set (Fin 1 → ℝ), TINT_DEF_00022_embed1D '' ((fun z : Fin 1 → ℝ => z 0) '' B) = B := fun B => by
    ext z; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      convert hw using 1; funext i; fin_cases i; rfl
    · intro hz; exact ⟨z 0, ⟨z, hz, rfl⟩, funext fun i => by fin_cases i; rfl⟩
  constructor
  · intro hE B
    have h := hE ((fun z : Fin 1 → ℝ => z 0) '' B)
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' _) =
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' _) +
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' _) at h
    rw [himg_inter, himg_diff, hsurj] at h; exact h
  · intro hE A
    have h := hE (TINT_DEF_00022_embed1D '' A)
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) =
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A ∩ E)) +
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A \ E))
    rw [himg_inter, himg_diff]; exact h

private theorem lebesgue1D_null_of_outer_zero {E : Set ℝ}
    (h0 : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' E) = 0) :
    E ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧ TINT_DEF_00022_lebesgueMeasure1D E = 0 := by
  have hmeas : TINT_DEF_00022_embed1D '' E ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := by
    intro A
    have hsplit : A = (A ∩ TINT_DEF_00022_embed1D '' E) ∪ (A \ TINT_DEF_00022_embed1D '' E) := by
      ext x; simp
    refine le_antisymm ?_ ?_
    · calc TINT_PRO_00027_lebesgueOuter 1 A
          = TINT_PRO_00027_lebesgueOuter 1 ((A ∩ TINT_DEF_00022_embed1D '' E) ∪ (A \ TINT_DEF_00022_embed1D '' E)) :=
            congrArg _ hsplit
        _ ≤ TINT_PRO_00027_lebesgueOuter 1 (A ∩ TINT_DEF_00022_embed1D '' E) +
            TINT_PRO_00027_lebesgueOuter 1 (A \ TINT_DEF_00022_embed1D '' E) :=
            (TINT_PRO_00027_lebesgueOuter 1).union_le _ _
    · have h1 : TINT_PRO_00027_lebesgueOuter 1 (A ∩ TINT_DEF_00022_embed1D '' E) = 0 :=
        le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono Set.inter_subset_right) (le_of_eq h0))
          (TINT_DEF_00015_NNExtReal.zero_le _)
      rw [h1, zero_add]
      exact (TINT_PRO_00027_lebesgueOuter 1).mono Set.sdiff_subset
  exact ⟨by
    intro A
    have himg : TINT_DEF_00022_embed1D '' (A ∩ E) =
        (TINT_DEF_00022_embed1D '' A) ∩ (TINT_DEF_00022_embed1D '' E) := by
      ext z; constructor
      · rintro ⟨x, ⟨hA, hE⟩, rfl⟩; exact ⟨⟨x, hA, rfl⟩, ⟨x, hE, rfl⟩⟩
      · rintro ⟨⟨x, hA, rfl⟩, ⟨y, hE, hy⟩⟩
        have hxy : y = x := congrFun hy 0
        exact ⟨x, ⟨hA, hxy ▸ hE⟩, rfl⟩
    have hdiff : TINT_DEF_00022_embed1D '' (A \ E) =
        (TINT_DEF_00022_embed1D '' A) \ (TINT_DEF_00022_embed1D '' E) := by
      ext z; constructor
      · rintro ⟨x, ⟨hA, hE⟩, rfl⟩
        exact ⟨⟨x, hA, rfl⟩, fun ⟨y, hyE, hy⟩ => by have hxy : y = x := congrFun hy 0; exact hE (hxy ▸ hyE)⟩
      · rintro ⟨⟨x, hA, rfl⟩, hnot⟩; exact ⟨x, ⟨hA, fun hE => hnot ⟨x, hE, rfl⟩⟩, rfl⟩
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) =
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A ∩ E)) +
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A \ E))
    rw [himg, hdiff]; exact hmeas (TINT_DEF_00022_embed1D '' A), h0⟩

private theorem lebesgue1D_open_mem_md {U : Set ℝ} (hU : IsOpen U) :
    U ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
  have hopenN : TINT_DEF_00018_IsOpenN (TINT_DEF_00022_embed1D '' U) := by
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨δ, hδ, fun y hy => ⟨y 0, hball (by
      rw [Metric.mem_ball, Real.dist_eq]; exact hy 0), by funext i; fin_cases i; rfl⟩⟩
  have hmem : TINT_DEF_00022_embed1D '' U ∈ (TINT_DEF_00022_lebesgueSigma 1).sets :=
    TINT_THM_00025_borel_subset_lebesgue 1 (fun _ hN => hN hopenN)
  intro A
  have himg : TINT_DEF_00022_embed1D '' (A ∩ U) =
      (TINT_DEF_00022_embed1D '' A) ∩ (TINT_DEF_00022_embed1D '' U) := by
    ext z; constructor
    · rintro ⟨x, ⟨hA, hU'⟩, rfl⟩; exact ⟨⟨x, hA, rfl⟩, ⟨x, hU', rfl⟩⟩
    · rintro ⟨⟨x, hA, rfl⟩, ⟨y, hU', hy⟩⟩
      have hxy : y = x := congrFun hy 0
      exact ⟨x, ⟨hA, hxy ▸ hU'⟩, rfl⟩
  have hdiff : TINT_DEF_00022_embed1D '' (A \ U) =
      (TINT_DEF_00022_embed1D '' A) \ (TINT_DEF_00022_embed1D '' U) := by
    ext z; constructor
    · rintro ⟨x, ⟨hA, hU'⟩, rfl⟩
      exact ⟨⟨x, hA, rfl⟩, fun ⟨y, hyU, hy⟩ => by have hxy : y = x := congrFun hy 0; exact hU' (hxy ▸ hyU)⟩
    · rintro ⟨⟨x, hA, rfl⟩, hnot⟩; exact ⟨x, ⟨hA, fun hU' => hnot ⟨x, hU', rfl⟩⟩, rfl⟩
  change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) =
    TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A ∩ U)) +
    TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A \ U))
  rw [himg, hdiff]; exact hmem (TINT_DEF_00022_embed1D '' A)

private theorem lebesgue1D_Icc_mem_md (u v : ℝ) :
    Set.Icc u v ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
  by_cases huv : u ≤ v
  · have hcl : TINT_DEF_00018_IsClosedN (TINT_DEF_00022_embed1D '' Set.Icc u v) := by
      intro z hz
      have hnot : z 0 < u ∨ v < z 0 := by
        by_contra hn; push Not at hn; exact hz ⟨z 0, hn, by funext i; fin_cases i; rfl⟩
      rcases hnot with h1 | h2
      · exact ⟨u - z 0, by linarith, fun y hy ⟨w, hw, hwy⟩ => by
          have : y 0 = w := congrFun hwy.symm 0
          have := (abs_lt.mp (hy 0)).2; linarith [hw.1]⟩
      · exact ⟨z 0 - v, by linarith, fun y hy ⟨w, hw, hwy⟩ => by
          have : y 0 = w := congrFun hwy.symm 0
          have := (abs_lt.mp (hy 0)).1; linarith [hw.2]⟩
    have hmem : TINT_DEF_00022_embed1D '' Set.Icc u v ∈ (TINT_DEF_00022_lebesgueSigma 1).sets :=
      TINT_THM_00025_borel_subset_lebesgue 1 (by
        rw [← (TINT_PRO_00025_borel_generators_Rn 1).1]; exact fun _ hN => hN hcl)
    intro A
    have himg : TINT_DEF_00022_embed1D '' (A ∩ Set.Icc u v) =
        (TINT_DEF_00022_embed1D '' A) ∩ (TINT_DEF_00022_embed1D '' Set.Icc u v) := by
      ext z; constructor
      · rintro ⟨x, ⟨hA, hI⟩, rfl⟩; exact ⟨⟨x, hA, rfl⟩, ⟨x, hI, rfl⟩⟩
      · rintro ⟨⟨x, hA, rfl⟩, ⟨y, hI, hy⟩⟩
        have hxy : y = x := congrFun hy 0
        exact ⟨x, ⟨hA, hxy ▸ hI⟩, rfl⟩
    have hdiff : TINT_DEF_00022_embed1D '' (A \ Set.Icc u v) =
        (TINT_DEF_00022_embed1D '' A) \ (TINT_DEF_00022_embed1D '' Set.Icc u v) := by
      ext z; constructor
      · rintro ⟨x, ⟨hA, hI⟩, rfl⟩
        exact ⟨⟨x, hA, rfl⟩, fun ⟨y, hyI, hy⟩ => by have hxy : y = x := congrFun hy 0; exact hI (hxy ▸ hyI)⟩
      · rintro ⟨⟨x, hA, rfl⟩, hnot⟩; exact ⟨x, ⟨hA, fun hI => hnot ⟨x, hI, rfl⟩⟩, rfl⟩
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) =
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A ∩ Set.Icc u v)) +
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A \ Set.Icc u v))
    rw [himg, hdiff]; exact hmem (TINT_DEF_00022_embed1D '' A)
  · have heq : Set.Icc u v = ∅ := Set.Icc_eq_empty huv
    rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem

private theorem lebesgue1D_Ioo_vol {u v : ℝ} (huv : u < v) :
    TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo u v) = ofReal (v - u) := by
  have heq : TINT_DEF_00022_embed1D '' Set.Ioo u v = TINT_DEF_00018_openBox (fun _ : Fin 1 => u) (fun _ => v) := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩ i; fin_cases i; exact hx
    · intro hz; exact ⟨z 0, hz 0, by funext i; fin_cases i; rfl⟩
  change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Ioo u v) = _
  rw [heq]
  have hv := (TINT_THM_00025_box_vol (n := 1)).2.1 (fun _ => u) (fun _ => v) (fun _ => huv)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hv
  exact hv

private theorem lebesgue1D_Icc_vol {u v : ℝ} (huv : u ≤ v) :
    TINT_DEF_00022_lebesgueMeasure1D (Set.Icc u v) = ofReal (v - u) := by
  have heq : TINT_DEF_00022_embed1D '' Set.Icc u v = TINT_DEF_00018_closedBox (fun _ : Fin 1 => u) (fun _ => v) := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩ i; fin_cases i; exact hx
    · intro hz; exact ⟨z 0, hz 0, by funext i; fin_cases i; rfl⟩
  change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Icc u v) = _
  rw [heq]
  have hv := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => u) (fun _ => v) (fun _ => huv)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hv
  exact hv

private theorem lebesgue1D_singleton_zero_md (c : ℝ) :
    TINT_DEF_00022_lebesgueMeasure1D {c} = 0 := by
  have heq : ({c} : Set ℝ) = Set.Icc c c := (Set.Icc_self c).symm
  rw [heq, lebesgue1D_Icc_vol le_rfl, sub_self, ofReal_zero_md]

private theorem lebesgue1D_countable_zero {S : Set ℝ} (hS : S.Countable) :
    S ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧ TINT_DEF_00022_lebesgueMeasure1D S = 0 := by
  by_cases hne : S.Nonempty
  · obtain ⟨enum, henum⟩ := hS.exists_eq_range hne
    rw [henum]
    have hEq : Set.range enum = ⋃ k : ℕ, {enum k} := by ext x; simp [eq_comm]
    rw [hEq]
    have hsm : ∀ k, ({enum k} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => by
      rw [← Set.Icc_self (enum k)]; exact lebesgue1D_Icc_mem_md _ _
    refine ⟨TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ hsm, le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)⟩
    exact le_trans (TINT_PRO_00026_countable_subadditivity TINT_DEF_00022_lebesgueMeasure1D _ hsm)
      (nnSup_le (by rintro _ ⟨K, rfl⟩; simp [TINT_DEF_00016_partialSum, lebesgue1D_singleton_zero_md]))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty⟩

private theorem nnMeasurable_const_md {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (c : TINT_DEF_00015_NNExtReal) : TINT_DEF_00023_NNMeasurable M (fun _ => c) := fun a => by
  by_cases h : TINT_DEF_00015_ExtReal.finite a < c.toExtReal
  · have : { x : X | TINT_DEF_00015_ExtReal.finite a < c.toExtReal } = Set.univ := by ext; simp [h]
    rw [this]; exact M.univ_mem
  · have : { x : X | TINT_DEF_00015_ExtReal.finite a < c.toExtReal } = ∅ := by ext; simp [h]
    rw [this]; exact M.empty_mem

private theorem nnIntegral_zero_md {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    TINT_DEF_00026_nnIntegral μ (fun _ => 0) = 0 :=
  ((TINT_PRO_00032_zero_and_finite_ae μ (nnMeasurable_const_md M 0)).1).mpr
    ⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩

private theorem nnIntegral_nnIndicator_md {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A : Set X} (hA : A ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator A) = μ A := by
  classical
  have hmeas_ind : TINT_DEF_00023_RealMeasurable M (fun x => if x ∈ A then (1 : ℝ) else 0) := by
    intro a
    by_cases h0 : a < 0
    · have : { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (if x ∈ A then (1 : ℝ) else 0) } = Set.univ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        by_cases hx : x ∈ A
        · simp only [if_pos hx]; show a < 1; exact lt_trans h0 zero_lt_one
        · simp only [if_neg hx]; exact h0
      rw [this]; exact M.univ_mem
    · by_cases h1 : a < 1
      · have : { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (if x ∈ A then (1 : ℝ) else 0) } = A := by
          ext x; simp only [Set.mem_setOf_eq]
          by_cases hx : x ∈ A
          · simp only [if_pos hx]; exact ⟨fun _ => hx, fun _ => h1⟩
          · simp only [if_neg hx]; exact ⟨fun h => (not_lt_of_ge (le_of_not_gt h0) h).elim, fun h => (hx h).elim⟩
        rw [this]; exact hA
      · have : { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (if x ∈ A then (1 : ℝ) else 0) } = ∅ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          by_cases hx : x ∈ A
          · simp only [if_pos hx]; exact not_lt_of_ge (le_of_not_gt h1)
          · simp only [if_neg hx]; exact not_lt_of_ge (by linarith [le_of_not_gt h0, le_of_not_gt h1] : (0 : ℝ) ≤ a)
        rw [this]; exact M.empty_mem
  let s : TINT_DEF_00024_SimpleNNFun M := {
    toFun := fun x => if x ∈ A then 1 else 0
    nonneg := fun x => by by_cases hx : x ∈ A <;> simp [hx]
    measurable := hmeas_ind
    finite_range := (({0, 1} : Set ℝ).toFinite).subset fun y ⟨x, hx⟩ => by
      subst hx; by_cases h : x ∈ A <;> simp [h]
  }
  have hs_eq : s.toNNFun = TINT_DEF_00024_nnIndicator A := funext fun x => by
    unfold TINT_DEF_00024_SimpleNNFun.toNNFun TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ A <;> simp [s, hx] <;> rfl
  rw [← hs_eq, TINT_PRO_00032_consistent_simple μ s]
  unfold TINT_DEF_00025_simpleIntegral
  have hsub : s.canonicalValues ⊆ ({0, 1} : Finset ℝ) := fun c hc => by
    obtain ⟨x, rfl⟩ := s.finite_range.mem_toFinset.mp hc
    by_cases h : x ∈ A <;> simp [s, h]
  have hsum : ∑ c ∈ s.canonicalValues, ofReal c * μ (s.fiber c) =
      ∑ c ∈ ({0, 1} : Finset ℝ), ofReal c * μ (s.fiber c) := by
    refine Finset.sum_subset hsub fun c _ hcnot => ?_
    have hempty : s.fiber c = ∅ := by
      ext x; simp only [TINT_DEF_00024_SimpleNNFun.fiber, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx; exact hcnot (s.finite_range.mem_toFinset.mpr ⟨x, hx⟩)
    rw [hempty, μ.empty, mul_zero]
  rw [hsum, Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1),
      ofReal_of_nonneg le_rfl, ofReal_of_nonneg zero_le_one]
  have hfib1 : s.fiber 1 = A := by
    ext x; simp only [TINT_DEF_00024_SimpleNNFun.fiber, s, Set.mem_setOf_eq]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hfib1]
  have hz : TINT_DEF_00015_NNExtReal.finite 0 le_rfl * μ (s.fiber 0) = 0 := zero_mul _
  rw [hz, zero_add]
  exact one_mul _

private theorem nnIntegralOn_const_md {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A : Set X} (hA : A ∈ M.sets) {c : ℝ} (hc : 0 ≤ c) :
    TINT_DEF_00026_nnIntegralOn μ A (fun _ => ofReal c) = ofReal c * μ A := by
  unfold TINT_DEF_00026_nnIntegralOn
  rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator A) (fun _ => 0)).2.2.1 c hc,
      nnIntegral_nnIndicator_md μ hA]

private theorem translate1D_nnIntegral (h : ℝ) {g : ℝ → TINT_DEF_00015_NNExtReal}
    (hg : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D g) :
    TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => g (x + h)) =
      TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D g := by
  let I : TINT_DEF_00032_MatrixRn 1 := fun i j => if i = j then 1 else 0
  have hI_orth : TINT_DEF_00032_IsOrthogonalMat I := by
    funext i j
    unfold TINT_DEF_00032_matMul TINT_DEF_00032_matTranspose TINT_DEF_00032_matId I
    fin_cases i; fin_cases j; simp
  let g1 : (Fin 1 → ℝ) → TINT_DEF_00015_NNExtReal := fun z => g (z 0)
  have hg1 : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma 1) g1 := fun a => by
    have heq : { z : Fin 1 → ℝ | TINT_DEF_00015_ExtReal.finite a < (g1 z).toExtReal } =
        TINT_DEF_00022_embed1D '' { x : ℝ | TINT_DEF_00015_ExtReal.finite a < (g x).toExtReal } := by
      ext z; constructor
      · intro hz; exact ⟨z 0, hz, by funext i; fin_cases i; rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [heq]; exact hg a |> fun hmem => by
      -- lebesgueSigma1D membership is Caratheodory on Set ℝ; lift directly via hmem
      have h1 : ∀ A : Set (Fin 1 → ℝ), TINT_PRO_00027_lebesgueOuter 1 A =
          TINT_PRO_00027_lebesgueOuter 1 (A ∩ (TINT_DEF_00022_embed1D '' { x : ℝ | TINT_DEF_00015_ExtReal.finite a < (g x).toExtReal })) +
          TINT_PRO_00027_lebesgueOuter 1 (A \ (TINT_DEF_00022_embed1D '' { x : ℝ | TINT_DEF_00015_ExtReal.finite a < (g x).toExtReal })) := fun A => by
        let E := { x : ℝ | TINT_DEF_00015_ExtReal.finite a < (g x).toExtReal }
        have hA_eq : A = TINT_DEF_00022_embed1D '' ((fun z => z 0) '' A) := by
          ext z; exact ⟨fun hz => ⟨z 0, ⟨z, hz, rfl⟩, funext fun i => by fin_cases i; rfl⟩, fun ⟨_, ⟨w, hw, rfl⟩, hwz⟩ => by convert hw; funext i; fin_cases i; exact (congrFun hwz 0).symm⟩
        have hI : A ∩ (TINT_DEF_00022_embed1D '' E) = TINT_DEF_00022_embed1D '' (((fun z => z 0) '' A) ∩ E) := by
          ext z; exact ⟨fun ⟨hzA, ⟨x, hxE, hxz⟩⟩ => ⟨x, ⟨⟨z, hzA, (congrFun hxz 0).symm⟩, hxE⟩, hxz⟩,
            fun ⟨x, ⟨⟨w, hwA, hwx⟩, hxE⟩, hxz⟩ => ⟨by convert hwA; funext i; fin_cases i; exact (congrFun hxz 0).symm.trans hwx.symm, ⟨x, hxE, hxz⟩⟩⟩
        have hD : A \ (TINT_DEF_00022_embed1D '' E) = TINT_DEF_00022_embed1D '' (((fun z => z 0) '' A) \ E) := by
          ext z; exact ⟨fun ⟨hzA, hnot⟩ => ⟨z 0, ⟨⟨z, hzA, rfl⟩, fun hxE => hnot ⟨z 0, hxE, funext fun i => by fin_cases i; rfl⟩⟩, funext fun i => by fin_cases i; rfl⟩,
            fun ⟨x, ⟨⟨w, hwA, hwx⟩, hnot⟩, hxz⟩ => ⟨by convert hwA; funext i; fin_cases i; exact (congrFun hxz 0).symm.trans hwx.symm, fun ⟨y, hyE, hyz⟩ => hnot (by have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ hyE)⟩⟩
        rw [hI, hD]
        have hm := hmem ((fun z => z 0) '' A)
        change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' ((fun z => z 0) '' A)) = _ at hm
        rwa [← hA_eq] at hm
      exact h1
  have htr := ((TINT_COR_00012_orthogonal_isometry_invariance I hI_orth (fun _ => h)).2.1 g1 hg1).2
  have hmap : (fun x : Fin 1 → ℝ => g1 (fun i => TINT_DEF_00032_matApply I x i + h)) = fun x => g (x 0 + h) := by
    funext x; dsimp only [g1]; congr 1
    unfold TINT_DEF_00032_matApply I; simp
  rw [hmap] at htr
  -- Identificar `∫ g1 dλ_1_Rn = ∫ g dλ₁` vía coincidencia de simples
  have heq_m : ∀ (φ : ℝ → TINT_DEF_00015_NNExtReal),
      TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D φ =
      TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure 1) (fun z => φ (z 0)) := fun φ => by
    refine le_antisymm
      (nnSup_le fun _ ⟨s, hs, he⟩ => by
        rw [he]
        let s' : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00022_lebesgueSigma 1) :=
          { toFun := fun z => s.toFun (z 0)
            nonneg := fun z => s.nonneg (z 0)
            measurable := fun a => by
              have hpre : { z : Fin 1 → ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (s.toFun (z 0)) } =
                  TINT_DEF_00022_embed1D '' { x : ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (s.toFun x) } := by
                ext z; exact ⟨fun h => ⟨z 0, h, by funext i; fin_cases i; rfl⟩, fun ⟨x, hx, hxz⟩ => by subst hxz; exact hx⟩
              rw [hpre]
              intro A
              let E := { x : ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (s.toFun x) }
              have hA_eq : A = TINT_DEF_00022_embed1D '' ((fun z => z 0) '' A) := by
                ext z; exact ⟨fun hz => ⟨z 0, ⟨z, hz, rfl⟩, funext fun i => by fin_cases i; rfl⟩, fun ⟨_, ⟨w, hw, rfl⟩, hwz⟩ => by convert hw; funext i; fin_cases i; exact (congrFun hwz 0).symm⟩
              have hI : A ∩ (TINT_DEF_00022_embed1D '' E) = TINT_DEF_00022_embed1D '' (((fun z => z 0) '' A) ∩ E) := by
                ext z; exact ⟨fun ⟨hzA, ⟨x, hxE, hxz⟩⟩ => ⟨x, ⟨⟨z, hzA, (congrFun hxz 0).symm⟩, hxE⟩, hxz⟩,
                  fun ⟨x, ⟨⟨w, hwA, hwx⟩, hxE⟩, hxz⟩ => ⟨by convert hwA; funext i; fin_cases i; exact (congrFun hxz 0).symm.trans hwx.symm, ⟨x, hxE, hxz⟩⟩⟩
              have hD : A \ (TINT_DEF_00022_embed1D '' E) = TINT_DEF_00022_embed1D '' (((fun z => z 0) '' A) \ E) := by
                ext z; exact ⟨fun ⟨hzA, hnot⟩ => ⟨z 0, ⟨⟨z, hzA, rfl⟩, fun hxE => hnot ⟨z 0, hxE, funext fun i => by fin_cases i; rfl⟩⟩, funext fun i => by fin_cases i; rfl⟩,
                  fun ⟨x, ⟨⟨w, hwA, hwx⟩, hnot⟩, hxz⟩ => ⟨by convert hwA; funext i; fin_cases i; exact (congrFun hxz 0).symm.trans hwx.symm, fun ⟨y, hyE, hyz⟩ => hnot (by have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ hyE)⟩⟩
              rw [hI, hD]
              have hm := s.measurable a ((fun z => z 0) '' A)
              change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' ((fun z => z 0) '' A)) = _ at hm
              rwa [← hA_eq] at hm
            finite_range := s.finite_range.subset fun y ⟨z, hz⟩ => ⟨z 0, hz⟩ }
        have hsum_eq : TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D s =
            TINT_DEF_00025_simpleIntegral (TINT_DEF_00022_lebesgueMeasure 1) s' := by
          unfold TINT_DEF_00025_simpleIntegral
          have hsub : s'.finite_range.toFinset ⊆ s.finite_range.toFinset := fun v hv => by
            obtain ⟨z, hz⟩ := s'.finite_range.mem_toFinset.mp hv
            exact s.finite_range.mem_toFinset.mpr ⟨z 0, hz⟩
          have hsup : s.finite_range.toFinset ⊆ s'.finite_range.toFinset := fun v hv => by
            obtain ⟨x, hx⟩ := s.finite_range.mem_toFinset.mp hv
            exact s'.finite_range.mem_toFinset.mpr ⟨TINT_DEF_00022_embed1D x, hx⟩
          unfold TINT_DEF_00024_SimpleNNFun.canonicalValues
          rw [Finset.Subset.antisymm hsup hsub]
          refine Finset.sum_congr rfl fun v _ => ?_
          congr 1
          have hpre : TINT_DEF_00022_embed1D '' (s.toFun ⁻¹' {v}) = s'.toFun ⁻¹' {v} := by
            ext z; exact ⟨fun ⟨x, hx, hxz⟩ => by subst hxz; exact hx, fun hz => ⟨z 0, hz, by funext i; fin_cases i; rfl⟩⟩
          exact congrArg (TINT_DEF_00022_lebesgueMeasure 1) hpre
        rw [hsum_eq]; exact le_nnSup ⟨s', fun z => hs (z 0), rfl⟩)
      (nnSup_le fun _ ⟨s', hs', he⟩ => by
        rw [he]
        let s : TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D :=
          { toFun := fun x => s'.toFun (TINT_DEF_00022_embed1D x)
            nonneg := fun x => s'.nonneg (TINT_DEF_00022_embed1D x)
            measurable := fun a => by
              have hpre : TINT_DEF_00022_embed1D '' { x : ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (s'.toFun (TINT_DEF_00022_embed1D x)) } =
                  { z : Fin 1 → ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (s'.toFun z) } := by
                ext z; exact ⟨fun ⟨x, hx, hxz⟩ => by subst hxz; exact hx, fun hz => ⟨z 0, by
                  have he1 : TINT_DEF_00022_embed1D (z 0) = z := funext fun i => by fin_cases i; rfl
                  simpa [he1] using hz, by funext i; fin_cases i; rfl⟩⟩
              intro A
              have hm := s'.measurable a (TINT_DEF_00022_embed1D '' A)
              rw [← hpre] at hm
              let E : Set ℝ := { x : ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (s'.toFun (TINT_DEF_00022_embed1D x)) }
              have hI : TINT_DEF_00022_embed1D '' (A ∩ E) = (TINT_DEF_00022_embed1D '' A) ∩ (TINT_DEF_00022_embed1D '' E) := by
                ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, ⟨x, h2, hxz⟩⟩,
                  fun ⟨⟨x, h1, hxz⟩, ⟨y, h2, hyz⟩⟩ => ⟨x, ⟨h1, by have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ h2⟩, hxz⟩⟩
              have hD : TINT_DEF_00022_embed1D '' (A \ E) = (TINT_DEF_00022_embed1D '' A) \ (TINT_DEF_00022_embed1D '' E) := by
                ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, fun ⟨y, hy, hyz⟩ => h2 (by have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ hy)⟩,
                  fun ⟨⟨x, h1, hxz⟩, hnot⟩ => ⟨x, ⟨h1, fun h2 => hnot ⟨x, h2, hxz⟩⟩, hxz⟩⟩
              change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) =
                TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A ∩ E)) +
                TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A \ E))
              rw [hI, hD]; exact hm
            finite_range := s'.finite_range.subset fun y ⟨x, hx⟩ => ⟨TINT_DEF_00022_embed1D x, hx⟩ }
        have hsum_eq : TINT_DEF_00025_simpleIntegral (TINT_DEF_00022_lebesgueMeasure 1) s' =
            TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D s := by
          unfold TINT_DEF_00025_simpleIntegral
          have hsub : s.finite_range.toFinset ⊆ s'.finite_range.toFinset := fun v hv => by
            obtain ⟨x, hx⟩ := s.finite_range.mem_toFinset.mp hv
            exact s'.finite_range.mem_toFinset.mpr ⟨TINT_DEF_00022_embed1D x, hx⟩
          have hsup : s'.finite_range.toFinset ⊆ s.finite_range.toFinset := fun v hv => by
            obtain ⟨z, hz⟩ := s'.finite_range.mem_toFinset.mp hv
            exact s.finite_range.mem_toFinset.mpr ⟨z 0, by
              have he1 : TINT_DEF_00022_embed1D (z 0) = z := funext fun i => by fin_cases i; rfl
              simpa [s, he1] using hz⟩
          unfold TINT_DEF_00024_SimpleNNFun.canonicalValues
          rw [Finset.Subset.antisymm hsup hsub]
          refine Finset.sum_congr rfl fun v _ => ?_
          congr 1
          have hpre : s'.toFun ⁻¹' {v} = TINT_DEF_00022_embed1D '' (s.toFun ⁻¹' {v}) := by
            ext z; exact ⟨fun hz => ⟨z 0, by
              have he1 : TINT_DEF_00022_embed1D (z 0) = z := funext fun i => by fin_cases i; rfl
              simpa [s, he1] using hz, by funext i; fin_cases i; rfl⟩, fun ⟨x, hx, hxz⟩ => by subst hxz; exact hx⟩
          exact congrArg (TINT_DEF_00022_lebesgueMeasure 1) hpre
        rw [hsum_eq]; exact le_nnSup ⟨s, fun x => hs' (TINT_DEF_00022_embed1D x), rfl⟩)
  rw [heq_m (fun x => g (x + h)), ← htr, ← heq_m g]

/-- Componentes conexas abiertas de un abierto `O ⊆ (a, b)`: extremos izquierdo y derecho. -/
private noncomputable def openCompLeft (O : Set ℝ) (a x : ℝ) : ℝ :=
  sInf { u : ℝ | a ≤ u ∧ u ≤ x ∧ Set.Ioo u x ⊆ O }

private noncomputable def openCompRight (O : Set ℝ) (b x : ℝ) : ℝ :=
  sSup { v : ℝ | x ≤ v ∧ v ≤ b ∧ Set.Ioo x v ⊆ O }

private theorem openComp_props {a b : ℝ} {O : Set ℝ} (hO : IsOpen O) (hsub : O ⊆ Set.Ioo a b) :
    (∀ x ∈ O, openCompLeft O a x < x ∧ x < openCompRight O b x ∧
      a ≤ openCompLeft O a x ∧ openCompRight O b x ≤ b ∧
      Set.Ioo (openCompLeft O a x) (openCompRight O b x) ⊆ O ∧
      openCompLeft O a x ∉ O ∧ openCompRight O b x ∉ O) ∧
    (∀ x ∈ O, ∀ y ∈ O,
      (openCompLeft O a x = openCompLeft O a y ∧ openCompRight O b x = openCompRight O b y) ∨
      Disjoint (Set.Ioo (openCompLeft O a x) (openCompRight O b x))
               (Set.Ioo (openCompLeft O a y) (openCompRight O b y))) := by
  have hL_props : ∀ x ∈ O, openCompLeft O a x < x ∧ a ≤ openCompLeft O a x ∧
      Set.Ioo (openCompLeft O a x) x ⊆ O ∧ openCompLeft O a x ∉ O := fun x hx => by
    let SL : Set ℝ := { u | a ≤ u ∧ u ≤ x ∧ Set.Ioo u x ⊆ O }
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO x hx
    have hxa : a < x := (hsub hx).1
    let δ' := min δ (x - a)
    have hδ' : 0 < δ' := lt_min hδ (by linarith)
    have hmem : x - δ' ∈ SL := ⟨by linarith [min_le_right δ (x - a)], by linarith, fun t ht =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht.2])]; linarith [ht.1, min_le_left δ (x - a)])⟩
    have hbdd : BddBelow SL := ⟨a, fun _ hu => hu.1⟩
    have hlt : openCompLeft O a x < x := lt_of_le_of_lt (csInf_le hbdd hmem) (by linarith)
    have ha_le : a ≤ openCompLeft O a x := le_csInf ⟨x - δ', hmem⟩ fun _ hu => hu.1
    have hIoo : Set.Ioo (openCompLeft O a x) x ⊆ O := fun t ht => by
      obtain ⟨u, huSL, hut⟩ := exists_lt_of_csInf_lt ⟨x - δ', hmem⟩ ht.1
      exact huSL.2.2 ⟨hut, ht.2⟩
    have hnot : openCompLeft O a x ∉ O := fun hmemO => by
      obtain ⟨η, hη, hηb⟩ := Metric.isOpen_iff.mp hO _ hmemO
      have hLa : a < openCompLeft O a x := (hsub hmemO).1
      let η' := min η (openCompLeft O a x - a)
      have hη' : 0 < η' := lt_min hη (by linarith)
      have hmem2 : openCompLeft O a x - η' ∈ SL := ⟨by linarith [min_le_right η (openCompLeft O a x - a)], by linarith,
        fun t ht => by
          rcases lt_trichotomy t (openCompLeft O a x) with h1 | rfl | h2
          · exact hηb (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith [ht.1, min_le_left η (openCompLeft O a x - a)])
          · exact hmemO
          · exact hIoo ⟨h2, ht.2⟩⟩
      have hle : openCompLeft O a x ≤ openCompLeft O a x - η' := csInf_le hbdd hmem2
      linarith [hη']
    exact ⟨hlt, ha_le, hIoo, hnot⟩
  have hR_props : ∀ x ∈ O, x < openCompRight O b x ∧ openCompRight O b x ≤ b ∧
      Set.Ioo x (openCompRight O b x) ⊆ O ∧ openCompRight O b x ∉ O := fun x hx => by
    let SR : Set ℝ := { v | x ≤ v ∧ v ≤ b ∧ Set.Ioo x v ⊆ O }
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO x hx
    have hxb : x < b := (hsub hx).2
    let δ' := min δ (b - x)
    have hδ' : 0 < δ' := lt_min hδ (by linarith)
    have hmem : x + δ' ∈ SR := ⟨by linarith, by linarith [min_le_right δ (b - x)], fun t ht =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2, min_le_left δ (b - x)])⟩
    have hbdd : BddAbove SR := ⟨b, fun _ hv => hv.2.1⟩
    have hlt : x < openCompRight O b x := lt_of_lt_of_le (by linarith) (le_csSup hbdd hmem)
    have hb_ge : openCompRight O b x ≤ b := csSup_le ⟨x + δ', hmem⟩ fun _ hv => hv.2.1
    have hIoo : Set.Ioo x (openCompRight O b x) ⊆ O := fun t ht => by
      obtain ⟨v, hvSR, htv⟩ := exists_lt_of_lt_csSup ⟨x + δ', hmem⟩ ht.2
      exact hvSR.2.2 ⟨ht.1, htv⟩
    have hnot : openCompRight O b x ∉ O := fun hmemO => by
      obtain ⟨η, hη, hηb⟩ := Metric.isOpen_iff.mp hO _ hmemO
      have hRb : openCompRight O b x < b := (hsub hmemO).2
      let η' := min η (b - openCompRight O b x)
      have hη' : 0 < η' := lt_min hη (by linarith)
      have hmem2 : openCompRight O b x + η' ∈ SR := ⟨by linarith, by linarith [min_le_right η (b - openCompRight O b x)],
        fun t ht => by
          rcases lt_trichotomy t (openCompRight O b x) with h1 | rfl | h2
          · exact hIoo ⟨ht.1, h1⟩
          · exact hmemO
          · exact hηb (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [ht.2, min_le_left η (b - openCompRight O b x)])⟩
      have hle : openCompRight O b x + η' ≤ openCompRight O b x := le_csSup hbdd hmem2
      linarith [hη']
    exact ⟨hlt, hb_ge, hIoo, hnot⟩
  have h1 : ∀ x ∈ O, openCompLeft O a x < x ∧ x < openCompRight O b x ∧
      a ≤ openCompLeft O a x ∧ openCompRight O b x ≤ b ∧
      Set.Ioo (openCompLeft O a x) (openCompRight O b x) ⊆ O ∧
      openCompLeft O a x ∉ O ∧ openCompRight O b x ∉ O := fun x hx => by
    obtain ⟨hl1, hl2, hl3, hl4⟩ := hL_props x hx
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hR_props x hx
    refine ⟨hl1, hr1, hl2, hr2, fun t ht => ?_, hl4, hr4⟩
    rcases lt_trichotomy t x with hlt | rfl | hgt
    · exact hl3 ⟨ht.1, hlt⟩
    · exact hx
    · exact hr3 ⟨hgt, ht.2⟩
  refine ⟨h1, fun x hx y hy => ?_⟩
  by_cases hdisj : Disjoint (Set.Ioo (openCompLeft O a x) (openCompRight O b x))
      (Set.Ioo (openCompLeft O a y) (openCompRight O b y))
  · exact Or.inr hdisj
  · left
    obtain ⟨z, hzx, hzy⟩ := Set.not_disjoint_iff.mp hdisj
    have px := h1 x hx; have py := h1 y hy
    have hL : openCompLeft O a x = openCompLeft O a y := by
      refine le_antisymm ?_ ?_
      · by_contra hlt; push Not at hlt
        exact px.2.2.2.2.2.1 (py.2.2.2.2.1 ⟨hlt, lt_trans hzx.1 hzy.2⟩)
      · by_contra hlt; push Not at hlt
        exact py.2.2.2.2.2.1 (px.2.2.2.2.1 ⟨hlt, lt_trans hzy.1 hzx.2⟩)
    have hR : openCompRight O b x = openCompRight O b y := by
      refine le_antisymm ?_ ?_
      · by_contra hlt; push Not at hlt
        exact py.2.2.2.2.2.2 (px.2.2.2.2.1 ⟨lt_trans hzx.1 hzy.2, hlt⟩)
      · by_contra hlt; push Not at hlt
        exact px.2.2.2.2.2.2 (py.2.2.2.2.1 ⟨lt_trans hzy.1 hzx.2, hlt⟩)
    exact ⟨hL, hR⟩

/-- Medida de un abierto `O ⊆ (a, b)` como suma de longitudes de sus componentes conexas disjuntas
indexadas por un conjunto contable. -/
private theorem open_interval_measure_sum_le {a b : ℝ} {O : Set ℝ} (hO : IsOpen O) (hsub : O ⊆ Set.Ioo a b)
    {C : ℝ} (hbound : ∀ (S : Finset (ℝ × ℝ)),
      (∀ p ∈ S, ∃ x ∈ O, p = (openCompLeft O a x, openCompRight O b x)) →
      ∑ p ∈ S, (p.2 - p.1) ≤ C) :
    TINT_DEF_00022_lebesgueMeasure1D O ≤ ofReal C := by
  have hcomp := openComp_props hO hsub
  let comps : Set (ℝ × ℝ) := { p | ∃ x ∈ O, p = (openCompLeft O a x, openCompRight O b x) }
  have hcomps_count : comps.Countable := by
    have hinj : ∀ p ∈ comps, ∃ q : ℚ, p.1 < (q : ℝ) ∧ (q : ℝ) < p.2 := fun p ⟨x, hx, hp⟩ => by
      subst hp; have hpx := hcomp.1 x hx
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_trans hpx.1 hpx.2.1)
      exact ⟨q, hq1, hq2⟩
    let φ : comps → ℚ := fun p => (hinj p.1 p.2).choose
    have hφ_inj : Function.Injective φ := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq => by
      have h1 := (hinj p₁ hp₁).choose_spec
      have h2 := (hinj p₂ hp₂).choose_spec
      change p₁.1 < (φ ⟨p₁, hp₁⟩ : ℝ) ∧ (φ ⟨p₁, hp₁⟩ : ℝ) < p₁.2 at h1
      rw [hEq] at h1
      obtain ⟨x₁, hx₁, rfl⟩ := hp₁; obtain ⟨x₂, hx₂, rfl⟩ := hp₂
      rcases hcomp.2 x₁ hx₁ x₂ hx₂ with ⟨hL, hR⟩ | hd
      · exact Subtype.ext (Prod.ext hL hR)
      · exact (Set.disjoint_left.mp hd h1 h2).elim
    haveI : Countable comps := Function.Injective.countable hφ_inj
    exact Set.to_countable comps
  by_cases hne : comps.Nonempty
  · obtain ⟨enum, henum⟩ := hcomps_count.exists_eq_range hne
    -- Filtrar repeticiones para obtener intervalos disjuntos
    let U : ℕ → Set ℝ := fun k => Set.Ioo (enum k).1 (enum k).2
    have hUm : ∀ k, U k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => lebesgue1D_open_mem_md isOpen_Ioo
    have hOeq : O = ⋃ k : ℕ, U k := by
      ext t; constructor
      · intro ht
        have hp : (openCompLeft O a t, openCompRight O b t) ∈ Set.range enum := henum ▸ ⟨t, ht, rfl⟩
        obtain ⟨k, hk⟩ := hp
        exact Set.mem_iUnion.mpr ⟨k, by show t ∈ Set.Ioo (enum k).1 (enum k).2; rw [hk]; exact ⟨(hcomp.1 t ht).1, (hcomp.1 t ht).2.1⟩⟩
      · rintro ⟨_, ⟨k, rfl⟩, ht⟩
        have hmem : enum k ∈ comps := henum ▸ ⟨k, rfl⟩
        obtain ⟨x, hx, hxk⟩ := hmem
        dsimp only [U] at ht
        rw [hxk] at ht
        exact (hcomp.1 x hx).2.2.2.2.1 ht
    -- Reemplazar por unión de conjuntos disjuntos `V k := U k \ ⋃ j < k, U j`
    let V : ℕ → Set ℝ := fun k => if ∃ j < k, enum j = enum k then ∅ else U k
    have hVm : ∀ k, V k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => by
      dsimp only [V]; split_ifs
      · exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
      · exact hUm k
    have hOeqV : O = ⋃ k : ℕ, V k := by
      ext t; rw [hOeq]; simp only [Set.mem_iUnion]; constructor
      · rintro ⟨k, hk⟩
        classical
        let k₀ := Nat.find (⟨k, rfl⟩ : ∃ m, enum m = enum k)
        have hk₀_eq : enum k₀ = enum k := Nat.find_spec (⟨k, rfl⟩ : ∃ m, enum m = enum k)
        have hk₀_min : ∀ j < k₀, enum j ≠ enum k₀ := fun j hj heq =>
          Nat.find_min (⟨k, rfl⟩ : ∃ m, enum m = enum k) hj (heq.trans hk₀_eq)
        refine ⟨k₀, ?_⟩
        dsimp only [V]
        rw [if_neg (by rintro ⟨j, hj, heq⟩; exact hk₀_min j hj heq)]
        show t ∈ Set.Ioo (enum k₀).1 (enum k₀).2
        rw [hk₀_eq]; exact hk
      · rintro ⟨k, hk⟩; dsimp only [V] at hk; split_ifs at hk
        · exact hk.elim
        · exact ⟨k, hk⟩
    have hV_disj : Pairwise (Disjoint on V) := fun i j hij => by
      change Disjoint (V i) (V j); dsimp only [V]; split_ifs with hi hj hj
      · exact Set.empty_disjoint _
      · exact Set.empty_disjoint _
      · exact Set.disjoint_empty _
      · have hne_ij : enum i ≠ enum j := fun heq => by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hj ⟨i, hlt, heq⟩
          · exact hi ⟨j, hgt, heq.symm⟩
        obtain ⟨xi, hxi, hxi_eq⟩ := (henum ▸ Set.mem_range_self i : enum i ∈ comps)
        obtain ⟨xj, hxj, hxj_eq⟩ := (henum ▸ Set.mem_range_self j : enum j ∈ comps)
        dsimp only [U]; rw [hxi_eq, hxj_eq]
        rcases hcomp.2 xi hxi xj hxj with ⟨hL, hR⟩ | hd
        · exact (hne_ij (by rw [hxi_eq, hxj_eq, hL, hR])).elim
        · exact hd
    rw [hOeqV]
    refine le_trans (TINT_PRO_00026_countable_subadditivity TINT_DEF_00022_lebesgueMeasure1D V hVm) ?_
    refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
    unfold TINT_DEF_00016_partialSum
    classical
    let idx := (Finset.range (K + 1)).filter (fun k => ¬ ∃ j < k, enum j = enum k)
    have hsum_eq : ∑ k ∈ Finset.range (K + 1), TINT_DEF_00022_lebesgueMeasure1D (V k) =
        ∑ k ∈ idx, ofReal ((enum k).2 - (enum k).1) := by
      have h1 : ∑ k ∈ Finset.range (K + 1), TINT_DEF_00022_lebesgueMeasure1D (V k) =
          ∑ k ∈ idx, TINT_DEF_00022_lebesgueMeasure1D (V k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by
          dsimp only [V]; split_ifs <;> simp [TINT_DEF_00022_lebesgueMeasure1D.empty]
      rw [h1]; refine Finset.sum_congr rfl fun k hk => ?_
      have hnot := (Finset.mem_filter.mp hk).2
      dsimp only [V]; rw [if_neg hnot]
      obtain ⟨x, hx, hxk⟩ := (henum ▸ Set.mem_range_self k : enum k ∈ comps)
      have hlt : (enum k).1 < (enum k).2 := by rw [hxk]; exact lt_trans (hcomp.1 x hx).1 (hcomp.1 x hx).2.1
      exact lebesgue1D_Ioo_vol hlt
    rw [hsum_eq]
    have hinj_idx : Set.InjOn enum (idx : Set ℕ) := fun i hi j hj heq => by
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hj' ⟨i, hlt, heq⟩
      · exact hi' ⟨j, hgt, heq.symm⟩
    let S : Finset (ℝ × ℝ) := idx.image enum
    have hsum_img : ∑ k ∈ idx, ofReal ((enum k).2 - (enum k).1) = ofReal (∑ p ∈ S, (p.2 - p.1)) := by
      rw [Finset.sum_image (by intro i hi j hj h; exact hinj_idx hi hj h)]
      clear hsum_eq
      induction idx using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, ofReal_zero_md]
      | @insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        have hpos_a : 0 ≤ (enum a).2 - (enum a).1 := by
          obtain ⟨x, hx, hxa⟩ := (henum ▸ Set.mem_range_self a : enum a ∈ comps)
          rw [hxa]; linarith [(hcomp.1 x hx).1, (hcomp.1 x hx).2.1]
        have hpos_T : 0 ≤ ∑ j ∈ T, ((enum j).2 - (enum j).1) := Finset.sum_nonneg fun j _ => by
          obtain ⟨x, hx, hxj⟩ := (henum ▸ Set.mem_range_self j : enum j ∈ comps)
          rw [hxj]; linarith [(hcomp.1 x hx).1, (hcomp.1 x hx).2.1]
        rw [ofReal_of_nonneg_md hpos_a, ofReal_of_nonneg_md hpos_T, ofReal_of_nonneg_md (add_nonneg hpos_a hpos_T)]
        rfl
    rw [hsum_img]
    have hS_nn : 0 ≤ ∑ p ∈ S, (p.2 - p.1) := Finset.sum_nonneg fun p hp => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x, hx, hxk⟩ := (henum ▸ Set.mem_range_self k : enum k ∈ comps)
      rw [hxk]; linarith [(hcomp.1 x hx).1, (hcomp.1 x hx).2.1]
    exact ofReal_mono_md hS_nn (hbound S fun p hp => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      have hm : enum k ∈ comps := henum ▸ Set.mem_range_self k
      exact hm)
  · have hO_empty : O = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hne ⟨(openCompLeft O a x, openCompRight O b x), x, hx, rfl⟩
    rw [hO_empty, TINT_DEF_00022_lebesgueMeasure1D.empty]
    exact TINT_DEF_00015_NNExtReal.zero_le _

/-! ### `TINT-DEF-00043` — Los cuatro derivados de Dini -/

/-- `TINT-DEF-00043`: Derivado de Dini superior derecho `D⁺ f(x)` sobre `[a, b]`. -/
noncomputable def TINT_DEF_00043_diniUpperRight (_a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    TINT_DEF_00015_ExtReal :=
  TINT_PRO_00023_extInf { u | ∃ δ : ℝ, 0 < δ ∧
    u = TINT_PRO_00023_extSup { v | ∃ h : ℝ, 0 < h ∧ h < min δ (b - x) ∧
      v = .finite ((f (x + h) - f x) / h) } }

/-- `TINT-DEF-00043`: Derivado de Dini inferior derecho `D_+ f(x)` sobre `[a, b]`. -/
noncomputable def TINT_DEF_00043_diniLowerRight (_a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    TINT_DEF_00015_ExtReal :=
  TINT_PRO_00023_extSup { u | ∃ δ : ℝ, 0 < δ ∧
    u = TINT_PRO_00023_extInf { v | ∃ h : ℝ, 0 < h ∧ h < min δ (b - x) ∧
      v = .finite ((f (x + h) - f x) / h) } }

/-- `TINT-DEF-00043`: Derivado de Dini superior izquierdo `D⁻ f(x)` sobre `[a, b]`. -/
noncomputable def TINT_DEF_00043_diniUpperLeft (a _b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    TINT_DEF_00015_ExtReal :=
  TINT_PRO_00023_extInf { u | ∃ δ : ℝ, 0 < δ ∧
    u = TINT_PRO_00023_extSup { v | ∃ h : ℝ, 0 < h ∧ h < min δ (x - a) ∧
      v = .finite ((f x - f (x - h)) / h) } }

/-- `TINT-DEF-00043`: Derivado de Dini inferior izquierdo `D_- f(x)` sobre `[a, b]`. -/
noncomputable def TINT_DEF_00043_diniLowerLeft (a _b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    TINT_DEF_00015_ExtReal :=
  TINT_PRO_00023_extSup { u | ∃ δ : ℝ, 0 < δ ∧
    u = TINT_PRO_00023_extInf { v | ∃ h : ℝ, 0 < h ∧ h < min δ (x - a) ∧
      v = .finite ((f x - f (x - h)) / h) } }

/-- `TINT-DEF-00043`: Orden automático `D_+ f ≤ D⁺ f`, `D_- f ≤ D⁻ f` y caracterización de
derivabilidad finita en `x ∈ (a, b)`. -/
theorem TINT_DEF_00043_dini_deriv_iff {a b : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo a b) (L : ℝ) :
    TINT_DEF_00043_diniLowerRight a b f x ≤ TINT_DEF_00043_diniUpperRight a b f x ∧
    TINT_DEF_00043_diniLowerLeft a b f x ≤ TINT_DEF_00043_diniUpperLeft a b f x ∧
    (HasDerivAt f L x ↔
      TINT_DEF_00043_diniUpperRight a b f x = .finite L ∧
      TINT_DEF_00043_diniLowerRight a b f x = .finite L ∧
      TINT_DEF_00043_diniUpperLeft a b f x = .finite L ∧
      TINT_DEF_00043_diniLowerLeft a b f x = .finite L) := by
  have hord_R : TINT_DEF_00043_diniLowerRight a b f x ≤ TINT_DEF_00043_diniUpperRight a b f x := by
    refine (TINT_PRO_00023_isLUB_extSup _).2 ?_
    rintro _ ⟨δ₁, hδ₁, rfl⟩
    refine (TINT_PRO_00023_isGLB_extInf _).2 ?_
    rintro _ ⟨δ₂, hδ₂, rfl⟩
    let h := min (min δ₁ δ₂) (b - x) / 2
    have hh : 0 < h := by dsimp only [h]; have := lt_min hδ₁ hδ₂; have := hx.2; positivity
    have h1 : h < min δ₁ (b - x) := by
      dsimp only [h]; linarith [lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hx.2),
        min_le_min_right (b - x) (min_le_left δ₁ δ₂)]
    have h2 : h < min δ₂ (b - x) := by
      dsimp only [h]; linarith [lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hx.2),
        min_le_min_right (b - x) (min_le_right δ₁ δ₂)]
    exact le_trans ((TINT_PRO_00023_isGLB_extInf _).1 ⟨h, hh, h1, rfl⟩)
      ((TINT_PRO_00023_isLUB_extSup _).1 ⟨h, hh, h2, rfl⟩)
  have hord_L : TINT_DEF_00043_diniLowerLeft a b f x ≤ TINT_DEF_00043_diniUpperLeft a b f x := by
    refine (TINT_PRO_00023_isLUB_extSup _).2 ?_
    rintro _ ⟨δ₁, hδ₁, rfl⟩
    refine (TINT_PRO_00023_isGLB_extInf _).2 ?_
    rintro _ ⟨δ₂, hδ₂, rfl⟩
    let h := min (min δ₁ δ₂) (x - a) / 2
    have hh : 0 < h := by dsimp only [h]; have := lt_min hδ₁ hδ₂; have := hx.1; positivity
    have h1 : h < min δ₁ (x - a) := by
      dsimp only [h]; linarith [lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hx.1),
        min_le_min_right (x - a) (min_le_left δ₁ δ₂)]
    have h2 : h < min δ₂ (x - a) := by
      dsimp only [h]; linarith [lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hx.1),
        min_le_min_right (x - a) (min_le_right δ₁ δ₂)]
    exact le_trans ((TINT_PRO_00023_isGLB_extInf _).1 ⟨h, hh, h1, rfl⟩)
      ((TINT_PRO_00023_isLUB_extSup _).1 ⟨h, hh, h2, rfl⟩)
  refine ⟨hord_R, hord_L, ?_⟩
  constructor
  · intro hd
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds] at hd
    have hupR : TINT_DEF_00043_diniUpperRight a b f x ≤ .finite L := by
      by_contra hlt; push Not at hlt
      cases hval : TINT_DEF_00043_diniUpperRight a b f x with
      | negInf => rw [hval] at hlt; exact (nomatch hlt)
      | finite r =>
        rw [hval] at hlt; have hLr : L < r := hlt
        obtain ⟨δ, hδ, hδb⟩ := hd ((r - L) / 2) (by linarith)
        have hle : TINT_DEF_00043_diniUpperRight a b f x ≤
            TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min δ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) } :=
          (TINT_PRO_00023_isGLB_extInf _).1 ⟨δ, hδ, rfl⟩
        have hsup : TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min δ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) } ≤ .finite (L + (r - L) / 2) := by
          refine (TINT_PRO_00023_isLUB_extSup _).2 ?_
          rintro _ ⟨h, hh, hhδ, rfl⟩
          have hb := hδb (ne_of_gt hh) (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
          rw [Real.dist_eq] at hb
          have : (f (x + h) - f x) / h < L + (r - L) / 2 := by
            have h1 := (abs_lt.mp hb).2
            rw [show h⁻¹ • (f (x + h) - f x) = (f (x + h) - f x) / h by simp [div_eq_inv_mul]] at h1
            linarith
          exact le_of_lt (show (f (x + h) - f x) / h ≤ L + (r - L) / 2 by linarith |> fun _ => this)
        have := le_trans hle hsup; rw [hval] at this; linarith [show r ≤ L + (r - L) / 2 from this]
      | posInf =>
        obtain ⟨δ, hδ, hδb⟩ := hd 1 zero_lt_one
        have hle : TINT_DEF_00043_diniUpperRight a b f x ≤
            TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min δ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) } :=
          (TINT_PRO_00023_isGLB_extInf _).1 ⟨δ, hδ, rfl⟩
        have hsup : TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min δ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) } ≤ .finite (L + 1) := by
          refine (TINT_PRO_00023_isLUB_extSup _).2 ?_
          rintro _ ⟨h, hh, hhδ, rfl⟩
          have hb := hδb (ne_of_gt hh) (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
          rw [Real.dist_eq] at hb
          have h1 := (abs_lt.mp hb).2
          rw [show h⁻¹ • (f (x + h) - f x) = (f (x + h) - f x) / h by simp [div_eq_inv_mul]] at h1
          exact le_of_lt (show (f (x + h) - f x) / h < L + 1 by linarith)
        have := le_trans hle hsup; rw [hval] at this; exact (nomatch this)
    have hlowR : .finite L ≤ TINT_DEF_00043_diniLowerRight a b f x := by
      by_contra hlt; push Not at hlt
      cases hval : TINT_DEF_00043_diniLowerRight a b f x with
      | posInf => rw [hval] at hlt; exact (nomatch hlt)
      | finite r =>
        rw [hval] at hlt; have hrL : r < L := hlt
        obtain ⟨δ, hδ, hδb⟩ := hd ((L - r) / 2) (by linarith)
        have hge : TINT_PRO_00023_extInf { v | ∃ h, 0 < h ∧ h < min δ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) } ≤
            TINT_DEF_00043_diniLowerRight a b f x :=
          (TINT_PRO_00023_isLUB_extSup _).1 ⟨δ, hδ, rfl⟩
        have hinf : .finite (L - (L - r) / 2) ≤ TINT_PRO_00023_extInf { v | ∃ h, 0 < h ∧ h < min δ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) } := by
          refine (TINT_PRO_00023_isGLB_extInf _).2 ?_
          rintro _ ⟨h, hh, hhδ, rfl⟩
          have hb := hδb (ne_of_gt hh) (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
          rw [Real.dist_eq] at hb
          have h1 := (abs_lt.mp hb).1
          rw [show h⁻¹ • (f (x + h) - f x) = (f (x + h) - f x) / h by simp [div_eq_inv_mul]] at h1
          exact le_of_lt (show L - (L - r) / 2 < (f (x + h) - f x) / h by linarith)
        have := le_trans hinf hge; rw [hval] at this; linarith [show L - (L - r) / 2 ≤ r from this]
      | negInf =>
        obtain ⟨δ, hδ, hδb⟩ := hd 1 zero_lt_one
        have hge : TINT_PRO_00023_extInf { v | ∃ h, 0 < h ∧ h < min δ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) } ≤
            TINT_DEF_00043_diniLowerRight a b f x :=
          (TINT_PRO_00023_isLUB_extSup _).1 ⟨δ, hδ, rfl⟩
        have hinf : .finite (L - 1) ≤ TINT_PRO_00023_extInf { v | ∃ h, 0 < h ∧ h < min δ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) } := by
          refine (TINT_PRO_00023_isGLB_extInf _).2 ?_
          rintro _ ⟨h, hh, hhδ, rfl⟩
          have hb := hδb (ne_of_gt hh) (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
          rw [Real.dist_eq] at hb
          have h1 := (abs_lt.mp hb).1
          rw [show h⁻¹ • (f (x + h) - f x) = (f (x + h) - f x) / h by simp [div_eq_inv_mul]] at h1
          exact le_of_lt (show L - 1 < (f (x + h) - f x) / h by linarith)
        have := le_trans hinf hge; rw [hval] at this; exact (nomatch this)
    have hupL : TINT_DEF_00043_diniUpperLeft a b f x ≤ .finite L := by
      by_contra hlt; push Not at hlt
      cases hval : TINT_DEF_00043_diniUpperLeft a b f x with
      | negInf => rw [hval] at hlt; exact (nomatch hlt)
      | finite r =>
        rw [hval] at hlt; have hLr : L < r := hlt
        obtain ⟨δ, hδ, hδb⟩ := hd ((r - L) / 2) (by linarith)
        have hle : TINT_DEF_00043_diniUpperLeft a b f x ≤
            TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min δ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) } :=
          (TINT_PRO_00023_isGLB_extInf _).1 ⟨δ, hδ, rfl⟩
        have hsup : TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min δ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) } ≤ .finite (L + (r - L) / 2) := by
          refine (TINT_PRO_00023_isLUB_extSup _).2 ?_
          rintro _ ⟨h, hh, hhδ, rfl⟩
          have hb := hδb (show -h ≠ 0 by linarith) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
          rw [Real.dist_eq] at hb
          have h1 := (abs_lt.mp hb).2
          rw [show (-h)⁻¹ • (f (x + -h) - f x) = (f x - f (x - h)) / h by simp only [smul_eq_mul]; rw [show x + -h = x - h by ring]; field_simp [ne_of_gt hh]; ring] at h1
          exact le_of_lt (show (f x - f (x - h)) / h < L + (r - L) / 2 by linarith)
        have := le_trans hle hsup; rw [hval] at this; linarith [show r ≤ L + (r - L) / 2 from this]
      | posInf =>
        obtain ⟨δ, hδ, hδb⟩ := hd 1 zero_lt_one
        have hle : TINT_DEF_00043_diniUpperLeft a b f x ≤
            TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min δ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) } :=
          (TINT_PRO_00023_isGLB_extInf _).1 ⟨δ, hδ, rfl⟩
        have hsup : TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min δ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) } ≤ .finite (L + 1) := by
          refine (TINT_PRO_00023_isLUB_extSup _).2 ?_
          rintro _ ⟨h, hh, hhδ, rfl⟩
          have hb := hδb (show -h ≠ 0 by linarith) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
          rw [Real.dist_eq] at hb
          have h1 := (abs_lt.mp hb).2
          rw [show (-h)⁻¹ • (f (x + -h) - f x) = (f x - f (x - h)) / h by simp only [smul_eq_mul]; rw [show x + -h = x - h by ring]; field_simp [ne_of_gt hh]; ring] at h1
          exact le_of_lt (show (f x - f (x - h)) / h < L + 1 by linarith)
        have := le_trans hle hsup; rw [hval] at this; exact (nomatch this)
    have hlowL : .finite L ≤ TINT_DEF_00043_diniLowerLeft a b f x := by
      by_contra hlt; push Not at hlt
      cases hval : TINT_DEF_00043_diniLowerLeft a b f x with
      | posInf => rw [hval] at hlt; exact (nomatch hlt)
      | finite r =>
        rw [hval] at hlt; have hrL : r < L := hlt
        obtain ⟨δ, hδ, hδb⟩ := hd ((L - r) / 2) (by linarith)
        have hge : TINT_PRO_00023_extInf { v | ∃ h, 0 < h ∧ h < min δ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) } ≤
            TINT_DEF_00043_diniLowerLeft a b f x :=
          (TINT_PRO_00023_isLUB_extSup _).1 ⟨δ, hδ, rfl⟩
        have hinf : .finite (L - (L - r) / 2) ≤ TINT_PRO_00023_extInf { v | ∃ h, 0 < h ∧ h < min δ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) } := by
          refine (TINT_PRO_00023_isGLB_extInf _).2 ?_
          rintro _ ⟨h, hh, hhδ, rfl⟩
          have hb := hδb (show -h ≠ 0 by linarith) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
          rw [Real.dist_eq] at hb
          have h1 := (abs_lt.mp hb).1
          rw [show (-h)⁻¹ • (f (x + -h) - f x) = (f x - f (x - h)) / h by simp only [smul_eq_mul]; rw [show x + -h = x - h by ring]; field_simp [ne_of_gt hh]; ring] at h1
          exact le_of_lt (show L - (L - r) / 2 < (f x - f (x - h)) / h by linarith)
        have := le_trans hinf hge; rw [hval] at this; linarith [show L - (L - r) / 2 ≤ r from this]
      | negInf =>
        obtain ⟨δ, hδ, hδb⟩ := hd 1 zero_lt_one
        have hge : TINT_PRO_00023_extInf { v | ∃ h, 0 < h ∧ h < min δ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) } ≤
            TINT_DEF_00043_diniLowerLeft a b f x :=
          (TINT_PRO_00023_isLUB_extSup _).1 ⟨δ, hδ, rfl⟩
        have hinf : .finite (L - 1) ≤ TINT_PRO_00023_extInf { v | ∃ h, 0 < h ∧ h < min δ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) } := by
          refine (TINT_PRO_00023_isGLB_extInf _).2 ?_
          rintro _ ⟨h, hh, hhδ, rfl⟩
          have hb := hδb (show -h ≠ 0 by linarith) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh]; exact lt_of_lt_of_le hhδ (min_le_left _ _))
          rw [Real.dist_eq] at hb
          have h1 := (abs_lt.mp hb).1
          rw [show (-h)⁻¹ • (f (x + -h) - f x) = (f x - f (x - h)) / h by simp only [smul_eq_mul]; rw [show x + -h = x - h by ring]; field_simp [ne_of_gt hh]; ring] at h1
          exact le_of_lt (show L - 1 < (f x - f (x - h)) / h by linarith)
        have := le_trans hinf hge; rw [hval] at this; exact (nomatch this)
    exact ⟨le_antisymm hupR (le_trans hlowR hord_R), le_antisymm (le_trans hord_R hupR) hlowR,
           le_antisymm hupL (le_trans hlowL hord_L), le_antisymm (le_trans hord_L hupL) hlowL⟩
  · rintro ⟨hUR, hLR, hUL, hLL⟩
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hex_UR : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ h, 0 < h → h < min δ₁ (b - x) → (f (x + h) - f x) / h < L + ε := by
      have hlt : TINT_DEF_00043_diniUpperRight a b f x < .finite (L + ε) := by rw [hUR]; show L < L + ε; linarith
      have hex : ∃ u, (∃ δ₁ : ℝ, 0 < δ₁ ∧ u = TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min δ₁ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) }) ∧ u < .finite (L + ε) := by
        by_contra hnone; push Not at hnone
        exact not_lt_of_ge ((TINT_PRO_00023_isGLB_extInf _).2 fun u hu => hnone u hu) hlt
      obtain ⟨_, ⟨δ₁, hδ₁, rfl⟩, hδ₁lt⟩ := hex
      refine ⟨δ₁, hδ₁, fun h hh hhδ => ?_⟩
      exact show TINT_DEF_00015_ExtReal.finite ((f (x + h) - f x) / h) < .finite (L + ε) from
        lt_of_le_of_lt ((TINT_PRO_00023_isLUB_extSup { v | ∃ h, 0 < h ∧ h < min δ₁ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) }).1 ⟨h, hh, hhδ, rfl⟩) hδ₁lt
    have hex_LR : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ h, 0 < h → h < min δ₂ (b - x) → L - ε < (f (x + h) - f x) / h := by
      have hlt : .finite (L - ε) < TINT_DEF_00043_diniLowerRight a b f x := by rw [hLR]; show L - ε < L; linarith
      have hex : ∃ u, (∃ δ₂ : ℝ, 0 < δ₂ ∧ u = TINT_PRO_00023_extInf { v | ∃ h, 0 < h ∧ h < min δ₂ (b - x) ∧ v = .finite ((f (x + h) - f x) / h) }) ∧ .finite (L - ε) < u := by
        by_contra hnone; push Not at hnone
        exact not_lt_of_ge ((TINT_PRO_00023_isLUB_extSup _).2 fun u hu => hnone u hu) hlt
      obtain ⟨_, ⟨δ₂, hδ₂, rfl⟩, hδ₂gt⟩ := hex
      exact ⟨δ₂, hδ₂, fun h hh hhδ => show TINT_DEF_00015_ExtReal.finite (L - ε) < .finite _ from
        lt_of_lt_of_le hδ₂gt ((TINT_PRO_00023_isGLB_extInf _).1
          (show TINT_DEF_00015_ExtReal.finite ((f (x + h) - f x) / h) ∈ _ from ⟨h, hh, hhδ, rfl⟩))⟩
    have hex_UL : ∃ δ₃ : ℝ, 0 < δ₃ ∧ ∀ h, 0 < h → h < min δ₃ (x - a) → (f x - f (x - h)) / h < L + ε := by
      have hlt : TINT_DEF_00043_diniUpperLeft a b f x < .finite (L + ε) := by rw [hUL]; show L < L + ε; linarith
      have hex : ∃ u, (∃ δ₃ : ℝ, 0 < δ₃ ∧ u = TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min δ₃ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) }) ∧ u < .finite (L + ε) := by
        by_contra hnone; push Not at hnone
        exact not_lt_of_ge ((TINT_PRO_00023_isGLB_extInf _).2 fun u hu => hnone u hu) hlt
      obtain ⟨_, ⟨δ₃, hδ₃, rfl⟩, hδ₃lt⟩ := hex
      exact ⟨δ₃, hδ₃, fun h hh hhδ => show TINT_DEF_00015_ExtReal.finite _ < .finite (L + ε) from
        lt_of_le_of_lt ((TINT_PRO_00023_isLUB_extSup { v | ∃ h, 0 < h ∧ h < min δ₃ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) }).1 ⟨h, hh, hhδ, rfl⟩) hδ₃lt⟩
    have hex_LL : ∃ δ₄ : ℝ, 0 < δ₄ ∧ ∀ h, 0 < h → h < min δ₄ (x - a) → L - ε < (f x - f (x - h)) / h := by
      have hlt : .finite (L - ε) < TINT_DEF_00043_diniLowerLeft a b f x := by rw [hLL]; show L - ε < L; linarith
      have hex : ∃ u, (∃ δ₄ : ℝ, 0 < δ₄ ∧ u = TINT_PRO_00023_extInf { v | ∃ h, 0 < h ∧ h < min δ₄ (x - a) ∧ v = .finite ((f x - f (x - h)) / h) }) ∧ .finite (L - ε) < u := by
        by_contra hnone; push Not at hnone
        exact not_lt_of_ge ((TINT_PRO_00023_isLUB_extSup _).2 fun u hu => hnone u hu) hlt
      obtain ⟨_, ⟨δ₄, hδ₄, rfl⟩, hδ₄gt⟩ := hex
      exact ⟨δ₄, hδ₄, fun h hh hhδ => show TINT_DEF_00015_ExtReal.finite (L - ε) < .finite _ from
        lt_of_lt_of_le hδ₄gt ((TINT_PRO_00023_isGLB_extInf _).1
          (show TINT_DEF_00015_ExtReal.finite ((f x - f (x - h)) / h) ∈ _ from ⟨h, hh, hhδ, rfl⟩))⟩
    obtain ⟨δ₁, hδ₁, b₁⟩ := hex_UR; obtain ⟨δ₂, hδ₂, b₂⟩ := hex_LR
    obtain ⟨δ₃, hδ₃, b₃⟩ := hex_UL; obtain ⟨δ₄, hδ₄, b₄⟩ := hex_LL
    let δ := min (min (min δ₁ δ₂) (min δ₃ δ₄)) (min (b - x) (x - a))
    have hδ : 0 < δ := lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)) (lt_min (sub_pos.mpr hx.2) (sub_pos.mpr hx.1))
    refine ⟨δ, hδ, fun h hne hhd => ?_⟩
    rw [Real.dist_eq, sub_zero] at hhd; rw [Real.dist_eq]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hp : 0 < -h := by linarith
      have hlt : -h < δ := by rwa [abs_of_neg hneg] at hhd
      have hu := b₃ (-h) hp (lt_min (lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
        (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))))
      have hl := b₄ (-h) hp (lt_min (lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
        (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))))
      have heq : h⁻¹ • (f (x + h) - f x) = (f x - f (x - (-h))) / (-h) := by
        simp only [smul_eq_mul, sub_neg_eq_add]; field_simp [ne_of_lt hneg]; ring
      rw [heq, abs_lt]; constructor <;> linarith
    · have hlt : h < δ := by rwa [abs_of_pos hpos] at hhd
      have hu := b₁ h hpos (lt_min (lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
        (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))))
      have hl := b₂ h hpos (lt_min (lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
        (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))))
      have heq : h⁻¹ • (f (x + h) - f x) = (f (x + h) - f x) / h := by simp [div_eq_inv_mul]
      rw [heq, abs_lt]; constructor <;> linarith

/-! ### `TINT-PRO-00046` — Límites laterales y numerabilidad de discontinuidades de una monótona -/

/-- Límite lateral izquierdo `f(x⁻) := sup{f(t) : t ∈ [a, x)}` (con `f(a⁻) := f(a)`). -/
noncomputable def TINT_PRO_00046_leftLim (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ a then f a else sSup (f '' Set.Ico a x)

/-- Límite lateral derecho `f(x⁺) := inf{f(t) : t ∈ (x, b]}` (con `f(b⁺) := f(b)`). -/
noncomputable def TINT_PRO_00046_rightLim (b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if b ≤ x then f b else sInf (f '' Set.Ioc x b)

/-- `TINT-PRO-00046`: Límites laterales, continuidad lateral de `f(·⁺)`, cota de la suma finita
de saltos `∑ (f(x_k⁺) - f(x_k⁻)) ≤ f(b) - f(a)` y numerabilidad (inyección en `ℚ`) de `D_f`. -/
theorem TINT_PRO_00046_monotone_lateral_limits_and_countable_discont {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc a b)) :
    (∀ x ∈ Set.Icc a b,
      TINT_PRO_00046_leftLim a f x ≤ f x ∧ f x ≤ TINT_PRO_00046_rightLim b f x) ∧
    (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x < y →
      TINT_PRO_00046_rightLim b f x ≤ TINT_PRO_00046_leftLim a f y) ∧
    (∀ x ∈ Set.Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ s, x < s → s < min (x + δ) b →
      TINT_PRO_00046_rightLim b f x ≤ TINT_PRO_00046_rightLim b f s ∧
      TINT_PRO_00046_rightLim b f s < TINT_PRO_00046_rightLim b f x + ε) ∧
    (∀ x ∈ Set.Ioc a b, ∀ ε > 0, ∃ δ > 0, ∀ s, max (x - δ) a < s → s < x →
      TINT_PRO_00046_leftLim a f x - ε < TINT_PRO_00046_rightLim b f s ∧
      TINT_PRO_00046_rightLim b f s ≤ TINT_PRO_00046_leftLim a f x) ∧
    (∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Set.Icc a b) →
      ∑ x ∈ S, (TINT_PRO_00046_rightLim b f x - TINT_PRO_00046_leftLim a f x) ≤ f b - f a) ∧
    ({ x ∈ Set.Icc a b | TINT_PRO_00046_leftLim a f x < TINT_PRO_00046_rightLim b f x }).Countable := by
  have h1 : ∀ x ∈ Set.Icc a b,
      TINT_PRO_00046_leftLim a f x ≤ f x ∧ f x ≤ TINT_PRO_00046_rightLim b f x := fun x hx => by
    constructor
    · unfold TINT_PRO_00046_leftLim; split_ifs with hxa
      · rw [le_antisymm hxa hx.1]
      · refine csSup_le ⟨f a, a, ⟨le_rfl, lt_of_not_ge hxa⟩, rfl⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        exact hf ⟨ht.1, le_trans (le_of_lt ht.2) hx.2⟩ hx (le_of_lt ht.2)
    · unfold TINT_PRO_00046_rightLim; split_ifs with hbx
      · rw [le_antisymm hx.2 hbx]
      · refine le_csInf ⟨f b, b, ⟨lt_of_not_ge hbx, le_rfl⟩, rfl⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        exact hf hx ⟨le_trans hx.1 (le_of_lt ht.1), ht.2⟩ (le_of_lt ht.1)
  have h2 : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x < y →
      TINT_PRO_00046_rightLim b f x ≤ TINT_PRO_00046_leftLim a f y := fun x hx y hy hxy => by
    let z := (x + y) / 2
    have hz_x : x < z := by dsimp only [z]; linarith
    have hz_y : z < y := by dsimp only [z]; linarith
    have hzI : z ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hz_x), le_trans (le_of_lt hz_y) hy.2⟩
    have hL : TINT_PRO_00046_rightLim b f x ≤ f z := by
      unfold TINT_PRO_00046_rightLim; rw [if_neg (by linarith [hy.2])]
      exact csInf_le ⟨f x, fun _ ⟨t, ht, h⟩ => h ▸ hf hx ⟨le_trans hx.1 (le_of_lt ht.1), ht.2⟩ (le_of_lt ht.1)⟩
        ⟨z, ⟨hz_x, hzI.2⟩, rfl⟩
    have hR : f z ≤ TINT_PRO_00046_leftLim a f y := by
      unfold TINT_PRO_00046_leftLim; rw [if_neg (by linarith [hx.1])]
      exact le_csSup ⟨f y, fun _ ⟨t, ht, h⟩ => h ▸ hf ⟨ht.1, le_trans (le_of_lt ht.2) hy.2⟩ hy (le_of_lt ht.2)⟩
        ⟨z, ⟨hzI.1, hz_y⟩, rfl⟩
    exact le_trans hL hR
  have h3 : ∀ x ∈ Set.Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ s, x < s → s < min (x + δ) b →
      TINT_PRO_00046_rightLim b f x ≤ TINT_PRO_00046_rightLim b f s ∧
      TINT_PRO_00046_rightLim b f s < TINT_PRO_00046_rightLim b f x + ε := fun x hx ε hε => by
    have hbdd : BddBelow (f '' Set.Ioc x b) := ⟨f x, fun _ ⟨t, ht, h⟩ => h ▸ hf ⟨hx.1, le_of_lt hx.2⟩ ⟨le_trans hx.1 (le_of_lt ht.1), ht.2⟩ (le_of_lt ht.1)⟩
    have hne : (f '' Set.Ioc x b).Nonempty := ⟨f b, b, ⟨hx.2, le_rfl⟩, rfl⟩
    have hrx : TINT_PRO_00046_rightLim b f x = sInf (f '' Set.Ioc x b) := by unfold TINT_PRO_00046_rightLim; rw [if_neg (not_le_of_gt hx.2)]
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀lt⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf (f '' Set.Ioc x b) < sInf (f '' Set.Ioc x b) + ε)
    refine ⟨t₀ - x, by linarith [ht₀.1], fun s hs hs' => ?_⟩
    have hs_lt_t0 : s < t₀ := by linarith [lt_of_lt_of_le hs' (min_le_left _ _)]
    have hs_I : s ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hs), le_of_lt (lt_of_lt_of_le hs' (min_le_right _ _))⟩
    have hrs : TINT_PRO_00046_rightLim b f s = sInf (f '' Set.Ioc s b) := by unfold TINT_PRO_00046_rightLim; rw [if_neg (not_le_of_gt (lt_of_lt_of_le hs' (min_le_right _ _)))]
    constructor
    · rw [hrx, hrs]; exact csInf_le_csInf hbdd ⟨f b, b, ⟨lt_of_lt_of_le hs' (min_le_right _ _), le_rfl⟩, rfl⟩
        (Set.image_mono fun t ht => ⟨lt_trans hs ht.1, ht.2⟩)
    · rw [hrx, hrs]
      have hle_t0 : sInf (f '' Set.Ioc s b) ≤ f t₀ :=
        csInf_le ⟨f s, fun _ ⟨t, ht, h⟩ => h ▸ hf hs_I ⟨le_trans hs_I.1 (le_of_lt ht.1), ht.2⟩ (le_of_lt ht.1)⟩
          ⟨t₀, ⟨hs_lt_t0, ht₀.2⟩, rfl⟩
      linarith
  have h4 : ∀ x ∈ Set.Ioc a b, ∀ ε > 0, ∃ δ > 0, ∀ s, max (x - δ) a < s → s < x →
      TINT_PRO_00046_leftLim a f x - ε < TINT_PRO_00046_rightLim b f s ∧
      TINT_PRO_00046_rightLim b f s ≤ TINT_PRO_00046_leftLim a f x := fun x hx ε hε => by
    have hbdd : BddAbove (f '' Set.Ico a x) := ⟨f x, fun _ ⟨t, ht, h⟩ => h ▸ hf ⟨ht.1, le_trans (le_of_lt ht.2) hx.2⟩ ⟨le_of_lt hx.1, hx.2⟩ (le_of_lt ht.2)⟩
    have hne : (f '' Set.Ico a x).Nonempty := ⟨f a, a, ⟨le_rfl, hx.1⟩, rfl⟩
    have hlx : TINT_PRO_00046_leftLim a f x = sSup (f '' Set.Ico a x) := by unfold TINT_PRO_00046_leftLim; rw [if_neg (not_le_of_gt hx.1)]
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀gt⟩ := exists_lt_of_lt_csSup hne (by linarith : sSup (f '' Set.Ico a x) - ε < sSup (f '' Set.Ico a x))
    refine ⟨x - t₀, by linarith [ht₀.2], fun s hs hsx => ?_⟩
    have hs_gt_t0 : t₀ < s := by linarith [lt_of_le_of_lt (le_max_left _ _) hs]
    have hs_I : s ∈ Set.Icc a b := ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs), le_trans (le_of_lt hsx) hx.2⟩
    constructor
    · rw [hlx]
      have hfs : f t₀ ≤ f s := hf ⟨ht₀.1, le_trans (le_of_lt ht₀.2) hx.2⟩ hs_I (le_of_lt hs_gt_t0)
      linarith [(h1 s hs_I).2]
    · exact h2 s hs_I x ⟨le_of_lt hx.1, hx.2⟩ hsx
  have h5 : ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Set.Icc a b) →
      ∑ x ∈ S, (TINT_PRO_00046_rightLim b f x - TINT_PRO_00046_leftLim a f x) ≤ f b - f a := fun S hS => by
    have haux : ∀ (L : List ℝ), L.Pairwise (· < ·) → (∀ x ∈ L, x ∈ Set.Icc a b) →
        ∀ lo hi : ℝ, lo ∈ Set.Icc a b → hi ∈ Set.Icc a b → lo ≤ hi →
        (∀ x ∈ L, lo ≤ x ∧ x ≤ hi) →
        (L.map fun x => TINT_PRO_00046_rightLim b f x - TINT_PRO_00046_leftLim a f x).sum ≤
          TINT_PRO_00046_rightLim b f hi - TINT_PRO_00046_leftLim a f lo := by
      intro L; induction L with
      | nil =>
        intro _ _ lo hi hlo hhi hlohi_le _
        simp only [List.map_nil, List.sum_nil]
        linarith [(h1 lo hlo).1, (h1 hi hhi).2, hf hlo hhi hlohi_le]
      | cons x xs ih =>
        intro hpw hmem lo hi hlo hhi _ hlohi
        have hxI := hmem x (by simp)
        have hxs_mem : ∀ y ∈ xs, y ∈ Set.Icc a b := fun y hy => hmem y (by simp [hy])
        have hpw_xs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hx_lt_xs : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hpw).1
        simp only [List.map_cons, List.sum_cons]
        cases xs with
        | nil =>
          simp only [List.map_nil, List.sum_nil, add_zero]
          have hxl := (hlohi x (by simp)).1
          have hxh := (hlohi x (by simp)).2
          have hle_lo : TINT_PRO_00046_leftLim a f lo ≤ TINT_PRO_00046_leftLim a f x := by
            rcases eq_or_lt_of_le hxl with rfl | hlt
            · exact le_rfl
            · exact le_trans (h1 lo hlo).1 (le_trans (h1 lo hlo).2 (h2 lo hlo x hxI hlt))
          have hle_hi : TINT_PRO_00046_rightLim b f x ≤ TINT_PRO_00046_rightLim b f hi := by
            rcases eq_or_lt_of_le hxh with rfl | hlt
            · exact le_rfl
            · exact le_trans (h2 x hxI hi hhi hlt) (le_trans (h1 hi hhi).1 (h1 hi hhi).2)
          linarith
        | cons y ys =>
          have hyI := hxs_mem y (by simp)
          have hxy : x < y := hx_lt_xs y (by simp)
          have hrest := ih hpw_xs hxs_mem y hi hyI hhi (hlohi y (by simp)).2 fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hys
            · exact ⟨le_rfl, (hlohi z (by simp)).2⟩
            · exact ⟨le_of_lt ((List.pairwise_cons.mp hpw_xs).1 z hys), (hlohi z (by simp [hz])).2⟩
          have hle_lo : TINT_PRO_00046_leftLim a f lo ≤ TINT_PRO_00046_leftLim a f x := by
            rcases eq_or_lt_of_le (hlohi x (by simp)).1 with rfl | hlt
            · exact le_rfl
            · exact le_trans (h1 lo hlo).1 (le_trans (h1 lo hlo).2 (h2 lo hlo x hxI hlt))
          have hgap := h2 x hxI y hyI hxy
          linarith
    have hsort := S.sort (· ≤ ·)
    by_cases hSe : S = ∅
    · subst hSe; simp only [Finset.sum_empty]; linarith [hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)]
    · have hpw : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
        have h1' := S.pairwise_sort (· ≤ ·)
        have hnd := S.sort_nodup (· ≤ ·)
        exact List.Pairwise.imp₂ (fun x y hle hne => lt_of_le_of_ne hle hne) h1' hnd
      have hres := haux (S.sort (· ≤ ·)) hpw
        (fun x hx => hS x ((Finset.mem_sort _).mp hx)) a b
        ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)
        (fun x hx => hS x ((Finset.mem_sort _).mp hx))
      have hrb : TINT_PRO_00046_rightLim b f b = f b := by unfold TINT_PRO_00046_rightLim; rw [if_pos le_rfl]
      have hla : TINT_PRO_00046_leftLim a f a = f a := by unfold TINT_PRO_00046_leftLim; rw [if_pos le_rfl]
      rw [hrb, hla] at hres
      rwa [show ∑ x ∈ S, (TINT_PRO_00046_rightLim b f x - TINT_PRO_00046_leftLim a f x) =
        ((S.sort (· ≤ ·)).map fun x => TINT_PRO_00046_rightLim b f x - TINT_PRO_00046_leftLim a f x).sum from by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl]
  have h6 : ({ x ∈ Set.Icc a b | TINT_PRO_00046_leftLim a f x < TINT_PRO_00046_rightLim b f x }).Countable := by
    let D := { x ∈ Set.Icc a b | TINT_PRO_00046_leftLim a f x < TINT_PRO_00046_rightLim b f x }
    have hex_q : ∀ x ∈ D, ∃ q : ℚ, TINT_PRO_00046_leftLim a f x < (q : ℝ) ∧ (q : ℝ) < TINT_PRO_00046_rightLim b f x :=
      fun x hx => exists_rat_btwn hx.2
    let φ : D → ℚ := fun x => (hex_q x.1 x.2).choose
    have hinj : Function.Injective φ := fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq => by
      have hq1 := (hex_q x₁ hx₁).choose_spec
      have hq2 := (hex_q x₂ hx₂).choose_spec
      change TINT_PRO_00046_leftLim a f x₁ < (φ ⟨x₁, hx₁⟩ : ℝ) ∧ (φ ⟨x₁, hx₁⟩ : ℝ) < TINT_PRO_00046_rightLim b f x₁ at hq1
      change TINT_PRO_00046_leftLim a f x₂ < (φ ⟨x₂, hx₂⟩ : ℝ) ∧ (φ ⟨x₂, hx₂⟩ : ℝ) < TINT_PRO_00046_rightLim b f x₂ at hq2
      rw [hEq] at hq1
      by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
      · linarith [h2 x₁ hx₁.1 x₂ hx₂.1 hlt, hq1.2, hq2.1]
      · linarith [h2 x₂ hx₂.1 x₁ hx₁.1 hgt, hq2.2, hq1.1]
    haveI : Countable D := Function.Injective.countable hinj
    exact Set.to_countable D
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### `TINT-LEM-00013` — Lema del sol naciente de F. Riesz (1932) para continuas -/

/-- `TINT-LEM-00013`: Lema del sol naciente de F. Riesz (1932) para toda `g ∈ C([a, b])`. -/
theorem TINT_LEM_00013_rising_sun_continuous {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) :
    let O : Set ℝ := { x ∈ Set.Ioo a b | ∃ y ∈ Set.Ioc x b, g x < g y }
    IsOpen O ∧
    O ⊆ Set.Ioo a b ∧
    ∀ x ∈ O,
      let ak := openCompLeft O a x
      let bk := openCompRight O b x
      ak < x ∧ x < bk ∧ a ≤ ak ∧ bk ≤ b ∧ Set.Ioo ak bk ⊆ O ∧
      g ak ≤ g bk ∧ (a < ak → g ak = g bk) := by
  intro O
  have _ := hab
  have hO_sub : O ⊆ Set.Ioo a b := fun _ hx => hx.1
  have hO_open : IsOpen O := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxI, y, hy, hgx⟩
    have hcont := Metric.continuousWithinAt_iff.mp (hg x ⟨le_of_lt hxI.1, le_of_lt hxI.2⟩)
      (g y - g x) (by linarith)
    obtain ⟨δ, hδ, hδg⟩ := hcont
    let δ' := min δ (min (x - a) (y - x))
    have hδ' : 0 < δ' := lt_min hδ (lt_min (by linarith [hxI.1]) (by linarith [hy.1]))
    refine ⟨δ', hδ', fun t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hta : a < t := by linarith [(abs_lt.mp ht).1, min_le_right δ (min (x - a) (y - x)), min_le_left (x - a) (y - x)]
    have hty : t < y := by linarith [(abs_lt.mp ht).2, min_le_right δ (min (x - a) (y - x)), min_le_right (x - a) (y - x)]
    have htb : t < b := by
      by_cases hyb : y < b
      · exact lt_trans hty hyb
      · exact lt_of_lt_of_le hty hy.2
    have hgt : g t < g y := by
      have hd := hδg ⟨le_of_lt hta, le_of_lt htb⟩ (by rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_left _ _))
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    exact ⟨⟨hta, htb⟩, y, ⟨hty, hy.2⟩, hgt⟩
  refine ⟨hO_open, hO_sub, fun x hx => ?_⟩
  have hcp := (openComp_props hO_open hO_sub).1 x hx
  set ak := openCompLeft O a x
  set bk := openCompRight O b x
  have hlt_all : ∀ z ∈ Set.Ioo ak bk, g z < g bk := fun z hz => by
    have hzO : z ∈ O := hcp.2.2.2.2.1 hz
    have hcomp_eq : IsCompact (Set.Icc z b) := isCompact_Icc
    obtain ⟨y, hyI, hymax⟩ := hcomp_eq.exists_isMaxOn ⟨z, ⟨le_rfl, le_of_lt hzO.1.2⟩⟩
      (hg.mono fun t ht => ⟨le_trans (le_of_lt hzO.1.1) ht.1, ht.2⟩)
    have hy_ne_z : y ≠ z := fun heq => by
      subst heq; obtain ⟨w, hw, hgw⟩ := hzO.2
      exact not_lt_of_ge (hymax ⟨le_of_lt hw.1, hw.2⟩) hgw
    have hy_ge_bk : bk ≤ y := by
      by_contra hlt; push Not at hlt
      have hyO : y ∈ O := hcp.2.2.2.2.1 ⟨lt_trans hz.1 (lt_of_le_of_ne hyI.1 (Ne.symm hy_ne_z)), hlt⟩
      obtain ⟨w, hw, hgw⟩ := hyO.2
      exact not_lt_of_ge (hymax ⟨le_trans hyI.1 (le_of_lt hw.1), hw.2⟩) hgw
    have hgz_lt_y : g z < g y := by
      obtain ⟨w, hw, hgw⟩ := hzO.2
      exact lt_of_lt_of_le hgw (hymax ⟨le_of_lt hw.1, hw.2⟩)
    rcases eq_or_lt_of_le hy_ge_bk with rfl | hgt
    · exact hgz_lt_y
    · have hbk_lt_b : bk < b := lt_of_lt_of_le hgt hyI.2
      have hbk_gt_a : a < bk := lt_trans (lt_of_le_of_lt hcp.2.2.1 hcp.1) hcp.2.1
      have hgy_le : g y ≤ g bk := by
        by_contra hgt_g; push Not at hgt_g
        exact hcp.2.2.2.2.2.2 ⟨⟨hbk_gt_a, hbk_lt_b⟩, y, ⟨hgt, hyI.2⟩, hgt_g⟩
      exact lt_of_lt_of_le hgz_lt_y hgy_le
  have hle : g ak ≤ g bk := by
    by_contra hgt; push Not at hgt
    have hc := Metric.continuousWithinAt_iff.mp (hg ak ⟨hcp.2.2.1, le_trans (le_of_lt (lt_trans hcp.1 hcp.2.1)) hcp.2.2.2.1⟩)
      (g ak - g bk) (by linarith)
    obtain ⟨δ, hδ, hδg⟩ := hc
    let z := ak + min δ (bk - ak) / 2
    have hz_in : z ∈ Set.Ioo ak bk := by
      dsimp only [z]; constructor <;> [linarith [lt_min hδ (show 0 < bk - ak by linarith [hcp.1, hcp.2.1])];
        linarith [min_le_right δ (bk - ak), show 0 < bk - ak by linarith [hcp.1, hcp.2.1]]]
    have hd := hδg ⟨le_trans hcp.2.2.1 (le_of_lt hz_in.1), le_trans (le_of_lt hz_in.2) hcp.2.2.2.1⟩
      (by rw [Real.dist_eq, abs_of_pos (by linarith [hz_in.1])]; dsimp only [z]; linarith [min_le_left δ (bk - ak), lt_min hδ (show 0 < bk - ak by linarith [hcp.1, hcp.2.1])])
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1, hlt_all z hz_in]
  refine ⟨hcp.1, hcp.2.1, hcp.2.2.1, hcp.2.2.2.1, hcp.2.2.2.2.1, hle, fun hak => ?_⟩
  have hge : g bk ≤ g ak := by
    by_contra hgt; push Not at hgt
    have hak_lt_b : ak < b := lt_of_lt_of_le (lt_trans hcp.1 hcp.2.1) hcp.2.2.2.1
    exact hcp.2.2.2.2.2.1 ⟨⟨hak, hak_lt_b⟩, bk, ⟨lt_trans hcp.1 hcp.2.1, hcp.2.2.2.1⟩, hgt⟩
  exact le_antisymm hle hge

/-! ### `TINT-PRO-00047` — Lema del sol naciente bilateral para no decrecientes (sin elección) -/

/-- Bisección determinista de un intervalo `[p₀, q₀]` preservando `sSup (g '' [p_j, q_j]) = M`
(sin ninguna forma del axioma de elección). -/
private noncomputable def bisectSeq (g : ℝ → ℝ) (M : ℝ) (p₀ q₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (p₀, q₀)
  | j + 1 =>
    let pq := bisectSeq g M p₀ q₀ j
    let m := (pq.1 + pq.2) / 2
    if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)

private theorem bisectSeq_spec {g : ℝ → ℝ} {p₀ q₀ : ℝ} (hpq : p₀ ≤ q₀)
    (hba : BddAbove (g '' Set.Icc p₀ q₀)) :
    let M := sSup (g '' Set.Icc p₀ q₀)
    ∃ yStar ∈ Set.Icc p₀ q₀,
      (∀ j, (bisectSeq g M p₀ q₀ j).1 ≤ yStar ∧ yStar ≤ (bisectSeq g M p₀ q₀ j).2 ∧
            (bisectSeq g M p₀ q₀ j).2 - (bisectSeq g M p₀ q₀ j).1 = (q₀ - p₀) / (2 : ℝ) ^ j ∧
            sSup (g '' Set.Icc (bisectSeq g M p₀ q₀ j).1 (bisectSeq g M p₀ q₀ j).2) = M) := by
  intro M
  have hind : ∀ j : ℕ,
      p₀ ≤ (bisectSeq g M p₀ q₀ j).1 ∧
      (bisectSeq g M p₀ q₀ j).1 ≤ (bisectSeq g M p₀ q₀ j).2 ∧
      (bisectSeq g M p₀ q₀ j).2 ≤ q₀ ∧
      (bisectSeq g M p₀ q₀ j).2 - (bisectSeq g M p₀ q₀ j).1 = (q₀ - p₀) / (2 : ℝ) ^ j ∧
      sSup (g '' Set.Icc (bisectSeq g M p₀ q₀ j).1 (bisectSeq g M p₀ q₀ j).2) = M := fun j => by
    induction j with
    | zero => exact ⟨le_rfl, hpq, le_rfl, by simp [bisectSeq], rfl⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3, hlen, hsup⟩ := ih
      let pq := bisectSeq g M p₀ q₀ j
      let m := (pq.1 + pq.2) / 2
      have hmid1 : pq.1 ≤ m := by dsimp only [m]; linarith
      have hmid2 : m ≤ pq.2 := by dsimp only [m]; linarith
      have hunion : Set.Icc pq.1 pq.2 = Set.Icc pq.1 m ∪ Set.Icc m pq.2 := by
        ext t; simp only [Set.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨a, b⟩ => if h : t ≤ m then Or.inl ⟨a, h⟩ else Or.inr ⟨le_of_not_ge h, b⟩,
               fun h => h.elim (fun ⟨a, b⟩ => ⟨a, le_trans b hmid2⟩) (fun ⟨a, b⟩ => ⟨le_trans hmid1 a, b⟩)⟩
      have hba1 : BddAbove (g '' Set.Icc pq.1 m) := hba.mono (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨le_trans h1 ht.1, le_trans ht.2 (le_trans hmid2 h3)⟩, rfl⟩)
      have hba2 : BddAbove (g '' Set.Icc m pq.2) := hba.mono (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨le_trans h1 (le_trans hmid1 ht.1), le_trans ht.2 h3⟩, rfl⟩)
      have hne1 : (g '' Set.Icc pq.1 m).Nonempty := ⟨g pq.1, pq.1, ⟨le_rfl, hmid1⟩, rfl⟩
      have hne2 : (g '' Set.Icc m pq.2).Nonempty := ⟨g pq.2, pq.2, ⟨hmid2, le_rfl⟩, rfl⟩
      have hs1_le : sSup (g '' Set.Icc pq.1 m) ≤ M := by
        rw [← hsup]; exact csSup_le_csSup (hba.mono (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨le_trans h1 ht.1, le_trans ht.2 h3⟩, rfl⟩))
          hne1 (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht.1, le_trans ht.2 hmid2⟩, rfl⟩)
      have hs2_le : sSup (g '' Set.Icc m pq.2) ≤ M := by
        rw [← hsup]; exact csSup_le_csSup (hba.mono (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨le_trans h1 ht.1, le_trans ht.2 h3⟩, rfl⟩))
          hne2 (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨le_trans hmid1 ht.1, ht.2⟩, rfl⟩)
      have hmax : sSup (g '' Set.Icc pq.1 m) = M ∨ sSup (g '' Set.Icc m pq.2) = M := by
        by_contra hneither; push Not at hneither
        have hlt1 : sSup (g '' Set.Icc pq.1 m) < M := lt_of_le_of_ne hs1_le hneither.1
        have hlt2 : sSup (g '' Set.Icc m pq.2) < M := lt_of_le_of_ne hs2_le hneither.2
        have hle_max : M ≤ max (sSup (g '' Set.Icc pq.1 m)) (sSup (g '' Set.Icc m pq.2)) := by
          rw [← hsup]; refine csSup_le ⟨g pq.1, pq.1, ⟨le_rfl, h2⟩, rfl⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          rw [hunion] at ht
          rcases ht with ht1 | ht2
          · exact le_trans (le_csSup hba1 ⟨t, ht1, rfl⟩) (le_max_left _ _)
          · exact le_trans (le_csSup hba2 ⟨t, ht2, rfl⟩) (le_max_right _ _)
        exact not_lt_of_ge hle_max (max_lt hlt1 hlt2)
      show p₀ ≤ (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).1 ∧
        (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).1 ≤
          (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).2 ∧
        (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).2 ≤ q₀ ∧
        (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).2 -
          (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).1 = (q₀ - p₀) / (2 : ℝ) ^ (j + 1) ∧
        sSup (g '' Set.Icc (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).1
          (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).2) = M
      by_cases hc : sSup (g '' Set.Icc pq.1 m) = M
      · rw [if_pos hc]
        exact ⟨h1, hmid1, le_trans hmid2 h3, by dsimp only [m, pq] at *; rw [pow_succ]; rw [← div_div, ← hlen]; ring, hc⟩
      · rw [if_neg hc]
        exact ⟨le_trans h1 hmid1, hmid2, h3, by dsimp only [m, pq] at *; rw [pow_succ]; rw [← div_div, ← hlen]; ring, hmax.resolve_left hc⟩
  have hmono_L : Monotone (fun j => (bisectSeq g M p₀ q₀ j).1) := monotone_nat_of_le_succ fun j => by
    let pq := bisectSeq g M p₀ q₀ j
    let m := (pq.1 + pq.2) / 2
    show pq.1 ≤ (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).1
    have h12 : pq.1 ≤ pq.2 := (hind j).2.1
    split_ifs <;> dsimp only [m] <;> linarith
  have hanti_R : Antitone (fun j => (bisectSeq g M p₀ q₀ j).2) := antitone_nat_of_succ_le fun j => by
    let pq := bisectSeq g M p₀ q₀ j
    let m := (pq.1 + pq.2) / 2
    show (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).2 ≤ pq.2
    have h12 : pq.1 ≤ pq.2 := (hind j).2.1
    split_ifs <;> dsimp only [m] <;> linarith
  let yStar := sSup (Set.range fun j => (bisectSeq g M p₀ q₀ j).1)
  have hbdd_L : BddAbove (Set.range fun j => (bisectSeq g M p₀ q₀ j).1) := ⟨q₀, by rintro _ ⟨j, rfl⟩; exact le_trans (hind j).2.1 (hind j).2.2.1⟩
  have hy_ge : ∀ j, (bisectSeq g M p₀ q₀ j).1 ≤ yStar := fun j => le_csSup hbdd_L ⟨j, rfl⟩
  have hy_le : ∀ j, yStar ≤ (bisectSeq g M p₀ q₀ j).2 := fun j => csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨i, hi⟩ => by
    subst hi; rcases le_or_gt i j with hij | hji
    · exact le_trans (hmono_L hij) (hind j).2.1
    · exact le_trans (hind i).2.1 (hanti_R (le_of_lt hji))
  refine ⟨yStar, ⟨hy_ge 0, hy_le 0⟩, fun j => ⟨hy_ge j, hy_le j, (hind j).2.2.2.1, (hind j).2.2.2.2⟩⟩

/-- `TINT-PRO-00047`: Lema del sol naciente bilateral para toda función no decreciente
`f` sobre `[a, b]` (`a < b`) y todo `c > 0`, demostrado por bisección determinista. -/
theorem TINT_PRO_00047_rising_sun_monotone_bilateral {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc a b)) :
    let Opos : Set ℝ := { x ∈ Set.Ioo a b | ∃ y ∈ Set.Ioc x b, f x |> fun _ =>
      f y - c * y > TINT_PRO_00046_rightLim b f x - c * x }
    let Oneg : Set ℝ := { x ∈ Set.Ioo a b | ∃ w ∈ Set.Ico a x,
      f w - c * w > TINT_PRO_00046_rightLim b f x - c * x }
    IsOpen Opos ∧ Opos ⊆ Set.Ioo a b ∧
    (∀ x ∈ Opos, c * (openCompRight Opos b x - openCompLeft Opos a x) ≤
      TINT_PRO_00046_rightLim b f (openCompRight Opos b x) - TINT_PRO_00046_rightLim b f (openCompLeft Opos a x)) ∧
    TINT_DEF_00022_lebesgueMeasure1D Opos ≤ ofReal ((f b - f a) / c) ∧
    IsOpen Oneg ∧ Oneg ⊆ Set.Ioo a b ∧
    (∀ x ∈ Oneg, TINT_PRO_00046_leftLim a f (openCompRight Oneg b x) -
        TINT_PRO_00046_rightLim b f (openCompLeft Oneg a x) ≤
      c * (openCompRight Oneg b x - openCompLeft Oneg a x)) := by
  intro Opos Oneg
  have hlat := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hf
  let g : ℝ → ℝ := fun t => f t - c * t
  let gp : ℝ → ℝ := fun t => TINT_PRO_00046_rightLim b f t - c * t
  have hOpos_sub : Opos ⊆ Set.Ioo a b := fun _ hx => hx.1
  have hOneg_sub : Oneg ⊆ Set.Ioo a b := fun _ hx => hx.1
  have hOpos_open : IsOpen Opos := by
    rw [Metric.isOpen_iff]
    rintro x₀ ⟨hx₀I, y, hy, hgy⟩
    have hε : 0 < g y - gp x₀ := by dsimp only [g, gp]; linarith
    obtain ⟨δr, hδr, hδrb⟩ := hlat.2.2.1 x₀ ⟨le_of_lt hx₀I.1, hx₀I.2⟩ (g y - gp x₀) hε
    let δ := min (min (x₀ - a) (min (y - x₀) δr)) ((g y - gp x₀) / (2 * c))
    have hδ : 0 < δ := lt_min (lt_min (by linarith [hx₀I.1]) (lt_min (by linarith [hy.1]) hδr)) (by positivity)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hxa : a < x := by
      have h1 : x₀ - x < x₀ - a := lt_of_lt_of_le (by linarith [(abs_lt.mp hx).1])
        (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith
    have hxy : x < y := by
      have h1 : x - x₀ < y - x₀ := lt_of_lt_of_le (by linarith [(abs_lt.mp hx).2])
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      linarith
    have hxb : x < b := lt_of_lt_of_le hxy hy.2
    refine ⟨⟨hxa, hxb⟩, y, ⟨hxy, hy.2⟩, ?_⟩
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · have hmono_r : TINT_PRO_00046_rightLim b f x ≤ TINT_PRO_00046_rightLim b f x₀ :=
        le_trans (hlat.2.1 x ⟨le_of_lt hxa, le_of_lt hxb⟩ x₀ ⟨le_of_lt hx₀I.1, le_of_lt hx₀I.2⟩ hlt)
          (le_trans (hlat.1 x₀ ⟨le_of_lt hx₀I.1, le_of_lt hx₀I.2⟩).1 (hlat.1 x₀ ⟨le_of_lt hx₀I.1, le_of_lt hx₀I.2⟩).2)
      have hdist : x₀ - x < (g y - gp x₀) / (2 * c) :=
        lt_of_lt_of_le (by linarith [(abs_lt.mp hx).1]) (min_le_right _ _)
      have : c * (x₀ - x) < (g y - gp x₀) / 2 := by have := mul_lt_mul_of_pos_left hdist hc; field_simp at this; linarith
      dsimp only [g, gp] at *; linarith
    · exact hgy
    · have hbr := (hδrb x hgt (lt_min (by
        have h1 : x - x₀ < δr := lt_of_lt_of_le (by linarith [(abs_lt.mp hx).2])
          (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        linarith) hxb)).2
      dsimp only [g, gp] at *; nlinarith
  have hOneg_open : IsOpen Oneg := by
    rw [Metric.isOpen_iff]
    rintro x₀ ⟨hx₀I, w, hw, hgw⟩
    have hε : 0 < g w - gp x₀ := by dsimp only [g, gp]; linarith
    obtain ⟨δr, hδr, hδrb⟩ := hlat.2.2.1 x₀ ⟨le_of_lt hx₀I.1, hx₀I.2⟩ (g w - gp x₀) hε
    let δ := min (min (x₀ - w) (min (b - x₀) δr)) ((g w - gp x₀) / (2 * c))
    have hδ : 0 < δ := lt_min (lt_min (by linarith [hw.2]) (lt_min (by linarith [hx₀I.2]) hδr)) (by positivity)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hwx : w < x := by
      have h1 : x₀ - x < x₀ - w := lt_of_lt_of_le (by linarith [(abs_lt.mp hx).1])
        (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith
    have hxa : a < x := lt_of_le_of_lt hw.1 hwx
    have hxb : x < b := by
      have h1 : x - x₀ < b - x₀ := lt_of_lt_of_le (by linarith [(abs_lt.mp hx).2])
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      linarith
    refine ⟨⟨hxa, hxb⟩, w, ⟨hw.1, hwx⟩, ?_⟩
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · have hmono_r : TINT_PRO_00046_rightLim b f x ≤ TINT_PRO_00046_rightLim b f x₀ :=
        le_trans (hlat.2.1 x ⟨le_of_lt hxa, le_of_lt hxb⟩ x₀ ⟨le_of_lt hx₀I.1, le_of_lt hx₀I.2⟩ hlt)
          (le_trans (hlat.1 x₀ ⟨le_of_lt hx₀I.1, le_of_lt hx₀I.2⟩).1 (hlat.1 x₀ ⟨le_of_lt hx₀I.1, le_of_lt hx₀I.2⟩).2)
      have hdist : x₀ - x < (g w - gp x₀) / (2 * c) :=
        lt_of_lt_of_le (by linarith [(abs_lt.mp hx).1]) (min_le_right _ _)
      have : c * (x₀ - x) < (g w - gp x₀) / 2 := by have := mul_lt_mul_of_pos_left hdist hc; field_simp at this; linarith
      dsimp only [g, gp] at *; linarith
    · exact hgw
    · have hbr := (hδrb x hgt (lt_min (by
        have h1 : x - x₀ < δr := lt_of_lt_of_le (by linarith [(abs_lt.mp hx).2])
          (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        linarith) hxb)).2
      dsimp only [g, gp] at *; nlinarith
  -- Cota `M ≤ g_+(yStar)` a partir de la bisección determinista
  have hM_le_gp : ∀ p₀ q₀ : ℝ, a ≤ p₀ → p₀ ≤ q₀ → q₀ ≤ b →
      ∃ yStar ∈ Set.Icc p₀ q₀,
        sSup (g '' Set.Icc p₀ q₀) ≤ gp yStar ∧
        ∀ j, (bisectSeq g (sSup (g '' Set.Icc p₀ q₀)) p₀ q₀ j).1 ≤ yStar ∧
             yStar ≤ (bisectSeq g (sSup (g '' Set.Icc p₀ q₀)) p₀ q₀ j).2 ∧
             (bisectSeq g (sSup (g '' Set.Icc p₀ q₀)) p₀ q₀ j).2 -
               (bisectSeq g (sSup (g '' Set.Icc p₀ q₀)) p₀ q₀ j).1 = (q₀ - p₀) / (2 : ℝ) ^ j ∧
             sSup (g '' Set.Icc (bisectSeq g (sSup (g '' Set.Icc p₀ q₀)) p₀ q₀ j).1
               (bisectSeq g (sSup (g '' Set.Icc p₀ q₀)) p₀ q₀ j).2) = sSup (g '' Set.Icc p₀ q₀) := fun p₀ q₀ hp₀ hpq hq₀ => by
    have hbdd : BddAbove (g '' Set.Icc p₀ q₀) := ⟨f b - c * a, fun _ ⟨t, ht, h⟩ => by
      subst h; dsimp only [g]
      have hft := hf ⟨le_trans hp₀ ht.1, le_trans ht.2 hq₀⟩ ⟨le_of_lt hab, le_rfl⟩ (le_trans ht.2 hq₀)
      nlinarith [le_trans hp₀ ht.1]⟩
    obtain ⟨yStar, hyI, hspec⟩ := bisectSeq_spec (g := g) hpq hbdd
    set M := sSup (g '' Set.Icc p₀ q₀)
    have hle : M ≤ gp yStar := by
      by_contra hlt; push Not at hlt
      let ε := (M - gp yStar) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Set.Icc p₀ q₀, |z - yStar| < δ → g z < gp yStar + ε := by
        by_cases hyb : yStar < b
        · obtain ⟨δr, hδr, hδrb⟩ := hlat.2.2.1 yStar ⟨le_trans hp₀ hyI.1, hyb⟩ ε hε
          refine ⟨min δr (min (b - yStar) (ε / c)), lt_min hδr (lt_min (by linarith) (by positivity)), fun z hz hdz => ?_⟩
          rcases le_or_gt z yStar with hzle | hzgt
          · have hfz : f z ≤ TINT_PRO_00046_rightLim b f yStar :=
              le_trans (hf ⟨le_trans hp₀ hz.1, le_trans hz.2 hq₀⟩ ⟨le_trans hp₀ hyI.1, le_trans hyI.2 hq₀⟩ hzle)
                (hlat.1 yStar ⟨le_trans hp₀ hyI.1, le_trans hyI.2 hq₀⟩).2
            have h1 : yStar - z < ε / c := by linarith [(abs_lt.mp hdz).1, min_le_right δr (min (b - yStar) (ε / c)), min_le_right (b - yStar) (ε / c)]
            have hc1 : c * (yStar - z) < ε := by have := mul_lt_mul_of_pos_left h1 hc; field_simp [ne_of_gt hc] at this; linarith
            dsimp only [g, gp]; linarith
          · have hbr := (hδrb z hzgt (lt_min (by
              have h1 : z - yStar < δr := lt_of_lt_of_le (abs_lt.mp hdz).2 (min_le_left _ _)
              linarith)
              (by
                have h1 : z - yStar < b - yStar := lt_of_lt_of_le (abs_lt.mp hdz).2 (le_trans (min_le_right _ _) (min_le_left _ _))
                linarith))).2
            have hfz := (hlat.1 z ⟨le_trans hp₀ hz.1, le_trans hz.2 hq₀⟩).2
            dsimp only [g, gp]; nlinarith [hzgt]
        · have hy_eq : yStar = b := le_antisymm (le_trans hyI.2 hq₀) (le_of_not_gt hyb)
          refine ⟨ε / c, by positivity, fun z hz hdz => ?_⟩
          have hfz : f z ≤ TINT_PRO_00046_rightLim b f yStar := by
            rw [hy_eq]; unfold TINT_PRO_00046_rightLim; rw [if_pos le_rfl]
            exact hf ⟨le_trans hp₀ hz.1, le_trans hz.2 hq₀⟩ ⟨le_of_lt hab, le_rfl⟩ (le_trans hz.2 hq₀)
          have h1 : yStar - z < ε / c := by linarith [(abs_lt.mp hdz).1]
          have hc1 : c * (yStar - z) < ε := by have := mul_lt_mul_of_pos_left h1 hc; field_simp [ne_of_gt hc] at this; linarith
          dsimp only [g, gp]; linarith
      obtain ⟨δ, hδ, hδb⟩ := hex_δ
      let δ' := min δ ε
      have hδ' : 0 < δ' := lt_min hδ hε
      obtain ⟨j, hj⟩ := exists_nat_gt ((q₀ - p₀) / δ')
      have hlen_lt : (q₀ - p₀) / (2 : ℝ) ^ j < δ' := by
        have h2j : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self
        have hj_lt : (q₀ - p₀) / δ' < (2 : ℝ) ^ j := lt_trans hj h2j
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hδ').mp hj_lt; linarith
      obtain ⟨hly, hry, hlen, hsup_j⟩ := hspec j
      have hne_j : (g '' Set.Icc (bisectSeq g M p₀ q₀ j).1 (bisectSeq g M p₀ q₀ j).2).Nonempty :=
        ⟨g yStar, yStar, ⟨hly, hry⟩, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, hzgt⟩ := exists_lt_of_lt_csSup hne_j (by rw [hsup_j]; linarith : M - δ' < sSup _)
      have hz_I : z ∈ Set.Icc p₀ q₀ := by
        have hbounds : ∀ k, p₀ ≤ (bisectSeq g M p₀ q₀ k).1 ∧ (bisectSeq g M p₀ q₀ k).2 ≤ q₀ := fun k => by
          induction k with
          | zero => exact ⟨le_rfl, le_rfl⟩
          | succ k ihk =>
            let pq := bisectSeq g M p₀ q₀ k
            let m := (pq.1 + pq.2) / 2
            show p₀ ≤ (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).1 ∧
              (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).2 ≤ q₀
            have hm : pq.1 ≤ pq.2 := le_trans (hspec k).1 (hspec k).2.1
            split_ifs <;> dsimp only [m] <;> exact ⟨by linarith [ihk.1, hm], by linarith [ihk.2, hm]⟩
        exact ⟨le_trans (hbounds j).1 hz.1, le_trans hz.2 (hbounds j).2⟩
      have hdz : |z - yStar| < δ := by
        rw [abs_lt]; constructor <;> [linarith [hz.1, hry, hlen, hlen_lt, min_le_left δ ε];
          linarith [hz.2, hly, hlen, hlen_lt, min_le_left δ ε]]
      have hgz_lt := hδb z hz_I hdz
      have hδ'_le : δ' ≤ ε := min_le_right δ ε
      dsimp only [ε] at *; linarith
    exact ⟨yStar, hyI, hle, hspec⟩
  -- Cota derecha en cada componente `(ak, bk)` de `Opos`
  have hOpos_bound : ∀ x ∈ Opos, c * (openCompRight Opos b x - openCompLeft Opos a x) ≤
      TINT_PRO_00046_rightLim b f (openCompRight Opos b x) - TINT_PRO_00046_rightLim b f (openCompLeft Opos a x) := fun x hx => by
    have hcp := (openComp_props hOpos_open hOpos_sub).1 x hx
    set ak := openCompLeft Opos a x; set bk := openCompRight Opos b x
    have hlt_all : ∀ z ∈ Set.Ioo ak bk, gp z < gp bk := fun z hz => by
      have hzO : z ∈ Opos := hcp.2.2.2.2.1 hz
      obtain ⟨yStar, hyI, hM_gp, hspec⟩ := hM_le_gp z b (le_of_lt hzO.1.1) (le_of_lt hzO.1.2) le_rfl
      set M := sSup (g '' Set.Icc z b)
      have hbdd : BddAbove (g '' Set.Icc z b) := ⟨f b - c * a, fun _ ⟨t, ht, h⟩ => by
        subst h; dsimp only [g]; nlinarith [hf ⟨le_trans (le_of_lt hzO.1.1) ht.1, ht.2⟩ ⟨le_of_lt hab, le_rfl⟩ ht.2, hzO.1.1, ht.1]⟩
      have hgp_lt_M : gp z < M := by
        obtain ⟨y, hy, hgy⟩ := hzO.2
        exact lt_of_lt_of_le hgy (le_csSup hbdd ⟨y, ⟨le_of_lt hy.1, hy.2⟩, rfl⟩)
      have hy_ge_bk : bk ≤ yStar := by
        by_contra hlt; push Not at hlt
        have hy_ne_z : yStar ≠ z := fun heq => by subst heq; linarith
        have hyO : yStar ∈ Opos := hcp.2.2.2.2.1 ⟨lt_trans hz.1 (lt_of_le_of_ne hyI.1 (Ne.symm hy_ne_z)), hlt⟩
        obtain ⟨w, hw, hgw⟩ := hyO.2
        have hw_le_M : g w ≤ M := le_csSup hbdd ⟨w, ⟨le_trans hyI.1 (le_of_lt hw.1), hw.2⟩, rfl⟩
        dsimp only [g, gp] at *; linarith
      rcases eq_or_lt_of_le hy_ge_bk with rfl | hgt
      · exact lt_of_lt_of_le hgp_lt_M hM_gp
      · have hbk_lt_b : bk < b := lt_of_lt_of_le hgt hyI.2
        have hbk_gt_a : a < bk := lt_trans (lt_of_le_of_lt hcp.2.2.1 hcp.1) hcp.2.1
        have hM_le_bk : M ≤ gp bk := by
          by_contra hlt; push Not at hlt
          let δ := (min (M - gp bk) (yStar - bk)) / 2
          have hδ : 0 < δ := by dsimp only [δ]; have := lt_min (show 0 < M - gp bk by linarith) (show 0 < yStar - bk by linarith); positivity
          obtain ⟨j, hj⟩ := exists_nat_gt ((b - z) / δ)
          have hlen_lt : (b - z) / (2 : ℝ) ^ j < δ := by
            have h2j : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hδ).mp (lt_trans hj h2j); linarith
          obtain ⟨hly, hry, hlen, hsup_j⟩ := hspec j
          have hne_j : (g '' Set.Icc (bisectSeq g M z b j).1 (bisectSeq g M z b j).2).Nonempty :=
            ⟨g yStar, yStar, ⟨hly, hry⟩, rfl⟩
          obtain ⟨_, ⟨w, hw, rfl⟩, hwgt⟩ := exists_lt_of_lt_csSup hne_j (by rw [hsup_j]; linarith : M - δ < sSup _)
          have hδ_le2 : δ ≤ (yStar - bk) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          have hδ_le1 : δ ≤ (M - gp bk) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          have hw_gt_bk : bk < w := by linarith [hw.1, hry, hlen, hlen_lt, hδ_le2]
          have hw_le_b : w ≤ b := by
            have hrb : ∀ k, (bisectSeq g M z b k).2 ≤ b := fun k => by
              induction k with
              | zero => exact le_rfl
              | succ k ihk =>
                let pq := bisectSeq g M z b k
                let m := (pq.1 + pq.2) / 2
                show (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).2 ≤ b
                have hm : pq.1 ≤ pq.2 := le_trans (hspec k).1 (hspec k).2.1
                split_ifs <;> dsimp only [m] <;> linarith [ihk, hm]
            exact le_trans hw.2 (hrb j)
          exact hcp.2.2.2.2.2.2 ⟨⟨hbk_gt_a, hbk_lt_b⟩, w, ⟨hw_gt_bk, hw_le_b⟩, by
            dsimp only [g, gp] at *; linarith [hδ_le1]⟩
        exact lt_of_lt_of_le hgp_lt_M hM_le_bk
    have hgp_le : gp ak ≤ gp bk := by
      by_contra hlt; push Not at hlt
      let z := ak + min (gp ak - gp bk) (c * (bk - ak)) / (2 * c)
      have hgap : 0 < min (gp ak - gp bk) (c * (bk - ak)) :=
        lt_min (by linarith) (mul_pos hc (by linarith [hcp.1, hcp.2.1]))
      have hz_in : z ∈ Set.Ioo ak bk := by
        constructor
        · dsimp only [z]; have : 0 < min (gp ak - gp bk) (c * (bk - ak)) / (2 * c) := div_pos hgap (by linarith); linarith
        · dsimp only [z]
          have : min (gp ak - gp bk) (c * (bk - ak)) / (2 * c) ≤ (bk - ak) / 2 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith [min_le_right (gp ak - gp bk) (c * (bk - ak))]
          linarith [hcp.1, hcp.2.1]
      have hgz := hlt_all z hz_in
      have hfr_mono : TINT_PRO_00046_rightLim b f ak ≤ f z :=
        hlat.2.1 ak ⟨hcp.2.2.1, le_of_lt (lt_trans hz_in.1 (lt_of_lt_of_le hz_in.2 hcp.2.2.2.1))⟩
          z ⟨le_trans hcp.2.2.1 (le_of_lt hz_in.1), le_trans (le_of_lt hz_in.2) hcp.2.2.2.1⟩ hz_in.1
        |>.trans (hlat.1 z ⟨le_trans hcp.2.2.1 (le_of_lt hz_in.1), le_trans (le_of_lt hz_in.2) hcp.2.2.2.1⟩).1
      have hcz : c * (z - ak) < gp ak - gp bk := by
        have h1 : z - ak = min (gp ak - gp bk) (c * (bk - ak)) / (2 * c) := by dsimp only [z]; ring
        rw [h1, show c * (min (gp ak - gp bk) (c * (bk - ak)) / (2 * c)) = min (gp ak - gp bk) (c * (bk - ak)) / 2 by field_simp [ne_of_gt hc]]
        linarith [min_le_left (gp ak - gp bk) (c * (bk - ak))]
      have hgp_z : f z - c * z ≤ gp z :=
        sub_le_sub_right (hlat.1 z ⟨le_trans hcp.2.2.1 (le_of_lt hz_in.1), le_trans (le_of_lt hz_in.2) hcp.2.2.2.1⟩).2 _
      have hgp_ak : gp ak = TINT_PRO_00046_rightLim b f ak - c * ak := rfl
      linarith [hgz, hfr_mono, hcz, hgp_z, hgp_ak]
    dsimp only [gp] at hgp_le; linarith
  -- Cota global de medida `λ₁(Opos) ≤ (f b - f a) / c`
  have hOpos_meas : TINT_DEF_00022_lebesgueMeasure1D Opos ≤ ofReal ((f b - f a) / c) := by
    refine open_interval_measure_sum_le hOpos_open hOpos_sub fun S hS => ?_
    have hsum_aux : ∀ (L : List (ℝ × ℝ)), L.Pairwise (fun p q => p.2 ≤ q.1) →
        (∀ p ∈ L, p ∈ S) →
        ∀ lo : ℝ, lo ∈ Set.Icc a b → (∀ p ∈ L, lo ≤ p.1) →
        (L.map fun p => c * (p.2 - p.1)).sum ≤ TINT_PRO_00046_rightLim b f b - TINT_PRO_00046_rightLim b f lo := by
      intro L; induction L with
      | nil =>
        intro _ _ lo hlo _
        simp only [List.map_nil, List.sum_nil]
        have h1 : TINT_PRO_00046_rightLim b f lo ≤ f b := by
          by_cases hlt : lo < b
          · exact le_trans (hlat.2.1 lo hlo b ⟨le_of_lt hab, le_rfl⟩ hlt) (hlat.1 b ⟨le_of_lt hab, le_rfl⟩).1
          · rw [le_antisymm hlo.2 (le_of_not_gt hlt)]; unfold TINT_PRO_00046_rightLim; rw [if_pos le_rfl]
        have hrb : TINT_PRO_00046_rightLim b f b = f b := by unfold TINT_PRO_00046_rightLim; rw [if_pos le_rfl]
        linarith
      | cons p ps ih =>
        intro hpw hmem lo hlo hlo_p
        obtain ⟨x, hxO, hp_eq⟩ := hS p (hmem p (by simp))
        have hcp := (openComp_props hOpos_open hOpos_sub).1 x hxO
        have hp_bd := hOpos_bound x hxO
        have hp1 : p.1 = openCompLeft Opos a x := congrArg Prod.fst hp_eq
        have hp2 : p.2 = openCompRight Opos b x := congrArg Prod.snd hp_eq
        rw [← hp1, ← hp2] at hcp hp_bd
        have hlo_le : TINT_PRO_00046_rightLim b f lo ≤ TINT_PRO_00046_rightLim b f p.1 := by
          rcases eq_or_lt_of_le (hlo_p p (by simp)) with rfl | hlt
          · exact le_rfl
          · exact le_trans (hlat.2.1 lo hlo p.1 ⟨hcp.2.2.1, le_of_lt (lt_of_lt_of_le (lt_trans hcp.1 hcp.2.1) hcp.2.2.2.1)⟩ hlt)
              (le_trans (hlat.1 _ ⟨hcp.2.2.1, le_of_lt (lt_of_lt_of_le (lt_trans hcp.1 hcp.2.1) hcp.2.2.2.1)⟩).1
                        (hlat.1 _ ⟨hcp.2.2.1, le_of_lt (lt_of_lt_of_le (lt_trans hcp.1 hcp.2.1) hcp.2.2.2.1)⟩).2)
        have hrest := ih (List.pairwise_cons.mp hpw).2 (fun q hq => hmem q (by simp [hq])) p.2
          ⟨le_trans hcp.2.2.1 (le_of_lt (lt_trans hcp.1 hcp.2.1)), hcp.2.2.2.1⟩
          (fun q hq => (List.pairwise_cons.mp hpw).1 q hq)
        simp only [List.map_cons, List.sum_cons]; linarith
    let leLex : ℝ × ℝ → ℝ × ℝ → Prop := fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)
    haveI : Std.Total leLex := ⟨fun p q => by
      rcases lt_trichotomy p.1 q.1 with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total p.2 q.2 with h2 | h2
        · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
      · exact Or.inr (Or.inl h)⟩
    haveI : IsTrans (ℝ × ℝ) leLex := ⟨fun p q r hpq hqr => by
      rcases hpq with h1 | ⟨h1, h1'⟩ <;> rcases hqr with h2 | ⟨h2, h2'⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (h2 ▸ h1)
      · exact Or.inl (h1 ▸ h2)
      · exact Or.inr ⟨h1.trans h2, le_trans h1' h2'⟩⟩
    haveI : Std.Antisymm leLex := ⟨fun p q hpq hqp => by
      rcases hpq with h1 | ⟨h1, h1'⟩ <;> rcases hqp with h2 | ⟨h2, h2'⟩
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
      · exact absurd (h1 ▸ h2) (lt_irrefl _)
      · exact Prod.ext h1 (le_antisymm h1' h2')⟩
    let L := S.sort leLex
    have hpw_lt : L.Pairwise (fun p q => p.2 ≤ q.1) := by
      have h1 := S.pairwise_sort leLex
      have hnd := S.sort_nodup leLex
      refine List.Pairwise.imp_of_mem (fun {p q} hp hq hrel => ?_) (h1.and hnd)
      obtain ⟨hle_lex, hne⟩ := hrel
      have hle : p.1 ≤ q.1 := hle_lex.elim le_of_lt (fun h => le_of_eq h.1)
      obtain ⟨x, hxO, rfl⟩ := hS p ((Finset.mem_sort _).mp hp)
      obtain ⟨y, hyO, rfl⟩ := hS q ((Finset.mem_sort _).mp hq)
      rcases (openComp_props hOpos_open hOpos_sub).2 x hxO y hyO with ⟨hL, hR⟩ | hd
      · exact (hne (Prod.ext hL hR)).elim
      · by_contra hgt; push Not at hgt
        let z := max (openCompLeft Opos a x) (openCompLeft Opos a y)
        have hpx := (openComp_props hOpos_open hOpos_sub).1 x hxO
        have hpy := (openComp_props hOpos_open hOpos_sub).1 y hyO
        have hw : (openCompLeft Opos a y + min (openCompRight Opos b x) (openCompRight Opos b y)) / 2 ∈
            Set.Ioo (openCompLeft Opos a x) (openCompRight Opos b x) ∩
            Set.Ioo (openCompLeft Opos a y) (openCompRight Opos b y) := by
          have hlt_m : openCompLeft Opos a y < min (openCompRight Opos b x) (openCompRight Opos b y) :=
            lt_min hgt (lt_trans hpy.1 hpy.2.1)
          exact ⟨⟨by linarith [hle, hlt_m], by linarith [min_le_left (openCompRight Opos b x) (openCompRight Opos b y), hlt_m]⟩,
                 ⟨by linarith [hlt_m], by linarith [min_le_right (openCompRight Opos b x) (openCompRight Opos b y), hlt_m]⟩⟩
        exact Set.disjoint_left.mp hd hw.1 hw.2
    have hsum_c := hsum_aux L hpw_lt (fun p hp => (Finset.mem_sort _).mp hp) a ⟨le_rfl, le_of_lt hab⟩ fun p hp => by
      obtain ⟨x, hxO, rfl⟩ := hS p ((Finset.mem_sort _).mp hp)
      exact ((openComp_props hOpos_open hOpos_sub).1 x hxO).2.2.1
    have hrb : TINT_PRO_00046_rightLim b f b = f b := by unfold TINT_PRO_00046_rightLim; rw [if_pos le_rfl]
    have hfa_le : f a ≤ TINT_PRO_00046_rightLim b f a := (hlat.1 a ⟨le_rfl, le_of_lt hab⟩).2
    have hmul_sum : c * ∑ p ∈ S, (p.2 - p.1) = (L.map fun p => c * (p.2 - p.1)).sum := by
      rw [Finset.mul_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
    rw [le_div_iff₀ hc]; linarith
  -- Cota izquierda en cada componente `(uk, vk)` de `Oneg`
  have hOneg_bound : ∀ x ∈ Oneg, TINT_PRO_00046_leftLim a f (openCompRight Oneg b x) -
      TINT_PRO_00046_rightLim b f (openCompLeft Oneg a x) ≤
      c * (openCompRight Oneg b x - openCompLeft Oneg a x) := fun x hx => by
    have hcp := (openComp_props hOneg_open hOneg_sub).1 x hx
    set uk := openCompLeft Oneg a x; set vk := openCompRight Oneg b x
    have hlt_all : ∀ z ∈ Set.Ioo uk vk, gp z < gp uk := fun z hz => by
      have hzO : z ∈ Oneg := hcp.2.2.2.2.1 hz
      obtain ⟨wStar, hwI, hM_gp, hspec⟩ := hM_le_gp a z le_rfl (le_of_lt hzO.1.1) (le_of_lt hzO.1.2)
      set M := sSup (g '' Set.Icc a z)
      have hbdd : BddAbove (g '' Set.Icc a z) := ⟨f b - c * a, fun _ ⟨t, ht, h⟩ => by
        subst h; dsimp only [g]; nlinarith [hf ⟨ht.1, le_trans ht.2 (le_of_lt hzO.1.2)⟩ ⟨le_of_lt hab, le_rfl⟩ (le_trans ht.2 (le_of_lt hzO.1.2)), ht.1]⟩
      have hgp_lt_M : gp z < M := by
        obtain ⟨w, hw, hgw⟩ := hzO.2
        exact lt_of_lt_of_le hgw (le_csSup hbdd ⟨w, ⟨hw.1, le_of_lt hw.2⟩, rfl⟩)
      have hw_le_uk : wStar ≤ uk := by
        by_contra hgt; push Not at hgt
        have hw_ne_z : wStar ≠ z := fun heq => by subst heq; linarith
        have hwO : wStar ∈ Oneg := hcp.2.2.2.2.1 ⟨hgt, lt_trans (lt_of_le_of_ne hwI.2 hw_ne_z) hz.2⟩
        obtain ⟨w, hw, hgw⟩ := hwO.2
        have hw_le_M : g w ≤ M := le_csSup hbdd ⟨w, ⟨hw.1, le_trans (le_of_lt hw.2) hwI.2⟩, rfl⟩
        dsimp only [g, gp] at *; linarith
      rcases eq_or_lt_of_le hw_le_uk with rfl | hlt
      · exact lt_of_lt_of_le hgp_lt_M hM_gp
      · have huk_gt_a : a < uk := lt_of_le_of_lt hwI.1 hlt
        have huk_lt_b : uk < b := lt_of_lt_of_le (lt_trans hcp.1 hcp.2.1) hcp.2.2.2.1
        have hM_le_uk : M ≤ gp uk := by
          let δ := (uk - wStar) / 2
          have hδ : 0 < δ := by dsimp only [δ]; linarith
          obtain ⟨j, hj⟩ := exists_nat_gt ((z - a) / δ)
          have hlen_lt : (z - a) / (2 : ℝ) ^ j < δ := by
            have h2j : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hδ).mp (lt_trans hj h2j); linarith
          obtain ⟨hly, hry, hlen, hsup_j⟩ := hspec j
          rw [← hsup_j]
          refine csSup_le ⟨g wStar, wStar, ⟨hly, hry⟩, rfl⟩ ?_
          rintro _ ⟨w, hw, rfl⟩
          have hw_ge_a : a ≤ w := by
            have hlb : ∀ k, a ≤ (bisectSeq g M a z k).1 := fun k => by
              induction k with
              | zero => exact le_rfl
              | succ k ihk =>
                let pq := bisectSeq g M a z k
                let m := (pq.1 + pq.2) / 2
                show a ≤ (if sSup (g '' Set.Icc pq.1 m) = M then (pq.1, m) else (m, pq.2)).1
                have hm : pq.1 ≤ pq.2 := le_trans (hspec k).1 (hspec k).2.1
                split_ifs <;> dsimp only [m] <;> linarith [ihk, hm]
            exact le_trans (hlb j) hw.1
          have hw_lt_uk : w < uk := by dsimp only [δ] at hlen_lt; linarith [hw.2, hly, hlen, hlen_lt]
          by_contra hgt_g; push Not at hgt_g
          exact hcp.2.2.2.2.2.1 ⟨⟨huk_gt_a, huk_lt_b⟩, w, ⟨hw_ge_a, hw_lt_uk⟩, by dsimp only [g, gp] at *; linarith⟩
        exact lt_of_lt_of_le hgp_lt_M hM_le_uk
    have hle_lim : TINT_PRO_00046_leftLim a f vk - c * vk ≤ gp uk := by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hδb⟩ := hlat.2.2.2.1 vk ⟨lt_of_le_of_lt hcp.2.2.1 (lt_trans hcp.1 hcp.2.1), hcp.2.2.2.1⟩
        ((TINT_PRO_00046_leftLim a f vk - c * vk) - gp uk) (by linarith)
      let z := vk - min δ (vk - uk) / 2
      have hz_in : z ∈ Set.Ioo uk vk := by
        dsimp only [z]; constructor <;> [linarith [min_le_right δ (vk - uk), show 0 < vk - uk by linarith [hcp.1, hcp.2.1]];
          linarith [lt_min hδ (show 0 < vk - uk by linarith [hcp.1, hcp.2.1])]]
      have hbl := (hδb z (max_lt (by dsimp only [z]; linarith [min_le_left δ (vk - uk), lt_min hδ (show 0 < vk - uk by linarith [hcp.1, hcp.2.1])])
        (lt_of_le_of_lt hcp.2.2.1 hz_in.1)) hz_in.2).1
      have hgz := hlt_all z hz_in
      have hcz : c * z < c * vk := mul_lt_mul_of_pos_left hz_in.2 hc
      dsimp only [gp] at *; linarith
    dsimp only [gp] at hle_lim; linarith
  exact ⟨hOpos_open, hOpos_sub, hOpos_bound, hOpos_meas, hOneg_open, hOneg_sub, hOneg_bound⟩

/-! ### `TINT-THM-00053` — Teorema de Lebesgue (1904) -/

set_option maxHeartbeats 600000 in
open Classical in
/-- `TINT-THM-00053`: Toda función monótona `f` sobre `[a, b]` (`a < b`) es derivable con
derivada finita `λ₁`-c.t.p.; si es no decreciente, `f'` es no negativa, Lebesgue-medible,
integrable en `ℒ¹([a, b], λ₁)` y satisface `∫_{[a, b]} f' dλ₁ ≤ f(b) - f(a)`. -/
theorem TINT_THM_00053_lebesgue_monotone_diff {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc a b)) :
    let N : Set ℝ := { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt f L x }
    let fp : ℝ → ℝ := fun x => if x ∈ Set.Icc a b \ N then deriv f x else 0
    N ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D N = 0 ∧
    (∀ x ∈ Set.Icc a b \ N, 0 ≤ fp x) ∧
    TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D fp ∧
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => ofReal (fp x)) ≤
      ofReal (f b - f a) := by
  intro N fp
  have hlat := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hf
  let Df : Set ℝ := { x ∈ Set.Icc a b | TINT_PRO_00046_leftLim a f x < TINT_PRO_00046_rightLim b f x }
  have hDf_null := lebesgue1D_countable_zero hlat.2.2.2.2.2
  have hcont_off : ∀ x ∈ Set.Ioo a b \ Df,
      TINT_PRO_00046_leftLim a f x = f x ∧ TINT_PRO_00046_rightLim b f x = f x := fun x ⟨hxI, hxD⟩ => by
    have h1 := hlat.1 x ⟨le_of_lt hxI.1, le_of_lt hxI.2⟩
    have hle : TINT_PRO_00046_rightLim b f x ≤ TINT_PRO_00046_leftLim a f x :=
      le_of_not_gt fun hlt => hxD ⟨⟨le_of_lt hxI.1, le_of_lt hxI.2⟩, hlt⟩
    exact ⟨le_antisymm h1.1 (le_trans h1.2 hle), le_antisymm (le_trans hle h1.1) h1.2⟩
  -- Paso 1: `{x ∈ (a, b) \ Df : D⁺ f(x) = +∞}` es nulo
  have hInf_null : TINT_PRO_00027_lebesgueOuter 1
      (TINT_DEF_00022_embed1D '' { x ∈ Set.Ioo a b \ Df | TINT_DEF_00043_diniUpperRight a b f x = .posInf }) = 0 := by
    let EInf := { x ∈ Set.Ioo a b \ Df | TINT_DEF_00043_diniUpperRight a b f x = .posInf }
    refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
    have hle_k : ∀ k : ℕ, TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' EInf) ≤
        ofReal ((f b - f a) / ((k + 1 : ℕ) : ℝ)) := fun k => by
      let c : ℝ := ((k + 1 : ℕ) : ℝ)
      have hc : 0 < c := by dsimp only [c]; positivity
      have hrs := TINT_PRO_00047_rising_sun_monotone_bilateral hab hc hf
      have hsub : EInf ⊆ { x ∈ Set.Ioo a b | ∃ y ∈ Set.Ioc x b, f y - c * y > TINT_PRO_00046_rightLim b f x - c * x } := by
        rintro x ⟨⟨hxI, hxD⟩, hpos⟩
        have hfx := (hcont_off x ⟨hxI, hxD⟩).2
        have hgt : .finite c < TINT_DEF_00043_diniUpperRight a b f x := by rw [hpos]; trivial
        have hle : TINT_DEF_00043_diniUpperRight a b f x ≤
            TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min 1 (b - x) ∧ v = .finite ((f (x + h) - f x) / h) } :=
          (TINT_PRO_00023_isGLB_extInf _).1 ⟨1, zero_lt_one, rfl⟩
        have hsup_gt : .finite c < TINT_PRO_00023_extSup { v | ∃ h, 0 < h ∧ h < min 1 (b - x) ∧ v = .finite ((f (x + h) - f x) / h) } :=
          lt_of_lt_of_le hgt hle
        have hex : ∃ h, 0 < h ∧ h < min 1 (b - x) ∧ c < (f (x + h) - f x) / h := by
          by_contra hn; push Not at hn
          exact not_lt_of_ge ((TINT_PRO_00023_isLUB_extSup { v | ∃ h, 0 < h ∧ h < min 1 (b - x) ∧ v = .finite ((f (x + h) - f x) / h) }).2
            fun _ ⟨h, hh, hhδ, hv⟩ => hv ▸ hn h hh hhδ) hsup_gt
        obtain ⟨h, hh, hhδ, hch⟩ := hex
        have hy_lt : x + h < b := by linarith [lt_of_lt_of_le hhδ (min_le_right _ _)]
        refine ⟨hxI, x + h, ⟨by linarith, le_of_lt hy_lt⟩, ?_⟩
        rw [hfx]; have := (lt_div_iff₀ hh).mp hch; linarith
      exact le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono hsub)) hrs.2.2.2.1
    cases hval : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' EInf) with
    | posInf =>
      have h := hle_k 0; rw [hval, ofReal_of_nonneg_md (div_nonneg (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))) (by positivity))] at h
      exact False.elim h
    | finite t ht =>
      have ht0 : t = 0 := by
        by_contra hne; have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
        obtain ⟨k, hk⟩ := exists_nat_gt ((f b - f a) / t)
        have h := hle_k k
        rw [hval, ofReal_of_nonneg_md (div_nonneg (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))) (by positivity))] at h
        have hlt : (f b - f a) / ((k + 1 : ℕ) : ℝ) < t := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ htp).mp (lt_trans hk (show (k : ℝ) < ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self k)); linarith
        linarith [show t ≤ (f b - f a) / ((k + 1 : ℕ) : ℝ) from h]
      rw [← ofReal_of_nonneg_md ht, ht0, ofReal_zero_md]
  -- Paso 2: para toda monótona no decreciente `h` en `[a, b]` y `0 < p < q`, `A_{p, q}(h)` es nulo
  have hApq_null : ∀ (h : ℝ → ℝ), MonotoneOn h (Set.Icc a b) → ∀ p q : ℝ, 0 < p → p < q →
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' { x ∈ Set.Ioo a b |
        TINT_PRO_00046_leftLim a h x = h x ∧ TINT_PRO_00046_rightLim b h x = h x ∧
        TINT_DEF_00043_diniLowerLeft a b h x < .finite p ∧
        .finite q < TINT_DEF_00043_diniUpperRight a b h x }) = 0 := fun h hh p q hp hpq => by
    let A := { x ∈ Set.Ioo a b |
      TINT_PRO_00046_leftLim a h x = h x ∧ TINT_PRO_00046_rightLim b h x = h x ∧
      TINT_DEF_00043_diniLowerLeft a b h x < .finite p ∧
      .finite q < TINT_DEF_00043_diniUpperRight a b h x }
    -- Paso de contracción sobre cualquier abierto `(u, v) ⊆ (a, b)`
    have hstep : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
        ∃ V : Set ℝ, IsOpen V ∧ V ⊆ Set.Ioo u v ∧ A ∩ Set.Ioo u v ⊆ V ∧
          TINT_DEF_00022_lebesgueMeasure1D V ≤ ofReal (p / q * (v - u)) := fun u v hau huv hvb => by
      let F : ℝ → ℝ := fun t =>
        if t = u then TINT_PRO_00046_rightLim b h u
        else if t = v then TINT_PRO_00046_leftLim a h v
        else h t
      have hhl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hh
      have hF_mono : MonotoneOn F (Set.Icc u v) := fun s hs t ht hst => by
        rcases eq_or_lt_of_le hst with rfl | hlt
        · exact le_rfl
        · dsimp only [F]
          by_cases hsu : s = u
          · subst hsu; rw [if_pos rfl, if_neg (ne_of_gt hlt)]
            by_cases htv : t = v
            · rw [if_pos htv]
              exact hhl.2.1 s ⟨hau, le_trans (le_of_lt huv) hvb⟩ v ⟨le_trans hau (le_of_lt huv), hvb⟩ huv
            · rw [if_neg htv]
              exact le_trans (hhl.2.1 s ⟨hau, le_trans (le_of_lt huv) hvb⟩ t ⟨le_trans hau ht.1, le_trans ht.2 hvb⟩ hlt)
                (hhl.1 t ⟨le_trans hau ht.1, le_trans ht.2 hvb⟩).1
          · rw [if_neg hsu, if_neg (ne_of_lt (lt_of_lt_of_le hlt ht.2)), if_neg (ne_of_gt (lt_of_le_of_lt hs.1 hlt))]
            by_cases htv : t = v
            · rw [if_pos htv]
              exact le_trans (hhl.1 s ⟨le_trans hau hs.1, le_trans hs.2 hvb⟩).2
                (hhl.2.1 s ⟨le_trans hau hs.1, le_trans hs.2 hvb⟩ v ⟨le_trans hau (le_of_lt huv), hvb⟩ (by rwa [← htv]))
            · rw [if_neg htv]; exact hh ⟨le_trans hau hs.1, le_trans hs.2 hvb⟩ ⟨le_trans hau ht.1, le_trans ht.2 hvb⟩ hst
      have hrsF := TINT_PRO_00047_rising_sun_monotone_bilateral huv hp hF_mono
      let U : Set ℝ := { x ∈ Set.Ioo u v | ∃ w ∈ Set.Ico u x, F w - p * w > TINT_PRO_00046_rightLim v F x - p * x }
      have hU_open : IsOpen U := hrsF.2.2.2.2.1
      have hU_sub : U ⊆ Set.Ioo u v := hrsF.2.2.2.2.2.1
      have hU_bd := hrsF.2.2.2.2.2.2
      -- Para cada componente `(uj, vj)` de `U`, aplicar sol naciente derecho con constante `q`
      let V : Set ℝ := { x ∈ U | ∃ y ∈ Set.Ioc x (openCompRight U v x),
        (if y = openCompRight U v x then TINT_PRO_00046_leftLim u F (openCompRight U v x) else F y) - q * y >
        TINT_PRO_00046_rightLim v F x - q * x }
      have hcompU := openComp_props hU_open hU_sub
      have hF_right_eq : ∀ x ∈ Set.Ioo u v, TINT_PRO_00046_rightLim v F x = TINT_PRO_00046_rightLim b h x := fun x hx => by
        unfold TINT_PRO_00046_rightLim; rw [if_neg (not_le_of_gt hx.2), if_neg (not_le_of_gt (lt_of_lt_of_le hx.2 hvb))]
        refine le_antisymm ?_ ?_
        · refine le_csInf ⟨h b, b, ⟨lt_of_lt_of_le hx.2 hvb, le_rfl⟩, rfl⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          have hxb : x < min ((x + v) / 2) t := lt_min (by linarith [hx.2]) ht.1
          let z := (x + min ((x + v) / 2) t) / 2
          have hz_lt : x < z ∧ z < v := ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith [min_le_left ((x + v) / 2) t, hx.2]⟩
          have hFz : F z = h z := by dsimp only [F]; rw [if_neg (ne_of_gt (lt_trans hx.1 hz_lt.1)), if_neg (ne_of_lt hz_lt.2)]
          have hle1 : sInf (F '' Set.Ioc x v) ≤ F z :=
            csInf_le ⟨F x, fun _ ⟨s, hs, hsF⟩ => hsF ▸ hF_mono ⟨le_of_lt hx.1, le_of_lt hx.2⟩ ⟨le_trans (le_of_lt hx.1) (le_of_lt hs.1), hs.2⟩ (le_of_lt hs.1)⟩
              ⟨z, ⟨hz_lt.1, le_of_lt hz_lt.2⟩, rfl⟩
          have hle2 : h z ≤ h t := hh ⟨le_trans hau (le_trans (le_of_lt hx.1) (le_of_lt hz_lt.1)), le_trans (le_of_lt hz_lt.2) hvb⟩
            ⟨le_trans hau (le_trans (le_of_lt hx.1) (le_of_lt ht.1)), ht.2⟩ (by dsimp only [z]; linarith [min_le_right ((x + v) / 2) t])
          rw [hFz] at hle1; exact le_trans hle1 hle2
        · refine le_csInf ⟨F v, v, ⟨hx.2, le_rfl⟩, rfl⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          by_cases htv : t = v
          · rw [htv]; dsimp only [F]; rw [if_neg (ne_of_gt huv), if_pos rfl]
            have hrb_x : TINT_PRO_00046_rightLim b h x = sInf (h '' Set.Ioc x b) := by
              unfold TINT_PRO_00046_rightLim; rw [if_neg (not_le_of_gt (lt_of_lt_of_le hx.2 hvb))]
            rw [← hrb_x]
            exact hhl.2.1 x ⟨le_trans hau (le_of_lt hx.1), le_trans (le_of_lt hx.2) hvb⟩ v ⟨le_trans hau (le_of_lt huv), hvb⟩ hx.2
          · dsimp only [F]; rw [if_neg (ne_of_gt (lt_trans hx.1 ht.1)), if_neg htv]
            exact csInf_le ⟨h x, fun _ ⟨s, hs, hsh⟩ => hsh ▸ hh ⟨le_trans hau (le_of_lt hx.1), le_trans (le_of_lt hx.2) hvb⟩
              ⟨le_trans hau (le_trans (le_of_lt hx.1) (le_of_lt hs.1)), hs.2⟩ (le_of_lt hs.1)⟩
              ⟨t, ⟨ht.1, le_trans ht.2 hvb⟩, rfl⟩
      have hV_sub : V ⊆ Set.Ioo u v := fun x hx => hU_sub hx.1
      have hV_open : IsOpen V := by
        rw [Metric.isOpen_iff]; rintro x₀ ⟨hx₀U, y, hy, hgy⟩
        have hcp := hcompU.1 x₀ hx₀U
        let uj := openCompLeft U u x₀; let vj := openCompRight U v x₀
        have hx₀I : x₀ ∈ Set.Ioo uj vj := ⟨hcp.1, hcp.2.1⟩
        let fy : ℝ := if y = vj then TINT_PRO_00046_leftLim u F vj else F y
        have hε : 0 < (fy - q * y) - (TINT_PRO_00046_rightLim v F x₀ - q * x₀) := by linarith
        have hFl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont huv hF_mono
        obtain ⟨δr, hδr, hδrb⟩ := hFl.2.2.1 x₀ ⟨le_of_lt (hU_sub hx₀U).1, (hU_sub hx₀U).2⟩ _ hε
        let δ := min (min (x₀ - uj) (min (y - x₀) δr)) (((fy - q * y) - (TINT_PRO_00046_rightLim v F x₀ - q * x₀)) / (2 * q))
        have hδ : 0 < δ := lt_min (lt_min (by linarith [hx₀I.1]) (lt_min (by linarith [hy.1]) hδr)) (div_pos hε (by linarith))
        refine ⟨δ, hδ, fun x hx => ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have hxu : uj < x := by
          have : x₀ - x < x₀ - uj := lt_of_lt_of_le (by linarith [(abs_lt.mp hx).1]) (le_trans (min_le_left _ _) (min_le_left _ _))
          linarith
        have hxy : x < y := by
          have : x - x₀ < y - x₀ := lt_of_lt_of_le (by linarith [(abs_lt.mp hx).2]) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
          linarith
        have hne_δ : x - x₀ < δr := lt_of_lt_of_le (by linarith [(abs_lt.mp hx).2]) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        have hx_in_comp : x ∈ Set.Ioo uj vj := ⟨hxu, lt_of_lt_of_le hxy hy.2⟩
        have hxU : x ∈ U := hcp.2.2.2.2.1 hx_in_comp
        have hR_eq : openCompRight U v x = vj := by
          rcases hcompU.2 x hxU x₀ hx₀U with ⟨_, hR⟩ | hd
          · exact hR
          · exact (Set.disjoint_left.mp hd ⟨(hcompU.1 x hxU).1, (hcompU.1 x hxU).2.1⟩ hx_in_comp).elim
        refine ⟨hxU, y, ⟨hxy, by simpa [hR_eq] using hy.2⟩, ?_⟩
        rw [hR_eq]
        rcases lt_trichotomy x x₀ with hlt | rfl | hgt
        · have hmono_r : TINT_PRO_00046_rightLim v F x ≤ TINT_PRO_00046_rightLim v F x₀ :=
            le_trans (hFl.2.1 x ⟨le_of_lt (hU_sub hxU).1, le_of_lt (hU_sub hxU).2⟩ x₀ ⟨le_of_lt (hU_sub hx₀U).1, le_of_lt (hU_sub hx₀U).2⟩ hlt)
              (le_trans (hFl.1 x₀ ⟨le_of_lt (hU_sub hx₀U).1, le_of_lt (hU_sub hx₀U).2⟩).1 (hFl.1 x₀ ⟨le_of_lt (hU_sub hx₀U).1, le_of_lt (hU_sub hx₀U).2⟩).2)
          have hd : x₀ - x < ((fy - q * y) - (TINT_PRO_00046_rightLim v F x₀ - q * x₀)) / (2 * q) :=
            lt_of_lt_of_le (by linarith [(abs_lt.mp hx).1]) (min_le_right _ _)
          have hmul : q * (x₀ - x) < ((fy - q * y) - (TINT_PRO_00046_rightLim v F x₀ - q * x₀)) / 2 := by
            have := mul_lt_mul_of_pos_left hd (by linarith : 0 < q)
            have hsimp : q * (((fy - q * y) - (TINT_PRO_00046_rightLim v F x₀ - q * x₀)) / (2 * q)) =
                ((fy - q * y) - (TINT_PRO_00046_rightLim v F x₀ - q * x₀)) / 2 := by
              field_simp [ne_of_gt (by linarith : 0 < q)]
            linarith
          dsimp only [fy] at *; linarith
        · exact hgy
        · have hbr := (hδrb x hgt (lt_min (by linarith [hne_δ]) (hU_sub hxU).2)).2
          dsimp only [fy] at *; nlinarith
      have hAV : A ∩ Set.Ioo u v ⊆ V := by
        rintro x ⟨⟨hxI, hxL, hxR, hDL, hUR⟩, hxu, hxv⟩
        -- `x ∈ U` porque `D_- h(x) < p`
        have hex_w : ∃ w, 0 < w ∧ w < min 1 (x - u) ∧ (h x - h (x - w)) / w < p := by
          have hge : TINT_PRO_00023_extInf { v | ∃ w, 0 < w ∧ w < min (min 1 (x - u)) (x - a) ∧ v = .finite ((h x - h (x - w)) / w) } ≤
              TINT_DEF_00043_diniLowerLeft a b h x :=
            (TINT_PRO_00023_isLUB_extSup _).1 ⟨min 1 (x - u), lt_min zero_lt_one (by linarith), rfl⟩
          have hinf_lt := lt_of_le_of_lt hge hDL
          by_contra hn; push Not at hn
          exact not_lt_of_ge ((TINT_PRO_00023_isGLB_extInf { v | ∃ w, 0 < w ∧ w < min (min 1 (x - u)) (x - a) ∧ v = .finite ((h x - h (x - w)) / w) }).2
            fun _ ⟨w, hw, hwδ, hv⟩ => hv ▸ hn w hw (lt_of_lt_of_le hwδ (min_le_left _ _))) hinf_lt
        obtain ⟨w, hw, hwδ, hwp⟩ := hex_w
        have hw_in : x - w ∈ Set.Ico u x := ⟨by linarith [lt_of_lt_of_le hwδ (min_le_right _ _)], by linarith⟩
        have hxU : x ∈ U := ⟨⟨hxu, hxv⟩, x - w, hw_in, by
          rw [hF_right_eq x ⟨hxu, hxv⟩, hxR]
          have hFw : F (x - w) = h (x - w) ∨ x - w = u := by
            by_cases h1 : x - w = u
            · exact Or.inr h1
            · left; dsimp only [F]; rw [if_neg h1, if_neg (by linarith [hw_in.2])]
          have hFw_ge : h (x - w) ≤ F (x - w) := by
            rcases hFw with heq | heq
            · rw [heq]
            · rw [heq]; dsimp only [F]; rw [if_pos rfl]
              exact (hhl.1 u ⟨hau, le_trans (le_of_lt huv) hvb⟩).2
          have := (div_lt_iff₀ hw).mp hwp; linarith⟩
        -- `x ∈ V` porque `D⁺ h(x) > q`
        have hcp := hcompU.1 x hxU
        set vj := openCompRight U v x
        have hex_y : ∃ d, 0 < d ∧ d < min 1 (vj - x) ∧ q < (h (x + d) - h x) / d := by
          have hle : TINT_DEF_00043_diniUpperRight a b h x ≤
              TINT_PRO_00023_extSup { v | ∃ d, 0 < d ∧ d < min (min 1 (vj - x)) (b - x) ∧ v = .finite ((h (x + d) - h x) / d) } :=
            (TINT_PRO_00023_isGLB_extInf _).1 ⟨min 1 (vj - x), lt_min zero_lt_one (by linarith [hcp.2.1]), rfl⟩
          have hsup_gt := lt_of_lt_of_le hUR hle
          by_contra hn; push Not at hn
          exact not_lt_of_ge ((TINT_PRO_00023_isLUB_extSup { v | ∃ d, 0 < d ∧ d < min (min 1 (vj - x)) (b - x) ∧ v = .finite ((h (x + d) - h x) / d) }).2
            fun _ ⟨d, hd, hdδ, hv⟩ => hv ▸ hn d hd (lt_of_lt_of_le hdδ (min_le_left _ _))) hsup_gt
        obtain ⟨d, hd, hdδ, hqd⟩ := hex_y
        have hd_lt : x + d < vj := by linarith [lt_of_lt_of_le hdδ (min_le_right _ _)]
        refine ⟨hxU, x + d, ⟨by linarith, le_of_lt hd_lt⟩, ?_⟩
        rw [if_neg (ne_of_lt hd_lt), hF_right_eq x ⟨hxu, hxv⟩, hxR]
        have hFd : F (x + d) = h (x + d) := by
          dsimp only [F]; rw [if_neg (by linarith [hxu]), if_neg (ne_of_lt (lt_of_lt_of_le hd_lt hcp.2.2.2.1))]
        rw [hFd]; have := (lt_div_iff₀ hd).mp hqd; linarith
      have hV_vol : TINT_DEF_00022_lebesgueMeasure1D V ≤ ofReal (p / q * (v - u)) := by
        -- Cota por suma sobre las componentes de `U`: en cada `(uj, vj)`, `λ₁(V ∩ (uj, vj)) ≤ (p/q)(vj - uj)`
        have hcomp_bd : ∀ x ∈ U,
            TINT_DEF_00022_lebesgueMeasure1D (V ∩ Set.Ioo (openCompLeft U u x) (openCompRight U v x)) ≤
              ofReal (p / q * (openCompRight U v x - openCompLeft U u x)) := fun x hxU => by
          have hcp := hcompU.1 x hxU
          set uj := openCompLeft U u x; set vj := openCompRight U v x
          have hlt_j : uj < vj := lt_trans hcp.1 hcp.2.1
          let Fj : ℝ → ℝ := fun t =>
            if t = uj then TINT_PRO_00046_rightLim v F uj
            else if t = vj then TINT_PRO_00046_leftLim u F vj
            else F t
          have hFl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont huv hF_mono
          have hFj_mono : MonotoneOn Fj (Set.Icc uj vj) := fun s hs t ht hst => by
            rcases eq_or_lt_of_le hst with rfl | hlt
            · exact le_rfl
            · dsimp only [Fj]
              by_cases hsu : s = uj
              · subst hsu; rw [if_pos rfl, if_neg (ne_of_gt hlt)]
                by_cases htv : t = vj
                · rw [if_pos htv]; exact hFl.2.1 uj ⟨hcp.2.2.1, le_of_lt (lt_of_lt_of_le hlt_j hcp.2.2.2.1)⟩ vj ⟨le_trans hcp.2.2.1 (le_of_lt hlt_j), hcp.2.2.2.1⟩ hlt_j
                · rw [if_neg htv]; exact le_trans (hFl.2.1 uj ⟨hcp.2.2.1, le_of_lt (lt_of_lt_of_le hlt_j hcp.2.2.2.1)⟩ t ⟨le_trans hcp.2.2.1 ht.1, le_trans ht.2 hcp.2.2.2.1⟩ hlt)
                    (hFl.1 t ⟨le_trans hcp.2.2.1 ht.1, le_trans ht.2 hcp.2.2.2.1⟩).1
              · rw [if_neg hsu, if_neg (ne_of_lt (lt_of_lt_of_le hlt ht.2)), if_neg (ne_of_gt (lt_of_le_of_lt hs.1 hlt))]
                by_cases htv : t = vj
                · rw [if_pos htv]; exact le_trans (hFl.1 s ⟨le_trans hcp.2.2.1 hs.1, le_trans hs.2 hcp.2.2.2.1⟩).2
                    (hFl.2.1 s ⟨le_trans hcp.2.2.1 hs.1, le_trans hs.2 hcp.2.2.2.1⟩ vj ⟨le_trans hcp.2.2.1 (le_of_lt hlt_j), hcp.2.2.2.1⟩ (by rwa [← htv]))
                · rw [if_neg htv]; exact hF_mono ⟨le_trans hcp.2.2.1 hs.1, le_trans hs.2 hcp.2.2.2.1⟩ ⟨le_trans hcp.2.2.1 ht.1, le_trans ht.2 hcp.2.2.2.1⟩ hst
          have hrsFj := TINT_PRO_00047_rising_sun_monotone_bilateral hlt_j (lt_trans hp hpq) hFj_mono
          have hsub_j : V ∩ Set.Ioo uj vj ⊆
              { z ∈ Set.Ioo uj vj | ∃ y ∈ Set.Ioc z vj, Fj y - q * y > TINT_PRO_00046_rightLim vj Fj z - q * z } := by
            rintro z ⟨⟨hzU, y, hy, hgy⟩, hzI⟩
            have hR_eq : openCompRight U v z = vj := by
              rcases hcompU.2 z hzU x hxU with ⟨_, hR⟩ | hd
              · exact hR
              · exact (Set.disjoint_left.mp hd ⟨(hcompU.1 z hzU).1, (hcompU.1 z hzU).2.1⟩ hzI).elim
            rw [hR_eq] at hy hgy
            refine ⟨hzI, y, hy, ?_⟩
            have hFj_y : Fj y = if y = vj then TINT_PRO_00046_leftLim u F vj else F y := by
              dsimp only [Fj]; rw [if_neg (ne_of_gt (lt_trans hzI.1 hy.1))]
            have hFj_r : TINT_PRO_00046_rightLim vj Fj z = TINT_PRO_00046_rightLim v F z := by
              unfold TINT_PRO_00046_rightLim; rw [if_neg (not_le_of_gt hzI.2), if_neg (not_le_of_gt (lt_of_lt_of_le hzI.2 hcp.2.2.2.1))]
              refine le_antisymm ?_ ?_
              · refine le_csInf ⟨F v, v, ⟨lt_of_lt_of_le hzI.2 hcp.2.2.2.1, le_rfl⟩, rfl⟩ ?_
                rintro _ ⟨t, ht, rfl⟩
                let w := (z + min ((z + vj) / 2) t) / 2
                have hw1 : z < w ∧ w < vj := ⟨by dsimp only [w]; linarith [hzI.2, lt_min (show z < (z + vj) / 2 by linarith [hzI.2]) ht.1],
                  by dsimp only [w]; linarith [min_le_left ((z + vj) / 2) t, hzI.2]⟩
                have hFw : Fj w = F w := by dsimp only [Fj]; rw [if_neg (ne_of_gt (lt_trans hzI.1 hw1.1)), if_neg (ne_of_lt hw1.2)]
                have hle1 : sInf (Fj '' Set.Ioc z vj) ≤ Fj w :=
                  csInf_le ⟨Fj z, fun _ ⟨s, hs, hsF⟩ => hsF ▸ hFj_mono ⟨le_of_lt hzI.1, le_of_lt hzI.2⟩ ⟨le_trans (le_of_lt hzI.1) (le_of_lt hs.1), hs.2⟩ (le_of_lt hs.1)⟩
                    ⟨w, ⟨hw1.1, le_of_lt hw1.2⟩, rfl⟩
                rw [hFw] at hle1; exact le_trans hle1 (hF_mono ⟨le_trans hcp.2.2.1 (le_trans (le_of_lt hzI.1) (le_of_lt hw1.1)), le_trans (le_of_lt hw1.2) hcp.2.2.2.1⟩
                  ⟨le_trans hcp.2.2.1 (le_trans (le_of_lt hzI.1) (le_of_lt ht.1)), ht.2⟩ (by
                    have h1 : min ((z + vj) / 2) t ≤ t := min_le_right _ _
                    have h2 : z < min ((z + vj) / 2) t := lt_min (by linarith [hzI.2]) ht.1
                    dsimp only [w]; linarith))
              · refine le_csInf ⟨Fj vj, vj, ⟨hzI.2, le_rfl⟩, rfl⟩ ?_
                rintro _ ⟨t, ht, rfl⟩
                by_cases htv : t = vj
                · rw [htv]; dsimp only [Fj]; rw [if_neg (ne_of_gt hlt_j), if_pos rfl]
                  have hrb_z : TINT_PRO_00046_rightLim v F z = sInf (F '' Set.Ioc z v) := by
                    unfold TINT_PRO_00046_rightLim; rw [if_neg (not_le_of_gt (lt_of_lt_of_le hzI.2 hcp.2.2.2.1))]
                  rw [← hrb_z]
                  exact hFl.2.1 z ⟨le_trans hcp.2.2.1 (le_of_lt hzI.1), le_trans (le_of_lt hzI.2) hcp.2.2.2.1⟩ vj
                    ⟨le_trans hcp.2.2.1 (le_of_lt hlt_j), hcp.2.2.2.1⟩ hzI.2
                · dsimp only [Fj]; rw [if_neg (ne_of_gt (lt_trans hzI.1 ht.1)), if_neg htv]
                  exact csInf_le ⟨F z, fun _ ⟨s, hs, hsF⟩ => hsF ▸ hF_mono ⟨le_trans hcp.2.2.1 (le_of_lt hzI.1), le_trans (le_of_lt hzI.2) hcp.2.2.2.1⟩
                    ⟨le_trans hcp.2.2.1 (le_trans (le_of_lt hzI.1) (le_of_lt hs.1)), hs.2⟩ (le_of_lt hs.1)⟩
                    ⟨t, ⟨ht.1, le_trans ht.2 hcp.2.2.2.1⟩, rfl⟩
            rw [hFj_y, hFj_r]; exact hgy
          have h1 := le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono hsub_j)) hrsFj.2.2.2.1
          have hFj_diff : Fj vj - Fj uj = TINT_PRO_00046_leftLim u F vj - TINT_PRO_00046_rightLim v F uj := by
            dsimp only [Fj]; rw [if_neg (ne_of_gt hlt_j), if_pos rfl, if_pos rfl]
          rw [hFj_diff] at h1
          have hbd_j := hU_bd x hxU
          have hq_pos : 0 < q := lt_trans hp hpq
          refine le_trans h1 (ofReal_mono_md (div_nonneg (by
            have hle := hFj_mono ⟨le_rfl, le_of_lt hlt_j⟩ ⟨le_of_lt hlt_j, le_rfl⟩ (le_of_lt hlt_j)
            dsimp only [Fj] at hle; rw [if_pos rfl, if_neg (ne_of_gt hlt_j), if_pos rfl] at hle; linarith) (le_of_lt hq_pos)) ?_)
          have : (TINT_PRO_00046_leftLim u F vj - TINT_PRO_00046_rightLim v F uj) / q ≤ p * (vj - uj) / q :=
            div_le_div_of_nonneg_right hbd_j (le_of_lt hq_pos)
          linarith [show p * (vj - uj) / q = p / q * (vj - uj) by ring]
        -- Sumar sobre las componentes disjuntas de `U`
        have hU_len : TINT_DEF_00022_lebesgueMeasure1D U ≤ ofReal (v - u) :=
          le_trans (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
            (lebesgue1D_open_mem_md hU_open) (lebesgue1D_open_mem_md isOpen_Ioo) hU_sub).2.1
            (le_of_eq (lebesgue1D_Ioo_vol huv))
        -- En particular, `λ₁(V) ≤ (p/q) * λ₁(U) ≤ (p/q) * (v - u)` vía descomposición contable
        have hV_le_pqU : TINT_DEF_00022_lebesgueMeasure1D V ≤ ofReal (p / q) * TINT_DEF_00022_lebesgueMeasure1D U := by
          let comps : Set (ℝ × ℝ) := { pr | ∃ x ∈ U, pr = (openCompLeft U u x, openCompRight U v x) }
          have hcc : comps.Countable := by
            have hinj : ∀ pr ∈ comps, ∃ r : ℚ, pr.1 < (r : ℝ) ∧ (r : ℝ) < pr.2 := fun pr ⟨x, hx, hp⟩ => by
              subst hp; exact exists_rat_btwn (lt_trans (hcompU.1 x hx).1 (hcompU.1 x hx).2.1)
            let φ : comps → ℚ := fun pr => (hinj pr.1 pr.2).choose
            have hφi : Function.Injective φ := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq => by
              have h1 := (hinj p₁ hp₁).choose_spec; have h2 := (hinj p₂ hp₂).choose_spec
              change p₁.1 < (φ ⟨p₁, hp₁⟩ : ℝ) ∧ (φ ⟨p₁, hp₁⟩ : ℝ) < p₁.2 at h1
              change p₂.1 < (φ ⟨p₂, hp₂⟩ : ℝ) ∧ (φ ⟨p₂, hp₂⟩ : ℝ) < p₂.2 at h2
              rw [hEq] at h1
              obtain ⟨x₁, hx₁, rfl⟩ := hp₁; obtain ⟨x₂, hx₂, rfl⟩ := hp₂
              rcases hcompU.2 x₁ hx₁ x₂ hx₂ with ⟨hL, hR⟩ | hd
              · exact Subtype.ext (Prod.ext hL hR)
              · exact (Set.disjoint_left.mp hd h1 h2).elim
            haveI : Countable comps := Function.Injective.countable hφi
            exact Set.to_countable comps
          by_cases hne : comps.Nonempty
          · obtain ⟨enum, henum⟩ := hcc.exists_eq_range hne
            let W : ℕ → Set ℝ := fun k => if ∃ j < k, enum j = enum k then ∅ else Set.Ioo (enum k).1 (enum k).2
            have hWm : ∀ k, W k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => by
              dsimp only [W]; split_ifs; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem; exact lebesgue1D_open_mem_md isOpen_Ioo
            have hWdisj : Pairwise (Disjoint on W) := fun i j hij => by
              change Disjoint (W i) (W j); dsimp only [W]; split_ifs with hi hj hj
              · exact Set.empty_disjoint _
              · exact Set.empty_disjoint _
              · exact Set.disjoint_empty _
              · have hne_ij : enum i ≠ enum j := fun heq => by
                  rcases lt_or_gt_of_ne hij with hlt | hgt; exact hj ⟨i, hlt, heq⟩; exact hi ⟨j, hgt, heq.symm⟩
                obtain ⟨xi, hxi, hxi_eq⟩ := (henum ▸ Set.mem_range_self i : enum i ∈ comps)
                obtain ⟨xj, hxj, hxj_eq⟩ := (henum ▸ Set.mem_range_self j : enum j ∈ comps)
                rw [hxi_eq, hxj_eq]
                rcases hcompU.2 xi hxi xj hxj with ⟨hL, hR⟩ | hd
                · exact (hne_ij (by rw [hxi_eq, hxj_eq, hL, hR])).elim
                · exact hd
            have hU_eqW : U = ⋃ k : ℕ, W k := by
              ext t; constructor
              · intro ht
                obtain ⟨k, hk⟩ := (henum ▸ ⟨t, ht, rfl⟩ : (openCompLeft U u t, openCompRight U v t) ∈ Set.range enum)
                classical
                let k₀ := Nat.find (⟨k, rfl⟩ : ∃ m, enum m = enum k)
                have hk₀_eq : enum k₀ = enum k := Nat.find_spec (⟨k, rfl⟩ : ∃ m, enum m = enum k)
                have hk₀_min : ∀ j < k₀, enum j ≠ enum k₀ := fun j hj heq =>
                  Nat.find_min (⟨k, rfl⟩ : ∃ m, enum m = enum k) hj (heq.trans hk₀_eq)
                refine Set.mem_iUnion.mpr ⟨k₀, ?_⟩
                dsimp only [W]
                rw [if_neg (by rintro ⟨j, hj, heq⟩; exact hk₀_min j hj heq), hk₀_eq, hk]
                exact ⟨(hcompU.1 t ht).1, (hcompU.1 t ht).2.1⟩
              · rintro ⟨_, ⟨k, rfl⟩, ht⟩; dsimp only [W] at ht; split_ifs at ht
                · exact ht.elim
                · obtain ⟨x, hx, hxk⟩ := (henum ▸ Set.mem_range_self k : enum k ∈ comps)
                  rw [hxk] at ht; exact (hcompU.1 x hx).2.2.2.2.1 ht
            have hV_eqW : V = ⋃ k : ℕ, V ∩ W k := by ext t; simp only [Set.mem_iUnion, Set.mem_inter_iff]; exact ⟨fun ht => by
              obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hU_eqW ▸ ht.1); exact ⟨k, ht, hk⟩, fun ⟨_, ht, _⟩ => ht⟩
            have hsum_U : TINT_DEF_00022_lebesgueMeasure1D U =
                TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_lebesgueMeasure1D (W k)) := by
              rw [hU_eqW]; exact TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint W hWm hWdisj
            rw [hV_eqW, hsum_U]
            refine le_trans (TINT_PRO_00026_countable_subadditivity TINT_DEF_00022_lebesgueMeasure1D _
              (fun k => TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_open_mem_md hV_open) (hWm k))) ?_
            refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
            have hterm : ∀ k, TINT_DEF_00022_lebesgueMeasure1D (V ∩ W k) ≤ ofReal (p / q) * TINT_DEF_00022_lebesgueMeasure1D (W k) := fun k => by
              dsimp only [W]; split_ifs
              · simp [TINT_DEF_00022_lebesgueMeasure1D.empty]
              · obtain ⟨x, hx, hxk⟩ := (henum ▸ Set.mem_range_self k : enum k ∈ comps)
                rw [hxk, lebesgue1D_Ioo_vol (lt_trans (hcompU.1 x hx).1 (hcompU.1 x hx).2.1),
                    ofReal_mul_md (div_nonneg (le_of_lt hp) (le_of_lt (lt_trans hp hpq))) (by linarith [(hcompU.1 x hx).1, (hcompU.1 x hx).2.1])]
                exact hcomp_bd x hx
            have hfin_sum : TINT_DEF_00016_partialSum (fun k => TINT_DEF_00022_lebesgueMeasure1D (V ∩ W k)) K ≤
                ofReal (p / q) * TINT_DEF_00016_partialSum (fun k => TINT_DEF_00022_lebesgueMeasure1D (W k)) K := by
              unfold TINT_DEF_00016_partialSum
              induction Finset.range (K + 1) using Finset.induction_on with
              | empty => simp [mul_zero]
              | @insert k T hk ih =>
                rw [Finset.sum_insert hk, Finset.sum_insert hk, TINT_DEF_00015_NNExtReal.left_distrib']
                exact add_le_add' (hterm k) ih
            exact le_trans hfin_sum (mul_le_mul' le_rfl (le_nnSup ⟨K, rfl⟩))
          · have hUe : U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
              hne ⟨(openCompLeft U u x, openCompRight U v x), x, hx, rfl⟩
            have hVe : V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
              have := hx.1; rw [hUe] at this; exact this
            rw [hVe, TINT_DEF_00022_lebesgueMeasure1D.empty]; exact TINT_DEF_00015_NNExtReal.zero_le _
        exact le_trans hV_le_pqU (by
          rw [← ofReal_mul_md (div_nonneg (le_of_lt hp) (le_of_lt (lt_trans hp hpq))) (by linarith)]
          exact mul_le_mul' le_rfl hU_len)
      exact ⟨V, hV_open, hV_sub, hAV, hV_vol⟩
    -- Más directo y breve: demostrar `λ₁*(A) ≤ (p/q) * λ₁(W)` para todo abierto `W ⊇ A` contenido en `(a, b)`
    have hcontract : ∀ (W : Set ℝ), IsOpen W → W ⊆ Set.Ioo a b → A ⊆ W →
        ∃ W' : Set ℝ, IsOpen W' ∧ W' ⊆ Set.Ioo a b ∧ A ⊆ W' ∧
          TINT_DEF_00022_lebesgueMeasure1D W' ≤ ofReal (p / q) * TINT_DEF_00022_lebesgueMeasure1D W := fun W hWo hWsub hAW => by
      have hcpW := openComp_props hWo hWsub
      let comps : Set (ℝ × ℝ) := { pr | ∃ x ∈ W, pr = (openCompLeft W a x, openCompRight W b x) }
      have hcc : comps.Countable := by
        have hinj : ∀ pr ∈ comps, ∃ r : ℚ, pr.1 < (r : ℝ) ∧ (r : ℝ) < pr.2 := fun pr ⟨x, hx, hp'⟩ => by
          subst hp'; exact exists_rat_btwn (lt_trans (hcpW.1 x hx).1 (hcpW.1 x hx).2.1)
        let φ : comps → ℚ := fun pr => (hinj pr.1 pr.2).choose
        have hφi : Function.Injective φ := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq => by
          have h1 := (hinj p₁ hp₁).choose_spec; have h2 := (hinj p₂ hp₂).choose_spec
          change p₁.1 < (φ ⟨p₁, hp₁⟩ : ℝ) ∧ (φ ⟨p₁, hp₁⟩ : ℝ) < p₁.2 at h1
          change p₂.1 < (φ ⟨p₂, hp₂⟩ : ℝ) ∧ (φ ⟨p₂, hp₂⟩ : ℝ) < p₂.2 at h2
          rw [hEq] at h1
          obtain ⟨x₁, hx₁, rfl⟩ := hp₁; obtain ⟨x₂, hx₂, rfl⟩ := hp₂
          rcases hcpW.2 x₁ hx₁ x₂ hx₂ with ⟨hL, hR⟩ | hd
          · exact Subtype.ext (Prod.ext hL hR)
          · exact (Set.disjoint_left.mp hd h1 h2).elim
        haveI : Countable comps := Function.Injective.countable hφi
        exact Set.to_countable comps
      by_cases hne : comps.Nonempty
      · obtain ⟨enum, henum⟩ := hcc.exists_eq_range hne
        have hV_k : ∀ k, ∃ V : Set ℝ, IsOpen V ∧ V ⊆ Set.Ioo (enum k).1 (enum k).2 ∧
            A ∩ Set.Ioo (enum k).1 (enum k).2 ⊆ V ∧
            TINT_DEF_00022_lebesgueMeasure1D V ≤ ofReal (p / q * ((enum k).2 - (enum k).1)) := fun k => by
          obtain ⟨x, hx, hxk⟩ := (henum ▸ Set.mem_range_self k : enum k ∈ comps)
          rw [hxk]; exact hstep _ _ (hcpW.1 x hx).2.2.1 (lt_trans (hcpW.1 x hx).1 (hcpW.1 x hx).2.1) (hcpW.1 x hx).2.2.2.1
        choose Vk hVko hVksub hVkA hVkvol using hV_k
        let W' := ⋃ k : ℕ, if ∃ j < k, enum j = enum k then ∅ else Vk k
        let U_k : ℕ → Set ℝ := fun k => if ∃ j < k, enum j = enum k then ∅ else Set.Ioo (enum k).1 (enum k).2
        have hUk_m : ∀ k, U_k k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k => by
          dsimp only [U_k]; split_ifs; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem; exact lebesgue1D_open_mem_md isOpen_Ioo
        have hUk_disj : Pairwise (Disjoint on U_k) := fun i j hij => by
          change Disjoint (U_k i) (U_k j); dsimp only [U_k]; split_ifs with hi hj hj
          · exact Set.empty_disjoint _
          · exact Set.empty_disjoint _
          · exact Set.disjoint_empty _
          · have hne_ij : enum i ≠ enum j := fun heq => by
              rcases lt_or_gt_of_ne hij with hlt | hgt; exact hj ⟨i, hlt, heq⟩; exact hi ⟨j, hgt, heq.symm⟩
            obtain ⟨xi, hxi, hxi_eq⟩ := (henum ▸ Set.mem_range_self i : enum i ∈ comps)
            obtain ⟨xj, hxj, hxj_eq⟩ := (henum ▸ Set.mem_range_self j : enum j ∈ comps)
            rw [hxi_eq, hxj_eq]
            rcases hcompU_dummy : hcpW.2 xi hxi xj hxj with ⟨hL, hR⟩ | hd
            · exact (hne_ij (by rw [hxi_eq, hxj_eq, hL, hR])).elim
            · exact hd
        have hW_eq : W = ⋃ k : ℕ, U_k k := by
          ext t; constructor
          · intro ht
            obtain ⟨k, hk⟩ := (henum ▸ ⟨t, ht, rfl⟩ : (openCompLeft W a t, openCompRight W b t) ∈ Set.range enum)
            classical
            let k₀ := Nat.find (⟨k, rfl⟩ : ∃ m, enum m = enum k)
            have hk₀_eq : enum k₀ = enum k := Nat.find_spec (⟨k, rfl⟩ : ∃ m, enum m = enum k)
            have hk₀_min : ∀ j < k₀, enum j ≠ enum k₀ := fun j hj heq =>
              Nat.find_min (⟨k, rfl⟩ : ∃ m, enum m = enum k) hj (heq.trans hk₀_eq)
            refine Set.mem_iUnion.mpr ⟨k₀, ?_⟩
            dsimp only [U_k]
            rw [if_neg (by rintro ⟨j, hj, heq⟩; exact hk₀_min j hj heq), hk₀_eq, hk]
            exact ⟨(hcpW.1 t ht).1, (hcpW.1 t ht).2.1⟩
          · rintro ⟨_, ⟨k, rfl⟩, ht⟩; dsimp only [U_k] at ht; split_ifs at ht
            · exact ht.elim
            · obtain ⟨x, hx, hxk⟩ := (henum ▸ Set.mem_range_self k : enum k ∈ comps)
              rw [hxk] at ht; exact (hcpW.1 x hx).2.2.2.2.1 ht
        refine ⟨W', isOpen_iUnion fun k => by split_ifs; exact isOpen_empty; exact hVko k, ?_, ?_, ?_⟩
        · intro t ht; obtain ⟨k, htk⟩ := Set.mem_iUnion.mp ht; split_ifs at htk
          · exact htk.elim
          · obtain ⟨x, hx, hxk⟩ := (henum ▸ Set.mem_range_self k : enum k ∈ comps)
            have ht' : t ∈ Set.Ioo (enum k).1 (enum k).2 := hVksub k htk
            rw [hxk] at ht'
            exact hWsub ((hcpW.1 x hx).2.2.2.2.1 ht')
        · intro t htA
          obtain ⟨k, htk⟩ := Set.mem_iUnion.mp (hW_eq ▸ hAW htA)
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          dsimp only [U_k] at htk; split_ifs at htk with hd
          · exact htk.elim
          · rw [if_neg hd]; exact hVkA k ⟨htA, htk⟩
        · have hW_sum := TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint U_k hUk_m hUk_disj
          rw [← hW_eq] at hW_sum; rw [hW_sum]
          refine le_trans (TINT_PRO_00026_countable_subadditivity TINT_DEF_00022_lebesgueMeasure1D _ fun k => by
            split_ifs; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem; exact lebesgue1D_open_mem_md (hVko k)) ?_
          refine nnSup_le ?_; rintro _ ⟨K, rfl⟩
          have hterm : ∀ k, TINT_DEF_00022_lebesgueMeasure1D (if ∃ j < k, enum j = enum k then ∅ else Vk k) ≤
              ofReal (p / q) * TINT_DEF_00022_lebesgueMeasure1D (U_k k) := fun k => by
            dsimp only [U_k]; split_ifs
            · simp [TINT_DEF_00022_lebesgueMeasure1D.empty]
            · obtain ⟨x, hx, hxk⟩ := (henum ▸ Set.mem_range_self k : enum k ∈ comps)
              rw [hxk, lebesgue1D_Ioo_vol (lt_trans (hcpW.1 x hx).1 (hcpW.1 x hx).2.1),
                  ofReal_mul_md (div_nonneg (le_of_lt hp) (le_of_lt (lt_trans hp hpq))) (by linarith [(hcpW.1 x hx).1, (hcpW.1 x hx).2.1])]
              have hvol := hVkvol k
              rw [hxk] at hvol
              exact hvol
          have hps : TINT_DEF_00016_partialSum (fun k => TINT_DEF_00022_lebesgueMeasure1D (if ∃ j < k, enum j = enum k then ∅ else Vk k)) K ≤
              ofReal (p / q) * TINT_DEF_00016_partialSum (fun k => TINT_DEF_00022_lebesgueMeasure1D (U_k k)) K := by
            unfold TINT_DEF_00016_partialSum
            induction Finset.range (K + 1) using Finset.induction_on with
            | empty => simp [mul_zero]
            | @insert k T hk ih =>
              rw [Finset.sum_insert hk, Finset.sum_insert hk, TINT_DEF_00015_NNExtReal.left_distrib']
              exact add_le_add' (hterm k) ih
          exact le_trans hps (mul_le_mul' le_rfl (le_nnSup ⟨K, rfl⟩))
      · have hWe : W = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
          hne ⟨(openCompLeft W a x, openCompRight W b x), x, hx, rfl⟩
        exact ⟨∅, isOpen_empty, Set.empty_subset _, by rwa [hWe] at hAW, by simp [TINT_DEF_00022_lebesgueMeasure1D.empty]⟩
    have hpq_nn : 0 ≤ p / q := div_nonneg (le_of_lt hp) (le_of_lt (lt_trans hp hpq))
    have hiter : ∀ r : ℕ, ∃ W : Set ℝ, IsOpen W ∧ W ⊆ Set.Ioo a b ∧ A ⊆ W ∧
        TINT_DEF_00022_lebesgueMeasure1D W ≤ ofReal ((p / q) ^ r * (b - a)) := fun r => by
      induction r with
      | zero => exact ⟨Set.Ioo a b, isOpen_Ioo, le_rfl, fun _ hx => hx.1, by rw [pow_zero, one_mul, lebesgue1D_Ioo_vol hab]⟩
      | succ r ih =>
        obtain ⟨W, hWo, hWsub, hAW, hWvol⟩ := ih
        obtain ⟨W', hW'o, hW'sub, hAW', hW'vol⟩ := hcontract W hWo hWsub hAW
        refine ⟨W', hW'o, hW'sub, hAW', le_trans hW'vol ?_⟩
        refine le_trans (mul_le_mul' le_rfl hWvol) ?_
        rw [ofReal_mul_md hpq_nn (mul_nonneg (pow_nonneg hpq_nn r) (by linarith))]
        exact le_of_eq (congrArg ofReal (by rw [pow_succ]; ring))
    refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
    have hle_r : ∀ r : ℕ, TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) ≤ ofReal ((p / q) ^ r * (b - a)) := fun r => by
      obtain ⟨W, _, _, hAW, hWvol⟩ := hiter r
      exact le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono hAW)) hWvol
    have htend : Filter.Tendsto (fun r : ℕ => (p / q) ^ r * (b - a)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun r : ℕ => (p / q) ^ r) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hpq_nn ((div_lt_one (lt_trans hp hpq)).mpr hpq)
      simpa [zero_mul] using h1.mul_const (b - a)
    cases hval : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) with
    | posInf => have h := hle_r 0; rw [hval, ofReal_of_nonneg_md (mul_nonneg (pow_nonneg hpq_nn 0) (by linarith))] at h; exact False.elim h
    | finite t ht =>
      have ht0 : t = 0 := by
        by_contra hne; have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
        obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp htend t htp)
        have hlt := hr r le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hpq_nn r) (by linarith))] at hlt
        have h := hle_r r; rw [hval, ofReal_of_nonneg_md (mul_nonneg (pow_nonneg hpq_nn r) (by linarith))] at h
        linarith [show t ≤ (p / q) ^ r * (b - a) from h]
      rw [← ofReal_of_nonneg_md ht, ht0, ofReal_zero_md]
  -- Paso 3: unir los conjuntos nulos para concluir `λ₁(N) = 0`
  have hQ_pos : ({ q : ℚ | 0 < q }).Countable := Set.to_countable _
  have hpair_null : ∀ (h : ℝ → ℝ), MonotoneOn h (Set.Icc a b) →
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' { x ∈ Set.Ioo a b |
        TINT_PRO_00046_leftLim a h x = h x ∧ TINT_PRO_00046_rightLim b h x = h x ∧
        TINT_DEF_00043_diniLowerLeft a b h x < TINT_DEF_00043_diniUpperRight a b h x }) = 0 := fun h hh => by
    let S := { x ∈ Set.Ioo a b |
      TINT_PRO_00046_leftLim a h x = h x ∧ TINT_PRO_00046_rightLim b h x = h x ∧
      TINT_DEF_00043_diniLowerLeft a b h x < TINT_DEF_00043_diniUpperRight a b h x }
    let P := { pq : ℚ × ℚ | 0 < pq.1 ∧ pq.1 < pq.2 }
    have hsub : S ⊆ ⋃ pq : P, { x ∈ Set.Ioo a b |
        TINT_PRO_00046_leftLim a h x = h x ∧ TINT_PRO_00046_rightLim b h x = h x ∧
        TINT_DEF_00043_diniLowerLeft a b h x < TINT_DEF_00015_ExtReal.finite (pq.1.1 : ℝ) ∧
        TINT_DEF_00015_ExtReal.finite (pq.1.2 : ℝ) < TINT_DEF_00043_diniUpperRight a b h x } := by
      rintro x ⟨hxI, hxL, hxR, hlt⟩
      have hDL_nn : TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniLowerLeft a b h x := by
        refine le_trans ?_ ((TINT_PRO_00023_isLUB_extSup _).1 ⟨1, zero_lt_one, rfl⟩)
        refine (TINT_PRO_00023_isGLB_extInf _).2 ?_
        rintro _ ⟨d, hd, hdδ, rfl⟩
        exact div_nonneg (sub_nonneg.mpr (hh ⟨by linarith [lt_of_lt_of_le hdδ (min_le_right _ _), hxI.1], by linarith [hxI.2]⟩
          ⟨le_of_lt hxI.1, le_of_lt hxI.2⟩ (by linarith))) (le_of_lt hd)
      have hex_pq : ∃ p q : ℚ, 0 < p ∧ p < q ∧
          TINT_DEF_00043_diniLowerLeft a b h x < .finite (p : ℝ) ∧
          .finite (q : ℝ) < TINT_DEF_00043_diniUpperRight a b h x := by
        cases hL : TINT_DEF_00043_diniLowerLeft a b h x with
        | negInf => rw [hL] at hDL_nn; exact (nomatch hDL_nn)
        | posInf => rw [hL] at hlt; exact (nomatch hlt)
        | finite r =>
          have hr_nn : 0 ≤ r := by rw [hL] at hDL_nn; exact hDL_nn
          cases hR : TINT_DEF_00043_diniUpperRight a b h x with
          | negInf => rw [hL, hR] at hlt; exact (nomatch hlt)
          | posInf =>
            obtain ⟨p, hp1, _⟩ := exists_rat_btwn (show r < r + 1 by linarith)
            obtain ⟨q, hq1, _⟩ := exists_rat_btwn (show (p : ℝ) < (p : ℝ) + 1 by linarith)
            exact ⟨p, q, by exact_mod_cast lt_of_le_of_lt hr_nn hp1, by exact_mod_cast hq1, hp1, trivial⟩
          | finite s =>
            rw [hL, hR] at hlt
            obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show r < s from hlt)
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
            exact ⟨p, q, by exact_mod_cast lt_of_le_of_lt hr_nn hp1, by exact_mod_cast hq1, hp1, hq2⟩
      obtain ⟨p, q, hp, hpq, h1, h2⟩ := hex_pq
      exact Set.mem_iUnion.mpr ⟨⟨(p, q), hp, hpq⟩, hxI, hxL, hxR, h1, h2⟩
    haveI : Countable P := Subtype.countable
    obtain ⟨enum, henum⟩ := (Set.countable_univ : (Set.univ : Set P).Countable).exists_eq_range
      ⟨⟨(1, 2), by norm_num, by norm_num⟩, Set.mem_univ _⟩
    have hU0 : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' ⋃ k : ℕ, { x ∈ Set.Ioo a b |
        TINT_PRO_00046_leftLim a h x = h x ∧ TINT_PRO_00046_rightLim b h x = h x ∧
        TINT_DEF_00043_diniLowerLeft a b h x < .finite ((enum k).1.1 : ℝ) ∧
        .finite ((enum k).1.2 : ℝ) < TINT_DEF_00043_diniUpperRight a b h x }) = 0 := by
      have himg : TINT_DEF_00022_embed1D '' (⋃ k : ℕ, { x ∈ Set.Ioo a b |
          TINT_PRO_00046_leftLim a h x = h x ∧ TINT_PRO_00046_rightLim b h x = h x ∧
          TINT_DEF_00043_diniLowerLeft a b h x < .finite ((enum k).1.1 : ℝ) ∧
          .finite ((enum k).1.2 : ℝ) < TINT_DEF_00043_diniUpperRight a b h x }) =
        ⋃ k : ℕ, TINT_DEF_00022_embed1D '' { x ∈ Set.Ioo a b |
          TINT_PRO_00046_leftLim a h x = h x ∧ TINT_PRO_00046_rightLim b h x = h x ∧
          TINT_DEF_00043_diniLowerLeft a b h x < .finite ((enum k).1.1 : ℝ) ∧
          .finite ((enum k).1.2 : ℝ) < TINT_DEF_00043_diniUpperRight a b h x } := Set.image_iUnion
      rw [himg]
      refine le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter 1).iUnion_le _) (nnSup_le (by
        rintro _ ⟨K, rfl⟩
        unfold TINT_DEF_00016_partialSum
        exact le_of_eq (Finset.sum_eq_zero fun k _ =>
          hApq_null h hh ((enum k).1.1 : ℝ) ((enum k).1.2 : ℝ) (by exact_mod_cast (enum k).2.1) (by exact_mod_cast (enum k).2.2)))))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    refine le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono fun x hx => ?_)) (le_of_eq hU0))
      (TINT_DEF_00015_NNExtReal.zero_le _)
    obtain ⟨pq, hpq⟩ := Set.mem_iUnion.mp (hsub hx)
    obtain ⟨k, hk⟩ := henum ▸ Set.mem_univ pq
    exact Set.mem_iUnion.mpr ⟨k, hk.symm ▸ hpq⟩
  -- Simetría para `D⁻ f ≤ D_+ f` usando `f̃(t) = -f(a + b - t)`
  let ft : ℝ → ℝ := fun t => -f (a + b - t)
  have hft_mono : MonotoneOn ft (Set.Icc a b) := fun s hs t ht hst => by
    dsimp only [ft]
    have h1 : a + b - t ∈ Set.Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 : a + b - s ∈ Set.Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h := hf h1 h2 (by linarith)
    exact neg_le_neg h
  have hN_sub : N ⊆ {a, b} ∪ Df ∪
      { x ∈ Set.Ioo a b \ Df | TINT_DEF_00043_diniUpperRight a b f x = .posInf } ∪
      { x ∈ Set.Ioo a b | TINT_PRO_00046_leftLim a f x = f x ∧ TINT_PRO_00046_rightLim b f x = f x ∧
        TINT_DEF_00043_diniLowerLeft a b f x < TINT_DEF_00043_diniUpperRight a b f x } ∪
      ((fun t => a + b - t) '' { t ∈ Set.Ioo a b |
        TINT_PRO_00046_leftLim a ft t = ft t ∧ TINT_PRO_00046_rightLim b ft t = ft t ∧
        TINT_DEF_00043_diniLowerLeft a b ft t < TINT_DEF_00043_diniUpperRight a b ft t }) := by
    rintro x ⟨hxI, hxnot⟩
    by_cases he : x = a ∨ x = b
    · exact Or.inl (Or.inl (Or.inl (Or.inl he)))
    · push Not at he
      have hxO : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm he.1), lt_of_le_of_ne hxI.2 he.2⟩
      by_cases hxD : x ∈ Df
      · exact Or.inl (Or.inl (Or.inl (Or.inr hxD)))
      · obtain ⟨hxL, hxR⟩ := hcont_off x ⟨hxO, hxD⟩
        by_cases hinf : TINT_DEF_00043_diniUpperRight a b f x = .posInf
        · exact Or.inl (Or.inl (Or.inr ⟨⟨hxO, hxD⟩, hinf⟩))
        · by_cases h1 : TINT_DEF_00043_diniLowerLeft a b f x < TINT_DEF_00043_diniUpperRight a b f x
          · exact Or.inl (Or.inr ⟨hxO, hxL, hxR, h1⟩)
          · right
            have hUR_le_LL : TINT_DEF_00043_diniUpperRight a b f x ≤ TINT_DEF_00043_diniLowerLeft a b f x := le_of_not_gt h1
            have hLR_nn : TINT_DEF_00015_ExtReal.finite 0 ≤ TINT_DEF_00043_diniLowerRight a b f x := by
              refine le_trans ?_ ((TINT_PRO_00023_isLUB_extSup _).1 ⟨1, zero_lt_one, rfl⟩)
              refine (TINT_PRO_00023_isGLB_extInf _).2 ?_
              rintro _ ⟨d, hd, hdδ, rfl⟩
              exact div_nonneg (sub_nonneg.mpr (hf hxI ⟨by linarith [hxO.1], by linarith [lt_of_lt_of_le hdδ (min_le_right _ _)]⟩ (by linarith))) (le_of_lt hd)
            have hLL_le_UL := (TINT_DEF_00043_dini_deriv_iff (f := f) hxO 0).2.1
            have hLR_le_UR := (TINT_DEF_00043_dini_deriv_iff (f := f) hxO 0).1
            have hLR_lt_UL : TINT_DEF_00043_diniLowerRight a b f x < TINT_DEF_00043_diniUpperLeft a b f x := by
              by_contra hn; push Not at hn
              cases hUR : TINT_DEF_00043_diniUpperRight a b f x with
              | posInf => exact hinf hUR
              | negInf => rw [hUR] at hLR_le_UR; have := le_trans hLR_nn hLR_le_UR; exact (nomatch this)
              | finite L =>
                have hLR : TINT_DEF_00043_diniLowerRight a b f x = .finite L :=
                  le_antisymm (hUR ▸ hLR_le_UR) (le_trans (le_trans (hUR ▸ hUR_le_LL) hLL_le_UL) hn)
                have hLL : TINT_DEF_00043_diniLowerLeft a b f x = .finite L :=
                  le_antisymm (le_trans hLL_le_UL (hLR ▸ hn)) (hUR ▸ hUR_le_LL)
                have hUL : TINT_DEF_00043_diniUpperLeft a b f x = .finite L :=
                  le_antisymm (hLR ▸ hn) (hLL ▸ hLL_le_UL)
                exact hxnot ⟨L, (TINT_DEF_00043_dini_deriv_iff hxO L).2.2.mpr ⟨hUR, hLR, hUL, hLL⟩⟩
            let t := a + b - x
            have htO : t ∈ Set.Ioo a b := ⟨by dsimp only [t]; linarith [hxO.2], by dsimp only [t]; linarith [hxO.1]⟩
            refine ⟨t, ⟨htO, ?_, ?_, ?_⟩, by dsimp only [t]; ring⟩
            · -- `ft(t⁻) = ft(t)`
              have hlat_t := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hft_mono
              refine le_antisymm (hlat_t.1 t ⟨le_of_lt htO.1, le_of_lt htO.2⟩).1 ?_
              by_contra hlt; push Not at hlt
              have hgap : 0 < ft t - TINT_PRO_00046_leftLim a ft t := by linarith
              -- `f(x⁺) = f(x)` implica que para todo `ε > 0`, existe `s ∈ (x, b]` con `f(s) < f(x) + ε`
              have hfx_r : TINT_PRO_00046_rightLim b f x = sInf (f '' Set.Ioc x b) := by unfold TINT_PRO_00046_rightLim; rw [if_neg (not_le_of_gt hxO.2)]
              obtain ⟨_, ⟨s, hs, rfl⟩, hs_lt⟩ := exists_lt_of_csInf_lt (show (f '' Set.Ioc x b).Nonempty from ⟨f b, b, ⟨hxO.2, le_rfl⟩, rfl⟩) (by rw [← hfx_r, hxR]; linarith : sInf (f '' Set.Ioc x b) < f x + (ft t - TINT_PRO_00046_leftLim a ft t))
              have hle_sup : ft (a + b - s) ≤ TINT_PRO_00046_leftLim a ft t := by
                unfold TINT_PRO_00046_leftLim; rw [if_neg (not_le_of_gt htO.1)]
                exact le_csSup ⟨ft t, fun _ ⟨w, hw, h⟩ => h ▸ hft_mono ⟨hw.1, le_trans (le_of_lt hw.2) (le_of_lt htO.2)⟩ ⟨le_of_lt htO.1, le_of_lt htO.2⟩ (le_of_lt hw.2)⟩
                  ⟨a + b - s, ⟨by linarith [hs.2], by dsimp only [t]; linarith [hs.1]⟩, rfl⟩
              dsimp only [ft] at hle_sup; rw [show a + b - (a + b - s) = s by ring] at hle_sup
              dsimp only [ft, t] at hs_lt; rw [show a + b - (a + b - x) = x by ring] at hs_lt; linarith
            · -- `ft(t⁺) = ft(t)`
              have hlat_t := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hft_mono
              refine le_antisymm ?_ (hlat_t.1 t ⟨le_of_lt htO.1, le_of_lt htO.2⟩).2
              by_contra hlt; push Not at hlt
              have hfx_l : TINT_PRO_00046_leftLim a f x = sSup (f '' Set.Ico a x) := by unfold TINT_PRO_00046_leftLim; rw [if_neg (not_le_of_gt hxO.1)]
              obtain ⟨_, ⟨s, hs, rfl⟩, hs_gt⟩ := exists_lt_of_lt_csSup (show (f '' Set.Ico a x).Nonempty from ⟨f a, a, ⟨le_rfl, hxO.1⟩, rfl⟩) (by rw [← hfx_l, hxL]; linarith : f x - (TINT_PRO_00046_rightLim b ft t - ft t) < sSup (f '' Set.Ico a x))
              have hge_inf : TINT_PRO_00046_rightLim b ft t ≤ ft (a + b - s) := by
                unfold TINT_PRO_00046_rightLim; rw [if_neg (not_le_of_gt htO.2)]
                exact csInf_le ⟨ft t, fun _ ⟨w, hw, h⟩ => h ▸ hft_mono ⟨le_of_lt htO.1, le_of_lt htO.2⟩ ⟨le_trans (le_of_lt htO.1) (le_of_lt hw.1), hw.2⟩ (le_of_lt hw.1)⟩
                  ⟨a + b - s, ⟨by dsimp only [t]; linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
              dsimp only [ft] at hge_inf; rw [show a + b - (a + b - s) = s by ring] at hge_inf
              dsimp only [ft, t] at hs_gt; rw [show a + b - (a + b - x) = x by ring] at hs_gt; linarith
            · -- `D_- ft(t) = D_+ f(x) < D⁻ f(x) = D⁺ ft(t)`
              have hq1 : ∀ d : ℝ, (ft t - ft (t - d)) / d = (f (x + d) - f x) / d := fun d => by
                dsimp only [ft, t]; rw [show a + b - (a + b - x - d) = x + d by ring, show a + b - (a + b - x) = x by ring]; ring
              have hq2 : ∀ d : ℝ, (ft (t + d) - ft t) / d = (f x - f (x - d)) / d := fun d => by
                dsimp only [ft, t]; rw [show a + b - (a + b - x + d) = x - d by ring, show a + b - (a + b - x) = x by ring]; ring
              have heq_LL : TINT_DEF_00043_diniLowerLeft a b ft t = TINT_DEF_00043_diniLowerRight a b f x := by
                unfold TINT_DEF_00043_diniLowerLeft TINT_DEF_00043_diniLowerRight
                congr 1; ext u; simp only [Set.mem_setOf_eq, show t - a = b - x by dsimp only [t]; ring, hq1]
              have heq_UR : TINT_DEF_00043_diniUpperRight a b ft t = TINT_DEF_00043_diniUpperLeft a b f x := by
                unfold TINT_DEF_00043_diniUpperRight TINT_DEF_00043_diniUpperLeft
                congr 1; ext u; simp only [Set.mem_setOf_eq, show b - t = x - a by dsimp only [t]; ring, hq2]
              rw [heq_LL, heq_UR]; exact hLR_lt_UL
  have hrefl_null : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' ((fun t => a + b - t) '' { t ∈ Set.Ioo a b |
      TINT_PRO_00046_leftLim a ft t = ft t ∧ TINT_PRO_00046_rightLim b ft t = ft t ∧
      TINT_DEF_00043_diniLowerLeft a b ft t < TINT_DEF_00043_diniUpperRight a b ft t })) = 0 := by
    let S := { t ∈ Set.Ioo a b |
      TINT_PRO_00046_leftLim a ft t = ft t ∧ TINT_PRO_00046_rightLim b ft t = ft t ∧
      TINT_DEF_00043_diniLowerLeft a b ft t < TINT_DEF_00043_diniUpperRight a b ft t }
    have hS0 := lebesgue1D_null_of_outer_zero (hpair_null ft hft_mono)
    let Q : TINT_DEF_00032_MatrixRn 1 := fun _ _ => -1
    have hQ_orth : TINT_DEF_00032_IsOrthogonalMat Q := by
      funext i j; fin_cases i; fin_cases j
      unfold TINT_DEF_00032_matMul TINT_DEF_00032_matTranspose TINT_DEF_00032_matId Q; simp
    have htr := (TINT_COR_00012_orthogonal_isometry_invariance Q hQ_orth (fun _ => a + b)).1 (TINT_DEF_00022_embed1D '' S) (lebesgue1D_mem_iff_n1.mp hS0.1)
    have hmap : (fun x : Fin 1 → ℝ => fun i => TINT_DEF_00032_matApply Q x i + (a + b)) '' (TINT_DEF_00022_embed1D '' S) =
        TINT_DEF_00022_embed1D '' ((fun t => a + b - t) '' S) := by
      ext z; constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨a + b - t, ⟨t, ht, rfl⟩, funext fun i => by
          fin_cases i; unfold TINT_DEF_00032_matApply Q TINT_DEF_00022_embed1D; simp [sub_eq_add_neg, add_comm]⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨TINT_DEF_00022_embed1D t, ⟨t, ht, rfl⟩, funext fun i => by
          fin_cases i; unfold TINT_DEF_00032_matApply Q TINT_DEF_00022_embed1D; simp [sub_eq_add_neg, add_comm]⟩
    rw [hmap] at htr; change TINT_DEF_00022_lebesgueMeasure 1 _ = 0
    rw [htr.2]; exact hS0.2
  have hN_outer : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' N) = 0 := by
    have hab_0 : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' ({a, b} : Set ℝ)) = 0 :=
      (lebesgue1D_countable_zero (Set.to_countable ({a, b} : Set ℝ))).2
    have hDf_0 : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Df) = 0 := hDf_null.2
    refine le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono hN_sub)) ?_)
      (TINT_DEF_00015_NNExtReal.zero_le _)
    repeat rw [Set.image_union]
    refine le_trans ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _) ?_
    refine le_trans (add_le_add' ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _) le_rfl) ?_
    refine le_trans (add_le_add' (add_le_add' ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _) le_rfl) le_rfl) ?_
    refine le_trans (add_le_add' (add_le_add' (add_le_add' ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _) le_rfl) le_rfl) le_rfl) ?_
    rw [hab_0, hDf_0, hInf_null, hpair_null f hf, hrefl_null]
    simp only [add_zero]
    exact le_rfl
  have hN_null := lebesgue1D_null_of_outer_zero hN_outer
  -- Parte (2): no negatividad, medibilidad e integral `≤ f(b) - f(a)` vía Fatou en la cola `k ≥ k₀`
  have hfp_nn : ∀ x ∈ Set.Icc a b \ N, 0 ≤ fp x := fun x ⟨hxI, hxN⟩ => by
    dsimp only [fp]; rw [if_pos ⟨hxI, hxN⟩]
    obtain ⟨L, hL⟩ := not_not.mp (fun h => hxN ⟨hxI, h⟩)
    rw [hL.deriv]
    by_contra hlt; push Not at hlt
    have hd := (Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp hL)) (-L) (by linarith)
    obtain ⟨δ, hδ, hδb⟩ := hd
    by_cases hxb : x = b
    · let s := min δ (b - a) / 2
      have hs_pos : 0 < s := by dsimp only [s]; have := lt_min hδ (sub_pos.mpr hab); positivity
      have hstep := hδb (show -s ≠ 0 by linarith)
        (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs_pos]; dsimp only [s]; linarith [min_le_left δ (b - a), lt_min hδ (sub_pos.mpr hab)])
      rw [Real.dist_eq] at hstep
      have hnn : 0 ≤ (-s)⁻¹ • (f (x + -s) - f x) := by
        have hle : f (x + -s) ≤ f x := hf
          ⟨by dsimp only [s]; linarith [hxb, min_le_right δ (b - a), lt_min hδ (sub_pos.mpr hab)],
           by linarith [hxI.2]⟩ hxI (by linarith)
        simp only [smul_eq_mul]
        rw [show (-s)⁻¹ * (f (x + -s) - f x) = (f x - f (x + -s)) / s by field_simp; ring]
        exact div_nonneg (by linarith) (le_of_lt hs_pos)
      linarith [(abs_lt.mp hstep).2]
    · let h := min δ (b - x) / 2
      have hh : 0 < h := by dsimp only [h]; have := lt_min hδ (sub_pos.mpr (lt_of_le_of_ne hxI.2 hxb)); positivity
      have hstep := hδb (ne_of_gt hh) (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; dsimp only [h]; linarith [min_le_left δ (b - x), lt_min hδ (sub_pos.mpr (lt_of_le_of_ne hxI.2 hxb))])
      rw [Real.dist_eq] at hstep
      have hnn : 0 ≤ h⁻¹ • (f (x + h) - f x) := by
        have : f x ≤ f (x + h) := hf hxI ⟨by linarith [hxI.1], by dsimp only [h]; linarith [min_le_right δ (b - x), lt_min hδ (sub_pos.mpr (lt_of_le_of_ne hxI.2 hxb))]⟩ (by linarith)
        simp only [smul_eq_mul]; exact mul_nonneg (by positivity) (by linarith)
      linarith [(abs_lt.mp hstep).2]
  -- Extensión `fExt(t) = f(b)` para `t > b` (y `f(a)` para `t < a`)
  let fExt : ℝ → ℝ := fun t => if t ≤ a then f a else if b ≤ t then f b else f t
  have hfExt_mono : Monotone fExt := fun s t hst => by
    dsimp only [fExt]
    by_cases hs1 : s ≤ a
    · rw [if_pos hs1]
      by_cases ht1 : t ≤ a
      · rw [if_pos ht1]
      · rw [if_neg ht1]
        by_cases ht2 : b ≤ t
        · rw [if_pos ht2]; exact hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)
        · rw [if_neg ht2]; exact hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_not_ge ht1, le_of_not_ge ht2⟩ (le_of_not_ge ht1)
    · rw [if_neg hs1]
      have ht1 : ¬ t ≤ a := fun h => hs1 (le_trans hst h)
      rw [if_neg ht1]
      by_cases hs2 : b ≤ s
      · rw [if_pos hs2, if_pos (le_trans hs2 hst)]
      · rw [if_neg hs2]
        by_cases ht2 : b ≤ t
        · rw [if_pos ht2]; exact hf ⟨le_of_not_ge hs1, le_of_not_ge hs2⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_not_ge hs2)
        · rw [if_neg ht2]; exact hf ⟨le_of_not_ge hs1, le_of_not_ge hs2⟩ ⟨le_of_not_ge ht1, le_of_not_ge ht2⟩ hst
  have hfExt_eq : ∀ t ∈ Set.Icc a b, fExt t = f t := fun t ht => by
    dsimp only [fExt]; split_ifs with h1 h2
    · rw [le_antisymm h1 ht.1]
    · rw [le_antisymm ht.2 h2]
    · rfl
  have hfExt_meas : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D fExt := fun c => by
    let S := { t : ℝ | c < fExt t }
    by_cases hne : S.Nonempty
    · let t₀ := sInf S
      by_cases hbdd : BddBelow S
      · by_cases hmem : t₀ ∈ S
        · have heq : S = Set.Ici t₀ := by
            ext t; constructor
            · intro ht; exact csInf_le hbdd ht
            · intro ht; exact lt_of_lt_of_le hmem (hfExt_mono ht)
          change S ∈ TINT_DEF_00022_lebesgueSigma1D.sets
          rw [show S = Set.Ici t₀ from heq]
          have hc : Set.Ici t₀ = (Set.Iio t₀)ᶜ := by ext t; simp
          rw [hc]; exact TINT_DEF_00022_lebesgueSigma1D.compl_mem (lebesgue1D_open_mem_md isOpen_Iio)
        · have heq : S = Set.Ioi t₀ := by
            ext t; constructor
            · intro ht; exact lt_of_le_of_ne (csInf_le hbdd ht) fun he => by rw [← he] at ht; exact hmem ht
            · intro ht; obtain ⟨s, hsS, hst⟩ := exists_lt_of_csInf_lt hne ht
              exact lt_of_lt_of_le hsS (hfExt_mono (le_of_lt hst))
          change S ∈ TINT_DEF_00022_lebesgueSigma1D.sets
          rw [show S = Set.Ioi t₀ from heq]; exact lebesgue1D_open_mem_md isOpen_Ioi
      · have heq : S = Set.univ := by
          ext t; simp only [Set.mem_univ, iff_true]
          by_contra hn; exact hbdd ⟨t, fun s hs => by by_contra hlt; exact hn (lt_of_lt_of_le hs (hfExt_mono (le_of_not_ge hlt)))⟩
        change S ∈ TINT_DEF_00022_lebesgueSigma1D.sets
        rw [show S = Set.univ from heq]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
    · change S ∈ TINT_DEF_00022_lebesgueSigma1D.sets
      rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / (b - a))
  have hk₀_pos : 0 < k₀ + 1 := Nat.succ_pos k₀
  have hinv_k0 : 1 / ((k₀ + 1 : ℕ) : ℝ) < b - a := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / (b - a) < ((k₀ + 1 : ℕ) : ℝ) := lt_trans hk₀ (by exact_mod_cast Nat.lt_succ_self k₀)
    have := (div_lt_iff₀ (sub_pos.mpr hab)).mp h1; linarith
  let gk : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun j x =>
    ofReal (((k₀ + j + 1 : ℕ) : ℝ) * (fExt (x + 1 / ((k₀ + j + 1 : ℕ) : ℝ)) - fExt x)) *
      TINT_DEF_00024_nnIndicator (Set.Icc a b) x
  have hdiff_m_all : ∀ j : ℕ, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => ofReal (fExt (x + 1 / ((k₀ + j + 1 : ℕ) : ℝ)) - fExt x)) := fun j c => by
    let K : ℝ := ((k₀ + j + 1 : ℕ) : ℝ)
    have hKp : 0 < K := by dsimp only [K]; positivity
    have htr_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D (fun x => fExt (x + 1 / K)) := fun d => by
      have heq : { x | d < fExt (x + 1 / K) } = (fun t => t - 1 / K) '' { t | d < fExt t } := by
        ext x; exact ⟨fun h => ⟨x + 1 / K, h, by ring⟩, fun ⟨t, ht, htx⟩ => by subst htx; simpa using ht⟩
      let I1 : TINT_DEF_00032_MatrixRn 1 := fun _ _ => 1
      have hI_orth : TINT_DEF_00032_IsOrthogonalMat I1 := by
        funext i j; fin_cases i; fin_cases j
        unfold TINT_DEF_00032_matMul TINT_DEF_00032_matTranspose TINT_DEF_00032_matId I1; simp
      have hmeas_n : TINT_DEF_00022_embed1D '' { t | d < fExt t } ∈ (TINT_DEF_00022_lebesgueSigma 1).sets :=
        lebesgue1D_mem_iff_n1.mp (hfExt_meas d)
      have htr := (TINT_COR_00012_orthogonal_isometry_invariance I1 hI_orth (fun _ => -(1 / K))).1 _ hmeas_n
      refine lebesgue1D_mem_iff_n1.mpr ?_
      have hEq_im : TINT_DEF_00022_embed1D '' { x | d < fExt (x + 1 / K) } =
          (fun x : Fin 1 → ℝ => fun i => TINT_DEF_00032_matApply I1 x i + -(1 / K)) ''
            (TINT_DEF_00022_embed1D '' { t | d < fExt t }) := by
        rw [heq]; ext z; constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨TINT_DEF_00022_embed1D t, ⟨t, ht, rfl⟩, funext fun i => by
            fin_cases i; unfold TINT_DEF_00032_matApply I1 TINT_DEF_00022_embed1D; simp [sub_eq_add_neg]⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨t - 1 / K, ⟨t, ht, rfl⟩, funext fun i => by
            fin_cases i; unfold TINT_DEF_00032_matApply I1 TINT_DEF_00022_embed1D; simp [sub_eq_add_neg]⟩
      rw [show { x | TINT_DEF_00015_ExtReal.finite d < TINT_DEF_00015_ExtReal.finite (fExt (x + 1 / K)) } =
        { x | d < fExt (x + 1 / K) } from rfl, hEq_im]
      exact htr.1
    by_cases hc : c < 0
    · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite c < (ofReal (fExt (x + 1 / K) - fExt x)).toExtReal } = Set.univ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        rw [ofReal_of_nonneg_md (sub_nonneg.mpr (hfExt_mono (by linarith [div_pos one_pos hKp] : x ≤ x + 1 / K)))]
        show c < _; linarith [sub_nonneg.mpr (hfExt_mono (by linarith [div_pos one_pos hKp] : x ≤ x + 1 / K))]
      rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
    · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite c < (ofReal (fExt (x + 1 / K) - fExt x)).toExtReal } =
          ⋃ q : ℚ, { x | (q : ℝ) < fExt (x + 1 / K) } ∩ { x | fExt x < (q : ℝ) - c } := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff,
          ofReal_of_nonneg_md (sub_nonneg.mpr (hfExt_mono (by linarith [div_pos one_pos hKp] : x ≤ x + 1 / K)))]
        show (c < fExt (x + 1 / K) - fExt x) ↔ _
        constructor
        · intro h; obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c + fExt x < fExt (x + 1 / K) by linarith)
          exact ⟨q, hq2, by linarith⟩
        · rintro ⟨q, hq1, hq2⟩; linarith
      rw [heq]
      obtain ⟨en, hen⟩ := (Set.countable_univ : (Set.univ : Set ℚ).Countable).exists_eq_range ⟨0, Set.mem_univ _⟩
      have hEq2 : (⋃ q : ℚ, { x | (q : ℝ) < fExt (x + 1 / K) } ∩ { x | fExt x < (q : ℝ) - c }) =
          ⋃ m : ℕ, { x | (en m : ℝ) < fExt (x + 1 / K) } ∩ { x | fExt x < (en m : ℝ) - c } := by
        ext x; simp only [Set.mem_iUnion]; constructor
        · rintro ⟨q, hq⟩; obtain ⟨m, rfl⟩ := hen ▸ Set.mem_univ q; exact ⟨m, hq⟩
        · rintro ⟨m, hm⟩; exact ⟨en m, hm⟩
      rw [hEq2]
      refine TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ fun m =>
        TINT_DEF_00022_lebesgueSigma1D.inter_mem (htr_m _) ?_
      have hlt_m : { x | fExt x < (en m : ℝ) - c } = ⋃ r : ℕ, { x | (en m : ℝ) - c - 1 / ((r + 1 : ℕ) : ℝ) < fExt x }ᶜ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_compl_iff]; constructor
        · intro h; obtain ⟨r, hr⟩ := exists_nat_gt (1 / ((en m : ℝ) - c - fExt x))
          refine ⟨r, not_lt_of_ge ?_⟩
          have h1 : 1 / ((r + 1 : ℕ) : ℝ) < (en m : ℝ) - c - fExt x := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ (by linarith : 0 < (en m : ℝ) - c - fExt x)).mp (lt_trans hr (show (r : ℝ) < ((r + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self r)); linarith
          linarith
        · rintro ⟨r, hr⟩; have := le_of_not_gt hr; linarith [show 0 < 1 / ((r + 1 : ℕ) : ℝ) by positivity]
      rw [hlt_m]; exact TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ fun r =>
        TINT_DEF_00022_lebesgueSigma1D.compl_mem (hfExt_meas _)
  have hgk_m : ∀ j, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (gk j) := fun j => by
    let K : ℝ := ((k₀ + j + 1 : ℕ) : ℝ)
    have hKp : 0 < K := by dsimp only [K]; positivity
    have hmul_eq : gk j = fun x => ofReal K * (ofReal (fExt (x + 1 / K) - fExt x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) :=
      funext fun x => by
        dsimp only [gk]; rw [← TINT_DEF_00015_NNExtReal.mul_assoc',
          ofReal_mul_md (le_of_lt hKp) (sub_nonneg.mpr (hfExt_mono (by linarith [div_pos one_pos hKp] : x ≤ x + 1 / K)))]
    rw [hmul_eq]
    exact nnMeasurable_mul (nnMeasurable_const_md _ _)
      (nnMeasurable_mul (hdiff_m_all j) (nnMeasurable_nnIndicator (lebesgue1D_Icc_mem_md a b)))
  have hfatou := TINT_THM_00030_fatou TINT_DEF_00022_lebesgueMeasure1D gk hgk_m
  -- Cota `∫_{[a, b]} g_j dλ₁ ≤ f(b) - f(a)` para todo `j`
  have hgk_int : ∀ j : ℕ, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gk j) ≤
      ofReal (f b - f a) := fun j => by
    let K : ℝ := ((k₀ + j + 1 : ℕ) : ℝ)
    have hKp : 0 < K := by dsimp only [K]; positivity
    have hinv_lt : 1 / K < b - a := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (show ((k₀ + 1 : ℕ) : ℝ) ≤ K by dsimp only [K]; exact_mod_cast (show k₀ + 1 ≤ k₀ + j + 1 by omega))) hinv_k0
    let shift : ℝ → TINT_DEF_00015_NNExtReal := fun x => ofReal (fExt x - f a)
    have hfa_le : ∀ x, f a ≤ fExt x := fun x => by
      dsimp only [fExt]; split_ifs with h1 h2
      · exact le_rfl
      · exact hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)
      · exact hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_not_ge h1, le_of_not_ge h2⟩ (le_of_not_ge h1)
    have hshift_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D shift := fun c => by
      have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite c < (shift x).toExtReal } =
          if c < 0 then Set.univ else { x : ℝ | c + f a < fExt x } := by
        ext x; split_ifs with hc
        · simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, shift,
            ofReal_of_nonneg_md (sub_nonneg.mpr (hfa_le x))]
          change c < fExt x - f a; linarith [sub_nonneg.mpr (hfa_le x)]
        · simp only [Set.mem_setOf_eq, shift,
            ofReal_of_nonneg_md (sub_nonneg.mpr (hfa_le x))]
          change c < fExt x - f a ↔ c + f a < fExt x; constructor <;> intro h <;> linarith
      rw [heq]; split_ifs; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem; exact hfExt_meas (c + f a)
    have htr := translate1D_nnIntegral (1 / K) (nnMeasurable_mul hshift_m (nnMeasurable_nnIndicator (lebesgue1D_Icc_mem_md (a + 1 / K) (b + 1 / K))))
    have htr_eq : (fun x => shift (x + 1 / K) * TINT_DEF_00024_nnIndicator (Set.Icc (a + 1 / K) (b + 1 / K)) (x + 1 / K)) =
        fun x => shift (x + 1 / K) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x := funext fun x => by
      have hiff : x + 1 / K ∈ Set.Icc (a + 1 / K) (b + 1 / K) ↔ x ∈ Set.Icc a b := by
        simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hx : x ∈ Set.Icc a b
      · have hx' : x + 1 / K ∈ Set.Icc (a + 1 / K) (b + 1 / K) := hiff.mpr hx
        simp only [TINT_DEF_00024_nnIndicator, if_pos hx, if_pos hx']
      · have hx' : x + 1 / K ∉ Set.Icc (a + 1 / K) (b + 1 / K) := fun h => hx (hiff.mp h)
        simp only [TINT_DEF_00024_nnIndicator, if_neg hx, if_neg hx']
    rw [htr_eq] at htr
    have hfa_le : ∀ x, f a ≤ fExt x := fun x => by
      dsimp only [fExt]; split_ifs with h1 h2
      · exact le_rfl
      · exact hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)
      · exact hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_not_ge h1, le_of_not_ge h2⟩ (le_of_not_ge h1)
    have hsplit_1 : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => shift (x + 1 / K)) =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => ofReal (fExt (x + 1 / K) - fExt x)) +
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) shift := by
      unfold TINT_DEF_00026_nnIntegralOn
      rw [← (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D
        (nnMeasurable_mul (hdiff_m_all j) (nnMeasurable_nnIndicator (lebesgue1D_Icc_mem_md a b)))
        (nnMeasurable_mul hshift_m (nnMeasurable_nnIndicator (lebesgue1D_Icc_mem_md a b)))).1]
      congr 1; funext x; by_cases hx : x ∈ Set.Icc a b
      · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, shift,
          ofReal_of_nonneg_md (sub_nonneg.mpr (hfa_le (x + 1 / K))),
          ofReal_of_nonneg_md (sub_nonneg.mpr (hfa_le x))]
        rw [show fExt (x + 1 / ((k₀ + j + 1 : ℕ) : ℝ)) - fExt x = fExt (x + 1 / K) - fExt x from rfl,
          ofReal_of_nonneg_md (sub_nonneg.mpr (hfExt_mono (by linarith [div_pos one_pos hKp] : x ≤ x + 1 / K)))]
        change TINT_DEF_00015_NNExtReal.finite (fExt (x + 1 / K) - f a) _ =
          TINT_DEF_00015_NNExtReal.finite ((fExt (x + 1 / K) - fExt x) + (fExt x - f a)) _
        congr 1; ring
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, add_zero]
    have hsplit_2 : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (a + 1 / K) (b + 1 / K)) shift ≤
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) shift + ofReal ((f b - f a) / K) := by
      have hsub : ∀ x, shift x * TINT_DEF_00024_nnIndicator (Set.Icc (a + 1 / K) (b + 1 / K)) x ≤
          shift x * TINT_DEF_00024_nnIndicator (Set.Icc a b) x +
          ofReal (f b - f a) * TINT_DEF_00024_nnIndicator (Set.Icc b (b + 1 / K)) x := fun x => by
        by_cases hx : x ∈ Set.Icc (a + 1 / K) (b + 1 / K)
        · by_cases hxb : x ≤ b
          · have h1 : x ∈ Set.Icc a b := ⟨by linarith [hx.1, div_pos one_pos hKp], hxb⟩
            simp only [TINT_DEF_00024_nnIndicator, if_pos hx, if_pos h1, mul_one]
            exact le_trans (le_of_eq (add_zero _).symm) (add_le_add' le_rfl (TINT_DEF_00015_NNExtReal.zero_le _))
          · have h2 : x ∈ Set.Icc b (b + 1 / K) := ⟨le_of_not_ge hxb, hx.2⟩
            simp only [TINT_DEF_00024_nnIndicator, if_pos hx, if_pos h2, mul_one]
            refine le_trans ?_ (le_trans (le_of_eq (zero_add _).symm) (add_le_add' (TINT_DEF_00015_NNExtReal.zero_le _) le_rfl))
            dsimp only [shift]
            exact ofReal_mono_md (sub_nonneg.mpr (hfa_le x)) (by
              have hfx_le : fExt x ≤ f b := by dsimp only [fExt]; split_ifs with h1 h2'; exact hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab); exact le_rfl; exact hf ⟨le_of_not_ge h1, le_of_not_ge h2'⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_not_ge h2')
              linarith)
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; exact TINT_DEF_00015_NNExtReal.zero_le _
      have h1 := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 hsub
      rw [(TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D
        (nnMeasurable_mul hshift_m (nnMeasurable_nnIndicator (lebesgue1D_Icc_mem_md a b)))
        (nnMeasurable_mul (nnMeasurable_const_md _ _) (nnMeasurable_nnIndicator (lebesgue1D_Icc_mem_md b (b + 1 / K))))).1] at h1
      have hc_vol : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc b (b + 1 / K)) (fun _ => ofReal (f b - f a)) =
          ofReal ((f b - f a) / K) := by
        rw [nnIntegralOn_const_md TINT_DEF_00022_lebesgueMeasure1D (lebesgue1D_Icc_mem_md b (b + 1 / K))
          (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))),
          lebesgue1D_Icc_vol (by linarith [div_pos one_pos hKp]),
          ofReal_mul_md (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))) (by linarith [div_pos one_pos hKp])]
        exact congrArg ofReal (by ring)
      unfold TINT_DEF_00026_nnIntegralOn at hc_vol ⊢
      rwa [hc_vol] at h1
    have hshift_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) shift < posInf := by
      have hle : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) shift ≤
          ofReal (f b - f a) * TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) := by
        rw [← nnIntegralOn_const_md TINT_DEF_00022_lebesgueMeasure1D (lebesgue1D_Icc_mem_md a b)
          (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)))]
        exact (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun x => by
          by_cases hx : x ∈ Set.Icc a b
          · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, shift, hfExt_eq x hx]
            exact ofReal_mono_md (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ hx hx.1))
              (by linarith [hf hx ⟨le_of_lt hab, le_rfl⟩ hx.2])
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, le_rfl]
      refine lt_of_le_of_lt hle ?_
      rw [lebesgue1D_Icc_vol (le_of_lt hab), ofReal_mul_md (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))) (by linarith),
          ofReal_of_nonneg_md (mul_nonneg (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))) (by linarith))]
      trivial
    have hdiff_le : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
        (fun x => ofReal (fExt (x + 1 / K) - fExt x)) ≤ ofReal ((f b - f a) / K) := by
      have hcomb : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => ofReal (fExt (x + 1 / K) - fExt x)) +
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) shift ≤
          ofReal ((f b - f a) / K) + TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) shift := by
        rw [← hsplit_1, show TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => shift (x + 1 / K)) =
            TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (a + 1 / K) (b + 1 / K)) shift from htr]
        exact le_trans hsplit_2 (le_of_eq (add_comm _ _))
      obtain ⟨rs, hrs0, hrseq⟩ := (lt_posInf_iff_exists_finite _).mp hshift_fin
      rw [hrseq] at hcomb
      cases hval : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => ofReal (fExt (x + 1 / K) - fExt x)) with
      | posInf =>
        rw [hval, ofReal_of_nonneg_md (div_nonneg (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))) (le_of_lt hKp))] at hcomb
        exact False.elim hcomb
      | finite rd hrd =>
        rw [hval, ofReal_of_nonneg_md (div_nonneg (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))) (le_of_lt hKp))] at hcomb
        rw [ofReal_of_nonneg_md (div_nonneg (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))) (le_of_lt hKp))]
        show rd ≤ (f b - f a) / K
        linarith [show rd + rs ≤ (f b - f a) / K + rs from hcomb]
    have hgk_eq : gk j = fun x => ofReal K * (ofReal (fExt (x + 1 / K) - fExt x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) :=
      funext fun x => by
        dsimp only [gk]; rw [← TINT_DEF_00015_NNExtReal.mul_assoc',
          ofReal_mul_md (le_of_lt hKp) (sub_nonneg.mpr (hfExt_mono (by linarith [div_pos one_pos hKp] : x ≤ x + 1 / K)))]
    rw [hgk_eq, (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
      (fun x => ofReal (fExt (x + 1 / K) - fExt x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x)
      (fun _ => 0)).2.2.1 K (le_of_lt hKp)]
    refine le_trans (mul_le_mul' le_rfl hdiff_le) ?_
    rw [ofReal_mul_md (le_of_lt hKp) (div_nonneg (sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))) (le_of_lt hKp))]
    exact le_of_eq (congrArg ofReal (by field_simp [ne_of_gt hKp]))
  -- Coincidencia `λ₁`-c.t.p. de `fp` con `liminf gk` (excluyendo también `{a, b}`)
  let N' : Set ℝ := N ∪ {a, b}
  have hN'_null : N' ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧ TINT_DEF_00022_lebesgueMeasure1D N' = 0 := by
    have hab_n := lebesgue1D_countable_zero (Set.to_countable ({a, b} : Set ℝ))
    refine ⟨TINT_DEF_00022_lebesgueSigma1D.union_mem hN_null.1 hab_n.1, le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)⟩
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (N ∪ {a, b})) ≤ 0
    rw [Set.image_union]
    refine le_trans ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _) ?_
    change TINT_DEF_00022_lebesgueMeasure1D N + TINT_DEF_00022_lebesgueMeasure1D {a, b} ≤ 0
    rw [hN_null.2, hab_n.2, add_zero]
  have hfp_ae_liminf : ∀ x, x ∉ N' → ofReal (fp x) = nnLimInf (fun j => gk j x) := fun x hxN' => by
    have hxN : x ∉ N := fun h => hxN' (Or.inl h)
    have hxb_ne : x ≠ b := fun h => hxN' (Or.inr (Or.inr h))
    by_cases hxI : x ∈ Set.Icc a b
    · have hx_in : x ∈ Set.Icc a b \ N := ⟨hxI, hxN⟩
      obtain ⟨L, hL⟩ := not_not.mp (fun h => hxN ⟨hxI, h⟩)
      have hfp_val : fp x = L := by dsimp only [fp]; rw [if_pos hx_in, hL.deriv]
      rw [hfp_val]
      have hL_nn : 0 ≤ L := by rw [← hfp_val]; exact hfp_nn x hx_in
      -- `g_j(x) → L` en `ℝ` cuando `j → ∞`
      have hlim : Filter.Tendsto (fun j : ℕ => ((k₀ + j + 1 : ℕ) : ℝ) * (fExt (x + 1 / ((k₀ + j + 1 : ℕ) : ℝ)) - fExt x))
          Filter.atTop (nhds L) := by
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hL
        have hinv : Filter.Tendsto (fun j : ℕ => 1 / ((k₀ + j + 1 : ℕ) : ℝ)) Filter.atTop (nhdsWithin 0 ({0}ᶜ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Filter.Eventually.of_forall fun j => by
              change 1 / ((k₀ + j + 1 : ℕ) : ℝ) ≠ 0
              exact ne_of_gt (div_pos one_pos (by exact_mod_cast Nat.succ_pos (k₀ + j))))
          have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          refine (h1.comp (Filter.tendsto_add_atTop_nat k₀)).congr fun j => ?_
          dsimp only [Function.comp_apply]
          congr 1; push_cast; ring
        have hc := hslope.comp hinv
        have hsmall : ∀ᶠ j : ℕ in Filter.atTop, x + 1 / ((k₀ + j + 1 : ℕ) : ℝ) ≤ b := by
          obtain ⟨J, hJ⟩ := exists_nat_gt (1 / (b - x))
          filter_upwards [Filter.eventually_ge_atTop J] with j hj
          have h1 : 1 / ((k₀ + j + 1 : ℕ) : ℝ) < b - x := by
            rw [div_lt_iff₀ (by positivity)]
            have hle : ((J : ℝ)) < ((k₀ + j + 1 : ℕ) : ℝ) := by exact_mod_cast (show J < k₀ + j + 1 by omega)
            have := (div_lt_iff₀ (by linarith [lt_of_le_of_ne hxI.2 hxb_ne] : 0 < b - x)).mp (lt_trans hJ hle); linarith
          linarith
        refine hc.congr' (by
          filter_upwards [hsmall] with j hjs
          dsimp only [Function.comp_apply, smul_eq_mul]
          rw [hfExt_eq x hxI, hfExt_eq (x + 1 / ((k₀ + j + 1 : ℕ) : ℝ)) ⟨by linarith [hxI.1, show 0 < 1 / ((k₀ + j + 1 : ℕ) : ℝ) by positivity], hjs⟩, one_div, inv_inv])
      -- Concluir `ofReal L = nnLimInf (fun j => gk j x)`
      refine le_antisymm ?_ ?_
      · by_contra hlt; push Not at hlt
        obtain ⟨s, hs0, hseq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt (by rw [ofReal_of_nonneg_md hL_nn]; trivial))
        rw [hseq, ofReal_of_nonneg_md hL_nn] at hlt
        have hs_lt_L : s < L := hlt
        obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hlim ((L - s) / 2) (by linarith))
        have hge_J : ofReal (L - (L - s) / 2) ≤ TINT_PRO_00023_nnInf (Set.range fun j => gk (J + j) x) :=
          le_nnInf (by
            rintro _ ⟨j, rfl⟩
            have hd := hJ (J + j) (Nat.le_add_right J j); rw [Real.dist_eq] at hd
            dsimp only [gk]; simp only [TINT_DEF_00024_nnIndicator, if_pos hxI, mul_one]
            exact ofReal_mono_md (by linarith) (by linarith [(abs_lt.mp hd).1]))
        have hle_sup := le_trans hge_J (le_nnSup (A := Set.range fun k => TINT_PRO_00023_nnInf (Set.range fun j => gk (k + j) x)) ⟨J, rfl⟩)
        change ofReal (L - (L - s) / 2) ≤ nnLimInf (fun j => gk j x) at hle_sup
        rw [hseq, ofReal_of_nonneg_md (by linarith)] at hle_sup
        linarith [show L - (L - s) / 2 ≤ s from hle_sup]
      · refine nnSup_le (by
          rintro _ ⟨k, rfl⟩
          by_contra hlt; push Not at hlt
          cases hv : TINT_PRO_00023_nnInf (Set.range fun j => gk (k + j) x) with
          | posInf =>
            obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hlim 1 zero_lt_one)
            have hd := hJ (k + J) (Nat.le_add_left J k); rw [Real.dist_eq] at hd
            have hle := nnInf_le (A := Set.range fun j => gk (k + j) x) ⟨J, rfl⟩
            have hnnJ : 0 ≤ ((k₀ + (k + J) + 1 : ℕ) : ℝ) * (fExt (x + 1 / ((k₀ + (k + J) + 1 : ℕ) : ℝ)) - fExt x) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr (hfExt_mono (le_add_of_nonneg_right (div_nonneg zero_le_one (by positivity)))))
            rw [hv] at hle
            dsimp only [gk] at hle; simp only [TINT_DEF_00024_nnIndicator, if_pos hxI, mul_one] at hle
            rw [ofReal_of_nonneg_md hnnJ] at hle
            exact False.elim hle
          | finite s hs =>
            rw [hv, ofReal_of_nonneg_md hL_nn] at hlt
            have hL_lt_s : L < s := hlt
            obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hlim ((s - L) / 2) (by linarith))
            have hd := hJ (k + J) (Nat.le_add_left J k); rw [Real.dist_eq] at hd
            have hle := nnInf_le (A := Set.range fun j => gk (k + j) x) ⟨J, rfl⟩
            have hnnJ : 0 ≤ ((k₀ + (k + J) + 1 : ℕ) : ℝ) * (fExt (x + 1 / ((k₀ + (k + J) + 1 : ℕ) : ℝ)) - fExt x) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr (hfExt_mono (le_add_of_nonneg_right (div_nonneg zero_le_one (by positivity)))))
            rw [hv] at hle
            dsimp only [gk] at hle; simp only [TINT_DEF_00024_nnIndicator, if_pos hxI, mul_one] at hle
            rw [ofReal_of_nonneg_md hnnJ] at hle
            linarith [(abs_lt.mp hd).2, show s ≤ ((k₀ + (k + J) + 1 : ℕ) : ℝ) * (fExt (x + 1 / ((k₀ + (k + J) + 1 : ℕ) : ℝ)) - fExt x) from hle])
    · have hfp0 : fp x = 0 := by dsimp only [fp]; rw [if_neg (fun h => hxI h.1)]
      have hgk0 : ∀ j, gk j x = 0 := fun j => by dsimp only [gk]; simp only [TINT_DEF_00024_nnIndicator, if_neg hxI, mul_zero]
      rw [hfp0, ofReal_zero_md]
      refine le_antisymm (TINT_DEF_00015_NNExtReal.zero_le _) (nnSup_le (by
        rintro _ ⟨k, rfl⟩
        exact le_trans (nnInf_le (A := Set.range fun j => gk (k + j) x) ⟨0, rfl⟩) (le_of_eq (hgk0 (k + 0)))))
  have hfp_nn_all : ∀ x, 0 ≤ fp x := fun x => by
    dsimp only [fp]; split_ifs with h
    · have h' := hfp_nn x h; dsimp only [fp] at h'; rwa [if_pos h] at h'
    · exact le_rfl
  -- Completitud: `fp` es Lebesgue-medible porque coincide `λ₁`-c.t.p. con `nnLimInf (fun j => gk j ·)`
  have hfp_meas : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D fp := fun c => by
    let A := { x | c < fp x }
    let B := { x | TINT_DEF_00015_ExtReal.finite c < (nnLimInf (fun j => gk j x)).toExtReal }
    have hdiff_sub : (A \ B) ∪ (B \ A) ⊆ N' := by
      rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · by_contra hxN
        have heq := hfp_ae_liminf x hxN
        exact h2 (by change TINT_DEF_00015_ExtReal.finite c < _; rw [← heq, ofReal_of_nonneg_md (hfp_nn_all x)]; exact h1)
      · by_contra hxN
        have heq := hfp_ae_liminf x hxN
        change TINT_DEF_00015_ExtReal.finite c < _ at h1
        rw [← heq, ofReal_of_nonneg_md (hfp_nn_all x)] at h1
        exact h2 h1
    have hlim_m : B ∈ TINT_DEF_00022_lebesgueSigma1D.sets := hfatou.1 c
    have heq_set : A = (B \ (B \ A)) ∪ (A \ B) := by
      ext x; constructor
      · intro hx; by_cases hxB : x ∈ B
        · exact Or.inl ⟨hxB, fun h => h.2 hx⟩
        · exact Or.inr ⟨hx, hxB⟩
      · rintro (⟨hxB, hnot⟩ | ⟨hxA, _⟩)
        · by_contra hxA; exact hnot ⟨hxB, hxA⟩
        · exact hxA
    have hA_null := lebesgue1D_null_of_outer_zero (le_antisymm
      (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono (Set.subset_union_right.trans hdiff_sub))) (le_of_eq hN'_null.2))
      (TINT_DEF_00015_NNExtReal.zero_le _))
    have hB_null := lebesgue1D_null_of_outer_zero (le_antisymm
      (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono (Set.subset_union_left.trans hdiff_sub))) (le_of_eq hN'_null.2))
      (TINT_DEF_00015_NNExtReal.zero_le _))
    change A ∈ TINT_DEF_00022_lebesgueSigma1D.sets
    rw [heq_set]
    exact TINT_DEF_00022_lebesgueSigma1D.union_mem (TINT_DEF_00022_lebesgueSigma1D.sdiff_mem hlim_m hA_null.1) hB_null.1
  have hint_le : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => ofReal (fp x)) ≤
      ofReal (f b - f a) := by
    have heq_I : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (fun x => ofReal (fp x)) =
        TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => nnLimInf (fun j => gk j x)) := by
      refine (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 ?_
      refine ⟨N', hN'_null.1, hN'_null.2, fun x hxN' => ?_⟩
      by_cases hxI : x ∈ Set.Icc a b
      · simp only [TINT_DEF_00024_nnIndicator, if_pos hxI, mul_one]; exact hfp_ae_liminf x hxN'
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hxI, mul_zero]
        have h0 := hfp_ae_liminf x hxN'
        have hfp0 : fp x = 0 := by dsimp only [fp]; rw [if_neg (fun h => hxI h.1)]
        rw [hfp0, ofReal_zero_md] at h0; exact h0
    rw [heq_I]
    refine le_trans hfatou.2 ?_
    refine nnSup_le (by
      rintro _ ⟨k, rfl⟩
      exact le_trans (nnInf_le (A := Set.range fun j => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gk (k + j))) ⟨0, rfl⟩)
        (hgk_int (k + 0)))
  exact ⟨hN_null.1, hN_null.2, fun x hx => hfp_nn x hx, hfp_meas, hint_le⟩

/-! ### `TINT-COR-00019` — Teorema de Fubini (1915) sobre series de funciones monótonas -/

/-- `TINT-COR-00019`: Si `(f_k)` son no decrecientes en `[a, b]` (`a < b`) y `S(x) = ∑' k, f_k(x)`
converge puntualmente en todo `[a, b]`, entonces `S` es no decreciente y `S'(x) = ∑' k, f_k'(x)`
para `λ₁`-c.t.p. `x ∈ [a, b]`. -/
theorem TINT_COR_00019_fubini_1915_monotone_series {a b : ℝ} (hab : a < b)
    (f : ℕ → ℝ → ℝ)
    (hf_mono : ∀ k, MonotoneOn (f k) (Set.Icc a b))
    (hf_sum : ∀ x ∈ Set.Icc a b, Summable (fun k => f k x)) :
    let S : ℝ → ℝ := fun x => ∑' k, f k x
    MonotoneOn S (Set.Icc a b) ∧
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b →
        Summable (fun k => deriv (f k) x) ∧ HasDerivAt S (∑' k, deriv (f k) x) x) := by
  intro S
  have hS_mono : MonotoneOn S (Set.Icc a b) := fun x hx y hy hxy =>
    (hf_sum x hx).tsum_le_tsum (fun k => hf_mono k hx hy hxy) (hf_sum y hy)
  refine ⟨hS_mono, ?_⟩
  -- Desplazar `g_k(x) := f_k(x) - f_k(a) ≥ 0`
  let g : ℕ → ℝ → ℝ := fun k x => f k x - f k a
  have hg_mono : ∀ k, MonotoneOn (g k) (Set.Icc a b) := fun k x hx y hy hxy => by
    dsimp only [g]; linarith [hf_mono k hx hy hxy]
  have hg_nn : ∀ k x, x ∈ Set.Icc a b → 0 ≤ g k x := fun k x hx => by
    dsimp only [g]; linarith [hf_mono k ⟨le_rfl, le_of_lt hab⟩ hx hx.1]
  have hg_sum : ∀ x ∈ Set.Icc a b, Summable (fun k => g k x) := fun x hx =>
    (hf_sum x hx).sub (hf_sum a ⟨le_rfl, le_of_lt hab⟩)
  let R : ℕ → ℝ → ℝ := fun N x => ∑' k, g (N + k) x
  have hR_mono : ∀ N, MonotoneOn (R N) (Set.Icc a b) := fun N x hx y hy hxy =>
    ((hg_sum x hx).comp_injective (add_right_injective N)).tsum_le_tsum
      (fun k => hg_mono (N + k) hx hy hxy)
      ((hg_sum y hy).comp_injective (add_right_injective N))
  have hR_eq : ∀ N x, x ∈ Set.Icc a b → R N x = (S x - S a) - ∑ k ∈ Finset.range N, g k x := fun N x hx => by
    have hsplit := (hg_sum x hx).sum_add_tsum_nat_add N
    have hS_sub : ∑' k, g k x = S x - S a :=
      (hf_sum x hx).tsum_sub (hf_sum a ⟨le_rfl, le_of_lt hab⟩)
    have hadd : (∑ k ∈ Finset.range N, g k x) + R N x = S x - S a := by
      have : R N x = ∑' k, g (k + N) x := by dsimp only [R]; congr 1; funext k; rw [add_comm]
      rw [this, hsplit, hS_sub]
    linarith
  -- Elegir deterministamente `N_j` con `R (N_j) b < 2^{-(j+1)}`
  have hR_tendsto : Filter.Tendsto (fun N => R N b) Filter.atTop (nhds 0) := by
    have hs := (hg_sum b ⟨le_of_lt hab, le_rfl⟩).hasSum
    have hpart : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, g k b) Filter.atTop (nhds (S b - S a)) := by
      have h1 := hs.tendsto_sum_nat
      have heq : ∑' k, g k b = S b - S a := (hf_sum b ⟨le_of_lt hab, le_rfl⟩).tsum_sub (hf_sum a ⟨le_rfl, le_of_lt hab⟩)
      rwa [heq] at h1
    have := (tendsto_const_nhds (x := S b - S a)).sub hpart
    rw [sub_self] at this
    exact this.congr fun N => (hR_eq N b ⟨le_of_lt hab, le_rfl⟩).symm
  have hex_Nj : ∀ (j m : ℕ), ∃ N : ℕ, m ≤ N ∧ R N b < (1 / 2 : ℝ) ^ (j + 1) := fun j m => by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hR_tendsto ((1 / 2 : ℝ) ^ (j + 1)) (by positivity))
    refine ⟨max N m, le_max_right _ _, ?_⟩
    have h := hN (max N m) (le_max_left _ _); rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  let Nj : ℕ → ℕ := Nat.rec (Nat.find (hex_Nj 0 0)) fun j prev => Nat.find (hex_Nj (j + 1) (prev + 1))
  have hNj_bd : ∀ j : ℕ, R (Nj j) b < (1 / 2 : ℝ) ^ (j + 1) := fun j => by
    cases j with
    | zero => exact (Nat.find_spec (hex_Nj 0 0)).2
    | succ j => exact (Nat.find_spec (hex_Nj (j + 1) (Nj j + 1))).2
  have hNj_strict : StrictMono Nj := strictMono_nat_of_lt_succ fun j =>
    Nat.lt_of_succ_le (Nat.find_spec (hex_Nj (j + 1) (Nj j + 1))).1
  -- Conjuntos nulos de `S`, `f_k` y `R (Nj j)`
  have hS_diff := TINT_THM_00053_lebesgue_monotone_diff hab hS_mono
  have hf_diff := fun k => TINT_THM_00053_lebesgue_monotone_diff hab (hf_mono k)
  have hR_diff := fun j => TINT_THM_00053_lebesgue_monotone_diff hab (hR_mono (Nj j))
  open Classical in
  let Rp : ℕ → ℝ → ℝ := fun j x =>
    if x ∈ Set.Icc a b \ { y | y ∈ Set.Icc a b ∧ ¬ ∃ L : ℝ, HasDerivAt (R (Nj j)) L y }
    then deriv (R (Nj j)) x else 0
  have hRp_nn : ∀ j x, 0 ≤ Rp j x := fun j x => by
    dsimp only [Rp]; split_ifs with h
    · have h' := (hR_diff j).2.2.1 x h; dsimp only at h'; rwa [if_pos h] at h'
    · exact le_rfl
  have hser := TINT_COR_00007_beppo_levi_series TINT_DEF_00022_lebesgueMeasure1D
    (fun j x => ofReal (Rp j x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x)
    (fun j => nnMeasurable_mul (fun c => by
      by_cases hc : c < 0
      · have : { x | TINT_DEF_00015_ExtReal.finite c < (ofReal (Rp j x)).toExtReal } = Set.univ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, ofReal_of_nonneg_md (hRp_nn j x)]
          change c < Rp j x; linarith [hRp_nn j x]
        rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
      · have : { x | TINT_DEF_00015_ExtReal.finite c < (ofReal (Rp j x)).toExtReal } = { x | c < Rp j x } := by
          ext x; simp only [Set.mem_setOf_eq, ofReal_of_nonneg_md (hRp_nn j x)]; rfl
        rw [this]
        have hm := (hR_diff j).2.2.2.1 c
        convert hm using 1; ext x; dsimp only [Rp]; rfl) (nnMeasurable_nnIndicator (lebesgue1D_Icc_mem_md a b)))
  have hser_fin : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_DEF_00016_extSeries (fun j => ofReal (Rp j x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x)) < posInf := by
    rw [hser.2]
    refine lt_of_le_of_lt (nnSup_le (by
      rintro _ ⟨K, rfl⟩
      unfold TINT_DEF_00016_partialSum
      have hterm_le : ∀ j : ℕ,
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => ofReal (Rp j x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) ≤
          ofReal ((1 / 2 : ℝ) ^ (j + 1)) := fun j => by
        have hRa : R (Nj j) a = 0 := by dsimp only [R, g]; simp
        have hRb_nn : 0 ≤ R (Nj j) b := by
          have := hR_mono (Nj j) ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)
          linarith
        exact le_trans (hR_diff j).2.2.2.2 (by rw [hRa, sub_zero]; exact ofReal_mono_md hRb_nn (le_of_lt (hNj_bd j)))
      have hsum_le : ∑ j ∈ Finset.range (K + 1),
          TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun x => ofReal (Rp j x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) ≤
          ∑ j ∈ Finset.range (K + 1), ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
        induction (K + 1) with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact add_le_add' ih (hterm_le M)
      refine le_trans hsum_le ?_
      have hgeom : ∑ j ∈ Finset.range (K + 1), ofReal ((1 / 2 : ℝ) ^ (j + 1)) =
          ofReal (∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ (j + 1)) := by
        induction (K + 1) with
        | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, ofReal_zero_md]
        | succ M ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
              ofReal_of_nonneg_md (Finset.sum_nonneg fun _ _ => by positivity),
              ofReal_of_nonneg_md (by positivity),
              ofReal_of_nonneg_md (add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))]
          rfl
      rw [hgeom]
      refine ofReal_mono_md (Finset.sum_nonneg fun _ _ => by positivity) ?_
      have hval : ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ (K + 1) := by
        clear * -; induction K with
        | zero => norm_num
        | succ K ih => rw [Finset.sum_range_succ, ih]; ring
      rw [hval]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (K + 1)]))
      (show ofReal 1 < posInf by rw [ofReal_of_nonneg_md zero_le_one]; trivial)
  have hser_ae := (TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D hser.1).2 hser_fin
  obtain ⟨Eser, hEser_m, hEser_0, hEser_c⟩ := hser_ae
  let NS := { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt S L x }
  let Nf : ℕ → Set ℝ := fun k => { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt (f k) L x }
  let NR : ℕ → Set ℝ := fun j => { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt (R (Nj j)) L x }
  let E := {a, b} ∪ NS ∪ (⋃ k, Nf k) ∪ (⋃ j, NR j) ∪ Eser
  have hab_n := lebesgue1D_countable_zero (Set.to_countable ({a, b} : Set ℝ))
  have hEm : E ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    TINT_DEF_00022_lebesgueSigma1D.union_mem
      (TINT_DEF_00022_lebesgueSigma1D.union_mem
        (TINT_DEF_00022_lebesgueSigma1D.union_mem
          (TINT_DEF_00022_lebesgueSigma1D.union_mem hab_n.1 hS_diff.1)
          (TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ fun k => (hf_diff k).1))
        (TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ fun j => (hR_diff j).1)) hEser_m
  have hE0 : TINT_DEF_00022_lebesgueMeasure1D E = 0 := by
    have hU1 : TINT_DEF_00022_lebesgueMeasure1D (⋃ k, Nf k) = 0 :=
      le_antisymm (le_trans (TINT_PRO_00026_countable_subadditivity _ _ fun k => (hf_diff k).1)
        (nnSup_le (by
          rintro _ ⟨K, rfl⟩
          unfold TINT_DEF_00016_partialSum
          exact le_of_eq (Finset.sum_eq_zero fun k _ => (hf_diff k).2.1))))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    have hU2 : TINT_DEF_00022_lebesgueMeasure1D (⋃ j, NR j) = 0 :=
      le_antisymm (le_trans (TINT_PRO_00026_countable_subadditivity _ _ fun j => (hR_diff j).1)
        (nnSup_le (by
          rintro _ ⟨K, rfl⟩
          unfold TINT_DEF_00016_partialSum
          exact le_of_eq (Finset.sum_eq_zero fun j _ => (hR_diff j).2.1))))
        (TINT_DEF_00015_NNExtReal.zero_le _)
    refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' E) ≤ 0
    dsimp only [E]; repeat rw [Set.image_union]
    refine le_trans ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _) ?_
    refine le_trans (add_le_add' ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _) le_rfl) ?_
    refine le_trans (add_le_add' (add_le_add' ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _) le_rfl) le_rfl) ?_
    refine le_trans (add_le_add' (add_le_add' (add_le_add' ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _) le_rfl) le_rfl) le_rfl) ?_
    change TINT_DEF_00022_lebesgueMeasure1D {a, b} + TINT_DEF_00022_lebesgueMeasure1D NS +
      TINT_DEF_00022_lebesgueMeasure1D (⋃ k, Nf k) +
      TINT_DEF_00022_lebesgueMeasure1D (⋃ j, NR j) + TINT_DEF_00022_lebesgueMeasure1D Eser ≤ 0
    rw [hab_n.2, hS_diff.2.1, hU1, hU2, hEser_0]; simp only [add_zero, le_rfl]
  refine ⟨E, hEm, hE0, fun x hxE hxI => ?_⟩
  have hxO : x ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hxI.1 (fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h.symm)))))),
     lt_of_le_of_ne hxI.2 (fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))⟩
  have hS_d : HasDerivAt S (deriv S x) x := by
    obtain ⟨L, hL⟩ := not_not.mp (fun h => hxE (Or.inl (Or.inl (Or.inl (Or.inr ⟨hxI, h⟩)))))
    rwa [hL.deriv]
  have hf_d : ∀ k, HasDerivAt (f k) (deriv (f k) x) x := fun k => by
    obtain ⟨L, hL⟩ := not_not.mp (fun h => hxE (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hxI, h⟩)))))
    rwa [hL.deriv]
  have hR_d : ∀ j, HasDerivAt (R (Nj j)) (deriv (R (Nj j)) x) x := fun j => by
    obtain ⟨L, hL⟩ := not_not.mp (fun h => hxE (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hxI, h⟩))))
    rwa [hL.deriv]
  have hfd_nn : ∀ k, 0 ≤ deriv (f k) x := fun k => by
    have hmem : x ∈ Set.Icc a b \ Nf k := ⟨hxI, fun h => hxE (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩))))⟩
    have h := (hf_diff k).2.2.1 x hmem
    dsimp only at h
    rwa [if_pos hmem] at h
  have hRd_nn : ∀ j, 0 ≤ deriv (R (Nj j)) x := fun j => by
    have hmem : x ∈ Set.Icc a b \ NR j := ⟨hxI, fun h => hxE (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)))⟩
    have h := (hR_diff j).2.2.1 x hmem
    dsimp only at h
    rwa [if_pos hmem] at h
  have hpart_eq : ∀ j : ℕ, (∑ k ∈ Finset.range (Nj j), deriv (f k) x) + deriv (R (Nj j)) x = deriv S x := fun j => by
    have hd_sum : HasDerivAt (fun t => (S t - S a) - ∑ k ∈ Finset.range (Nj j), g k t)
        (deriv S x - ∑ k ∈ Finset.range (Nj j), deriv (f k) x) x := by
      have h1 : HasDerivAt (fun t => S t - S a) (deriv S x) x := hS_d.sub_const (S a)
      have h2 : HasDerivAt (fun t => ∑ k ∈ Finset.range (Nj j), g k t) (∑ k ∈ Finset.range (Nj j), deriv (f k) x) x :=
        HasDerivAt.fun_sum (u := Finset.range (Nj j)) (A := fun k t => f k t - f k a)
          (A' := fun k => deriv (f k) x) (fun k _ => (hf_d k).sub_const (f k a))
      exact h1.sub h2
    have hloc_eq : Filter.EventuallyEq (nhds x) (R (Nj j)) (fun t => (S t - S a) - ∑ k ∈ Finset.range (Nj j), g k t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxO] with t ht
      exact hR_eq (Nj j) t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    linarith [(hR_d j).unique (hd_sum.congr_of_eventuallyEq hloc_eq)]
  -- `∑' j, Rp j x < +∞` implica `Rp j x → 0`
  have hR_sum_fin : TINT_DEF_00016_extSeries (fun j => ofReal (Rp j x)) < posInf := by
    have h : TINT_DEF_00016_extSeries (fun j => ofReal (Rp j x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) < posInf :=
      hEser_c x (fun hx => hxE (Or.inr hx))
    have heq : (fun j => ofReal (Rp j x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) = fun j => ofReal (Rp j x) :=
      funext fun j => by simp only [TINT_DEF_00024_nnIndicator, if_pos hxI, mul_one]
    rwa [heq] at h
  obtain ⟨M, hM0, hMeq⟩ := (lt_posInf_iff_exists_finite _).mp hR_sum_fin
  have hRp_eq : ∀ j, Rp j x = deriv (R (Nj j)) x := fun j => by
    dsimp only [Rp]; rw [if_pos ⟨hxI, fun h => hxE (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)))⟩]
  have hsum_R : Summable (fun j => deriv (R (Nj j)) x) :=
    summable_of_sum_range_le (fun j => hRd_nn j) (c := M) fun K => by
      have hle := le_nnSup (A := Set.range fun m => TINT_DEF_00016_partialSum (fun j => ofReal (Rp j x)) m) ⟨K, rfl⟩
      change TINT_DEF_00016_partialSum (fun j => ofReal (Rp j x)) K ≤ TINT_DEF_00016_extSeries _ at hle
      rw [hMeq] at hle
      have hsum_r : TINT_DEF_00016_partialSum (fun j => ofReal (Rp j x)) K = ofReal (∑ j ∈ Finset.range (K + 1), deriv (R (Nj j)) x) := by
        unfold TINT_DEF_00016_partialSum; simp_rw [hRp_eq]
        clear hle
        suffices ∀ n : ℕ, ∑ j ∈ Finset.range n, ofReal (deriv (R (Nj j)) x) =
            ofReal (∑ j ∈ Finset.range n, deriv (R (Nj j)) x) from this (K + 1)
        intro n; induction n with
        | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, ofReal_zero_md]
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
              ofReal_of_nonneg_md (Finset.sum_nonneg fun j _ => hRd_nn j),
              ofReal_of_nonneg_md (hRd_nn n),
              ofReal_of_nonneg_md (add_nonneg (Finset.sum_nonneg fun j _ => hRd_nn j) (hRd_nn n))]
          rfl
      rw [hsum_r, ofReal_of_nonneg_md (Finset.sum_nonneg fun j _ => hRd_nn j)] at hle
      have : ∑ j ∈ Finset.range (K + 1), deriv (R (Nj j)) x ≤ M := hle
      linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K)) (fun j _ _ => hRd_nn j)]
  have hRd_zero : Filter.Tendsto (fun j => deriv (R (Nj j)) x) Filter.atTop (nhds 0) :=
    hsum_R.tendsto_atTop_zero
  have hsum_f : Summable (fun k => deriv (f k) x) :=
    summable_of_sum_range_le hfd_nn (c := deriv S x) fun N => by
      have hNle : N ≤ Nj N := hNj_strict.id_le N
      have hle1 : ∑ k ∈ Finset.range N, deriv (f k) x ≤ ∑ k ∈ Finset.range (Nj N), deriv (f k) x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNle) (fun k _ _ => hfd_nn k)
      linarith [hpart_eq N, hRd_nn N]
  have htsum_eq : ∑' k, deriv (f k) x = deriv S x := by
    have hsub_t : Filter.Tendsto (fun j => ∑ k ∈ Finset.range (Nj j), deriv (f k) x) Filter.atTop (nhds (deriv S x)) := by
      have h1 := (tendsto_const_nhds (x := deriv S x)).sub hRd_zero
      rw [sub_zero] at h1
      exact h1.congr fun j => by linarith [hpart_eq j]
    have hsub_t2 : Filter.Tendsto (fun j => ∑ k ∈ Finset.range (Nj j), deriv (f k) x) Filter.atTop (nhds (∑' k, deriv (f k) x)) :=
      hsum_f.hasSum.tendsto_sum_nat.comp hNj_strict.tendsto_atTop
    exact tendsto_nhds_unique hsub_t2 hsub_t
  exact ⟨hsum_f, by rwa [htsum_eq]⟩

/-! ### `TINT-CEX-00026` — Desigualdad estricta en el teorema de Lebesgue -/

/-- `TINT-CEX-00026`: Serie de saltos `f(x) = ∑' k, 2^{-(k+1)} 1_{[q_k, 1]}(x)` sobre una
enumeración inyectiva de `ℚ ∩ (0, 1]`: estrictamente creciente con `f(0) = 0`, `f(1) = 1`,
`f'(x) = 0` `λ₁`-c.t.p. en `[0, 1]` y `∫_{[0, 1]} f' dλ₁ = 0 < 1 = f(1) - f(0)`. -/
theorem TINT_CEX_00026_strict_lebesgue_ineq_jump_series :
    ∃ (f : ℝ → ℝ),
      StrictMonoOn f (Set.Icc 0 1) ∧
      f 0 = 0 ∧
      f 1 = 1 ∧
      TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => x ∈ Set.Icc 0 1 → HasDerivAt f 0 x) ∧
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
        (fun x => ofReal (if x ∈ Set.Icc 0 1 then deriv f x else 0)) = 0 ∧
      (0 : ℝ) < f 1 - f 0 := by
  let Q01 := { q : ℚ // 0 < q ∧ q ≤ 1 }
  haveI : Countable Q01 := Subtype.countable
  have hQne : (Set.univ : Set Q01).Nonempty := ⟨⟨1, by norm_num, le_rfl⟩, Set.mem_univ _⟩
  obtain ⟨q, hq_surj⟩ := (Set.countable_univ : (Set.univ : Set Q01).Countable).exists_eq_range hQne
  let fk : ℕ → ℝ → ℝ := fun k x =>
    if ((q k).1 : ℝ) ≤ x then (1 / 2 : ℝ) ^ (k + 1) else 0
  let f : ℝ → ℝ := fun x => ∑' k, fk k x
  have hfk_mono : ∀ k, MonotoneOn (fk k) (Set.Icc 0 1) := fun k x _ y _ hxy => by
    dsimp only [fk]; split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (le_trans h1 hxy)).elim
    · positivity
    · exact le_rfl
  have hfk_nn : ∀ k x, 0 ≤ fk k x := fun k x => by dsimp only [fk]; split_ifs <;> positivity
  have hfk_le : ∀ k x, fk k x ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k x => by
    dsimp only [fk]; split_ifs <;> [exact le_rfl; positivity]
  have hgeom_sum : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    exact (h.comp_injective Nat.succ_injective)
  have hfk_sum : ∀ x, Summable (fun k => fk k x) := fun x =>
    Summable.of_nonneg_of_le (fun k => hfk_nn k x) (fun k => hfk_le k x) hgeom_sum
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have h0 : ∀ k, fk k 0 = 0 := fun k => by
      dsimp only [fk]; rw [if_neg (not_le_of_gt (by exact_mod_cast (q k).2.1))]
    simp_rw [h0]; exact tsum_zero
  have hf1 : f 1 = 1 := by
    dsimp only [f]
    have h1 : ∀ k, fk k 1 = (1 / 2 : ℝ) ^ (k + 1) := fun k => by
      dsimp only [fk]; rw [if_pos (by exact_mod_cast (q k).2.2)]
    simp_rw [h1]
    have hgeom : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
      rw [← tsum_mul_left]; congr 1; funext k; ring
    rw [this, hgeom]; norm_num
  have hf_strict : StrictMonoOn f (Set.Icc 0 1) := fun x hx y hy hxy => by
    obtain ⟨r, hxr, hry⟩ := exists_rat_btwn hxy
    have hr_pos : 0 < r := by exact_mod_cast lt_of_le_of_lt hx.1 hxr
    have hr_le1 : r ≤ 1 := by exact_mod_cast le_trans (le_of_lt hry) hy.2
    obtain ⟨m, hm⟩ := hq_surj ▸ Set.mem_univ (⟨r, hr_pos, hr_le1⟩ : Q01)
    have hqm : ((q m).1 : ℝ) = (r : ℝ) := by
      have := congrArg Subtype.val hm; exact_mod_cast this
    have hlt_m : fk m x < fk m y := by
      dsimp only [fk]; rw [hqm, if_neg (not_le_of_gt hxr), if_pos (le_of_lt hry)]; positivity
    have hle_all : ∀ k, fk k x ≤ fk k y := fun k => hfk_mono k hx hy (le_of_lt hxy)
    have hsub : 0 < f y - f x :=
      calc (0 : ℝ) < fk m y - fk m x := by linarith
        _ ≤ ∑' k, (fk k y - fk k x) := ((hfk_sum y).sub (hfk_sum x)).le_tsum m (fun k _ => sub_nonneg.mpr (hle_all k))
        _ = f y - f x := (hfk_sum y).tsum_sub (hfk_sum x)
    linarith
  have hfub := TINT_COR_00019_fubini_1915_monotone_series zero_lt_one fk hfk_mono (fun x _ => hfk_sum x)
  -- Cada `fk k` tiene derivada `0` fuera de `{q k}`
  have hQ_null := lebesgue1D_countable_zero (Set.countable_range fun k => ((q k).1 : ℝ))
  obtain ⟨Ef, hEf_m, hEf_0, hEf_c⟩ := hfub.2
  have hae0 : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc 0 1 → HasDerivAt f 0 x) := by
    refine ⟨Ef ∪ Set.range (fun k => ((q k).1 : ℝ)),
      TINT_DEF_00022_lebesgueSigma1D.union_mem hEf_m hQ_null.1,
      le_antisymm (by
        change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (Ef ∪ Set.range (fun k => ((q k).1 : ℝ)))) ≤ 0
        rw [Set.image_union]
        refine le_trans ((TINT_PRO_00027_lebesgueOuter 1).union_le _ _) ?_
        change TINT_DEF_00022_lebesgueMeasure1D Ef + TINT_DEF_00022_lebesgueMeasure1D (Set.range (fun k => ((q k).1 : ℝ))) ≤ 0
        rw [hEf_0, hQ_null.2, add_zero]) (TINT_DEF_00015_NNExtReal.zero_le _),
      fun x hx hxI => ?_⟩
    have hxEf : x ∉ Ef := fun h => hx (Or.inl h)
    have hxQ : ∀ k, x ≠ ((q k).1 : ℝ) := fun k he => hx (Or.inr ⟨k, he.symm⟩)
    have hdk : ∀ k, deriv (fk k) x = 0 := fun k => by
      have hne := hxQ k
      have hd : HasDerivAt (fk k) 0 x := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
          dsimp only [fk]; rw [if_neg (not_le_of_gt ht)]
        · refine (hasDerivAt_const x ((1 / 2 : ℝ) ^ (k + 1))).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
          dsimp only [fk]; rw [if_pos (le_of_lt ht)]
      exact hd.deriv
    have h2 := (hEf_c x hxEf hxI).2
    simpa [hdk] using h2
  have hint0 : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
      (fun x => ofReal (if x ∈ Set.Icc 0 1 then deriv f x else 0)) = 0 := by
    have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => ofReal (if x ∈ Set.Icc 0 1 then deriv f x else 0) * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x = 0) := by
      obtain ⟨Z, hZm, hZ0, hZc⟩ := hae0
      refine ⟨Z, hZm, hZ0, fun x hx => ?_⟩
      by_cases hxI : x ∈ Set.Icc 0 1
      · simp only [TINT_DEF_00024_nnIndicator, if_pos hxI, mul_one, (hZc x hx hxI).deriv, ofReal_zero_md]
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hxI, mul_zero]
    unfold TINT_DEF_00026_nnIntegralOn
    rw [(TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2 hae]
    exact nnIntegral_zero_md TINT_DEF_00022_lebesgueMeasure1D
  exact ⟨f, hf_strict, hf0, hf1, hae0, hint0, by rw [hf0, hf1]; norm_num⟩

end TratadoIntegracion.Chapter9.MonotoneDifferentiation
