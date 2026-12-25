import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter11.SignedMeasuresHahn

/-!
# Capítulo 11, Sección 11.3 — Descomposición de Jordan, espacio de Banach `M(X, ℳ)` y medidas complejas

Certificación en nivel `lean-structural` de los tres resultados de §11.3 de
`TINT-C11 v1.0.0` (100 % libre de elección plena y de elección dependiente,
y sin importar módulos de los Capítulos 9 o 10):

- `TINT-DEF-00048` (`choice-use: none` en singularidad; variaciones canónicas vía `TINT-THM-00059`):
  Singularidad mutua `μ₁ ⊥ μ₂` y `ν₁ ⊥ ν₂`, variaciones `ν⁺, ν⁻, |ν|`, espacio `M(X, ℳ)` de
  medidas con signo finitas normalizadas fuera de `ℳ`, norma `‖·‖_TV` e integral con signo.
- `TINT-THM-00060` (`choice-use: AC_omega`): Descomposición de Jordan — independencia respecto
  de la descomposición de Hahn, `ν = ν⁺ - ν⁻`, `ν⁺ ⊥ ν⁻`, equivalencias de finitud y `σ`-finitud,
  minimalidad y unicidad, y caracterización intrínseca por particiones medibles finitas.
- `TINT-PRO-00054` (`choice-use: AC_omega`): Estructura de espacio normado y de Banach real sobre
  `(M(X, ℳ), ‖·‖_TV)`, linealidad y cota de la integral con signo, y medidas complejas con su
  variación total `|λ|`.
-/

namespace TratadoIntegracion.Chapter11.JordanBanachComplex

open Function Filter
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

/-! ### Lemas auxiliares sobre series y particiones medibles finitas -/

/-- Una partición medible finita `{E_0, ..., E_{m-1}}` de `E ∈ ℳ`. -/
def IsFiniteMeasPartition {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (E : Set X) (m : ℕ) (P : Fin m → Set X) : Prop :=
  (∀ i, P i ∈ M.sets) ∧ Pairwise (Disjoint on P) ∧ (⋃ i : Fin m, P i) = E

/-- Valor real de una medida con signo (0 en `+∞` o `-∞`). -/
noncomputable def extToReal {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (E : Set X) : ℝ :=
  match ν E with
  | .finite r => r
  | _ => 0

/-- Valor absoluto extendido en `[0, +∞]` de un elemento de `ℝ̄`. -/
noncomputable def extAbsVal : TINT_DEF_00015_ExtReal → TINT_DEF_00015_NNExtReal
  | .finite r => ofReal |r|
  | .posInf => posInf
  | .negInf => posInf

@[simp] lemma extAbsVal_finite (r : ℝ) : extAbsVal (.finite r) = ofReal |r| := rfl
@[simp] lemma extAbsVal_posInf : extAbsVal .posInf = posInf := rfl

noncomputable def toNN_of_nonneg (x : TINT_DEF_00015_ExtReal) : TINT_DEF_00015_NNExtReal :=
  match x with
  | .finite r => ofReal r
  | .posInf => posInf
  | .negInf => 0

lemma toNN_eq_finite {r : ℝ} (hr : 0 ≤ r) : toNN_of_nonneg (.finite r) = finite r hr := by
  simp [toNN_of_nonneg, ofReal_of_nonneg hr]

private lemma partialSum_finite_eq {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    TINT_DEF_00016_partialSum (fun n => finite (a n) (ha n)) N =
      finite (∑ n ∈ Finset.range (N + 1), a n) (Finset.sum_nonneg fun n _ => ha n) := by
  unfold TINT_DEF_00016_partialSum
  suffices h : ∀ k : ℕ, ∑ n ∈ Finset.range k, finite (a n) (ha n) =
      finite (∑ n ∈ Finset.range k, a n) (Finset.sum_nonneg fun n _ => ha n) from h (N + 1)
  intro k
  induction k with
  | zero => simp [zero_def]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (∑ n ∈ Finset.range (k + 1), a n) = (∑ n ∈ Finset.range k, a n) + a k :=
      Finset.sum_range_succ a k
    show finite ((∑ n ∈ Finset.range k, a n) + a k) _ = finite (∑ n ∈ Finset.range (k + 1), a n) _
    congr 1; exact h1.symm

private lemma extSeries_of_hasSum_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {s : ℝ}
    (hs : HasSum a s) :
    TINT_DEF_00016_extSeries (fun n => finite (a n) (ha n)) =
      finite s (hs.nonneg ha) := by
  have hsum_eq := partialSum_finite_eq ha
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_
    rintro _ ⟨N, rfl⟩
    rw [hsum_eq N]
    exact (hs.summable.sum_le_tsum (Finset.range (N + 1)) fun n _ => ha n).trans_eq hs.tsum_eq
  · have htend : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), a n) atTop (nhds s) :=
      hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rcases lt_or_eq_of_le (le_posInf (TINT_DEF_00016_extSeries (fun n => finite (a n) (ha n)))) with hlt | heq
    · obtain ⟨L, hL, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
      rw [hLeq]
      have hle_L : ∀ N, ∑ n ∈ Finset.range (N + 1), a n ≤ L := fun N => by
        have := TINT_DEF_00016_partialSum_le_extSeries (fun n => finite (a n) (ha n)) N
        rw [hsum_eq N, hLeq] at this; exact this
      show s ≤ L
      exact le_of_tendsto htend (Eventually.of_forall hle_L)
    · rw [heq]; exact le_posInf _

private lemma extSeries_eq_posInf_of_not_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hns : ¬ Summable a) :
    TINT_DEF_00016_extSeries (fun n => finite (a n) (ha n)) = posInf := by
  have htop' : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), a n) atTop atTop :=
    (not_summable_pos_tendsto_atTop ha hns).comp (tendsto_add_atTop_nat 1)
  have hsum_eq := partialSum_finite_eq ha
  rcases lt_or_eq_of_le (le_posInf (TINT_DEF_00016_extSeries (fun n => finite (a n) (ha n)))) with hlt | heq
  · exfalso
    obtain ⟨L, _, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp htop' (L + 1)).exists
    have hb := TINT_DEF_00016_partialSum_le_extSeries (fun n => finite (a n) (ha n)) N
    rw [hsum_eq N, hLeq] at hb
    have : ∑ n ∈ Finset.range (N + 1), a n ≤ L := hb
    linarith
  · exact heq

private lemma finset_sum_finite_eq {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, ofReal (a i)) = ofReal (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero_def]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
        ih fun j hj => ha j (Finset.mem_insert_of_mem hj)]
    have hi0 : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have hs0 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [ofReal_of_nonneg hi0, ofReal_of_nonneg hs0, ofReal_of_nonneg (by linarith)]
    rfl

private lemma nn_add_finite {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    finite a ha + finite b hb = finite (a + b) (by linarith) := rfl

lemma measure_ext {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ₁ μ₂ : TINT_DEF_00020_Measure M} (h : ∀ E, μ₁ E = μ₂ E) : μ₁ = μ₂ := by
  cases μ₁; cases μ₂; congr 1; exact funext h

/-- Construye la medida positiva `ν⁺` a partir de una descomposición de Hahn `(P, N)` explícita
(normalizada a `0` fuera de `ℳ` para independencia literal entre descomposiciones). -/
noncomputable def posVarMeasureOf {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (P N : Set X)
    (hPN : TINT_DEF_00047_IsHahnDecomp ν P N) : TINT_DEF_00020_Measure M where
  toFun E := by
    classical
    exact if E ∈ M.sets then toNN_of_nonneg (ν (E ∩ P)) else 0
  empty := by simp [M.empty_mem, toNN_of_nonneg, ν.empty]; rfl
  iUnion_disjoint f hf hd := by
    have hU_mem : (⋃ n, f n) ∈ M.sets := M.iUnion_mem f hf
    have hfp : ∀ n, f n ∩ P ∈ M.sets := fun n => M.inter_mem (hf n) hPN.1.1
    have hdp : Pairwise (Disjoint on fun n => f n ∩ P) := fun i j hij =>
      (hd hij).mono Set.inter_subset_left Set.inter_subset_left
    have hU : (⋃ n, f n) ∩ P = ⋃ n, f n ∩ P := Set.iUnion_inter P f
    have hnn : ∀ n, TINT_DEF_00015_ExtReal.finite 0 ≤ ν (f n ∩ P) := fun n =>
      hPN.1.2 _ (hfp n) Set.inter_subset_right
    simp only [if_pos hU_mem, if_pos (hf _)]
    rw [hU]
    rcases signed_eq_finite_or_posInf ν (M.iUnion_mem _ hfp) with ⟨r, hr⟩ | hinf
    · obtain ⟨rn, hrn, _, hsum⟩ := (ν.sigma_add (fun n => f n ∩ P) hfp hdp).1 r hr
      have hrn_nn : ∀ n, 0 ≤ rn n := fun n => by have := hnn n; rw [hrn n] at this; exact this
      have heq_f : (fun n => toNN_of_nonneg (ν (f n ∩ P))) = fun n => finite (rn n) (hrn_nn n) :=
        funext fun n => by rw [hrn n]; exact toNN_eq_finite (hrn_nn n)
      rw [heq_f, extSeries_of_hasSum_nonneg hrn_nn hsum, hr]
      exact toNN_eq_finite (hsum.nonneg hrn_nn)
    · rw [hinf]
      show posInf = _
      symm
      rcases (ν.sigma_add (fun n => f n ∩ P) hfp hdp).2 hinf with ⟨n₀, hn₀⟩ | ⟨rn, hrn, _, hns⟩
      · refine le_antisymm (le_posInf _) ?_
        have hterm := TINT_DEF_00016_term_le_extSeries (fun n => toNN_of_nonneg (ν (f n ∩ P))) n₀
        rwa [hn₀] at hterm
      · have hrn_nn : ∀ n, 0 ≤ rn n := fun n => by have := hnn n; rw [hrn n] at this; exact this
        have heq_f : (fun n => toNN_of_nonneg (ν (f n ∩ P))) = fun n => finite (rn n) (hrn_nn n) :=
          funext fun n => by rw [hrn n]; exact toNN_eq_finite (hrn_nn n)
        have hns' : ¬ Summable rn := fun hs => by
          apply hns
          have heq_m : (fun n => max (rn n) 0) = rn := funext fun n => max_eq_left (hrn_nn n)
          rw [heq_m]; exact hs
        rw [heq_f]
        exact extSeries_eq_posInf_of_not_summable hrn_nn hns'

/-- Construye la medida positiva finita `ν⁻` a partir de una descomposición de Hahn `(P, N)`
explícita (normalizada a `0` fuera de `ℳ`). -/
noncomputable def negVarMeasureOf {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (P N : Set X)
    (hPN : TINT_DEF_00047_IsHahnDecomp ν P N) : TINT_DEF_00020_Measure M where
  toFun E := by
    classical
    exact if E ∈ M.sets then toNN_of_nonneg (-ν (E ∩ N)) else 0
  empty := by
    have h0 : -(TINT_DEF_00015_ExtReal.finite 0) = .finite 0 := by
      change TINT_DEF_00015_ExtReal.finite (-0) = .finite 0; simp
    simp [M.empty_mem, ν.empty, h0, toNN_of_nonneg, zero_def]
  iUnion_disjoint f hf hd := by
    have hU_mem : (⋃ n, f n) ∈ M.sets := M.iUnion_mem f hf
    have hstab := TINT_PRO_00053_pos_neg_null_stability ν
    have hfn : ∀ n, f n ∩ N ∈ M.sets := fun n => M.inter_mem (hf n) hPN.2.1.1
    have hdn : Pairwise (Disjoint on fun n => f n ∩ N) := fun i j hij =>
      (hd hij).mono Set.inter_subset_left Set.inter_subset_left
    have hU : (⋃ n, f n) ∩ N = ⋃ n, f n ∩ N := Set.iUnion_inter N f
    simp only [if_pos hU_mem, if_pos (hf _)]
    rw [hU]
    have hU_neg : TINT_DEF_00047_IsNegativeSet ν (⋃ n, f n ∩ N) :=
      (hstab.1 (M.iUnion_mem _ hfn) (Set.iUnion_subset fun _ => Set.inter_subset_right)).2.1 hPN.2.1
    obtain ⟨r, hr_le, hr⟩ := hstab.2.2 hU_neg
    obtain ⟨rn, hrn, _, hsum⟩ := (ν.sigma_add (fun n => f n ∩ N) hfn hdn).1 r hr
    have hrn_np : ∀ n, rn n ≤ 0 := fun n => by
      have := hPN.2.1.2 _ (hfn n) Set.inter_subset_right; rw [hrn n] at this; exact this
    have hneg_nn : ∀ n, 0 ≤ -rn n := fun n => by linarith [hrn_np n]
    have heq_f : (fun n => toNN_of_nonneg (-ν (f n ∩ N))) = fun n => finite (-rn n) (hneg_nn n) :=
      funext fun n => by
        rw [hrn n]
        change toNN_of_nonneg (.finite (-rn n)) = finite (-rn n) (hneg_nn n)
        exact toNN_eq_finite (hneg_nn n)
    rw [heq_f, extSeries_of_hasSum_nonneg hneg_nn hsum.neg, hr]
    exact toNN_eq_finite (by linarith)

/-- Suma de dos medidas positivas sobre la misma `σ`-álgebra. -/
noncomputable def addMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ₁ μ₂ : TINT_DEF_00020_Measure M) : TINT_DEF_00020_Measure M where
  toFun E := μ₁ E + μ₂ E
  empty := by simp [μ₁.empty, μ₂.empty]
  iUnion_disjoint f hf hd := by
    rw [μ₁.iUnion_disjoint f hf hd, μ₂.iUnion_disjoint f hf hd, TINT_THM_00022_add]

/-! ### `TINT-DEF-00048` (§11.3.1): Singularidad mutua, variaciones `ν⁺, ν⁻, |ν|`, `M(X, ℳ)` e integral con signo -/

/-- `TINT-DEF-00048` (Parte 1a): Singularidad mutua `μ₁ ⊥ μ₂` entre medidas positivas. -/
def TINT_DEF_00048_MutuallySingular {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ₁ μ₂ : TINT_DEF_00020_Measure M) : Prop :=
  ∃ A B : Set X, A ∈ M.sets ∧ B ∈ M.sets ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
    μ₁ B = 0 ∧ μ₂ A = 0

/-- `TINT-DEF-00048` (Parte 2a): Variación positiva canónica `ν⁺`. -/
noncomputable def TINT_DEF_00048_posVarMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) : TINT_DEF_00020_Measure M :=
  let h := (TINT_THM_00059_hahn_decomposition ν).1
  posVarMeasureOf ν h.choose h.choose_spec.choose h.choose_spec.choose_spec

/-- `TINT-DEF-00048` (Parte 2b): Variación negativa canónica `ν⁻`. -/
noncomputable def TINT_DEF_00048_negVarMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) : TINT_DEF_00020_Measure M :=
  let h := (TINT_THM_00059_hahn_decomposition ν).1
  negVarMeasureOf ν h.choose h.choose_spec.choose h.choose_spec.choose_spec

/-- `TINT-DEF-00048` (Parte 2c): Variación total canónica `|ν| := ν⁺ + ν⁻`. -/
noncomputable def TINT_DEF_00048_totalVarMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) : TINT_DEF_00020_Measure M :=
  addMeasure (TINT_DEF_00048_posVarMeasure ν) (TINT_DEF_00048_negVarMeasure ν)

/-- `TINT-DEF-00048` (Parte 1b): Singularidad mutua entre dos medidas con signo (`|ν₁| ⊥ |ν₂|`). -/
def TINT_DEF_00048_MutuallySingularSigned {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν₁ ν₂ : TINT_DEF_00047_SignedMeasure M) : Prop :=
  TINT_DEF_00048_MutuallySingular (TINT_DEF_00048_totalVarMeasure ν₁) (TINT_DEF_00048_totalVarMeasure ν₂)

/-- `TINT-DEF-00048` (Parte 1c): Singularidad mutua entre una medida con signo y una positiva (`|ν| ⊥ μ`). -/
def TINT_DEF_00048_MutuallySingularSignedPos {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (μ : TINT_DEF_00020_Measure M) : Prop :=
  TINT_DEF_00048_MutuallySingular (TINT_DEF_00048_totalVarMeasure ν) μ

/-- `TINT-DEF-00048` (Parte 3a): Espacio `M(X, ℳ)` de medidas con signo finitas normalizadas
a `0` fuera de `ℳ`. -/
structure TINT_DEF_00048_FiniteSignedSpace {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) where
  toSigned : TINT_DEF_00047_SignedMeasure M
  isFinite : TINT_DEF_00047_IsFiniteSigned toSigned
  outside_zero : ∀ E, E ∉ M.sets → toSigned E = .finite 0

/-- Igualdad extensional en `M(X, ℳ)` a partir de igualdad sobre `ℳ`. -/
lemma finiteSigned_ext {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {ν₁ ν₂ : TINT_DEF_00048_FiniteSignedSpace M}
    (h : ∀ E ∈ M.sets, ν₁.toSigned E = ν₂.toSigned E) : ν₁ = ν₂ := by
  cases ν₁ with | mk s1 f1 o1 =>
  cases ν₂ with | mk s2 f2 o2 =>
  have hs : s1 = s2 := by
    cases s1; cases s2; congr 1; funext E
    by_cases hE : E ∈ M.sets
    · exact h E hE
    · have h1 := o1 E hE; have h2 := o2 E hE
      change _ = _ at h1 h2; exact h1.trans h2.symm
  subst hs; rfl

/-- `TINT-DEF-00048` (Parte 3b): Norma de variación total `‖ν‖_TV := |ν|(X)`. -/
noncomputable def TINT_DEF_00048_tvNorm {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) : ℝ :=
  (TINT_DEF_00048_totalVarMeasure ν.toSigned Set.univ).toReal

/-- `TINT-DEF-00048` (Parte 4): Integral de `f ∈ ℒ¹(|ν|)` respecto de una medida con signo finita `ν`. -/
noncomputable def TINT_DEF_00048_signedIntegral {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) (f : X → TINT_DEF_00015_ExtReal) : ℝ :=
  TINT_DEF_00028_l1Integral (TINT_DEF_00048_posVarMeasure ν.toSigned) f -
    TINT_DEF_00028_l1Integral (TINT_DEF_00048_negVarMeasure ν.toSigned) f

/-! ### `TINT-THM-00060` (§11.3.2): Teorema de descomposición de Jordan -/

/-- `TINT-THM-00060`: Existencia, independencia, minimalidad, unicidad y caracterización
intrínseca por particiones finitas de la descomposición de Jordan para medidas con signo. -/
theorem TINT_THM_00060_jordan_decomposition {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) :
    (∀ P N : Set X, ∀ hPN : TINT_DEF_00047_IsHahnDecomp ν P N,
      posVarMeasureOf ν P N hPN = TINT_DEF_00048_posVarMeasure ν ∧
      negVarMeasureOf ν P N hPN = TINT_DEF_00048_negVarMeasure ν ∧
      addMeasure (posVarMeasureOf ν P N hPN) (negVarMeasureOf ν P N hPN) =
        TINT_DEF_00048_totalVarMeasure ν) ∧
    (TINT_DEF_00048_negVarMeasure ν Set.univ < posInf) ∧
    (∀ E ∈ M.sets,
      (TINT_DEF_00048_posVarMeasure ν E = posInf ∧ ν E = .posInf) ∨
      (∃ (p n : ℝ) (hp : 0 ≤ p) (hn : 0 ≤ n),
        TINT_DEF_00048_posVarMeasure ν E = finite p hp ∧
        TINT_DEF_00048_negVarMeasure ν E = finite n hn ∧
        ν E = .finite (p - n))) ∧
    TINT_DEF_00048_MutuallySingular (TINT_DEF_00048_posVarMeasure ν) (TINT_DEF_00048_negVarMeasure ν) ∧
    (TINT_DEF_00047_IsFiniteSigned ν ↔ TINT_DEF_00020_IsFinite (TINT_DEF_00048_totalVarMeasure ν)) ∧
    (TINT_DEF_00047_IsSigmaFiniteSigned ν ↔
      TINT_DEF_00020_IsSigmaFinite (TINT_DEF_00048_totalVarMeasure ν)) ∧
    (∀ (μ₁ μ₂ : TINT_DEF_00020_Measure M), TINT_DEF_00020_IsFinite μ₂ →
      (∀ E ∈ M.sets,
        (μ₁ E = posInf ∧ ν E = .posInf) ∨
        (∃ (r1 r2 : ℝ) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2), μ₁ E = finite r1 hr1 ∧
          μ₂ E = finite r2 hr2 ∧ ν E = .finite (r1 - r2))) →
      (∀ E ∈ M.sets, TINT_DEF_00048_posVarMeasure ν E ≤ μ₁ E ∧
        TINT_DEF_00048_negVarMeasure ν E ≤ μ₂ E) ∧
      (TINT_DEF_00048_MutuallySingular μ₁ μ₂ →
        (∀ E ∈ M.sets, μ₁ E = TINT_DEF_00048_posVarMeasure ν E ∧
          μ₂ E = TINT_DEF_00048_negVarMeasure ν E))) ∧
    (∀ E ∈ M.sets,
      TINT_DEF_00048_totalVarMeasure ν E =
        TINT_PRO_00023_nnSup { s | ∃ (m : ℕ) (P : Fin m → Set X),
          IsFiniteMeasPartition M E m P ∧ s = ∑ i : Fin m, extAbsVal (ν (P i)) } ∧
      TINT_PRO_00023_nnSup { s | ∃ A ∈ M.sets, A ⊆ E ∧ s = extAbsVal (ν A) } ≤
        TINT_DEF_00048_totalVarMeasure ν E ∧
      TINT_DEF_00048_totalVarMeasure ν E ≤
        finite 2 (by norm_num) *
          TINT_PRO_00023_nnSup { s | ∃ A ∈ M.sets, A ⊆ E ∧ s = extAbsVal (ν A) }) := by
  have hstab := TINT_PRO_00053_pos_neg_null_stability ν
  have huniq := (TINT_THM_00059_hahn_decomposition ν).2
  let h0 := (TINT_THM_00059_hahn_decomposition ν).1
  let P0 := h0.choose
  let N0 := h0.choose_spec.choose
  let hPN0 : TINT_DEF_00047_IsHahnDecomp ν P0 N0 := h0.choose_spec.choose_spec
  have hpos_val : ∀ E ∈ M.sets, TINT_DEF_00048_posVarMeasure ν E = toNN_of_nonneg (ν (E ∩ P0)) := by
    intro E hE; classical simp only [TINT_DEF_00048_posVarMeasure, posVarMeasureOf, P0, if_pos hE]
  have hneg_val : ∀ E ∈ M.sets, TINT_DEF_00048_negVarMeasure ν E = toNN_of_nonneg (-ν (E ∩ N0)) := by
    intro E hE; classical simp only [TINT_DEF_00048_negVarMeasure, negVarMeasureOf, N0, if_pos hE]
  have htot_val : ∀ E ∈ M.sets,
      TINT_DEF_00048_totalVarMeasure ν E =
        TINT_DEF_00048_posVarMeasure ν E + TINT_DEF_00048_negVarMeasure ν E := fun _ _ => rfl
  have hindep : ∀ P N : Set X, ∀ hPN : TINT_DEF_00047_IsHahnDecomp ν P N,
      posVarMeasureOf ν P N hPN = TINT_DEF_00048_posVarMeasure ν ∧
      negVarMeasureOf ν P N hPN = TINT_DEF_00048_negVarMeasure ν ∧
      addMeasure (posVarMeasureOf ν P N hPN) (negVarMeasureOf ν P N hPN) =
        TINT_DEF_00048_totalVarMeasure ν := by
    intro P N hPN
    have hp : posVarMeasureOf ν P N hPN = TINT_DEF_00048_posVarMeasure ν := by
      classical
      refine measure_ext fun E => ?_
      by_cases hE : E ∈ M.sets
      · rw [hpos_val E hE]
        change (if E ∈ M.sets then toNN_of_nonneg (ν (E ∩ P)) else 0) = toNN_of_nonneg (ν (E ∩ P0))
        rw [if_pos hE, ((huniq P N P0 N0 hPN hPN0).2.2 E hE).1]
      · simp [posVarMeasureOf, TINT_DEF_00048_posVarMeasure, hE]
    have hn : negVarMeasureOf ν P N hPN = TINT_DEF_00048_negVarMeasure ν := by
      classical
      refine measure_ext fun E => ?_
      by_cases hE : E ∈ M.sets
      · rw [hneg_val E hE]
        change (if E ∈ M.sets then toNN_of_nonneg (-ν (E ∩ N)) else 0) = toNN_of_nonneg (-ν (E ∩ N0))
        rw [if_pos hE, ((huniq P N P0 N0 hPN hPN0).2.2 E hE).2]
      · simp [negVarMeasureOf, TINT_DEF_00048_negVarMeasure, hE]
    exact ⟨hp, hn, by rw [hp, hn]; rfl⟩
  have hneg_fin : TINT_DEF_00048_negVarMeasure ν Set.univ < posInf := by
    rw [hneg_val Set.univ M.univ_mem, Set.univ_inter]
    obtain ⟨rN, hrN_le, hrN⟩ := hstab.2.2 hPN0.2.1
    rw [hrN]
    change toNN_of_nonneg (.finite (-rN)) < posInf
    rw [toNN_eq_finite (by linarith : 0 ≤ -rN)]
    exact finite_lt_posInf _ _
  have hdecomp : ∀ E ∈ M.sets,
      (TINT_DEF_00048_posVarMeasure ν E = posInf ∧ ν E = .posInf) ∨
      (∃ (p n : ℝ) (hp : 0 ≤ p) (hn : 0 ≤ n),
        TINT_DEF_00048_posVarMeasure ν E = finite p hp ∧
        TINT_DEF_00048_negVarMeasure ν E = finite n hn ∧
        ν E = .finite (p - n)) := by
    intro E hE
    have hEP_mem : E ∩ P0 ∈ M.sets := M.inter_mem hE hPN0.1.1
    have hEN_mem : E ∩ N0 ∈ M.sets := M.inter_mem hE hPN0.2.1.1
    have hEN_neg : TINT_DEF_00047_IsNegativeSet ν (E ∩ N0) :=
      (hstab.1 hEN_mem Set.inter_subset_right).2.1 hPN0.2.1
    obtain ⟨rN, hrN_le, hrN⟩ := hstab.2.2 hEN_neg
    have hU : E = (E ∩ P0) ∪ (E ∩ N0) := by
      rw [← Set.inter_union_distrib_left, hPN0.2.2.2, Set.inter_univ]
    have hd : Disjoint (E ∩ P0) (E ∩ N0) :=
      hPN0.2.2.1.mono Set.inter_subset_right Set.inter_subset_right
    rcases signed_eq_finite_or_posInf ν hEP_mem with ⟨rP, hrP⟩ | hinf
    · right
      have hrP_nn : 0 ≤ rP := by have := hPN0.1.2 _ hEP_mem Set.inter_subset_right; rw [hrP] at this; exact this
      refine ⟨rP, -rN, hrP_nn, by linarith, ?_, ?_, ?_⟩
      · rw [hpos_val E hE, hrP]; exact toNN_eq_finite hrP_nn
      · rw [hneg_val E hE, hrN]; exact toNN_eq_finite (by linarith)
      · rw [hU, signed_union_disjoint_finite ν hEP_mem hEN_mem hd hrP hrN]; congr 1; ring
    · left
      refine ⟨by rw [hpos_val E hE, hinf]; rfl, ?_⟩
      rw [hU]
      exact (TINT_PRO_00053_fin_additivity_and_finite_heredity ν).2.2
        hEP_mem (M.union_mem hEP_mem hEN_mem) Set.subset_union_left hinf
  have hsing : TINT_DEF_00048_MutuallySingular
      (TINT_DEF_00048_posVarMeasure ν) (TINT_DEF_00048_negVarMeasure ν) := by
    refine ⟨P0, N0, hPN0.1.1, hPN0.2.1.1, hPN0.2.2.1, hPN0.2.2.2, ?_, ?_⟩
    · rw [hpos_val N0 hPN0.2.1.1, hPN0.2.2.1.symm.inter_eq, ν.empty]
      simp [toNN_of_nonneg, zero_def]
    · rw [hneg_val P0 hPN0.1.1, hPN0.2.2.1.inter_eq, ν.empty]
      simp [toNN_of_nonneg, zero_def]
  have hfin_iff_set : ∀ E ∈ M.sets,
      (∃ r : ℝ, ν E = .finite r) ↔ TINT_DEF_00048_totalVarMeasure ν E < posInf := by
    intro E hE
    rcases hdecomp E hE with ⟨hp, hinf⟩ | ⟨p, n, hp0, hn0, hp, hn, hval⟩
    · rw [hinf, htot_val E hE, hp]; simp
    · rw [hval, htot_val E hE, hp, hn, nn_add_finite hp0 hn0]
      exact ⟨fun _ => finite_lt_posInf _ _, fun _ => ⟨p - n, rfl⟩⟩
  have hfin_iff : TINT_DEF_00047_IsFiniteSigned ν ↔
      TINT_DEF_00020_IsFinite (TINT_DEF_00048_totalVarMeasure ν) := by
    constructor
    · intro h; exact (hfin_iff_set Set.univ M.univ_mem).mp (h Set.univ M.univ_mem)
    · intro h E hE
      refine (hfin_iff_set E hE).mpr ?_
      exact lt_of_le_of_lt
        (TINT_PRO_00026_mono_and_sdiff _ hE M.univ_mem (Set.subset_univ _)).2.1 h
  have hsigma_iff : TINT_DEF_00047_IsSigmaFiniteSigned ν ↔
      TINT_DEF_00020_IsSigmaFinite (TINT_DEF_00048_totalVarMeasure ν) := by
    constructor
    · rintro ⟨Xk, hX, hU, hfin⟩
      exact ⟨Xk, hX, hU, fun k => (hfin_iff_set (Xk k) (hX k)).mp (hfin k)⟩
    · rintro ⟨Xk, hX, hU, hfin⟩
      exact ⟨Xk, hX, hU, fun k => (hfin_iff_set (Xk k) (hX k)).mpr (hfin k)⟩
  have hmin : ∀ (μ₁ μ₂ : TINT_DEF_00020_Measure M), TINT_DEF_00020_IsFinite μ₂ →
      (∀ E ∈ M.sets,
        (μ₁ E = posInf ∧ ν E = .posInf) ∨
        (∃ (r1 r2 : ℝ) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2), μ₁ E = finite r1 hr1 ∧
          μ₂ E = finite r2 hr2 ∧ ν E = .finite (r1 - r2))) →
      (∀ E ∈ M.sets, TINT_DEF_00048_posVarMeasure ν E ≤ μ₁ E ∧
        TINT_DEF_00048_negVarMeasure ν E ≤ μ₂ E) ∧
      (TINT_DEF_00048_MutuallySingular μ₁ μ₂ →
        (∀ E ∈ M.sets, μ₁ E = TINT_DEF_00048_posVarMeasure ν E ∧
          μ₂ E = TINT_DEF_00048_negVarMeasure ν E)) := by
    intro μ₁ μ₂ _ hrep
    refine ⟨fun E hE => ?_, fun ⟨A, B, hA, hB, hAB, hU, hμ1B, hμ2A⟩ E hE => ?_⟩
    · have hEP := M.inter_mem hE hPN0.1.1
      have hEN := M.inter_mem hE hPN0.2.1.1
      constructor
      · rw [hpos_val E hE]
        rcases hrep (E ∩ P0) hEP with ⟨h1, hinf⟩ | ⟨r1, r2, hr1, hr2, h1, _, hv⟩
        · rw [hinf]; change posInf ≤ μ₁ E
          have := (TINT_PRO_00026_mono_and_sdiff μ₁ hEP hE Set.inter_subset_left).2.1
          rw [h1] at this; exact this
        · rw [hv, toNN_eq_finite (by have := hPN0.1.2 _ hEP Set.inter_subset_right; rw [hv] at this; exact this)]
          have hle1 : finite (r1 - r2) (by have := hPN0.1.2 _ hEP Set.inter_subset_right; rw [hv] at this; exact this) ≤ μ₁ (E ∩ P0) := by
            rw [h1]; show r1 - r2 ≤ r1; linarith
          exact le_trans hle1 (TINT_PRO_00026_mono_and_sdiff μ₁ hEP hE Set.inter_subset_left).2.1
      · rw [hneg_val E hE]
        rcases hrep (E ∩ N0) hEN with ⟨_, hinf⟩ | ⟨r1, r2, hr1, hr2, _, h2, hv⟩
        · have := hPN0.2.1.2 _ hEN Set.inter_subset_right; rw [hinf] at this; exact False.elim this
        · rw [hv]
          have hsub_np : r1 - r2 ≤ 0 := by
            have := hPN0.2.1.2 _ hEN Set.inter_subset_right; rw [hv] at this; exact this
          have hnn : 0 ≤ -(r1 - r2) := by linarith
          change toNN_of_nonneg (.finite (-(r1 - r2))) ≤ μ₂ E
          rw [toNN_eq_finite hnn]
          have hle2 : finite (-(r1 - r2)) hnn ≤ μ₂ (E ∩ N0) := by
            rw [h2]; show -(r1 - r2) ≤ r2; linarith
          exact le_trans hle2 (TINT_PRO_00026_mono_and_sdiff μ₂ hEN hE Set.inter_subset_left).2.1
    · have hAB_hahn : TINT_DEF_00047_IsHahnDecomp ν A B := by
        refine ⟨⟨hA, fun F hF hFA => ?_⟩, ⟨hB, fun F hF hFB => ?_⟩, hAB, hU⟩
        · have hμ2F : μ₂ F = 0 := le_antisymm
            (le_trans (TINT_PRO_00026_mono_and_sdiff μ₂ hF hA hFA).2.1 (le_of_eq hμ2A)) (zero_le _)
          rcases hrep F hF with ⟨_, hinf⟩ | ⟨r1, r2, hr1, _, _, h2, hv⟩
          · rw [hinf]; trivial
          · rw [hμ2F, zero_def] at h2
            have hr2_0 : r2 = 0 := by
              have := congrArg TINT_DEF_00015_NNExtReal.toReal h2; simpa using this.symm
            rw [hv]; show (0 : ℝ) ≤ r1 - r2; linarith
        · have hμ1F : μ₁ F = 0 := le_antisymm
            (le_trans (TINT_PRO_00026_mono_and_sdiff μ₁ hF hB hFB).2.1 (le_of_eq hμ1B)) (zero_le _)
          rcases hrep F hF with ⟨h1, _⟩ | ⟨r1, r2, _, hr2, h1, _, hv⟩
          · rw [hμ1F] at h1; cases h1
          · rw [hμ1F, zero_def] at h1
            have hr1_0 : r1 = 0 := by
              have := congrArg TINT_DEF_00015_NNExtReal.toReal h1; simpa using this.symm
            rw [hv]; show r1 - r2 ≤ 0; linarith
      have hind := hindep A B hAB_hahn
      have hEA := M.inter_mem hE hA
      have hEB := M.inter_mem hE hB
      have h1B : μ₁ (E ∩ B) = 0 := le_antisymm
        (le_trans (TINT_PRO_00026_mono_and_sdiff μ₁ hEB hB Set.inter_subset_right).2.1 (le_of_eq hμ1B)) (zero_le _)
      have h2A : μ₂ (E ∩ A) = 0 := le_antisymm
        (le_trans (TINT_PRO_00026_mono_and_sdiff μ₂ hEA hA Set.inter_subset_right).2.1 (le_of_eq hμ2A)) (zero_le _)
      have hE_eq : E = (E ∩ A) ∪ (E ∩ B) := by rw [← Set.inter_union_distrib_left, hU, Set.inter_univ]
      have hdisj : Disjoint (E ∩ A) (E ∩ B) := hAB.mono Set.inter_subset_right Set.inter_subset_right
      constructor
      · classical
        rw [← hind.1]
        change μ₁ E = if E ∈ M.sets then toNN_of_nonneg (ν (E ∩ A)) else 0
        rw [if_pos hE]
        have hμ1_eq : μ₁ E = μ₁ (E ∩ A) := by
          conv_lhs => rw [hE_eq]
          rw [TINT_PRO_00026_union_disjoint μ₁ hEA hEB hdisj, h1B, add_zero]
        rw [hμ1_eq]
        rcases hrep (E ∩ A) hEA with ⟨h1, hinf⟩ | ⟨r1, r2, hr1, _, h1, h2, hv⟩
        · rw [h1, hinf]; rfl
        · rw [h2A, zero_def] at h2
          have hr2_0 : r2 = 0 := by
            have := congrArg TINT_DEF_00015_NNExtReal.toReal h2; simpa using this.symm
          rw [h1, hv, hr2_0, sub_zero, toNN_eq_finite hr1]
      · classical
        rw [← hind.2.1]
        change μ₂ E = if E ∈ M.sets then toNN_of_nonneg (-ν (E ∩ B)) else 0
        rw [if_pos hE]
        have hμ2_eq : μ₂ E = μ₂ (E ∩ B) := by
          conv_lhs => rw [hE_eq]
          rw [TINT_PRO_00026_union_disjoint μ₂ hEA hEB hdisj, h2A, zero_add]
        rw [hμ2_eq]
        rcases hrep (E ∩ B) hEB with ⟨h1, _⟩ | ⟨r1, r2, _, hr2, h1, h2, hv⟩
        · rw [h1B] at h1; cases h1
        · rw [h1B, zero_def] at h1
          have hr1_0 : r1 = 0 := by
            have := congrArg TINT_DEF_00015_NNExtReal.toReal h1; simpa using this.symm
          rw [h2, hv, hr1_0, zero_sub]
          change finite r2 hr2 = toNN_of_nonneg (.finite (- -r2))
          rw [neg_neg, toNN_eq_finite hr2]
  have hchar : ∀ E ∈ M.sets,
      TINT_DEF_00048_totalVarMeasure ν E =
        TINT_PRO_00023_nnSup { s | ∃ (m : ℕ) (P : Fin m → Set X),
          IsFiniteMeasPartition M E m P ∧ s = ∑ i : Fin m, extAbsVal (ν (P i)) } ∧
      TINT_PRO_00023_nnSup { s | ∃ A ∈ M.sets, A ⊆ E ∧ s = extAbsVal (ν A) } ≤
        TINT_DEF_00048_totalVarMeasure ν E ∧
      TINT_DEF_00048_totalVarMeasure ν E ≤
        finite 2 (by norm_num) *
          TINT_PRO_00023_nnSup { s | ∃ A ∈ M.sets, A ⊆ E ∧ s = extAbsVal (ν A) } := by
    intro E hE
    let S := { s | ∃ (m : ℕ) (P : Fin m → Set X),
      IsFiniteMeasPartition M E m P ∧ s = ∑ i : Fin m, extAbsVal (ν (P i)) }
    let R := { s | ∃ A ∈ M.sets, A ⊆ E ∧ s = extAbsVal (ν A) }
    have hterm_le : ∀ F ∈ M.sets, extAbsVal (ν F) ≤ TINT_DEF_00048_totalVarMeasure ν F := by
      intro F hF
      rcases hdecomp F hF with ⟨hp, hinf⟩ | ⟨p, n, hp0, hn0, hp, hn, hval⟩
      · rw [hinf, htot_val F hF, hp]; simp
      · rw [hval, htot_val F hF, hp, hn, nn_add_finite hp0 hn0, extAbsVal_finite,
            ofReal_of_nonneg (abs_nonneg _)]
        show |p - n| ≤ p + n
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hpart_le : TINT_PRO_00023_nnSup S ≤ TINT_DEF_00048_totalVarMeasure ν E := by
      refine nnSup_le ?_
      rintro _ ⟨m, P, ⟨hPm, hPd, hPU⟩, rfl⟩
      calc ∑ i : Fin m, extAbsVal (ν (P i))
          ≤ ∑ i : Fin m, TINT_DEF_00048_totalVarMeasure ν (P i) :=
            sum_le_sum _ fun i _ => hterm_le (P i) (hPm i)
        _ = TINT_DEF_00048_totalVarMeasure ν (⋃ i : Fin m, P i) :=
            (TINT_PRO_00026_fin_additivity _ P hPm hPd).symm
        _ = TINT_DEF_00048_totalVarMeasure ν E := by rw [hPU]
    have hEP := M.inter_mem hE hPN0.1.1
    have hEN := M.inter_mem hE hPN0.2.1.1
    have h2part : IsFiniteMeasPartition M E 2 ![E ∩ P0, E ∩ N0] := by
      refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_, ?_⟩
      · fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact hPN0.2.2.1.mono Set.inter_subset_right Set.inter_subset_right
        · exact hPN0.2.2.1.symm.mono Set.inter_subset_right Set.inter_subset_right
        · exact False.elim (hij rfl)
      · ext x; simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_inter_iff]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases Set.eq_univ_iff_forall.mp hPN0.2.2.2 x with hp | hn
          · exact Or.inl ⟨hx, hp⟩
          · exact Or.inr ⟨hx, hn⟩
    have htot_eq_2 : TINT_DEF_00048_totalVarMeasure ν E =
        extAbsVal (ν (E ∩ P0)) + extAbsVal (ν (E ∩ N0)) := by
      have hEN_neg : TINT_DEF_00047_IsNegativeSet ν (E ∩ N0) :=
        (hstab.1 hEN Set.inter_subset_right).2.1 hPN0.2.1
      obtain ⟨rN, hrN_le, hrN⟩ := hstab.2.2 hEN_neg
      rw [htot_val E hE, hpos_val E hE, hneg_val E hE, hrN]
      congr 1
      · rcases signed_eq_finite_or_posInf ν hEP with ⟨rP, hrP⟩ | hinf
        · have hp0 : 0 ≤ rP := by have := hPN0.1.2 _ hEP Set.inter_subset_right; rw [hrP] at this; exact this
          rw [hrP, toNN_eq_finite hp0, extAbsVal_finite, abs_of_nonneg hp0, ofReal_of_nonneg hp0]
        · rw [hinf]; rfl
      · change toNN_of_nonneg (.finite (-rN)) = ofReal |rN|
        rw [toNN_eq_finite (by linarith), abs_of_nonpos hrN_le, ofReal_of_nonneg (by linarith)]
    have htot_le_part : TINT_DEF_00048_totalVarMeasure ν E ≤ TINT_PRO_00023_nnSup S := by
      rw [htot_eq_2]
      refine le_nnSup ⟨2, ![E ∩ P0, E ∩ N0], h2part, ?_⟩
      rw [Fin.sum_univ_two]; rfl
    have hR_le : TINT_PRO_00023_nnSup R ≤ TINT_DEF_00048_totalVarMeasure ν E := by
      refine nnSup_le ?_
      rintro _ ⟨A, hA, hAE, rfl⟩
      exact le_trans (hterm_le A hA) (TINT_PRO_00026_mono_and_sdiff _ hA hE hAE).2.1
    have htot_le_2R : TINT_DEF_00048_totalVarMeasure ν E ≤
        finite 2 (by norm_num) * TINT_PRO_00023_nnSup R := by
      rw [htot_eq_2]
      have h1 : extAbsVal (ν (E ∩ P0)) ≤ TINT_PRO_00023_nnSup R :=
        le_nnSup ⟨E ∩ P0, hEP, Set.inter_subset_left, rfl⟩
      have h2 : extAbsVal (ν (E ∩ N0)) ≤ TINT_PRO_00023_nnSup R :=
        le_nnSup ⟨E ∩ N0, hEN, Set.inter_subset_left, rfl⟩
      calc extAbsVal (ν (E ∩ P0)) + extAbsVal (ν (E ∩ N0))
          ≤ TINT_PRO_00023_nnSup R + TINT_PRO_00023_nnSup R := add_le_add' h1 h2
        _ = finite 2 (by norm_num) * TINT_PRO_00023_nnSup R := by
            cases TINT_PRO_00023_nnSup R with
            | finite r hr =>
              show finite (r + r) _ = finite (2 * r) _; congr 1; ring
            | posInf =>
              have h1' : posInf + posInf = posInf := rfl
              have h2' : finite 2 (by norm_num) * posInf = posInf := by
                show (if (2 : ℝ) = 0 then (0 : TINT_DEF_00015_NNExtReal) else posInf) = posInf
                norm_num
              rw [h1', h2']
    exact ⟨le_antisymm htot_le_part hpart_le, hR_le, htot_le_2R⟩
  exact ⟨hindep, hneg_fin, hdecomp, hsing, hfin_iff, hsigma_iff, hmin, hchar⟩

/-! ### `TINT-PRO-00054` (§11.3.3): Espacio de Banach `M(X, ℳ)`, integral con signo y medidas complejas -/

/-- Valor real de una medida con signo finita en `M(X, ℳ)`. -/
noncomputable def fval {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) (E : Set X) : ℝ :=
  extToReal ν.toSigned E

lemma fval_spec {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) (E : Set X) :
    ν.toSigned E = .finite (fval ν E) := by
  by_cases hE : E ∈ M.sets
  · obtain ⟨r, hr⟩ := ν.isFinite E hE
    simp [fval, extToReal, hr]
  · simp [fval, extToReal, ν.outside_zero E hE]

lemma fval_empty {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) : fval ν ∅ = 0 := by
  have := fval_spec ν ∅; rw [ν.toSigned.empty] at this
  exact (TINT_DEF_00015_ExtReal.finite.inj this).symm

lemma fval_sigma_add {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) (E : ℕ → Set X)
    (hE : ∀ n, E n ∈ M.sets) (hd : Pairwise (Disjoint on E)) :
    Summable (fun n => |fval ν (E n)|) ∧ HasSum (fun n => fval ν (E n)) (fval ν (⋃ n, E n)) := by
  obtain ⟨rn, hrn, habs, hsum⟩ := (ν.toSigned.sigma_add E hE hd).1 (fval ν (⋃ n, E n)) (fval_spec ν _)
  have heq : rn = fun n => fval ν (E n) := funext fun n => by
    have := hrn n; rw [fval_spec ν (E n)] at this; exact (TINT_DEF_00015_ExtReal.finite.inj this).symm
  rw [heq] at habs hsum
  exact ⟨habs, hsum⟩

/-- Constructor de `M(X, ℳ)` a partir de una función real `σ`-aditiva normalizada fuera de `ℳ`. -/
noncomputable def mkFiniteSigned {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (g : Set X → ℝ)
    (h0 : g ∅ = 0)
    (hout : ∀ E, E ∉ M.sets → g E = 0)
    (hadd : ∀ E : ℕ → Set X, (∀ n, E n ∈ M.sets) → Pairwise (Disjoint on E) →
      Summable (fun n => |g (E n)|) ∧ HasSum (fun n => g (E n)) (g (⋃ n, E n))) :
    TINT_DEF_00048_FiniteSignedSpace M where
  toSigned := {
    toFun := fun E => .finite (g E)
    no_negInf := fun _ _ h => by cases h
    empty := by simp [h0]
    sigma_add := fun E hE hd => by
      refine ⟨fun r hr => ?_, fun h => by cases h⟩
      have hreq : r = g (⋃ n, E n) := (TINT_DEF_00015_ExtReal.finite.inj hr).symm
      obtain ⟨habs, hsum⟩ := hadd E hE hd
      exact ⟨fun n => g (E n), fun _ => rfl, habs, hreq ▸ hsum⟩
  }
  isFinite := fun E _ => ⟨g E, rfl⟩
  outside_zero := fun E hE => by simp [hout E hE]

noncomputable def zeroFS {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) :
    TINT_DEF_00048_FiniteSignedSpace M :=
  mkFiniteSigned (fun _ => (0 : ℝ)) rfl (fun _ _ => rfl)
    fun _ _ _ => ⟨by simp, hasSum_zero⟩

noncomputable def addFS {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν₁ ν₂ : TINT_DEF_00048_FiniteSignedSpace M) : TINT_DEF_00048_FiniteSignedSpace M :=
  mkFiniteSigned (fun E => fval ν₁ E + fval ν₂ E)
    (by simp [fval_empty])
    (fun E hE => by simp [fval, extToReal, ν₁.outside_zero E hE, ν₂.outside_zero E hE])
    fun E hE hd => by
      obtain ⟨h1a, h1s⟩ := fval_sigma_add ν₁ E hE hd
      obtain ⟨h2a, h2s⟩ := fval_sigma_add ν₂ E hE hd
      refine ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun n => abs_add_le _ _) (h1a.add h2a), h1s.add h2s⟩

noncomputable def negFS {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) : TINT_DEF_00048_FiniteSignedSpace M :=
  mkFiniteSigned (fun E => -fval ν E)
    (by simp [fval_empty])
    (fun E hE => by simp [fval, extToReal, ν.outside_zero E hE])
    fun E hE hd => by
      obtain ⟨ha, hs⟩ := fval_sigma_add ν E hE hd
      exact ⟨by simpa [abs_neg] using ha, hs.neg⟩

noncomputable def smulFS {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (a : ℝ) (ν : TINT_DEF_00048_FiniteSignedSpace M) : TINT_DEF_00048_FiniteSignedSpace M :=
  mkFiniteSigned (fun E => a * fval ν E)
    (by simp [fval_empty])
    (fun E hE => by simp [fval, extToReal, ν.outside_zero E hE])
    fun E hE hd => by
      obtain ⟨ha, hs⟩ := fval_sigma_add ν E hE hd
      refine ⟨by simpa [abs_mul] using ha.mul_left |a|, hs.mul_left a⟩

lemma tvNorm_finite {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) :
    TINT_DEF_00048_totalVarMeasure ν.toSigned Set.univ =
      finite (TINT_DEF_00048_tvNorm ν) (TINT_DEF_00015_NNExtReal.toReal_nonneg _) := by
  have hfin : TINT_DEF_00048_totalVarMeasure ν.toSigned Set.univ < posInf :=
    (TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.2.2.1.mp ν.isFinite
  obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  have htr : TINT_DEF_00048_tvNorm ν = r := by simp [TINT_DEF_00048_tvNorm, hreq]
  have heq : finite (TINT_DEF_00048_tvNorm ν) (TINT_DEF_00015_NNExtReal.toReal_nonneg _) = finite r hr := by
    congr 1
  rw [heq]; exact hreq

lemma tv_eq_nnSup_real {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00048_totalVarMeasure ν.toSigned E =
      TINT_PRO_00023_nnSup { s | ∃ (m : ℕ) (P : Fin m → Set X),
        IsFiniteMeasPartition M E m P ∧ s = ofReal (∑ i : Fin m, |fval ν (P i)|) } := by
  rw [((TINT_THM_00060_jordan_decomposition ν.toSigned).2.2.2.2.2.2.2 E hE).1]
  congr 1; ext s
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨m, P, hP, rfl⟩
    refine ⟨m, P, hP, ?_⟩
    rw [← finset_sum_finite_eq _ _ (fun _ _ => abs_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => by rw [fval_spec ν (P i), extAbsVal_finite]
  · rintro ⟨m, P, hP, rfl⟩
    refine ⟨m, P, hP, ?_⟩
    rw [← finset_sum_finite_eq _ _ (fun _ _ => abs_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => by rw [fval_spec ν (P i), extAbsVal_finite]

lemma sum_abs_le_tvNorm {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) {m : ℕ} (P : Fin m → Set X)
    (hP : IsFiniteMeasPartition M Set.univ m P) :
    ∑ i : Fin m, |fval ν (P i)| ≤ TINT_DEF_00048_tvNorm ν := by
  have hle : ofReal (∑ i : Fin m, |fval ν (P i)|) ≤
      TINT_DEF_00048_totalVarMeasure ν.toSigned Set.univ := by
    rw [tv_eq_nnSup_real ν M.univ_mem]
    exact le_nnSup ⟨m, P, hP, rfl⟩
  rw [tvNorm_finite ν, ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hle
  exact hle

lemma abs_fval_le_tvNorm {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00048_FiniteSignedSpace M) {E : Set X} (hE : E ∈ M.sets) :
    |fval ν E| ≤ TINT_DEF_00048_tvNorm ν := by
  let P : Fin 2 → Set X := ![E, Eᶜ]
  have hP : IsFiniteMeasPartition M Set.univ 2 P :=
    ⟨fun i => by fin_cases i; exact hE; exact M.compl_mem hE,
     fun i j hij => by
       fin_cases i <;> fin_cases j
       · exact False.elim (hij rfl)
       · exact disjoint_compl_right
       · exact disjoint_compl_left
       · exact False.elim (hij rfl),
     by ext x; simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_univ, iff_true, P,
         Matrix.cons_val_zero, Matrix.cons_val_one]; exact em _⟩
  have := sum_abs_le_tvNorm ν P hP
  rw [Fin.sum_univ_two] at this
  have h0 : 0 ≤ |fval ν Eᶜ| := abs_nonneg _
  change |fval ν E| + |fval ν Eᶜ| ≤ _ at this
  linarith

/-- `TINT-PRO-00054` (Parte 1a): Estructura de espacio normado real sobre `(M(X, ℳ), ‖·‖_TV)`. -/
noncomputable def TINT_PRO_00054_finiteSigned_normedSpace {X : Type*}
    (M : TINT_DEF_00017_SigmaAlgebra X) :
    TINT_DEF_00035_RealNormedSpace (TINT_DEF_00048_FiniteSignedSpace M) where
  zero := zeroFS M
  add := addFS
  neg := negFS
  smul := smulFS
  add_assoc u v w := finiteSigned_ext fun E _ => by
    show TINT_DEF_00015_ExtReal.finite _ = TINT_DEF_00015_ExtReal.finite _
    congr 1; show (fval u E + fval v E) + fval w E = fval u E + (fval v E + fval w E); ring
  add_comm u v := finiteSigned_ext fun E _ => by
    show TINT_DEF_00015_ExtReal.finite _ = TINT_DEF_00015_ExtReal.finite _
    congr 1; show fval u E + fval v E = fval v E + fval u E; ring
  zero_add u := finiteSigned_ext fun E _ => by
    show TINT_DEF_00015_ExtReal.finite (0 + fval u E) = u.toSigned E; rw [zero_add, fval_spec u E]
  neg_add_cancel u := finiteSigned_ext fun E _ => by
    show TINT_DEF_00015_ExtReal.finite (-fval u E + fval u E) = TINT_DEF_00015_ExtReal.finite 0; simp
  one_smul u := finiteSigned_ext fun E _ => by
    show TINT_DEF_00015_ExtReal.finite (1 * fval u E) = u.toSigned E; rw [one_mul, fval_spec u E]
  mul_smul a b u := finiteSigned_ext fun E _ => by
    show TINT_DEF_00015_ExtReal.finite (a * b * fval u E) = TINT_DEF_00015_ExtReal.finite (a * (b * fval u E))
    congr 1; ring
  smul_add a u v := finiteSigned_ext fun E _ => by
    show TINT_DEF_00015_ExtReal.finite (a * (fval u E + fval v E)) = TINT_DEF_00015_ExtReal.finite (a * fval u E + a * fval v E)
    congr 1; ring
  add_smul a b u := finiteSigned_ext fun E _ => by
    show TINT_DEF_00015_ExtReal.finite ((a + b) * fval u E) = TINT_DEF_00015_ExtReal.finite (a * fval u E + b * fval u E)
    congr 1; ring
  norm := TINT_DEF_00048_tvNorm
  norm_nonneg u := TINT_DEF_00015_NNExtReal.toReal_nonneg _
  norm_eq_zero_iff u := by
    constructor
    · intro h0
      refine finiteSigned_ext fun E hE => ?_
      have habs : |fval u E| ≤ 0 := h0 ▸ abs_fval_le_tvNorm u hE
      have heq0 : fval u E = 0 := abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
      rw [fval_spec u E, heq0]; rfl
    · rintro rfl
      have hle : TINT_DEF_00048_totalVarMeasure (zeroFS M).toSigned Set.univ ≤ 0 := by
        rw [tv_eq_nnSup_real (zeroFS M) M.univ_mem]
        refine nnSup_le ?_
        rintro _ ⟨m, P, _, rfl⟩
        have : ∀ i : Fin m, fval (zeroFS M) (P i) = 0 := fun _ => rfl
        simp [this, zero_def]
      have h0 : TINT_DEF_00048_totalVarMeasure (zeroFS M).toSigned Set.univ = 0 :=
        le_antisymm hle (zero_le _)
      simp [TINT_DEF_00048_tvNorm, h0, zero_def]
  norm_smul a u := by
    have hle1 : TINT_DEF_00048_tvNorm (smulFS a u) ≤ |a| * TINT_DEF_00048_tvNorm u := by
      have hnn : TINT_DEF_00048_totalVarMeasure (smulFS a u).toSigned Set.univ ≤
          finite (|a| * TINT_DEF_00048_tvNorm u) (mul_nonneg (abs_nonneg a) (TINT_DEF_00015_NNExtReal.toReal_nonneg _)) := by
        rw [tv_eq_nnSup_real (smulFS a u) M.univ_mem]
        refine nnSup_le ?_
        rintro _ ⟨m, P, hP, rfl⟩
        rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        show ∑ i : Fin m, |a * fval u (P i)| ≤ |a| * TINT_DEF_00048_tvNorm u
        have hsum_eq : ∑ i : Fin m, |a * fval u (P i)| = |a| * ∑ i : Fin m, |fval u (P i)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => abs_mul _ _
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left (sum_abs_le_tvNorm u P hP) (abs_nonneg a)
      rw [tvNorm_finite (smulFS a u)] at hnn; exact hnn
    by_cases ha : a = 0
    · subst ha
      have : smulFS 0 u = zeroFS M := finiteSigned_ext fun E _ => by
        show TINT_DEF_00015_ExtReal.finite (0 * fval u E) = TINT_DEF_00015_ExtReal.finite 0; simp
      rw [this, abs_zero, zero_mul]
      have hle0 : TINT_DEF_00048_totalVarMeasure (zeroFS M).toSigned Set.univ ≤ 0 := by
        rw [tv_eq_nnSup_real (zeroFS M) M.univ_mem]
        refine nnSup_le ?_; rintro _ ⟨m, P, _, rfl⟩
        have : ∀ i : Fin m, fval (zeroFS M) (P i) = 0 := fun _ => rfl
        simp [this, zero_def]
      simp [TINT_DEF_00048_tvNorm, le_antisymm hle0 (zero_le _), zero_def]
    · have hle2 : |a| * TINT_DEF_00048_tvNorm u ≤ TINT_DEF_00048_tvNorm (smulFS a u) := by
        have hnn : TINT_DEF_00048_totalVarMeasure u.toSigned Set.univ ≤
            finite (|a|⁻¹ * TINT_DEF_00048_tvNorm (smulFS a u))
              (mul_nonneg (inv_nonneg.mpr (abs_nonneg a)) (TINT_DEF_00015_NNExtReal.toReal_nonneg _)) := by
          rw [tv_eq_nnSup_real u M.univ_mem]
          refine nnSup_le ?_
          rintro _ ⟨m, P, hP, rfl⟩
          rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
          have hseq : ∑ i : Fin m, |fval u (P i)| =
              |a|⁻¹ * ∑ i : Fin m, |a * fval u (P i)| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ha), one_mul]
          show ∑ i : Fin m, |fval u (P i)| ≤ _
          rw [hseq]
          exact mul_le_mul_of_nonneg_left (sum_abs_le_tvNorm (smulFS a u) P hP)
            (inv_nonneg.mpr (abs_nonneg a))
        rw [tvNorm_finite u] at hnn
        have hpos : 0 < |a| := abs_pos.mpr ha
        have hmul := mul_le_mul_of_nonneg_left (show TINT_DEF_00048_tvNorm u ≤
          |a|⁻¹ * TINT_DEF_00048_tvNorm (smulFS a u) from hnn) (le_of_lt hpos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul] at hmul
      exact le_antisymm hle1 hle2
  norm_add_le u v := by
    have hnn : TINT_DEF_00048_totalVarMeasure (addFS u v).toSigned Set.univ ≤
        finite (TINT_DEF_00048_tvNorm u + TINT_DEF_00048_tvNorm v)
          (add_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _) (TINT_DEF_00015_NNExtReal.toReal_nonneg _)) := by
      rw [tv_eq_nnSup_real (addFS u v) M.univ_mem]
      refine nnSup_le ?_
      rintro _ ⟨m, P, hP, rfl⟩
      rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      show ∑ i : Fin m, |fval u (P i) + fval v (P i)| ≤ _
      calc ∑ i : Fin m, |fval u (P i) + fval v (P i)|
          ≤ ∑ i : Fin m, (|fval u (P i)| + |fval v (P i)|) :=
            Finset.sum_le_sum fun _ _ => abs_add_le _ _
        _ = (∑ i : Fin m, |fval u (P i)|) + ∑ i : Fin m, |fval v (P i)| :=
            Finset.sum_add_distrib
        _ ≤ TINT_DEF_00048_tvNorm u + TINT_DEF_00048_tvNorm v :=
            add_le_add (sum_abs_le_tvNorm u P hP) (sum_abs_le_tvNorm v P hP)
    rw [tvNorm_finite (addFS u v)] at hnn; exact hnn

/-- `TINT-PRO-00054` (Parte 1b): Completitud de Banach de `(M(X, ℳ), ‖·‖_TV)`. -/
theorem TINT_PRO_00054_finiteSigned_banach {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) :
    TINT_DEF_00035_IsBanachSpace (TINT_PRO_00054_finiteSigned_normedSpace M) := by
  intro u hcauchy
  let N := TINT_PRO_00054_finiteSigned_normedSpace M
  have hcauchy_pt : ∀ E ∈ M.sets, CauchySeq (fun k => fval (u k) E) := by
    intro E hE
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hcauchy ε hε
    refine ⟨K, fun k hk m hm => ?_⟩
    rw [Real.dist_eq]
    have hdiff := abs_fval_le_tvNorm (addFS (u k) (negFS (u m))) hE
    change |fval (u k) E + -fval (u m) E| ≤ N.norm (N.add (u k) (N.neg (u m))) at hdiff
    rw [← sub_eq_add_neg] at hdiff
    exact lt_of_le_of_lt hdiff (hK k hk m hm)
  let g : Set X → ℝ := fun E => by
    classical
    exact if E ∈ M.sets then limUnder atTop (fun k => fval (u k) E) else 0
  have hgtend : ∀ E ∈ M.sets, Tendsto (fun k => fval (u k) E) atTop (nhds (g E)) := by
    intro E hE
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy_pt E hE)
    have : g E = L := by
      dsimp only [g]; rw [if_pos hE]; exact hL.limUnder_eq
    rwa [this]
  have hsum_bdd : ∀ {ε : ℝ} (hε : 0 < ε) {K : ℕ},
      (∀ k ≥ K, ∀ m ≥ K, TINT_DEF_00048_tvNorm (addFS (u k) (negFS (u m))) < ε) →
      ∀ k ≥ K, ∀ {m : ℕ} (P : Fin m → Set X), IsFiniteMeasPartition M Set.univ m P →
        ∑ i : Fin m, |fval (u k) (P i) - g (P i)| ≤ ε := by
    intro ε _ K hK k hk m P hP
    have ht : Tendsto (fun j => ∑ i : Fin m, |fval (u k) (P i) - fval (u j) (P i)|) atTop
        (nhds (∑ i : Fin m, |fval (u k) (P i) - g (P i)|)) :=
      tendsto_finsetSum _ fun i _ =>
        ((tendsto_const_nhds.sub (hgtend (P i) (hP.1 i))).abs)
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop K] with j hj
    have hd := sum_abs_le_tvNorm (addFS (u k) (negFS (u j))) P hP
    change ∑ i : Fin m, |fval (u k) (P i) + -fval (u j) (P i)| ≤ _ at hd
    have hsub : (fun i : Fin m => |fval (u k) (P i) - fval (u j) (P i)|) =
        fun i => |fval (u k) (P i) + -fval (u j) (P i)| :=
      funext fun i => by rw [sub_eq_add_neg]
    rw [hsub]
    exact le_of_lt (lt_of_le_of_lt hd (hK k hk j hj))
  have hg_empty : g ∅ = 0 := by
    have ht := hgtend ∅ M.empty_mem
    have : (fun k => fval (u k) ∅) = fun _ => 0 := funext fun k => fval_empty (u k)
    rw [this] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
  have hg_out : ∀ E, E ∉ M.sets → g E = 0 := fun E hE => by dsimp only [g]; rw [if_neg hE]
  have hg_add : ∀ E : ℕ → Set X, (∀ n, E n ∈ M.sets) → Pairwise (Disjoint on E) →
      Summable (fun n => |g (E n)|) ∧ HasSum (fun n => g (E n)) (g (⋃ n, E n)) := by
    intro E hE hd
    obtain ⟨K1, hK1⟩ := hcauchy 1 (by norm_num)
    have hsub_le : ∀ {K : ℕ} {ε : ℝ} (hε : 0 < ε),
        (∀ k ≥ K, ∀ m ≥ K, TINT_DEF_00048_tvNorm (addFS (u k) (negFS (u m))) < ε) →
        ∀ k ≥ K, ∀ n : ℕ, ∑ i ∈ Finset.range n, |fval (u k) (E i) - g (E i)| ≤ ε := by
      intro K ε hε hK k hk n
      let R := (⋃ i ∈ Finset.range n, E i)ᶜ
      have hR_mem : R ∈ M.sets := by
        apply M.compl_mem
        have : (⋃ i ∈ Finset.range n, E i) = ⋃ j : ℕ, if j < n then E j else ∅ := by
          ext x; simp only [Set.mem_iUnion, Finset.mem_range]
          constructor
          · rintro ⟨j, hj, hx⟩; exact ⟨j, by rw [if_pos hj]; exact hx⟩
          · rintro ⟨j, hx⟩; by_cases hj : j < n
            · rw [if_pos hj] at hx; exact ⟨j, hj, hx⟩
            · rw [if_neg hj] at hx; exact False.elim hx
        rw [this]; exact M.iUnion_mem _ fun j => by split_ifs; exact hE j; exact M.empty_mem
      let P : Fin (n + 1) → Set X := fun i => if h : i.val < n then E i.val else R
      have hP : IsFiniteMeasPartition M Set.univ (n + 1) P := by
        refine ⟨fun i => by dsimp only [P]; split_ifs with h; exact hE _; exact hR_mem,
          fun i j hij => ?_, ?_⟩
        · dsimp only [Function.onFun, P]
          split_ifs with hi hj hj
          · exact hd (fun h => hij (Fin.ext h))
          · exact Set.disjoint_left.mpr fun x hxi hxR =>
              hxR (Set.mem_iUnion₂.mpr ⟨i.val, Finset.mem_range.mpr hi, hxi⟩)
          · exact Set.disjoint_left.mpr fun x hxR hxj =>
              hxR (Set.mem_iUnion₂.mpr ⟨j.val, Finset.mem_range.mpr hj, hxj⟩)
          · exact False.elim (hij (Fin.ext (by omega)))
        · ext x; simp only [Set.mem_univ, iff_true, Set.mem_iUnion, P]
          by_cases hx : x ∈ ⋃ i ∈ Finset.range n, E i
          · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
            exact ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
              by rw [dif_pos (Finset.mem_range.mp hi)]; exact hxi⟩
          · exact ⟨⟨n, Nat.lt_succ_self n⟩, by rw [dif_neg (lt_irrefl n)]; exact hx⟩
      have hb := hsum_bdd hε hK k hk P hP
      rw [Fin.sum_univ_castSucc] at hb
      have hsum_eq : ∑ i : Fin n, |fval (u k) (P i.castSucc) - g (P i.castSucc)| =
          ∑ i ∈ Finset.range n, |fval (u k) (E i) - g (E i)| := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => |fval (u k) (E i) - g (E i)|) n]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [P, Fin.val_castSucc]; rw [dif_pos i.isLt]
      rw [hsum_eq] at hb
      linarith [abs_nonneg (fval (u k) (P (Fin.last n)) - g (P (Fin.last n)))]
    have habs : Summable (fun n => |g (E n)|) := by
      refine summable_of_sum_range_le (fun _ => abs_nonneg _) (c := 1 + TINT_DEF_00048_tvNorm (u K1)) fun n => ?_
      have h1 := hsub_le (by norm_num : (0 : ℝ) < 1) hK1 K1 le_rfl n
      have h2 : ∑ i ∈ Finset.range n, |fval (u K1) (E i)| ≤ TINT_DEF_00048_tvNorm (u K1) := by
        let R := (⋃ i ∈ Finset.range n, E i)ᶜ
        have hR_mem : R ∈ M.sets := by
          apply M.compl_mem
          have : (⋃ i ∈ Finset.range n, E i) = ⋃ j : ℕ, if j < n then E j else ∅ := by
            ext x; simp only [Set.mem_iUnion, Finset.mem_range]
            constructor
            · rintro ⟨j, hj, hx⟩; exact ⟨j, by rw [if_pos hj]; exact hx⟩
            · rintro ⟨j, hx⟩; by_cases hj : j < n
              · rw [if_pos hj] at hx; exact ⟨j, hj, hx⟩
              · rw [if_neg hj] at hx; exact False.elim hx
          rw [this]; exact M.iUnion_mem _ fun j => by split_ifs; exact hE j; exact M.empty_mem
        let P : Fin (n + 1) → Set X := fun i => if h : i.val < n then E i.val else R
        have hP : IsFiniteMeasPartition M Set.univ (n + 1) P := by
          refine ⟨fun i => by dsimp only [P]; split_ifs with h; exact hE _; exact hR_mem,
            fun i j hij => ?_, ?_⟩
          · dsimp only [Function.onFun, P]
            split_ifs with hi hj hj
            · exact hd (fun h => hij (Fin.ext h))
            · exact Set.disjoint_left.mpr fun x hxi hxR =>
                hxR (Set.mem_iUnion₂.mpr ⟨i.val, Finset.mem_range.mpr hi, hxi⟩)
            · exact Set.disjoint_left.mpr fun x hxR hxj =>
                hxR (Set.mem_iUnion₂.mpr ⟨j.val, Finset.mem_range.mpr hj, hxj⟩)
            · exact False.elim (hij (Fin.ext (by omega)))
          · ext x; simp only [Set.mem_univ, iff_true, Set.mem_iUnion, P]
            by_cases hx : x ∈ ⋃ i ∈ Finset.range n, E i
            · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
              exact ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
                by rw [dif_pos (Finset.mem_range.mp hi)]; exact hxi⟩
            · exact ⟨⟨n, Nat.lt_succ_self n⟩, by rw [dif_neg (lt_irrefl n)]; exact hx⟩
        have hb := sum_abs_le_tvNorm (u K1) P hP
        rw [Fin.sum_univ_castSucc] at hb
        have hseq : ∑ i : Fin n, |fval (u K1) (P i.castSucc)| =
            ∑ i ∈ Finset.range n, |fval (u K1) (E i)| := by
          rw [← Fin.sum_univ_eq_sum_range (fun i => |fval (u K1) (E i)|) n]
          exact Finset.sum_congr rfl fun i _ => by dsimp only [P, Fin.val_castSucc]; rw [dif_pos i.isLt]
        rw [hseq] at hb; linarith [abs_nonneg (fval (u K1) (P (Fin.last n)))]
      calc ∑ i ∈ Finset.range n, |g (E i)|
          ≤ ∑ i ∈ Finset.range n, (|fval (u K1) (E i) - g (E i)| + |fval (u K1) (E i)|) :=
            Finset.sum_le_sum fun i _ => by
              have := abs_add_le (g (E i) - fval (u K1) (E i)) (fval (u K1) (E i))
              rw [sub_add_cancel, abs_sub_comm] at this; exact this
        _ = (∑ i ∈ Finset.range n, |fval (u K1) (E i) - g (E i)|) +
              ∑ i ∈ Finset.range n, |fval (u K1) (E i)| := Finset.sum_add_distrib
        _ ≤ 1 + TINT_DEF_00048_tvNorm (u K1) := add_le_add h1 h2
    refine ⟨habs, ?_⟩
    have hs_g : Summable (fun n => g (E n)) := habs.of_abs
    rw [hs_g.hasSum_iff]
    refine eq_of_abs_sub_le_all fun ε hε => ?_
    obtain ⟨K, hK⟩ := hcauchy (ε / 4) (by linarith)
    have hU_mem : (⋃ n, E n) ∈ M.sets := M.iUnion_mem E hE
    have hdiff_U : |fval (u K) (⋃ n, E n) - g (⋃ n, E n)| ≤ ε / 4 := by
      have ht : Tendsto (fun j => |fval (u K) (⋃ n, E n) - fval (u j) (⋃ n, E n)|) atTop
          (nhds |fval (u K) (⋃ n, E n) - g (⋃ n, E n)|) :=
        (tendsto_const_nhds.sub (hgtend (⋃ n, E n) hU_mem)).abs
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop K] with j hj
      have hd := abs_fval_le_tvNorm (addFS (u K) (negFS (u j))) hU_mem
      change |fval (u K) (⋃ n, E n) + -fval (u j) (⋃ n, E n)| ≤ _ at hd
      rw [← sub_eq_add_neg] at hd
      exact le_of_lt (lt_of_le_of_lt hd (hK K le_rfl j hj))
    obtain ⟨_, hsumK⟩ := fval_sigma_add (u K) E hE hd
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hsumK.tendsto_sum_nat) (ε / 4) (by linarith)
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hs_g.hasSum.tendsto_sum_nat) (ε / 4) (by linarith)
    let n := max N1 N2
    have h1 : |∑ i ∈ Finset.range n, fval (u K) (E i) - fval (u K) (⋃ i, E i)| < ε / 4 := by
      simpa [Real.dist_eq] using hN1 n (le_max_left _ _)
    have h2 : |∑ i ∈ Finset.range n, g (E i) - ∑' i, g (E i)| < ε / 4 := by
      simpa [Real.dist_eq] using hN2 n (le_max_right _ _)
    have h3 : |∑ i ∈ Finset.range n, fval (u K) (E i) - ∑ i ∈ Finset.range n, g (E i)| ≤ ε / 4 := by
      rw [← Finset.sum_sub_distrib]
      exact le_trans (Finset.abs_sum_le_sum_abs _ _) (hsub_le (by linarith) hK K le_rfl n)
    have htri : |∑' i, g (E i) - g (⋃ i, E i)| ≤
        |∑ i ∈ Finset.range n, g (E i) - ∑' i, g (E i)| +
        |∑ i ∈ Finset.range n, fval (u K) (E i) - ∑ i ∈ Finset.range n, g (E i)| +
        |∑ i ∈ Finset.range n, fval (u K) (E i) - fval (u K) (⋃ i, E i)| +
        |fval (u K) (⋃ i, E i) - g (⋃ i, E i)| := by
      let A := ∑' i, g (E i) - ∑ i ∈ Finset.range n, g (E i)
      let B := ∑ i ∈ Finset.range n, g (E i) - ∑ i ∈ Finset.range n, fval (u K) (E i)
      let C := ∑ i ∈ Finset.range n, fval (u K) (E i) - fval (u K) (⋃ i, E i)
      let D := fval (u K) (⋃ i, E i) - g (⋃ i, E i)
      have hdecomp : ∑' i, g (E i) - g (⋃ i, E i) = (A + B) + (C + D) := by dsimp [A, B, C, D]; ring
      rw [hdecomp]
      have a0 : |(A + B) + (C + D)| ≤ |A + B| + |C + D| := abs_add_le _ _
      have a1 : |A + B| ≤ |A| + |B| := abs_add_le _ _
      have a2 : |C + D| ≤ |C| + |D| := abs_add_le _ _
      have hA : |A| = |∑ i ∈ Finset.range n, g (E i) - ∑' i, g (E i)| := abs_sub_comm _ _
      have hB : |B| = |∑ i ∈ Finset.range n, fval (u K) (E i) - ∑ i ∈ Finset.range n, g (E i)| := abs_sub_comm _ _
      linarith
    linarith
  let ν : TINT_DEF_00048_FiniteSignedSpace M := mkFiniteSigned g hg_empty hg_out hg_add
  refine ⟨ν, ?_⟩
  rw [TINT_DEF_00035_TendstoNorm, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := hcauchy (ε / 2) (by linarith)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _)]
  have hle : TINT_DEF_00048_totalVarMeasure (addFS (u k) (negFS ν)).toSigned Set.univ ≤
      finite (ε / 2) (by linarith) := by
    rw [tv_eq_nnSup_real (addFS (u k) (negFS ν)) M.univ_mem]
    refine nnSup_le ?_
    rintro _ ⟨m, P, hP, rfl⟩
    rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have hb := hsum_bdd (by linarith : 0 < ε / 2) hK k hk P hP
    show ∑ i : Fin m, |fval (u k) (P i) + -g (P i)| ≤ ε / 2
    simpa [sub_eq_add_neg] using hb
  rw [tvNorm_finite (addFS (u k) (negFS ν))] at hle
  have : N.norm (N.add (u k) (N.neg ν)) ≤ ε / 2 := hle
  linarith

/-- Lema auxiliar: linealidad de la integral `∫_X f d(μ₁ + μ₂)` para `f ≥ 0` medible. -/
lemma nnIntegral_addMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ₁ μ₂ : TINT_DEF_00020_Measure M) {f : X → TINT_DEF_00015_NNExtReal}
    (hf : TINT_DEF_00023_NNMeasurable M f) :
    TINT_DEF_00026_nnIntegral (addMeasure μ₁ μ₂) f =
      TINT_DEF_00026_nnIntegral μ₁ f + TINT_DEF_00026_nnIntegral μ₂ f := by
  have hsimp : ∀ (s : TINT_DEF_00024_SimpleNNFun M),
      TINT_DEF_00025_simpleIntegral (addMeasure μ₁ μ₂) s =
        TINT_DEF_00025_simpleIntegral μ₁ s + TINT_DEF_00025_simpleIntegral μ₂ s := by
    intro s
    unfold TINT_DEF_00025_simpleIntegral
    have hsum : ∀ c, ofReal c * (addMeasure μ₁ μ₂) (s.fiber c) =
        ofReal c * μ₁ (s.fiber c) + ofReal c * μ₂ (s.fiber c) := fun _ => left_distrib _ _ _
    simp_rw [hsum]
    exact Finset.sum_add_distrib
  let s := TINT_THM_00028_dyadicApprox f hf
  have hs := TINT_THM_00028_simple_approximation f hf
  have hs_le : ∀ k x, (s k).toNNFun x ≤ (s (k + 1)).toNNFun x := fun k x => by
    show finite (s k x) (s k |>.nonneg x) ≤ finite (s (k + 1) x) (s (k + 1) |>.nonneg x)
    exact hs.2.1 k x
  have h1 := TINT_THM_00029_monotone_convergence μ₁ (fun k => (s k).toNNFun)
    (fun k => (s k).toNNFun_measurable) hs_le
  have h2 := TINT_THM_00029_monotone_convergence μ₂ (fun k => (s k).toNNFun)
    (fun k => (s k).toNNFun_measurable) hs_le
  have h12 := TINT_THM_00029_monotone_convergence (addMeasure μ₁ μ₂) (fun k => (s k).toNNFun)
    (fun k => (s k).toNNFun_measurable) hs_le
  have hf_eq : nnSeqSup (fun k => (s k).toNNFun) = f := funext fun x => hs.2.2.2.1 x
  rw [hf_eq] at h1 h2 h12
  rw [h12.2, h1.2, h2.2]
  have heq_step : ∀ k, TINT_DEF_00026_nnIntegral (addMeasure μ₁ μ₂) (s k).toNNFun =
      TINT_DEF_00026_nnIntegral μ₁ (s k).toNNFun + TINT_DEF_00026_nnIntegral μ₂ (s k).toNNFun := by
    intro k
    rw [TINT_PRO_00032_consistent_simple (addMeasure μ₁ μ₂) (s k),
        TINT_PRO_00032_consistent_simple μ₁ (s k),
        TINT_PRO_00032_consistent_simple μ₂ (s k)]
    exact hsimp (s k)
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
    dsimp only
    rw [heq_step k]
    exact add_le_add' (le_nnSup (Set.mem_range_self k)) (le_nnSup (Set.mem_range_self k))
  · let L1 := TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral μ₁ (s k).toNNFun)
    let L2 := TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral μ₂ (s k).toNNFun)
    let L12 := TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral (addMeasure μ₁ μ₂) (s k).toNNFun)
    have hmono_k : ∀ {i j : ℕ}, i ≤ j → ∀ x, (s i).toNNFun x ≤ (s j).toNNFun x :=
      fun hij x => monotone_nat_of_le_succ (fun k => hs_le k x) hij
    have hmono1 : Monotone fun k => TINT_DEF_00026_nnIntegral μ₁ (s k).toNNFun := fun _ _ hij =>
      (TINT_PRO_00032_mono_homog_null μ₁ _ _).1 (hmono_k hij)
    have hmono2 : Monotone fun k => TINT_DEF_00026_nnIntegral μ₂ (s k).toNNFun := fun _ _ hij =>
      (TINT_PRO_00032_mono_homog_null μ₂ _ _).1 (hmono_k hij)
    change L1 + L2 ≤ L12
    have hex_fin : ∀ (a : ℕ → TINT_DEF_00015_NNExtReal) (r : ℝ) (hr : 0 ≤ r),
        finite r hr ≤ TINT_PRO_00023_nnSup (Set.range a) →
        ∀ ε > 0, ∃ k, ofReal (r - ε) ≤ a k := by
      intro a r hr hle ε hε
      by_contra hc; push Not at hc
      have hub : TINT_PRO_00023_nnSup (Set.range a) ≤ ofReal (r - ε) := by
        refine nnSup_le ?_; rintro _ ⟨k, rfl⟩; exact le_of_lt (hc k)
      have hcmp := le_trans hle hub
      rcases le_or_gt r 0 with h0 | hpos
      · have hr0 : r = 0 := le_antisymm h0 hr
        have h0c := hc 0
        have : ofReal (r - ε) = 0 := by
          rw [hr0, zero_sub]
          show finite (max (-ε) 0) _ = finite 0 _
          congr 1; exact max_eq_right (by linarith)
        rw [this] at h0c
        exact not_lt_of_ge (zero_le _) h0c
      · rcases le_or_gt (r - ε) 0 with hne | hpos'
        · have : ofReal (r - ε) = 0 := by
            show finite (max (r - ε) 0) _ = finite 0 _
            congr 1; exact max_eq_right hne
          rw [this] at hcmp
          have : r ≤ 0 := hcmp
          linarith
        · rw [ofReal_of_nonneg (le_of_lt hpos')] at hcmp
          have : r ≤ r - ε := hcmp
          linarith
    cases hL1 : L1 with
    | posInf =>
      have htop : L12 = posInf := by
        refine le_antisymm (le_posInf _) ?_
        rw [← hL1]
        refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
        exact le_trans (by rw [heq_step k]; exact le_add_right _ _) (le_nnSup (Set.mem_range_self k))
      rw [htop]; exact le_posInf _
    | finite r1 hr1 =>
      cases hL2 : L2 with
      | posInf =>
        have htop : L12 = posInf := by
          refine le_antisymm (le_posInf _) ?_
          rw [← hL2]
          refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
          exact le_trans (by rw [heq_step k]; exact le_add_left _ _) (le_nnSup (Set.mem_range_self k))
        rw [htop]; exact le_posInf _
      | finite r2 hr2 =>
        show finite (r1 + r2) (by linarith) ≤ L12
        cases hL12 : L12 with
        | posInf => exact le_posInf _
        | finite r12 hr12 =>
          show r1 + r2 ≤ r12
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨k1, hk1⟩ := hex_fin _ r1 hr1 (by rw [← hL1]) (ε / 2) (by linarith)
          obtain ⟨k2, hk2⟩ := hex_fin _ r2 hr2 (by rw [← hL2]) (ε / 2) (by linarith)
          let k := max k1 k2
          have h1k : ofReal (r1 - ε / 2) ≤ TINT_DEF_00026_nnIntegral μ₁ (s k).toNNFun :=
            le_trans hk1 (hmono1 (le_max_left _ _))
          have h2k : ofReal (r2 - ε / 2) ≤ TINT_DEF_00026_nnIntegral μ₂ (s k).toNNFun :=
            le_trans hk2 (hmono2 (le_max_right _ _))
          have hsumk : TINT_DEF_00026_nnIntegral μ₁ (s k).toNNFun +
              TINT_DEF_00026_nnIntegral μ₂ (s k).toNNFun ≤ finite r12 hr12 := by
            rw [← heq_step k, ← hL12]; exact le_nnSup ⟨k, rfl⟩
          have htot := le_trans (add_le_add' h1k h2k) hsumk
          have hreal : ∀ x : ℝ, finite (max x 0) (le_max_right _ _) = ofReal x := fun _ => rfl
          rw [← hreal (r1 - ε / 2), ← hreal (r2 - ε / 2)] at htot
          have : max (r1 - ε / 2) 0 + max (r2 - ε / 2) 0 ≤ r12 := htot
          linarith [le_max_left (r1 - ε / 2) 0, le_max_left (r2 - ε / 2) 0]

/-- Lema auxiliar: escalado de la integral `∫_X f d(c μ) = c ∫_X f dμ` para `c ≥ 0`. -/
noncomputable def smulMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (c : ℝ) (hc : 0 ≤ c) (μ : TINT_DEF_00020_Measure M) : TINT_DEF_00020_Measure M where
  toFun E := finite c hc * μ E
  empty := by simp [μ.empty]
  iUnion_disjoint f hf hd := by
    rw [μ.iUnion_disjoint f hf hd, TINT_THM_00022_mul_const]

lemma nnIntegral_smulMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (c : ℝ) (hc : 0 ≤ c) (μ : TINT_DEF_00020_Measure M)
    {f : X → TINT_DEF_00015_NNExtReal} (hf : TINT_DEF_00023_NNMeasurable M f) :
    TINT_DEF_00026_nnIntegral (smulMeasure c hc μ) f =
      finite c hc * TINT_DEF_00026_nnIntegral μ f := by
  let s := TINT_THM_00028_dyadicApprox f hf
  have hs := TINT_THM_00028_simple_approximation f hf
  have hs_le : ∀ k x, (s k).toNNFun x ≤ (s (k + 1)).toNNFun x := fun k x => by
    show finite (s k x) (s k |>.nonneg x) ≤ finite (s (k + 1) x) (s (k + 1) |>.nonneg x)
    exact hs.2.1 k x
  have h1 := TINT_THM_00029_monotone_convergence μ (fun k => (s k).toNNFun)
    (fun k => (s k).toNNFun_measurable) hs_le
  have h2 := TINT_THM_00029_monotone_convergence (smulMeasure c hc μ) (fun k => (s k).toNNFun)
    (fun k => (s k).toNNFun_measurable) hs_le
  have hf_eq : nnSeqSup (fun k => (s k).toNNFun) = f := funext fun x => hs.2.2.2.1 x
  rw [hf_eq] at h1 h2
  rw [h2.2, h1.2]
  have hstep : ∀ k, TINT_DEF_00026_nnIntegral (smulMeasure c hc μ) (s k).toNNFun =
      finite c hc * TINT_DEF_00026_nnIntegral μ (s k).toNNFun := by
    intro k
    rw [TINT_PRO_00032_consistent_simple (smulMeasure c hc μ) (s k),
        TINT_PRO_00032_consistent_simple μ (s k)]
    unfold TINT_DEF_00025_simpleIntegral
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    change ofReal c' * (finite c hc * μ ((s k).fiber c')) =
           finite c hc * (ofReal c' * μ ((s k).fiber c'))
    rw [← mul_assoc, mul_comm (ofReal c') (finite c hc), mul_assoc]
  simp_rw [hstep]
  by_cases hc0 : c = 0
  · subst hc0
    have hz : finite 0 hc = 0 := rfl
    simp [hz]
    refine le_antisymm (nnSup_le ?_) (zero_le _)
    rintro _ ⟨_, rfl⟩; simp
  · refine le_antisymm ?_ ?_
    · refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
      exact mul_le_mul' (le_refl _) (le_nnSup ⟨k, rfl⟩)
    · have hle : TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral μ (s k).toNNFun) ≤
          finite c⁻¹ (inv_nonneg.mpr hc) *
            TINT_PRO_00023_nnSup (Set.range fun k => finite c hc * TINT_DEF_00026_nnIntegral μ (s k).toNNFun) := by
        refine nnSup_le ?_; rintro _ ⟨k, rfl⟩
        calc TINT_DEF_00026_nnIntegral μ (s k).toNNFun
            = finite c⁻¹ (inv_nonneg.mpr hc) * (finite c hc * TINT_DEF_00026_nnIntegral μ (s k).toNNFun) := by
              rw [← mul_assoc]
              have h1' : finite c⁻¹ (inv_nonneg.mpr hc) * finite c hc = 1 := by
                show finite (c⁻¹ * c) _ = finite 1 _; congr 1; exact inv_mul_cancel₀ hc0
              rw [h1', one_mul]
          _ ≤ _ := mul_le_mul' (le_refl _) (le_nnSup (Set.mem_range_self k))
      have := mul_le_mul' (le_refl (finite c hc)) hle
      rwa [← mul_assoc, show finite c hc * finite c⁻¹ (inv_nonneg.mpr hc) = 1 from by
        show finite (c * c⁻¹) _ = finite 1 _; congr 1; exact mul_inv_cancel₀ hc0, one_mul] at this

lemma l1Integral_eq_of_sub_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ₁ μ₂ ν₁ ν₂ : TINT_DEF_00020_Measure M}
    (heq : addMeasure μ₁ ν₂ = addMeasure ν₁ μ₂)
    {f : X → TINT_DEF_00015_ExtReal}
    (hf1 : TINT_DEF_00028_L1Integrable μ₁ f) (hf2 : TINT_DEF_00028_L1Integrable μ₂ f)
    (hf3 : TINT_DEF_00028_L1Integrable ν₁ f) (hf4 : TINT_DEF_00028_L1Integrable ν₂ f) :
    TINT_DEF_00028_l1Integral μ₁ f - TINT_DEF_00028_l1Integral μ₂ f =
      TINT_DEF_00028_l1Integral ν₁ f - TINT_DEF_00028_l1Integral ν₂ f := by
  have hfp_m : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (f x)) :=
    (TINT_PRO_00030_algebra M hf1.1 hf1.1).2.2.2.2.1
  have hfn_m : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (f x)) :=
    (TINT_PRO_00030_algebra M hf1.1 hf1.1).2.2.2.2.2.1
  have hp : (TINT_DEF_00026_nnIntegral μ₁ (fun x => extPosPart (f x))).toReal +
      (TINT_DEF_00026_nnIntegral ν₂ (fun x => extPosPart (f x))).toReal =
      (TINT_DEF_00026_nnIntegral ν₁ (fun x => extPosPart (f x))).toReal +
      (TINT_DEF_00026_nnIntegral μ₂ (fun x => extPosPart (f x))).toReal := by
    have h := congrArg (fun μ => (TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (f x))).toReal) heq
    rw [nnIntegral_addMeasure μ₁ ν₂ hfp_m, nnIntegral_addMeasure ν₁ μ₂ hfp_m,
        toReal_add hf1.2.1 hf4.2.1, toReal_add hf3.2.1 hf2.2.1] at h
    exact h
  have hn : (TINT_DEF_00026_nnIntegral μ₁ (fun x => extNegPart (f x))).toReal +
      (TINT_DEF_00026_nnIntegral ν₂ (fun x => extNegPart (f x))).toReal =
      (TINT_DEF_00026_nnIntegral ν₁ (fun x => extNegPart (f x))).toReal +
      (TINT_DEF_00026_nnIntegral μ₂ (fun x => extNegPart (f x))).toReal := by
    have h := congrArg (fun μ => (TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (f x))).toReal) heq
    rw [nnIntegral_addMeasure μ₁ ν₂ hfn_m, nnIntegral_addMeasure ν₁ μ₂ hfn_m,
        toReal_add hf1.2.2 hf4.2.2, toReal_add hf3.2.2 hf2.2.2] at h
    exact h
  unfold TINT_DEF_00028_l1Integral; linarith

private lemma l1Integrable_of_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {μ₁ μ₂ : TINT_DEF_00020_Measure M} (hle : ∀ E ∈ M.sets, μ₁ E ≤ μ₂ E)
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00028_L1Integrable μ₂ f) :
    TINT_DEF_00028_L1Integrable μ₁ f := by
  have hmono : ∀ {g : X → TINT_DEF_00015_NNExtReal}, TINT_DEF_00023_NNMeasurable M g →
      TINT_DEF_00026_nnIntegral μ₁ g ≤ TINT_DEF_00026_nnIntegral μ₂ g := by
    intro g hg
    refine nnSup_le ?_; rintro _ ⟨s, hs, rfl⟩
    refine le_trans ?_ (le_nnSup ⟨s, hs, rfl⟩)
    unfold TINT_DEF_00025_simpleIntegral
    have hnn_sum : ∀ (t : Finset ℝ),
        ∑ c ∈ t, ofReal c * μ₁ (s.fiber c) ≤ ∑ c ∈ t, ofReal c * μ₂ (s.fiber c) := by
      intro t; classical
      induction t using Finset.induction with
      | empty => exact le_refl _
      | insert c t hc ih =>
        rw [Finset.sum_insert hc, Finset.sum_insert hc]
        exact add_le_add' (mul_le_mul' (le_refl (ofReal c)) (hle (s.fiber c) (s.fiber_measurable c))) ih
    exact hnn_sum s.canonicalValues
  have hfp_m := (TINT_PRO_00030_algebra M hf.1 hf.1).2.2.2.2.1
  have hfn_m := (TINT_PRO_00030_algebra M hf.1 hf.1).2.2.2.2.2.1
  exact ⟨hf.1, lt_of_le_of_lt (hmono hfp_m) hf.2.1, lt_of_le_of_lt (hmono hfn_m) hf.2.2⟩

/-- `TINT-PRO-00054` (Parte 2): Linealidad en `f`, linealidad en `ν` y cota de la integral con signo. -/
theorem TINT_PRO_00054_signedIntegral_props {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} :
    (∀ (ν : TINT_DEF_00048_FiniteSignedSpace M) {f g : X → TINT_DEF_00015_ExtReal} (α β : ℝ),
      TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure ν.toSigned) f →
      TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure ν.toSigned) g →
      TINT_DEF_00048_signedIntegral ν
        (TINT_DEF_00028_l1Add (fun x => extSmul α (f x)) (fun x => extSmul β (g x))) =
        α * TINT_DEF_00048_signedIntegral ν f + β * TINT_DEF_00048_signedIntegral ν g) ∧
    (∀ (ν₁ ν₂ : TINT_DEF_00048_FiniteSignedSpace M) (α β : ℝ) {f : X → TINT_DEF_00015_ExtReal},
      TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure ν₁.toSigned) f →
      TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure ν₂.toSigned) f →
      TINT_DEF_00048_signedIntegral (addFS (smulFS α ν₁) (smulFS β ν₂)) f =
        α * TINT_DEF_00048_signedIntegral ν₁ f + β * TINT_DEF_00048_signedIntegral ν₂ f) ∧
    (∀ (ν : TINT_DEF_00048_FiniteSignedSpace M) {f : X → TINT_DEF_00015_ExtReal},
      TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure ν.toSigned) f →
      |TINT_DEF_00048_signedIntegral ν f| ≤
        (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_totalVarMeasure ν.toSigned)
          (fun x => extAbs (f x))).toReal) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ν f g α β hf hg
    have hfp := l1Integrable_of_le (fun E _ => le_add_right _ _) hf
    have hfn := l1Integrable_of_le (fun E _ => le_add_left _ _) hf
    have hgp := l1Integrable_of_le (fun E _ => le_add_right _ _) hg
    have hgn := l1Integrable_of_le (fun E _ => le_add_left _ _) hg
    unfold TINT_DEF_00048_signedIntegral
    rw [(TINT_PRO_00033_linearity _ hfp hgp α β).2, (TINT_PRO_00033_linearity _ hfn hgn α β).2]
    ring
  · intro ν₁ ν₂ α β f hf1 hf2
    let ν := addFS (smulFS α ν₁) (smulFS β ν₂)
    have hpos_m : ∀ (μ : TINT_DEF_00048_FiniteSignedSpace M),
        TINT_DEF_00020_IsFinite (TINT_DEF_00048_posVarMeasure μ.toSigned) := fun μ =>
      lt_of_le_of_lt (le_add_right _ _)
        ((TINT_THM_00060_jordan_decomposition μ.toSigned).2.2.2.2.1.mp μ.isFinite)
    have hneg_m : ∀ (μ : TINT_DEF_00048_FiniteSignedSpace M),
        TINT_DEF_00020_IsFinite (TINT_DEF_00048_negVarMeasure μ.toSigned) := fun μ =>
      (TINT_THM_00060_jordan_decomposition μ.toSigned).2.1
    have hsc_int : ∀ (c : ℝ) (μ : TINT_DEF_00048_FiniteSignedSpace M),
        TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure μ.toSigned) f →
        TINT_DEF_00048_signedIntegral (smulFS c μ) f = c * TINT_DEF_00048_signedIntegral μ f := by
      intro c μ hfμ
      have hfp := l1Integrable_of_le (fun E _ => le_add_right _ _) hfμ
      have hfn := l1Integrable_of_le (fun E _ => le_add_left _ _) hfμ
      have hfp_m := (TINT_PRO_00030_algebra M hfμ.1 hfμ.1).2.2.2.2.1
      have hfn_m := (TINT_PRO_00030_algebra M hfμ.1 hfμ.1).2.2.2.2.2.1
      have hsm_int : ∀ (r : ℝ) (hr : 0 ≤ r) (σ : TINT_DEF_00020_Measure M),
          TINT_DEF_00028_L1Integrable σ f →
          TINT_DEF_00028_L1Integrable (smulMeasure r hr σ) f ∧
          TINT_DEF_00028_l1Integral (smulMeasure r hr σ) f = r * TINT_DEF_00028_l1Integral σ f := by
        intro r hr σ hfσ
        have h1 := nnIntegral_smulMeasure r hr σ hfp_m
        have h2 := nnIntegral_smulMeasure r hr σ hfn_m
        refine ⟨⟨hfσ.1, by rw [h1]; exact mul_lt_posInf (finite_lt_posInf _ _) hfσ.2.1,
                        by rw [h2]; exact mul_lt_posInf (finite_lt_posInf _ _) hfσ.2.2⟩, ?_⟩
        unfold TINT_DEF_00028_l1Integral
        rw [h1, h2, toReal_mul (finite_lt_posInf _ _) hfσ.2.1,
            toReal_mul (finite_lt_posInf _ _) hfσ.2.2, toReal_finite, mul_sub]
      have hadd_f : ∀ (σ₁ σ₂ : TINT_DEF_00020_Measure M),
          TINT_DEF_00028_L1Integrable σ₁ f → TINT_DEF_00028_L1Integrable σ₂ f →
          TINT_DEF_00028_L1Integrable (addMeasure σ₁ σ₂) f := fun σ₁ σ₂ h1 h2 =>
        ⟨h1.1, by rw [nnIntegral_addMeasure σ₁ σ₂ hfp_m]; exact add_lt_posInf h1.2.1 h2.2.1,
               by rw [nnIntegral_addMeasure σ₁ σ₂ hfn_m]; exact add_lt_posInf h1.2.2 h2.2.2⟩
      have hsm_le : ∀ E ∈ M.sets, TINT_DEF_00048_totalVarMeasure (smulFS c μ).toSigned E ≤
          finite |c| (abs_nonneg c) * TINT_DEF_00048_totalVarMeasure μ.toSigned E := by
        intro E hE
        rw [tv_eq_nnSup_real (smulFS c μ) hE]
        refine nnSup_le ?_; rintro _ ⟨m, P, hP, rfl⟩
        have hseq : ∑ i : Fin m, |fval (smulFS c μ) (P i)| = |c| * ∑ i : Fin m, |fval μ (P i)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => abs_mul _ _
        rw [hseq]
        have heq_mul : ofReal (|c| * ∑ i : Fin m, |fval μ (P i)|) =
            finite |c| (abs_nonneg c) * ofReal (∑ i : Fin m, |fval μ (P i)|) := by
          rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]; rfl
        rw [heq_mul]
        exact mul_le_mul' (le_refl _) (by rw [tv_eq_nnSup_real μ hE]; exact le_nnSup ⟨m, P, hP, rfl⟩)
      have hf_sm : TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure (smulFS c μ).toSigned) f :=
        l1Integrable_of_le hsm_le (hsm_int |c| (abs_nonneg c) _ hfμ).1
      have hfp_sm := l1Integrable_of_le (fun E _ => le_add_right _ _) hf_sm
      have hfn_sm := l1Integrable_of_le (fun E _ => le_add_left _ _) hf_sm
      have hmeas_eq_of_fval : ∀ {σ₁ σ₂ : TINT_DEF_00020_Measure M},
          TINT_DEF_00020_IsFinite σ₁ → TINT_DEF_00020_IsFinite σ₂ →
          (∀ E ∈ M.sets, σ₁ E = σ₂ E) →
          TINT_DEF_00028_L1Integrable σ₁ f →
          TINT_DEF_00028_l1Integral σ₁ f = TINT_DEF_00028_l1Integral σ₂ f := by
        intro σ₁ σ₂ _ _ heq _
        have hnn_eq : ∀ {g : X → TINT_DEF_00015_NNExtReal},
            TINT_DEF_00026_nnIntegral σ₁ g = TINT_DEF_00026_nnIntegral σ₂ g := fun {g} => by
          unfold TINT_DEF_00026_nnIntegral
          congr 1; ext t; simp only [Set.mem_setOf_eq]
          constructor <;> rintro ⟨s, hs, rfl⟩ <;> refine ⟨s, hs, ?_⟩ <;>
            exact Finset.sum_congr rfl fun c' _ => by
              rw [heq (s.fiber c') (s.fiber_measurable c')]
        unfold TINT_DEF_00028_l1Integral; rw [hnn_eq, hnn_eq]
      rcases le_or_gt 0 c with hc0 | hc0
      · have hsm_p := hsm_int c hc0 _ hfp
        have hsm_n := hsm_int c hc0 _ hfn
        have h_add_eq : ∀ E ∈ M.sets,
            addMeasure (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned)
              (smulMeasure c hc0 (TINT_DEF_00048_negVarMeasure μ.toSigned)) E =
            addMeasure (smulMeasure c hc0 (TINT_DEF_00048_posVarMeasure μ.toSigned))
              (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned) E := by
          intro E hE
          have h1 := (TINT_THM_00060_jordan_decomposition (smulFS c μ).toSigned).2.2.1 E hE
          have h2 := (TINT_THM_00060_jordan_decomposition μ.toSigned).2.2.1 E hE
          rcases h1 with ⟨_, hi⟩ | ⟨p1, n1, hp1, hn1, hp1e, hn1e, h1e⟩
          · rw [fval_spec (smulFS c μ) E] at hi; cases hi
          rcases h2 with ⟨_, hi⟩ | ⟨p2, n2, hp2, hn2, hp2e, hn2e, h2e⟩
          · rw [fval_spec μ E] at hi; cases hi
          change TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned E +
                 finite c hc0 * TINT_DEF_00048_negVarMeasure μ.toSigned E =
                 finite c hc0 * TINT_DEF_00048_posVarMeasure μ.toSigned E +
                 TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned E
          rw [hp1e, hn1e, hp2e, hn2e]
          have hsub : p1 - n1 = c * (p2 - n2) := by
            have hsm : fval (smulFS c μ) E = c * fval μ E := rfl
            rw [fval_spec (smulFS c μ) E] at h1e; rw [fval_spec μ E] at h2e
            have e1 := TINT_DEF_00015_ExtReal.finite.inj h1e
            have e2 := TINT_DEF_00015_ExtReal.finite.inj h2e
            rw [← e1, ← e2, hsm]
          show finite (p1 + c * n2) _ = finite (c * p2 + n1) _
          congr 1; linarith
        have hLHS := hadd_f _ _ hfp_sm hsm_n.1
        have heq_int := hmeas_eq_of_fval
          (by show TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned Set.univ +
                finite c hc0 * TINT_DEF_00048_negVarMeasure μ.toSigned Set.univ < posInf
              exact add_lt_posInf (hpos_m _) (mul_lt_posInf (finite_lt_posInf _ _) (hneg_m _)))
          (by show finite c hc0 * TINT_DEF_00048_posVarMeasure μ.toSigned Set.univ +
                TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned Set.univ < posInf
              exact add_lt_posInf (mul_lt_posInf (finite_lt_posInf _ _) (hpos_m _)) (hneg_m _))
          h_add_eq hLHS
        have hL_p : (TINT_DEF_00026_nnIntegral (addMeasure (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned)
            (smulMeasure c hc0 (TINT_DEF_00048_negVarMeasure μ.toSigned))) (fun x => extPosPart (f x))).toReal =
            (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned) (fun x => extPosPart (f x))).toReal +
            c * (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure μ.toSigned) (fun x => extPosPart (f x))).toReal := by
          rw [nnIntegral_addMeasure _ _ hfp_m, nnIntegral_smulMeasure c hc0 _ hfp_m,
              toReal_add hfp_sm.2.1 (mul_lt_posInf (finite_lt_posInf _ _) hfn.2.1),
              toReal_mul (finite_lt_posInf _ _) hfn.2.1, toReal_finite]
        have hR_p : (TINT_DEF_00026_nnIntegral (addMeasure (smulMeasure c hc0 (TINT_DEF_00048_posVarMeasure μ.toSigned))
            (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned)) (fun x => extPosPart (f x))).toReal =
            c * (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure μ.toSigned) (fun x => extPosPart (f x))).toReal +
            (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned) (fun x => extPosPart (f x))).toReal := by
          rw [nnIntegral_addMeasure _ _ hfp_m, nnIntegral_smulMeasure c hc0 _ hfp_m,
              toReal_add (mul_lt_posInf (finite_lt_posInf _ _) hfp.2.1) hfn_sm.2.1,
              toReal_mul (finite_lt_posInf _ _) hfp.2.1, toReal_finite]
        have hL_n : (TINT_DEF_00026_nnIntegral (addMeasure (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned)
            (smulMeasure c hc0 (TINT_DEF_00048_negVarMeasure μ.toSigned))) (fun x => extNegPart (f x))).toReal =
            (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned) (fun x => extNegPart (f x))).toReal +
            c * (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure μ.toSigned) (fun x => extNegPart (f x))).toReal := by
          rw [nnIntegral_addMeasure _ _ hfn_m, nnIntegral_smulMeasure c hc0 _ hfn_m,
              toReal_add hfp_sm.2.2 (mul_lt_posInf (finite_lt_posInf _ _) hfn.2.2),
              toReal_mul (finite_lt_posInf _ _) hfn.2.2, toReal_finite]
        have hR_n : (TINT_DEF_00026_nnIntegral (addMeasure (smulMeasure c hc0 (TINT_DEF_00048_posVarMeasure μ.toSigned))
            (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned)) (fun x => extNegPart (f x))).toReal =
            c * (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure μ.toSigned) (fun x => extNegPart (f x))).toReal +
            (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned) (fun x => extNegPart (f x))).toReal := by
          rw [nnIntegral_addMeasure _ _ hfn_m, nnIntegral_smulMeasure c hc0 _ hfn_m,
              toReal_add (mul_lt_posInf (finite_lt_posInf _ _) hfp.2.2) hfn_sm.2.2,
              toReal_mul (finite_lt_posInf _ _) hfp.2.2, toReal_finite]
        -- Direct identity using hmeas_eq_of_fval on L1 integral
        have : TINT_DEF_00028_l1Integral (addMeasure (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned)
            (smulMeasure c hc0 (TINT_DEF_00048_negVarMeasure μ.toSigned))) f =
            TINT_DEF_00028_l1Integral (addMeasure (smulMeasure c hc0 (TINT_DEF_00048_posVarMeasure μ.toSigned))
            (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned)) f := heq_int
        unfold TINT_DEF_00048_signedIntegral TINT_DEF_00028_l1Integral at *
        linarith
      · have hnc : 0 ≤ -c := by linarith
        have hsm_p := hsm_int (-c) hnc _ hfp
        have hsm_n := hsm_int (-c) hnc _ hfn
        have h_add_eq : ∀ E ∈ M.sets,
            addMeasure (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned)
              (smulMeasure (-c) hnc (TINT_DEF_00048_posVarMeasure μ.toSigned)) E =
            addMeasure (smulMeasure (-c) hnc (TINT_DEF_00048_negVarMeasure μ.toSigned))
              (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned) E := by
          intro E hE
          rcases (TINT_THM_00060_jordan_decomposition (smulFS c μ).toSigned).2.2.1 E hE with
            ⟨_, hi⟩ | ⟨p1, n1, hp1, hn1, hp1e, hn1e, h1e⟩
          · rw [fval_spec (smulFS c μ) E] at hi; cases hi
          rcases (TINT_THM_00060_jordan_decomposition μ.toSigned).2.2.1 E hE with
            ⟨_, hi⟩ | ⟨p2, n2, hp2, hn2, hp2e, hn2e, h2e⟩
          · rw [fval_spec μ E] at hi; cases hi
          change TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned E +
                 finite (-c) hnc * TINT_DEF_00048_posVarMeasure μ.toSigned E =
                 finite (-c) hnc * TINT_DEF_00048_negVarMeasure μ.toSigned E +
                 TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned E
          rw [hp1e, hn1e, hp2e, hn2e]
          have hsub : p1 - n1 = c * (p2 - n2) := by
            have hsm : fval (smulFS c μ) E = c * fval μ E := rfl
            rw [fval_spec (smulFS c μ) E] at h1e; rw [fval_spec μ E] at h2e
            have e1 := TINT_DEF_00015_ExtReal.finite.inj h1e
            have e2 := TINT_DEF_00015_ExtReal.finite.inj h2e
            rw [← e1, ← e2, hsm]
          show finite (p1 + (-c) * p2) _ = finite ((-c) * n2 + n1) _
          congr 1; linarith
        have hLHS := hadd_f _ _ hfp_sm hsm_p.1
        have heq_int := hmeas_eq_of_fval
          (by show TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned Set.univ +
                finite (-c) hnc * TINT_DEF_00048_posVarMeasure μ.toSigned Set.univ < posInf
              exact add_lt_posInf (hpos_m _) (mul_lt_posInf (finite_lt_posInf _ _) (hpos_m _)))
          (by show finite (-c) hnc * TINT_DEF_00048_negVarMeasure μ.toSigned Set.univ +
                TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned Set.univ < posInf
              exact add_lt_posInf (mul_lt_posInf (finite_lt_posInf _ _) (hneg_m _)) (hneg_m _))
          h_add_eq hLHS
        have hLp : (TINT_DEF_00026_nnIntegral (addMeasure (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned)
            (smulMeasure (-c) hnc (TINT_DEF_00048_posVarMeasure μ.toSigned))) (fun x => extPosPart (f x))).toReal =
            (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned) (fun x => extPosPart (f x))).toReal +
            (-c) * (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure μ.toSigned) (fun x => extPosPart (f x))).toReal := by
          rw [nnIntegral_addMeasure _ _ hfp_m, nnIntegral_smulMeasure (-c) hnc _ hfp_m,
              toReal_add hfp_sm.2.1 (mul_lt_posInf (finite_lt_posInf _ _) hfp.2.1),
              toReal_mul (finite_lt_posInf _ _) hfp.2.1, toReal_finite]
        have hRp : (TINT_DEF_00026_nnIntegral (addMeasure (smulMeasure (-c) hnc (TINT_DEF_00048_negVarMeasure μ.toSigned))
            (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned)) (fun x => extPosPart (f x))).toReal =
            (-c) * (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure μ.toSigned) (fun x => extPosPart (f x))).toReal +
            (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned) (fun x => extPosPart (f x))).toReal := by
          rw [nnIntegral_addMeasure _ _ hfp_m, nnIntegral_smulMeasure (-c) hnc _ hfp_m,
              toReal_add (mul_lt_posInf (finite_lt_posInf _ _) hfn.2.1) hfn_sm.2.1,
              toReal_mul (finite_lt_posInf _ _) hfn.2.1, toReal_finite]
        have hLn : (TINT_DEF_00026_nnIntegral (addMeasure (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned)
            (smulMeasure (-c) hnc (TINT_DEF_00048_posVarMeasure μ.toSigned))) (fun x => extNegPart (f x))).toReal =
            (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure (smulFS c μ).toSigned) (fun x => extNegPart (f x))).toReal +
            (-c) * (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure μ.toSigned) (fun x => extNegPart (f x))).toReal := by
          rw [nnIntegral_addMeasure _ _ hfn_m, nnIntegral_smulMeasure (-c) hnc _ hfn_m,
              toReal_add hfp_sm.2.2 (mul_lt_posInf (finite_lt_posInf _ _) hfp.2.2),
              toReal_mul (finite_lt_posInf _ _) hfp.2.2, toReal_finite]
        have hRn : (TINT_DEF_00026_nnIntegral (addMeasure (smulMeasure (-c) hnc (TINT_DEF_00048_negVarMeasure μ.toSigned))
            (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned)) (fun x => extNegPart (f x))).toReal =
            (-c) * (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure μ.toSigned) (fun x => extNegPart (f x))).toReal +
            (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure (smulFS c μ).toSigned) (fun x => extNegPart (f x))).toReal := by
          rw [nnIntegral_addMeasure _ _ hfn_m, nnIntegral_smulMeasure (-c) hnc _ hfn_m,
              toReal_add (mul_lt_posInf (finite_lt_posInf _ _) hfn.2.2) hfn_sm.2.2,
              toReal_mul (finite_lt_posInf _ _) hfn.2.2, toReal_finite]
        unfold TINT_DEF_00048_signedIntegral TINT_DEF_00028_l1Integral at *
        linarith
    have hadd_int : ∀ (μ₁ μ₂ : TINT_DEF_00048_FiniteSignedSpace M),
        TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure μ₁.toSigned) f →
        TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure μ₂.toSigned) f →
        TINT_DEF_00048_signedIntegral (addFS μ₁ μ₂) f =
          TINT_DEF_00048_signedIntegral μ₁ f + TINT_DEF_00048_signedIntegral μ₂ f := by
      intro μ₁ μ₂ h1 h2
      have hfp1 := l1Integrable_of_le (fun E _ => le_add_right _ _) h1
      have hfn1 := l1Integrable_of_le (fun E _ => le_add_left _ _) h1
      have hfp2 := l1Integrable_of_le (fun E _ => le_add_right _ _) h2
      have hfn2 := l1Integrable_of_le (fun E _ => le_add_left _ _) h2
      have hfp_m := (TINT_PRO_00030_algebra M h1.1 h1.1).2.2.2.2.1
      have hfn_m := (TINT_PRO_00030_algebra M h1.1 h1.1).2.2.2.2.2.1
      have hsum_le : ∀ E ∈ M.sets, TINT_DEF_00048_totalVarMeasure (addFS μ₁ μ₂).toSigned E ≤
          TINT_DEF_00048_totalVarMeasure μ₁.toSigned E + TINT_DEF_00048_totalVarMeasure μ₂.toSigned E := by
        intro E hE
        rw [tv_eq_nnSup_real (addFS μ₁ μ₂) hE]
        refine nnSup_le ?_; rintro _ ⟨m, P, hP, rfl⟩
        rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        calc finite (∑ i : Fin m, |fval μ₁ (P i) + fval μ₂ (P i)|) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            ≤ finite (∑ i : Fin m, (|fval μ₁ (P i)| + |fval μ₂ (P i)|)) (Finset.sum_nonneg fun _ _ => by positivity) :=
              show (∑ i : Fin m, |fval μ₁ (P i) + fval μ₂ (P i)|) ≤ _ from
                Finset.sum_le_sum fun _ _ => abs_add_le _ _
          _ = ofReal (∑ i : Fin m, |fval μ₁ (P i)|) + ofReal (∑ i : Fin m, |fval μ₂ (P i)|) := by
              rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
                  ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
              show finite (∑ i : Fin m, (|fval μ₁ (P i)| + |fval μ₂ (P i)|)) _ =
                   finite ((∑ i : Fin m, |fval μ₁ (P i)|) + ∑ i : Fin m, |fval μ₂ (P i)|) _
              congr 1; exact Finset.sum_add_distrib
          _ ≤ _ := add_le_add'
              (by rw [tv_eq_nnSup_real μ₁ hE]; exact le_nnSup ⟨m, P, hP, rfl⟩)
              (by rw [tv_eq_nnSup_real μ₂ hE]; exact le_nnSup ⟨m, P, hP, rfl⟩)
      have hf12 : TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure (addFS μ₁ μ₂).toSigned) f :=
        l1Integrable_of_le hsum_le
          ⟨h1.1, by rw [nnIntegral_addMeasure _ _ hfp_m]; exact add_lt_posInf h1.2.1 h2.2.1,
                 by rw [nnIntegral_addMeasure _ _ hfn_m]; exact add_lt_posInf h1.2.2 h2.2.2⟩
      have hfp12 := l1Integrable_of_le (fun E _ => le_add_right _ _) hf12
      have hfn12 := l1Integrable_of_le (fun E _ => le_add_left _ _) hf12
      have h_eq : ∀ E ∈ M.sets,
          addMeasure (TINT_DEF_00048_posVarMeasure (addFS μ₁ μ₂).toSigned)
            (addMeasure (TINT_DEF_00048_negVarMeasure μ₁.toSigned) (TINT_DEF_00048_negVarMeasure μ₂.toSigned)) E =
          addMeasure (addMeasure (TINT_DEF_00048_posVarMeasure μ₁.toSigned) (TINT_DEF_00048_posVarMeasure μ₂.toSigned))
            (TINT_DEF_00048_negVarMeasure (addFS μ₁ μ₂).toSigned) E := by
        intro E hE
        rcases (TINT_THM_00060_jordan_decomposition (addFS μ₁ μ₂).toSigned).2.2.1 E hE with
          ⟨_, hi⟩ | ⟨p12, n12, hp12, hn12, hp12e, hn12e, h12e⟩
        · rw [fval_spec (addFS μ₁ μ₂) E] at hi; cases hi
        rcases (TINT_THM_00060_jordan_decomposition μ₁.toSigned).2.2.1 E hE with
          ⟨_, hi⟩ | ⟨p1, n1, hp1, hn1, hp1e, hn1e, h1e⟩
        · rw [fval_spec μ₁ E] at hi; cases hi
        rcases (TINT_THM_00060_jordan_decomposition μ₂.toSigned).2.2.1 E hE with
          ⟨_, hi⟩ | ⟨p2, n2, hp2, hn2, hp2e, hn2e, h2e⟩
        · rw [fval_spec μ₂ E] at hi; cases hi
        change TINT_DEF_00048_posVarMeasure (addFS μ₁ μ₂).toSigned E +
               (TINT_DEF_00048_negVarMeasure μ₁.toSigned E + TINT_DEF_00048_negVarMeasure μ₂.toSigned E) =
               (TINT_DEF_00048_posVarMeasure μ₁.toSigned E + TINT_DEF_00048_posVarMeasure μ₂.toSigned E) +
               TINT_DEF_00048_negVarMeasure (addFS μ₁ μ₂).toSigned E
        rw [hp12e, hn12e, hp1e, hn1e, hp2e, hn2e]
        have hsub : p12 - n12 = (p1 - n1) + (p2 - n2) := by
          have ha : fval (addFS μ₁ μ₂) E = fval μ₁ E + fval μ₂ E := rfl
          rw [fval_spec (addFS μ₁ μ₂) E] at h12e; rw [fval_spec μ₁ E] at h1e; rw [fval_spec μ₂ E] at h2e
          linarith [TINT_DEF_00015_ExtReal.finite.inj h12e,
                    TINT_DEF_00015_ExtReal.finite.inj h1e,
                    TINT_DEF_00015_ExtReal.finite.inj h2e]
        show finite (p12 + (n1 + n2)) _ = finite ((p1 + p2) + n12) _
        congr 1; linarith
      have hnn_eq : ∀ {g : X → TINT_DEF_00015_NNExtReal},
          TINT_DEF_00026_nnIntegral
            (addMeasure (TINT_DEF_00048_posVarMeasure (addFS μ₁ μ₂).toSigned)
              (addMeasure (TINT_DEF_00048_negVarMeasure μ₁.toSigned) (TINT_DEF_00048_negVarMeasure μ₂.toSigned))) g =
          TINT_DEF_00026_nnIntegral
            (addMeasure (addMeasure (TINT_DEF_00048_posVarMeasure μ₁.toSigned) (TINT_DEF_00048_posVarMeasure μ₂.toSigned))
              (TINT_DEF_00048_negVarMeasure (addFS μ₁ μ₂).toSigned)) g := fun {g} => by
        unfold TINT_DEF_00026_nnIntegral
        congr 1; ext t; simp only [Set.mem_setOf_eq]
        constructor <;> rintro ⟨s, hs, rfl⟩ <;> refine ⟨s, hs, ?_⟩ <;>
          exact Finset.sum_congr rfl fun c' _ => by rw [h_eq (s.fiber c') (s.fiber_measurable c')]
      have hp_eq := congrArg toReal (hnn_eq (g := fun x => extPosPart (f x)))
      have hn_eq := congrArg toReal (hnn_eq (g := fun x => extNegPart (f x)))
      rw [nnIntegral_addMeasure _ _ hfp_m, nnIntegral_addMeasure _ _ hfp_m,
          nnIntegral_addMeasure _ _ hfp_m, nnIntegral_addMeasure _ _ hfp_m,
          toReal_add hfp12.2.1 (add_lt_posInf hfn1.2.1 hfn2.2.1),
          toReal_add hfn1.2.1 hfn2.2.1,
          toReal_add (add_lt_posInf hfp1.2.1 hfp2.2.1) hfn12.2.1,
          toReal_add hfp1.2.1 hfp2.2.1] at hp_eq
      rw [nnIntegral_addMeasure _ _ hfn_m, nnIntegral_addMeasure _ _ hfn_m,
          nnIntegral_addMeasure _ _ hfn_m, nnIntegral_addMeasure _ _ hfn_m,
          toReal_add hfp12.2.2 (add_lt_posInf hfn1.2.2 hfn2.2.2),
          toReal_add hfn1.2.2 hfn2.2.2,
          toReal_add (add_lt_posInf hfp1.2.2 hfp2.2.2) hfn12.2.2,
          toReal_add hfp1.2.2 hfp2.2.2] at hn_eq
      unfold TINT_DEF_00048_signedIntegral TINT_DEF_00028_l1Integral
      linarith
    have hsm1_int : TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure (smulFS α ν₁).toSigned) f := by
      have hfp_m := (TINT_PRO_00030_algebra M hf1.1 hf1.1).2.2.2.2.1
      have hfn_m := (TINT_PRO_00030_algebra M hf1.1 hf1.1).2.2.2.2.2.1
      refine l1Integrable_of_le (fun E hE => ?_)
        ⟨hf1.1, by rw [nnIntegral_smulMeasure |α| (abs_nonneg α) _ hfp_m]; exact mul_lt_posInf (finite_lt_posInf _ _) hf1.2.1,
                by rw [nnIntegral_smulMeasure |α| (abs_nonneg α) _ hfn_m]; exact mul_lt_posInf (finite_lt_posInf _ _) hf1.2.2⟩
      rw [tv_eq_nnSup_real (smulFS α ν₁) hE]
      refine nnSup_le ?_; rintro _ ⟨m, P, hP, rfl⟩
      have hseq : ∑ i : Fin m, |fval (smulFS α ν₁) (P i)| = |α| * ∑ i : Fin m, |fval ν₁ (P i)| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => abs_mul _ _
      rw [hseq]
      have heq_mul : ofReal (|α| * ∑ i : Fin m, |fval ν₁ (P i)|) =
          finite |α| (abs_nonneg α) * ofReal (∑ i : Fin m, |fval ν₁ (P i)|) := by
        rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]; rfl
      rw [heq_mul]
      exact mul_le_mul' (le_refl _) (by rw [tv_eq_nnSup_real ν₁ hE]; exact le_nnSup ⟨m, P, hP, rfl⟩)
    have hsm2_int : TINT_DEF_00028_L1Integrable (TINT_DEF_00048_totalVarMeasure (smulFS β ν₂).toSigned) f := by
      have hfp_m := (TINT_PRO_00030_algebra M hf2.1 hf2.1).2.2.2.2.1
      have hfn_m := (TINT_PRO_00030_algebra M hf2.1 hf2.1).2.2.2.2.2.1
      refine l1Integrable_of_le (fun E hE => ?_)
        ⟨hf2.1, by rw [nnIntegral_smulMeasure |β| (abs_nonneg β) _ hfp_m]; exact mul_lt_posInf (finite_lt_posInf _ _) hf2.2.1,
                by rw [nnIntegral_smulMeasure |β| (abs_nonneg β) _ hfn_m]; exact mul_lt_posInf (finite_lt_posInf _ _) hf2.2.2⟩
      rw [tv_eq_nnSup_real (smulFS β ν₂) hE]
      refine nnSup_le ?_; rintro _ ⟨m, P, hP, rfl⟩
      have hseq : ∑ i : Fin m, |fval (smulFS β ν₂) (P i)| = |β| * ∑ i : Fin m, |fval ν₂ (P i)| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => abs_mul _ _
      rw [hseq]
      have heq_mul : ofReal (|β| * ∑ i : Fin m, |fval ν₂ (P i)|) =
          finite |β| (abs_nonneg β) * ofReal (∑ i : Fin m, |fval ν₂ (P i)|) := by
        rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]; rfl
      rw [heq_mul]
      exact mul_le_mul' (le_refl _) (by rw [tv_eq_nnSup_real ν₂ hE]; exact le_nnSup ⟨m, P, hP, rfl⟩)
    rw [hadd_int (smulFS α ν₁) (smulFS β ν₂) hsm1_int hsm2_int, hsc_int α ν₁ hf1, hsc_int β ν₂ hf2]
  · intro ν f hf
    have hfp := l1Integrable_of_le (fun E _ => le_add_right _ _) hf
    have hfn := l1Integrable_of_le (fun E _ => le_add_left _ _) hf
    have htp := (TINT_PRO_00033_mono_and_triangle _ hfp hfp).2
    have htn := (TINT_PRO_00033_mono_and_triangle _ hfn hfn).2
    have habs_m : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (f x)) :=
      (TINT_PRO_00030_algebra M hf.1 hf.1).2.2.2.1
    have habs_fin : TINT_DEF_00026_nnIntegral (TINT_DEF_00048_totalVarMeasure ν.toSigned)
        (fun x => extAbs (f x)) < posInf :=
      ((TINT_DEF_00028_l1Integrable_iff_abs _ f).mp hf).2
    have habs_p_fin : TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure ν.toSigned)
        (fun x => extAbs (f x)) < posInf :=
      ((TINT_DEF_00028_l1Integrable_iff_abs _ f).mp hfp).2
    have habs_n_fin : TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure ν.toSigned)
        (fun x => extAbs (f x)) < posInf :=
      ((TINT_DEF_00028_l1Integrable_iff_abs _ f).mp hfn).2
    calc |TINT_DEF_00048_signedIntegral ν f|
        ≤ |TINT_DEF_00028_l1Integral (TINT_DEF_00048_posVarMeasure ν.toSigned) f| +
          |TINT_DEF_00028_l1Integral (TINT_DEF_00048_negVarMeasure ν.toSigned) f| :=
          abs_sub _ _
      _ ≤ (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_posVarMeasure ν.toSigned) (fun x => extAbs (f x))).toReal +
          (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_negVarMeasure ν.toSigned) (fun x => extAbs (f x))).toReal :=
          add_le_add htp htn
      _ = (TINT_DEF_00026_nnIntegral (TINT_DEF_00048_totalVarMeasure ν.toSigned) (fun x => extAbs (f x))).toReal := by
          rw [show TINT_DEF_00048_totalVarMeasure ν.toSigned =
            addMeasure (TINT_DEF_00048_posVarMeasure ν.toSigned) (TINT_DEF_00048_negVarMeasure ν.toSigned) from rfl,
            nnIntegral_addMeasure _ _ habs_m, toReal_add habs_p_fin habs_n_fin]

/-! ### `TINT-PRO-00054` (Parte 3): Medidas complejas y su variación total `|λ|` -/

/-- `TINT-PRO-00054` (Parte 3a): Medida compleja `λ = ν₁ + i ν₂` representada como par de
medidas con signo finitas en `M(X, ℳ)`. -/
structure TINT_PRO_00054_ComplexMeasure {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) where
  re : TINT_DEF_00048_FiniteSignedSpace M
  im : TINT_DEF_00048_FiniteSignedSpace M

/-- Módulo euclidiano `|λ(E)| = √(ν₁(E)² + ν₂(E)²)`. -/
noncomputable def complexMod {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_PRO_00054_ComplexMeasure M) (E : Set X) : ℝ :=
  Real.sqrt (fval μ.re E ^ 2 + fval μ.im E ^ 2)

/-- `TINT-PRO-00054` (Parte 3b): Variación total `|λ|(E)` como supremo sobre particiones medibles finitas. -/
noncomputable def TINT_PRO_00054_complexTotalVar {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_PRO_00054_ComplexMeasure M) (E : Set X) : TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnSup { s | ∃ (m : ℕ) (P : Fin m → Set X),
    IsFiniteMeasPartition M E m P ∧ s = ofReal (∑ i : Fin m, complexMod μ (P i)) }

private lemma sqrt_sq_add_le_sum (s : Finset ℕ) (a b : ℕ → ℝ) :
    Real.sqrt ((∑ n ∈ s, a n) ^ 2 + (∑ n ∈ s, b n) ^ 2) ≤
      ∑ n ∈ s, Real.sqrt (a n ^ 2 + b n ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add_right ih _)
    have h1 : 0 ≤ Real.sqrt (a i ^ 2 + b i ^ 2) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt ((∑ n ∈ s, a n) ^ 2 + (∑ n ∈ s, b n) ^ 2) := Real.sqrt_nonneg _
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hcs : a i * (∑ n ∈ s, a n) + b i * (∑ n ∈ s, b n) ≤
        Real.sqrt (a i ^ 2 + b i ^ 2) * Real.sqrt ((∑ n ∈ s, a n) ^ 2 + (∑ n ∈ s, b n) ^ 2) := by
      have hsq : (a i * (∑ n ∈ s, a n) + b i * (∑ n ∈ s, b n)) ^ 2 ≤
          (a i ^ 2 + b i ^ 2) * ((∑ n ∈ s, a n) ^ 2 + (∑ n ∈ s, b n) ^ 2) := by
        nlinarith [sq_nonneg (a i * ∑ n ∈ s, b n - b i * ∑ n ∈ s, a n)]
      have hsr : Real.sqrt ((a i * ∑ n ∈ s, a n + b i * ∑ n ∈ s, b n) ^ 2) ≤
          Real.sqrt ((a i ^ 2 + b i ^ 2) * ((∑ n ∈ s, a n) ^ 2 + (∑ n ∈ s, b n) ^ 2)) :=
        Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at hsr
      exact le_trans (le_abs_self _) hsr
    nlinarith [Real.sq_sqrt (show 0 ≤ a i ^ 2 + b i ^ 2 by positivity),
               Real.sq_sqrt (show 0 ≤ (∑ n ∈ s, a n) ^ 2 + (∑ n ∈ s, b n) ^ 2 by positivity)]

/-- `TINT-PRO-00054` (Parte 3c): `|λ|` es una medida positiva finita que satisface
`max (|ν₁| E) (|ν₂| E) ≤ |λ| E ≤ |ν₁| E + |ν₂| E`. -/
theorem TINT_PRO_00054_complexTotalVar_measure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_PRO_00054_ComplexMeasure M) :
    ∃ (lamVar : TINT_DEF_00020_Measure M),
      (∀ E ∈ M.sets, lamVar E = TINT_PRO_00054_complexTotalVar μ E) ∧
      TINT_DEF_00020_IsFinite lamVar ∧
      (∀ E ∈ M.sets,
        max (TINT_DEF_00048_totalVarMeasure μ.re.toSigned E)
            (TINT_DEF_00048_totalVarMeasure μ.im.toSigned E) ≤ lamVar E ∧
        lamVar E ≤ TINT_DEF_00048_totalVarMeasure μ.re.toSigned E +
            TINT_DEF_00048_totalVarMeasure μ.im.toSigned E) := by
  have hbounds : ∀ E ∈ M.sets,
      max (TINT_DEF_00048_totalVarMeasure μ.re.toSigned E)
          (TINT_DEF_00048_totalVarMeasure μ.im.toSigned E) ≤ TINT_PRO_00054_complexTotalVar μ E ∧
      TINT_PRO_00054_complexTotalVar μ E ≤
        TINT_DEF_00048_totalVarMeasure μ.re.toSigned E +
          TINT_DEF_00048_totalVarMeasure μ.im.toSigned E := by
    intro E hE
    constructor
    · refine max_le ?_ ?_
      · rw [tv_eq_nnSup_real μ.re hE]
        refine nnSup_le ?_; rintro _ ⟨m, P, hP, rfl⟩
        refine le_trans ?_ (le_nnSup ⟨m, P, hP, rfl⟩)
        rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
            ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _)]
        exact Finset.sum_le_sum fun i _ => by
          change |fval μ.re (P i)| ≤ Real.sqrt (fval μ.re (P i) ^ 2 + fval μ.im (P i) ^ 2)
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (fval μ.im (P i))])
      · rw [tv_eq_nnSup_real μ.im hE]
        refine nnSup_le ?_; rintro _ ⟨m, P, hP, rfl⟩
        refine le_trans ?_ (le_nnSup ⟨m, P, hP, rfl⟩)
        rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
            ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _)]
        exact Finset.sum_le_sum fun i _ => by
          change |fval μ.im (P i)| ≤ Real.sqrt (fval μ.re (P i) ^ 2 + fval μ.im (P i) ^ 2)
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (fval μ.re (P i))])
    · refine nnSup_le ?_; rintro _ ⟨m, P, hP, rfl⟩
      rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _)]
      have hle_sum : ∑ i : Fin m, complexMod μ (P i) ≤
          (∑ i : Fin m, |fval μ.re (P i)|) + ∑ i : Fin m, |fval μ.im (P i)| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [sq_abs (fval μ.re (P i)), sq_abs (fval μ.im (P i)),
                   abs_nonneg (fval μ.re (P i)), abs_nonneg (fval μ.im (P i))]
      have hfin_le : finite (∑ i : Fin m, complexMod μ (P i))
            (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) ≤
          ofReal (∑ i : Fin m, |fval μ.re (P i)|) + ofReal (∑ i : Fin m, |fval μ.im (P i)|) := by
        rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
            ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        exact hle_sum
      exact le_trans hfin_le (add_le_add'
        (by rw [tv_eq_nnSup_real μ.re hE]; exact le_nnSup ⟨m, P, hP, rfl⟩)
        (by rw [tv_eq_nnSup_real μ.im hE]; exact le_nnSup ⟨m, P, hP, rfl⟩))
  have hfin_val : ∀ E ∈ M.sets, TINT_PRO_00054_complexTotalVar μ E < posInf := fun E hE => by
    refine lt_of_le_of_lt (hbounds E hE).2 (add_lt_posInf ?_ ?_)
    · exact lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hE M.univ_mem (Set.subset_univ _)).2.1
        ((TINT_THM_00060_jordan_decomposition μ.re.toSigned).2.2.2.2.1.mp μ.re.isFinite)
    · exact lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff _ hE M.univ_mem (Set.subset_univ _)).2.1
        ((TINT_THM_00060_jordan_decomposition μ.im.toSigned).2.2.2.2.1.mp μ.im.isFinite)
  let lamVar : TINT_DEF_00020_Measure M := {
    toFun := fun E => by classical exact if E ∈ M.sets then TINT_PRO_00054_complexTotalVar μ E else 0
    empty := by
      simp only [if_pos M.empty_mem]
      refine le_antisymm (nnSup_le ?_) (zero_le _)
      rintro _ ⟨m, P, ⟨_, _, hPU⟩, rfl⟩
      have h0 : ∀ i : Fin m, P i = ∅ := fun i =>
        Set.subset_empty_iff.mp (hPU ▸ Set.subset_iUnion P i)
      simp [h0, complexMod, fval_empty, zero_def]
    iUnion_disjoint := fun D hD hd => by
      have hU_mem : (⋃ n, D n) ∈ M.sets := M.iUnion_mem D hD
      simp only [if_pos hU_mem, if_pos (hD _)]
      refine le_antisymm ?_ ?_
      · -- Subaditividad numerable: |λ|(⋃ D_n) ≤ ∑_n |λ|(D_n)
        refine nnSup_le ?_; rintro _ ⟨m, P, ⟨hPm, hPd, hPU⟩, rfl⟩
        have hterm : ∀ i : Fin m,
            complexMod μ (P i) ≤ ∑' n : ℕ, complexMod μ (P i ∩ D n) := by
          intro i
          have hPi_eq : (⋃ n, P i ∩ D n) = P i := by
            rw [← Set.inter_iUnion, ← hPU, Set.inter_eq_left.mpr (Set.subset_iUnion P i)]
          have hPi_mem : ∀ n, P i ∩ D n ∈ M.sets := fun n => M.inter_mem (hPm i) (hD n)
          have hPi_disj : Pairwise (Disjoint on fun n => P i ∩ D n) := fun a b hab =>
            (hd hab).mono Set.inter_subset_right Set.inter_subset_right
          obtain ⟨h1a, h1s⟩ := fval_sigma_add μ.re (fun n => P i ∩ D n) hPi_mem hPi_disj
          obtain ⟨h2a, h2s⟩ := fval_sigma_add μ.im (fun n => P i ∩ D n) hPi_mem hPi_disj
          rw [hPi_eq] at h1s h2s
          have hcm_sum : Summable (fun n => complexMod μ (P i ∩ D n)) := by
            refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun n => ?_) (h1a.add h2a)
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            nlinarith [sq_abs (fval μ.re (P i ∩ D n)), sq_abs (fval μ.im (P i ∩ D n)),
                       abs_nonneg (fval μ.re (P i ∩ D n)), abs_nonneg (fval μ.im (P i ∩ D n))]
          have htL : Tendsto (fun N => Real.sqrt
              ((∑ n ∈ Finset.range N, fval μ.re (P i ∩ D n)) ^ 2 +
               (∑ n ∈ Finset.range N, fval μ.im (P i ∩ D n)) ^ 2)) atTop
              (nhds (complexMod μ (P i))) :=
            ((h1s.tendsto_sum_nat.pow 2).add (h2s.tendsto_sum_nat.pow 2)).sqrt
          exact le_of_tendsto_of_tendsto htL hcm_sum.hasSum.tendsto_sum_nat
            (Eventually.of_forall fun N => sqrt_sq_add_le_sum (Finset.range N) _ _)
        have hcm_summ : ∀ i : Fin m, Summable (fun n => complexMod μ (P i ∩ D n)) := by
          intro i
          have hPi_mem : ∀ n, P i ∩ D n ∈ M.sets := fun n => M.inter_mem (hPm i) (hD n)
          have hPi_disj : Pairwise (Disjoint on fun n => P i ∩ D n) := fun a b hab =>
            (hd hab).mono Set.inter_subset_right Set.inter_subset_right
          obtain ⟨h1a, _⟩ := fval_sigma_add μ.re (fun n => P i ∩ D n) hPi_mem hPi_disj
          obtain ⟨h2a, _⟩ := fval_sigma_add μ.im (fun n => P i ∩ D n) hPi_mem hPi_disj
          refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun n => ?_) (h1a.add h2a)
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          nlinarith [sq_abs (fval μ.re (P i ∩ D n)), sq_abs (fval μ.im (P i ∩ D n)),
                     abs_nonneg (fval μ.re (P i ∩ D n)), abs_nonneg (fval μ.im (P i ∩ D n))]
        have hsum_le : ∑ i : Fin m, complexMod μ (P i) ≤
            ∑' n : ℕ, ∑ i : Fin m, complexMod μ (P i ∩ D n) := by
          calc ∑ i : Fin m, complexMod μ (P i)
              ≤ ∑ i : Fin m, ∑' n : ℕ, complexMod μ (P i ∩ D n) :=
                Finset.sum_le_sum fun i _ => hterm i
            _ = ∑' n : ℕ, ∑ i : Fin m, complexMod μ (P i ∩ D n) :=
                (Summable.tsum_finsetSum fun i _ => hcm_summ i).symm
        have htot_sum : Summable (fun n => ∑ i : Fin m, complexMod μ (P i ∩ D n)) :=
          summable_sum fun i _ => hcm_summ i
        calc ofReal (∑ i : Fin m, complexMod μ (P i))
            ≤ finite (∑' n : ℕ, ∑ i : Fin m, complexMod μ (P i ∩ D n))
                (tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _) := by
              rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _)]
              exact hsum_le
          _ = TINT_DEF_00016_extSeries (fun n =>
                finite (∑ i : Fin m, complexMod μ (P i ∩ D n))
                  (Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _)) :=
              (extSeries_of_hasSum_nonneg
                (fun _ => Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _)
                htot_sum.hasSum).symm
          _ ≤ TINT_DEF_00016_extSeries (fun n => TINT_PRO_00054_complexTotalVar μ (D n)) := by
              refine TINT_THM_00022_mono fun n => ?_
              have hpart_n : IsFiniteMeasPartition M (D n) m (fun i => P i ∩ D n) :=
                ⟨fun i => M.inter_mem (hPm i) (hD n),
                 fun a b hab => (hPd hab).mono Set.inter_subset_left Set.inter_subset_left,
                 by rw [← Set.iUnion_inter, hPU, Set.inter_eq_right.mpr (Set.subset_iUnion D n)]⟩
              have hnn := le_nnSup (A := { s | ∃ (k : ℕ) (Q : Fin k → Set X),
                IsFiniteMeasPartition M (D n) k Q ∧ s = ofReal (∑ i : Fin k, complexMod μ (Q i)) })
                ⟨m, fun i => P i ∩ D n, hpart_n, rfl⟩
              rwa [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _)] at hnn
      · -- Superaditividad numerable: ∑_n |λ|(D_n) ≤ |λ|(⋃ D_n)
        refine nnSup_le ?_; rintro _ ⟨N, rfl⟩
        unfold TINT_DEF_00016_partialSum
        have hpart_fin : ∀ n : ℕ, ∃ (L : ℝ) (hL : 0 ≤ L), TINT_PRO_00054_complexTotalVar μ (D n) = finite L hL :=
          fun n => (lt_posInf_iff_exists_finite _).mp (hfin_val (D n) (hD n))
        choose Ln hLn_nn hLn_eq using hpart_fin
        have hU_fin : ∃ (LU : ℝ) (hLU : 0 ≤ LU), TINT_PRO_00054_complexTotalVar μ (⋃ n, D n) = finite LU hLU :=
          (lt_posInf_iff_exists_finite _).mp (hfin_val (⋃ n, D n) hU_mem)
        obtain ⟨LU, hLU_nn, hLU_eq⟩ := hU_fin
        have hsum_L : ∑ n ∈ Finset.range (N + 1), TINT_PRO_00054_complexTotalVar μ (D n) =
            finite (∑ n ∈ Finset.range (N + 1), Ln n) (Finset.sum_nonneg fun n _ => hLn_nn n) := by
          trans ∑ n ∈ Finset.range (N + 1), ofReal (Ln n)
          · exact Finset.sum_congr rfl fun n _ => by rw [hLn_eq n, ofReal_of_nonneg (hLn_nn n)]
          · rw [finset_sum_finite_eq _ _ (fun n _ => hLn_nn n),
                ofReal_of_nonneg (Finset.sum_nonneg fun n _ => hLn_nn n)]
        rw [hsum_L, hLU_eq]
        show ∑ n ∈ Finset.range (N + 1), Ln n ≤ LU
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hεn : 0 < ε / (N + 1 : ℝ) := by positivity
        have hex_p : ∀ n : ℕ, ∃ (m : ℕ) (P : Fin m → Set X),
            IsFiniteMeasPartition M (D n) m P ∧
            Ln n - ε / (N + 1 : ℝ) < ∑ i : Fin m, complexMod μ (P i) := by
          intro n
          by_contra hc; push Not at hc
          have hub : TINT_PRO_00054_complexTotalVar μ (D n) ≤
              ofReal (Ln n - ε / (N + 1 : ℝ)) := by
            refine nnSup_le ?_; rintro _ ⟨m, P, hP, rfl⟩
            have hsum_nn : 0 ≤ ∑ i : Fin m, complexMod μ (P i) :=
              Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _
            have hreal : ofReal (Ln n - ε / (N + 1 : ℝ)) =
                finite (max (Ln n - ε / (N + 1 : ℝ)) 0) (le_max_right _ _) := rfl
            rw [ofReal_of_nonneg hsum_nn, hreal]
            show ∑ i : Fin m, complexMod μ (P i) ≤ max (Ln n - ε / (N + 1 : ℝ)) 0
            exact le_trans (hc m P hP) (le_max_left _ _)
          rw [hLn_eq n] at hub
          have hreal : ofReal (Ln n - ε / (N + 1 : ℝ)) =
              finite (max (Ln n - ε / (N + 1 : ℝ)) 0) (le_max_right _ _) := rfl
          rw [hreal] at hub
          have hle_max : Ln n ≤ max (Ln n - ε / (N + 1 : ℝ)) 0 := hub
          have hmax : max (Ln n - ε / (N + 1 : ℝ)) 0 < Ln n := by
            rw [max_lt_iff]
            exact ⟨by linarith, by
              by_cases hz : Ln n = 0
              · exfalso
                have h1 := hc 1 (fun _ => D n) ⟨fun _ => hD n, fun a b hab => False.elim (hab (Subsingleton.elim a b)), by ext x; simp⟩
                have h0_le : 0 ≤ ∑ i : Fin 1, complexMod μ (D n) :=
                  Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _
                rw [hz] at h1; linarith
              · exact lt_of_le_of_ne (hLn_nn n) (Ne.symm hz)⟩
          linarith
        -- Build combined finite measurable partition of ⋃ n, D n
        choose mn Pn hPn hPn_gt using hex_p
        let tail : Set X := (⋃ n, D n) \ ⋃ n ∈ Finset.range (N + 1), D n
        have htail_mem : tail ∈ M.sets := by
          refine M.sdiff_mem hU_mem ?_
          have : (⋃ n ∈ Finset.range (N + 1), D n) = ⋃ j : ℕ, if j < N + 1 then D j else ∅ := by
            ext x; simp only [Set.mem_iUnion, Finset.mem_range]
            constructor
            · rintro ⟨j, hj, hx⟩; exact ⟨j, by rw [if_pos hj]; exact hx⟩
            · rintro ⟨j, hx⟩; by_cases hj : j < N + 1
              · rw [if_pos hj] at hx; exact ⟨j, hj, hx⟩
              · rw [if_neg hj] at hx; exact False.elim hx
          rw [this]; exact M.iUnion_mem _ fun j => by split_ifs; exact hD j; exact M.empty_mem
        let e : Fin (Fintype.card (Σ n : Fin (N + 1), Fin (mn n.val))) ≃ (Σ n : Fin (N + 1), Fin (mn n.val)) :=
          (Fintype.equivFin _).symm
        let Q : Fin (Fintype.card (Σ n : Fin (N + 1), Fin (mn n.val)) + 1) → Set X := fun k =>
          if h : k.val < Fintype.card (Σ n : Fin (N + 1), Fin (mn n.val)) then
            let p := e ⟨k.val, h⟩
            Pn p.1.val p.2
          else tail
        have hQ_part : IsFiniteMeasPartition M (⋃ n, D n) _ Q := by
          refine ⟨fun k => by dsimp only [Q]; split_ifs with h; exact (hPn _).1 _; exact htail_mem,
            fun k1 k2 hk => ?_, ?_⟩
          · dsimp only [Function.onFun, Q]
            split_ifs with h1 h2 h2
            · have hne : e ⟨k1.val, h1⟩ ≠ e ⟨k2.val, h2⟩ := fun heq => by
                have hfin : (⟨k1.val, h1⟩ : Fin (Fintype.card _)) = ⟨k2.val, h2⟩ := e.injective heq
                exact hk (Fin.ext (by simpa using congrArg Fin.val hfin))
              by_cases hn : (e ⟨k1.val, h1⟩).1 = (e ⟨k2.val, h2⟩).1
              · rcases h1e : e ⟨k1.val, h1⟩ with ⟨n1, i1⟩
                rcases h2e : e ⟨k2.val, h2⟩ with ⟨n2, i2⟩
                simp only [h1e, h2e] at hn hne
                subst hn
                exact (hPn n1.val).2.1 (fun hi => hne (by subst hi; rfl))
              · exact (hd fun heq => hn (Fin.ext heq)).mono
                  ((hPn _).2.2 ▸ Set.subset_iUnion _ _) ((hPn _).2.2 ▸ Set.subset_iUnion _ _)
            · exact Set.disjoint_left.mpr fun x hx1 hxt =>
                hxt.2 (Set.mem_iUnion₂.mpr ⟨(e ⟨k1.val, h1⟩).1.val,
                  Finset.mem_range.mpr (e ⟨k1.val, h1⟩).1.isLt,
                  (hPn _).2.2 ▸ Set.mem_iUnion.mpr ⟨(e ⟨k1.val, h1⟩).2, hx1⟩⟩)
            · exact Set.disjoint_left.mpr fun x hxt hx2 =>
                hxt.2 (Set.mem_iUnion₂.mpr ⟨(e ⟨k2.val, h2⟩).1.val,
                  Finset.mem_range.mpr (e ⟨k2.val, h2⟩).1.isLt,
                  (hPn _).2.2 ▸ Set.mem_iUnion.mpr ⟨(e ⟨k2.val, h2⟩).2, hx2⟩⟩)
            · exact False.elim (hk (Fin.ext (by omega)))
          · ext x; simp only [Set.mem_iUnion, Q]
            constructor
            · rintro ⟨k, hx⟩
              by_cases h : k.val < Fintype.card (Σ n : Fin (N + 1), Fin (mn n.val))
              · rw [dif_pos h] at hx
                exact ⟨(e ⟨k.val, h⟩).1.val,
                  (hPn _).2.2 ▸ Set.mem_iUnion.mpr ⟨(e ⟨k.val, h⟩).2, hx⟩⟩
              · rw [dif_neg h] at hx; exact Set.mem_iUnion.mp hx.1
            · intro hxU
              have hxU' : x ∈ ⋃ n, D n := Set.mem_iUnion.mpr hxU
              by_cases hhead : x ∈ ⋃ n ∈ Finset.range (N + 1), D n
              · obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hhead
                rw [← (hPn n).2.2] at hxn
                obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxn
                let p : Σ n : Fin (N + 1), Fin (mn n.val) := ⟨⟨n, Finset.mem_range.mp hn⟩, i⟩
                let k := e.symm p
                refine ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, ?_⟩
                dsimp only; rw [dif_pos k.isLt]
                have hek : e ⟨k.val, k.isLt⟩ = p := e.apply_symm_apply p
                rw [hek]; exact hxi
              · exact ⟨⟨Fintype.card _, Nat.lt_succ_self _⟩, by dsimp only; rw [dif_neg (lt_irrefl _)]; exact ⟨hxU', hhead⟩⟩
        have hQ_le : ∑ k, complexMod μ (Q k) ≤ LU := by
          have hnn := le_nnSup (A := { s | ∃ (m : ℕ) (P : Fin m → Set X),
            IsFiniteMeasPartition M (⋃ n, D n) m P ∧ s = ofReal (∑ i : Fin m, complexMod μ (P i)) })
            ⟨_, Q, hQ_part, rfl⟩
          rw [ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => by dsimp only [complexMod]; exact Real.sqrt_nonneg _)] at hnn
          have hnn' := le_trans hnn (le_of_eq hLU_eq)
          exact hnn'
        rw [Fin.sum_univ_castSucc] at hQ_le
        have hhead_eq : ∑ k : Fin (Fintype.card (Σ n : Fin (N + 1), Fin (mn n.val))),
            complexMod μ (Q k.castSucc) =
            ∑ n ∈ Finset.range (N + 1), ∑ i : Fin (mn n), complexMod μ (Pn n i) := by
          have h1 : ∑ k : Fin (Fintype.card (Σ n : Fin (N + 1), Fin (mn n.val))),
              complexMod μ (Q k.castSucc) =
              ∑ p : Σ n : Fin (N + 1), Fin (mn n.val), complexMod μ (Pn p.1.val p.2) := by
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [Q, Fin.val_castSucc]; rw [dif_pos k.isLt]
          rw [h1, Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun n => ∑ i : Fin (mn n), complexMod μ (Pn n i)) (N + 1)]
        rw [hhead_eq] at hQ_le
        have hlow : (∑ n ∈ Finset.range (N + 1), Ln n) - ε ≤
            ∑ n ∈ Finset.range (N + 1), ∑ i : Fin (mn n), complexMod μ (Pn n i) := by
          have hsum_gt : ∑ n ∈ Finset.range (N + 1), (Ln n - ε / (N + 1 : ℝ)) ≤
              ∑ n ∈ Finset.range (N + 1), ∑ i : Fin (mn n), complexMod μ (Pn n i) :=
            Finset.sum_le_sum fun n _ => le_of_lt (hPn_gt n)
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_gt
          have hcancel : ((N + 1 : ℕ) : ℝ) * (ε / (N + 1 : ℝ)) = ε := by
            push_cast; field_simp
          linarith
        have hlast_nn : 0 ≤ complexMod μ (Q (Fin.last _)) := by
          dsimp only [complexMod]; exact Real.sqrt_nonneg _
        linarith
  }
  classical
  refine ⟨lamVar, fun E hE => by change (if E ∈ M.sets then _ else _) = _; rw [if_pos hE], ?_, ?_⟩
  · change (if Set.univ ∈ M.sets then _ else _) < posInf
    rw [if_pos M.univ_mem]; exact hfin_val Set.univ M.univ_mem
  · intro E hE
    change _ ≤ (if E ∈ M.sets then _ else _) ∧ (if E ∈ M.sets then _ else _) ≤ _
    rw [if_pos hE]; exact hbounds E hE

end TratadoIntegracion.Chapter11.JordanBanachComplex
