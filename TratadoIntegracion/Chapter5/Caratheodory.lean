import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel

/-!
# Capítulo 5, Sección 5.4 — Espacios de medida, medidas exteriores y teorema de Carathéodory

Certificación en nivel `lean-structural` sobre `ℝ` de los cinco resultados de §5.4
de `TINT-C05 v1.0.0` (`choice-use: none` en todos los nodos):

- `TINT-DEF-00020` (§5.4.1): Medida, espacio de medida, finitud, `σ`-finitud y completitud.
- `TINT-PRO-00026` (§5.4.2): Aditividad finita, monotonía, escisión finita (`μ(A) < +∞`),
  subaditividad numerable, continuidad desde abajo y continuidad desde arriba (`μ(B_0) < +∞`).
- `TINT-CEX-00013` (§5.4.3): Medida de conteo sobre `(ℕ, 𝒫(ℕ))` mostrando que la continuidad
  desde arriba falla sin hipótesis de finitud.
- `TINT-DEF-00021` (§5.4.4): Medida exterior y criterio de medibilidad de Carathéodory (1914).
- `TINT-THM-00024` (§5.4.5): Teorema de Carathéodory (1914) (`ℳ(μ*)` es `σ`-álgebra,
  contiene todos los conjuntos `μ*`-nulos y `μ*|_{ℳ(μ*)}` es una medida completa).

Sin importaciones de teoría de la medida, reales extendidos ni integración de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter5.Caratheodory

open Function
open TratadoIntegracion.Chapter5.ExtendedReals
open Function
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel

/-! ### `TINT-DEF-00020` (§5.4.1): Medida, finitud, `σ`-finitud y completitud -/

/-- `σ`-álgebra discreta (conjunto potencia) `𝒫(X)`. -/
def TINT_DEF_00020_powersetSigma (X : Type*) : TINT_DEF_00017_SigmaAlgebra X where
  sets := Set.univ
  univ_mem := trivial
  compl_mem := fun _ => trivial
  iUnion_mem := fun _ _ => trivial

/-- `TINT-DEF-00020`: Medida `μ : ℳ → [0, +∞]` sobre una `σ`-álgebra `ℳ` en `X`. -/
structure TINT_DEF_00020_Measure {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) where
  toFun : Set X → TINT_DEF_00015_NNExtReal
  empty : toFun ∅ = 0
  iUnion_disjoint :
    ∀ f : ℕ → Set X, (∀ n, f n ∈ M.sets) → Pairwise (Disjoint on f) →
      toFun (⋃ n, f n) = TINT_DEF_00016_extSeries (fun n => toFun (f n))

instance {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} :
    CoeFun (TINT_DEF_00020_Measure M) (fun _ => Set X → TINT_DEF_00015_NNExtReal) where
  coe μ := μ.toFun

/-- Medida finita: `μ(X) < +∞`. -/
def TINT_DEF_00020_IsFinite {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) : Prop :=
  μ Set.univ < posInf

/-- Medida `σ`-finita: existe `(E_n)` en `ℳ` con `⋃_n E_n = X` y `μ(E_n) < +∞`. -/
def TINT_DEF_00020_IsSigmaFinite {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) : Prop :=
  ∃ E : ℕ → Set X, (∀ n, E n ∈ M.sets) ∧ (⋃ n, E n) = Set.univ ∧ ∀ n, μ (E n) < posInf

/-- Medida completa: todo subconjunto de un conjunto medible de medida `0` es medible. -/
def TINT_DEF_00020_IsComplete {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) : Prop :=
  ∀ N ∈ M.sets, μ N = 0 → ∀ A ⊆ N, A ∈ M.sets

/-! ### `TINT-PRO-00026` (§5.4.2): Propiedades estructurales de toda medida -/

/-- Lema auxiliar: serie en `[0, +∞]` con términos nulos para `n ≥ m`. -/
lemma extSeries_eq_finset_sum_of_vanish {a : ℕ → TINT_DEF_00015_NNExtReal} {m : ℕ}
    (hm : ∀ n, m ≤ n → a n = 0) :
    TINT_DEF_00016_extSeries a = ∑ n ∈ Finset.range m, a n := by
  refine le_antisymm ?_ (finset_sum_le_extSeries a (Finset.range m))
  refine nnSup_le ?_
  rintro _ ⟨N, rfl⟩
  unfold TINT_DEF_00016_partialSum
  by_cases h : N + 1 ≤ m
  · exact sum_le_sum_of_subset (Finset.range_mono h) a
  · have hsub : Finset.range m ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ n ∈ Finset.range (N + 1) \ Finset.range m, a n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have h1 := Finset.mem_sdiff.mp hn
      have hge : m ≤ n := by
        have := Finset.mem_range.not.mp h1.2
        omega
      exact hm n hge
    rw [hzero, zero_add]

/-- `TINT-PRO-00026` (Parte 1a): Aditividad finita para familias indexadas por `Fin m`. -/
theorem TINT_PRO_00026_fin_additivity {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {m : ℕ} (E : Fin m → Set X)
    (hE : ∀ i, E i ∈ M.sets) (hdisj : Pairwise (Disjoint on E)) :
    μ (⋃ i : Fin m, E i) = ∑ i : Fin m, μ (E i) := by
  let f : ℕ → Set X := fun n => if h : n < m then E ⟨n, h⟩ else ∅
  have hf_mem : ∀ n, f n ∈ M.sets := fun n => by
    dsimp only [f]
    split_ifs with h
    · exact hE ⟨n, h⟩
    · exact M.empty_mem
  have hf_disj : Pairwise (Disjoint on f) := by
    intro i j hij
    dsimp only [Function.onFun, f]
    split_ifs with hi hj hj
    · exact hdisj (fun h => hij (by simpa using congrArg Fin.val h))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have hU : (⋃ i : Fin m, E i) = ⋃ n : ℕ, f n := by
    ext x
    simp only [Set.mem_iUnion, f]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.val, by rw [dif_pos i.isLt]; exact hi⟩
    · rintro ⟨n, hn⟩
      by_cases h : n < m
      · rw [dif_pos h] at hn; exact ⟨⟨n, h⟩, hn⟩
      · rw [dif_neg h] at hn; exact False.elim hn
  rw [hU, μ.iUnion_disjoint f hf_mem hf_disj]
  rw [extSeries_eq_finset_sum_of_vanish (m := m) (fun n hn => by
    dsimp only [f]; rw [dif_neg (by omega)]; exact μ.empty)]
  rw [← Fin.sum_univ_eq_sum_range (fun n => μ (f n)) m]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [f]
  rw [dif_pos i.isLt]

/-- `TINT-PRO-00026` (Parte 1b): Aditividad binaria para conjuntos medibles disjuntos. -/
theorem TINT_PRO_00026_union_disjoint {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A B : Set X} (hA : A ∈ M.sets) (hB : B ∈ M.sets)
    (hdisj : Disjoint A B) : μ (A ∪ B) = μ A + μ B := by
  let E : Fin 2 → Set X := ![A, B]
  have hE : ∀ i : Fin 2, E i ∈ M.sets := by intro i; fin_cases i <;> assumption
  have hd : Pairwise (Disjoint on E) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hdisj
    · exact hdisj.symm
    · exact False.elim (hij rfl)
  have hU : A ∪ B = ⋃ i : Fin 2, E i := by
    ext x; simp [E, Fin.exists_fin_two]
  rw [hU, TINT_PRO_00026_fin_additivity μ E hE hd, Fin.sum_univ_two]
  rfl

/-- `TINT-PRO-00026` (Parte 2): Monotonía y escisión finita con hipótesis `μ(A) < +∞`. -/
theorem TINT_PRO_00026_mono_and_sdiff {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A B : Set X} (hA : A ∈ M.sets) (hB : B ∈ M.sets)
    (hAB : A ⊆ B) :
    μ B = μ A + μ (B \ A) ∧
    μ A ≤ μ B ∧
    (μ A < posInf → μ (B \ A) = TINT_DEF_00015_NNExtReal.sub (μ B) (μ A)) := by
  have hU : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have heq : μ B = μ A + μ (B \ A) := by
    conv_lhs => rw [hU]
    exact TINT_PRO_00026_union_disjoint μ hA (M.sdiff_mem hB hA) hdisj
  have hle : μ A ≤ μ B := by rw [heq]; exact le_add_right _ _
  refine ⟨heq, hle, fun hAfin => ?_⟩
  have h1 : μ A + TINT_DEF_00015_NNExtReal.sub (μ B) (μ A) = μ B :=
    add_sub_cancel_of_le hle hAfin
  have h2 : μ (B \ A) + μ A = TINT_DEF_00015_NNExtReal.sub (μ B) (μ A) + μ A := by
    rw [add_comm (μ (B \ A)), ← heq, add_comm, h1]
  exact add_right_cancel_of_lt_posInf hAfin h2

/-- Disjuntificación canónica de una sucesión `(E_n)` de conjuntos. -/
def disjointify {X : Type*} (E : ℕ → Set X) : ℕ → Set X
  | 0 => E 0
  | n + 1 => E (n + 1) \ ⋃ k ∈ Finset.range (n + 1), E k

lemma disjointify_subset {X : Type*} (E : ℕ → Set X) (n : ℕ) : disjointify E n ⊆ E n := by
  cases n with
  | zero => exact subset_rfl
  | succ n => exact Set.sdiff_subset

lemma disjointify_mem {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {E : ℕ → Set X} (hE : ∀ n, E n ∈ M.sets) (n : ℕ) : disjointify E n ∈ M.sets := by
  cases n with
  | zero => exact hE 0
  | succ n =>
    exact M.sdiff_mem (hE (n + 1)) (M.biUnion_finset_mem (Finset.range (n + 1)) E fun k _ => hE k)

lemma disjointify_pairwise {X : Type*} (E : ℕ → Set X) : Pairwise (Disjoint on disjointify E) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  cases j with
  | zero => omega
  | succ m =>
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hlt,
      disjointify_subset E i hxi⟩⟩)

lemma iUnion_disjointify {X : Type*} (E : ℕ → Set X) : (⋃ n, disjointify E n) = ⋃ n, E n := by
  classical
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, disjointify_subset E n hn⟩
  · intro hex
    let m := Nat.find hex
    have hm : x ∈ E m := Nat.find_spec hex
    refine ⟨m, ?_⟩
    cases hm0 : m with
    | zero => simpa [disjointify, hm0] using hm
    | succ k =>
      refine ⟨hm0 ▸ hm, ?_⟩
      intro hmem
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      obtain ⟨hj_lt, hxj⟩ := Set.mem_iUnion.mp hj
      have hjlt : j < m := by rw [hm0]; exact Finset.mem_range.mp hj_lt
      exact Nat.find_min hex hjlt hxj

/-- `TINT-PRO-00026` (Parte 3): Subaditividad numerable de toda medida. -/
theorem TINT_PRO_00026_countable_subadditivity {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (E : ℕ → Set X) (hE : ∀ n, E n ∈ M.sets) :
    μ (⋃ n, E n) ≤ TINT_DEF_00016_extSeries (fun n => μ (E n)) := by
  rw [← iUnion_disjointify E,
      μ.iUnion_disjoint (disjointify E) (disjointify_mem hE) (disjointify_pairwise E)]
  refine TINT_THM_00022_mono fun n => ?_
  exact (TINT_PRO_00026_mono_and_sdiff μ (disjointify_mem hE n) (hE n) (disjointify_subset E n)).2.1

/-- `TINT-PRO-00026` (Parte 4): Continuidad desde abajo para sucesiones crecientes. -/
theorem TINT_PRO_00026_continuity_from_below {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (A : ℕ → Set X) (hA : ∀ n, A n ∈ M.sets) (hmono : Monotone A) :
    μ (⋃ n, A n) = TINT_PRO_00023_nnSup (Set.range fun n => μ (A n)) := by
  let D : ℕ → Set X := disjointify A
  have hD_mem : ∀ n, D n ∈ M.sets := disjointify_mem hA
  have hD_disj : Pairwise (Disjoint on D) := disjointify_pairwise A
  have hD_part : ∀ N : ℕ, (⋃ k ∈ Finset.range (N + 1), D k) = A N := by
    intro N
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, hxk⟩
      exact hmono (Nat.le_of_lt_succ hk) (disjointify_subset A k hxk)
    · intro hxN
      have hex : ∃ n, x ∈ A n := ⟨N, hxN⟩
      classical
      let m := Nat.find hex
      have hm_le : m ≤ N := Nat.find_min' hex hxN
      have hxm : x ∈ D m := by
        have hspec : x ∈ A m := Nat.find_spec hex
        cases hm0 : m with
        | zero => rw [hm0] at hspec; exact hspec
        | succ k =>
          refine ⟨hm0 ▸ hspec, ?_⟩
          intro hmem
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
          obtain ⟨hj_lt, hxj⟩ := Set.mem_iUnion.mp hj
          have hjlt : j < m := by rw [hm0]; exact Finset.mem_range.mp hj_lt
          exact Nat.find_min hex hjlt hxj
      exact ⟨m, Nat.lt_succ_of_le hm_le, hxm⟩
  have hsum_eq : ∀ N : ℕ, TINT_DEF_00016_partialSum (fun n => μ (D n)) N = μ (A N) := by
    intro N
    have hU : A N = ⋃ i : Fin (N + 1), D i.val := by
      rw [← hD_part N]
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, hxk⟩; exact ⟨⟨k, hk⟩, hxk⟩
      · rintro ⟨i, hi⟩; exact ⟨i.val, i.isLt, hi⟩
    rw [hU, TINT_PRO_00026_fin_additivity μ (fun i : Fin (N + 1) => D i.val)
      (fun i => hD_mem i.val) (fun i j hij => hD_disj (fun h => hij (Fin.ext h)))]
    unfold TINT_DEF_00016_partialSum
    rw [Fin.sum_univ_eq_sum_range (fun n => μ (D n)) (N + 1)]
  rw [← iUnion_disjointify A, μ.iUnion_disjoint D hD_mem hD_disj]
  unfold TINT_DEF_00016_extSeries
  congr 1
  ext s
  simp [hsum_eq]

/-- `TINT-PRO-00026` (Parte 5): Continuidad desde arriba bajo hipótesis explícita de finitud
`μ(B_0) < +∞`. -/
theorem TINT_PRO_00026_continuity_from_above {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (B : ℕ → Set X) (hB : ∀ n, B n ∈ M.sets) (hanti : Antitone B)
    (hfin : μ (B 0) < posInf) :
    μ (⋂ n, B n) = TINT_PRO_00023_nnInf (Set.range fun n => μ (B n)) := by
  let A : ℕ → Set X := fun n => B 0 \ B n
  have hA_mem : ∀ n, A n ∈ M.sets := fun n => M.sdiff_mem (hB 0) (hB n)
  have hA_mono : Monotone A := by
    intro m n hmn x hx
    exact ⟨hx.1, fun hxn => hx.2 (hanti hmn hxn)⟩
  have hU_A : (⋃ n, A n) = B 0 \ ⋂ n, B n := by
    ext x
    simp [A, Set.mem_sdiff, Set.mem_iUnion, Set.mem_iInter]
  have hI_mem : (⋂ n, B n) ∈ M.sets := M.iInter_mem B hB
  have hI_sub : (⋂ n, B n) ⊆ B 0 := Set.iInter_subset B 0
  have hB0_eq_I : μ (B 0) = μ (⋂ n, B n) + μ (B 0 \ ⋂ n, B n) :=
    (TINT_PRO_00026_mono_and_sdiff μ hI_mem (hB 0) hI_sub).1
  have hB0_eq_n : ∀ n, μ (B 0) = μ (B n) + μ (A n) := fun n =>
    (TINT_PRO_00026_mono_and_sdiff μ (hB n) (hB 0) (hanti (Nat.zero_le n))).1
  have hB_fin : ∀ n, μ (B n) < posInf := fun n =>
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ (hB n) (hB 0) (hanti (Nat.zero_le n))).2.1 hfin
  have hI_fin : μ (⋂ n, B n) < posInf :=
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hI_mem (hB 0) hI_sub).2.1 hfin
  have hInf_fin : TINT_PRO_00023_nnInf (Set.range fun n => μ (B n)) < posInf :=
    lt_of_le_of_lt (nnInf_le ⟨0, rfl⟩) hfin
  obtain ⟨r₀, hr₀, hB0⟩ := (lt_posInf_iff_exists_finite (μ (B 0))).mp hfin
  obtain ⟨rI, hrI, hBI⟩ := (lt_posInf_iff_exists_finite (μ (⋂ n, B n))).mp hI_fin
  obtain ⟨rInf, hrInf, hBInf⟩ := (lt_posInf_iff_exists_finite _).mp hInf_fin
  have hcont := TINT_PRO_00026_continuity_from_below μ A hA_mem hA_mono
  rw [hU_A] at hcont
  have hdiff_fin : μ (B 0 \ ⋂ n, B n) < posInf := by
    have hle : μ (B 0 \ ⋂ n, B n) ≤ μ (B 0) := by rw [hB0_eq_I]; exact le_add_left _ _
    exact lt_of_le_of_lt hle hfin
  obtain ⟨rD, hrD, hBD⟩ := (lt_posInf_iff_exists_finite _).mp hdiff_fin
  have hr₀_eq : r₀ = rI + rD := by
    rw [hB0, hBI, hBD, finite_add_finite] at hB0_eq_I
    exact finite.inj hB0_eq_I
  have hle1 : rI ≤ rInf := by
    have hle : finite rI hrI ≤ finite rInf hrInf := by
      rw [← hBI, ← hBInf]
      refine le_nnInf ?_
      rintro _ ⟨n, rfl⟩
      exact (TINT_PRO_00026_mono_and_sdiff μ hI_mem (hB n) (Set.iInter_subset B n)).2.1
    exact hle
  have hle2 : rInf ≤ rI := by
    have hsup_le : finite rD hrD ≤ ofReal (r₀ - rInf) := by
      rw [← hBD, hcont]
      refine nnSup_le ?_
      rintro _ ⟨n, rfl⟩
      obtain ⟨rn, hrn, hBn⟩ := (lt_posInf_iff_exists_finite (μ (B n))).mp (hB_fin n)
      have hAn_fin : μ (A n) < posInf := by
        have hle : μ (A n) ≤ μ (B 0) := by rw [hB0_eq_n n]; exact le_add_left _ _
        exact lt_of_le_of_lt hle hfin
      obtain ⟨ra, hra, hAn⟩ := (lt_posInf_iff_exists_finite (μ (A n))).mp hAn_fin
      have hsum_n : r₀ = rn + ra := by
        have h := hB0_eq_n n
        rw [hB0, hBn, hAn, finite_add_finite] at h
        exact finite.inj h
      have hInf_le_n : rInf ≤ rn := by
        have h : finite rInf hrInf ≤ finite rn hrn := by
          rw [← hBInf, ← hBn]; exact nnInf_le ⟨n, rfl⟩
        exact h
      have hsub_nn : 0 ≤ r₀ - rInf := by linarith
      dsimp only
      rw [hAn, ofReal_of_nonneg hsub_nn]
      show ra ≤ r₀ - rInf
      linarith
    have hInf_le_r0 : rInf ≤ r₀ := by
      have h : finite rInf hrInf ≤ finite r₀ hr₀ := by
        rw [← hBInf, ← hB0]; exact nnInf_le ⟨0, rfl⟩
      exact h
    rw [ofReal_of_nonneg (sub_nonneg.mpr hInf_le_r0)] at hsup_le
    have hD_le : rD ≤ r₀ - rInf := hsup_le
    linarith
  rw [hBI, hBInf]
  exact ext_finite (le_antisymm hle1 hle2)

/-! ### `TINT-CEX-00013` (§5.4.3): Contraejemplo — medida de conteo sobre `ℕ` -/

open Classical in
/-- Valor de la medida de conteo `#(E)` sobre `ℕ`: `|E|` si `E` es finito, `+∞` si es infinito. -/
noncomputable def TINT_CEX_00013_countingVal (E : Set ℕ) : TINT_DEF_00015_NNExtReal :=
  if h : E.Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf

/-- `TINT-CEX-00013`: La medida de conteo `#` sobre `(ℕ, 𝒫(ℕ))`. -/
noncomputable def TINT_CEX_00013_countingMeasure :
    TINT_DEF_00020_Measure (TINT_DEF_00020_powersetSigma ℕ) where
  toFun := TINT_CEX_00013_countingVal
  empty := by
    unfold TINT_CEX_00013_countingVal
    rw [dif_pos Set.finite_empty]
    simp [zero_def]
  iUnion_disjoint f _ hdisj := by
    classical
    by_cases hfin : (⋃ n, f n).Finite
    · have hf_fin : ∀ n, (f n).Finite := fun n => hfin.subset (Set.subset_iUnion f n)
      -- Solo un número finito de `f n` pueden ser no vacíos (pues son disjuntos y su unión es finita)
      let posIdx : Set ℕ := { n | (f n).Nonempty }
      have hpos_fin : posIdx.Finite := by
        let g : posIdx → hfin.toFinset := fun n =>
          ⟨n.2.choose, hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨n.1, n.2.choose_spec⟩)⟩
        have hg_inj : Function.Injective g := by
          intro n₁ n₂ hEq
          have hv : n₁.2.choose = n₂.2.choose := congrArg Subtype.val hEq
          by_contra hne
          have hne_val : n₁.1 ≠ n₂.1 := fun h => hne (Subtype.ext h)
          exact Set.disjoint_left.mp (hdisj hne_val) n₁.2.choose_spec (hv ▸ n₂.2.choose_spec)
        have hfin_sub : Finite posIdx := Finite.of_injective g hg_inj
        exact Set.toFinite posIdx
      let m : ℕ := if hne : hpos_fin.toFinset.Nonempty then hpos_fin.toFinset.max' hne + 1 else 0
      have hvanish : ∀ n, m ≤ n → TINT_CEX_00013_countingVal (f n) = 0 := by
        intro n hn
        have hempty : f n = ∅ := by
          by_contra hne
          have hmem : n ∈ hpos_fin.toFinset :=
            hpos_fin.mem_toFinset.mpr (Set.nonempty_iff_ne_empty.mpr hne)
          have hne_fin : hpos_fin.toFinset.Nonempty := ⟨n, hmem⟩
          have hle := Finset.le_max' hpos_fin.toFinset n hmem
          dsimp only [m] at hn
          rw [dif_pos hne_fin] at hn
          omega
        rw [hempty]
        unfold TINT_CEX_00013_countingVal
        rw [dif_pos Set.finite_empty]
        simp [zero_def]
      rw [extSeries_eq_finset_sum_of_vanish hvanish]
      unfold TINT_CEX_00013_countingVal
      rw [dif_pos hfin]
      have hcard_eq : hfin.toFinset = (Finset.range m).biUnion (fun n => (hf_fin n).toFinset) := by
        ext k
        simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨n, hkn⟩
          have hmem : n ∈ hpos_fin.toFinset := hpos_fin.mem_toFinset.mpr ⟨k, hkn⟩
          have hne_fin : hpos_fin.toFinset.Nonempty := ⟨n, hmem⟩
          have hlt : n < m := by
            dsimp only [m]; rw [dif_pos hne_fin]
            exact Nat.lt_succ_of_le (Finset.le_max' hpos_fin.toFinset n hmem)
          exact ⟨n, hlt, hkn⟩
        · rintro ⟨n, _, hkn⟩; exact ⟨n, hkn⟩
      have hdisj_fin : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun n => (hf_fin n).toFinset) := by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro k hki hkj
        exact Set.disjoint_left.mp (hdisj hij)
          ((hf_fin i).mem_toFinset.mp hki) ((hf_fin j).mem_toFinset.mp hkj)
      have hcard : hfin.toFinset.card = ∑ n ∈ Finset.range m, (hf_fin n).toFinset.card := by
        rw [hcard_eq, Finset.card_biUnion hdisj_fin]
      have hsum_cast : (∑ n ∈ Finset.range m,
          if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) =
          finite ((∑ n ∈ Finset.range m, (hf_fin n).toFinset.card : ℕ) : ℝ) (Nat.cast_nonneg _) := by
        have h1 : ∀ n ∈ Finset.range m,
            (if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) =
            ofReal ((hf_fin n).toFinset.card : ℝ) := fun n _ => by
          rw [dif_pos (hf_fin n), ofReal_of_nonneg (Nat.cast_nonneg _)]
        rw [Finset.sum_congr rfl h1, sum_finite _ _ (fun n _ => Nat.cast_nonneg _),
            ofReal_of_nonneg (Finset.sum_nonneg fun n _ => Nat.cast_nonneg _)]
        exact ext_finite (by push_cast; rfl)
      rw [hsum_cast, ← hcard]
    · unfold TINT_CEX_00013_countingVal
      rw [dif_neg hfin]
      refine le_antisymm ?_ (le_posInf _)
      by_cases hex_inf : ∃ n, ¬ (f n).Finite
      · obtain ⟨n₀, hn₀⟩ := hex_inf
        have h1 := TINT_DEF_00016_term_le_extSeries
          (fun n => if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) n₀
        rw [dif_neg hn₀] at h1
        exact h1
      · push Not at hex_inf
        -- Todos los `f n` son finitos, pero su unión es infinita: hay infinitos `f n` no vacíos
        by_contra hlt
        have hlt' : TINT_DEF_00016_extSeries
            (fun n => if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) <
            posInf := lt_of_not_ge hlt
        obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt'
        -- Por inducción, para cada `k`, construimos `k` índices distintos con `f n` no vacío
        have hmany : ∀ k : ℕ, ∃ F : Finset ℕ, F.card = k ∧ ∀ n ∈ F, (f n).Nonempty := by
          intro k
          induction k with
          | zero => exact ⟨∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
          | succ k ih =>
            obtain ⟨F, hFcard, hFne⟩ := ih
            have hU_F_fin : (⋃ n ∈ F, f n).Finite :=
              F.finite_toSet.biUnion fun n _ => hex_inf n
            have hnot_sub : ¬ (⋃ n, f n) ⊆ (⋃ n ∈ F, f n) := fun hsub => hfin (hU_F_fin.subset hsub)
            rw [Set.not_subset] at hnot_sub
            obtain ⟨x, hxU, hxnot⟩ := hnot_sub
            obtain ⟨n₀, hxn₀⟩ := Set.mem_iUnion.mp hxU
            have hn₀_not : n₀ ∉ F := fun hmem =>
              hxnot (Set.mem_iUnion.mpr ⟨n₀, Set.mem_iUnion.mpr ⟨hmem, hxn₀⟩⟩)
            refine ⟨insert n₀ F, by rw [Finset.card_insert_of_notMem hn₀_not, hFcard], fun n hn => ?_⟩
            rcases Finset.mem_insert.mp hn with rfl | hmem
            · exact ⟨x, hxn₀⟩
            · exact hFne n hmem
        obtain ⟨k, hk⟩ := exists_nat_gt S
        obtain ⟨F, hFcard, hFne⟩ := hmany k
        have hleF : (∑ n ∈ F,
            if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) ≤
            finite S hS := hSeq ▸ finset_sum_le_extSeries _ F
        have hge : finite (k : ℝ) (Nat.cast_nonneg k) ≤
            ∑ n ∈ F, if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf := by
          have h1 : ∀ n ∈ F,
              finite (1 : ℝ) zero_le_one ≤
                (if h : (f n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) := by
            intro n hn
            rw [dif_pos (hex_inf n)]
            show (1 : ℝ) ≤ ((hex_inf n).toFinset.card : ℝ)
            have hpos_card : 1 ≤ (hex_inf n).toFinset.card :=
              Finset.card_pos.mpr ((hex_inf n).toFinset_nonempty.mpr (hFne n hn))
            exact_mod_cast hpos_card
          have h2 := sum_le_sum F h1
          have h3 : (∑ _n ∈ F, finite (1 : ℝ) zero_le_one) = finite (k : ℝ) (Nat.cast_nonneg k) := by
            have h1' : ∀ n ∈ F, finite (1 : ℝ) zero_le_one = ofReal 1 := fun _ _ =>
              (ofReal_of_nonneg zero_le_one).symm
            rw [Finset.sum_congr rfl h1', sum_finite _ _ (fun _ _ => zero_le_one)]
            simp [hFcard]
          rw [h3] at h2
          exact h2
        have hk_le_S : (k : ℝ) ≤ S := finite_le_finite.mp (le_trans hge hleF)
        linarith

/-- `TINT-CEX-00013`: La medida de conteo `#` es `σ`-finita, la sucesión decreciente
`B_n = {k ∈ ℕ | n ≤ k}` satisface `⋂_n B_n = ∅` y `#(B_n) = +∞` para todo `n`, de modo
que `#(⋂_n B_n) = 0 ≠ +∞ = inf_n #(B_n)`. -/
theorem TINT_CEX_00013_continuity_from_above_fails :
    TINT_DEF_00020_IsSigmaFinite TINT_CEX_00013_countingMeasure ∧
    ∃ B : ℕ → Set ℕ,
      Antitone B ∧
      (⋂ n, B n) = ∅ ∧
      (∀ n, TINT_CEX_00013_countingMeasure (B n) = posInf) ∧
      TINT_CEX_00013_countingMeasure (⋂ n, B n) ≠
        TINT_PRO_00023_nnInf (Set.range fun n => TINT_CEX_00013_countingMeasure (B n)) := by
  refine ⟨?_, fun n => { k : ℕ | n ≤ k }, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun n => {n}, fun _ => trivial, ?_, fun n => ?_⟩
    · ext k; simp
    · show TINT_CEX_00013_countingVal {n} < posInf
      unfold TINT_CEX_00013_countingVal
      rw [dif_pos (Set.finite_singleton n)]
      exact finite_lt_posInf _ _
  · intro m n hmn k hk; exact le_trans hmn hk
  · ext k
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨k + 1, by omega⟩
  · intro n
    show TINT_CEX_00013_countingVal { k : ℕ | n ≤ k } = posInf
    unfold TINT_CEX_00013_countingVal
    have hinf : ¬ ({ k : ℕ | n ≤ k }).Finite := by
      intro hfin
      let M := if hne : hfin.toFinset.Nonempty then hfin.toFinset.max' hne else n
      have hmem : max M n + 1 ∈ hfin.toFinset := hfin.mem_toFinset.mpr (show n ≤ max M n + 1 by omega)
      have hne : hfin.toFinset.Nonempty := ⟨_, hmem⟩
      have hle := Finset.le_max' hfin.toFinset (max M n + 1) hmem
      dsimp only [M] at hle
      rw [dif_pos hne] at hle
      omega
    rw [dif_neg hinf]
  · have hI : (⋂ n : ℕ, { k : ℕ | n ≤ k }) = ∅ := by
      ext k
      simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨k + 1, by omega⟩
    rw [hI, TINT_CEX_00013_countingMeasure.empty]
    have hInf : TINT_PRO_00023_nnInf
        (Set.range fun n : ℕ => TINT_CEX_00013_countingMeasure { k : ℕ | n ≤ k }) = posInf := by
      refine le_antisymm (le_posInf _) (le_nnInf ?_)
      rintro _ ⟨n, rfl⟩
      show posInf ≤ TINT_CEX_00013_countingVal { k : ℕ | n ≤ k }
      unfold TINT_CEX_00013_countingVal
      have hinf : ¬ ({ k : ℕ | n ≤ k }).Finite := by
        intro hfin
        let M := if hne : hfin.toFinset.Nonempty then hfin.toFinset.max' hne else n
        have hmem : max M n + 1 ∈ hfin.toFinset := hfin.mem_toFinset.mpr (show n ≤ max M n + 1 by omega)
        have hne : hfin.toFinset.Nonempty := ⟨_, hmem⟩
        have hle := Finset.le_max' hfin.toFinset (max M n + 1) hmem
        dsimp only [M] at hle
        rw [dif_pos hne] at hle
        omega
      rw [dif_neg hinf]
    rw [hInf]
    intro h0
    cases h0

/-! ### `TINT-DEF-00021` (§5.4.4): Medida exterior y criterio de Carathéodory (1914) -/

/-- `TINT-DEF-00021`: Medida exterior `μ* : 𝒫(X) → [0, +∞]`. -/
structure TINT_DEF_00021_OuterMeasure (X : Type*) where
  toFun : Set X → TINT_DEF_00015_NNExtReal
  empty : toFun ∅ = 0
  mono : ∀ {A B}, A ⊆ B → toFun A ≤ toFun B
  iUnion_le : ∀ E : ℕ → Set X, toFun (⋃ n, E n) ≤ TINT_DEF_00016_extSeries (fun n => toFun (E n))

instance {X : Type*} :
    CoeFun (TINT_DEF_00021_OuterMeasure X) (fun _ => Set X → TINT_DEF_00015_NNExtReal) where
  coe μstar := μstar.toFun

lemma TINT_DEF_00021_OuterMeasure.union_le {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X)
    (A B : Set X) : μstar (A ∪ B) ≤ μstar A + μstar B := by
  let f : ℕ → Set X
    | 0 => A
    | 1 => B
    | _ + 2 => ∅
  have hU : A ∪ B = ⋃ n, f n := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
    · rintro ⟨n, hn⟩
      match n with
      | 0 => exact Or.inl hn
      | 1 => exact Or.inr hn
      | _ + 2 => exact False.elim hn
  rw [hU]
  calc μstar (⋃ n, f n)
      ≤ TINT_DEF_00016_extSeries (fun n => μstar (f n)) := μstar.iUnion_le f
    _ = ∑ n ∈ Finset.range 2, μstar (f n) :=
        extSeries_eq_finset_sum_of_vanish fun n hn => by
          match n with
          | 0 => omega
          | 1 => omega
          | _ + 2 => exact μstar.empty
    _ = μstar A + μstar B := by simp [Finset.sum_range_succ, f]

/-- `TINT-DEF-00021`: Criterio de medibilidad de Carathéodory (1914):
`μ*(A) = μ*(A ∩ E) + μ*(A \ E)` para todo conjunto de prueba `A ⊆ X`. -/
def TINT_DEF_00021_CaratheodoryMeasurable {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X)
    (E : Set X) : Prop :=
  ∀ A : Set X, μstar A = μstar (A ∩ E) + μstar (A \ E)

lemma caratheodory_iff_le {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X) (E : Set X) :
    TINT_DEF_00021_CaratheodoryMeasurable μstar E ↔
      ∀ A : Set X, μstar (A ∩ E) + μstar (A \ E) ≤ μstar A := by
  constructor
  · intro h A; exact le_of_eq (h A).symm
  · intro h A
    refine le_antisymm ?_ (h A)
    have hEq : A = (A ∩ E) ∪ (A \ E) := (Set.inter_union_sdiff A E).symm
    conv_lhs => rw [hEq]
    exact μstar.union_le (A ∩ E) (A \ E)

/-! ### `TINT-THM-00024` (§5.4.5): Teorema de Carathéodory (1914) -/

private lemma cara_univ {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X) :
    TINT_DEF_00021_CaratheodoryMeasurable μstar Set.univ := by
  intro A
  simp [μstar.empty]

private lemma cara_compl {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X) {E : Set X}
    (hE : TINT_DEF_00021_CaratheodoryMeasurable μstar E) :
    TINT_DEF_00021_CaratheodoryMeasurable μstar Eᶜ := by
  intro A
  have h1 : A ∩ Eᶜ = A \ E := rfl
  have h2 : A \ Eᶜ = A ∩ E := by ext x; simp
  rw [h1, h2, add_comm]
  exact hE A

private lemma cara_union {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X) {E F : Set X}
    (hE : TINT_DEF_00021_CaratheodoryMeasurable μstar E)
    (hF : TINT_DEF_00021_CaratheodoryMeasurable μstar F) :
    TINT_DEF_00021_CaratheodoryMeasurable μstar (E ∪ F) := by
  rw [caratheodory_iff_le]
  intro A
  have hsub : A ∩ (E ∪ F) = (A ∩ E) ∪ ((A \ E) ∩ F) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]; tauto
  have hdiff : A \ (E ∪ F) = (A \ E) \ F := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union]; tauto
  calc μstar (A ∩ (E ∪ F)) + μstar (A \ (E ∪ F))
      = μstar ((A ∩ E) ∪ ((A \ E) ∩ F)) + μstar ((A \ E) \ F) := by rw [hsub, hdiff]
    _ ≤ (μstar (A ∩ E) + μstar ((A \ E) ∩ F)) + μstar ((A \ E) \ F) :=
        add_le_add' (μstar.union_le _ _) (le_refl _)
    _ = μstar (A ∩ E) + (μstar ((A \ E) ∩ F) + μstar ((A \ E) \ F)) := add_assoc _ _ _
    _ = μstar (A ∩ E) + μstar (A \ E) := by rw [← hF (A \ E)]
    _ = μstar A := (hE A).symm

private lemma cara_sdiff {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X) {E F : Set X}
    (hE : TINT_DEF_00021_CaratheodoryMeasurable μstar E)
    (hF : TINT_DEF_00021_CaratheodoryMeasurable μstar F) :
    TINT_DEF_00021_CaratheodoryMeasurable μstar (E \ F) := by
  have heq : E \ F = (Eᶜ ∪ F)ᶜ := by ext x; simp
  rw [heq]
  exact cara_compl μstar (cara_union μstar (cara_compl μstar hE) hF)

private lemma cara_finUnion {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X)
    (f : ℕ → Set X) (hf : ∀ n, TINT_DEF_00021_CaratheodoryMeasurable μstar (f n)) (m : ℕ) :
    TINT_DEF_00021_CaratheodoryMeasurable μstar (⋃ k ∈ Finset.range m, f k) := by
  induction m with
  | zero =>
    have heq : (⋃ k ∈ Finset.range 0, f k) = (Set.univ : Set X)ᶜ := by simp
    rw [heq]; exact cara_compl μstar (cara_univ μstar)
  | succ m ih =>
    have heq : (⋃ k ∈ Finset.range (m + 1), f k) = (⋃ k ∈ Finset.range m, f k) ∪ f m := by
      ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_comm]
    rw [heq]
    exact cara_union μstar ih (hf m)

private lemma cara_fin_additivity_rel {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X)
    (E : ℕ → Set X) (hE : ∀ k, TINT_DEF_00021_CaratheodoryMeasurable μstar (E k))
    (hdisj : Pairwise (Disjoint on E)) (A : Set X) (m : ℕ) :
    μstar (A ∩ ⋃ k ∈ Finset.range m, E k) = ∑ k ∈ Finset.range m, μstar (A ∩ E k) := by
  induction m with
  | zero => simp [μstar.empty]
  | succ m ih =>
    set Fm := ⋃ k ∈ Finset.range m, E k
    have hU : (⋃ k ∈ Finset.range (m + 1), E k) = Fm ∪ E m := by
      ext x; simp [Fm, Finset.mem_range, le_iff_lt_or_eq, or_comm]
    have hdisj_m : Disjoint Fm (E m) := by
      rw [Set.disjoint_left]
      intro x hxF hxm
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxF
      obtain ⟨hk_lt, hxk⟩ := Set.mem_iUnion.mp hk
      exact Set.disjoint_left.mp (hdisj (ne_of_lt (Finset.mem_range.mp hk_lt))) hxk hxm
    have h1 : (A ∩ (Fm ∪ E m)) ∩ E m = A ∩ E m := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
    have h2 : (A ∩ (Fm ∪ E m)) \ E m = A ∩ Fm := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨⟨hxA, hxF | hxm⟩, hnot⟩
        · exact ⟨hxA, hxF⟩
        · exact False.elim (hnot hxm)
      · rintro ⟨hxA, hxF⟩
        exact ⟨⟨hxA, Or.inl hxF⟩, Set.disjoint_left.mp hdisj_m hxF⟩
    rw [hU, hE m (A ∩ (Fm ∪ E m)), h1, h2, ih, Finset.sum_range_succ, add_comm]

private lemma cara_iUnion_and_sigma_add {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X)
    (E : ℕ → Set X) (hE : ∀ k, TINT_DEF_00021_CaratheodoryMeasurable μstar (E k))
    (hdisj : Pairwise (Disjoint on E)) :
    TINT_DEF_00021_CaratheodoryMeasurable μstar (⋃ k, E k) ∧
    μstar (⋃ k, E k) = TINT_DEF_00016_extSeries (fun k => μstar (E k)) := by
  set U := ⋃ k, E k
  have hge_A : ∀ A : Set X,
      TINT_DEF_00016_extSeries (fun k => μstar (A ∩ E k)) + μstar (A \ U) ≤ μstar A := by
    intro A
    have hne : (Set.range (TINT_DEF_00016_partialSum (fun k => μstar (A ∩ E k)))).Nonempty :=
      ⟨_, 0, rfl⟩
    rw [TINT_DEF_00016_extSeries, TINT_PRO_00023_nnSup_add_const hne]
    refine nnSup_le ?_
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    set FN := ⋃ k ∈ Finset.range (N + 1), E k
    have hFN_meas := cara_finUnion μstar E hE (N + 1)
    have hFN_sub : FN ⊆ U := by
      intro x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      obtain ⟨_, hxk⟩ := Set.mem_iUnion.mp hk
      exact Set.mem_iUnion.mpr ⟨k, hxk⟩
    have hdiff_sub : A \ U ⊆ A \ FN := fun x hx => ⟨hx.1, fun h => hx.2 (hFN_sub h)⟩
    calc TINT_DEF_00016_partialSum (fun k => μstar (A ∩ E k)) N + μstar (A \ U)
        = μstar (A ∩ FN) + μstar (A \ U) := by
            unfold TINT_DEF_00016_partialSum
            rw [← cara_fin_additivity_rel μstar E hE hdisj A (N + 1)]
      _ ≤ μstar (A ∩ FN) + μstar (A \ FN) := add_le_add' (le_refl _) (μstar.mono hdiff_sub)
      _ = μstar A := (hFN_meas A).symm
  have hmeas : TINT_DEF_00021_CaratheodoryMeasurable μstar U := by
    rw [caratheodory_iff_le]
    intro A
    have hA_U : A ∩ U = ⋃ k, A ∩ E k := by ext x; simp [U]
    calc μstar (A ∩ U) + μstar (A \ U)
        = μstar (⋃ k, A ∩ E k) + μstar (A \ U) := by rw [hA_U]
      _ ≤ TINT_DEF_00016_extSeries (fun k => μstar (A ∩ E k)) + μstar (A \ U) :=
          add_le_add' (μstar.iUnion_le _) (le_refl _)
      _ ≤ μstar A := hge_A A
  have hadd : μstar U = TINT_DEF_00016_extSeries (fun k => μstar (E k)) := by
    refine le_antisymm (μstar.iUnion_le E) ?_
    have h := hge_A U
    have h1 : ∀ k, U ∩ E k = E k := fun k => Set.inter_eq_right.mpr (Set.subset_iUnion E k)
    have h2 : U \ U = ∅ := Set.sdiff_self
    simp only [h1, h2, μstar.empty, add_zero] at h
    exact h
  exact ⟨hmeas, hadd⟩

/-- `TINT-THM-00024` (Parte 1): `σ`-álgebra `ℳ(μ*)` de los conjuntos `μ*`-medibles. -/
def TINT_THM_00024_caratheodorySigma {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X) :
    TINT_DEF_00017_SigmaAlgebra X where
  sets := { E | TINT_DEF_00021_CaratheodoryMeasurable μstar E }
  univ_mem := cara_univ μstar
  compl_mem := cara_compl μstar
  iUnion_mem f hf := by
    let D := disjointify f
    have hD_meas : ∀ n, TINT_DEF_00021_CaratheodoryMeasurable μstar (D n) := fun n => by
      cases n with
      | zero => exact hf 0
      | succ n => exact cara_sdiff μstar (hf (n + 1)) (cara_finUnion μstar f hf (n + 1))
    rw [← iUnion_disjointify f]
    exact (cara_iUnion_and_sigma_add μstar D hD_meas (disjointify_pairwise f)).1

/-- `TINT-THM-00024` (Parte 3): Medida inducida `μ := μ*|_{ℳ(μ*)}` sobre `(X, ℳ(μ*))`. -/
def TINT_THM_00024_caratheodoryMeasure {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X) :
    TINT_DEF_00020_Measure (TINT_THM_00024_caratheodorySigma μstar) where
  toFun := μstar.toFun
  empty := μstar.empty
  iUnion_disjoint f hf hdisj := (cara_iUnion_and_sigma_add μstar f hf hdisj).2

/-- `TINT-THM-00024` (Teorema de Carathéodory, 1914):
Todo conjunto `μ*`-nulo pertenece a `ℳ(μ*)`, y la medida inducida sobre `(X, ℳ(μ*))`
es una medida completa. -/
theorem TINT_THM_00024_caratheodory {X : Type*} (μstar : TINT_DEF_00021_OuterMeasure X) :
    (∀ N : Set X, μstar N = 0 → N ∈ (TINT_THM_00024_caratheodorySigma μstar).sets) ∧
    TINT_DEF_00020_IsComplete (TINT_THM_00024_caratheodoryMeasure μstar) := by
  have hnull : ∀ N : Set X, μstar N = 0 → N ∈ (TINT_THM_00024_caratheodorySigma μstar).sets := by
    intro N hN
    change TINT_DEF_00021_CaratheodoryMeasurable μstar N
    rw [caratheodory_iff_le]
    intro A
    have h1 : μstar (A ∩ N) ≤ 0 := hN ▸ μstar.mono Set.inter_subset_right
    have h2 : μstar (A \ N) ≤ μstar A := μstar.mono Set.sdiff_subset
    calc μstar (A ∩ N) + μstar (A \ N)
        ≤ 0 + μstar A := add_le_add' h1 h2
      _ = μstar A := zero_add _
  refine ⟨hnull, fun N _ hN A hAN => hnull A ?_⟩
  exact le_antisymm (hN ▸ μstar.mono hAN) (zero_le _)

end TratadoIntegracion.Chapter5.Caratheodory
