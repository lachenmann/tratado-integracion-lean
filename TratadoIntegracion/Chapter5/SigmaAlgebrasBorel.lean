import TratadoIntegracion.Chapter3.MultipleRiemann
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Capítulo 5, Sección 5.3 — `σ`-álgebras, topología local `ℓ_∞` en `ℝⁿ` y conjuntos de Borel

Certificación en nivel `lean-structural` sobre `ℝ` de los seis resultados de §5.3
de `TINT-C05 v1.0.0` (`choice-use: none` en todos los nodos):

- `TINT-DEF-00017` (§5.3.1): Álgebra, `σ`-álgebra, espacio medible y `σ`-álgebra generada `σ(ℰ)`.
- `TINT-PRO-00024` (§5.3.2): Estabilidad de `σ`-álgebras y minimalidad/monotonía de `σ(ℰ)`.
- `TINT-DEF-00018` (§5.3.3): Topología `ℓ_∞` local en `ℝⁿ`, compactos y cajas acotadas.
- `TINT-THM-00023` (§5.3.4): Propiedades topológicas básicas y teorema de Heine–Borel en `ℝⁿ`
  por bisección diádica determinista lexicográfica (separando explícitamente `K = ∅`).
- `TINT-DEF-00019` (§5.3.5): `σ`-álgebra de Borel `ℬ(ℝⁿ)` (y `ℬ(ℝ)`) y clases `G_δ`, `F_σ`.
- `TINT-PRO-00025` (§5.3.6): Generadores equivalentes de `ℬ(ℝⁿ)` y `ℬ(ℝ)`.

Sin importaciones de teoría de la medida, reales extendidos ni integración de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter5.SigmaAlgebrasBorel

open TratadoIntegracion.Chapter3.MultipleRiemann

/-! ### `TINT-DEF-00017` (§5.3.1): Álgebra, `σ`-álgebra, espacio medible y `σ(ℰ)` -/

/-- `TINT-DEF-00017`: Álgebra de conjuntos sobre un conjunto `X`. -/
structure TINT_DEF_00017_SetAlgebra (X : Type*) where
  sets : Set (Set X)
  univ_mem : Set.univ ∈ sets
  compl_mem : ∀ {E}, E ∈ sets → Eᶜ ∈ sets
  union_mem : ∀ {E F}, E ∈ sets → F ∈ sets → E ∪ F ∈ sets

/-- `TINT-DEF-00017`: `σ`-álgebra sobre un conjunto `X`. -/
structure TINT_DEF_00017_SigmaAlgebra (X : Type*) where
  sets : Set (Set X)
  univ_mem : Set.univ ∈ sets
  compl_mem : ∀ {E}, E ∈ sets → Eᶜ ∈ sets
  iUnion_mem : ∀ f : ℕ → Set X, (∀ n, f n ∈ sets) → (⋃ n, f n) ∈ sets

@[ext] lemma TINT_DEF_00017_SigmaAlgebra.ext {X : Type*}
    {M₁ M₂ : TINT_DEF_00017_SigmaAlgebra X} (h : M₁.sets = M₂.sets) : M₁ = M₂ := by
  cases M₁; cases M₂; congr

/-- `TINT-DEF-00017`: Espacio medible `(X, ℳ)`. -/
structure TINT_DEF_00017_MeasurableSpace (X : Type*) where
  sigma : TINT_DEF_00017_SigmaAlgebra X

/-- `TINT-DEF-00017`: `σ`-álgebra generada `σ(ℰ)` como intersección de todas las
`σ`-álgebras sobre `X` que contienen a `ℰ`. -/
def TINT_DEF_00017_generateSigmaAlgebra {X : Type*} (ℰ : Set (Set X)) :
    TINT_DEF_00017_SigmaAlgebra X where
  sets := { E | ∀ M : TINT_DEF_00017_SigmaAlgebra X, ℰ ⊆ M.sets → E ∈ M.sets }
  univ_mem := fun M _ => M.univ_mem
  compl_mem := fun hE M hM => M.compl_mem (hE M hM)
  iUnion_mem := fun f hf M hM => M.iUnion_mem f (fun n => hf n M hM)

/-! ### `TINT-PRO-00024` (§5.3.2): Estabilidad de `σ`-álgebras y minimalidad de `σ(ℰ)` -/

namespace TINT_DEF_00017_SigmaAlgebra

variable {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)

lemma empty_mem : (∅ : Set X) ∈ M.sets := by
  simpa using M.compl_mem M.univ_mem

lemma union_mem {E F : Set X} (hE : E ∈ M.sets) (hF : F ∈ M.sets) : E ∪ F ∈ M.sets := by
  have heq : E ∪ F = ⋃ n : ℕ, if n = 0 then E else F := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, by simpa⟩
      · exact ⟨1, by simpa⟩
    · rintro ⟨n, hn⟩
      by_cases h0 : n = 0
      · left; simpa [h0] using hn
      · right; simpa [h0] using hn
  rw [heq]
  refine M.iUnion_mem _ fun n => ?_
  by_cases h0 : n = 0 <;> simp [h0, hE, hF]

def toSetAlgebra (M : TINT_DEF_00017_SigmaAlgebra X) : TINT_DEF_00017_SetAlgebra X where
  sets := M.sets
  univ_mem := M.univ_mem
  compl_mem := M.compl_mem
  union_mem := M.union_mem

lemma inter_mem {E F : Set X} (hE : E ∈ M.sets) (hF : F ∈ M.sets) : E ∩ F ∈ M.sets := by
  have heq : E ∩ F = (Eᶜ ∪ Fᶜ)ᶜ := by ext x; simp
  rw [heq]
  exact M.compl_mem (M.union_mem (M.compl_mem hE) (M.compl_mem hF))

lemma iInter_mem (f : ℕ → Set X) (hf : ∀ n, f n ∈ M.sets) : (⋂ n, f n) ∈ M.sets := by
  have heq : (⋂ n, f n) = (⋃ n, (f n)ᶜ)ᶜ := by ext x; simp
  rw [heq]
  exact M.compl_mem (M.iUnion_mem (fun n => (f n)ᶜ) fun n => M.compl_mem (hf n))

lemma sdiff_mem {E F : Set X} (hE : E ∈ M.sets) (hF : F ∈ M.sets) : E \ F ∈ M.sets :=
  M.inter_mem hE (M.compl_mem hF)

lemma symmDiff_mem {E F : Set X} (hE : E ∈ M.sets) (hF : F ∈ M.sets) :
    symmDiff E F ∈ M.sets :=
  M.union_mem (M.sdiff_mem hE hF) (M.sdiff_mem hF hE)

lemma biUnion_finset_mem {ι : Type*} (s : Finset ι) (f : ι → Set X)
    (hf : ∀ i ∈ s, f i ∈ M.sets) : (⋃ i ∈ s, f i) ∈ M.sets := by
  classical
  induction s using Finset.induction with
  | empty => simpa using M.empty_mem
  | insert a s ha ih =>
    have h1 : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by ext x; simp
    rw [h1]
    exact M.union_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma biInter_finset_mem {ι : Type*} (s : Finset ι) (f : ι → Set X)
    (hf : ∀ i ∈ s, f i ∈ M.sets) : (⋂ i ∈ s, f i) ∈ M.sets := by
  classical
  induction s using Finset.induction with
  | empty => simpa using M.univ_mem
  | insert a s ha ih =>
    have h1 : (⋂ i ∈ insert a s, f i) = f a ∩ ⋂ i ∈ s, f i := by ext x; simp
    rw [h1]
    exact M.inter_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma biUnion_countable_mem {ι : Type*} {s : Set ι} (hs : s.Countable) (f : ι → Set X)
    (hf : ∀ i ∈ s, f i ∈ M.sets) : (⋃ i ∈ s, f i) ∈ M.sets := by
  by_cases hne : s.Nonempty
  · obtain ⟨g, hg⟩ := hs.exists_eq_range hne
    have hEq : (⋃ i ∈ s, f i) = ⋃ n : ℕ, f (g n) := by
      ext x
      simp only [Set.mem_iUnion, hg, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, hx⟩; exact ⟨n, hx⟩
      · rintro ⟨n, hx⟩; exact ⟨g n, ⟨n, rfl⟩, hx⟩
    rw [hEq]
    exact M.iUnion_mem _ fun n => hf (g n) (hg ▸ ⟨n, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simpa using M.empty_mem

end TINT_DEF_00017_SigmaAlgebra

/-- `TINT-PRO-00024` (Partes 1–2): Estabilidad de toda `σ`-álgebra bajo vacío, uniones e
intersecciones finitas y numerables, diferencias y diferencias simétricas. -/
theorem TINT_PRO_00024_stability {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    {E F : Set X} (hE : E ∈ M.sets) (hF : F ∈ M.sets) (f : ℕ → Set X) (hf : ∀ n, f n ∈ M.sets) :
    (∅ : Set X) ∈ M.sets ∧
    E ∪ F ∈ M.sets ∧
    E ∩ F ∈ M.sets ∧
    (⋂ n, f n) ∈ M.sets ∧
    E \ F ∈ M.sets ∧
    symmDiff E F ∈ M.sets :=
  ⟨M.empty_mem, M.union_mem hE hF, M.inter_mem hE hF, M.iInter_mem f hf,
   M.sdiff_mem hE hF, M.symmDiff_mem hE hF⟩

/-- `TINT-PRO-00024` (Parte 3): Minimalidad, monotonía, idempotencia y criterio de igualdad
de `σ`-álgebras generadas. -/
theorem TINT_PRO_00024_generate_minimal {X : Type*} (ℰ ℰ₁ ℰ₂ : Set (Set X))
    (M : TINT_DEF_00017_SigmaAlgebra X) :
    (ℰ ⊆ (TINT_DEF_00017_generateSigmaAlgebra ℰ).sets) ∧
    (ℰ ⊆ M.sets → (TINT_DEF_00017_generateSigmaAlgebra ℰ).sets ⊆ M.sets) ∧
    (ℰ₁ ⊆ ℰ₂ →
      (TINT_DEF_00017_generateSigmaAlgebra ℰ₁).sets ⊆
        (TINT_DEF_00017_generateSigmaAlgebra ℰ₂).sets) ∧
    ((TINT_DEF_00017_generateSigmaAlgebra M.sets) = M) ∧
    (ℰ₁ ⊆ (TINT_DEF_00017_generateSigmaAlgebra ℰ₂).sets →
      ℰ₂ ⊆ (TINT_DEF_00017_generateSigmaAlgebra ℰ₁).sets →
      TINT_DEF_00017_generateSigmaAlgebra ℰ₁ = TINT_DEF_00017_generateSigmaAlgebra ℰ₂) := by
  refine ⟨fun E hE N hN => hN hE,
    fun hEM E hE => hE M hEM,
    fun h12 E hE N hN => hE N (h12.trans hN),
    ?_,
    ?_⟩
  · ext E
    constructor
    · intro hE; exact hE M subset_rfl
    · intro hE N hN; exact hN hE
  · intro h12 h21
    ext E
    constructor
    · intro hE; exact hE (TINT_DEF_00017_generateSigmaAlgebra ℰ₂) h12
    · intro hE; exact hE (TINT_DEF_00017_generateSigmaAlgebra ℰ₁) h21

/-! ### `TINT-DEF-00018` (§5.3.3): Topología `ℓ_∞` local en `ℝⁿ`, compactos y cajas acotadas -/

/-- `TINT-DEF-00018`: Conjunto abierto en `ℝⁿ` (`Fin n → ℝ`) en la topología `ℓ_∞`
mediante las bolas cúbicas `TINT_DEF_00008_ballInf`. -/
def TINT_DEF_00018_IsOpenN {n : ℕ} (U : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ U, ∃ r > 0, TINT_DEF_00008_ballInf x r ⊆ U

/-- `TINT-DEF-00018`: Conjunto cerrado en `ℝⁿ`. -/
def TINT_DEF_00018_IsClosedN {n : ℕ} (F : Set (Fin n → ℝ)) : Prop :=
  TINT_DEF_00018_IsOpenN Fᶜ

/-- `TINT-DEF-00018`: Conjunto acotado en `ℝⁿ`. -/
def TINT_DEF_00018_IsBoundedN {n : ℕ} (E : Set (Fin n → ℝ)) : Prop :=
  ∃ M > 0, ∀ x ∈ E, ∀ i : Fin n, |x i| ≤ M

/-- `TINT-DEF-00018`: Conjunto compacto en `ℝⁿ` por propiedad de subcubrimiento finito de
todo cubrimiento abierto. -/
def TINT_DEF_00018_IsCompactN {n : ℕ} (K : Set (Fin n → ℝ)) : Prop :=
  ∀ 𝒰 : Set (Set (Fin n → ℝ)),
    (∀ U ∈ 𝒰, TINT_DEF_00018_IsOpenN U) →
    K ⊆ ⋃₀ 𝒰 →
    ∃ ℱ : Finset (Set (Fin n → ℝ)), (↑ℱ : Set (Set (Fin n → ℝ))) ⊆ 𝒰 ∧ K ⊆ ⋃ U ∈ ℱ, U

/-- Caja abierta acotada `∏_{i} (a_i, b_i)` (con `a_i < b_i`). -/
def TINT_DEF_00018_openBox {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { x | ∀ i : Fin n, a i < x i ∧ x i < b i }

/-- Caja cerrada acotada `∏_{i} [a_i, b_i]` (con `a_i ≤ b_i`). -/
def TINT_DEF_00018_closedBox {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { x | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i }

/-- Caja semiabierta acotada `∏_{i} (a_i, b_i]` (con `a_i < b_i`). -/
def TINT_DEF_00018_halfOpenBox {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { x | ∀ i : Fin n, a i < x i ∧ x i ≤ b i }

/-- Familias de cajas abiertas `𝒪_n`, cerradas `𝒞_n` y semiabiertas `ℋ_n`. -/
def TINT_DEF_00018_openBoxes (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  { E | ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ E = TINT_DEF_00018_openBox a b }

def TINT_DEF_00018_closedBoxes (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  { E | ∃ a b : Fin n → ℝ, (∀ i, a i ≤ b i) ∧ E = TINT_DEF_00018_closedBox a b }

def TINT_DEF_00018_halfOpenBoxes (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  { E | ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ E = TINT_DEF_00018_halfOpenBox a b }

/-! ### `TINT-THM-00023` (§5.3.4): Propiedades topológicas y teorema de Heine–Borel en `ℝⁿ` -/

lemma isOpenN_empty (n : ℕ) : TINT_DEF_00018_IsOpenN (∅ : Set (Fin n → ℝ)) :=
  fun _ hx => False.elim hx

lemma isOpenN_univ (n : ℕ) : TINT_DEF_00018_IsOpenN (Set.univ : Set (Fin n → ℝ)) :=
  fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩

lemma isOpenN_sUnion {n : ℕ} {𝒰 : Set (Set (Fin n → ℝ))}
    (h𝒰 : ∀ U ∈ 𝒰, TINT_DEF_00018_IsOpenN U) : TINT_DEF_00018_IsOpenN (⋃₀ 𝒰) := by
  rintro x ⟨U, hU, hxU⟩
  obtain ⟨r, hr, hsub⟩ := h𝒰 U hU x hxU
  exact ⟨r, hr, fun y hy => ⟨U, hU, hsub hy⟩⟩

lemma isOpenN_iUnion {n : ℕ} {ι : Type*} (U : ι → Set (Fin n → ℝ))
    (hU : ∀ α, TINT_DEF_00018_IsOpenN (U α)) : TINT_DEF_00018_IsOpenN (⋃ α, U α) := by
  intro x hx
  obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp hx
  obtain ⟨r, hr, hsub⟩ := hU α x hxα
  exact ⟨r, hr, fun y hy => Set.mem_iUnion.mpr ⟨α, hsub hy⟩⟩

lemma isOpenN_inter {n : ℕ} {U V : Set (Fin n → ℝ)}
    (hU : TINT_DEF_00018_IsOpenN U) (hV : TINT_DEF_00018_IsOpenN V) :
    TINT_DEF_00018_IsOpenN (U ∩ V) := by
  rintro x ⟨hxU, hxV⟩
  obtain ⟨r₁, hr₁, hsub₁⟩ := hU x hxU
  obtain ⟨r₂, hr₂, hsub₂⟩ := hV x hxV
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy => ⟨hsub₁ fun i => ?_, hsub₂ fun i => ?_⟩⟩
  · exact lt_of_lt_of_le (hy i) (min_le_left _ _)
  · exact lt_of_lt_of_le (hy i) (min_le_right _ _)

lemma isOpenN_ballInf {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    TINT_DEF_00018_IsOpenN (TINT_DEF_00008_ballInf x r) := by
  intro y hy
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun z _ i => Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let δ := Finset.univ.inf' hne (fun i : Fin n => r - |y i - x i|)
    have hδ : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro i _
      linarith [hy i]
    refine ⟨δ, hδ, fun z hz i => ?_⟩
    have hle : δ ≤ r - |y i - x i| := Finset.inf'_le _ (Finset.mem_univ i)
    have htri : |z i - x i| ≤ |z i - y i| + |y i - x i| := by
      simpa [sub_add_sub_cancel] using abs_add_le (z i - y i) (y i - x i)
    linarith [hz i]

lemma isOpenN_openBox {n : ℕ} (a b : Fin n → ℝ) :
    TINT_DEF_00018_IsOpenN (TINT_DEF_00018_openBox a b) := by
  intro x hx
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, zero_lt_one, fun _ _ i => Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let δ := Finset.univ.inf' hne (fun i : Fin n => min (x i - a i) (b i - x i))
    have hδ : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact lt_min (sub_pos.mpr (hx i).1) (sub_pos.mpr (hx i).2)
    refine ⟨δ, hδ, fun z hz i => ?_⟩
    have hle : δ ≤ min (x i - a i) (b i - x i) := Finset.inf'_le _ (Finset.mem_univ i)
    have h1 := abs_lt.mp (hz i)
    constructor <;> linarith [min_le_left (x i - a i) (b i - x i),
      min_le_right (x i - a i) (b i - x i)]

lemma isClosedN_closedBox {n : ℕ} (a b : Fin n → ℝ) :
    TINT_DEF_00018_IsClosedN (TINT_DEF_00018_closedBox a b) := by
  intro x hx
  simp only [Set.mem_compl_iff, TINT_DEF_00018_closedBox, Set.mem_setOf_eq, not_forall,
    not_and_or, not_le] at hx
  obtain ⟨i₀, hi₀ | hi₀⟩ := hx
  · refine ⟨a i₀ - x i₀, sub_pos.mpr hi₀, fun z hz hmem => ?_⟩
    have h1 := (abs_lt.mp (hz i₀)).2
    have h2 := (hmem i₀).1
    linarith
  · refine ⟨x i₀ - b i₀, sub_pos.mpr hi₀, fun z hz hmem => ?_⟩
    have h1 := (abs_lt.mp (hz i₀)).1
    have h2 := (hmem i₀).2
    linarith

lemma isOpenN_one_iff_isOpen (U : Set (Fin 1 → ℝ)) :
    TINT_DEF_00018_IsOpenN U ↔ IsOpen { t : ℝ | (fun _ : Fin 1 => t) ∈ U } := by
  rw [Metric.isOpen_iff]
  constructor
  · intro hU t ht
    obtain ⟨r, hr, hsub⟩ := hU (fun _ => t) ht
    refine ⟨r, hr, fun s hs => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hs
    exact hsub fun i => by simpa [Fin.eq_zero i] using hs
  · intro hU x hx
    have hx' : (fun _ : Fin 1 => x 0) ∈ U := by
      have heq : (fun _ : Fin 1 => x 0) = x := by ext i; rw [Fin.eq_zero i]
      rwa [heq]
    obtain ⟨r, hr, hsub⟩ := hU (x 0) hx'
    refine ⟨r, hr, fun y hy => ?_⟩
    have hball : y 0 ∈ Metric.ball (x 0) r := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hy 0
    have hy' : (fun _ : Fin 1 => y 0) ∈ U := hsub hball
    have heq : (fun _ : Fin 1 => y 0) = y := by ext i; rw [Fin.eq_zero i]
    rwa [← heq]

/-- `TINT-THM-00023` (Parte 1): Propiedades topológicas básicas de `𝒯_n`. -/
theorem TINT_THM_00023_open_basic (n : ℕ) (a b x : Fin n → ℝ) (r : ℝ)
    (U V : Set (Fin n → ℝ)) (𝒰 : Set (Set (Fin n → ℝ))) :
    TINT_DEF_00018_IsOpenN (∅ : Set (Fin n → ℝ)) ∧
    TINT_DEF_00018_IsOpenN (Set.univ : Set (Fin n → ℝ)) ∧
    ((∀ W ∈ 𝒰, TINT_DEF_00018_IsOpenN W) → TINT_DEF_00018_IsOpenN (⋃₀ 𝒰)) ∧
    (TINT_DEF_00018_IsOpenN U → TINT_DEF_00018_IsOpenN V → TINT_DEF_00018_IsOpenN (U ∩ V)) ∧
    TINT_DEF_00018_IsOpenN (TINT_DEF_00008_ballInf x r) ∧
    TINT_DEF_00018_IsOpenN (TINT_DEF_00018_openBox a b) ∧
    TINT_DEF_00018_IsClosedN (TINT_DEF_00018_closedBox a b) :=
  ⟨isOpenN_empty n, isOpenN_univ n, fun h => isOpenN_sUnion h,
   fun hU hV => isOpenN_inter hU hV, isOpenN_ballInf x r,
   isOpenN_openBox a b, isClosedN_closedBox a b⟩

lemma TINT_DEF_00018_IsCompactN.elim_indexed_cover {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : TINT_DEF_00018_IsCompactN K) {ι : Type*} (U : ι → Set (Fin n → ℝ))
    (hU : ∀ α, TINT_DEF_00018_IsOpenN (U α)) (hcov : K ⊆ ⋃ α, U α) :
    ∃ F : Finset ι, K ⊆ ⋃ α ∈ F, U α := by
  classical
  have hcov' : K ⊆ ⋃₀ (Set.range U) := by
    intro x hx
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp (hcov hx)
    exact ⟨U α, ⟨α, rfl⟩, hα⟩
  obtain ⟨ℱ, hℱ_sub, hℱ_cov⟩ := hK (Set.range U) (by rintro _ ⟨α, rfl⟩; exact hU α) hcov'
  let chooseIdx : Set (Fin n → ℝ) → Option ι := fun W =>
    if h : W ∈ Set.range U then some h.choose else none
  let F : Finset ι := ℱ.biUnion fun W =>
    match chooseIdx W with
    | some α => {α}
    | none => ∅
  refine ⟨F, fun x hx => ?_⟩
  obtain ⟨W, hW⟩ := Set.mem_iUnion.mp (hℱ_cov hx)
  obtain ⟨hWℱ, hxW⟩ := Set.mem_iUnion.mp hW
  have hW_mem : W ∈ Set.range U := hℱ_sub hWℱ
  let α := hW_mem.choose
  have hα_eq : U α = W := hW_mem.choose_spec
  refine Set.mem_iUnion.mpr ⟨α, Set.mem_iUnion.mpr ⟨?_, hα_eq.symm ▸ hxW⟩⟩
  refine Finset.mem_biUnion.mpr ⟨W, hWℱ, ?_⟩
  dsimp only [chooseIdx]
  rw [dif_pos hW_mem]
  exact Finset.mem_singleton_self _

/-- `TINT-THM-00023` (Parte 2): Subconjunto cerrado de compacto es compacto, unión finita
de compactos es compacta, y todo compacto (separando explícitamente `K = ∅`) es cerrado y
acotado. -/
theorem TINT_THM_00023_compact_basic {n : ℕ} :
    (∀ {K F : Set (Fin n → ℝ)}, TINT_DEF_00018_IsCompactN K → TINT_DEF_00018_IsClosedN F →
      F ⊆ K → TINT_DEF_00018_IsCompactN F) ∧
    (∀ {K₁ K₂ : Set (Fin n → ℝ)}, TINT_DEF_00018_IsCompactN K₁ → TINT_DEF_00018_IsCompactN K₂ →
      TINT_DEF_00018_IsCompactN (K₁ ∪ K₂)) ∧
    (∀ {K : Set (Fin n → ℝ)}, TINT_DEF_00018_IsCompactN K →
      TINT_DEF_00018_IsClosedN K ∧ TINT_DEF_00018_IsBoundedN K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K F hK hF hFK 𝒰 h𝒰 hcov
    classical
    let 𝒰' := insert Fᶜ 𝒰
    have h𝒰' : ∀ U ∈ 𝒰', TINT_DEF_00018_IsOpenN U := by
      intro U hU
      rcases Set.mem_insert_iff.mp hU with rfl | hU
      · exact hF
      · exact h𝒰 U hU
    have hcov' : K ⊆ ⋃₀ 𝒰' := by
      intro x hx
      by_cases hxF : x ∈ F
      · obtain ⟨U, hU, hxU⟩ := hcov hxF
        exact ⟨U, Set.mem_insert_of_mem _ hU, hxU⟩
      · exact ⟨Fᶜ, Set.mem_insert _ _, hxF⟩
    obtain ⟨ℱ', hℱ'sub, hℱ'cov⟩ := hK 𝒰' h𝒰' hcov'
    refine ⟨ℱ'.erase Fᶜ, ?_, ?_⟩
    · intro U hU
      have h1 := Finset.mem_erase.mp hU
      rcases Set.mem_insert_iff.mp (hℱ'sub h1.2) with hEq | hmem
      · exact False.elim (h1.1 hEq)
      · exact hmem
    · intro x hxF
      obtain ⟨U, hU⟩ := Set.mem_iUnion.mp (hℱ'cov (hFK hxF))
      obtain ⟨hUℱ, hxU⟩ := Set.mem_iUnion.mp hU
      have hne : U ≠ Fᶜ := fun hEq => (hEq ▸ hxU) hxF
      exact Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨hne, hUℱ⟩, hxU⟩⟩
  · intro K₁ K₂ hK₁ hK₂ 𝒰 h𝒰 hcov
    classical
    obtain ⟨ℱ₁, h1s, h1c⟩ := hK₁ 𝒰 h𝒰 (Set.subset_union_left.trans hcov)
    obtain ⟨ℱ₂, h2s, h2c⟩ := hK₂ 𝒰 h𝒰 (Set.subset_union_right.trans hcov)
    refine ⟨ℱ₁ ∪ ℱ₂, ?_, ?_⟩
    · intro U hU
      rcases Finset.mem_union.mp hU with h | h
      · exact h1s h
      · exact h2s h
    · rintro x (hx | hx)
      · obtain ⟨U, hU⟩ := Set.mem_iUnion.mp (h1c hx)
        obtain ⟨hU1, hxU⟩ := Set.mem_iUnion.mp hU
        exact Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨Finset.mem_union_left _ hU1, hxU⟩⟩
      · obtain ⟨U, hU⟩ := Set.mem_iUnion.mp (h2c hx)
        obtain ⟨hU2, hxU⟩ := Set.mem_iUnion.mp hU
        exact Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨Finset.mem_union_right _ hU2, hxU⟩⟩
  · intro K hK
    by_cases hKe : K = ∅
    · subst hKe
      exact ⟨by simpa [TINT_DEF_00018_IsClosedN] using isOpenN_univ n,
        ⟨1, zero_lt_one, fun _ hx => False.elim hx⟩⟩
    · have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
      have hbdd : TINT_DEF_00018_IsBoundedN K := by
        let B : ℕ → Set (Fin n → ℝ) := fun m =>
          TINT_DEF_00018_openBox (fun _ => -((m : ℝ) + 1)) (fun _ => (m : ℝ) + 1)
        have hcov : K ⊆ ⋃ m : ℕ, B m := by
          intro x _
          by_cases hn : n = 0
          · subst hn
            exact Set.mem_iUnion.mpr ⟨0, fun i => Fin.elim0 i⟩
          · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
              ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
            let M := Finset.univ.sup' hne (fun i : Fin n => |x i|)
            obtain ⟨m, hm⟩ := exists_nat_gt M
            refine Set.mem_iUnion.mpr ⟨m, fun i => ?_⟩
            have hi : |x i| ≤ M := Finset.le_sup' (fun i : Fin n => |x i|) (Finset.mem_univ i)
            have hlt : |x i| < (m : ℝ) + 1 := by linarith
            exact abs_lt.mp hlt
        obtain ⟨F, hFcov⟩ := hK.elim_indexed_cover B (fun m => isOpenN_openBox _ _) hcov
        have hFne : F.Nonempty := by
          obtain ⟨x, hx⟩ := hKne
          obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hFcov hx)
          exact ⟨m, (Set.mem_iUnion.mp hm).1⟩
        let M : ℝ := (F.max' hFne : ℝ) + 1
        refine ⟨M, by positivity, fun x hx i => ?_⟩
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hFcov hx)
        obtain ⟨hmF, hxm⟩ := Set.mem_iUnion.mp hm
        have hm_le : (m : ℝ) ≤ (F.max' hFne : ℝ) := by exact_mod_cast Finset.le_max' F m hmF
        have habs := abs_lt.mpr (hxm i)
        linarith
      have hclosed : TINT_DEF_00018_IsClosedN K := by
        intro x hx
        by_cases hn : n = 0
        · subst hn
          obtain ⟨y, hy⟩ := hKne
          have heq : y = x := by ext i; exact Fin.elim0 i
          exact False.elim (hx (heq ▸ hy))
        · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
            ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
          let distInf : (Fin n → ℝ) → ℝ := fun y => Finset.univ.sup' hne (fun i => |y i - x i|)
          have hdist_pos : ∀ y ∈ K, 0 < distInf y := by
            intro y hy
            have hne_yx : y ≠ x := fun hEq => hx (hEq ▸ hy)
            obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
              by_contra h; push Not at h; exact hne_yx (funext h)
            exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hi))
              (Finset.le_sup' (fun j => |y j - x j|) (Finset.mem_univ i))
          let U : K → Set (Fin n → ℝ) := fun y => TINT_DEF_00008_ballInf y.1 (distInf y.1 / 2)
          have hcov : K ⊆ ⋃ y : K, U y := by
            intro y hy
            refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, fun i => ?_⟩
            simp only [sub_self, abs_zero]
            exact half_pos (hdist_pos y hy)
          obtain ⟨F, hFcov⟩ := hK.elim_indexed_cover U (fun y => isOpenN_ballInf _ _) hcov
          have hFne : F.Nonempty := by
            obtain ⟨y, hy⟩ := hKne
            obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hFcov hy)
            exact ⟨z, (Set.mem_iUnion.mp hz).1⟩
          let r : ℝ := F.inf' hFne (fun y => distInf y.1 / 2)
          have hr : 0 < r := by
            rw [Finset.lt_inf'_iff]
            intro y _
            exact half_pos (hdist_pos y.1 y.2)
          refine ⟨r, hr, fun z hz hzK => ?_⟩
          obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hFcov hzK)
          obtain ⟨hyF, hzy⟩ := Set.mem_iUnion.mp hy
          have hr_le : r ≤ distInf y.1 / 2 := Finset.inf'_le _ hyF
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin n => |y.1 i - x i|)
          have htri : |y.1 i₀ - x i₀| ≤ |y.1 i₀ - z i₀| + |z i₀ - x i₀| := by
            simpa [sub_add_sub_cancel] using abs_add_le (y.1 i₀ - z i₀) (z i₀ - x i₀)
          have h1 : |y.1 i₀ - z i₀| < distInf y.1 / 2 := by
            rw [abs_sub_comm]; exact hzy i₀
          have h2 : |z i₀ - x i₀| < distInf y.1 / 2 := lt_of_lt_of_le (hz i₀) hr_le
          linarith
      exact ⟨hclosed, hbdd⟩

/-- Subcaja diádica `s`-ésima (`s < 2^n`) de una caja cerrada `[u, v]` en `ℝⁿ`. -/
private noncomputable def dyadicSubLower {n : ℕ} (u v : Fin n → ℝ) (s : ℕ) : Fin n → ℝ :=
  fun i => if Nat.testBit s i.val then (u i + v i) / 2 else u i

private noncomputable def dyadicSubUpper {n : ℕ} (u v : Fin n → ℝ) (s : ℕ) : Fin n → ℝ :=
  fun i => if Nat.testBit s i.val then v i else (u i + v i) / 2

private lemma dyadicSub_le {n : ℕ} {u v : Fin n → ℝ} (huv : ∀ i, u i ≤ v i) (s : ℕ) :
    ∀ i, dyadicSubLower u v s i ≤ dyadicSubUpper u v s i := by
  intro i
  unfold dyadicSubLower dyadicSubUpper
  split_ifs <;> linarith [huv i]

private lemma dyadicSub_subset {n : ℕ} {u v : Fin n → ℝ} (_ : ∀ i, u i ≤ v i) (s : ℕ) :
    TINT_DEF_00018_closedBox (dyadicSubLower u v s) (dyadicSubUpper u v s) ⊆
      TINT_DEF_00018_closedBox u v := by
  intro x hx i
  have hxi := hx i
  unfold dyadicSubLower dyadicSubUpper at hxi
  split_ifs at hxi <;> constructor <;> linarith

private lemma dyadicSub_width {n : ℕ} (u v : Fin n → ℝ) (s : ℕ) (i : Fin n) :
    dyadicSubUpper u v s i - dyadicSubLower u v s i = (v i - u i) / 2 := by
  unfold dyadicSubLower dyadicSubUpper
  split_ifs <;> ring

private lemma closedBox_subset_dyadicUnion {n : ℕ} (u v : Fin n → ℝ) :
    TINT_DEF_00018_closedBox u v ⊆
      ⋃ s ∈ Finset.range (2 ^ n),
        TINT_DEF_00018_closedBox (dyadicSubLower u v s) (dyadicSubUpper u v s) := by
  classical
  intro x hx
  let s : ℕ := ∑ i : Fin n, if (u i + v i) / 2 ≤ x i then 2 ^ i.val else 0
  have hbits : ∀ (k : ℕ) (f : Fin k → Bool),
      (∑ i : Fin k, if f i then 2 ^ i.val else 0) < 2 ^ k ∧
      ∀ j : Fin k, Nat.testBit (∑ i : Fin k, if f i then 2 ^ i.val else 0) j.val = f j := by
    intro k
    induction k with
    | zero =>
      intro f
      exact ⟨by simp, fun j => Fin.elim0 j⟩
    | succ k ih =>
      intro f
      let f' : Fin k → Bool := fun i => f i.castSucc
      have ⟨hlt', hbit'⟩ := ih f'
      have hsum : (∑ i : Fin (k + 1), if f i then 2 ^ i.val else 0) =
          (∑ i : Fin k, if f' i then 2 ^ i.val else 0) +
            (if f (Fin.last k) then 2 ^ k else 0) := by
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsum]
      set A := ∑ i : Fin k, if f' i then 2 ^ i.val else 0
      constructor
      · have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        cases hlast : f (Fin.last k) <;> simp <;> omega
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.val_last]
          cases hlast : f (Fin.last k)
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact Nat.testBit_lt_two_pow hlt'
          · simp only [↓reduceIte]
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hdiv : (A + 2 ^ k) / 2 ^ k = 1 := by
              have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
              rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt']
            rw [hdiv]; rfl
        · intro j'
          simp only [Fin.val_castSucc]
          cases hlast : f (Fin.last k)
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact hbit' j'
          · simp only [↓reduceIte]
            have hjlt : j'.val < k := j'.isLt
            change Nat.testBit (A + 2 ^ k) j'.val = f' j'
            rw [← hbit' j', Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
                Nat.shiftRight_eq_div_pow]
            have hdvd : 2 ^ j'.val ∣ 2 ^ k := Nat.pow_dvd_pow 2 (le_of_lt hjlt)
            obtain ⟨q, hq⟩ := hdvd
            have hqeven : 2 ∣ q := by
              have h1 : 2 ^ (j'.val + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjlt
              obtain ⟨r, hr⟩ := h1
              rw [pow_succ] at hr
              have hpos : 0 < 2 ^ j'.val := Nat.two_pow_pos j'.val
              have hqr : q = 2 * r := by
                apply Nat.eq_of_mul_eq_mul_left hpos
                linarith
              exact ⟨r, hqr⟩
            have hdiv : (A + 2 ^ k) / 2 ^ j'.val = A / 2 ^ j'.val + q := by
              rw [hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j'.val)]
            rw [hdiv]
            obtain ⟨r, rfl⟩ := hqeven
            simp [Nat.add_mod, Nat.mul_mod_right]
  let f : Fin n → Bool := fun i => decide ((u i + v i) / 2 ≤ x i)
  have ⟨hs_lt, hs_bit⟩ := hbits n f
  have hs_eq : s = ∑ i : Fin n, if f i then 2 ^ i.val else 0 := by
    simp [s, f]
  refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (hs_eq ▸ hs_lt), ?_⟩⟩
  intro i
  unfold dyadicSubLower dyadicSubUpper
  have hbi : Nat.testBit s i.val = f i := hs_eq ▸ hs_bit i
  rw [hbi]
  by_cases hmid : (u i + v i) / 2 ≤ x i
  · simp only [f, decide_eq_true_eq.mpr hmid, ↓reduceIte]
    exact ⟨hmid, (hx i).2⟩
  · simp only [f, decide_eq_false hmid, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(hx i).1, le_of_not_ge hmid⟩

/-- `TINT-THM-00023` (Parte 3a — Heine–Borel para cajas cerradas en `ℝⁿ`, sin elección):
Toda caja cerrada `∏_{i} [a_i, b_i]` es compacta mediante bisección diádica determinista. -/
theorem TINT_THM_00023_heine_borel_box {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) :
    TINT_DEF_00018_IsCompactN (TINT_DEF_00018_closedBox a b) := by
  classical
  intro 𝒰 h𝒰 hcov
  by_contra hno
  let NoFinCover : (Fin n → ℝ) → (Fin n → ℝ) → Prop := fun u v =>
    ¬ ∃ ℱ : Finset (Set (Fin n → ℝ)),
        (↑ℱ : Set (Set (Fin n → ℝ))) ⊆ 𝒰 ∧ TINT_DEF_00018_closedBox u v ⊆ ⋃ U ∈ ℱ, U
  have hstep : ∀ u v : Fin n → ℝ, NoFinCover u v →
      ∃ s < 2 ^ n, NoFinCover (dyadicSubLower u v s) (dyadicSubUpper u v s) := by
    intro u v hnf
    by_contra hall
    push Not at hall
    have hcov_sub : ∀ s ∈ Finset.range (2 ^ n),
        ∃ ℱ : Finset (Set (Fin n → ℝ)),
          (↑ℱ : Set (Set (Fin n → ℝ))) ⊆ 𝒰 ∧
          TINT_DEF_00018_closedBox (dyadicSubLower u v s) (dyadicSubUpper u v s) ⊆ ⋃ U ∈ ℱ, U :=
      fun s hs => not_not.mp (hall s (Finset.mem_range.mp hs))
    let F : Finset (Set (Fin n → ℝ)) :=
      (Finset.range (2 ^ n)).biUnion fun s =>
        if h : s ∈ Finset.range (2 ^ n) then (hcov_sub s h).choose else ∅
    apply hnf
    refine ⟨F, ?_, ?_⟩
    · intro U hU
      obtain ⟨s, hs, hUs⟩ := Finset.mem_biUnion.mp hU
      rw [dif_pos hs] at hUs
      exact (hcov_sub s hs).choose_spec.1 hUs
    · intro x hx
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (closedBox_subset_dyadicUnion u v hx)
      obtain ⟨hs_mem, hxs⟩ := Set.mem_iUnion.mp hs
      obtain ⟨U, hU⟩ := Set.mem_iUnion.mp ((hcov_sub s hs_mem).choose_spec.2 hxs)
      obtain ⟨hUs, hxU⟩ := Set.mem_iUnion.mp hU
      refine Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨?_, hxU⟩⟩
      exact Finset.mem_biUnion.mpr ⟨s, hs_mem, by rw [dif_pos hs_mem]; exact hUs⟩
  -- Definición recursiva determinista tomando el mínimo índice `s < 2^n` vía `Nat.find`
  let nextBox : ((Fin n → ℝ) × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin n → ℝ)) := fun p =>
    if h : ∃ s < 2 ^ n, NoFinCover (dyadicSubLower p.1 p.2 s) (dyadicSubUpper p.1 p.2 s) then
      let s := Nat.find h
      (dyadicSubLower p.1 p.2 s, dyadicSubUpper p.1 p.2 s)
    else p
  let seq : ℕ → ((Fin n → ℝ) × (Fin n → ℝ)) := fun k => Nat.rec (a, b) (fun _ p => nextBox p) k
  have hseq_prop : ∀ k : ℕ,
      (∀ i, (seq k).1 i ≤ (seq k).2 i) ∧
      NoFinCover (seq k).1 (seq k).2 ∧
      (∀ i, (seq k).2 i - (seq k).1 i = (b i - a i) / 2 ^ k) ∧
      (TINT_DEF_00018_closedBox (seq k).1 (seq k).2 ⊆ TINT_DEF_00018_closedBox a b) := by
    intro k
    induction k with
    | zero =>
      exact ⟨hab, hno, fun i => by simp [seq], subset_rfl⟩
    | succ k ih =>
      rcases ih with ⟨hle, hnf, hwid, hsub⟩
      have hex := hstep (seq k).1 (seq k).2 hnf
      have hseq_succ : seq (k + 1) =
          (dyadicSubLower (seq k).1 (seq k).2 (Nat.find hex),
           dyadicSubUpper (seq k).1 (seq k).2 (Nat.find hex)) := by
        show nextBox (seq k) = _
        simp [nextBox, dif_pos hex]
      rw [hseq_succ]
      refine ⟨dyadicSub_le hle _, (Nat.find_spec hex).2, fun i => ?_,
        (dyadicSub_subset hle _).trans hsub⟩
      rw [dyadicSub_width, hwid i, pow_succ]
      ring
  have hmono_l : ∀ i : Fin n, Monotone (fun k => (seq k).1 i) := by
    intro i
    refine monotone_nat_of_le_succ fun k => ?_
    have ⟨hle, hnf, _, _⟩ := hseq_prop k
    have hex := hstep (seq k).1 (seq k).2 hnf
    have hseq_succ : seq (k + 1) =
        (dyadicSubLower (seq k).1 (seq k).2 (Nat.find hex),
         dyadicSubUpper (seq k).1 (seq k).2 (Nat.find hex)) := by
      show nextBox (seq k) = _
      simp [nextBox, dif_pos hex]
    rw [hseq_succ]
    dsimp only [dyadicSubLower]
    split_ifs <;> linarith [hle i]
  have hanti_u : ∀ i : Fin n, Antitone (fun k => (seq k).2 i) := by
    intro i
    refine antitone_nat_of_succ_le fun k => ?_
    have ⟨hle, hnf, _, _⟩ := hseq_prop k
    have hex := hstep (seq k).1 (seq k).2 hnf
    have hseq_succ : seq (k + 1) =
        (dyadicSubLower (seq k).1 (seq k).2 (Nat.find hex),
         dyadicSubUpper (seq k).1 (seq k).2 (Nat.find hex)) := by
      show nextBox (seq k) = _
      simp [nextBox, dif_pos hex]
    rw [hseq_succ]
    dsimp only [dyadicSubUpper]
    split_ifs <;> linarith [hle i]
  -- Punto común `x*` en la intersección coordenada a coordenada
  let xstar : Fin n → ℝ := fun i => sSup (Set.range fun k => (seq k).1 i)
  have hxstar_mem : ∀ k : ℕ, xstar ∈ TINT_DEF_00018_closedBox (seq k).1 (seq k).2 := by
    intro k i
    have hbdd : BddAbove (Set.range fun m => (seq m).1 i) := by
      refine ⟨(seq k).2 i, ?_⟩
      rintro _ ⟨m, rfl⟩
      rcases le_total m k with hmk | hkm
      · exact le_trans (hmono_l i hmk) ((hseq_prop k).1 i)
      · exact le_trans ((hseq_prop m).1 i) (hanti_u i hkm)
    exact ⟨le_csSup hbdd ⟨k, rfl⟩,
      csSup_le ⟨(seq 0).1 i, 0, rfl⟩ (by
        rintro _ ⟨m, rfl⟩
        rcases le_total m k with hmk | hkm
        · exact le_trans (hmono_l i hmk) ((hseq_prop k).1 i)
        · exact le_trans ((hseq_prop m).1 i) (hanti_u i hkm))⟩
  have hxstar_ab : xstar ∈ TINT_DEF_00018_closedBox a b := (hseq_prop 0).2.2.2 (hxstar_mem 0)
  obtain ⟨U₀, hU₀_mem, hxstar_U₀⟩ := hcov hxstar_ab
  obtain ⟨r, hr, hball_sub⟩ := h𝒰 U₀ hU₀_mem xstar hxstar_U₀
  let L : ℝ := if hn : n = 0 then 0 else
    Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => b i - a i)
  have hL_ge : ∀ i : Fin n, b i - a i ≤ L := by
    intro i
    have hn : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    simp only [L, dif_neg hn]
    exact Finset.le_sup' (fun j : Fin n => b j - a j) (Finset.mem_univ i)
  have hL_nn : 0 ≤ L := by
    by_cases hn : n = 0
    · simp [L, dif_pos hn]
    · have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      exact le_trans (sub_nonneg.mpr (hab i0)) (hL_ge i0)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (L / r)
  have hpow : L / 2 ^ k₀ < r := by
    have hk_lt_pow : (k₀ : ℝ) < (2 : ℝ) ^ k₀ := by
      exact_mod_cast Nat.lt_two_pow_self (n := k₀)
    have h2pos : (0 : ℝ) < 2 ^ k₀ := by positivity
    rw [div_lt_iff₀ h2pos]
    have h1 : L < r * (k₀ : ℝ) := by
      have := (div_lt_iff₀ hr).mp hk₀
      linarith
    have h2 : r * (k₀ : ℝ) < r * (2 : ℝ) ^ k₀ := mul_lt_mul_of_pos_left hk_lt_pow hr
    linarith
  have hbox_sub_U₀ : TINT_DEF_00018_closedBox (seq k₀).1 (seq k₀).2 ⊆ U₀ := by
    intro y hy
    apply hball_sub
    intro i
    have hyi := hy i
    have hxi := hxstar_mem k₀ i
    have hwid := (hseq_prop k₀).2.2.1 i
    have hle : |y i - xstar i| ≤ (seq k₀).2 i - (seq k₀).1 i :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hle2 : (seq k₀).2 i - (seq k₀).1 i ≤ L / 2 ^ k₀ := by
      rw [hwid]
      exact div_le_div_of_nonneg_right (hL_ge i) (by positivity)
    exact lt_of_le_of_lt (le_trans hle hle2) hpow
  apply (hseq_prop k₀).2.1
  refine ⟨{U₀}, by simp [hU₀_mem], fun y hy => ?_⟩
  exact Set.mem_iUnion.mpr ⟨U₀, Set.mem_iUnion.mpr ⟨Finset.mem_singleton_self U₀, hbox_sub_U₀ hy⟩⟩

/-- `TINT-THM-00023` (Parte 3b — Teorema de Heine–Borel en `ℝⁿ`):
`K ⊆ ℝⁿ` es compacto si y sólo si es cerrado y acotado. -/
theorem TINT_THM_00023_heine_borel {n : ℕ} (K : Set (Fin n → ℝ)) :
    TINT_DEF_00018_IsCompactN K ↔ TINT_DEF_00018_IsClosedN K ∧ TINT_DEF_00018_IsBoundedN K := by
  constructor
  · exact TINT_THM_00023_compact_basic.2.2
  · rintro ⟨hclosed, M, hM, hbdd⟩
    have hbox := TINT_THM_00023_heine_borel_box (fun _ : Fin n => -M) (fun _ : Fin n => M)
      (fun _ => by linarith)
    have hsub : K ⊆ TINT_DEF_00018_closedBox (fun _ : Fin n => -M) (fun _ : Fin n => M) :=
      fun x hx i => abs_le.mp (hbdd x hx i)
    exact TINT_THM_00023_compact_basic.1 hbox hclosed hsub

/-! ### `TINT-DEF-00019` (§5.3.5): `σ`-álgebra de Borel `ℬ(ℝⁿ)` y clases `G_δ`, `F_σ` -/

/-- `TINT-DEF-00019`: `σ`-álgebra de Borel `ℬ(ℝⁿ) := σ(𝒯_n)`. -/
def TINT_DEF_00019_borelSigma (n : ℕ) : TINT_DEF_00017_SigmaAlgebra (Fin n → ℝ) :=
  TINT_DEF_00017_generateSigmaAlgebra { U | TINT_DEF_00018_IsOpenN U }

/-- `TINT-DEF-00019`: `σ`-álgebra de Borel `ℬ(ℝ)` en la recta real `ℝ`. -/
def TINT_DEF_00019_borelSigmaR : TINT_DEF_00017_SigmaAlgebra ℝ :=
  TINT_DEF_00017_generateSigmaAlgebra { U : Set ℝ | IsOpen U }

/-- `TINT-DEF-00019`: Clase `G_δ` (intersecciones numerables de abiertos en `ℝⁿ`). -/
def TINT_DEF_00019_IsGDelta {n : ℕ} (G : Set (Fin n → ℝ)) : Prop :=
  ∃ U : ℕ → Set (Fin n → ℝ), (∀ k, TINT_DEF_00018_IsOpenN (U k)) ∧ G = ⋂ k, U k

/-- `TINT-DEF-00019`: Clase `F_σ` (uniones numerables de cerrados en `ℝⁿ`). -/
def TINT_DEF_00019_IsFSigma {n : ℕ} (F : Set (Fin n → ℝ)) : Prop :=
  ∃ C : ℕ → Set (Fin n → ℝ), (∀ k, TINT_DEF_00018_IsClosedN (C k)) ∧ F = ⋃ k, C k

lemma TINT_DEF_00019_open_mem_borel {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : TINT_DEF_00018_IsOpenN U) : U ∈ (TINT_DEF_00019_borelSigma n).sets :=
  fun _ hM => hM hU

lemma TINT_DEF_00019_closed_mem_borel {n : ℕ} {F : Set (Fin n → ℝ)}
    (hF : TINT_DEF_00018_IsClosedN F) : F ∈ (TINT_DEF_00019_borelSigma n).sets := by
  have heq : F = (Fᶜ)ᶜ := (compl_compl F).symm
  rw [heq]
  exact (TINT_DEF_00019_borelSigma n).compl_mem (TINT_DEF_00019_open_mem_borel hF)

lemma TINT_DEF_00019_gDelta_mem_borel {n : ℕ} {G : Set (Fin n → ℝ)}
    (hG : TINT_DEF_00019_IsGDelta G) : G ∈ (TINT_DEF_00019_borelSigma n).sets := by
  obtain ⟨U, hU, rfl⟩ := hG
  exact (TINT_DEF_00019_borelSigma n).iInter_mem U fun k => TINT_DEF_00019_open_mem_borel (hU k)

lemma TINT_DEF_00019_fSigma_mem_borel {n : ℕ} {F : Set (Fin n → ℝ)}
    (hF : TINT_DEF_00019_IsFSigma F) : F ∈ (TINT_DEF_00019_borelSigma n).sets := by
  obtain ⟨C, hC, rfl⟩ := hF
  exact (TINT_DEF_00019_borelSigma n).iUnion_mem C fun k => TINT_DEF_00019_closed_mem_borel (hC k)

/-! ### `TINT-PRO-00025` (§5.3.6): Generadores equivalentes de `ℬ(ℝⁿ)` y `ℬ(ℝ)` -/

/-- Familia `𝒬_n^{ab}` de cajas abiertas con vértices racionales en `ℝⁿ`. -/
def TINT_PRO_00025_ratOpenBoxes (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  { E | ∃ p q : Fin n → ℚ,
      (∀ i, p i < q i) ∧
      E = TINT_DEF_00018_openBox (fun i => (p i : ℝ)) (fun i => (q i : ℝ)) }

/-- `TINT-PRO-00025` (Parte 1): `𝒬_n^{ab}` es numerable y todo abierto de `ℝⁿ` es unión
numerable de cajas de `𝒬_n^{ab}`. -/
theorem TINT_PRO_00025_open_eq_countable_union_ratBoxes (n : ℕ) :
    (TINT_PRO_00025_ratOpenBoxes n).Countable ∧
    ∀ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U →
      ∃ ℱ : Set (Set (Fin n → ℝ)), ℱ ⊆ TINT_PRO_00025_ratOpenBoxes n ∧
        ℱ.Countable ∧ U = ⋃₀ ℱ := by
  have hcount : (TINT_PRO_00025_ratOpenBoxes n).Countable := by
    let pairToBox : (Fin n → ℚ) × (Fin n → ℚ) → Set (Fin n → ℝ) := fun pq =>
      TINT_DEF_00018_openBox (fun i => (pq.1 i : ℝ)) (fun i => (pq.2 i : ℝ))
    have hsub : TINT_PRO_00025_ratOpenBoxes n ⊆ Set.range pairToBox := by
      rintro _ ⟨p, q, _, rfl⟩
      exact ⟨(p, q), rfl⟩
    exact (Set.countable_range pairToBox).mono hsub
  refine ⟨hcount, fun U hU => ?_⟩
  let ℱ := { R ∈ TINT_PRO_00025_ratOpenBoxes n | R ⊆ U }
  refine ⟨ℱ, fun _ h => h.1, hcount.mono (fun _ h => h.1), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := hU x hx
    have hex : ∀ i : Fin n, ∃ p q : ℚ,
        x i - r < (p : ℝ) ∧ (p : ℝ) < x i ∧ x i < (q : ℝ) ∧ (q : ℝ) < x i + r := by
      intro i
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x i - r < x i by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x i < x i + r by linarith)
      exact ⟨p, q, hp1, hp2, hq1, hq2⟩
    classical
    let p : Fin n → ℚ := fun i => (hex i).choose
    let q : Fin n → ℚ := fun i => (hex i).choose_spec.choose
    have hpq : ∀ i, x i - r < (p i : ℝ) ∧ (p i : ℝ) < x i ∧
        x i < (q i : ℝ) ∧ (q i : ℝ) < x i + r := fun i => (hex i).choose_spec.choose_spec
    let R := TINT_DEF_00018_openBox (fun i => (p i : ℝ)) (fun i => (q i : ℝ))
    refine ⟨R, ⟨⟨p, q, fun i => by exact_mod_cast lt_trans (hpq i).2.1 (hpq i).2.2.1, rfl⟩, ?_⟩,
      fun i => ⟨(hpq i).2.1, (hpq i).2.2.1⟩⟩
    intro y hy
    apply hball
    intro i
    have h1 := hy i
    have h2 := hpq i
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨R, hR, hxR⟩
    exact hR.2 hxR

/-- `TINT-PRO-00025` (Parte 2): Todos los generadores clásicos en `ℝⁿ` (cerrados, cajas
abiertas, cajas abiertas racionales, cajas cerradas y cajas semiabiertas) generan la misma
`σ`-álgebra `ℬ(ℝⁿ)`. -/
theorem TINT_PRO_00025_borel_generators_Rn (n : ℕ) :
    TINT_DEF_00017_generateSigmaAlgebra { F | TINT_DEF_00018_IsClosedN F } =
      TINT_DEF_00019_borelSigma n ∧
    TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_openBoxes n) =
      TINT_DEF_00019_borelSigma n ∧
    TINT_DEF_00017_generateSigmaAlgebra (TINT_PRO_00025_ratOpenBoxes n) =
      TINT_DEF_00019_borelSigma n ∧
    TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_closedBoxes n) =
      TINT_DEF_00019_borelSigma n ∧
    TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_halfOpenBoxes n) =
      TINT_DEF_00019_borelSigma n := by
  have hEqCrit := fun ℰ₁ ℰ₂ h12 h21 =>
    (TINT_PRO_00024_generate_minimal ℰ₁ ℰ₁ ℰ₂ (TINT_DEF_00019_borelSigma n)).2.2.2.2 h12 h21
  have hClosed :
      TINT_DEF_00017_generateSigmaAlgebra { F | TINT_DEF_00018_IsClosedN F } =
        TINT_DEF_00019_borelSigma n := by
    apply hEqCrit
    · intro F hF; exact TINT_DEF_00019_closed_mem_borel hF
    · intro U hU
      have hUc : TINT_DEF_00018_IsClosedN Uᶜ := by simpa [TINT_DEF_00018_IsClosedN] using hU
      have hmem : Uᶜ ∈ (TINT_DEF_00017_generateSigmaAlgebra { F | TINT_DEF_00018_IsClosedN F }).sets :=
        fun _ hM => hM hUc
      simpa using (TINT_DEF_00017_generateSigmaAlgebra { F | TINT_DEF_00018_IsClosedN F }).compl_mem hmem
  have hRat :
      TINT_DEF_00017_generateSigmaAlgebra (TINT_PRO_00025_ratOpenBoxes n) =
        TINT_DEF_00019_borelSigma n := by
    apply hEqCrit
    · rintro _ ⟨p, q, _, rfl⟩
      exact TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _)
    · intro U hU
      obtain ⟨ℱ, hℱ_sub, hℱ_cnt, rfl⟩ :=
        (TINT_PRO_00025_open_eq_countable_union_ratBoxes n).2 U hU
      rw [Set.sUnion_eq_biUnion]
      exact (TINT_DEF_00017_generateSigmaAlgebra (TINT_PRO_00025_ratOpenBoxes n)).biUnion_countable_mem
        hℱ_cnt id fun R hR _ hM => hM (hℱ_sub hR)
  have hOpen :
      TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_openBoxes n) =
        TINT_DEF_00019_borelSigma n := by
    rw [← hRat]
    apply hEqCrit
    · rintro _ ⟨a, b, _, rfl⟩
      rw [hRat]
      exact TINT_DEF_00019_open_mem_borel (isOpenN_openBox a b)
    · rintro _ ⟨p, q, hpq, rfl⟩
      exact fun _ hM => hM ⟨fun i => (p i : ℝ), fun i => (q i : ℝ),
        fun i => by dsimp only; exact_mod_cast hpq i, rfl⟩
  have hClosedBox :
      TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_closedBoxes n) =
        TINT_DEF_00019_borelSigma n := by
    rw [← hOpen]
    apply hEqCrit
    · rintro _ ⟨a, b, _, rfl⟩
      rw [hOpen]
      exact TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox a b)
    · rintro _ ⟨a, b, hab, rfl⟩
      by_cases hn : n = 0
      · subst hn
        have heq : TINT_DEF_00018_openBox a b = TINT_DEF_00018_closedBox a b := by
          ext x; simp [TINT_DEF_00018_openBox, TINT_DEF_00018_closedBox]
        rw [heq]
        exact fun _ hM => hM ⟨a, b, fun i => Fin.elim0 i, rfl⟩
      · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
        let d := Finset.univ.inf' hne (fun i : Fin n => b i - a i)
        have hd : 0 < d := by
          rw [Finset.lt_inf'_iff]; intro i _; exact sub_pos.mpr (hab i)
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / d)
        let C : ℕ → Set (Fin n → ℝ) := fun k =>
          TINT_DEF_00018_closedBox
            (fun i => a i + 1 / ((k + m₀ + 1 : ℕ) : ℝ))
            (fun i => b i - 1 / ((k + m₀ + 1 : ℕ) : ℝ))
        have hEq : TINT_DEF_00018_openBox a b = ⋃ k : ℕ, C k := by
          ext x
          simp only [TINT_DEF_00018_openBox, Set.mem_setOf_eq, Set.mem_iUnion, C,
            TINT_DEF_00018_closedBox]
          constructor
          · intro hx
            let δ := Finset.univ.inf' hne (fun i : Fin n => min (x i - a i) (b i - x i))
            have hδ : 0 < δ := by
              rw [Finset.lt_inf'_iff]; intro i _
              exact lt_min (sub_pos.mpr (hx i).1) (sub_pos.mpr (hx i).2)
            obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
            refine ⟨k, fun i => ?_⟩
            have hle : δ ≤ min (x i - a i) (b i - x i) := Finset.inf'_le _ (Finset.mem_univ i)
            have hkm : (1 : ℝ) / ((k + m₀ + 1 : ℕ) : ℝ) < δ := by
              have hpos : (0 : ℝ) < ((k + m₀ + 1 : ℕ) : ℝ) := by positivity
              rw [div_lt_iff₀ hpos]
              have h1 : 1 < δ * (k : ℝ) := by
                have := (div_lt_iff₀ hδ).mp hk; linarith
              have h2 : (k : ℝ) ≤ ((k + m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + m₀ + 1)
              nlinarith
            constructor <;> linarith [min_le_left (x i - a i) (b i - x i),
              min_le_right (x i - a i) (b i - x i)]
          · rintro ⟨k, hxk⟩ i
            have hpos : (0 : ℝ) < 1 / ((k + m₀ + 1 : ℕ) : ℝ) := by positivity
            constructor <;> linarith [(hxk i).1, (hxk i).2]
        rw [hEq]
        refine (TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_closedBoxes n)).iUnion_mem C fun k => ?_
        refine fun _ hM => hM ⟨_, _, fun i => ?_, rfl⟩
        have hpos : (0 : ℝ) < ((k + m₀ + 1 : ℕ) : ℝ) := by positivity
        have h2d : 2 / ((k + m₀ + 1 : ℕ) : ℝ) < d := by
          rw [div_lt_iff₀ hpos]
          have h1 : 2 < d * (m₀ : ℝ) := by
            have := (div_lt_iff₀ hd).mp hm₀; linarith
          have h2 : (m₀ : ℝ) ≤ ((k + m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m₀ ≤ k + m₀ + 1)
          nlinarith
        have hdi : d ≤ b i - a i := Finset.inf'_le _ (Finset.mem_univ i)
        have h2e : (2 : ℝ) / ((k + m₀ + 1 : ℕ) : ℝ) =
            1 / ((k + m₀ + 1 : ℕ) : ℝ) + 1 / ((k + m₀ + 1 : ℕ) : ℝ) := by ring
        linarith
  have hHalf :
      TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_halfOpenBoxes n) =
        TINT_DEF_00019_borelSigma n := by
    rw [← hOpen]
    apply hEqCrit
    · rintro _ ⟨a, b, hab, rfl⟩
      have hEq : TINT_DEF_00018_halfOpenBox a b =
          ⋂ k : ℕ, TINT_DEF_00018_openBox a (fun i => b i + 1 / ((k : ℝ) + 1)) := by
        ext x
        simp only [TINT_DEF_00018_halfOpenBox, TINT_DEF_00018_openBox, Set.mem_setOf_eq,
          Set.mem_iInter]
        constructor
        · intro hx k i
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          exact ⟨(hx i).1, by linarith [(hx i).2]⟩
        · intro hx i
          refine ⟨(hx 0 i).1, ?_⟩
          by_contra hgt
          push Not at hgt
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
          linarith [(hx k i).2]
      rw [hEq]
      refine (TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_openBoxes n)).iInter_mem _ fun k => ?_
      refine fun _ hM => hM ⟨a, fun i => b i + 1 / ((k : ℝ) + 1), fun i => ?_, rfl⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [hab i]
    · rintro _ ⟨a, b, hab, rfl⟩
      by_cases hn : n = 0
      · subst hn
        have heq : TINT_DEF_00018_openBox a b = TINT_DEF_00018_halfOpenBox a b := by
          ext x; simp [TINT_DEF_00018_openBox, TINT_DEF_00018_halfOpenBox]
        rw [heq]
        exact fun _ hM => hM ⟨a, b, fun i => Fin.elim0 i, rfl⟩
      · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
        let d := Finset.univ.inf' hne (fun i : Fin n => b i - a i)
        have hd : 0 < d := by
          rw [Finset.lt_inf'_iff]; intro i _; exact sub_pos.mpr (hab i)
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / d)
        let H : ℕ → Set (Fin n → ℝ) := fun k =>
          TINT_DEF_00018_halfOpenBox a (fun i => b i - 1 / ((k + m₀ + 1 : ℕ) : ℝ))
        have hEq : TINT_DEF_00018_openBox a b = ⋃ k : ℕ, H k := by
          ext x
          simp only [TINT_DEF_00018_openBox, Set.mem_setOf_eq, Set.mem_iUnion, H,
            TINT_DEF_00018_halfOpenBox]
          constructor
          · intro hx
            let δ := Finset.univ.inf' hne (fun i : Fin n => b i - x i)
            have hδ : 0 < δ := by
              rw [Finset.lt_inf'_iff]; intro i _; exact sub_pos.mpr (hx i).2
            obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
            refine ⟨k, fun i => ⟨(hx i).1, ?_⟩⟩
            have hle : δ ≤ b i - x i := Finset.inf'_le _ (Finset.mem_univ i)
            have hkm : (1 : ℝ) / ((k + m₀ + 1 : ℕ) : ℝ) < δ := by
              have hpos : (0 : ℝ) < ((k + m₀ + 1 : ℕ) : ℝ) := by positivity
              rw [div_lt_iff₀ hpos]
              have h1 : 1 < δ * (k : ℝ) := by
                have := (div_lt_iff₀ hδ).mp hk; linarith
              have h2 : (k : ℝ) ≤ ((k + m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + m₀ + 1)
              nlinarith
            linarith
          · rintro ⟨k, hxk⟩ i
            have hpos : (0 : ℝ) < 1 / ((k + m₀ + 1 : ℕ) : ℝ) := by positivity
            exact ⟨(hxk i).1, by linarith [(hxk i).2]⟩
        rw [hEq]
        refine (TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_halfOpenBoxes n)).iUnion_mem H fun k => ?_
        refine fun _ hM => hM ⟨a, fun i => b i - 1 / ((k + m₀ + 1 : ℕ) : ℝ), fun i => ?_, rfl⟩
        have hpos : (0 : ℝ) < ((k + m₀ + 1 : ℕ) : ℝ) := by positivity
        have h1d : 1 / ((k + m₀ + 1 : ℕ) : ℝ) < d := by
          rw [div_lt_iff₀ hpos]
          have h1 : 1 < d * (m₀ : ℝ) := by
            have := (div_lt_iff₀ hd).mp hm₀; linarith
          have h2 : (m₀ : ℝ) ≤ ((k + m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m₀ ≤ k + m₀ + 1)
          nlinarith
        have hdi : d ≤ b i - a i := Finset.inf'_le _ (Finset.mem_univ i)
        have h2e : (2 : ℝ) / ((k + m₀ + 1 : ℕ) : ℝ) =
            1 / ((k + m₀ + 1 : ℕ) : ℝ) + 1 / ((k + m₀ + 1 : ℕ) : ℝ) := by ring
        linarith
  exact ⟨hClosed, hOpen, hRat, hClosedBox, hHalf⟩

/-- `TINT-PRO-00025` (Parte 3): En `ℝ`, cada una de las cuatro familias de rayos
`(-∞, a]`, `(a, +∞)`, `(-∞, a)`, `[a, +∞)` genera la `σ`-álgebra de Borel `ℬ(ℝ)`. -/
theorem TINT_PRO_00025_borel_generators_R :
    TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ a : ℝ, E = Set.Iic a } =
      TINT_DEF_00019_borelSigmaR ∧
    TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ a : ℝ, E = Set.Ioi a } =
      TINT_DEF_00019_borelSigmaR ∧
    TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ a : ℝ, E = Set.Iio a } =
      TINT_DEF_00019_borelSigmaR ∧
    TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ a : ℝ, E = Set.Ici a } =
      TINT_DEF_00019_borelSigmaR := by
  have hEqCrit := fun ℰ₁ ℰ₂ h12 h21 =>
    (TINT_PRO_00024_generate_minimal ℰ₁ ℰ₁ ℰ₂ TINT_DEF_00019_borelSigmaR).2.2.2.2 h12 h21
  have hOpen_from_Ioo :
      TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ a b : ℝ, E = Set.Ioo a b } =
        TINT_DEF_00019_borelSigmaR := by
    apply hEqCrit
    · rintro _ ⟨a, b, rfl⟩ _ hM; exact hM (Set.mem_setOf_eq.mpr isOpen_Ioo)
    · intro U hU
      have hUopen : IsOpen U := Set.mem_setOf_eq.mp hU
      let ℱ : Set (Set ℝ) :=
        { R | (∃ p q : ℚ, R = Set.Ioo (p : ℝ) (q : ℝ)) ∧ R ⊆ U }
      have hcnt : ℱ.Countable := by
        have hsub : ℱ ⊆ Set.range (fun pq : ℚ × ℚ => Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ)) := by
          rintro _ ⟨⟨p, q, rfl⟩, _⟩; exact ⟨(p, q), rfl⟩
        exact (Set.countable_range _).mono hsub
      have hEq : U = ⋃ R ∈ ℱ, R := by
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · intro hx
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen x hx
          obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - r < x by linarith)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + r by linarith)
          refine ⟨Set.Ioo (p : ℝ) (q : ℝ), ⟨⟨p, q, rfl⟩, fun y hy => ?_⟩, hp2, hq1⟩
          apply hball
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · rintro ⟨R, hR, hxR⟩; exact hR.2 hxR
      rw [hEq]
      exact (TINT_DEF_00017_generateSigmaAlgebra _).biUnion_countable_mem hcnt id
        fun R hR _ hM => by
          obtain ⟨p, q, rfl⟩ := hR.1
          exact hM ⟨p, q, rfl⟩
  have hIio :
      TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ a : ℝ, E = Set.Iio a } =
        TINT_DEF_00019_borelSigmaR := by
    rw [← hOpen_from_Ioo]
    apply hEqCrit
    · rintro _ ⟨a, rfl⟩
      rw [hOpen_from_Ioo]
      exact fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Iio)
    · rintro _ ⟨a, b, rfl⟩
      let M := TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ c : ℝ, E = Set.Iio c }
      have hIic : ∀ c : ℝ, Set.Iic c ∈ M.sets := fun c => by
        have hEq : Set.Iic c = ⋂ k : ℕ, Set.Iio (c + 1 / ((k : ℝ) + 1)) := by
          ext x
          simp only [Set.mem_Iic, Set.mem_iInter, Set.mem_Iio]
          constructor
          · intro hx k
            have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            linarith
          · intro hx
            by_contra hgt; push Not at hgt
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
            linarith [hx k]
        rw [hEq]
        exact M.iInter_mem _ fun k _ hM => hM ⟨c + 1 / ((k : ℝ) + 1), rfl⟩
      have hIoi : Set.Ioi a ∈ M.sets := by
        simpa [Set.compl_Iic] using M.compl_mem (hIic a)
      have hIio_b : Set.Iio b ∈ M.sets := fun _ hM => hM ⟨b, rfl⟩
      have hEq : Set.Ioo a b = Set.Ioi a ∩ Set.Iio b := by ext x; simp
      rw [hEq]
      exact M.inter_mem hIoi hIio_b
  have hIci :
      TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ a : ℝ, E = Set.Ici a } =
        TINT_DEF_00019_borelSigmaR := by
    rw [← hIio]
    apply hEqCrit
    · rintro _ ⟨a, rfl⟩
      have hmem : Set.Iio a ∈
          (TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ c : ℝ, E = Set.Iio c }).sets :=
        fun _ hM => hM ⟨a, rfl⟩
      simpa [Set.compl_Iio] using
        (TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ c : ℝ, E = Set.Iio c }).compl_mem hmem
    · rintro _ ⟨a, rfl⟩
      have hmem : Set.Ici a ∈
          (TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ c : ℝ, E = Set.Ici c }).sets :=
        fun _ hM => hM ⟨a, rfl⟩
      simpa [Set.compl_Ici] using
        (TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ c : ℝ, E = Set.Ici c }).compl_mem hmem
  have hIic :
      TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ a : ℝ, E = Set.Iic a } =
        TINT_DEF_00019_borelSigmaR := by
    rw [← hIio]
    apply hEqCrit
    · rintro _ ⟨a, rfl⟩
      rw [hIio]
      have h1 : (Set.Iic a)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets := by
        rw [Set.compl_Iic]; exact fun _ hM => hM (Set.mem_setOf_eq.mpr isOpen_Ioi)
      simpa using TINT_DEF_00019_borelSigmaR.compl_mem h1
    · rintro _ ⟨a, rfl⟩
      let M := TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ c : ℝ, E = Set.Iic c }
      have hEq : Set.Iio a = ⋃ k : ℕ, Set.Iic (a - 1 / ((k : ℝ) + 1)) := by
        ext x
        simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨k, by linarith⟩
        · rintro ⟨k, hx⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
      rw [hEq]
      exact M.iUnion_mem _ fun k _ hM => hM ⟨a - 1 / ((k : ℝ) + 1), rfl⟩
  have hIoi :
      TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ a : ℝ, E = Set.Ioi a } =
        TINT_DEF_00019_borelSigmaR := by
    rw [← hIic]
    apply hEqCrit
    · rintro _ ⟨a, rfl⟩
      have hmem : Set.Iic a ∈
          (TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ c : ℝ, E = Set.Iic c }).sets :=
        fun _ hM => hM ⟨a, rfl⟩
      simpa [Set.compl_Iic] using
        (TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ c : ℝ, E = Set.Iic c }).compl_mem hmem
    · rintro _ ⟨a, rfl⟩
      have hmem : Set.Ioi a ∈
          (TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ c : ℝ, E = Set.Ioi c }).sets :=
        fun _ hM => hM ⟨a, rfl⟩
      simpa [Set.compl_Ioi] using
        (TINT_DEF_00017_generateSigmaAlgebra { E : Set ℝ | ∃ c : ℝ, E = Set.Ioi c }).compl_mem hmem
  exact ⟨hIic, hIoi, hIio, hIci⟩

end TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
