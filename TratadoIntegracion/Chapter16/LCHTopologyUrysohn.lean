import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# Capítulo 16, Sección 16.2 — Espacios localmente compactos de Hausdorff, `C_c(X)` y particiones de la unidad

Certificación en nivel `lean-structural` sobre `ℝ` de los cuatro resultados de §16.2 de
`TINT-C16 v1.0.0` (cero `AC` pleno; infraestructura topológica autocontenida sin módulos de
elección plena):

- `TINT-DEF-00060` (`none`, §16.2.1): Infraestructura topológica propia `TINT_DEF_00060_TopSpace`,
  cerrados, clausura, interior, continuidad real, compacidad, Hausdorff, abierto precompacto,
  espacio localmente compacto de Hausdorff (LCH), `σ`-compacidad, segunda numerabilidad,
  soporte `supp`, espacio `C_c(X)` y relación `K ≺ f ≺ U`.
- `TINT-PRO-00070` (`none`, §16.2.2): Compacto `⇒` cerrado, cerrado en compacto `⇒` compacto,
  extremos de funciones continuas sobre compactos no vacíos, separación de compactos disjuntos
  en Hausdorff y existencia de entorno precompacto intermedio `K ⊆ V ⊆ cl(V) ⊆ U` en LCH.
- `TINT-LEM-00023` (`DC`, §16.2.3): Lema de separación continua localmente compacto mediante
  cadena diádica de abiertos precompactos sobre `{k / 2^n}`.
- `TINT-PRO-00071` (`DC`, §16.2.4): Particiones continuas de la unidad subordinadas a un
  recubrimiento abierto finito de un compacto `K ⊆ ⋃_{j < m} U_j`.

Construcción completamente autocontenida sin atajos externos (`DQA-08`, `DQA-14`, `DQA-18`).
-/

namespace TratadoIntegracion.Chapter16.LCHTopologyUrysohn

/-! ### `TINT-DEF-00060` (§16.2.1, `none`): Espacios topológicos LCH, `C_c(X)` y `K ≺ f ≺ U` -/

/-- `TINT-DEF-00060` (Parte 1a): Espacio topológico `(X, τ)` propio del tratado. -/
structure TINT_DEF_00060_TopSpace (X : Type*) where
  IsOpen : Set X → Prop
  isOpen_empty : IsOpen ∅
  isOpen_univ : IsOpen Set.univ
  isOpen_inter : ∀ {U V : Set X}, IsOpen U → IsOpen V → IsOpen (U ∩ V)
  isOpen_sUnion : ∀ 𝒮 : Set (Set X), (∀ U ∈ 𝒮, IsOpen U) → IsOpen (⋃₀ 𝒮)

/-- `TINT-DEF-00060` (Parte 1b): Conjunto cerrado `F` (`Fᶜ` es abierto). -/
def TINT_DEF_00060_IsClosed {X : Type*} (T : TINT_DEF_00060_TopSpace X) (F : Set X) : Prop :=
  T.IsOpen Fᶜ

/-- `TINT-DEF-00060` (Parte 1c): Clausura `cl(A)` como intersección de todos los cerrados
que contienen a `A`. -/
def TINT_DEF_00060_closure {X : Type*} (T : TINT_DEF_00060_TopSpace X) (A : Set X) : Set X :=
  ⋂₀ { F : Set X | TINT_DEF_00060_IsClosed T F ∧ A ⊆ F }

/-- `TINT-DEF-00060` (Parte 1d): Interior `A°` como unión de todos los abiertos contenidos en `A`. -/
def TINT_DEF_00060_interior {X : Type*} (T : TINT_DEF_00060_TopSpace X) (A : Set X) : Set X :=
  ⋃₀ { U : Set X | T.IsOpen U ∧ U ⊆ A }

/-- Topología usual sobre `ℝ` (abiertos por bolas `|z - y| < r`). -/
def IsRealOpen (W : Set ℝ) : Prop :=
  ∀ y ∈ W, ∃ r : ℝ, 0 < r ∧ ∀ z : ℝ, |z - y| < r → z ∈ W

/-- `TINT-DEF-00060` (Parte 1e): Función continua real `f : X → ℝ` respecto de `T`. -/
def TINT_DEF_00060_IsContinuousReal {X : Type*} (T : TINT_DEF_00060_TopSpace X) (f : X → ℝ) : Prop :=
  ∀ W : Set ℝ, IsRealOpen W → T.IsOpen (f ⁻¹' W)

/-- `TINT-DEF-00060` (Parte 1f): Compacidad topológica (todo recubrimiento abierto posee
subrecubrimiento finito). -/
def TINT_DEF_00060_IsCompact {X : Type*} (T : TINT_DEF_00060_TopSpace X) (K : Set X) : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, T.IsOpen U) → K ⊆ ⋃₀ 𝒰 →
    ∃ ℱ : Finset (Set X), (∀ U ∈ ℱ, U ∈ 𝒰) ∧ K ⊆ ⋃ U ∈ ℱ, U

/-- `TINT-DEF-00060` (Parte 2a): Propiedad de separación de Hausdorff (`T₂`). -/
def TINT_DEF_00060_IsHausdorff {X : Type*} (T : TINT_DEF_00060_TopSpace X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ U V : Set X, T.IsOpen U ∧ T.IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

/-- `TINT-DEF-00060` (Parte 2b): Abierto precompacto (`V` abierto y `cl(V)` compacto). -/
def TINT_DEF_00060_IsPrecompact {X : Type*} (T : TINT_DEF_00060_TopSpace X) (V : Set X) : Prop :=
  T.IsOpen V ∧ TINT_DEF_00060_IsCompact T (TINT_DEF_00060_closure T V)

/-- `TINT-DEF-00060` (Parte 2c): Espacio localmente compacto de Hausdorff (LCH). -/
def TINT_DEF_00060_IsLCH {X : Type*} (T : TINT_DEF_00060_TopSpace X) : Prop :=
  TINT_DEF_00060_IsHausdorff T ∧ ∀ x : X, ∃ V : Set X, x ∈ V ∧ TINT_DEF_00060_IsPrecompact T V

/-- `TINT-DEF-00060` (Parte 2d): Espacio `σ`-compacto (`X = ⋃_n K_n` con `K_n` compactos). -/
def TINT_DEF_00060_IsSigmaCompact {X : Type*} (T : TINT_DEF_00060_TopSpace X) : Prop :=
  ∃ K : ℕ → Set X, (∀ n, TINT_DEF_00060_IsCompact T (K n)) ∧ (⋃ n, K n) = Set.univ

/-- `TINT-DEF-00060` (Parte 2e): Espacio segundo-numerable (posee base numerable de abiertos). -/
def TINT_DEF_00060_IsSecondCountable {X : Type*} (T : TINT_DEF_00060_TopSpace X) : Prop :=
  ∃ B : ℕ → Set X, (∀ n, T.IsOpen (B n)) ∧
    ∀ U : Set X, T.IsOpen U → ∀ x ∈ U, ∃ n : ℕ, x ∈ B n ∧ B n ⊆ U

/-- `TINT-DEF-00060` (Parte 3a): Soporte cerrado `supp(f) := cl({x | f x ≠ 0})`. -/
def TINT_DEF_00060_supp {X : Type*} (T : TINT_DEF_00060_TopSpace X) (f : X → ℝ) : Set X :=
  TINT_DEF_00060_closure T { x : X | f x ≠ 0 }

/-- `TINT-DEF-00060` (Parte 3b): Espacio `C_c(X)` de funciones continuas reales con soporte compacto. -/
def TINT_DEF_00060_IsCc {X : Type*} (T : TINT_DEF_00060_TopSpace X) (f : X → ℝ) : Prop :=
  TINT_DEF_00060_IsContinuousReal T f ∧ TINT_DEF_00060_IsCompact T (TINT_DEF_00060_supp T f)

/-- `TINT-DEF-00060` (Parte 3c): Relación `K ≺ f` (`f ∈ C_c(X)`, `0 ≤ f ≤ 1`, `f|_K = 1`). -/
def TINT_DEF_00060_CompactPrec {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (K : Set X) (f : X → ℝ) : Prop :=
  TINT_DEF_00060_IsCc T f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ K, f x = 1)

/-- `TINT-DEF-00060` (Parte 3d): Relación `f ≺ U` (`f ∈ C_c(X)`, `0 ≤ f ≤ 1`, `supp(f) ⊆ U`). -/
def TINT_DEF_00060_PrecOpen {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (f : X → ℝ) (U : Set X) : Prop :=
  TINT_DEF_00060_IsCc T f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ TINT_DEF_00060_supp T f ⊆ U

/-! ### Lemas topológicos básicos y álgebra de funciones continuas reales -/

lemma isOpen_iUnion {X : Type*} {ι : Sort*} (T : TINT_DEF_00060_TopSpace X)
    {U : ι → Set X} (hU : ∀ i, T.IsOpen (U i)) : T.IsOpen (⋃ i, U i) := by
  have hEq : (⋃ i, U i) = ⋃₀ (Set.range U) := (Set.sUnion_range U).symm
  rw [hEq]
  exact T.isOpen_sUnion (Set.range U) (by rintro _ ⟨i, rfl⟩; exact hU i)

lemma isOpen_union {X : Type*} (T : TINT_DEF_00060_TopSpace X) {U V : Set X}
    (hU : T.IsOpen U) (hV : T.IsOpen V) : T.IsOpen (U ∪ V) := by
  have hEq : U ∪ V = ⋃₀ ({U, V} : Set (Set X)) := by
    ext x; simp
  rw [hEq]
  refine T.isOpen_sUnion _ ?_
  rintro W (rfl | rfl)
  · exact hU
  · exact hV

lemma isOpen_biUnion {X α : Type*} (T : TINT_DEF_00060_TopSpace X) (s : Set α)
    {U : α → Set X} (hU : ∀ a ∈ s, T.IsOpen (U a)) : T.IsOpen (⋃ a ∈ s, U a) := by
  refine isOpen_iUnion T fun a => ?_
  by_cases ha : a ∈ s
  · simpa [ha] using hU a ha
  · simpa [ha] using T.isOpen_empty

lemma isOpen_finset_biUnion {X α : Type*} (T : TINT_DEF_00060_TopSpace X) (s : Finset α)
    {U : α → Set X} (hU : ∀ a ∈ s, T.IsOpen (U a)) : T.IsOpen (⋃ a ∈ s, U a) :=
  isOpen_biUnion T (s : Set α) (fun a ha => hU a ha)

lemma isOpen_finset_biInter {X α : Type*} (T : TINT_DEF_00060_TopSpace X) (s : Finset α)
    {U : α → Set X} (hU : ∀ a ∈ s, T.IsOpen (U a)) : T.IsOpen (⋂ a ∈ s, U a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using T.isOpen_univ
  | @insert a s ha ih =>
    have hEq : (⋂ b ∈ insert a s, U b) = U a ∩ (⋂ b ∈ s, U b) := by
      ext x; simp
    rw [hEq]
    exact T.isOpen_inter (hU a (Finset.mem_insert_self a s))
      (ih fun b hb => hU b (Finset.mem_insert_of_mem hb))

lemma isOpen_of_forall_mem {X : Type*} (T : TINT_DEF_00060_TopSpace X) {U : Set X}
    (h : ∀ x ∈ U, ∃ V : Set X, T.IsOpen V ∧ x ∈ V ∧ V ⊆ U) : T.IsOpen U := by
  have hEq : U = ⋃₀ { V : Set X | T.IsOpen V ∧ V ⊆ U } := by
    ext x
    constructor
    · intro hx
      obtain ⟨V, hVo, hxV, hVU⟩ := h x hx
      exact ⟨V, ⟨hVo, hVU⟩, hxV⟩
    · rintro ⟨V, ⟨_, hVU⟩, hxV⟩
      exact hVU hxV
  rw [hEq]
  exact T.isOpen_sUnion _ (fun _ hV => hV.1)

lemma isClosed_empty {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00060_IsClosed T ∅ := by
  unfold TINT_DEF_00060_IsClosed
  simpa using T.isOpen_univ

lemma isClosed_univ {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00060_IsClosed T Set.univ := by
  unfold TINT_DEF_00060_IsClosed
  simpa using T.isOpen_empty

lemma isClosed_compl_of_isOpen {X : Type*} (T : TINT_DEF_00060_TopSpace X) {U : Set X}
    (hU : T.IsOpen U) : TINT_DEF_00060_IsClosed T Uᶜ := by
  unfold TINT_DEF_00060_IsClosed
  simpa using hU

lemma isClosed_union {X : Type*} (T : TINT_DEF_00060_TopSpace X) {F G : Set X}
    (hF : TINT_DEF_00060_IsClosed T F) (hG : TINT_DEF_00060_IsClosed T G) :
    TINT_DEF_00060_IsClosed T (F ∪ G) := by
  unfold TINT_DEF_00060_IsClosed at *
  rw [Set.compl_union]
  exact T.isOpen_inter hF hG

lemma isClosed_inter {X : Type*} (T : TINT_DEF_00060_TopSpace X) {F G : Set X}
    (hF : TINT_DEF_00060_IsClosed T F) (hG : TINT_DEF_00060_IsClosed T G) :
    TINT_DEF_00060_IsClosed T (F ∩ G) := by
  unfold TINT_DEF_00060_IsClosed at *
  rw [Set.compl_inter]
  exact isOpen_union T hF hG

lemma isClosed_sInter {X : Type*} (T : TINT_DEF_00060_TopSpace X) (ℱ : Set (Set X))
    (hℱ : ∀ F ∈ ℱ, TINT_DEF_00060_IsClosed T F) : TINT_DEF_00060_IsClosed T (⋂₀ ℱ) := by
  unfold TINT_DEF_00060_IsClosed at *
  rw [Set.compl_sInter]
  exact T.isOpen_sUnion _ (by rintro _ ⟨F, hF, rfl⟩; exact hℱ F hF)

lemma isClosed_closure {X : Type*} (T : TINT_DEF_00060_TopSpace X) (A : Set X) :
    TINT_DEF_00060_IsClosed T (TINT_DEF_00060_closure T A) :=
  isClosed_sInter T _ (fun _ h => h.1)

lemma subset_closure {X : Type*} (T : TINT_DEF_00060_TopSpace X) (A : Set X) :
    A ⊆ TINT_DEF_00060_closure T A :=
  fun _ hx _ hF => hF.2 hx

lemma closure_minimal {X : Type*} (T : TINT_DEF_00060_TopSpace X) {A F : Set X}
    (hAF : A ⊆ F) (hFc : TINT_DEF_00060_IsClosed T F) :
    TINT_DEF_00060_closure T A ⊆ F :=
  fun _ hx => hx F ⟨hFc, hAF⟩

lemma closure_mono {X : Type*} (T : TINT_DEF_00060_TopSpace X) {A B : Set X} (hAB : A ⊆ B) :
    TINT_DEF_00060_closure T A ⊆ TINT_DEF_00060_closure T B :=
  closure_minimal T (hAB.trans (subset_closure T B)) (isClosed_closure T B)

lemma closure_eq_of_isClosed {X : Type*} (T : TINT_DEF_00060_TopSpace X) {F : Set X}
    (hFc : TINT_DEF_00060_IsClosed T F) : TINT_DEF_00060_closure T F = F :=
  Set.Subset.antisymm (closure_minimal T Set.Subset.rfl hFc) (subset_closure T F)

lemma closure_union {X : Type*} (T : TINT_DEF_00060_TopSpace X) (A B : Set X) :
    TINT_DEF_00060_closure T (A ∪ B) = TINT_DEF_00060_closure T A ∪ TINT_DEF_00060_closure T B := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal T (Set.union_subset_union (subset_closure T A) (subset_closure T B))
      (isClosed_union T (isClosed_closure T A) (isClosed_closure T B))
  · exact Set.union_subset (closure_mono T Set.subset_union_left)
      (closure_mono T Set.subset_union_right)

lemma closure_finset_biUnion {X α : Type*} (T : TINT_DEF_00060_TopSpace X) (s : Finset α)
    (A : α → Set X) :
    TINT_DEF_00060_closure T (⋃ a ∈ s, A a) = ⋃ a ∈ s, TINT_DEF_00060_closure T (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [closure_eq_of_isClosed T (isClosed_empty T)]
  | @insert a s ha ih =>
    have h1 : (⋃ b ∈ insert a s, A b) = A a ∪ ⋃ b ∈ s, A b := by ext x; simp
    have h2 : (⋃ b ∈ insert a s, TINT_DEF_00060_closure T (A b)) =
        TINT_DEF_00060_closure T (A a) ∪ ⋃ b ∈ s, TINT_DEF_00060_closure T (A b) := by
      ext x; simp
    rw [h1, h2, closure_union, ih]

lemma mem_closure_iff {X : Type*} (T : TINT_DEF_00060_TopSpace X) {A : Set X} {x : X} :
    x ∈ TINT_DEF_00060_closure T A ↔ ∀ U : Set X, T.IsOpen U → x ∈ U → (U ∩ A).Nonempty := by
  constructor
  · intro hx U hUo hxU
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : A ⊆ Uᶜ := fun y hy hyU => Set.notMem_empty y (hne ▸ ⟨hyU, hy⟩)
    exact hx Uᶜ ⟨isClosed_compl_of_isOpen T hUo, hsub⟩ hxU
  · intro h F ⟨hFc, hAF⟩
    by_contra hxF
    obtain ⟨y, hyU, hyA⟩ := h Fᶜ hFc hxF
    exact hyU (hAF hyA)

lemma isCompact_empty {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    TINT_DEF_00060_IsCompact T ∅ := fun _ _ _ =>
  ⟨∅, fun _ h => False.elim (Finset.notMem_empty _ h), Set.empty_subset _⟩

lemma isCompact_singleton {X : Type*} (T : TINT_DEF_00060_TopSpace X) (x : X) :
    TINT_DEF_00060_IsCompact T {x} := by
  classical
  intro 𝒰 _ hcov
  obtain ⟨U, hU, hxU⟩ := hcov (Set.mem_singleton x)
  exact ⟨{U}, fun V hV => by rwa [Finset.mem_singleton.mp hV],
    fun y hy => Set.mem_iUnion₂.mpr ⟨U, Finset.mem_singleton_self U, (Set.mem_singleton_iff.mp hy) ▸ hxU⟩⟩

lemma isCompact_union {X : Type*} (T : TINT_DEF_00060_TopSpace X) {K₁ K₂ : Set X}
    (hK₁ : TINT_DEF_00060_IsCompact T K₁) (hK₂ : TINT_DEF_00060_IsCompact T K₂) :
    TINT_DEF_00060_IsCompact T (K₁ ∪ K₂) := by
  classical
  intro 𝒰 h𝒰 hcov
  obtain ⟨ℱ₁, hℱ₁, hc₁⟩ := hK₁ 𝒰 h𝒰 (Set.subset_union_left.trans hcov)
  obtain ⟨ℱ₂, hℱ₂, hc₂⟩ := hK₂ 𝒰 h𝒰 (Set.subset_union_right.trans hcov)
  refine ⟨ℱ₁ ∪ ℱ₂, fun U hU => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_union.mp hU with h1 | h2
    · exact hℱ₁ U h1
    · exact hℱ₂ U h2
  · rcases hx with h1 | h2
    · obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hc₁ h1)
      exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_union_left _ hU, hxU⟩
    · obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hc₂ h2)
      exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_union_right _ hU, hxU⟩

lemma isCompact_finset_biUnion {X α : Type*} (T : TINT_DEF_00060_TopSpace X) (s : Finset α)
    {K : α → Set X} (hK : ∀ a ∈ s, TINT_DEF_00060_IsCompact T (K a)) :
    TINT_DEF_00060_IsCompact T (⋃ a ∈ s, K a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isCompact_empty T
  | @insert a s ha ih =>
    have hEq : (⋃ b ∈ insert a s, K b) = K a ∪ ⋃ b ∈ s, K b := by ext x; simp
    rw [hEq]
    exact isCompact_union T (hK a (Finset.mem_insert_self a s))
      (ih fun b hb => hK b (Finset.mem_insert_of_mem hb))

lemma isCompact_indexed_cover {X ι : Type*} (T : TINT_DEF_00060_TopSpace X) {K : Set X}
    (hK : TINT_DEF_00060_IsCompact T K) (U : ι → Set X) (hU : ∀ i, T.IsOpen (U i))
    (hcov : K ⊆ ⋃ i, U i) : ∃ F : Finset ι, K ⊆ ⋃ i ∈ F, U i := by
  classical
  have hcov' : K ⊆ ⋃₀ (Set.range U) := by rwa [Set.sUnion_range]
  obtain ⟨ℱ, hℱ, hFcov⟩ := hK (Set.range U) (by rintro _ ⟨i, rfl⟩; exact hU i) hcov'
  let pick : Set X → Option ι := fun W => if h : ∃ i, U i = W then some h.choose else none
  let F : Finset ι := ℱ.biUnion fun W =>
    match pick W with
    | some i => {i}
    | none => ∅
  refine ⟨F, fun x hx => ?_⟩
  obtain ⟨W, hWℱ, hxW⟩ := Set.mem_iUnion₂.mp (hFcov hx)
  have hex : ∃ i, U i = W := hℱ W hWℱ
  refine Set.mem_iUnion₂.mpr ⟨hex.choose, ?_, ?_⟩
  · refine Finset.mem_biUnion.mpr ⟨W, hWℱ, ?_⟩
    simp [pick, hex]
  · rwa [hex.choose_spec]

/-- Caracterización local `ε-U` de la continuidad real `TINT_DEF_00060_IsContinuousReal`. -/
lemma isContinuousReal_iff_nhds {X : Type*} (T : TINT_DEF_00060_TopSpace X) (f : X → ℝ) :
    TINT_DEF_00060_IsContinuousReal T f ↔
      ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ U : Set X, T.IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, |f y - f x| < ε := by
  constructor
  · intro hf x ε hε
    let W : Set ℝ := { z : ℝ | |z - f x| < ε }
    have hW : IsRealOpen W := by
      intro y hy
      refine ⟨ε - |y - f x|, sub_pos.mpr hy, fun z hz => ?_⟩
      have htri : |z - f x| ≤ |z - y| + |y - f x| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le (z - y) (y - f x)
      show |z - f x| < ε
      linarith
    exact ⟨f ⁻¹' W, hf W hW, by show |f x - f x| < ε; simpa using hε, fun y hy => hy⟩
  · intro h W hW
    refine isOpen_of_forall_mem T fun x hx => ?_
    obtain ⟨r, hr, hball⟩ := hW (f x) hx
    obtain ⟨U, hUo, hxU, hUf⟩ := h x r hr
    exact ⟨U, hUo, hxU, fun y hy => hball (f y) (hUf y hy)⟩

lemma isContinuousReal_of_preimage_Ioi_Iio {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (f : X → ℝ) (hgt : ∀ α : ℝ, T.IsOpen { x : X | α < f x })
    (hlt : ∀ β : ℝ, T.IsOpen { x : X | f x < β }) : TINT_DEF_00060_IsContinuousReal T f := by
  rw [isContinuousReal_iff_nhds]
  intro x ε hε
  let U : Set X := { y | f x - ε < f y } ∩ { y | f y < f x + ε }
  refine ⟨U, T.isOpen_inter (hgt (f x - ε)) (hlt (f x + ε)),
    ⟨show f x - ε < f x by linarith, show f x < f x + ε by linarith⟩, ?_⟩
  rintro y ⟨h1, h2⟩
  change f x - ε < f y at h1
  change f y < f x + ε at h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma isRealOpen_Ioi (a : ℝ) : IsRealOpen { z : ℝ | a < z } := by
  intro y hy
  change a < y at hy
  refine ⟨y - a, sub_pos.mpr hy, fun z hz => ?_⟩
  have h1 := (abs_lt.mp hz).1
  show a < z
  linarith

lemma isRealOpen_Iio (b : ℝ) : IsRealOpen { z : ℝ | z < b } := by
  intro y hy
  change y < b at hy
  refine ⟨b - y, sub_pos.mpr hy, fun z hz => ?_⟩
  have h2 := (abs_lt.mp hz).2
  show z < b
  linarith

lemma isRealOpen_Ioo (a b : ℝ) : IsRealOpen { z : ℝ | a < z ∧ z < b } := by
  intro y ⟨h1, h2⟩
  refine ⟨min (y - a) (b - y), lt_min (sub_pos.mpr h1) (sub_pos.mpr h2), fun z hz => ?_⟩
  have habs := abs_lt.mp hz
  have hm1 := min_le_left (y - a) (b - y)
  have hm2 := min_le_right (y - a) (b - y)
  exact ⟨by linarith, by linarith⟩

lemma isContinuousReal_const {X : Type*} (T : TINT_DEF_00060_TopSpace X) (c : ℝ) :
    TINT_DEF_00060_IsContinuousReal T (fun _ => c) := by
  rw [isContinuousReal_iff_nhds]
  intro x ε hε
  exact ⟨Set.univ, T.isOpen_univ, trivial, fun _ _ => by simpa using hε⟩

lemma isContinuousReal_add {X : Type*} (T : TINT_DEF_00060_TopSpace X) {f g : X → ℝ}
    (hf : TINT_DEF_00060_IsContinuousReal T f) (hg : TINT_DEF_00060_IsContinuousReal T g) :
    TINT_DEF_00060_IsContinuousReal T (fun x => f x + g x) := by
  rw [isContinuousReal_iff_nhds] at hf hg ⊢
  intro x ε hε
  obtain ⟨U, hUo, hxU, hUf⟩ := hf x (ε / 2) (half_pos hε)
  obtain ⟨V, hVo, hxV, hVg⟩ := hg x (ε / 2) (half_pos hε)
  refine ⟨U ∩ V, T.isOpen_inter hUo hVo, ⟨hxU, hxV⟩, fun y ⟨hyU, hyV⟩ => ?_⟩
  have hEq : f y + g y - (f x + g x) = (f y - f x) + (g y - g x) := by ring
  rw [hEq]
  have htri := abs_add_le (f y - f x) (g y - g x)
  linarith [hUf y hyU, hVg y hyV]

lemma isContinuousReal_smul {X : Type*} (T : TINT_DEF_00060_TopSpace X) {f : X → ℝ}
    (hf : TINT_DEF_00060_IsContinuousReal T f) (α : ℝ) :
    TINT_DEF_00060_IsContinuousReal T (fun x => α * f x) := by
  rw [isContinuousReal_iff_nhds] at hf ⊢
  intro x ε hε
  by_cases hα : α = 0
  · refine ⟨Set.univ, T.isOpen_univ, trivial, fun _ _ => by simpa [hα] using hε⟩
  · have hαp : 0 < |α| := abs_pos.mpr hα
    obtain ⟨U, hUo, hxU, hUf⟩ := hf x (ε / |α|) (div_pos hε hαp)
    refine ⟨U, hUo, hxU, fun y hy => ?_⟩
    have hEq : α * f y - α * f x = α * (f y - f x) := by ring
    rw [hEq, abs_mul]
    calc |α| * |f y - f x| < |α| * (ε / |α|) := mul_lt_mul_of_pos_left (hUf y hy) hαp
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hαp)

lemma isContinuousReal_sub {X : Type*} (T : TINT_DEF_00060_TopSpace X) {f g : X → ℝ}
    (hf : TINT_DEF_00060_IsContinuousReal T f) (hg : TINT_DEF_00060_IsContinuousReal T g) :
    TINT_DEF_00060_IsContinuousReal T (fun x => f x - g x) := by
  have h := isContinuousReal_add T hf (isContinuousReal_smul T hg (-1))
  have hEq : (fun x => f x + (-1) * g x) = fun x => f x - g x := by funext x; ring
  rwa [hEq] at h

lemma isContinuousReal_mul {X : Type*} (T : TINT_DEF_00060_TopSpace X) {f g : X → ℝ}
    (hf : TINT_DEF_00060_IsContinuousReal T f) (hg : TINT_DEF_00060_IsContinuousReal T g) :
    TINT_DEF_00060_IsContinuousReal T (fun x => f x * g x) := by
  rw [isContinuousReal_iff_nhds] at hf hg ⊢
  intro x ε hε
  let M : ℝ := |f x| + |g x| + 1
  have hMp : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδp : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨U, hUo, hxU, hUf⟩ := hf x δ hδp
  obtain ⟨V, hVo, hxV, hVg⟩ := hg x δ hδp
  refine ⟨U ∩ V, T.isOpen_inter hUo hVo, ⟨hxU, hxV⟩, fun y ⟨hyU, hyV⟩ => ?_⟩
  have hfy : |f y| ≤ |f x| + 1 := by
    have h1 := hUf y hyU
    have h2 : δ ≤ 1 := min_le_left _ _
    have h3 : |f y| - |f x| ≤ |f y - f x| := abs_sub_abs_le_abs_sub (f y) (f x)
    linarith
  have hEq : f y * g y - f x * g x = f y * (g y - g x) + (f y - f x) * g x := by ring
  rw [hEq]
  have htri := abs_add_le (f y * (g y - g x)) ((f y - f x) * g x)
  rw [abs_mul, abs_mul] at htri
  have hδ2 : δ ≤ ε / (2 * M) := min_le_right _ _
  have h1 : |f y| * |g y - g x| < (|f x| + 1) * δ := by
    calc |f y| * |g y - g x| ≤ (|f x| + 1) * |g y - g x| :=
          mul_le_mul_of_nonneg_right hfy (abs_nonneg _)
      _ < (|f x| + 1) * δ := mul_lt_mul_of_pos_left (hVg y hyV) (by positivity)
  have h2 : |f y - f x| * |g x| ≤ δ * |g x| :=
    mul_le_mul_of_nonneg_right (le_of_lt (hUf y hyU)) (abs_nonneg _)
  have h3 : (|f x| + 1) * δ + δ * |g x| = M * δ := by dsimp only [M]; ring
  have h4 : M * δ ≤ ε / 2 := by
    calc M * δ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left hδ2 (le_of_lt hMp)
      _ = ε / 2 := by field_simp [ne_of_gt hMp]
  linarith

lemma isContinuousReal_abs {X : Type*} (T : TINT_DEF_00060_TopSpace X) {f : X → ℝ}
    (hf : TINT_DEF_00060_IsContinuousReal T f) :
    TINT_DEF_00060_IsContinuousReal T (fun x => |f x|) := by
  rw [isContinuousReal_iff_nhds] at hf ⊢
  intro x ε hε
  obtain ⟨U, hUo, hxU, hUf⟩ := hf x ε hε
  exact ⟨U, hUo, hxU, fun y hy => lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub (f y) (f x)) (hUf y hy)⟩

lemma isContinuousReal_max {X : Type*} (T : TINT_DEF_00060_TopSpace X) {f g : X → ℝ}
    (hf : TINT_DEF_00060_IsContinuousReal T f) (hg : TINT_DEF_00060_IsContinuousReal T g) :
    TINT_DEF_00060_IsContinuousReal T (fun x => max (f x) (g x)) := by
  have h := isContinuousReal_smul T
    (isContinuousReal_add T (isContinuousReal_add T hf hg)
      (isContinuousReal_abs T (isContinuousReal_sub T hf hg))) (1 / 2)
  have hEq : (fun x => (1 / 2 : ℝ) * (f x + g x + |f x - g x|)) = fun x => max (f x) (g x) := by
    funext x
    rcases le_total (g x) (f x) with hle | hle
    · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  rwa [hEq] at h

lemma isContinuousReal_min {X : Type*} (T : TINT_DEF_00060_TopSpace X) {f g : X → ℝ}
    (hf : TINT_DEF_00060_IsContinuousReal T f) (hg : TINT_DEF_00060_IsContinuousReal T g) :
    TINT_DEF_00060_IsContinuousReal T (fun x => min (f x) (g x)) := by
  have h := isContinuousReal_smul T
    (isContinuousReal_sub T (isContinuousReal_add T hf hg)
      (isContinuousReal_abs T (isContinuousReal_sub T hf hg))) (1 / 2)
  have hEq : (fun x => (1 / 2 : ℝ) * (f x + g x - |f x - g x|)) = fun x => min (f x) (g x) := by
    funext x
    rcases le_total (g x) (f x) with hle | hle
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  rwa [hEq] at h

lemma isContinuousReal_finset_prod {X α : Type*} (T : TINT_DEF_00060_TopSpace X) (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, TINT_DEF_00060_IsContinuousReal T (f a)) :
    TINT_DEF_00060_IsContinuousReal T (fun x => ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isContinuousReal_const T 1
  | @insert a s ha ih =>
    have hEq : (fun x => ∏ b ∈ insert a s, f b x) = fun x => f a x * ∏ b ∈ s, f b x := by
      funext x; exact Finset.prod_insert ha
    rw [hEq]
    exact isContinuousReal_mul T (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-! ### `TINT-PRO-00070` (§16.2.2, `none`): Propiedades de separación y entornos precompactos -/

/-- Auxiliar: en todo espacio de Hausdorff, un punto externo `x ∉ K` y un compacto `K`
poseen entornos abiertos disjuntos. -/
lemma separate_point_compact {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hT : TINT_DEF_00060_IsHausdorff T) {K : Set X} (hK : TINT_DEF_00060_IsCompact T K)
    {x : X} (hx : x ∉ K) :
    ∃ U V : Set X, T.IsOpen U ∧ T.IsOpen V ∧ x ∈ U ∧ K ⊆ V ∧ Disjoint U V := by
  classical
  let 𝒢 : Set (Set X) :=
    { W : Set X | T.IsOpen W ∧ ∃ U : Set X, T.IsOpen U ∧ x ∈ U ∧ Disjoint U W }
  have h𝒢_cov : K ⊆ ⋃₀ 𝒢 := by
    intro y hy
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    obtain ⟨U, W, hUo, hWo, hxU, hyW, hdisj⟩ := hT x y hxy
    exact ⟨W, ⟨hWo, U, hUo, hxU, hdisj⟩, hyW⟩
  obtain ⟨ℱ, hℱ, hKcov⟩ := hK 𝒢 (fun _ h => h.1) h𝒢_cov
  let pickU : Set X → Set X := fun W =>
    if h : ∃ U : Set X, T.IsOpen U ∧ x ∈ U ∧ Disjoint U W then h.choose else Set.univ
  have hpick_open : ∀ W ∈ ℱ, T.IsOpen (pickU W) := fun W hW => by
    have h := (hℱ W hW).2
    dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.1
  have hpick_mem : ∀ W ∈ ℱ, x ∈ pickU W := fun W hW => by
    have h := (hℱ W hW).2
    dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.2.1
  have hpick_disj : ∀ W ∈ ℱ, Disjoint (pickU W) W := fun W hW => by
    have h := (hℱ W hW).2
    dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.2.2
  refine ⟨⋂ W ∈ ℱ, pickU W, ⋃ W ∈ ℱ, W,
    isOpen_finset_biInter T ℱ hpick_open,
    isOpen_finset_biUnion T ℱ (fun W hW => (hℱ W hW).1),
    Set.mem_iInter₂.mpr hpick_mem, hKcov, ?_⟩
  rw [Set.disjoint_left]
  intro z hzU hzV
  obtain ⟨W, hWℱ, hzW⟩ := Set.mem_iUnion₂.mp hzV
  exact Set.disjoint_left.mp (hpick_disj W hWℱ) (Set.mem_iInter₂.mp hzU W hWℱ) hzW

/-- `TINT-PRO-00070` (Parte 1): Estabilidad de compactos y existencia de mínimo y máximo de
funciones continuas sobre compactos no vacíos. -/
theorem TINT_PRO_00070_compact_closed_and_extrema {X : Type*} (T : TINT_DEF_00060_TopSpace X) :
    (TINT_DEF_00060_IsHausdorff T → ∀ {K : Set X}, TINT_DEF_00060_IsCompact T K →
      TINT_DEF_00060_IsClosed T K) ∧
    (∀ {K F : Set X}, TINT_DEF_00060_IsCompact T K → TINT_DEF_00060_IsClosed T F → F ⊆ K →
      TINT_DEF_00060_IsCompact T F) ∧
    (∀ {K : Set X} {f : X → ℝ}, TINT_DEF_00060_IsCompact T K → K.Nonempty →
      TINT_DEF_00060_IsContinuousReal T f →
      (∃ x_min ∈ K, ∀ x ∈ K, f x_min ≤ f x) ∧ (∃ x_max ∈ K, ∀ x ∈ K, f x ≤ f x_max)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hT K hK
    unfold TINT_DEF_00060_IsClosed
    refine isOpen_of_forall_mem T fun x hx => ?_
    obtain ⟨U, V, hUo, _, hxU, hKV, hdisj⟩ := separate_point_compact T hT hK hx
    exact ⟨U, hUo, hxU, fun y hy hyK => Set.disjoint_left.mp hdisj hy (hKV hyK)⟩
  · intro K F hK hFc hFK 𝒰 h𝒰 hFcov
    classical
    let 𝒰' : Set (Set X) := insert Fᶜ 𝒰
    have h𝒰' : ∀ U ∈ 𝒰', T.IsOpen U := by
      rintro U (rfl | hU)
      · exact hFc
      · exact h𝒰 U hU
    have hKcov : K ⊆ ⋃₀ 𝒰' := by
      intro x hx
      by_cases hxF : x ∈ F
      · obtain ⟨U, hU, hxU⟩ := hFcov hxF
        exact ⟨U, Or.inr hU, hxU⟩
      · exact ⟨Fᶜ, Or.inl rfl, hxF⟩
    obtain ⟨ℱ', hℱ', hKsub⟩ := hK 𝒰' h𝒰' hKcov
    let ℱ : Finset (Set X) := ℱ'.filter (fun U => U ∈ 𝒰)
    refine ⟨ℱ, fun U hU => (Finset.mem_filter.mp hU).2, fun x hxF => ?_⟩
    obtain ⟨U, hUℱ', hxU⟩ := Set.mem_iUnion₂.mp (hKsub (hFK hxF))
    rcases hℱ' U hUℱ' with rfl | hU𝒰
    · exact False.elim (hxU hxF)
    · exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_filter.mpr ⟨hUℱ', hU𝒰⟩, hxU⟩
  · intro K f hK hKne hf
    have hex_max : ∀ g : X → ℝ, TINT_DEF_00060_IsContinuousReal T g →
        ∃ x_max ∈ K, ∀ x ∈ K, g x ≤ g x_max := by
      intro g hg
      have hcov : K ⊆ ⋃ n : ℕ, g ⁻¹' { z : ℝ | -((n : ℝ) + 1) < z ∧ z < (n : ℝ) + 1 } := by
        intro x _
        obtain ⟨n, hn⟩ := exists_nat_gt |g x|
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        have habs := abs_lt.mp (lt_trans hn (by linarith : (n : ℝ) < (n : ℝ) + 1))
        exact habs
      obtain ⟨F, hFcov⟩ := isCompact_indexed_cover T hK
        (fun n : ℕ => g ⁻¹' { z : ℝ | -((n : ℝ) + 1) < z ∧ z < (n : ℝ) + 1 })
        (fun n => hg _ (isRealOpen_Ioo _ _)) hcov
      let N : ℕ := if hFne : F.Nonempty then F.max' hFne else 0
      have hbdd : BddAbove (g '' K) := by
        refine ⟨(N : ℝ) + 1, ?_⟩
        rintro _ ⟨x, hxK, rfl⟩
        obtain ⟨n, hnF, hxn⟩ := Set.mem_iUnion₂.mp (hFcov hxK)
        have hnN : n ≤ N := by
          have hFne : F.Nonempty := ⟨n, hnF⟩
          dsimp only [N]; rw [dif_pos hFne]; exact Finset.le_max' F n hnF
        have hcast : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
        linarith [hxn.2]
      have hne_im : (g '' K).Nonempty := hKne.image g
      let M : ℝ := sSup (g '' K)
      by_contra hno
      push Not at hno
      have hlt : ∀ x ∈ K, g x < M := fun x hxK => by
        have hle : g x ≤ M := le_csSup hbdd ⟨x, hxK, rfl⟩
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          obtain ⟨y, hyK, hgy⟩ := hno x hxK
          have hyle : g y ≤ M := le_csSup hbdd ⟨y, hyK, rfl⟩
          linarith
      have hcov2 : K ⊆ ⋃ n : ℕ, g ⁻¹' { z : ℝ | z < M - 1 / ((n : ℝ) + 1) } := by
        intro x hxK
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (hlt x hxK))
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        show g x < M - 1 / ((n : ℝ) + 1)
        linarith
      obtain ⟨F2, hF2cov⟩ := isCompact_indexed_cover T hK
        (fun n : ℕ => g ⁻¹' { z : ℝ | z < M - 1 / ((n : ℝ) + 1) })
        (fun n => hg _ (isRealOpen_Iio _)) hcov2
      let N2 : ℕ := if hne2 : F2.Nonempty then F2.max' hne2 else 0
      have hMle : M ≤ M - 1 / ((N2 : ℝ) + 1) := by
        refine csSup_le hne_im ?_
        rintro _ ⟨x, hxK, rfl⟩
        obtain ⟨n, hnF, hxn⟩ := Set.mem_iUnion₂.mp (hF2cov hxK)
        have hnN : n ≤ N2 := by
          have hne2 : F2.Nonempty := ⟨n, hnF⟩
          dsimp only [N2]; rw [dif_pos hne2]; exact Finset.le_max' F2 n hnF
        have h1 : (1 : ℝ) / ((N2 : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnN)
        show g x ≤ M - 1 / ((N2 : ℝ) + 1)
        have hxn' : g x < M - 1 / ((n : ℝ) + 1) := hxn
        linarith
      have hpos : (0 : ℝ) < 1 / ((N2 : ℝ) + 1) := by positivity
      linarith
    obtain ⟨x_max, hxmaxK, hxmax⟩ := hex_max f hf
    obtain ⟨x_min, hxminK, hxmin⟩ := hex_max (fun x => -f x)
      (by simpa using isContinuousReal_smul T hf (-1))
    exact ⟨⟨x_min, hxminK, fun x hxK => by linarith [hxmin x hxK]⟩, ⟨x_max, hxmaxK, hxmax⟩⟩

/-- `TINT-PRO-00070` (Parte 2): Dos compactos disjuntos en un espacio de Hausdorff poseen
abiertos disjuntos que los separan. -/
theorem TINT_PRO_00070_separate_compacts {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hT : TINT_DEF_00060_IsHausdorff T) {K₁ K₂ : Set X}
    (hK₁ : TINT_DEF_00060_IsCompact T K₁) (hK₂ : TINT_DEF_00060_IsCompact T K₂)
    (hdisj : Disjoint K₁ K₂) :
    ∃ U₁ U₂ : Set X, T.IsOpen U₁ ∧ T.IsOpen U₂ ∧ K₁ ⊆ U₁ ∧ K₂ ⊆ U₂ ∧ Disjoint U₁ U₂ := by
  classical
  let ℋ : Set (Set X) :=
    { V : Set X | T.IsOpen V ∧ ∃ W : Set X, T.IsOpen W ∧ K₂ ⊆ W ∧ Disjoint V W }
  have hℋ_cov : K₁ ⊆ ⋃₀ ℋ := by
    intro x hx
    have hx₂ : x ∉ K₂ := Set.disjoint_left.mp hdisj hx
    obtain ⟨V, W, hVo, hWo, hxV, hK₂W, hVW⟩ := separate_point_compact T hT hK₂ hx₂
    exact ⟨V, ⟨hVo, W, hWo, hK₂W, hVW⟩, hxV⟩
  obtain ⟨ℱ, hℱ, hK₁cov⟩ := hK₁ ℋ (fun _ h => h.1) hℋ_cov
  let pickW : Set X → Set X := fun V =>
    if h : ∃ W : Set X, T.IsOpen W ∧ K₂ ⊆ W ∧ Disjoint V W then h.choose else Set.univ
  have hpick_open : ∀ V ∈ ℱ, T.IsOpen (pickW V) := fun V hV => by
    have h := (hℱ V hV).2
    dsimp only [pickW]; rw [dif_pos h]; exact h.choose_spec.1
  have hpick_sub : ∀ V ∈ ℱ, K₂ ⊆ pickW V := fun V hV => by
    have h := (hℱ V hV).2
    dsimp only [pickW]; rw [dif_pos h]; exact h.choose_spec.2.1
  have hpick_disj : ∀ V ∈ ℱ, Disjoint V (pickW V) := fun V hV => by
    have h := (hℱ V hV).2
    dsimp only [pickW]; rw [dif_pos h]; exact h.choose_spec.2.2
  refine ⟨⋃ V ∈ ℱ, V, ⋂ V ∈ ℱ, pickW V,
    isOpen_finset_biUnion T ℱ (fun V hV => (hℱ V hV).1),
    isOpen_finset_biInter T ℱ hpick_open,
    hK₁cov, fun y hy => Set.mem_iInter₂.mpr (fun V hV => hpick_sub V hV hy), ?_⟩
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨V, hVℱ, hzV⟩ := Set.mem_iUnion₂.mp hz1
  exact Set.disjoint_left.mp (hpick_disj V hVℱ) hzV (Set.mem_iInter₂.mp hz2 V hVℱ)

/-- `TINT-PRO-00070` (Parte 3): En todo espacio LCH, entre un compacto `K` y un abierto `U ⊇ K`
existe un abierto precompacto `V` tal que `K ⊆ V ⊆ cl(V) ⊆ U`. -/
theorem TINT_PRO_00070_precompact_between {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) {K U : Set X}
    (hK : TINT_DEF_00060_IsCompact T K) (hU : T.IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set X, TINT_DEF_00060_IsPrecompact T V ∧ K ⊆ V ∧ TINT_DEF_00060_closure T V ⊆ U := by
  classical
  let PPre : Set (Set X) := { W : Set X | TINT_DEF_00060_IsPrecompact T W }
  have hPPre_cov : K ⊆ ⋃₀ PPre := by
    intro x _
    obtain ⟨W, hxW, hWpre⟩ := hLCH.2 x
    exact ⟨W, hWpre, hxW⟩
  obtain ⟨ℱ, hℱ, hKcov⟩ := hK PPre (fun _ h => h.1) hPPre_cov
  let G : Set X := ⋃ W ∈ ℱ, W
  have hGo : T.IsOpen G := isOpen_finset_biUnion T ℱ (fun W hW => (hℱ W hW).1)
  have hclG_eq : TINT_DEF_00060_closure T G = ⋃ W ∈ ℱ, TINT_DEF_00060_closure T W :=
    closure_finset_biUnion T ℱ id
  have hclG_comp : TINT_DEF_00060_IsCompact T (TINT_DEF_00060_closure T G) := by
    rw [hclG_eq]
    exact isCompact_finset_biUnion T ℱ (fun W hW => (hℱ W hW).2)
  let C : Set X := TINT_DEF_00060_closure T G ∩ Uᶜ
  have hC_comp : TINT_DEF_00060_IsCompact T C :=
    (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hclG_comp
      (isClosed_inter T (isClosed_closure T G) (isClosed_compl_of_isOpen T hU))
      Set.inter_subset_left
  have hKC_disj : Disjoint K C := by
    rw [Set.disjoint_left]
    intro x hxK hxC
    exact hxC.2 (hKU hxK)
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hKU₁, hCU₂, hUdisj⟩ :=
    TINT_PRO_00070_separate_compacts T hLCH.1 hK hC_comp hKC_disj
  let V : Set X := G ∩ U₁
  have hVo : T.IsOpen V := T.isOpen_inter hGo hU₁o
  have hKV : K ⊆ V := fun x hx => ⟨hKcov hx, hKU₁ hx⟩
  have hclV_sub_clG : TINT_DEF_00060_closure T V ⊆ TINT_DEF_00060_closure T G :=
    closure_mono T Set.inter_subset_left
  have hclV_comp : TINT_DEF_00060_IsCompact T (TINT_DEF_00060_closure T V) :=
    (TINT_PRO_00070_compact_closed_and_extrema T).2.1 hclG_comp (isClosed_closure T V) hclV_sub_clG
  have hclV_sub_U : TINT_DEF_00060_closure T V ⊆ U := by
    intro x hx
    by_contra hxU
    have hxC : x ∈ C := ⟨hclV_sub_clG hx, hxU⟩
    have hxU₂ : x ∈ U₂ := hCU₂ hxC
    obtain ⟨y, hyU₂, hyV⟩ := (mem_closure_iff T).mp hx U₂ hU₂o hxU₂
    exact Set.disjoint_left.mp hUdisj hyV.2 hyU₂
  exact ⟨V, ⟨hVo, hclV_comp⟩, hKV, hclV_sub_U⟩

/-! ### `TINT-LEM-00023` (§16.2.3, `DC`): Lema de separación continua localmente compacto -/

/-- Configuración diádica válida de nivel `n` (`2^n + 1` abiertos precompactos encajados en orden
inverso `K ⊆ V_{2^n} ⊆ … ⊆ V_0`, `cl(V_0) ⊆ U`). -/
private structure DyadicConfig {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (K U : Set X) (n : ℕ) where
  V : Fin (2 ^ n + 1) → Set X
  pre : ∀ i, TINT_DEF_00060_IsPrecompact T (V i)
  hK : K ⊆ V ⟨2 ^ n, Nat.lt_succ_self _⟩
  hU : TINT_DEF_00060_closure T (V ⟨0, Nat.zero_lt_succ _⟩) ⊆ U
  mono : ∀ i j : Fin (2 ^ n + 1), i.val < j.val → TINT_DEF_00060_closure T (V j) ⊆ V i

private lemma dyadicConfig_base {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) {K U : Set X}
    (hK : TINT_DEF_00060_IsCompact T K) (hU : T.IsOpen U) (hKU : K ⊆ U) :
    Nonempty (DyadicConfig T K U 0) := by
  obtain ⟨V₀, hV₀pre, hKV₀, hclV₀U⟩ := TINT_PRO_00070_precompact_between T hLCH hK hU hKU
  obtain ⟨V₁, hV₁pre, hKV₁, hclV₁V₀⟩ :=
    TINT_PRO_00070_precompact_between T hLCH hK hV₀pre.1 hKV₀
  refine ⟨{
    V := fun i => if i.val = 0 then V₀ else V₁
    pre := fun i => by split_ifs <;> assumption
    hK := by simpa using hKV₁
    hU := by simpa using hclV₀U
    mono := fun i j hij => by
      have hi : i.val = 0 := by omega
      have hj : j.val = 1 := by omega
      simp only [hi, hj, ↓reduceIte, one_ne_zero]
      exact hclV₁V₀
  }⟩

private lemma dyadicConfig_step {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) {K U : Set X} {n : ℕ}
    (c : DyadicConfig T K U n) :
    ∃ c' : DyadicConfig T K U (n + 1),
      ∀ (k : ℕ) (hk : k < 2 ^ n + 1),
        c'.V ⟨2 * k, by have := Nat.pow_succ 2 n; omega⟩ = c.V ⟨k, hk⟩ := by
  classical
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  -- Para cada `k < 2^n`, insertamos un abierto precompacto `W k` entre `cl(V_{k+1})` y `V_k`
  have hexW : ∀ k : Fin (2 ^ n), ∃ W : Set X,
      TINT_DEF_00060_IsPrecompact T W ∧
      TINT_DEF_00060_closure T (c.V ⟨k.val + 1, by omega⟩) ⊆ W ∧
      TINT_DEF_00060_closure T W ⊆ c.V ⟨k.val, by omega⟩ := fun k =>
    TINT_PRO_00070_precompact_between T hLCH
      (c.pre ⟨k.val + 1, by omega⟩).2 (c.pre ⟨k.val, by omega⟩).1
      (c.mono ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (by show k.val < k.val + 1; omega))
  let W : Fin (2 ^ n) → Set X := fun k => (hexW k).choose
  have hW_pre : ∀ k, TINT_DEF_00060_IsPrecompact T (W k) := fun k => (hexW k).choose_spec.1
  have hW_lo : ∀ k : Fin (2 ^ n), TINT_DEF_00060_closure T (c.V ⟨k.val + 1, by omega⟩) ⊆ W k :=
    fun k => (hexW k).choose_spec.2.1
  have hW_hi : ∀ k : Fin (2 ^ n), TINT_DEF_00060_closure T (W k) ⊆ c.V ⟨k.val, by omega⟩ :=
    fun k => (hexW k).choose_spec.2.2
  let V' : Fin (2 ^ (n + 1) + 1) → Set X := fun i =>
    if h : i.val % 2 = 0 then c.V ⟨i.val / 2, by omega⟩ else W ⟨i.val / 2, by omega⟩
  have hV'_even : ∀ (k : ℕ) (hk : k < 2 ^ n + 1),
      V' ⟨2 * k, by omega⟩ = c.V ⟨k, hk⟩ := by
    intro k hk
    dsimp only [V']
    have hmod : (2 * k) % 2 = 0 := by omega
    rw [dif_pos hmod]
    congr 1; ext; dsimp only; omega
  have hV'_odd : ∀ (k : ℕ) (hk : k < 2 ^ n),
      V' ⟨2 * k + 1, by omega⟩ = W ⟨k, hk⟩ := by
    intro k hk
    dsimp only [V']
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [dif_neg hmod]
    congr 1; ext; dsimp only; omega
  have hstep1 : ∀ (m : ℕ) (hm : m < 2 ^ (n + 1)),
      TINT_DEF_00060_closure T (V' ⟨m + 1, by omega⟩) ⊆ V' ⟨m, by omega⟩ := by
    intro m hm
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k < 2 ^ n := by omega
      have h1 : V' ⟨k + k, by omega⟩ = c.V ⟨k, by omega⟩ := by
        simpa [two_mul] using hV'_even k (by omega)
      have h2 : V' ⟨k + k + 1, by omega⟩ = W ⟨k, hk⟩ := by
        simpa [two_mul] using hV'_odd k hk
      rw [h1, h2]; exact hW_hi ⟨k, hk⟩
    · have hk : k < 2 ^ n := by omega
      have h1 : V' ⟨2 * k + 1, by omega⟩ = W ⟨k, hk⟩ := hV'_odd k hk
      have h2 : V' ⟨2 * k + 1 + 1, by omega⟩ = c.V ⟨k + 1, by omega⟩ := by
        have hEq : (⟨2 * k + 1 + 1, by omega⟩ : Fin (2 ^ (n + 1) + 1)) =
            ⟨2 * (k + 1), by omega⟩ := by ext; dsimp only; omega
        rw [hEq]; exact hV'_even (k + 1) (by omega)
      rw [h1, h2]; exact hW_lo ⟨k, hk⟩
  have hmono : ∀ i j : Fin (2 ^ (n + 1) + 1), i.val < j.val →
      TINT_DEF_00060_closure T (V' j) ⊆ V' i := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing j with
    | zero =>
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [hj]; exact hstep1 i.val (by omega)
    | succ d ih =>
      have hmid_lt : i.val + d + 1 < 2 ^ (n + 1) := by omega
      have h1 : TINT_DEF_00060_closure T (V' j) ⊆ V' ⟨i.val + d + 1, by omega⟩ := by
        have hstep := hstep1 (i.val + d + 1) hmid_lt
        have hj : (⟨(i.val + d + 1) + 1, by omega⟩ : Fin (2 ^ (n + 1) + 1)) = j :=
          Fin.ext (show i.val + d + 1 + 1 = j.val by omega)
        rwa [hj] at hstep
      have h2 : V' ⟨i.val + d + 1, by omega⟩ ⊆ TINT_DEF_00060_closure T (V' ⟨i.val + d + 1, by omega⟩) :=
        subset_closure T _
      have h3 : TINT_DEF_00060_closure T (V' ⟨i.val + d + 1, by omega⟩) ⊆ V' i :=
        ih ⟨i.val + d + 1, by omega⟩ (by show i.val < i.val + d + 1; omega)
          (by show i.val + d + 1 = i.val + d + 1; rfl)
      exact h1.trans (h2.trans h3)
  refine ⟨{
    V := V'
    pre := fun i => by
      dsimp only [V']
      split_ifs
      · exact c.pre _
      · exact hW_pre _
    hK := by
      have hEq : (⟨2 ^ (n + 1), Nat.lt_succ_self _⟩ : Fin (2 ^ (n + 1) + 1)) =
          ⟨2 * 2 ^ n, by omega⟩ := by ext; dsimp only; omega
      rw [hEq, hV'_even (2 ^ n) (Nat.lt_succ_self _)]
      exact c.hK
    hU := by
      have hEq : (⟨0, Nat.zero_lt_succ _⟩ : Fin (2 ^ (n + 1) + 1)) =
          ⟨2 * 0, by omega⟩ := by ext; rfl
      rw [hEq, hV'_even 0 (Nat.zero_lt_succ _)]
      exact c.hU
    mono := hmono
  }, hV'_even⟩

/-- `TINT-LEM-00023` (`DC`): Lema de separación continua localmente compacto — para todo
compacto `K` y todo abierto `U ⊇ K` en un espacio LCH `X`, existe `f ∈ C_c(X)` con `K ≺ f ≺ U`. -/
theorem TINT_LEM_00023_lch_urysohn {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) {K U : Set X}
    (hK : TINT_DEF_00060_IsCompact T K) (hU : T.IsOpen U) (hKU : K ⊆ U) :
    ∃ f : X → ℝ, TINT_DEF_00060_CompactPrec T K f ∧ TINT_DEF_00060_PrecOpen T f U := by
  classical
  -- Paso 1: Cadena coherente de configuraciones diádicas (uso de `DC`)
  let c0 : DyadicConfig T K U 0 := (dyadicConfig_base T hLCH hK hU hKU).some
  let cfg : (n : ℕ) → DyadicConfig T K U n :=
    Nat.rec c0 (fun _ c => (dyadicConfig_step T hLCH c).choose)
  have hcfg_step : ∀ (n k : ℕ) (hk : k < 2 ^ n + 1),
      (cfg (n + 1)).V ⟨2 * k, by have := Nat.pow_succ 2 n; omega⟩ = (cfg n).V ⟨k, hk⟩ :=
    fun n => (dyadicConfig_step T hLCH (cfg n)).choose_spec
  have hcfg_shift : ∀ (m d k : ℕ) (hk : k < 2 ^ m + 1),
      (cfg (m + d)).V ⟨k * 2 ^ d, by
        have h1 : 2 ^ (m + d) = 2 ^ m * 2 ^ d := Nat.pow_add 2 m d
        have h2 : k ≤ 2 ^ m := Nat.le_of_lt_succ hk
        have h3 : k * 2 ^ d ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_right _ h2
        omega⟩ = (cfg m).V ⟨k, hk⟩ := by
    intro m d
    induction d with
    | zero =>
      intro k hk; simp
    | succ d ih =>
      intro k hk
      have h1 : m + (d + 1) = (m + d) + 1 := by omega
      have hsub : k * 2 ^ d < 2 ^ (m + d) + 1 := by
        have ha : 2 ^ (m + d) = 2 ^ m * 2 ^ d := Nat.pow_add 2 m d
        have hb : k * 2 ^ d ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hk)
        omega
      have h2 := hcfg_step (m + d) (k * 2 ^ d) hsub
      have heq_idx : (⟨k * 2 ^ (d + 1), by
          have ha : 2 ^ (m + (d + 1)) = 2 ^ m * 2 ^ (d + 1) := Nat.pow_add 2 m (d + 1)
          have hb : k * 2 ^ (d + 1) ≤ 2 ^ m * 2 ^ (d + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hk)
          omega⟩ : Fin (2 ^ (m + (d + 1)) + 1)) =
        ⟨2 * (k * 2 ^ d), by
          have ha : 2 ^ (m + (d + 1)) = 2 * 2 ^ (m + d) := by
            rw [show m + (d + 1) = (m + d) + 1 by omega, Nat.pow_succ]; omega
          omega⟩ := by
        ext; dsimp only; rw [Nat.pow_succ]; ring
      change (cfg ((m + d) + 1)).V ⟨k * 2 ^ (d + 1), _⟩ = (cfg m).V ⟨k, hk⟩
      rw [heq_idx, h2, ih k hk]
  -- Auxiliar para reescribir `cfg n` a través de una igualdad `m = n + d`
  have hcfg_eq_shift : ∀ (m n d k : ℕ) (hmn : m = n + d) (hk : k < 2 ^ n + 1)
      (hkm : k * 2 ^ d < 2 ^ m + 1),
      (cfg n).V ⟨k, hk⟩ = (cfg m).V ⟨k * 2 ^ d, hkm⟩ := by
    intro m n d k hmn hk hkm
    subst hmn
    exact (hcfg_shift n d k hk).symm
  -- Monotonía cruzada entre dos niveles cualesquiera `n₁, n₂`
  have hcross : ∀ (n₁ : ℕ) (k₁ : Fin (2 ^ n₁ + 1)) (n₂ : ℕ) (k₂ : Fin (2 ^ n₂ + 1)),
      (k₁.val : ℝ) / (2 ^ n₁ : ℝ) < (k₂.val : ℝ) / (2 ^ n₂ : ℝ) →
      TINT_DEF_00060_closure T ((cfg n₂).V k₂) ⊆ (cfg n₁).V k₁ := by
    intro n₁ k₁ n₂ k₂ hlt
    let m := max n₁ n₂
    have hm₁ : n₁ ≤ m := le_max_left _ _
    have hm₂ : n₂ ≤ m := le_max_right _ _
    obtain ⟨d₁, hd₁⟩ := Nat.exists_eq_add_of_le hm₁
    obtain ⟨d₂, hd₂⟩ := Nat.exists_eq_add_of_le hm₂
    have hpow_pos : ∀ t : ℕ, (0 : ℝ) < (2 ^ t : ℝ) := fun t => by positivity
    have hk_lt_nat : k₁.val * 2 ^ d₁ < k₂.val * 2 ^ d₂ := by
      have hmul : (k₁.val : ℝ) * (2 ^ n₂ : ℝ) < (k₂.val : ℝ) * (2 ^ n₁ : ℝ) :=
        (div_lt_div_iff₀ (hpow_pos n₁) (hpow_pos n₂)).mp hlt
      have hcast : ((k₁.val * 2 ^ d₁ : ℕ) : ℝ) < ((k₂.val * 2 ^ d₂ : ℕ) : ℝ) := by
        push_cast
        have he1 : (2 : ℝ) ^ n₁ * (2 : ℝ) ^ d₁ = (2 : ℝ) ^ m := by
          rw [← pow_add, ← hd₁]
        have he2 : (2 : ℝ) ^ n₂ * (2 : ℝ) ^ d₂ = (2 : ℝ) ^ m := by
          rw [← pow_add, ← hd₂]
        have h3 : (k₁.val : ℝ) * (2 : ℝ) ^ d₁ * (2 : ℝ) ^ n₁ * (2 : ℝ) ^ n₂ <
            (k₂.val : ℝ) * (2 : ℝ) ^ d₂ * (2 : ℝ) ^ n₁ * (2 : ℝ) ^ n₂ := by
          have hL : (k₁.val : ℝ) * (2 : ℝ) ^ d₁ * (2 : ℝ) ^ n₁ * (2 : ℝ) ^ n₂ =
              (k₁.val : ℝ) * (2 : ℝ) ^ n₂ * (2 : ℝ) ^ m := by
            rw [← he1]; ring
          have hR : (k₂.val : ℝ) * (2 : ℝ) ^ d₂ * (2 : ℝ) ^ n₁ * (2 : ℝ) ^ n₂ =
              (k₂.val : ℝ) * (2 : ℝ) ^ n₁ * (2 : ℝ) ^ m := by
            rw [← he2]; ring
          rw [hL, hR]
          exact mul_lt_mul_of_pos_right hmul (hpow_pos m)
        exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right h3 (le_of_lt (hpow_pos n₂)))
          (le_of_lt (hpow_pos n₁))
      exact_mod_cast hcast
    have hk₁m : k₁.val * 2 ^ d₁ < 2 ^ m + 1 := by
      have : 2 ^ m = 2 ^ n₁ * 2 ^ d₁ := by rw [hd₁, Nat.pow_add]
      have : k₁.val * 2 ^ d₁ ≤ 2 ^ n₁ * 2 ^ d₁ := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ k₁.isLt)
      omega
    have hk₂m : k₂.val * 2 ^ d₂ < 2 ^ m + 1 := by
      have : 2 ^ m = 2 ^ n₂ * 2 ^ d₂ := by rw [hd₂, Nat.pow_add]
      have : k₂.val * 2 ^ d₂ ≤ 2 ^ n₂ * 2 ^ d₂ := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ k₂.isLt)
      omega
    have hV1 : (cfg n₁).V k₁ = (cfg m).V ⟨k₁.val * 2 ^ d₁, hk₁m⟩ :=
      hcfg_eq_shift m n₁ d₁ k₁.val hd₁ k₁.isLt hk₁m
    have hV2 : (cfg n₂).V k₂ = (cfg m).V ⟨k₂.val * 2 ^ d₂, hk₂m⟩ :=
      hcfg_eq_shift m n₂ d₂ k₂.val hd₂ k₂.isLt hk₂m
    rw [hV1, hV2]
    exact (cfg m).mono _ _ hk_lt_nat
  -- Todo `V_k` está contenido en `V_0` de nivel `0`
  have hsub_V0 : ∀ (n : ℕ) (k : Fin (2 ^ n + 1)), (cfg n).V k ⊆ (cfg 0).V ⟨0, by omega⟩ := by
    intro n k
    by_cases hk0 : k.val = 0
    · have h0 : (cfg n).V ⟨0, by omega⟩ = (cfg 0).V ⟨0, by omega⟩ := by
        simpa using (hcfg_eq_shift n 0 n 0 (by omega) (by omega) (by omega)).symm
      have hkEq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hkEq, h0]
    · have hlt : ((0 : ℕ) : ℝ) / (2 ^ 0 : ℝ) < (k.val : ℝ) / (2 ^ n : ℝ) := by
        simp only [Nat.cast_zero, pow_zero, zero_div]
        have : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        positivity
      exact (subset_closure T _).trans (hcross 0 ⟨0, by omega⟩ n k hlt)
  -- Paso 2: Definición de `f`
  let DSet : X → Set ℝ := fun x =>
    { r : ℝ | ∃ (n : ℕ) (k : Fin (2 ^ n + 1)), r = (k.val : ℝ) / (2 ^ n : ℝ) ∧ x ∈ (cfg n).V k }
  have hDSet_bdd : ∀ x, BddAbove (DSet x) := fun x => by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, k, rfl, _⟩
    have hle : (k.val : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    exact (div_le_one (by positivity)).mpr hle
  have hDSet_nonneg : ∀ x r, r ∈ DSet x → 0 ≤ r := by
    rintro x _ ⟨n, k, rfl, _⟩; positivity
  let f : X → ℝ := fun x => if x ∈ (cfg 0).V ⟨0, by omega⟩ then sSup (DSet x) else 0
  have hf_bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by
    dsimp only [f]
    split_ifs with hx
    · have hne : (DSet x).Nonempty := ⟨0, 0, ⟨0, by omega⟩, by simp, hx⟩
      exact ⟨le_csSup_of_le (hDSet_bdd x) ⟨0, ⟨0, by omega⟩, by simp, hx⟩ le_rfl,
        csSup_le hne fun r hr => by
          rcases hr with ⟨n, k, rfl, _⟩
          have hle : (k.val : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
          exact (div_le_one (by positivity)).mpr hle⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hf_K : ∀ x ∈ K, f x = 1 := fun x hxK => by
    have hx1 : x ∈ (cfg 0).V ⟨1, by omega⟩ := (cfg 0).hK hxK
    have hx0 : x ∈ (cfg 0).V ⟨0, by omega⟩ := hsub_V0 0 ⟨1, by omega⟩ hx1
    dsimp only [f]; rw [if_pos hx0]
    refine le_antisymm ((hf_bounds x).2 |> fun h => by dsimp only [f] at h; rwa [if_pos hx0] at h) ?_
    exact le_csSup (hDSet_bdd x) ⟨0, ⟨1, by omega⟩, by simp, hx1⟩
  have hsupp_sub_clV0 : TINT_DEF_00060_supp T f ⊆ TINT_DEF_00060_closure T ((cfg 0).V ⟨0, by omega⟩) := by
    refine closure_minimal T (fun x hx => ?_) (isClosed_closure T _)
    refine subset_closure T _ ?_
    by_contra hx0
    apply hx
    dsimp only [f]; rw [if_neg hx0]
  have hsupp_sub_U : TINT_DEF_00060_supp T f ⊆ U := hsupp_sub_clV0.trans (cfg 0).hU
  have hsupp_comp : TINT_DEF_00060_IsCompact T (TINT_DEF_00060_supp T f) :=
    (TINT_PRO_00070_compact_closed_and_extrema T).2.1
      ((cfg 0).pre ⟨0, by omega⟩).2 (isClosed_closure T _) hsupp_sub_clV0
  -- Paso 3: Continuidad de `f` mediante `{f > α}` y `{f < β}`
  have hf_gt : ∀ α : ℝ, T.IsOpen { x : X | α < f x } := by
    intro α
    by_cases hα0 : α < 0
    · have hEq : { x : X | α < f x } = Set.univ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        linarith [(hf_bounds x).1]
      rw [hEq]; exact T.isOpen_univ
    · have hEq : { x : X | α < f x } =
          ⋃ n : ℕ, ⋃ k : Fin (2 ^ n + 1),
            ⋃ (_ : α < (k.val : ℝ) / (2 ^ n : ℝ)), (cfg n).V k := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro hlt
          have hx0 : x ∈ (cfg 0).V ⟨0, by omega⟩ := by
            by_contra hnot
            dsimp only [f] at hlt; rw [if_neg hnot] at hlt; linarith
          dsimp only [f] at hlt; rw [if_pos hx0] at hlt
          have hne : (DSet x).Nonempty := ⟨0, 0, ⟨0, by omega⟩, by simp, hx0⟩
          obtain ⟨r, ⟨n, k, rfl, hxk⟩, hαr⟩ := exists_lt_of_lt_csSup hne hlt
          exact ⟨n, k, hαr, hxk⟩
        · rintro ⟨n, k, hαr, hxk⟩
          have hx0 : x ∈ (cfg 0).V ⟨0, by omega⟩ := hsub_V0 n k hxk
          dsimp only [f]; rw [if_pos hx0]
          exact lt_of_lt_of_le hαr (le_csSup (hDSet_bdd x) ⟨n, k, rfl, hxk⟩)
      rw [hEq]
      exact isOpen_iUnion T fun n => isOpen_iUnion T fun k =>
        isOpen_iUnion T fun _ => ((cfg n).pre k).1
  have hf_lt : ∀ β : ℝ, T.IsOpen { x : X | f x < β } := by
    intro β
    by_cases hβ0 : β ≤ 0
    · have hEq : { x : X | f x < β } = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        linarith [(hf_bounds x).1]
      rw [hEq]; exact T.isOpen_empty
    · by_cases hβ1 : 1 < β
      · have hEq : { x : X | f x < β } = Set.univ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          linarith [(hf_bounds x).2]
        rw [hEq]; exact T.isOpen_univ
      · push Not at hβ0 hβ1
        have hEq : { x : X | f x < β } =
            ⋃ n : ℕ, ⋃ k : Fin (2 ^ n + 1),
              ⋃ (_ : (k.val : ℝ) / (2 ^ n : ℝ) < β), (TINT_DEF_00060_closure T ((cfg n).V k))ᶜ := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_compl_iff]
          constructor
          · intro hlt
            -- Densidad de racionales diádicos en `[0, 1]`: existen `k' < k` con `f x < k'/2^n < k/2^n < β`
            have hgap : 0 < β - f x := sub_pos.mpr hlt
            obtain ⟨n, hn⟩ := exists_nat_gt (2 / (β - f x))
            have h2n_gt : (2 : ℝ) / (β - f x) < (2 ^ n : ℝ) := by
              have hle : (n : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
              linarith
            have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
            have hstep : (2 : ℝ) < (β - f x) * (2 ^ n : ℝ) := by
              have := (div_lt_iff₀ hgap).mp h2n_gt
              linarith
            -- Tomamos `k' := ⌊f x * 2^n⌋₊ + 1` y `k := k' + 1`
            let k' : ℕ := Nat.floor (f x * (2 ^ n : ℝ)) + 1
            let k : ℕ := k' + 1
            have hk'_gt : f x * (2 ^ n : ℝ) < (k' : ℝ) := by
              dsimp only [k']; push_cast; exact Nat.lt_floor_add_one _
            have hk'_le : (k' : ℝ) ≤ f x * (2 ^ n : ℝ) + 1 := by
              dsimp only [k']; push_cast
              linarith [Nat.floor_le (mul_nonneg (hf_bounds x).1 (le_of_lt h2n_pos))]
            have hk_lt_beta : (k : ℝ) < β * (2 ^ n : ℝ) := by
              dsimp only [k]; push_cast; linarith
            have hk_le_2n : k < 2 ^ n + 1 := by
              have h1 : (k : ℝ) < (2 ^ n : ℝ) :=
                lt_of_lt_of_le hk_lt_beta (by simpa using mul_le_mul_of_nonneg_right hβ1 (le_of_lt h2n_pos))
              have h2 : k < 2 ^ n := by exact_mod_cast h1
              omega
            have hk'_le_2n : k' < 2 ^ n + 1 := by omega
            have hfx_lt_k' : f x < (k' : ℝ) / (2 ^ n : ℝ) := (lt_div_iff₀ h2n_pos).mpr hk'_gt
            have hk'_lt_k : (k' : ℝ) / (2 ^ n : ℝ) < (k : ℝ) / (2 ^ n : ℝ) :=
              div_lt_div_of_pos_right (by dsimp only [k]; push_cast; linarith) h2n_pos
            have hk_lt_β : (k : ℝ) / (2 ^ n : ℝ) < β := (div_lt_iff₀ h2n_pos).mpr hk_lt_beta
            refine ⟨n, ⟨k, hk_le_2n⟩, hk_lt_β, ?_⟩
            intro hxcl
            have hxk' : x ∈ (cfg n).V ⟨k', hk'_le_2n⟩ :=
              hcross n ⟨k', hk'_le_2n⟩ n ⟨k, hk_le_2n⟩ hk'_lt_k hxcl
            have hx0 : x ∈ (cfg 0).V ⟨0, by omega⟩ := hsub_V0 n ⟨k', hk'_le_2n⟩ hxk'
            have hle_fx : (k' : ℝ) / (2 ^ n : ℝ) ≤ f x := by
              dsimp only [f]; rw [if_pos hx0]
              exact le_csSup (hDSet_bdd x) ⟨n, ⟨k', hk'_le_2n⟩, rfl, hxk'⟩
            linarith
          · rintro ⟨n, k, hk_lt_β, hxnot⟩
            dsimp only [f]
            split_ifs with hx0
            · have hne : (DSet x).Nonempty := ⟨0, 0, ⟨0, by omega⟩, by simp, hx0⟩
              have hsup_le : sSup (DSet x) ≤ (k.val : ℝ) / (2 ^ n : ℝ) := by
                refine csSup_le hne ?_
                rintro _ ⟨m, j, rfl, hxj⟩
                by_contra hgt
                push Not at hgt
                exact hxnot (subset_closure T _ (hcross n k m j hgt (subset_closure T _ hxj)))
              exact lt_of_le_of_lt hsup_le hk_lt_β
            · exact hβ0
        rw [hEq]
        exact isOpen_iUnion T fun n => isOpen_iUnion T fun k =>
          isOpen_iUnion T fun _ => isClosed_closure T ((cfg n).V k)
  have hf_cont : TINT_DEF_00060_IsContinuousReal T f :=
    isContinuousReal_of_preimage_Ioi_Iio T f hf_gt hf_lt
  exact ⟨f, ⟨⟨hf_cont, hsupp_comp⟩, hf_bounds, hf_K⟩, ⟨⟨hf_cont, hsupp_comp⟩, hf_bounds, hsupp_sub_U⟩⟩

/-! ### `TINT-PRO-00071` (§16.2.4, `DC`): Particiones continuas de la unidad sobre compactos -/

/-- `TINT-PRO-00071` (`DC`): Partición continua de la unidad subordinada a un recubrimiento
abierto finito de un compacto `K ⊆ ⋃_{j < m} U_j`. -/
theorem TINT_PRO_00071_partition_of_unity {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) {K : Set X} (hK : TINT_DEF_00060_IsCompact T K)
    {m : ℕ} (U : Fin m → Set X) (hU : ∀ j, T.IsOpen (U j)) (hcov : K ⊆ ⋃ j, U j) :
    ∃ h : Fin m → X → ℝ,
      (∀ j, TINT_DEF_00060_PrecOpen T (h j) (U j)) ∧
      (∀ x, (∑ j : Fin m, h j x) ≤ 1) ∧
      (∀ x ∈ K, (∑ j : Fin m, h j x) = 1) := by
  classical
  -- Paso 1: Encogimiento compacto `K_j ⊆ U_j` con `K ⊆ ⋃_j K_j`
  let 𝒲 : Set (Set X) :=
    { W : Set X | TINT_DEF_00060_IsPrecompact T W ∧ ∃ j : Fin m, TINT_DEF_00060_closure T W ⊆ U j }
  have h𝒲_cov : K ⊆ ⋃₀ 𝒲 := by
    intro x hxK
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hcov hxK)
    obtain ⟨W, hWpre, hxW, hclW⟩ :=
      TINT_PRO_00070_precompact_between T hLCH (isCompact_singleton T x) (hU j)
        (Set.singleton_subset_iff.mpr hxj)
    exact ⟨W, ⟨hWpre, j, hclW⟩, hxW (Set.mem_singleton x)⟩
  obtain ⟨ℱ, hℱ, hKℱ⟩ := hK 𝒲 (fun _ h => h.1.1) h𝒲_cov
  let Kj : Fin m → Set X := fun j =>
    ⋃ W ∈ ℱ.filter (fun W => TINT_DEF_00060_closure T W ⊆ U j), TINT_DEF_00060_closure T W
  have hKj_comp : ∀ j, TINT_DEF_00060_IsCompact T (Kj j) := fun j =>
    isCompact_finset_biUnion T _ (fun W hW => (hℱ W (Finset.mem_filter.mp hW).1).1.2)
  have hKj_sub : ∀ j, Kj j ⊆ U j := fun j x hx => by
    obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hW).2 hxW
  have hK_sub_Kj : K ⊆ ⋃ j, Kj j := by
    intro x hxK
    obtain ⟨W, hWℱ, hxW⟩ := Set.mem_iUnion₂.mp (hKℱ hxK)
    obtain ⟨j, hclWU⟩ := (hℱ W hWℱ).2
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨W, Finset.mem_filter.mpr ⟨hWℱ, hclWU⟩,
      subset_closure T W hxW⟩⟩
  -- Paso 2: Funciones meseta `K_j ≺ g_j ≺ U_j` y construcción algebraica `h_j`
  have hexg : ∀ j : Fin m, ∃ g : X → ℝ,
      TINT_DEF_00060_CompactPrec T (Kj j) g ∧ TINT_DEF_00060_PrecOpen T g (U j) := fun j =>
    TINT_LEM_00023_lch_urysohn T hLCH (hKj_comp j) (hU j) (hKj_sub j)
  let g : Fin m → X → ℝ := fun j => (hexg j).choose
  have hg_precK : ∀ j, TINT_DEF_00060_CompactPrec T (Kj j) (g j) := fun j => (hexg j).choose_spec.1
  have hg_precU : ∀ j, TINT_DEF_00060_PrecOpen T (g j) (U j) := fun j => (hexg j).choose_spec.2
  let h : Fin m → X → ℝ := fun j x =>
    g j x * ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (1 - g i x)
  have hh_precU : ∀ j, TINT_DEF_00060_PrecOpen T (h j) (U j) := by
    intro j
    have hcont : TINT_DEF_00060_IsContinuousReal T (h j) :=
      isContinuousReal_mul T (hg_precU j).1.1
        (isContinuousReal_finset_prod T _ fun i _ =>
          isContinuousReal_sub T (isContinuousReal_const T 1) (hg_precU i).1.1)
    have hprod_bounds : ∀ x,
        0 ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (1 - g i x)) ∧
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (1 - g i x)) ≤ 1 := by
      intro x
      refine ⟨Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((hg_precU i).2.1 x).2,
        Finset.prod_le_one (fun i _ => sub_nonneg.mpr ((hg_precU i).2.1 x).2)
          (fun i _ => sub_le_self 1 ((hg_precU i).2.1 x).1)⟩
    have hbounds : ∀ x, 0 ≤ h j x ∧ h j x ≤ 1 := fun x => by
      have hg0 := ((hg_precU j).2.1 x).1
      have hg1 := ((hg_precU j).2.1 x).2
      have hp0 := (hprod_bounds x).1
      have hp1 := (hprod_bounds x).2
      exact ⟨mul_nonneg hg0 hp0,
        (mul_le_mul_of_nonneg_left hp1 hg0).trans (by linarith)⟩
    have hsupp_sub : TINT_DEF_00060_supp T (h j) ⊆ TINT_DEF_00060_supp T (g j) := by
      refine closure_mono T fun x hx => ?_
      intro hgx
      apply hx
      dsimp only [h]; rw [hgx, zero_mul]
    have hsupp_comp : TINT_DEF_00060_IsCompact T (TINT_DEF_00060_supp T (h j)) :=
      (TINT_PRO_00070_compact_closed_and_extrema T).2.1
        (hg_precU j).1.2 (isClosed_closure T _) hsupp_sub
    exact ⟨⟨hcont, hsupp_comp⟩, hbounds, hsupp_sub.trans (hg_precU j).2.2⟩
  -- Identidad telescópica `∑_{j < k} h_j(x) = 1 - ∏_{j < k} (1 - g_j(x))`
  have htel : ∀ (k : ℕ) (hk : k ≤ m) (x : X),
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), h j x) =
        1 - ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), (1 - g j x) := by
    intro k
    induction k with
    | zero =>
      intro _ x
      have hE : Finset.univ.filter (fun j : Fin m => j.val < 0) = ∅ := by
        ext j; simp
      rw [hE]; simp
    | succ k ih =>
      intro hk x
      let jk : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
      have hS : Finset.univ.filter (fun j : Fin m => j.val < k + 1) =
          insert jk (Finset.univ.filter (fun j : Fin m => j.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jk]
        constructor
        · intro hlt
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | hlt)
          · show k < k + 1; omega
          · omega
      have hnot : jk ∉ Finset.univ.filter (fun j : Fin m => j.val < k) := by
        simp [jk]
      rw [hS, Finset.sum_insert hnot, Finset.prod_insert hnot, ih (Nat.le_of_succ_le hk) x]
      have hjk_eq : h jk x = g jk x * ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), (1 - g i x) := rfl
      rw [hjk_eq]
      ring
  have hfull : ∀ x : X, (∑ j : Fin m, h j x) = 1 - ∏ j : Fin m, (1 - g j x) := by
    intro x
    have hUeq : Finset.univ.filter (fun j : Fin m => j.val < m) = Finset.univ := by
      ext j; simp
    simpa [hUeq] using htel m le_rfl x
  refine ⟨h, hh_precU, fun x => ?_, fun x hxK => ?_⟩
  · rw [hfull x]
    have hprod_nn : 0 ≤ ∏ j : Fin m, (1 - g j x) :=
      Finset.prod_nonneg fun j _ => sub_nonneg.mpr ((hg_precU j).2.1 x).2
    linarith
  · rw [hfull x]
    obtain ⟨j₀, hxj₀⟩ := Set.mem_iUnion.mp (hK_sub_Kj hxK)
    have h0 : 1 - g j₀ x = 0 := by rw [(hg_precK j₀).2.2 x hxj₀]; ring
    have hprod0 : ∏ j : Fin m, (1 - g j x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) h0
    rw [hprod0, sub_zero]

end TratadoIntegracion.Chapter16.LCHTopologyUrysohn
