import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory

/-!
# Capítulo 7, Sección 7.2 — Extensión de Carathéodory–Hahn, teorema `π`-`λ` de Dynkin y completación

Certificación en nivel `lean-structural` de los seis resultados de §7.2 de `TINT-C07 v1.0.0`:

- `TINT-DEF-00029` (§7.2.1, `choice-use: none`): Premedida sobre un álgebra, premedida `σ`-finita,
  sistema `π` y sistema `λ` (de Dynkin).
- `TINT-THM-00034` (§7.2.2, `choice-use: none`): Teorema `π`-`λ` de Dynkin.
- `TINT-COR-00010` (§7.2.3, `choice-use: none`): Unicidad de medidas sobre un sistema `π` generador
  bajo agotamiento creciente finito en `𝒫` (control `DQA-01`).
- `TINT-THM-00035` (§7.2.4, `choice-use: AC_omega`): Teorema de extensión de Carathéodory–Hahn
  para premedidas sobre álgebras y unicidad bajo `σ`-finitud.
- `TINT-DEF-00030` (§7.2.5, `choice-use: none`): Familia completada `ℳ̄` y medida completada `μ̄`.
- `TINT-PRO-00034` (§7.2.6, `choice-use: AC_omega`): Buena definición, espacio de medida completo,
  caso degenerado `μ(X) = 0`, propiedad universal y criterio de identificación por encierro nulo.

Sin importaciones de teoría de la medida, reales extendidos preconstruidos ni integración
de Mathlib (`DQA-14` / `DQA-15`).
-/

namespace TratadoIntegracion.Chapter7.ExtensionCompletion

open Function
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory

/-! ### Lemas auxiliares para álgebras de conjuntos `TINT_DEF_00017_SetAlgebra` -/

lemma setAlgebra_empty_mem {X : Type*} (𝒜 : TINT_DEF_00017_SetAlgebra X) :
    (∅ : Set X) ∈ 𝒜.sets := by
  simpa using 𝒜.compl_mem 𝒜.univ_mem

lemma setAlgebra_inter_mem {X : Type*} (𝒜 : TINT_DEF_00017_SetAlgebra X)
    {A B : Set X} (hA : A ∈ 𝒜.sets) (hB : B ∈ 𝒜.sets) : A ∩ B ∈ 𝒜.sets := by
  have heq : A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ := by ext x; simp
  rw [heq]
  exact 𝒜.compl_mem (𝒜.union_mem (𝒜.compl_mem hA) (𝒜.compl_mem hB))

lemma setAlgebra_sdiff_mem {X : Type*} (𝒜 : TINT_DEF_00017_SetAlgebra X)
    {A B : Set X} (hA : A ∈ 𝒜.sets) (hB : B ∈ 𝒜.sets) : A \ B ∈ 𝒜.sets :=
  setAlgebra_inter_mem 𝒜 hA (𝒜.compl_mem hB)

lemma setAlgebra_finUnion_mem {X : Type*} (𝒜 : TINT_DEF_00017_SetAlgebra X)
    (f : ℕ → Set X) (hf : ∀ k, f k ∈ 𝒜.sets) :
    ∀ n : ℕ, (⋃ k < n, f k) ∈ 𝒜.sets
  | 0 => by simpa using setAlgebra_empty_mem 𝒜
  | n + 1 => by
    have hU : (⋃ k < n + 1, f k) = (⋃ k < n, f k) ∪ f n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨k, hk, hxk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, hxk⟩
        · exact Or.inr hxk
      · rintro (⟨k, hlt, hxk⟩ | hxn)
        · exact ⟨k, Nat.lt_succ_of_lt hlt, hxk⟩
        · exact ⟨n, Nat.lt_succ_self n, hxn⟩
    rw [hU]
    exact 𝒜.union_mem (setAlgebra_finUnion_mem 𝒜 f hf n) (hf n)

/-! ### `TINT-DEF-00029` (§7.2.1): Premedida, sistemas `π` y sistemas `λ` -/

/-- `TINT-DEF-00029`: Premedida `μ₀ : 𝒜 → [0, +∞]` sobre un álgebra de conjuntos `𝒜`. -/
structure TINT_DEF_00029_PreMeasure {X : Type*} (𝒜 : TINT_DEF_00017_SetAlgebra X) where
  toFun : Set X → TINT_DEF_00015_NNExtReal
  empty : toFun ∅ = 0
  iUnion_disjoint :
    ∀ f : ℕ → Set X, (∀ n, f n ∈ 𝒜.sets) → Pairwise (Disjoint on f) →
      (⋃ n, f n) ∈ 𝒜.sets →
      toFun (⋃ n, f n) = TINT_DEF_00016_extSeries (fun n => toFun (f n))

instance {X : Type*} {𝒜 : TINT_DEF_00017_SetAlgebra X} :
    CoeFun (TINT_DEF_00029_PreMeasure 𝒜) (fun _ => Set X → TINT_DEF_00015_NNExtReal) where
  coe μ₀ := μ₀.toFun

/-- `TINT-DEF-00029`: Premedida `σ`-finita sobre `𝒜`. -/
def TINT_DEF_00029_IsSigmaFinitePreMeasure {X : Type*} {𝒜 : TINT_DEF_00017_SetAlgebra X}
    (μ₀ : TINT_DEF_00029_PreMeasure 𝒜) : Prop :=
  ∃ W : ℕ → Set X, (∀ n, W n ∈ 𝒜.sets) ∧ (⋃ n, W n) = Set.univ ∧ ∀ n, μ₀ (W n) < posInf

/-- `TINT-DEF-00029`: Sistema `π` (cerrado bajo intersecciones binarias). -/
def TINT_DEF_00029_IsPiSystem {X : Type*} (P : Set (Set X)) : Prop :=
  ∀ ⦃A B : Set X⦄, A ∈ P → B ∈ P → A ∩ B ∈ P

/-- `TINT-DEF-00029`: Sistema `λ` (sistema de Dynkin): contiene a `X`, es cerrado bajo
diferencias propias `B \ A` (`A ⊆ B`) y bajo uniones numerables crecientes. -/
def TINT_DEF_00029_IsLambdaSystem {X : Type*} (ℒ : Set (Set X)) : Prop :=
  Set.univ ∈ ℒ ∧
  (∀ ⦃A B : Set X⦄, A ∈ ℒ → B ∈ ℒ → A ⊆ B → B \ A ∈ ℒ) ∧
  (∀ A : ℕ → Set X, (∀ n, A n ∈ ℒ) → Monotone A → (⋃ n, A n) ∈ ℒ)

/-- Toda `σ`-álgebra es un sistema `λ`. -/
lemma sigmaAlgebra_isLambdaSystem {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) :
    TINT_DEF_00029_IsLambdaSystem M.sets :=
  ⟨M.univ_mem, fun _ _ hA hB _ => M.sdiff_mem hB hA, fun A hA _ => M.iUnion_mem A hA⟩

/-- Toda álgebra de conjuntos es un sistema `π`. -/
lemma setAlgebra_isPiSystem {X : Type*} (𝒜 : TINT_DEF_00017_SetAlgebra X) :
    TINT_DEF_00029_IsPiSystem 𝒜.sets :=
  fun _ _ hA hB => setAlgebra_inter_mem 𝒜 hA hB

/-! ### `TINT-THM-00034` (§7.2.2, `choice-use: none`): Teorema `π`-`λ` de Dynkin -/

/-- Sistema `λ` mínimo generado por una familia `P`. -/
def TINT_THM_00034_lambdaGenerated {X : Type*} (P : Set (Set X)) : Set (Set X) :=
  { E | ∀ ℒ : Set (Set X), TINT_DEF_00029_IsLambdaSystem ℒ → P ⊆ ℒ → E ∈ ℒ }

private lemma lambdaGenerated_subset_mem {X : Type*} {P : Set (Set X)} {A : Set X}
    (hA : A ∈ P) : A ∈ TINT_THM_00034_lambdaGenerated P :=
  fun _ _ hsub => hsub hA

private lemma lambdaGenerated_isLambdaSystem {X : Type*} (P : Set (Set X)) :
    TINT_DEF_00029_IsLambdaSystem (TINT_THM_00034_lambdaGenerated P) := by
  refine ⟨fun ℒ hℒ _ => hℒ.1, ?_, ?_⟩
  · intro A B hA hB hAB ℒ hℒ hsub
    exact hℒ.2.1 (hA ℒ hℒ hsub) (hB ℒ hℒ hsub) hAB
  · intro A hA hmono ℒ hℒ hsub
    exact hℒ.2.2 A (fun n => hA n ℒ hℒ hsub) hmono

private lemma lambdaGenerated_minimal {X : Type*} {P ℒ : Set (Set X)}
    (hℒ : TINT_DEF_00029_IsLambdaSystem ℒ) (hsub : P ⊆ ℒ) :
    TINT_THM_00034_lambdaGenerated P ⊆ ℒ :=
  fun _ hE => hE ℒ hℒ hsub

private lemma pi_and_lambda_is_sigmaAlgebra {X : Type*} {𝒟 : Set (Set X)}
    (hpi : TINT_DEF_00029_IsPiSystem 𝒟) (hlam : TINT_DEF_00029_IsLambdaSystem 𝒟) :
    ∃ M : TINT_DEF_00017_SigmaAlgebra X, M.sets = 𝒟 := by
  have hcompl : ∀ {A : Set X}, A ∈ 𝒟 → Aᶜ ∈ 𝒟 := fun {A} hA => by
    have heq : Aᶜ = Set.univ \ A := by ext x; simp
    rw [heq]
    exact hlam.2.1 hA hlam.1 (Set.subset_univ A)
  have hunion : ∀ {A B : Set X}, A ∈ 𝒟 → B ∈ 𝒟 → A ∪ B ∈ 𝒟 := fun {A B} hA hB => by
    have heq : A ∪ B = (Aᶜ ∩ Bᶜ)ᶜ := by ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]; tauto
    rw [heq]
    exact hcompl (hpi (hcompl hA) (hcompl hB))
  have hempty : (∅ : Set X) ∈ 𝒟 := by
    have heq : (∅ : Set X) = Set.univᶜ := by ext x; simp
    rw [heq]; exact hcompl hlam.1
  have hfinU : ∀ (f : ℕ → Set X), (∀ n, f n ∈ 𝒟) → ∀ n, (⋃ k < n, f k) ∈ 𝒟 := by
    intro f hf n
    induction n with
    | zero => simpa using hempty
    | succ n ih =>
      have hU : (⋃ k < n + 1, f k) = (⋃ k < n, f k) ∪ f n := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨k, hk, hxk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact Or.inl ⟨k, hlt, hxk⟩
          · exact Or.inr hxk
        · rintro (⟨k, hlt, hxk⟩ | hxn)
          · exact ⟨k, Nat.lt_succ_of_lt hlt, hxk⟩
          · exact ⟨n, Nat.lt_succ_self n, hxn⟩
      rw [hU]
      exact hunion ih (hf n)
  refine ⟨{
    sets := 𝒟
    univ_mem := hlam.1
    compl_mem := hcompl
    iUnion_mem := fun f hf => by
      let B : ℕ → Set X := fun n => ⋃ k < n + 1, f k
      have hB_mem : ∀ n, B n ∈ 𝒟 := fun n => hfinU f hf (n + 1)
      have hB_mono : Monotone B := by
        intro m n hmn x hx
        obtain ⟨k, hkm, hxk⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨k, lt_of_lt_of_le hkm (Nat.add_le_add_right hmn 1), hxk⟩
      have hEq : (⋃ n, f n) = ⋃ n, B n := by
        ext x
        simp only [Set.mem_iUnion, B]
        constructor
        · rintro ⟨n, hxn⟩; exact ⟨n, n, Nat.lt_succ_self n, hxn⟩
        · rintro ⟨_, k, _, hxk⟩; exact ⟨k, hxk⟩
      rw [hEq]
      exact hlam.2.2 B hB_mem hB_mono
  }, rfl⟩

/-- `TINT-THM-00034` (Teorema `π`-`λ` de Dynkin): si `P` es un sistema `π` y `ℒ` es un
sistema `λ` en `X` con `P ⊆ ℒ`, entonces `σ(P) ⊆ ℒ`. -/
theorem TINT_THM_00034_pi_lambda {X : Type*} {P ℒ : Set (Set X)}
    (hpi : TINT_DEF_00029_IsPiSystem P)
    (hlam : TINT_DEF_00029_IsLambdaSystem ℒ)
    (hsub : P ⊆ ℒ) :
    (TINT_DEF_00017_generateSigmaAlgebra P).sets ⊆ ℒ := by
  let lamP := TINT_THM_00034_lambdaGenerated P
  have hlamP : TINT_DEF_00029_IsLambdaSystem lamP := lambdaGenerated_isLambdaSystem P
  -- Paso 1: `ℒ₁ = { A ∈ λ(P) | ∀ B ∈ P, A ∩ B ∈ λ(P) }`
  let ℒ₁ : Set (Set X) := { A | A ∈ lamP ∧ ∀ B ∈ P, A ∩ B ∈ lamP }
  have hℒ₁_lam : TINT_DEF_00029_IsLambdaSystem ℒ₁ := by
    refine ⟨⟨hlamP.1, fun B hB => by simpa using lambdaGenerated_subset_mem hB⟩, ?_, ?_⟩
    · rintro A₁ A₂ ⟨hA₁, h1⟩ ⟨hA₂, h2⟩ hsub12
      refine ⟨hlamP.2.1 hA₁ hA₂ hsub12, fun B hB => ?_⟩
      have hEq : (A₂ \ A₁) ∩ B = (A₂ ∩ B) \ (A₁ ∩ B) := by ext x; simp; tauto
      rw [hEq]
      exact hlamP.2.1 (h1 B hB) (h2 B hB) (Set.inter_subset_inter_left B hsub12)
    · intro A hA hmono
      refine ⟨hlamP.2.2 A (fun n => (hA n).1) hmono, fun B hB => ?_⟩
      have hEq : (⋃ n, A n) ∩ B = ⋃ n, (A n ∩ B) := Set.iUnion_inter B A
      rw [hEq]
      exact hlamP.2.2 (fun n => A n ∩ B) (fun n => (hA n).2 B hB)
        (fun m n hmn => Set.inter_subset_inter_left B (hmono hmn))
  have hP_sub_ℒ₁ : P ⊆ ℒ₁ := fun A hA =>
    ⟨lambdaGenerated_subset_mem hA, fun B hB => lambdaGenerated_subset_mem (hpi hA hB)⟩
  have hlamP_sub_ℒ₁ : lamP ⊆ ℒ₁ := lambdaGenerated_minimal hℒ₁_lam hP_sub_ℒ₁
  -- Paso 2: `ℒ₂ = { B ∈ λ(P) | ∀ A ∈ λ(P), A ∩ B ∈ λ(P) }`
  let ℒ₂ : Set (Set X) := { B | B ∈ lamP ∧ ∀ A ∈ lamP, A ∩ B ∈ lamP }
  have hℒ₂_lam : TINT_DEF_00029_IsLambdaSystem ℒ₂ := by
    refine ⟨⟨hlamP.1, fun A hA => by simpa using hA⟩, ?_, ?_⟩
    · rintro B₁ B₂ ⟨hB₁, h1⟩ ⟨hB₂, h2⟩ hsub12
      refine ⟨hlamP.2.1 hB₁ hB₂ hsub12, fun A hA => ?_⟩
      have hEq : A ∩ (B₂ \ B₁) = (A ∩ B₂) \ (A ∩ B₁) := by ext x; simp; tauto
      rw [hEq]
      exact hlamP.2.1 (h1 A hA) (h2 A hA) (Set.inter_subset_inter_right A hsub12)
    · intro B hB hmono
      refine ⟨hlamP.2.2 B (fun n => (hB n).1) hmono, fun A hA => ?_⟩
      have hEq : A ∩ (⋃ n, B n) = ⋃ n, (A ∩ B n) := Set.inter_iUnion A B
      rw [hEq]
      exact hlamP.2.2 (fun n => A ∩ B n) (fun n => (hB n).2 A hA)
        (fun m n hmn => Set.inter_subset_inter_right A (hmono hmn))
  have hP_sub_ℒ₂ : P ⊆ ℒ₂ := fun B hB =>
    ⟨lambdaGenerated_subset_mem hB, fun A hA => (hlamP_sub_ℒ₁ hA).2 B hB⟩
  have hlamP_sub_ℒ₂ : lamP ⊆ ℒ₂ := lambdaGenerated_minimal hℒ₂_lam hP_sub_ℒ₂
  have hlamP_pi : TINT_DEF_00029_IsPiSystem lamP := fun _ _ hA hB => (hlamP_sub_ℒ₂ hB).2 _ hA
  obtain ⟨M, hM⟩ := pi_and_lambda_is_sigmaAlgebra hlamP_pi hlamP
  have hσ_sub_lamP : (TINT_DEF_00017_generateSigmaAlgebra P).sets ⊆ lamP := by
    rw [← hM]
    exact fun E hE => hE M (by rw [hM]; exact fun A hA => lambdaGenerated_subset_mem hA)
  exact hσ_sub_lamP.trans (lambdaGenerated_minimal hlam hsub)

/-! ### `TINT-COR-00010` (§7.2.3, `choice-use: none`): Unicidad de medidas sobre un sistema `π` -/

/-- `TINT-COR-00010`: Si `ℳ = σ(P)` con `P` sistema `π`, `μ` y `ν` coinciden en `P`, y existe
una sucesión creciente `(X_k)` en `P` con `⋃_k X_k = X` y `μ(X_k) < +∞`, entonces `μ = ν`
sobre todo `ℳ`. -/
theorem TINT_COR_00010_uniqueness_pi_system {X : Type*} {P : Set (Set X)}
    (hpi : TINT_DEF_00029_IsPiSystem P)
    (μ ν : TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra P))
    (hagree : ∀ A ∈ P, μ A = ν A)
    (Xseq : ℕ → Set X) (hXmem : ∀ k, Xseq k ∈ P) (hXmono : Monotone Xseq)
    (hXcov : (⋃ k, Xseq k) = Set.univ) (hXfin : ∀ k, μ (Xseq k) < posInf) :
    ∀ E ∈ (TINT_DEF_00017_generateSigmaAlgebra P).sets, μ E = ν E := by
  let M := TINT_DEF_00017_generateSigmaAlgebra P
  have hP_sub_M : P ⊆ M.sets := fun A hA _ hM => hM hA
  have hstep : ∀ k : ℕ, ∀ E ∈ M.sets, μ (E ∩ Xseq k) = ν (E ∩ Xseq k) := by
    intro k
    let ℒk : Set (Set X) := { E | E ∈ M.sets ∧ μ (E ∩ Xseq k) = ν (E ∩ Xseq k) }
    have hXkM : Xseq k ∈ M.sets := hP_sub_M (hXmem k)
    have hℒk_lam : TINT_DEF_00029_IsLambdaSystem ℒk := by
      refine ⟨⟨M.univ_mem, by simpa using hagree (Xseq k) (hXmem k)⟩, ?_, ?_⟩
      · rintro A B ⟨hAM, hAeq⟩ ⟨hBM, hBeq⟩ hAB
        refine ⟨M.sdiff_mem hBM hAM, ?_⟩
        have hEq : (B \ A) ∩ Xseq k = (B ∩ Xseq k) \ (A ∩ Xseq k) := by ext x; simp; tauto
        rw [hEq]
        have hAX_M : A ∩ Xseq k ∈ M.sets := M.inter_mem hAM hXkM
        have hBX_M : B ∩ Xseq k ∈ M.sets := M.inter_mem hBM hXkM
        have hsub : A ∩ Xseq k ⊆ B ∩ Xseq k := Set.inter_subset_inter_left (Xseq k) hAB
        have hμ_fin : μ (A ∩ Xseq k) < posInf :=
          lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hAX_M hXkM Set.inter_subset_right).2.1 (hXfin k)
        have hν_fin : ν (A ∩ Xseq k) < posInf := by
          rw [← hAeq]; exact hμ_fin
        rw [(TINT_PRO_00026_mono_and_sdiff μ hAX_M hBX_M hsub).2.2 hμ_fin,
            (TINT_PRO_00026_mono_and_sdiff ν hAX_M hBX_M hsub).2.2 hν_fin,
            hAeq, hBeq]
      · intro A hA hmono
        refine ⟨M.iUnion_mem A (fun n => (hA n).1), ?_⟩
        have hEq : (⋃ n, A n) ∩ Xseq k = ⋃ n, (A n ∩ Xseq k) := Set.iUnion_inter (Xseq k) A
        rw [hEq]
        have hAm : ∀ n, A n ∩ Xseq k ∈ M.sets := fun n => M.inter_mem (hA n).1 hXkM
        have hAmono : Monotone (fun n => A n ∩ Xseq k) := fun m n hmn =>
          Set.inter_subset_inter_left (Xseq k) (hmono hmn)
        rw [TINT_PRO_00026_continuity_from_below μ _ hAm hAmono,
            TINT_PRO_00026_continuity_from_below ν _ hAm hAmono]
        congr 1; ext s
        simp only [Set.mem_range]
        constructor
        · rintro ⟨n, rfl⟩; exact ⟨n, ((hA n).2).symm⟩
        · rintro ⟨n, rfl⟩; exact ⟨n, (hA n).2⟩
    have hP_sub_ℒk : P ⊆ ℒk := fun A hA =>
      ⟨hP_sub_M hA, hagree (A ∩ Xseq k) (hpi hA (hXmem k))⟩
    intro E hE
    exact (TINT_THM_00034_pi_lambda hpi hℒk_lam hP_sub_ℒk hE).2
  intro E hE
  have hEU : E = ⋃ k, (E ∩ Xseq k) := by
    rw [← Set.inter_iUnion, hXcov, Set.inter_univ]
  have hEm : ∀ k, E ∩ Xseq k ∈ M.sets := fun k => M.inter_mem hE (hP_sub_M (hXmem k))
  have hEmono : Monotone (fun k => E ∩ Xseq k) := fun m n hmn =>
    Set.inter_subset_inter_right E (hXmono hmn)
  conv_lhs => rw [hEU]
  conv_rhs => rw [hEU]
  rw [TINT_PRO_00026_continuity_from_below μ _ hEm hEmono,
      TINT_PRO_00026_continuity_from_below ν _ hEm hEmono]
  congr 1; ext s
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, (hstep k E hE).symm⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, hstep k E hE⟩

/-! ### `TINT-THM-00035` (§7.2.4, `choice-use: AC_omega`): Teorema de Carathéodory–Hahn -/

/-- Aditividad finita y monotonía de una premedida sobre un álgebra `𝒜`. -/
lemma preMeasure_union_disjoint {X : Type*} {𝒜 : TINT_DEF_00017_SetAlgebra X}
    (μ₀ : TINT_DEF_00029_PreMeasure 𝒜) {A B : Set X}
    (hA : A ∈ 𝒜.sets) (hB : B ∈ 𝒜.sets) (hdisj : Disjoint A B) :
    μ₀ (A ∪ B) = μ₀ A + μ₀ B := by
  let f : ℕ → Set X := fun n => if n = 0 then A else if n = 1 then B else ∅
  have hf_mem : ∀ n, f n ∈ 𝒜.sets := fun n => by
    dsimp only [f]; split_ifs
    · exact hA
    · exact hB
    · exact setAlgebra_empty_mem 𝒜
  have hf_disj : Pairwise (Disjoint on f) := by
    intro i j hij
    dsimp only [Function.onFun, f]
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · exact False.elim (hij (hi0.trans hj0.symm))
      · by_cases hj1 : j = 1
        · simp [hi0, hj1, hdisj]
        · simp [hi0, hj0, hj1]
    · by_cases hi1 : i = 1
      · by_cases hj0 : j = 0
        · simp [hi1, hj0, hdisj.symm]
        · by_cases hj1 : j = 1
          · exact False.elim (hij (hi1.trans hj1.symm))
          · simp [hi1, hj0, hj1]
      · simp [hi0, hi1]
  have hU : (⋃ n, f n) = A ∪ B := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, f]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h0 : n = 0
      · left; simpa [h0] using hn
      · by_cases h1 : n = 1
        · right; simpa [h0, h1] using hn
        · simp [h0, h1] at hn
    · rintro (hx | hx)
      · exact ⟨0, by simpa⟩
      · exact ⟨1, by simpa⟩
  have hUmem : (⋃ n, f n) ∈ 𝒜.sets := by rw [hU]; exact 𝒜.union_mem hA hB
  rw [← hU, μ₀.iUnion_disjoint f hf_mem hf_disj hUmem]
  rw [extSeries_eq_finset_sum_of_vanish (m := 2) (fun n hn => by
    dsimp only [f]; rw [if_neg (by omega), if_neg (by omega)]; exact μ₀.empty)]
  simp [Finset.sum_range_succ, f]

lemma preMeasure_mono {X : Type*} {𝒜 : TINT_DEF_00017_SetAlgebra X}
    (μ₀ : TINT_DEF_00029_PreMeasure 𝒜) {A B : Set X}
    (hA : A ∈ 𝒜.sets) (hB : B ∈ 𝒜.sets) (hAB : A ⊆ B) : μ₀ A ≤ μ₀ B := by
  have hU : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
  rw [hU, preMeasure_union_disjoint μ₀ hA (setAlgebra_sdiff_mem 𝒜 hB hA) disjoint_sdiff_self_right]
  exact le_add_right _ _

/-- `TINT-THM-00035`: Medida exterior inducida `μ*(E)` por una premedida `μ₀` sobre `𝒜`. -/
noncomputable def TINT_THM_00035_inducedOuterVal {X : Type*} {𝒜 : TINT_DEF_00017_SetAlgebra X}
    (μ₀ : TINT_DEF_00029_PreMeasure 𝒜) (E : Set X) : TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnInf
    { s | ∃ f : ℕ → Set X, (∀ k, f k ∈ 𝒜.sets) ∧ E ⊆ (⋃ k, f k) ∧
        s = TINT_DEF_00016_extSeries (fun k => μ₀ (f k)) }

/-- `TINT-THM-00035` (Parte 1, `AC_omega`): `μ*` es una medida exterior en `X`. -/
noncomputable def TINT_THM_00035_inducedOuter {X : Type*} {𝒜 : TINT_DEF_00017_SetAlgebra X}
    (μ₀ : TINT_DEF_00029_PreMeasure 𝒜) : TINT_DEF_00021_OuterMeasure X where
  toFun := TINT_THM_00035_inducedOuterVal μ₀
  empty := by
    refine le_antisymm ?_ (zero_le _)
    refine nnInf_le ⟨fun _ => ∅, fun _ => setAlgebra_empty_mem 𝒜, Set.empty_subset _, ?_⟩
    simp [μ₀.empty, TINT_DEF_00016_extSeries_zero]
  mono := fun {A B} hAB => by
    refine nnInf_mono ?_
    rintro s ⟨f, hfm, hcov, rfl⟩
    exact ⟨f, hfm, hAB.trans hcov, rfl⟩
  iUnion_le := fun E => by
    by_cases hinf : TINT_DEF_00016_extSeries (fun m => TINT_THM_00035_inducedOuterVal μ₀ (E m)) = posInf
    · rw [hinf]; exact le_posInf _
    · have hsum_fin : TINT_DEF_00016_extSeries (fun m => TINT_THM_00035_inducedOuterVal μ₀ (E m)) < posInf :=
        ne_posInf_iff_lt_posInf.mp hinf
      obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hsum_fin
      have hE_fin : ∀ m, TINT_THM_00035_inducedOuterVal μ₀ (E m) < posInf := fun m =>
        lt_of_le_of_lt (TINT_DEF_00016_term_le_extSeries (fun k => TINT_THM_00035_inducedOuterVal μ₀ (E k)) m) hsum_fin
      have hle_eps : ∀ ε : ℝ, 0 < ε →
          TINT_THM_00035_inducedOuterVal μ₀ (⋃ m, E m) ≤ ofReal (S + ε) := by
        intro ε hε
        -- Invocación explícita de `AC_omega`
        have hex : ∀ m : ℕ, ∃ f : ℕ → Set X, (∀ k, f k ∈ 𝒜.sets) ∧ E m ⊆ (⋃ k, f k) ∧
            TINT_DEF_00016_extSeries (fun k => μ₀ (f k)) <
              TINT_THM_00035_inducedOuterVal μ₀ (E m) +
                finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity) := by
          intro m
          obtain ⟨rm, hrm, hEm⟩ := (lt_posInf_iff_exists_finite _).mp (hE_fin m)
          have hlt : TINT_THM_00035_inducedOuterVal μ₀ (E m) <
              TINT_THM_00035_inducedOuterVal μ₀ (E m) +
                finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity) := by
            rw [hEm, finite_add_finite]
            show rm < rm + ε * (1 / 2 : ℝ) ^ (m + 1)
            have hpos : 0 < ε * (1 / 2 : ℝ) ^ (m + 1) := by positivity
            linarith
          obtain ⟨_, ⟨f, hfm, hcov, rfl⟩, hflt⟩ := exists_lt_of_nnInf_lt hlt
          exact ⟨f, hfm, hcov, hflt⟩
        classical
        let U : ℕ → ℕ → Set X := fun m => (hex m).choose
        have hU_mem : ∀ m k, U m k ∈ 𝒜.sets := fun m => (hex m).choose_spec.1
        have hU_cov : ∀ m, E m ⊆ ⋃ k, U m k := fun m => (hex m).choose_spec.2.1
        have hU_sum : ∀ m, TINT_DEF_00016_extSeries (fun k => μ₀ (U m k)) ≤
            TINT_THM_00035_inducedOuterVal μ₀ (E m) +
              finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity) := fun m =>
          le_of_lt (hex m).choose_spec.2.2
        let φ : ℕ ≃ ℕ × ℕ := TINT_THM_00022_cantorEquiv.symm
        let W : ℕ → Set X := fun r => U (φ r).1 (φ r).2
        have hW_mem : ∀ r, W r ∈ 𝒜.sets := fun r => hU_mem _ _
        have hW_cov : (⋃ m, E m) ⊆ ⋃ r, W r := by
          intro x hx
          obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hU_cov m hxm)
          refine Set.mem_iUnion.mpr ⟨φ.symm (m, k), ?_⟩
          simpa [W] using hxk
        have hgeo : TINT_DEF_00016_extSeries
            (fun m => finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity)) =
            finite ε (le_of_lt hε) := by
          have hrew : (fun m : ℕ => finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity)) =
              (fun m : ℕ => ofReal (ε * (1 / 2 : ℝ) ^ (m + 1))) :=
            funext fun m => (ofReal_of_nonneg (by positivity)).symm
          rw [hrew]
          have hhas : HasSum (fun m : ℕ => ε * (1 / 2 : ℝ) ^ (m + 1)) ε := by
            have h0 : HasSum (fun m : ℕ => (1 / 2 : ℝ) ^ m) 2 := by
              have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) < 1)
              have hv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
              rwa [hv] at h
            have h1 := h0.mul_left (ε / 2)
            have h2 : (ε / 2) * 2 = ε := by ring
            rw [h2] at h1
            exact h1.congr_fun fun m => by rw [pow_succ]; ring
          rw [extSeries_ofReal_eq_tsum (fun m => by positivity) hhas.summable, hhas.tsum_eq,
              ofReal_of_nonneg (le_of_lt hε)]
        have hW_le : TINT_DEF_00016_extSeries (fun r => μ₀ (W r)) ≤ ofReal (S + ε) := by
          have hW_eq : TINT_DEF_00016_extSeries (fun r => μ₀ (W r)) =
              TINT_DEF_00016_extSeries (fun m => TINT_DEF_00016_extSeries (fun k => μ₀ (U m k))) :=
            (TINT_THM_00022_discrete_tonelli (fun m k => μ₀ (U m k)) φ).2.symm
          rw [hW_eq]
          calc TINT_DEF_00016_extSeries (fun m => TINT_DEF_00016_extSeries (fun k => μ₀ (U m k)))
              ≤ TINT_DEF_00016_extSeries (fun m =>
                  TINT_THM_00035_inducedOuterVal μ₀ (E m) +
                    finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity)) :=
                TINT_THM_00022_mono hU_sum
            _ = TINT_DEF_00016_extSeries (fun m => TINT_THM_00035_inducedOuterVal μ₀ (E m)) +
                TINT_DEF_00016_extSeries (fun m => finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity)) :=
                TINT_THM_00022_add _ _
            _ = finite S hS + finite ε (le_of_lt hε) := by rw [hSeq, hgeo]
            _ = ofReal (S + ε) := by
                rw [finite_add_finite, ofReal_of_nonneg (by linarith)]
        exact le_trans (nnInf_le ⟨W, hW_mem, hW_cov, rfl⟩) hW_le
      rw [hSeq]
      cases hval : TINT_THM_00035_inducedOuterVal μ₀ (⋃ m, E m) with
      | posInf =>
        have h1 := hle_eps 1 zero_lt_one
        rw [hval, ofReal_of_nonneg (by linarith)] at h1
        exact False.elim (not_lt_of_ge h1 (finite_lt_posInf _ _))
      | finite r hr =>
        show r ≤ S
        by_contra hgt
        push Not at hgt
        have hε : 0 < (r - S) / 2 := by linarith
        have h1 := hle_eps ((r - S) / 2) hε
        rw [hval, ofReal_of_nonneg (by linarith)] at h1
        have h2 : r ≤ S + (r - S) / 2 := finite_le_finite.mp h1
        linarith

private lemma inducedOuter_eq_preMeasure {X : Type*} {𝒜 : TINT_DEF_00017_SetAlgebra X}
    (μ₀ : TINT_DEF_00029_PreMeasure 𝒜) {A : Set X} (hA : A ∈ 𝒜.sets) :
    TINT_THM_00035_inducedOuter μ₀ A = μ₀ A := by
  refine le_antisymm ?_ ?_
  · let f : ℕ → Set X := fun k => if k = 0 then A else ∅
    have hfm : ∀ k, f k ∈ 𝒜.sets := fun k => by
      dsimp only [f]; split_ifs
      · exact hA
      · exact setAlgebra_empty_mem 𝒜
    have hcov : A ⊆ ⋃ k, f k := fun x hx => Set.mem_iUnion.mpr ⟨0, by simpa [f] using hx⟩
    have hsum : TINT_DEF_00016_extSeries (fun k => μ₀ (f k)) = μ₀ A := by
      rw [extSeries_eq_finset_sum_of_vanish (m := 1) (fun n hn => by
        dsimp only [f]; rw [if_neg (by omega)]; exact μ₀.empty)]
      simp [f]
    exact hsum ▸ nnInf_le ⟨f, hfm, hcov, rfl⟩
  · refine le_nnInf ?_
    rintro _ ⟨f, hfm, hcov, rfl⟩
    let B : ℕ → Set X := fun k => (A ∩ f k) \ (⋃ j < k, f j)
    have hBm : ∀ k, B k ∈ 𝒜.sets := fun k =>
      setAlgebra_sdiff_mem 𝒜 (setAlgebra_inter_mem 𝒜 hA (hfm k)) (setAlgebra_finUnion_mem 𝒜 f hfm k)
    have hBdisj : Pairwise (Disjoint on B) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1.2⟩)
      · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1.2⟩)
    have hBU : (⋃ k, B k) = A := by
      ext x
      simp only [Set.mem_iUnion, B, Set.mem_sdiff, Set.mem_inter_iff]
      constructor
      · rintro ⟨k, ⟨hxA, _⟩, _⟩; exact hxA
      · intro hxA
        have hex : ∃ k, x ∈ f k := Set.mem_iUnion.mp (hcov hxA)
        classical
        let k := Nat.find hex
        refine ⟨k, ⟨hxA, Nat.find_spec hex⟩, ?_⟩
        rintro ⟨j, hjk, hxj⟩
        exact Nat.find_min hex hjk hxj
    have hBU_mem : (⋃ k, B k) ∈ 𝒜.sets := by rw [hBU]; exact hA
    have hEq := μ₀.iUnion_disjoint B hBm hBdisj hBU_mem
    rw [hBU] at hEq
    rw [hEq]
    refine TINT_THM_00022_mono fun k => preMeasure_mono μ₀ (hBm k) (hfm k) ?_
    exact fun x hx => hx.1.2

private lemma inducedOuter_caratheodoryMeasurable {X : Type*} {𝒜 : TINT_DEF_00017_SetAlgebra X}
    (μ₀ : TINT_DEF_00029_PreMeasure 𝒜) {A : Set X} (hA : A ∈ 𝒜.sets) :
    TINT_DEF_00021_CaratheodoryMeasurable (TINT_THM_00035_inducedOuter μ₀) A := by
  let μs := TINT_THM_00035_inducedOuter μ₀
  intro T
  refine le_antisymm ?_ ?_
  · have hU : T = (T ∩ A) ∪ (T \ A) := (Set.inter_union_sdiff T A).symm
    let g : ℕ → Set X := fun n => if n = 0 then T ∩ A else if n = 1 then T \ A else ∅
    have hUg : T ⊆ ⋃ n, g n := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Set.mem_iUnion.mpr ⟨0, by simpa [g] using ⟨hx, hxA⟩⟩
      · exact Set.mem_iUnion.mpr ⟨1, by simpa [g] using ⟨hx, hxA⟩⟩
    have hle := le_trans (μs.mono hUg) (μs.iUnion_le g)
    have hsum : TINT_DEF_00016_extSeries (fun n => μs (g n)) = μs (T ∩ A) + μs (T \ A) := by
      rw [extSeries_eq_finset_sum_of_vanish (m := 2) (fun n hn => by
        dsimp only [g]; rw [if_neg (by omega), if_neg (by omega)]; exact μs.empty)]
      simp [Finset.sum_range_succ, g]
    rwa [hsum] at hle
  · by_cases hT : μs T = posInf
    · rw [hT]; exact le_posInf _
    · have hTfin : μs T < posInf := ne_posInf_iff_lt_posInf.mp hT
      obtain ⟨r, hr, hTr⟩ := (lt_posInf_iff_exists_finite _).mp hTfin
      have hle_eps : ∀ ε : ℝ, 0 < ε → μs (T ∩ A) + μs (T \ A) ≤ ofReal (r + ε) := by
        intro ε hε
        have hlt : μs T < finite (r + ε) (by linarith) := by
          rw [hTr]; exact finite_lt_finite.mpr (by linarith)
        obtain ⟨_, ⟨f, hfm, hcov, rfl⟩, hflt⟩ := exists_lt_of_nnInf_lt hlt
        have h1 : μs (T ∩ A) ≤ TINT_DEF_00016_extSeries (fun k => μ₀ (f k ∩ A)) := by
          refine nnInf_le ⟨fun k => f k ∩ A, fun k => setAlgebra_inter_mem 𝒜 (hfm k) hA, ?_, rfl⟩
          intro x ⟨hxT, hxA⟩
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hxT)
          exact Set.mem_iUnion.mpr ⟨k, hxk, hxA⟩
        have h2 : μs (T \ A) ≤ TINT_DEF_00016_extSeries (fun k => μ₀ (f k \ A)) := by
          refine nnInf_le ⟨fun k => f k \ A, fun k => setAlgebra_sdiff_mem 𝒜 (hfm k) hA, ?_, rfl⟩
          intro x ⟨hxT, hxA⟩
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hxT)
          exact Set.mem_iUnion.mpr ⟨k, hxk, hxA⟩
        have hsplit : ∀ k, μ₀ (f k ∩ A) + μ₀ (f k \ A) = μ₀ (f k) := fun k => by
          rw [← preMeasure_union_disjoint μ₀ (setAlgebra_inter_mem 𝒜 (hfm k) hA)
            (setAlgebra_sdiff_mem 𝒜 (hfm k) hA)
            (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)]
          rw [Set.inter_union_sdiff]
        calc μs (T ∩ A) + μs (T \ A)
            ≤ TINT_DEF_00016_extSeries (fun k => μ₀ (f k ∩ A)) +
              TINT_DEF_00016_extSeries (fun k => μ₀ (f k \ A)) := add_le_add' h1 h2
          _ = TINT_DEF_00016_extSeries (fun k => μ₀ (f k ∩ A) + μ₀ (f k \ A)) :=
              (TINT_THM_00022_add _ _).symm
          _ = TINT_DEF_00016_extSeries (fun k => μ₀ (f k)) := by
              congr 1; funext k; exact hsplit k
          _ ≤ finite (r + ε) (by linarith) := le_of_lt hflt
          _ = ofReal (r + ε) := (ofReal_of_nonneg (by linarith)).symm
      rw [hTr]
      cases hval : μs (T ∩ A) + μs (T \ A) with
      | posInf =>
        have h1 := hle_eps 1 zero_lt_one
        rw [hval, ofReal_of_nonneg (by linarith)] at h1
        exact False.elim (not_lt_of_ge h1 (finite_lt_posInf _ _))
      | finite s hs =>
        show s ≤ r
        by_contra hgt
        push Not at hgt
        have h1 := hle_eps ((s - r) / 2) (by linarith)
        rw [hval, ofReal_of_nonneg (by linarith)] at h1
        have h2 : s ≤ r + (s - r) / 2 := finite_le_finite.mp h1
        linarith

/-- `TINT-THM-00035` (Parte 3): Medida extendida `μ := μ*|_{σ(𝒜)}` sobre `(X, σ(𝒜))`. -/
noncomputable def TINT_THM_00035_extendedMeasure {X : Type*} {𝒜 : TINT_DEF_00017_SetAlgebra X}
    (μ₀ : TINT_DEF_00029_PreMeasure 𝒜) :
    TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra 𝒜.sets) where
  toFun := (TINT_THM_00035_inducedOuter μ₀).toFun
  empty := (TINT_THM_00035_inducedOuter μ₀).empty
  iUnion_disjoint f hf hdisj := by
    let μs := TINT_THM_00035_inducedOuter μ₀
    have hsub : (TINT_DEF_00017_generateSigmaAlgebra 𝒜.sets).sets ⊆
        (TINT_THM_00024_caratheodorySigma μs).sets := fun E hE =>
      hE (TINT_THM_00024_caratheodorySigma μs) fun A hA => inducedOuter_caratheodoryMeasurable μ₀ hA
    exact (TINT_THM_00024_caratheodoryMeasure μs).iUnion_disjoint f (fun n => hsub (hf n)) hdisj

/-- `TINT-THM-00035` (Teorema de extensión de Carathéodory–Hahn, `choice-use: AC_omega`):
(1) `μ*` coincide con `μ₀` en `𝒜` y todo conjunto de `𝒜` es `μ*`-medible;
(2) `μ := μ*|_{σ(𝒜)}` es una medida sobre `σ(𝒜)` que extiende a `μ₀`;
(3) si `μ₀` es `σ`-finita sobre `𝒜`, entonces `μ` es `σ`-finita y es la única medida sobre
`σ(𝒜)` que extiende a `μ₀`. -/
theorem TINT_THM_00035_caratheodory_hahn {X : Type*} {𝒜 : TINT_DEF_00017_SetAlgebra X}
    (μ₀ : TINT_DEF_00029_PreMeasure 𝒜) :
    (∀ A ∈ 𝒜.sets,
      TINT_THM_00035_inducedOuter μ₀ A = μ₀ A ∧
      TINT_DEF_00021_CaratheodoryMeasurable (TINT_THM_00035_inducedOuter μ₀) A) ∧
    (∀ A ∈ 𝒜.sets, TINT_THM_00035_extendedMeasure μ₀ A = μ₀ A) ∧
    (TINT_DEF_00029_IsSigmaFinitePreMeasure μ₀ →
      TINT_DEF_00020_IsSigmaFinite (TINT_THM_00035_extendedMeasure μ₀) ∧
      ∀ ν : TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra 𝒜.sets),
        (∀ A ∈ 𝒜.sets, ν A = μ₀ A) →
        ∀ E ∈ (TINT_DEF_00017_generateSigmaAlgebra 𝒜.sets).sets,
          ν E = TINT_THM_00035_extendedMeasure μ₀ E) := by
  have h1 : ∀ A ∈ 𝒜.sets,
      TINT_THM_00035_inducedOuter μ₀ A = μ₀ A ∧
      TINT_DEF_00021_CaratheodoryMeasurable (TINT_THM_00035_inducedOuter μ₀) A :=
    fun A hA => ⟨inducedOuter_eq_preMeasure μ₀ hA, inducedOuter_caratheodoryMeasurable μ₀ hA⟩
  have h2 : ∀ A ∈ 𝒜.sets, TINT_THM_00035_extendedMeasure μ₀ A = μ₀ A :=
    fun A hA => (h1 A hA).1
  refine ⟨h1, h2, ?_⟩
  rintro ⟨W, hWm, hWcov, hWfin⟩
  let μ := TINT_THM_00035_extendedMeasure μ₀
  let Xseq : ℕ → Set X := fun k => ⋃ j < k + 1, W j
  have hXmem : ∀ k, Xseq k ∈ 𝒜.sets := fun k => setAlgebra_finUnion_mem 𝒜 W hWm (k + 1)
  have hXmono : Monotone Xseq := by
    intro m n hmn x hx
    obtain ⟨j, hjm, hxj⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨j, lt_of_lt_of_le hjm (Nat.add_le_add_right hmn 1), hxj⟩
  have hXcov : (⋃ k, Xseq k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Xseq]
    have hx : x ∈ ⋃ j, W j := hWcov.symm ▸ trivial
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    exact ⟨j, j, Nat.lt_succ_self j, hxj⟩
  have hXfin : ∀ k, μ (Xseq k) < posInf := by
    intro k
    induction k with
    | zero =>
      have hEq : Xseq 0 = W 0 := by ext x; simp [Xseq]
      rw [hEq, h2 (W 0) (hWm 0)]
      exact hWfin 0
    | succ k ih =>
      have hEq : Xseq (k + 1) = Xseq k ∪ W (k + 1) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union, Xseq]
        constructor
        · rintro ⟨j, hj, hxj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inl ⟨j, hlt, hxj⟩
          · exact Or.inr hxj
        · rintro (⟨j, hlt, hxj⟩ | hxk)
          · exact ⟨j, Nat.lt_succ_of_lt hlt, hxj⟩
          · exact ⟨k + 1, Nat.lt_succ_self (k + 1), hxk⟩
      rw [hEq]
      have hXkm : Xseq k ∈ (TINT_DEF_00017_generateSigmaAlgebra 𝒜.sets).sets :=
        fun _ hsub => hsub (hXmem k)
      have hWkm : W (k + 1) ∈ (TINT_DEF_00017_generateSigmaAlgebra 𝒜.sets).sets :=
        fun _ hsub => hsub (hWm (k + 1))
      have hsub : Xseq k ∪ W (k + 1) = Xseq k ∪ (W (k + 1) \ Xseq k) := by
        ext x; simp
      have hle : μ (Xseq k ∪ W (k + 1)) ≤ μ (Xseq k) + μ (W (k + 1)) := by
        rw [hsub, TINT_PRO_00026_union_disjoint μ hXkm
          ((TINT_DEF_00017_generateSigmaAlgebra 𝒜.sets).sdiff_mem hWkm hXkm)
          (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1)]
        exact add_le_add' (le_refl _)
          (TINT_PRO_00026_mono_and_sdiff μ
            ((TINT_DEF_00017_generateSigmaAlgebra 𝒜.sets).sdiff_mem hWkm hXkm) hWkm Set.sdiff_subset).2.1
      have hWfin' : μ (W (k + 1)) < posInf := by
        rw [h2 (W (k + 1)) (hWm (k + 1))]; exact hWfin (k + 1)
      obtain ⟨a, ha, hμX⟩ := (lt_posInf_iff_exists_finite _).mp ih
      obtain ⟨b, hb, hμW⟩ := (lt_posInf_iff_exists_finite _).mp hWfin'
      refine lt_of_le_of_lt hle ?_
      rw [hμX, hμW, finite_add_finite]
      exact finite_lt_posInf _ _
  refine ⟨⟨Xseq, fun k _ hsub => hsub (hXmem k), hXcov, hXfin⟩, ?_⟩
  intro ν hν
  have hagree : ∀ A ∈ 𝒜.sets, μ A = ν A := fun A hA => by rw [h2 A hA, hν A hA]
  intro E hE
  exact (TINT_COR_00010_uniqueness_pi_system (setAlgebra_isPiSystem 𝒜) μ ν hagree
    Xseq hXmem hXmono hXcov hXfin E hE).symm

/-! ### `TINT-DEF-00030` (§7.2.5, `choice-use: none`): Familia y medida completadas -/

/-- `TINT-DEF-00030`: Familia completada `ℳ̄ := { E ∪ Z | E ∈ ℳ, ∃ N ∈ ℳ, Z ⊆ N ∧ μ(N) = 0 }`. -/
def TINT_DEF_00030_completedSets {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) : Set (Set X) :=
  { A | ∃ E Z N : Set X, E ∈ M.sets ∧ N ∈ M.sets ∧ μ N = 0 ∧ Z ⊆ N ∧ A = E ∪ Z }

/-- `TINT-DEF-00030`: Valor candidato `μ̄(A) := μ(E)` para `A = E ∪ Z ∈ ℳ̄` (`0` fuera de `ℳ̄`). -/
noncomputable def TINT_DEF_00030_completedVal {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (A : Set X) : TINT_DEF_00015_NNExtReal := by
  classical
  exact if h : A ∈ TINT_DEF_00030_completedSets μ then μ h.choose else 0

/-! ### `TINT-PRO-00034` (§7.2.6, `choice-use: AC_omega`): Propiedades y caracterización universal -/

/-- `TINT-PRO-00034` (Parte 1): Buena definición de `μ̄` independiente de la descomposición. -/
theorem TINT_PRO_00034_well_defined {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E₁ E₂ Z₁ Z₂ N₁ N₂ : Set X}
    (hE₁ : E₁ ∈ M.sets) (hE₂ : E₂ ∈ M.sets)
    (hN₁ : N₁ ∈ M.sets) (hN₂ : N₂ ∈ M.sets)
    (hμN₁ : μ N₁ = 0) (hμN₂ : μ N₂ = 0)
    (hZ₁ : Z₁ ⊆ N₁) (hZ₂ : Z₂ ⊆ N₂)
    (heq : E₁ ∪ Z₁ = E₂ ∪ Z₂) :
    μ E₁ = μ E₂ := by
  have hle : ∀ {A B W₁ W₂ K₂ : Set X},
      A ∈ M.sets → B ∈ M.sets → K₂ ∈ M.sets → μ K₂ = 0 → W₂ ⊆ K₂ →
      A ∪ W₁ = B ∪ W₂ → μ A ≤ μ B := by
    intro A B W₁ W₂ K₂ hA hB hK₂ hμK₂ hW₂ hEq
    have hsub : A ⊆ B ∪ K₂ := by
      intro x hx
      have hx' : x ∈ B ∪ W₂ := hEq ▸ Or.inl hx
      rcases hx' with hxB | hxW
      · exact Or.inl hxB
      · exact Or.inr (hW₂ hxW)
    have h1 := (TINT_PRO_00026_mono_and_sdiff μ hA (M.union_mem hB hK₂) hsub).2.1
    have h2 : μ (B ∪ K₂) ≤ μ B + μ K₂ := by
      have hU : B ∪ K₂ = B ∪ (K₂ \ B) := by ext x; simp
      rw [hU, TINT_PRO_00026_union_disjoint μ hB (M.sdiff_mem hK₂ hB)
        (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha)]
      exact add_le_add' (le_refl _)
        (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hK₂ hB) hK₂ Set.sdiff_subset).2.1
    calc μ A ≤ μ (B ∪ K₂) := h1
      _ ≤ μ B + μ K₂ := h2
      _ = μ B := by rw [hμK₂, add_zero]
  exact le_antisymm
    (hle hE₁ hE₂ hN₂ hμN₂ hZ₂ heq)
    (hle hE₂ hE₁ hN₁ hμN₁ hZ₁ heq.symm)

lemma completedVal_eq {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A E Z N : Set X}
    (hE : E ∈ M.sets) (hN : N ∈ M.sets) (hμN : μ N = 0)
    (hZ : Z ⊆ N) (hA : A = E ∪ Z) :
    TINT_DEF_00030_completedVal μ A = μ E := by
  have hmem : A ∈ TINT_DEF_00030_completedSets μ := ⟨E, Z, N, hE, hN, hμN, hZ, hA⟩
  unfold TINT_DEF_00030_completedVal
  rw [dif_pos hmem]
  obtain ⟨Z', N', hE', hN', hμN', hZ', hA'⟩ := hmem.choose_spec
  exact TINT_PRO_00034_well_defined μ hE' hE hN' hN hμN' hμN hZ' hZ (hA'.symm.trans hA)

/-- `TINT-PRO-00034` (Parte 2a, `AC_omega`): `σ`-álgebra completada `ℳ̄`. -/
def TINT_PRO_00034_completedSigma {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) : TINT_DEF_00017_SigmaAlgebra X where
  sets := TINT_DEF_00030_completedSets μ
  univ_mem := ⟨Set.univ, ∅, ∅, M.univ_mem, M.empty_mem, μ.empty, Set.Subset.rfl, by simp⟩
  compl_mem := by
    rintro A ⟨E, Z, N, hE, hN, hμN, hZ, rfl⟩
    refine ⟨(E ∪ N)ᶜ, (E ∪ Z)ᶜ \ (E ∪ N)ᶜ, N, M.compl_mem (M.union_mem hE hN), hN, hμN, ?_, ?_⟩
    · intro x ⟨hx1, hx2⟩
      by_contra hxN
      apply hx2
      intro hxUN
      rcases hxUN with hxE | hxN'
      · exact hx1 (Or.inl hxE)
      · exact hxN hxN'
    · ext x
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or]
      constructor
      · intro ⟨hxE, hxZ⟩
        by_cases hxN : x ∈ N
        · exact Or.inr ⟨⟨hxE, hxZ⟩, fun h => h.2 hxN⟩
        · exact Or.inl ⟨hxE, hxN⟩
      · rintro (⟨hxE, hxN⟩ | ⟨⟨hxE, hxZ⟩, _⟩)
        · exact ⟨hxE, fun hxZ => hxN (hZ hxZ)⟩
        · exact ⟨hxE, hxZ⟩
  iUnion_mem := fun f hf => by
    -- Invocación explícita de `AC_omega` para elegir `(E_k, Z_k, N_k)` por cada `k`
    classical
    let E : ℕ → Set X := fun k => (hf k).choose
    let Z : ℕ → Set X := fun k => (hf k).choose_spec.choose
    let N : ℕ → Set X := fun k => (hf k).choose_spec.choose_spec.choose
    have hEm : ∀ k, E k ∈ M.sets := fun k => (hf k).choose_spec.choose_spec.choose_spec.1
    have hNm : ∀ k, N k ∈ M.sets := fun k => (hf k).choose_spec.choose_spec.choose_spec.2.1
    have hμN : ∀ k, μ (N k) = 0 := fun k => (hf k).choose_spec.choose_spec.choose_spec.2.2.1
    have hZN : ∀ k, Z k ⊆ N k := fun k => (hf k).choose_spec.choose_spec.choose_spec.2.2.2.1
    have hfEq : ∀ k, f k = E k ∪ Z k := fun k => (hf k).choose_spec.choose_spec.choose_spec.2.2.2.2
    refine ⟨⋃ k, E k, ⋃ k, Z k, ⋃ k, N k, M.iUnion_mem E hEm, M.iUnion_mem N hNm, ?_, ?_, ?_⟩
    · refine le_antisymm ?_ (zero_le _)
      calc μ (⋃ k, N k)
          ≤ TINT_DEF_00016_extSeries (fun k => μ (N k)) :=
            TINT_PRO_00026_countable_subadditivity μ N hNm
        _ = 0 := by simp [hμN, TINT_DEF_00016_extSeries_zero]
    · intro x hx
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨k, hZN k hxk⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨k, hxk⟩
        rw [hfEq k] at hxk
        rcases hxk with hxE | hxZ
        · exact Or.inl ⟨k, hxE⟩
        · exact Or.inr ⟨k, hxZ⟩
      · rintro (⟨k, hxE⟩ | ⟨k, hxZ⟩)
        · exact ⟨k, by rw [hfEq k]; exact Or.inl hxE⟩
        · exact ⟨k, by rw [hfEq k]; exact Or.inr hxZ⟩

/-- `TINT-PRO-00034` (Parte 2b, `AC_omega`): Medida completada `μ̄` sobre `(X, ℳ̄)`. -/
noncomputable def TINT_PRO_00034_completedMeasure {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    TINT_DEF_00020_Measure (TINT_PRO_00034_completedSigma μ) where
  toFun := TINT_DEF_00030_completedVal μ
  empty := completedVal_eq μ M.empty_mem M.empty_mem μ.empty Set.Subset.rfl (by simp) |>.trans μ.empty
  iUnion_disjoint f hf hdisj := by
    classical
    let E : ℕ → Set X := fun k => (hf k).choose
    let Z : ℕ → Set X := fun k => (hf k).choose_spec.choose
    let N : ℕ → Set X := fun k => (hf k).choose_spec.choose_spec.choose
    have hEm : ∀ k, E k ∈ M.sets := fun k => (hf k).choose_spec.choose_spec.choose_spec.1
    have hNm : ∀ k, N k ∈ M.sets := fun k => (hf k).choose_spec.choose_spec.choose_spec.2.1
    have hμN : ∀ k, μ (N k) = 0 := fun k => (hf k).choose_spec.choose_spec.choose_spec.2.2.1
    have hZN : ∀ k, Z k ⊆ N k := fun k => (hf k).choose_spec.choose_spec.choose_spec.2.2.2.1
    have hfEq : ∀ k, f k = E k ∪ Z k := fun k => (hf k).choose_spec.choose_spec.choose_spec.2.2.2.2
    have hEdisj : Pairwise (Disjoint on E) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hxi hxj => ?_
      have hi : x ∈ f i := by rw [hfEq i]; exact Or.inl hxi
      have hj : x ∈ f j := by rw [hfEq j]; exact Or.inl hxj
      exact Set.disjoint_left.mp (hdisj hij) hi hj
    have hμNU : μ (⋃ k, N k) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      calc μ (⋃ k, N k)
          ≤ TINT_DEF_00016_extSeries (fun k => μ (N k)) :=
            TINT_PRO_00026_countable_subadditivity μ N hNm
        _ = 0 := by simp [hμN, TINT_DEF_00016_extSeries_zero]
    have hUeq : (⋃ k, f k) = (⋃ k, E k) ∪ (⋃ k, Z k) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨k, hxk⟩
        rw [hfEq k] at hxk
        rcases hxk with hxE | hxZ
        · exact Or.inl ⟨k, hxE⟩
        · exact Or.inr ⟨k, hxZ⟩
      · rintro (⟨k, hxE⟩ | ⟨k, hxZ⟩)
        · exact ⟨k, by rw [hfEq k]; exact Or.inl hxE⟩
        · exact ⟨k, by rw [hfEq k]; exact Or.inr hxZ⟩
    have hZU : (⋃ k, Z k) ⊆ ⋃ k, N k := fun x hx => by
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨k, hZN k hxk⟩
    rw [completedVal_eq μ (M.iUnion_mem E hEm) (M.iUnion_mem N hNm) hμNU hZU hUeq,
        μ.iUnion_disjoint E hEm hEdisj]
    congr 1; funext k
    exact (completedVal_eq μ (hEm k) (hNm k) (hμN k) (hZN k) (hfEq k)).symm

/-- `TINT-PRO-00034` (Partes 2–4, `AC_omega`): Completitud, extensión de `μ`, coincidencia si y sólo
si `μ` ya era completa, caso degenerado `μ(X) = 0`, propiedad universal y criterio de
identificación por encierro nulo. -/
theorem TINT_PRO_00034_completion_properties {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    (M.sets ⊆ (TINT_PRO_00034_completedSigma μ).sets ∧
      ∀ E ∈ M.sets, TINT_PRO_00034_completedMeasure μ E = μ E) ∧
    TINT_DEF_00020_IsComplete (TINT_PRO_00034_completedMeasure μ) ∧
    (TINT_PRO_00034_completedSigma μ = M ↔ TINT_DEF_00020_IsComplete μ) ∧
    (μ Set.univ = 0 →
      (TINT_PRO_00034_completedSigma μ).sets = Set.univ ∧
      ∀ A : Set X, TINT_PRO_00034_completedMeasure μ A = 0) ∧
    (∀ (M' : TINT_DEF_00017_SigmaAlgebra X) (μ' : TINT_DEF_00020_Measure M'),
      TINT_DEF_00020_IsComplete μ' → M.sets ⊆ M'.sets → (∀ E ∈ M.sets, μ' E = μ E) →
      (TINT_PRO_00034_completedSigma μ).sets ⊆ M'.sets ∧
      ∀ A ∈ (TINT_PRO_00034_completedSigma μ).sets,
        μ' A = TINT_PRO_00034_completedMeasure μ A) ∧
    (∀ (M' : TINT_DEF_00017_SigmaAlgebra X) (μ' : TINT_DEF_00020_Measure M'),
      TINT_DEF_00020_IsComplete μ' → M.sets ⊆ M'.sets → (∀ E ∈ M.sets, μ' E = μ E) →
      (∀ A ∈ M'.sets, ∃ F G : Set X, F ∈ M.sets ∧ G ∈ M.sets ∧
        F ⊆ A ∧ A ⊆ G ∧ μ (G \ F) = 0) →
      M' = TINT_PRO_00034_completedSigma μ ∧
      ∀ A ∈ M'.sets, μ' A = TINT_PRO_00034_completedMeasure μ A) := by
  have hext_sets : M.sets ⊆ (TINT_PRO_00034_completedSigma μ).sets := fun E hE =>
    ⟨E, ∅, ∅, hE, M.empty_mem, μ.empty, Set.Subset.rfl, by simp⟩
  have hext_val : ∀ E ∈ M.sets, TINT_PRO_00034_completedMeasure μ E = μ E := fun E hE =>
    completedVal_eq μ hE M.empty_mem μ.empty Set.Subset.rfl (by simp)
  have hcomp : TINT_DEF_00020_IsComplete (TINT_PRO_00034_completedMeasure μ) := by
    rintro A ⟨E, Z, N, hE, hN, hμN, hZN, rfl⟩ hμA B hBA
    have hμE : μ E = 0 := by
      have hval := completedVal_eq μ hE hN hμN hZN rfl
      exact hval.symm.trans hμA
    have hμEN : μ (E ∪ N) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      have hU : E ∪ N = E ∪ (N \ E) := by ext x; simp
      rw [hU, TINT_PRO_00026_union_disjoint μ hE (M.sdiff_mem hN hE)
        (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha), hμE, zero_add]
      exact hμN ▸ (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hN hE) hN Set.sdiff_subset).2.1
    have hBEN : B ⊆ E ∪ N := hBA.trans (Set.union_subset_union_right E hZN)
    exact ⟨∅, B, E ∪ N, M.empty_mem, M.union_mem hE hN, hμEN, hBEN, by simp⟩
  have hiff : TINT_PRO_00034_completedSigma μ = M ↔ TINT_DEF_00020_IsComplete μ := by
    constructor
    · intro hEq N hN hμN A hAN
      have hmem : A ∈ (TINT_PRO_00034_completedSigma μ).sets :=
        ⟨∅, A, N, M.empty_mem, hN, hμN, hAN, by simp⟩
      rwa [hEq] at hmem
    · intro hc
      ext A
      constructor
      · rintro ⟨E, Z, N, hE, hN, hμN, hZN, rfl⟩
        exact M.union_mem hE (hc N hN hμN Z hZN)
      · exact fun hA => hext_sets hA
  have hdeg : μ Set.univ = 0 →
      (TINT_PRO_00034_completedSigma μ).sets = Set.univ ∧
      ∀ A : Set X, TINT_PRO_00034_completedMeasure μ A = 0 := by
    intro h0
    refine ⟨Set.eq_univ_of_forall fun A =>
        ⟨∅, A, Set.univ, M.empty_mem, M.univ_mem, h0, Set.subset_univ A, by simp⟩, fun A => ?_⟩
    exact (completedVal_eq μ M.empty_mem M.univ_mem h0 (Set.subset_univ A) (by simp)).trans μ.empty
  have huniv : ∀ (M' : TINT_DEF_00017_SigmaAlgebra X) (μ' : TINT_DEF_00020_Measure M'),
      TINT_DEF_00020_IsComplete μ' → M.sets ⊆ M'.sets → (∀ E ∈ M.sets, μ' E = μ E) →
      (TINT_PRO_00034_completedSigma μ).sets ⊆ M'.sets ∧
      ∀ A ∈ (TINT_PRO_00034_completedSigma μ).sets,
        μ' A = TINT_PRO_00034_completedMeasure μ A := by
    intro M' μ' hcomp' hsub' hag'
    have hsets : (TINT_PRO_00034_completedSigma μ).sets ⊆ M'.sets := by
      rintro A ⟨E, Z, N, hE, hN, hμN, hZN, rfl⟩
      have hμ'N : μ' N = 0 := (hag' N hN).trans hμN
      exact M'.union_mem (hsub' hE) (hcomp' N (hsub' hN) hμ'N Z hZN)
    refine ⟨hsets, ?_⟩
    rintro A ⟨E, Z, N, hE, hN, hμN, hZN, rfl⟩
    have hμ'N : μ' N = 0 := (hag' N hN).trans hμN
    have hZM' : Z ∈ M'.sets := hcomp' N (hsub' hN) hμ'N Z hZN
    have hμ'Z : μ' Z = 0 :=
      le_antisymm (hμ'N ▸ (TINT_PRO_00026_mono_and_sdiff μ' hZM' (hsub' hN) hZN).2.1) (zero_le _)
    have h1 : μ' E ≤ μ' (E ∪ Z) :=
      (TINT_PRO_00026_mono_and_sdiff μ' (hsub' hE) (M'.union_mem (hsub' hE) hZM') Set.subset_union_left).2.1
    have h2 : μ' (E ∪ Z) ≤ μ' E := by
      have hU : E ∪ Z = E ∪ (Z \ E) := by ext x; simp
      rw [hU, TINT_PRO_00026_union_disjoint μ' (hsub' hE) (M'.sdiff_mem hZM' (hsub' hE))
        (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha)]
      have h3 : μ' (Z \ E) ≤ 0 :=
        hμ'Z ▸ (TINT_PRO_00026_mono_and_sdiff μ' (M'.sdiff_mem hZM' (hsub' hE)) hZM' Set.sdiff_subset).2.1
      calc μ' E + μ' (Z \ E) ≤ μ' E + 0 := add_le_add' (le_refl _) h3
        _ = μ' E := add_zero _
    show μ' (E ∪ Z) = TINT_DEF_00030_completedVal μ (E ∪ Z)
    rw [le_antisymm h2 h1, hag' E hE, completedVal_eq μ hE hN hμN hZN rfl]
  have hsand : ∀ (M' : TINT_DEF_00017_SigmaAlgebra X) (μ' : TINT_DEF_00020_Measure M'),
      TINT_DEF_00020_IsComplete μ' → M.sets ⊆ M'.sets → (∀ E ∈ M.sets, μ' E = μ E) →
      (∀ A ∈ M'.sets, ∃ F G : Set X, F ∈ M.sets ∧ G ∈ M.sets ∧
        F ⊆ A ∧ A ⊆ G ∧ μ (G \ F) = 0) →
      M' = TINT_PRO_00034_completedSigma μ ∧
      ∀ A ∈ M'.sets, μ' A = TINT_PRO_00034_completedMeasure μ A := by
    intro M' μ' hcomp' hsub' hag' hcrit
    obtain ⟨hsets, hvals⟩ := huniv M' μ' hcomp' hsub' hag'
    have hEq : M' = TINT_PRO_00034_completedSigma μ := by
      ext A
      constructor
      · intro hA
        obtain ⟨F, G, hFM, hGM, hFA, hAG, hGF0⟩ := hcrit A hA
        refine ⟨F, A \ F, G \ F, hFM, M.sdiff_mem hGM hFM, hGF0,
          Set.sdiff_subset_sdiff_left hAG, (Set.union_sdiff_cancel hFA).symm⟩
      · exact fun hA => hsets hA
    refine ⟨hEq, fun A hA => hvals A (hEq ▸ hA)⟩
  exact ⟨⟨hext_sets, hext_val⟩, hcomp, hiff, hdeg, huniv, hsand⟩

end TratadoIntegracion.Chapter7.ExtensionCompletion
