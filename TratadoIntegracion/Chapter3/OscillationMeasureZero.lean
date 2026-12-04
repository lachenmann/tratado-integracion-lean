import TratadoIntegracion.Chapter2.Darboux
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Capítulo 3, Sección 3.2 — Oscilación, contenido nulo y medida nula elemental

Certificación en nivel `lean-structural` de los seis resultados de §3.2 de
`TINT-C03 v1.0.0`:

- `TINT-DEF-00006`: Oscilación sobre subconjuntos, oscilación puntual y conjuntos `D_f`, `D_η`.
- `TINT-PRO-00013`: Propiedades de la oscilación y estructura de `D_f` y `D_η`.
- `TINT-DEF-00007`: Contenido nulo de Jordan y medida nula elemental de Lebesgue–Borel.
- `TINT-PRO-00014`: Propiedades elementales del contenido nulo y la medida nula.
- `TINT-CEX-00007`: `ℚ ∩ [0, 1]` tiene medida nula elemental pero no contenido nulo.
- `TINT-LEM-00005`: Unión numerable de conjuntos de medida nula elemental (`choice-use: AC_omega`).

Sin importaciones de teoría de la medida ni integrales preconstruidas de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter3

open TratadoIntegracion.Chapter2

/-! ### `TINT-DEF-00006` (§3.2.1): Oscilación sobre subconjuntos, oscilación puntual y `D_f`, `D_η` -/

/-- Oscilación de `f` sobre un subconjunto `A ⊆ ℝ`: `sup_{A} f - inf_{A} f`. -/
noncomputable def TINT_DEF_00006_setOsc (f : ℝ → ℝ) (A : Set ℝ) : ℝ :=
  sSup (f '' A) - sInf (f '' A)

/-- Oscilación puntual de `f` en `x₀` relativa al dominio `[a, b]`. -/
noncomputable def TINT_DEF_00006_pointOsc (a b : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ δ > 0, r = TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)) }

/-- Conjunto `D_f` de puntos de discontinuidad de `f` relativa a `[a, b]`. -/
def TINT_DEF_00006_discontSet (a b : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  { x ∈ Set.Icc a b | ¬ ContinuousWithinAt f (Set.Icc a b) x }

/-- Conjunto `D_η` de puntos de `[a, b]` con oscilación puntual al menos `η`. -/
def TINT_DEF_00006_oscGeSet (a b : ℝ) (f : ℝ → ℝ) (η : ℝ) : Set ℝ :=
  { x ∈ Set.Icc a b | η ≤ TINT_DEF_00006_pointOsc a b f x }

/-! ### `TINT-PRO-00013` (§3.2.2): Propiedades de la oscilación y estructura de `D_f` y `D_η` -/

/-- Acotación auxiliar de la imagen `f '' A` cuando `f` está acotada en `[a, b]`. -/
lemma image_bddAbove_of_bounded {a b M : ℝ} {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) {A : Set ℝ} (hA : A ⊆ Set.Icc a b) :
    BddAbove (f '' A) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_le.mp (hM x (hA hx))).2

lemma image_bddBelow_of_bounded {a b M : ℝ} {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) {A : Set ℝ} (hA : A ⊆ Set.Icc a b) :
    BddBelow (f '' A) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_le.mp (hM x (hA hx))).1

/-- `TINT-PRO-00013` (Parte 1a): Caracterización de la oscilación como supremo de `|f(x) - f(y)|`
y cotas `0 ≤ ω(f; A) ≤ 2M`. -/
theorem TINT_PRO_00013_setOsc_eq_sSup_abs_diff {a b M : ℝ} {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) {A : Set ℝ} (hA_ne : A.Nonempty)
    (hA_sub : A ⊆ Set.Icc a b) :
    TINT_DEF_00006_setOsc f A = sSup { r : ℝ | ∃ x ∈ A, ∃ y ∈ A, r = |f x - f y| } ∧
    0 ≤ TINT_DEF_00006_setOsc f A ∧
    TINT_DEF_00006_setOsc f A ≤ 2 * M := by
  have himg_ne : (f '' A).Nonempty := hA_ne.image f
  have hba : BddAbove (f '' A) := image_bddAbove_of_bounded hM hA_sub
  have hbb : BddBelow (f '' A) := image_bddBelow_of_bounded hM hA_sub
  set D : Set ℝ := { r : ℝ | ∃ x ∈ A, ∃ y ∈ A, r = |f x - f y| }
  have hD_ne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hA_ne
    exact ⟨0, x, hx, x, hx, by simp⟩
  have hD_ba : BddAbove D := by
    refine ⟨TINT_DEF_00006_setOsc f A, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hfx_le : f x ≤ sSup (f '' A) := le_csSup hba ⟨x, hx, rfl⟩
    have hfy_le : f y ≤ sSup (f '' A) := le_csSup hba ⟨y, hy, rfl⟩
    have hfx_ge : sInf (f '' A) ≤ f x := csInf_le hbb ⟨x, hx, rfl⟩
    have hfy_ge : sInf (f '' A) ≤ f y := csInf_le hbb ⟨y, hy, rfl⟩
    rw [TINT_DEF_00006_setOsc, abs_le]
    constructor <;> linarith
  have hle1 : sSup D ≤ TINT_DEF_00006_setOsc f A := by
    refine csSup_le hD_ne ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hfx_le : f x ≤ sSup (f '' A) := le_csSup hba ⟨x, hx, rfl⟩
    have hfy_le : f y ≤ sSup (f '' A) := le_csSup hba ⟨y, hy, rfl⟩
    have hfx_ge : sInf (f '' A) ≤ f x := csInf_le hbb ⟨x, hx, rfl⟩
    have hfy_ge : sInf (f '' A) ≤ f y := csInf_le hbb ⟨y, hy, rfl⟩
    rw [TINT_DEF_00006_setOsc, abs_le]
    constructor <;> linarith
  have hle2 : TINT_DEF_00006_setOsc f A ≤ sSup D := by
    by_contra hlt
    push Not at hlt
    let ε := (TINT_DEF_00006_setOsc f A - sSup D) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := exists_lt_of_lt_csSup himg_ne (by linarith : sSup (f '' A) - ε < sSup (f '' A))
    obtain ⟨_, ⟨y, hy, rfl⟩, hfy⟩ := exists_lt_of_csInf_lt himg_ne (by linarith : sInf (f '' A) < sInf (f '' A) + ε)
    have hmem : |f x - f y| ∈ D := ⟨x, hx, y, hy, rfl⟩
    have hleD : |f x - f y| ≤ sSup D := le_csSup hD_ba hmem
    have hdiff : f x - f y ≤ |f x - f y| := le_abs_self _
    have : TINT_DEF_00006_setOsc f A - 2 * ε < f x - f y := by
      rw [TINT_DEF_00006_setOsc]; linarith
    dsimp only [ε] at this
    linarith
  have heq : TINT_DEF_00006_setOsc f A = sSup D := le_antisymm hle2 hle1
  have h0 : 0 ≤ TINT_DEF_00006_setOsc f A := by
    obtain ⟨x, hx⟩ := hA_ne
    have h1 : sInf (f '' A) ≤ f x := csInf_le hbb ⟨x, hx, rfl⟩
    have h2 : f x ≤ sSup (f '' A) := le_csSup hba ⟨x, hx, rfl⟩
    rw [TINT_DEF_00006_setOsc]; linarith
  have h2M : TINT_DEF_00006_setOsc f A ≤ 2 * M := by
    have hs : sSup (f '' A) ≤ M := csSup_le himg_ne (by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hM x (hA_sub hx))).2)
    have hi : -M ≤ sInf (f '' A) := le_csInf himg_ne (by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hM x (hA_sub hx))).1)
    rw [TINT_DEF_00006_setOsc]; linarith
  exact ⟨heq, h0, h2M⟩

/-- `TINT-PRO-00013` (Parte 1b): Monotonía de la oscilación respecto de la inclusión `A ⊆ B`. -/
theorem TINT_PRO_00013_setOsc_mono {a b M : ℝ} {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) {A B : Set ℝ}
    (hA_ne : A.Nonempty) (hAB : A ⊆ B) (hB_sub : B ⊆ Set.Icc a b) :
    TINT_DEF_00006_setOsc f A ≤ TINT_DEF_00006_setOsc f B := by
  have hImgAB : f '' A ⊆ f '' B := Set.image_mono hAB
  have hSup : sSup (f '' A) ≤ sSup (f '' B) :=
    csSup_le_csSup (image_bddAbove_of_bounded hM hB_sub) (hA_ne.image f) hImgAB
  have hInf : sInf (f '' B) ≤ sInf (f '' A) :=
    csInf_le_csInf (image_bddBelow_of_bounded hM hB_sub) (hA_ne.image f) hImgAB
  rw [TINT_DEF_00006_setOsc, TINT_DEF_00006_setOsc]
  linarith

lemma pointOsc_nonneg {a b M : ℝ} {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) :
    0 ≤ TINT_DEF_00006_pointOsc a b f x₀ := by
  rw [TINT_DEF_00006_pointOsc]
  refine le_csInf ⟨TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Ioo (x₀ - 1) (x₀ + 1)), 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨δ, hδ, rfl⟩
  have hne : (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)).Nonempty :=
    ⟨x₀, hx₀, by linarith, by linarith⟩
  exact (TINT_PRO_00013_setOsc_eq_sSup_abs_diff hM hne Set.inter_subset_left).2.1

lemma pointOsc_le_setOsc {a b M : ℝ} {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) {x₀ δ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hδ : 0 < δ) :
    TINT_DEF_00006_pointOsc a b f x₀ ≤
      TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)) := by
  rw [TINT_DEF_00006_pointOsc]
  refine csInf_le ⟨0, ?_⟩ ⟨δ, hδ, rfl⟩
  rintro _ ⟨δ', hδ', rfl⟩
  have hne : (Set.Icc a b ∩ Set.Ioo (x₀ - δ') (x₀ + δ')).Nonempty :=
    ⟨x₀, hx₀, by linarith, by linarith⟩
  exact (TINT_PRO_00013_setOsc_eq_sSup_abs_diff hM hne Set.inter_subset_left).2.1

/-- `TINT-PRO-00013` (Parte 2): `f` es continua en `x₀` relativa a `[a, b]` si y sólo si
`ω(f; x₀) = 0`. -/
theorem TINT_PRO_00013_continuousWithinAt_iff_pointOsc_zero {a b M : ℝ} {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) :
    ContinuousWithinAt f (Set.Icc a b) x₀ ↔ TINT_DEF_00006_pointOsc a b f x₀ = 0 := by
  constructor
  · intro hcont
    apply le_antisymm _ (pointOsc_nonneg hM hx₀)
    by_contra hpos
    push Not at hpos
    set ε := TINT_DEF_00006_pointOsc a b f x₀
    have hε : 0 < ε := hpos
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hδspec⟩ := hcont (ε / 3) (by linarith)
    have hosc_le : TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)) ≤ 2 * (ε / 3) := by
      have hne : (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)).Nonempty :=
        ⟨x₀, hx₀, by linarith, by linarith⟩
      rw [(TINT_PRO_00013_setOsc_eq_sSup_abs_diff hM hne Set.inter_subset_left).1]
      refine csSup_le ⟨0, x₀, ⟨hx₀, by linarith, by linarith⟩, x₀, ⟨hx₀, by linarith, by linarith⟩, by simp⟩ ?_
      · rintro _ ⟨x, ⟨hxab, hx1, hx2⟩, y, ⟨hyab, hy1, hy2⟩, rfl⟩
        have hdx : dist x x₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        have hdy : dist y x₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        have hfx : |f x - f x₀| < ε / 3 := by simpa [Real.dist_eq] using hδspec hxab hdx
        have hfy : |f y - f x₀| < ε / 3 := by simpa [Real.dist_eq] using hδspec hyab hdy
        calc |f x - f y| = |(f x - f x₀) - (f y - f x₀)| := by ring_nf
          _ ≤ |f x - f x₀| + |f y - f x₀| := abs_sub _ _
          _ ≤ 2 * (ε / 3) := by linarith
    have hle := pointOsc_le_setOsc hM hx₀ hδ
    linarith
  · intro hzero
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hneS : { r : ℝ | ∃ δ > 0, r = TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)) }.Nonempty :=
      ⟨TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Ioo (x₀ - 1) (x₀ + 1)), 1, zero_lt_one, rfl⟩
    have hlt : TINT_DEF_00006_pointOsc a b f x₀ < ε := by linarith
    obtain ⟨r, ⟨δ, hδ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hneS hlt
    refine ⟨δ, hδ, ?_⟩
    intro x hxab hdx
    rw [Real.dist_eq] at hdx ⊢
    have hx_mem : x ∈ Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ) :=
      ⟨hxab, by linarith [(abs_lt.mp hdx).1], by linarith [(abs_lt.mp hdx).2]⟩
    have hx0_mem : x₀ ∈ Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ) :=
      ⟨hx₀, by linarith, by linarith⟩
    have hba := image_bddAbove_of_bounded hM (A := Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)) Set.inter_subset_left
    have hbb := image_bddBelow_of_bounded hM (A := Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ)) Set.inter_subset_left
    have hfx1 : sInf (f '' (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ))) ≤ f x := csInf_le hbb ⟨x, hx_mem, rfl⟩
    have hfx2 : f x ≤ sSup (f '' (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ))) := le_csSup hba ⟨x, hx_mem, rfl⟩
    have hf01 : sInf (f '' (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ))) ≤ f x₀ := csInf_le hbb ⟨x₀, hx0_mem, rfl⟩
    have hf02 : f x₀ ≤ sSup (f '' (Set.Icc a b ∩ Set.Ioo (x₀ - δ) (x₀ + δ))) := le_csSup hba ⟨x₀, hx0_mem, rfl⟩
    rw [TINT_DEF_00006_setOsc] at hr
    rw [abs_lt]
    constructor <;> linarith

/-- `TINT-PRO-00013` (Parte 3): Para todo `η > 0`, `D_η` es cerrado y compacto en `ℝ`. -/
theorem TINT_PRO_00013_oscGeSet_isClosed_isCompact {a b M η : ℝ} {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) (_hη : 0 < η) :
    IsClosed (TINT_DEF_00006_oscGeSet a b f η) ∧ IsCompact (TINT_DEF_00006_oscGeSet a b f η) := by
  have hclosed : IsClosed (TINT_DEF_00006_oscGeSet a b f η) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxab : x ∈ Set.Icc a b
    · have hlt : TINT_DEF_00006_pointOsc a b f x < η := by
        by_contra hge
        push Not at hge
        exact hx ⟨hxab, hge⟩
      have hneS : { r : ℝ | ∃ δ > 0, r = TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Ioo (x - δ) (x + δ)) }.Nonempty :=
        ⟨TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Ioo (x - 1) (x + 1)), 1, zero_lt_one, rfl⟩
      obtain ⟨r, ⟨δ, hδ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hneS hlt
      refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : x - δ < x) (by linarith : x < x + δ)) ?_
      intro y hy hyD
      have hyab : y ∈ Set.Icc a b := hyD.1
      set δ' := min (y - (x - δ)) ((x + δ) - y)
      have hδ' : 0 < δ' := lt_min (by linarith [hy.1]) (by linarith [hy.2])
      have hsub : Set.Icc a b ∩ Set.Ioo (y - δ') (y + δ') ⊆ Set.Icc a b ∩ Set.Ioo (x - δ) (x + δ) := by
        intro z hz
        refine ⟨hz.1, ?_, ?_⟩
        · have : δ' ≤ y - (x - δ) := min_le_left _ _
          linarith [hz.2.1]
        · have : δ' ≤ (x + δ) - y := min_le_right _ _
          linarith [hz.2.2]
      have hne' : (Set.Icc a b ∩ Set.Ioo (y - δ') (y + δ')).Nonempty :=
        ⟨y, hyab, by linarith, by linarith⟩
      have hmono := TINT_PRO_00013_setOsc_mono hM hne' hsub Set.inter_subset_left
      have hle := pointOsc_le_setOsc hM hyab hδ'
      linarith [hyD.2]
    · have hopen : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
      refine Filter.mem_of_superset (hopen.mem_nhds hxab) ?_
      intro y hy hyD
      exact hy hyD.1
  refine ⟨hclosed, ?_⟩
  exact isCompact_Icc.of_isClosed_subset hclosed (fun x hx => hx.1)

/-- `TINT-PRO-00013` (Parte 4): Descomposición numerable `D_f = ⋃_{k=0}^∞ D_{1/(k+1)}`. -/
theorem TINT_PRO_00013_discontSet_eq_iUnion {a b M : ℝ} {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    TINT_DEF_00006_discontSet a b f =
      ⋃ k : ℕ, TINT_DEF_00006_oscGeSet a b f (1 / ((k : ℝ) + 1)) := by
  ext x
  simp only [TINT_DEF_00006_discontSet, TINT_DEF_00006_oscGeSet, Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hxab, hnc⟩
    have hne0 : TINT_DEF_00006_pointOsc a b f x ≠ 0 := by
      intro h0
      exact hnc ((TINT_PRO_00013_continuousWithinAt_iff_pointOsc_zero hM hxab).mpr h0)
    have hpos : 0 < TINT_DEF_00006_pointOsc a b f x :=
      lt_of_le_of_ne (pointOsc_nonneg hM hxab) (Ne.symm hne0)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact ⟨k, hxab, le_of_lt hk⟩
  · rintro ⟨k, hxab, hge⟩
    refine ⟨hxab, ?_⟩
    intro hcont
    have h0 := (TINT_PRO_00013_continuousWithinAt_iff_pointOsc_zero hM hxab).mp hcont
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

/-! ### `TINT-DEF-00007` (§3.2.3): Contenido nulo de Jordan y medida nula elemental -/

/-- Un conjunto `E ⊆ ℝ` tiene contenido nulo de Jordan si para todo `ε > 0` admite un cubrimiento
finito no vacío de intervalos abiertos cuya suma de longitudes es menor que `ε`. -/
def TINT_DEF_00007_HasContentZero (E : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ (m : ℕ) (a b : Fin m → ℝ),
    1 ≤ m ∧ (∀ j, a j < b j) ∧ E ⊆ (⋃ j, Set.Ioo (a j) (b j)) ∧ (∑ j, (b j - a j)) < ε

/-- Un conjunto `E ⊆ ℝ` tiene medida nula elemental de Lebesgue–Borel si para todo `ε > 0` admite
un cubrimiento numerable de intervalos abiertos cuya serie de longitudes converge y suma `< ε`. -/
def TINT_DEF_00007_HasElementalMeasureZero (E : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ (a b : ℕ → ℝ),
    (∀ j, a j < b j) ∧ E ⊆ (⋃ j, Set.Ioo (a j) (b j)) ∧
    Summable (fun j => b j - a j) ∧ (∑' j, (b j - a j)) < ε

/-! ### `TINT-PRO-00014` (§3.2.4): Propiedades elementales del contenido nulo y la medida nula -/

private lemma hasSum_half_pow : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hval : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [hval] at h
  exact h

private lemma hasSum_scaled_half_pow (c : ℝ) :
    HasSum (fun k : ℕ => c * (1 / 2 : ℝ) ^ k) (2 * c) := by
  simpa [mul_comm] using hasSum_half_pow.mul_left c

/-- `TINT-PRO-00014` (Parte 1): Monotonía respecto de subconjuntos. -/
theorem TINT_PRO_00014_subset_mono {E F : Set ℝ} (hEF : E ⊆ F) :
    (TINT_DEF_00007_HasContentZero F → TINT_DEF_00007_HasContentZero E) ∧
    (TINT_DEF_00007_HasElementalMeasureZero F → TINT_DEF_00007_HasElementalMeasureZero E) := by
  constructor
  · intro hF ε hε
    obtain ⟨m, a, b, hm, hab, hcov, hsum⟩ := hF ε hε
    exact ⟨m, a, b, hm, hab, hEF.trans hcov, hsum⟩
  · intro hF ε hε
    obtain ⟨a, b, hab, hcov, hsumm, hsum⟩ := hF ε hε
    exact ⟨a, b, hab, hEF.trans hcov, hsumm, hsum⟩

/-- `TINT-PRO-00014` (Parte 2a): Todo conjunto finito tiene contenido nulo. -/
theorem TINT_PRO_00014_finite_contentZero {E : Set ℝ} (hE : E.Finite) :
    TINT_DEF_00007_HasContentZero E := by
  intro ε hε
  by_cases hne : E.Nonempty
  · let S : Finset ℝ := hE.toFinset
    have hScard : 1 ≤ S.card := Finset.one_le_card.mpr (by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hE.mem_toFinset.mpr hx⟩)
    let e := S.equivFin.symm
    let δ : ℝ := ε / (4 * (S.card : ℝ))
    have hδ : 0 < δ := by
      have : (0 : ℝ) < S.card := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hScard)
      positivity
    refine ⟨S.card, fun j => (e j : ℝ) - δ, fun j => (e j : ℝ) + δ, hScard, ?_, ?_, ?_⟩
    · intro j; linarith
    · intro x hx
      have hxS : x ∈ S := hE.mem_toFinset.mpr hx
      refine Set.mem_iUnion.mpr ⟨S.equivFin ⟨x, hxS⟩, ?_⟩
      have he : (e (S.equivFin ⟨x, hxS⟩) : ℝ) = x := by
        simp [e]
      dsimp only
      rw [he]
      exact ⟨by linarith, by linarith⟩
    · have hsum : ∑ j : Fin S.card, (((e j : ℝ) + δ) - ((e j : ℝ) - δ)) =
          (S.card : ℝ) * (2 * δ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum]
      have hcard_ne : (S.card : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hScard))
      dsimp only [δ]
      field_simp
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, fun _ => 0, fun _ => ε / 2, le_rfl, fun _ => by linarith, ?_, ?_⟩
    · rw [hne]; exact Set.empty_subset _
    · simp; linarith

/-- `TINT-PRO-00014` (Parte 2b): Todo conjunto de contenido nulo tiene medida nula elemental. -/
theorem TINT_PRO_00014_contentZero_imp_measureZero {E : Set ℝ}
    (hE : TINT_DEF_00007_HasContentZero E) :
    TINT_DEF_00007_HasElementalMeasureZero E := by
  intro ε hε
  obtain ⟨m, a, b, _hm, hab, hcov, hsum⟩ := hE (ε / 2) (by linarith)
  let A : ℕ → ℝ := fun j => if h : j < m then a ⟨j, h⟩ else 0
  let B : ℕ → ℝ := fun j => if h : j < m then b ⟨j, h⟩ else (ε / 4) * (1 / 2 : ℝ) ^ (j - m)
  have hAB : ∀ j, A j < B j := by
    intro j
    by_cases h : j < m
    · simp only [A, B, dif_pos h]; exact hab ⟨j, h⟩
    · simp only [A, B, dif_neg h]; positivity
  have hcov' : E ⊆ ⋃ j : ℕ, Set.Ioo (A j) (B j) := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hx)
    refine Set.mem_iUnion.mpr ⟨j.val, ?_⟩
    simpa [A, B, dif_pos j.isLt] using hj
  have htail_hasSum : HasSum (fun k : ℕ => B (k + m) - A (k + m)) (ε / 2) := by
    have hfun : (fun k : ℕ => B (k + m) - A (k + m)) = fun k => (ε / 4) * (1 / 2 : ℝ) ^ k := by
      funext k
      have hnot : ¬ (k + m < m) := by omega
      simp [A, B, dif_neg hnot]
    rw [hfun]
    have h2 := hasSum_scaled_half_pow (ε / 4)
    have hval : 2 * (ε / 4) = ε / 2 := by ring
    simpa [hval] using h2
  have hsumm : Summable (fun j => B j - A j) :=
    (summable_nat_add_iff m).mp htail_hasSum.summable
  have hsplit : ∑' j, (B j - A j) =
      (∑ j ∈ Finset.range m, (B j - A j)) + ∑' k, (B (k + m) - A (k + m)) :=
    (hsumm.sum_add_tsum_nat_add m).symm
  have hhead : ∑ j ∈ Finset.range m, (B j - A j) = ∑ j : Fin m, (b j - a j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp [A, B, dif_pos j.isLt]
  refine ⟨A, B, hAB, hcov', hsumm, ?_⟩
  rw [hsplit, hhead, htail_hasSum.tsum_eq]
  linarith

/-- `TINT-PRO-00014` (Parte 2c): Todo conjunto numerable (en particular `ℚ`) tiene medida nula
elemental. -/
theorem TINT_PRO_00014_countable_measureZero {E : Set ℝ} (hE : E.Countable) :
    TINT_DEF_00007_HasElementalMeasureZero E := by
  intro ε hε
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.mp hE
  let A : ℕ → ℝ := fun j => e j - (ε / 8) * (1 / 2 : ℝ) ^ j
  let B : ℕ → ℝ := fun j => e j + (ε / 8) * (1 / 2 : ℝ) ^ j
  have hlen : (fun j : ℕ => B j - A j) = fun j => (ε / 4) * (1 / 2 : ℝ) ^ j := by
    funext j; dsimp only [A, B]; ring
  have hhas : HasSum (fun j => B j - A j) (ε / 2) := by
    rw [hlen]
    have h2 := hasSum_scaled_half_pow (ε / 4)
    have hval : 2 * (ε / 4) = ε / 2 := by ring
    simpa [hval] using h2
  refine ⟨A, B, ?_, ?_, hhas.summable, ?_⟩
  · intro j
    have : 0 < (ε / 8) * (1 / 2 : ℝ) ^ j := by positivity
    dsimp only [A, B]; linarith
  · intro x hx
    obtain ⟨j, rfl⟩ := he hx
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have : 0 < (ε / 8) * (1 / 2 : ℝ) ^ j := by positivity
    exact ⟨by dsimp only [A]; linarith, by dsimp only [B]; linarith⟩
  · rw [hhas.tsum_eq]; linarith

theorem TINT_PRO_00014_rat_measureZero :
    TINT_DEF_00007_HasElementalMeasureZero (Set.range ((↑) : ℚ → ℝ)) :=
  TINT_PRO_00014_countable_measureZero (Set.countable_range _)

/-- `TINT-PRO-00014` (Parte 3): La unión finita de conjuntos de contenido nulo tiene contenido
nulo. -/
theorem TINT_PRO_00014_union_contentZero {E₁ E₂ : Set ℝ}
    (h₁ : TINT_DEF_00007_HasContentZero E₁) (h₂ : TINT_DEF_00007_HasContentZero E₂) :
    TINT_DEF_00007_HasContentZero (E₁ ∪ E₂) := by
  intro ε hε
  obtain ⟨m₁, a₁, b₁, hm₁, hab₁, hcov₁, hsum₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨m₂, a₂, b₂, _hm₂, hab₂, hcov₂, hsum₂⟩ := h₂ (ε / 2) (by linarith)
  let a : Fin (m₁ + m₂) → ℝ := Fin.append a₁ a₂
  let b : Fin (m₁ + m₂) → ℝ := Fin.append b₁ b₂
  refine ⟨m₁ + m₂, a, b, by omega, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [a, b] using hab₁ i
    · simpa [a, b] using hab₂ i
  · intro x hx
    rcases hx with hx₁ | hx₂
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov₁ hx₁)
      exact Set.mem_iUnion.mpr ⟨Fin.castAdd m₂ i, by simpa [a, b] using hi⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov₂ hx₂)
      exact Set.mem_iUnion.mpr ⟨Fin.natAdd m₁ i, by simpa [a, b] using hi⟩
  · rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin m₁, (b (Fin.castAdd m₂ i) - a (Fin.castAdd m₂ i)) = ∑ i, (b₁ i - a₁ i) := by
      refine Finset.sum_congr rfl fun i _ => by simp [a, b]
    have h2 : ∑ i : Fin m₂, (b (Fin.natAdd m₁ i) - a (Fin.natAdd m₁ i)) = ∑ i, (b₂ i - a₂ i) := by
      refine Finset.sum_congr rfl fun i _ => by simp [a, b]
    rw [h1, h2]
    linarith

theorem TINT_PRO_00014_finset_biUnion_contentZero {ι : Type*} (S : Finset ι) (E : ι → Set ℝ)
    (hE : ∀ i ∈ S, TINT_DEF_00007_HasContentZero (E i)) :
    TINT_DEF_00007_HasContentZero (⋃ i ∈ S, E i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using TINT_PRO_00014_finite_contentZero Set.finite_empty
  | @insert k s hks ih =>
    have hEq : (⋃ i ∈ insert k s, E i) = E k ∪ (⋃ i ∈ s, E i) := by
      ext x; simp
    rw [hEq]
    exact TINT_PRO_00014_union_contentZero
      (hE k (Finset.mem_insert_self k s))
      (ih (fun i hi => hE i (Finset.mem_insert_of_mem hi)))

/-- `TINT-PRO-00014` (Parte 4): Para todo compacto `K ⊆ ℝ`, medida nula elemental equivale a
contenido nulo. -/
theorem TINT_PRO_00014_compact_measureZero_iff_contentZero {K : Set ℝ} (hK : IsCompact K) :
    TINT_DEF_00007_HasElementalMeasureZero K ↔ TINT_DEF_00007_HasContentZero K := by
  constructor
  · intro hKm ε hε
    obtain ⟨a, b, hab, hcov, hsumm, hsum⟩ := hKm ε hε
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun j => Set.Ioo (a j) (b j)) (fun _ => isOpen_Ioo) hcov
    by_cases hte : t.Nonempty
    · have hcard : 1 ≤ t.card := Finset.one_le_card.mpr hte
      let e := t.equivFin.symm
      refine ⟨t.card, fun j => a (e j), fun j => b (e j), hcard, fun j => hab (e j), ?_, ?_⟩
      · intro x hx
        obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (ht hx)
        refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨k, hk⟩, ?_⟩
        simpa [e] using hxk
      · have hsum_eq : ∑ j : Fin t.card, (b (e j) - a (e j)) = ∑ k ∈ t, (b k - a k) := by
          rw [← Finset.sum_attach (s := t)]
          exact Fintype.sum_equiv e (fun j => b (e j) - a (e j)) (fun k => b k.1 - a k.1) (fun _ => rfl)
        rw [hsum_eq]
        have hle : ∑ k ∈ t, (b k - a k) ≤ ∑' k, (b k - a k) :=
          hsumm.sum_le_tsum t (fun k _ => le_of_lt (sub_pos.mpr (hab k)))
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hte
      have hKempty : K = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have := ht hx
        simp [hte] at this
      rw [hKempty]
      exact TINT_PRO_00014_finite_contentZero Set.finite_empty ε hε
  · exact TINT_PRO_00014_contentZero_imp_measureZero

/-- `TINT-PRO-00014` (Parte 5a): Todo cubrimiento finito por intervalos abiertos de `[u, v]`
(`u < v`) tiene suma de longitudes estrictamente mayor que `v - u`. -/
theorem TINT_PRO_00014_interval_cover_length_gt :
    ∀ (m : ℕ) {u v : ℝ}, u < v → ∀ (a b : Fin m → ℝ),
      1 ≤ m → (∀ j, a j < b j) →
      Set.Icc u v ⊆ (⋃ j, Set.Ioo (a j) (b j)) →
      v - u < ∑ j, (b j - a j) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ hm; omega
  | succ m ih =>
    intro u v huv a b _ hab hcov
    have hu_mem : u ∈ Set.Icc u v := ⟨le_rfl, le_of_lt huv⟩
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hcov hu_mem)
    by_cases hvb : v ≤ b j₀
    · have h1 : v - u < b j₀ - a j₀ := by linarith [hj₀.1, hvb]
      have h2 : b j₀ - a j₀ ≤ ∑ j, (b j - a j) :=
        Finset.single_le_sum (f := fun j => b j - a j)
          (fun j _ => le_of_lt (sub_pos.mpr (hab j))) (Finset.mem_univ j₀)
      linarith
    · push Not at hvb
      have hbv : b j₀ < v := hvb
      have hcov' : Set.Icc (b j₀) v ⊆ ⋃ k : Fin m, Set.Ioo (a (j₀.succAbove k)) (b (j₀.succAbove k)) := by
        intro x hx
        have hxuv : x ∈ Set.Icc u v := ⟨by linarith [hj₀.2, hx.1], hx.2⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hxuv)
        have hjne : j ≠ j₀ := by
          intro heq
          subst heq
          linarith [hj.2, hx.1]
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjne
        exact Set.mem_iUnion.mpr ⟨k, hj⟩
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have hmz : m = 0 := by omega
        subst hmz
        have := hcov' (Set.left_mem_Icc.mpr (le_of_lt hbv))
        simp at this
      have hih := ih hbv (fun k => a (j₀.succAbove k)) (fun k => b (j₀.succAbove k))
        hm1 (fun k => hab (j₀.succAbove k)) hcov'
      rw [Fin.sum_univ_succAbove (f := fun j => b j - a j) j₀]
      linarith [hj₀.1]

/-- `TINT-PRO-00014` (Parte 5b): Ningún intervalo cerrado no degenerado `[u, v]` tiene contenido
nulo ni medida nula elemental. -/
theorem TINT_PRO_00014_interval_not_measureZero {u v : ℝ} (huv : u < v) :
    ¬ TINT_DEF_00007_HasContentZero (Set.Icc u v) ∧
    ¬ TINT_DEF_00007_HasElementalMeasureZero (Set.Icc u v) := by
  have hnc : ¬ TINT_DEF_00007_HasContentZero (Set.Icc u v) := by
    intro hc
    obtain ⟨m, a, b, hm, hab, hcov, hsum⟩ := hc (v - u) (sub_pos.mpr huv)
    have hgt := TINT_PRO_00014_interval_cover_length_gt m huv a b hm hab hcov
    linarith
  refine ⟨hnc, ?_⟩
  intro hm
  exact hnc ((TINT_PRO_00014_compact_measureZero_iff_contentZero isCompact_Icc).mp hm)

/-! ### `TINT-CEX-00007` (§3.2.5): `ℚ ∩ [0, 1]` tiene medida nula elemental pero no contenido nulo -/

/-- `TINT-CEX-00007`: Todo cubrimiento finito abierto de `[0, 1] ∩ ℚ` tiene suma de longitudes
al menos `1`; en consecuencia `[0, 1] ∩ ℚ` tiene medida nula elemental pero carece de contenido
nulo. -/
theorem TINT_CEX_00007_rat_unit_cover_length_ge {m : ℕ} (hm : 1 ≤ m) {a b : Fin m → ℝ}
    (hab : ∀ j, a j < b j)
    (hcov : Set.Icc (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ) ⊆ ⋃ j, Set.Ioo (a j) (b j)) :
    1 ≤ ∑ j, (b j - a j) := by
  by_contra hlt
  push Not at hlt
  let δ := (1 - ∑ j, (b j - a j)) / (4 * (m : ℝ))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hcov_Icc : Set.Icc (0 : ℝ) 1 ⊆ ⋃ j, Set.Ioo (a j - δ) (b j + δ) := by
    intro x hx
    have hlt_lr : max 0 (x - δ) < min 1 (x + δ) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by norm_num, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_lr
    have hq_mem : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ) := by
      refine ⟨⟨?_, ?_⟩, q, rfl⟩
      · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1)
      · exact le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hq_mem)
    refine Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩
    · have : (q : ℝ) < x + δ := lt_of_lt_of_le hq2 (min_le_right _ _)
      linarith [hj.1]
    · have : x - δ < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
      linarith [hj.2]
  have hgt := TINT_PRO_00014_interval_cover_length_gt m (by norm_num : (0 : ℝ) < 1)
    (fun j => a j - δ) (fun j => b j + δ) hm (fun j => by linarith [hab j]) hcov_Icc
  have hsum_exp : ∑ j : Fin m, ((b j + δ) - (a j - δ)) = (∑ j, (b j - a j)) + 2 * (m : ℝ) * δ := by
    have : ∀ j : Fin m, (b j + δ) - (a j - δ) = (b j - a j) + 2 * δ := fun j => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hsum_exp] at hgt
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have h2mδ : 2 * (m : ℝ) * δ = (1 - ∑ j, (b j - a j)) / 2 := by
    dsimp only [δ]; field_simp; ring
  linarith

theorem TINT_CEX_00007_rat_unit_measureZero_not_contentZero :
    TINT_DEF_00007_HasElementalMeasureZero (Set.Icc (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)) ∧
    ¬ TINT_DEF_00007_HasContentZero (Set.Icc (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)) := by
  constructor
  · exact (TINT_PRO_00014_subset_mono Set.inter_subset_right).2 TINT_PRO_00014_rat_measureZero
  · intro hc
    obtain ⟨m, a, b, hm, hab, hcov, hsum⟩ := hc 1 zero_lt_one
    have hge := TINT_CEX_00007_rat_unit_cover_length_ge hm hab hcov
    linarith

/-! ### `TINT-LEM-00005` (§3.2.6): Unión numerable de conjuntos de medida nula (`AC_omega`) -/

/-- `TINT-LEM-00005` (`choice-use: AC_omega`): La unión numerable de conjuntos de medida nula
elemental tiene medida nula elemental. -/
theorem TINT_LEM_00005_countable_iUnion_measureZero {E : ℕ → Set ℝ}
    (hE : ∀ k : ℕ, TINT_DEF_00007_HasElementalMeasureZero (E k)) :
    TINT_DEF_00007_HasElementalMeasureZero (⋃ k : ℕ, E k) := by
  intro ε hε
  -- Elección numerable (`AC_omega`): para cada `k`, un cubrimiento de `E k` con suma `< (ε/4) * (1/2)^k`.
  have hchoose : ∀ k : ℕ, ∃ (a b : ℕ → ℝ),
      (∀ j, a j < b j) ∧ E k ⊆ (⋃ j, Set.Ioo (a j) (b j)) ∧
      Summable (fun j => b j - a j) ∧ (∑' j, (b j - a j)) < (ε / 4) * (1 / 2 : ℝ) ^ k :=
    fun k => hE k ((ε / 4) * (1 / 2 : ℝ) ^ k) (by positivity)
  choose a b hab hcov hsumm htsum using hchoose
  let A : ℕ → ℝ := fun n => a (Nat.unpair n).1 (Nat.unpair n).2
  let B : ℕ → ℝ := fun n => b (Nat.unpair n).1 (Nat.unpair n).2
  have hAB : ∀ n, A n < B n := fun n => hab (Nat.unpair n).1 (Nat.unpair n).2
  have hcov' : (⋃ k : ℕ, E k) ⊆ ⋃ n : ℕ, Set.Ioo (A n) (B n) := by
    intro x hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hcov k hxk)
    refine Set.mem_iUnion.mpr ⟨Nat.pair k j, ?_⟩
    simpa [A, B, Nat.unpair_pair] using hxj
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, (B n - A n) ≤ ε / 2 := by
    intro N
    set s := Finset.range N
    let K := (s.image (fun n => (Nat.unpair n).1)).sup id
    let J := (s.image (fun n => (Nat.unpair n).2)).sup id
    let R := Finset.range (K + 1) ×ˢ Finset.range (J + 1)
    have hmaps : ∀ n ∈ s, Nat.unpair n ∈ R := by
      intro n hn
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · have hle : (Nat.unpair n).1 ≤ K :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun m => (Nat.unpair m).1) hn)
        omega
      · have hle : (Nat.unpair n).2 ≤ J :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun m => (Nat.unpair m).2) hn)
        omega
    have hinj : Set.InjOn Nat.unpair (s : Set ℕ) := by
      intro x _ y _ hxy
      have := congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) hxy
      simpa [Nat.pair_unpair] using this
    have hstep1 : ∑ n ∈ s, (B n - A n) = ∑ p ∈ s.image Nat.unpair, (b p.1 p.2 - a p.1 p.2) := by
      rw [Finset.sum_image hinj]
    have hstep2 : ∑ p ∈ s.image Nat.unpair, (b p.1 p.2 - a p.1 p.2) ≤
        ∑ p ∈ R, (b p.1 p.2 - a p.1 p.2) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
        exact hmaps n hn
      · intro p _ _
        exact le_of_lt (sub_pos.mpr (hab p.1 p.2))
    have hstep3 : ∑ p ∈ R, (b p.1 p.2 - a p.1 p.2) =
        ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), (b k j - a k j) :=
      Finset.sum_product _ _ _
    have hstep4 : ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), (b k j - a k j) ≤
        ∑ k ∈ Finset.range (K + 1), (ε / 4) * (1 / 2 : ℝ) ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hle_t : ∑ j ∈ Finset.range (J + 1), (b k j - a k j) ≤ ∑' j, (b k j - a k j) :=
        (hsumm k).sum_le_tsum (Finset.range (J + 1)) (fun j _ => le_of_lt (sub_pos.mpr (hab k j)))
      exact le_trans hle_t (le_of_lt (htsum k))
    have hstep5 : ∑ k ∈ Finset.range (K + 1), (ε / 4) * (1 / 2 : ℝ) ^ k ≤ ε / 2 := by
      have hhas := hasSum_scaled_half_pow (ε / 4)
      have hval : 2 * (ε / 4) = ε / 2 := by ring
      have hle := hhas.summable.sum_le_tsum (Finset.range (K + 1)) (fun k _ => by positivity)
      rw [hhas.tsum_eq, hval] at hle
      exact hle
    linarith
  have hsumm' : Summable (fun n => B n - A n) :=
    summable_of_sum_range_le (fun n => le_of_lt (sub_pos.mpr (hAB n))) hbound
  have htsum' : ∑' n, (B n - A n) ≤ ε / 2 :=
    le_of_tendsto hsumm'.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hbound)
  exact ⟨A, B, hAB, hcov', hsumm', by linarith⟩

end TratadoIntegracion.Chapter3
