import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter3.MultipleRiemann
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter7.ExtensionCompletion
import TratadoIntegracion.Chapter15.DaniellElementary
import TratadoIntegracion.Chapter15.DaniellExtension

/-!
# Capítulo 15, Secciones 15.5–15.6 — Condición de Stone, representación de Daniell–Stone y Carathéodory

Certificación en nivel `lean-structural` sobre `ℝ` de los siete resultados de §§15.5–15.6 de
`TINT-C15 v1.0.0` (100 % libre de `AC` pleno y `DC`):

- `TINT-DEF-00059` (`none`, §15.5.1): Condición de Stone, mediana `extMid`, funciones y
  conjuntos `I`-medibles (`ℳ_I`), conjuntos `I`-integrables y medida candidata `μ_I`.
- `TINT-LEM-00022` (`AC_omega`, §15.5.2): Herencia de la condición de Stone a `ℰ_↑`, `ℰ_↓`,
  `ℒ¹(I)`, integrabilidad de superniveles `{f > t}` con desigualdad de Markov funcional y
  estabilidad de las funciones `I`-medibles.
- `TINT-THM-00082` (`AC_omega`, §15.5.3): Teorema de representación de Daniell–Stone (1948–1949):
  `ℳ_I` es `σ`-álgebra, `μ_I` es medida completa cuyos nulos coinciden con los conjuntos
  `I`-nulos, `I`-medibilidad equivale a `ℳ_I`-medibilidad y `ℒ¹(I) = ℒ¹(μ_I)` con `Î = ∫ · dμ_I`.
- `TINT-THM-00083` (`AC_omega`, §15.5.4): Inclusión `σ(ℰ) ⊆ ℳ_I` y unicidad de la medida
  representante sobre `σ(ℰ)` bajo `σ`-finitud mediante el teorema `π`-`λ` (`TINT-COR-00010`).
- `TINT-CEX-00038` (`none`, §15.5.5): Necesidad estricta de la condición de Stone sobre `Fin 2`.
- `TINT-THM-00084` (`AC_omega`, §15.6.1): Reconstrucción exacta de la medida y la integral de
  Lebesgue en `ℝⁿ` a partir de `(C_c(ℝⁿ), I_Riem)`.
- `TINT-PRO-00069` (`AC_omega`, §15.6.2): Medida exterior variacional `μ_I^*(A) := Ī(1_A)` y
  coincidencia exacta con la `σ`-álgebra y medida de Carathéodory.

Construcción enteramente propia sobre nuestra infraestructura `Chapter1..Chapter15`, sin atajos
externos (`DQA-14`, `DQA-18`).
-/

namespace TratadoIntegracion.Chapter15.DaniellStoneRepresentation

open Function
open Filter
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter3.MultipleRiemann
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter7.ExtensionCompletion
open TratadoIntegracion.Chapter15.DaniellElementary
open TratadoIntegracion.Chapter15.DaniellExtension

/-! ### Auxiliares locales en `ExtReal`, `NNExtReal` y `ℒ¹(I)` -/

private lemma extReal_min_finite (r c : ℝ) :
    min (TINT_DEF_00015_ExtReal.finite r) (.finite c) = .finite (min r c) := by
  by_cases h : r ≤ c
  · rw [min_eq_left h, min_eq_left (show TINT_DEF_00015_ExtReal.finite r ≤ .finite c from h)]
  · have h' : c ≤ r := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (show TINT_DEF_00015_ExtReal.finite c ≤ .finite r from h')]

private lemma extReal_min_posInf (c : ℝ) :
    min TINT_DEF_00015_ExtReal.posInf (.finite c) = .finite c :=
  min_eq_right (TINT_DEF_00015_ExtReal.le_posInf _)

private lemma extReal_min_negInf (c : ℝ) :
    min TINT_DEF_00015_ExtReal.negInf (.finite c) = .negInf :=
  min_eq_left (TINT_DEF_00015_ExtReal.negInf_le _)

private lemma extReal_max_finite (r c : ℝ) :
    max (TINT_DEF_00015_ExtReal.finite r) (.finite c) = .finite (max r c) := by
  by_cases h : c ≤ r
  · rw [max_eq_left h, max_eq_left (show TINT_DEF_00015_ExtReal.finite c ≤ .finite r from h)]
  · have h' : r ≤ c := le_of_not_ge h
    rw [max_eq_right h', max_eq_right (show TINT_DEF_00015_ExtReal.finite r ≤ .finite c from h')]

private lemma extSmul_mono_of_pos {α : ℝ} (hα : 0 < α) {a b : TINT_DEF_00015_ExtReal}
    (hab : a ≤ b) : extSmul α a ≤ extSmul α b := by
  cases a with
  | negInf => rw [extSmul_negInf hα]; exact TINT_DEF_00015_ExtReal.negInf_le _
  | posInf =>
    cases b with
    | posInf => exact le_rfl
    | finite _ => exact False.elim hab
    | negInf => exact False.elim hab
  | finite r =>
    cases b with
    | negInf => exact False.elim hab
    | posInf => rw [extSmul_posInf hα]; exact TINT_DEF_00015_ExtReal.le_posInf _
    | finite s =>
      rw [extSmul_finite, extSmul_finite]
      show α * r ≤ α * s
      exact mul_le_mul_of_nonneg_left hab (le_of_lt hα)

private lemma extSmul_min_of_pos {α : ℝ} (hα : 0 < α) (x y : TINT_DEF_00015_ExtReal) :
    extSmul α (min x y) = min (extSmul α x) (extSmul α y) := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, min_eq_left (extSmul_mono_of_pos hα hxy)]
  · rw [min_eq_right hyx, min_eq_right (extSmul_mono_of_pos hα hyx)]

private lemma extSmul_max_of_pos {α : ℝ} (hα : 0 < α) (x y : TINT_DEF_00015_ExtReal) :
    extSmul α (max x y) = max (extSmul α x) (extSmul α y) := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right (extSmul_mono_of_pos hα hxy)]
  · rw [max_eq_left hyx, max_eq_left (extSmul_mono_of_pos hα hyx)]

private lemma extSmul_neg (α : ℝ) (x : TINT_DEF_00015_ExtReal) :
    extSmul α (-x) = -(extSmul α x) := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · cases x with
    | negInf =>
      change extSmul α .posInf = -(extSmul α .negInf)
      rw [extSmul_posInf_of_neg hneg, extSmul_negInf_of_neg hneg]; rfl
    | posInf =>
      change extSmul α .negInf = -(extSmul α .posInf)
      rw [extSmul_negInf_of_neg hneg, extSmul_posInf_of_neg hneg]; rfl
    | finite r =>
      change extSmul α (.finite (-r)) = -(extSmul α (.finite r))
      rw [extSmul_finite, extSmul_finite]
      show TINT_DEF_00015_ExtReal.finite (α * (-r)) = .finite (-(α * r)); ring_nf
  · rw [extSmul_zero, extSmul_zero]
    show TINT_DEF_00015_ExtReal.finite 0 = .finite (-0); simp
  · cases x with
    | negInf =>
      change extSmul α .posInf = -(extSmul α .negInf)
      rw [extSmul_posInf hpos, extSmul_negInf hpos]; rfl
    | posInf =>
      change extSmul α .negInf = -(extSmul α .posInf)
      rw [extSmul_negInf hpos, extSmul_posInf hpos]; rfl
    | finite r =>
      change extSmul α (.finite (-r)) = -(extSmul α (.finite r))
      rw [extSmul_finite, extSmul_finite]
      show TINT_DEF_00015_ExtReal.finite (α * (-r)) = .finite (-(α * r)); ring_nf

private lemma extSmul_mul (α β : ℝ) (x : TINT_DEF_00015_ExtReal) :
    extSmul α (extSmul β x) = extSmul (α * β) x := by
  rcases lt_trichotomy α 0 with hαn | rfl | hαp <;>
  rcases lt_trichotomy β 0 with hβn | rfl | hβp
  · cases x with
    | negInf =>
      rw [extSmul_negInf_of_neg hβn, extSmul_posInf_of_neg hαn,
        extSmul_negInf (mul_pos_of_neg_of_neg hαn hβn)]
    | posInf =>
      rw [extSmul_posInf_of_neg hβn, extSmul_negInf_of_neg hαn,
        extSmul_posInf (mul_pos_of_neg_of_neg hαn hβn)]
    | finite r =>
      rw [extSmul_finite, extSmul_finite, extSmul_finite, mul_assoc]
  · simp [extSmul_zero, extSmul_finite]
  · cases x with
    | negInf =>
      rw [extSmul_negInf hβp, extSmul_negInf_of_neg hαn,
        extSmul_negInf_of_neg (mul_neg_of_neg_of_pos hαn hβp)]
    | posInf =>
      rw [extSmul_posInf hβp, extSmul_posInf_of_neg hαn,
        extSmul_posInf_of_neg (mul_neg_of_neg_of_pos hαn hβp)]
    | finite r =>
      rw [extSmul_finite, extSmul_finite, extSmul_finite, mul_assoc]
  · simp [extSmul_zero]
  · simp [extSmul_zero, extSmul_finite]
  · simp [extSmul_zero]
  · cases x with
    | negInf =>
      rw [extSmul_negInf_of_neg hβn, extSmul_posInf hαp,
        extSmul_negInf_of_neg (mul_neg_of_pos_of_neg hαp hβn)]
    | posInf =>
      rw [extSmul_posInf_of_neg hβn, extSmul_negInf hαp,
        extSmul_posInf_of_neg (mul_neg_of_pos_of_neg hαp hβn)]
    | finite r =>
      rw [extSmul_finite, extSmul_finite, extSmul_finite, mul_assoc]
  · simp [extSmul_zero, extSmul_finite]
  · cases x with
    | negInf =>
      rw [extSmul_negInf hβp, extSmul_negInf hαp,
        extSmul_negInf (mul_pos hαp hβp)]
    | posInf =>
      rw [extSmul_posInf hβp, extSmul_posInf hαp,
        extSmul_posInf (mul_pos hαp hβp)]
    | finite r =>
      rw [extSmul_finite, extSmul_finite, extSmul_finite, mul_assoc]

private lemma upCone_ne_negInf {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {u : X → TINT_DEF_00015_ExtReal} (hu : u ∈ TINT_DEF_00057_UpCone D) :
    (∀ x, u x ≠ .negInf) ∧ TINT_DEF_00057_upIntegral D u ≠ .negInf := by
  rcases hu with ⟨f, hfE, hfinc, hfu⟩
  have hup := TINT_PRO_00067_upCone_props D
  refine ⟨fun x hneg => ?_, fun hneg => ?_⟩
  · have hle := le_extSup' (A := Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x)) ⟨0, rfl⟩
    rw [← hfu x, hneg] at hle; exact hle
  · have hI := hup.1 hfE hfinc hfu
    have hle := le_extSup' (A := Set.range fun n => TINT_DEF_00015_ExtReal.finite (D.integral (f n))) ⟨0, rfl⟩
    rw [← hI, hneg] at hle; exact hle

private lemma daniell_zero_mem {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    (fun _ : X => TINT_DEF_00015_ExtReal.finite 0) ∈ TINT_DEF_00058_DaniellL1 D := by
  have hup := TINT_PRO_00067_upCone_props D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have h0E : (fun _ : X => (0 : ℝ)) ∈ D.lattice.carrier := D.lattice.zero_mem
  have h0U : ofRealFun (fun _ : X => (0 : ℝ)) ∈ TINT_DEF_00057_UpCone D := (hup.2.1 h0E).1
  have hI0 : TINT_DEF_00057_upIntegral D (ofRealFun (fun _ : X => (0 : ℝ))) = .finite 0 := by
    rw [(hup.2.1 h0E).2, D.integral_zero]
  exact ((hp68.1 h0U).2 (by rw [hI0]; trivial)).1

private lemma daniell_zero_integral {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    TINT_DEF_00058_daniellIntegral D (fun _ : X => TINT_DEF_00015_ExtReal.finite 0) = 0 := by
  have hup := TINT_PRO_00067_upCone_props D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have h0E : (fun _ : X => (0 : ℝ)) ∈ D.lattice.carrier := D.lattice.zero_mem
  have h0U : ofRealFun (fun _ : X => (0 : ℝ)) ∈ TINT_DEF_00057_UpCone D := (hup.2.1 h0E).1
  unfold TINT_DEF_00058_daniellIntegral
  change extToReal (TINT_DEF_00058_upperIntegral D (ofRealFun (fun _ : X => (0 : ℝ)))) = 0
  rw [(hp68.1 h0U).1, (hup.2.1 h0E).2, D.integral_zero]; rfl

private lemma daniell_ofReal_mem {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {φ : X → ℝ} (hφ : φ ∈ D.lattice.carrier) :
    ofRealFun φ ∈ TINT_DEF_00058_DaniellL1 D ∧
    TINT_DEF_00058_daniellIntegral D (ofRealFun φ) = D.integral φ := by
  have hup := TINT_PRO_00067_upCone_props D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have hU := (hup.2.1 hφ).1
  have hI := (hup.2.1 hφ).2
  have hL1 := ((hp68.1 hU).2 (by rw [hI]; trivial)).1
  refine ⟨hL1, ?_⟩
  unfold TINT_DEF_00058_daniellIntegral
  rw [(hp68.1 hU).1, hI]; rfl

private lemma daniell_smul_mem {X : Type*} {D : TINT_DEF_00056_DaniellSystem X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : f ∈ TINT_DEF_00058_DaniellL1 D) (α : ℝ) :
    (fun x => extSmul α (f x)) ∈ TINT_DEF_00058_DaniellL1 D ∧
    TINT_DEF_00058_daniellIntegral D (fun x => extSmul α (f x)) =
      α * TINT_DEF_00058_daniellIntegral D f := by
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have hlin := h80.2.2.1 α 0 hf hf
  have hae : TINT_DEF_00058_DaniellAE D
      (fun x => extSmul α (f x) =
        TINT_DEF_00028_l1Add (fun y => extSmul α (f y)) (fun y => extSmul 0 (f y)) x) := by
    refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hlin.2.2.2.1
    by_contra hnot; simp only [Set.mem_setOf_eq, not_not] at hnot
    obtain ⟨r, hr⟩ := hnot
    apply hx
    unfold TINT_DEF_00028_l1Add
    dsimp only
    rw [hr, extSmul_finite, extSmul_zero]
    show TINT_DEF_00015_ExtReal.finite (α * r) = .finite (α * r + 0)
    rw [add_zero]
  have hres := h80.2.1 hlin.2.2.2.2.1 hae
  exact ⟨hres.1, by rw [hres.2, hlin.2.2.2.2.2.1]; ring⟩

private lemma daniell_neg_mem {X : Type*} {D : TINT_DEF_00056_DaniellSystem X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : f ∈ TINT_DEF_00058_DaniellL1 D) :
    (fun x => -f x) ∈ TINT_DEF_00058_DaniellL1 D ∧
    TINT_DEF_00058_daniellIntegral D (fun x => -f x) = -TINT_DEF_00058_daniellIntegral D f := by
  have h := daniell_smul_mem hf (-1)
  have heq : (fun x => -f x) = (fun x => extSmul (-1) (f x)) := by
    funext x; exact (extSmul_neg_one (f x)).symm
  rw [heq]
  exact ⟨h.1, by rw [h.2]; ring⟩

private lemma daniell_integral_nonneg {X : Type*} {D : TINT_DEF_00056_DaniellSystem X}
    {f : X → TINT_DEF_00015_ExtReal} (hf : f ∈ TINT_DEF_00058_DaniellL1 D)
    (hnn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ f x) :
    0 ≤ TINT_DEF_00058_daniellIntegral D f := by
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have h0m := daniell_zero_mem D
  have h0i := daniell_zero_integral D
  have hae : TINT_DEF_00058_DaniellAE D (fun x => TINT_DEF_00015_ExtReal.finite 0 ≤ f x) := by
    unfold TINT_DEF_00058_DaniellAE
    have hE : { x : X | ¬ TINT_DEF_00015_ExtReal.finite 0 ≤ f x } = ∅ := by
      ext x; simp [hnn x]
    rw [hE]; exact hp68.2.2.2.2.2.2.1.1
  have hle := (h80.2.2.1 1 1 h0m hf).2.2.2.2.2.2.2.2.1 hae
  linarith

private lemma daniell_ae_of_all {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {P : X → Prop} (h : ∀ x, P x) : TINT_DEF_00058_DaniellAE D P := by
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  unfold TINT_DEF_00058_DaniellAE
  have hE : { x : X | ¬ P x } = ∅ := by ext x; simp [h x]
  rw [hE]; exact hp68.2.2.2.2.2.2.1.1

private lemma daniell_mono_of_all {X : Type*} {D : TINT_DEF_00056_DaniellSystem X}
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : f ∈ TINT_DEF_00058_DaniellL1 D) (hg : g ∈ TINT_DEF_00058_DaniellL1 D)
    (hle : ∀ x, f x ≤ g x) :
    TINT_DEF_00058_daniellIntegral D f ≤ TINT_DEF_00058_daniellIntegral D g :=
  ((TINT_THM_00080_sandwich_lattice_density D).2.2.1 1 1 hf hg).2.2.2.2.2.2.2.2.1
    (daniell_ae_of_all D hle)

private lemma daniell_add_mem {X : Type*} {D : TINT_DEF_00056_DaniellSystem X}
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : f ∈ TINT_DEF_00058_DaniellL1 D) (hg : g ∈ TINT_DEF_00058_DaniellL1 D) :
    TINT_DEF_00028_l1Add f g ∈ TINT_DEF_00058_DaniellL1 D ∧
    TINT_DEF_00058_daniellIntegral D (TINT_DEF_00028_l1Add f g) =
      TINT_DEF_00058_daniellIntegral D f + TINT_DEF_00058_daniellIntegral D g := by
  have h := (TINT_THM_00080_sandwich_lattice_density D).2.2.1 1 1 hf hg
  have heq : TINT_DEF_00028_l1Add f g =
      TINT_DEF_00028_l1Add (fun x => extSmul 1 (f x)) (fun x => extSmul 1 (g x)) := by
    funext x; simp only [extSmul_one]
  rw [heq]
  exact ⟨h.2.2.2.2.1, by rw [h.2.2.2.2.2.1]; ring⟩

private lemma daniell_sub_mem {X : Type*} {D : TINT_DEF_00056_DaniellSystem X}
    {f g : X → TINT_DEF_00015_ExtReal}
    (hf : f ∈ TINT_DEF_00058_DaniellL1 D) (hg : g ∈ TINT_DEF_00058_DaniellL1 D) :
    TINT_DEF_00028_l1Sub f g ∈ TINT_DEF_00058_DaniellL1 D ∧
    TINT_DEF_00058_daniellIntegral D (TINT_DEF_00028_l1Sub f g) =
      TINT_DEF_00058_daniellIntegral D f - TINT_DEF_00058_daniellIntegral D g := by
  have hneg := daniell_neg_mem hg
  have hadd := daniell_add_mem hf hneg.1
  exact ⟨hadd.1, by change TINT_DEF_00058_daniellIntegral D (TINT_DEF_00028_l1Add f (fun y => -g y)) = _; rw [hadd.2, hneg.2]; ring⟩

/-- Parte positiva truncada `(x - t)^+` en `ℝ̄`, preservando `+∞ ↦ +∞` y `(-∞) ↦ 0`. -/
def extSubPos (x : TINT_DEF_00015_ExtReal) (t : ℝ) : TINT_DEF_00015_ExtReal :=
  match x with
  | .posInf => .posInf
  | .finite r => .finite (max (r - t) 0)
  | .negInf => .finite 0

@[simp] private lemma extSubPos_finite (r t : ℝ) :
    extSubPos (.finite r) t = .finite (max (r - t) 0) := rfl

@[simp] private lemma extSubPos_posInf (t : ℝ) :
    extSubPos .posInf t = .posInf := rfl

@[simp] private lemma extSubPos_negInf (t : ℝ) :
    extSubPos .negInf t = .finite 0 := rfl

/-! ### `TINT-DEF-00059` (§15.5.1, `none`): Condición de Stone, `I`-medibilidad y `μ_I` -/

/-- `TINT-DEF-00059` (Parte 1): Condición de Stone sobre un retículo vectorial elemental `ℰ`:
para toda `f ∈ ℰ`, `f ∧ 1 ∈ ℰ`. -/
def TINT_DEF_00059_SatisfiesStone {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X) : Prop :=
  ∀ f ∈ E.carrier, (fun x => min (f x) 1) ∈ E.carrier

/-- `TINT-DEF-00059`: Operador mediana en `ℝ̄`: `mid(a, b, c) := (b ∧ c) ∨ a`. -/
noncomputable def TINT_DEF_00059_extMid (a b c : TINT_DEF_00015_ExtReal) : TINT_DEF_00015_ExtReal :=
  max (min b c) a

/-- `TINT-DEF-00059` (Parte 2): Función `I`-medible `f : X → ℝ̄`:
para toda `g ∈ ℒ¹(I)^+`, `mid(-g, f, g) ∈ ℒ¹(I)`. -/
def TINT_DEF_00059_IsDaniellMeasurable {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (f : X → TINT_DEF_00015_ExtReal) : Prop :=
  ∀ g ∈ TINT_DEF_00058_DaniellL1 D,
    (∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ g x) →
    (fun x => TINT_DEF_00059_extMid (-g x) (f x) (g x)) ∈ TINT_DEF_00058_DaniellL1 D

/-- `TINT-DEF-00059` (Parte 3): Familia `ℳ_I` de conjuntos `I`-medibles. -/
def TINT_DEF_00059_daniellMeasurableSets {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    Set (Set X) :=
  { E | TINT_DEF_00059_IsDaniellMeasurable D (extIndicator E) }

/-- `TINT-DEF-00059` (Parte 3): Conjunto `I`-integrable (`1_E ∈ ℒ¹(I)`). -/
def TINT_DEF_00059_IsDaniellIntegrableSet {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (E : Set X) : Prop :=
  extIndicator E ∈ TINT_DEF_00058_DaniellL1 D

open Classical in
/-- `TINT-DEF-00059` (Parte 4): Función de conjuntos candidata `μ_I : Set X → [0, +∞]`,
definida por `Î(1_E)` si `1_E ∈ ℒ¹(I)` y `+∞` en caso contrario. -/
noncomputable def TINT_DEF_00059_daniellMeasure {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (E : Set X) : TINT_DEF_00015_NNExtReal :=
  if TINT_DEF_00059_IsDaniellIntegrableSet D E then
    ofReal (TINT_DEF_00058_daniellIntegral D (extIndicator E))
  else
    posInf

private lemma extMid_of_nonneg {f g : TINT_DEF_00015_ExtReal}
    (hf : TINT_DEF_00015_ExtReal.finite 0 ≤ f) (hg : TINT_DEF_00015_ExtReal.finite 0 ≤ g) :
    TINT_DEF_00059_extMid (-g) f g = min f g := by
  unfold TINT_DEF_00059_extMid
  have hneg : -g ≤ TINT_DEF_00015_ExtReal.finite 0 := by
    have := TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr hg
    simpa using this
  exact max_eq_left (le_trans hneg (le_min hf hg))

private lemma extMid_symm_neg (f g : TINT_DEF_00015_ExtReal)
    (hg : TINT_DEF_00015_ExtReal.finite 0 ≤ g) :
    TINT_DEF_00059_extMid (-g) (-f) g = -(TINT_DEF_00059_extMid (-g) f g) := by
  unfold TINT_DEF_00059_extMid
  have hle : -g ≤ g := by
    have hneg : -g ≤ TINT_DEF_00015_ExtReal.finite 0 := by
      have := TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr hg; simpa using this
    exact le_trans hneg hg
  rcases le_total f g with hfg | hgf
  · rcases le_total (-g) f with hgf' | hfg'
    · have h1 : -g ≤ -f := TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr hfg
      have h2 : -f ≤ g := by
        have := TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr hgf'
        rwa [TINT_DEF_00015_ExtReal.neg_neg] at this
      rw [min_eq_left hfg, max_eq_left hgf', min_eq_left h2, max_eq_left h1]
    · have h1 : g ≤ -f := by
        have := TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr hfg'
        rwa [TINT_DEF_00015_ExtReal.neg_neg] at this
      rw [min_eq_left hfg, max_eq_right hfg', min_eq_right h1, max_eq_left hle,
        TINT_DEF_00015_ExtReal.neg_neg]
  · have h1 : -f ≤ -g := TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr hgf
    rw [min_eq_right hgf, max_eq_left hle, min_eq_left (le_trans h1 hle), max_eq_right h1]

private lemma extMid_max (a x y c : TINT_DEF_00015_ExtReal) :
    TINT_DEF_00059_extMid a (max x y) c = max (TINT_DEF_00059_extMid a x c) (TINT_DEF_00059_extMid a y c) := by
  unfold TINT_DEF_00059_extMid
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right (max_le_max_right a (min_le_min_right c hxy))]
  · rw [max_eq_left hyx, max_eq_left (max_le_max_right a (min_le_min_right c hyx))]

private lemma extMid_min (a x y c : TINT_DEF_00015_ExtReal) :
    TINT_DEF_00059_extMid a (min x y) c = min (TINT_DEF_00059_extMid a x c) (TINT_DEF_00059_extMid a y c) := by
  unfold TINT_DEF_00059_extMid
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, min_eq_left (max_le_max_right a (min_le_min_right c hxy))]
  · rw [min_eq_right hyx, min_eq_right (max_le_max_right a (min_le_min_right c hyx))]

private lemma extMid_mono_mid {a b₁ b₂ c : TINT_DEF_00015_ExtReal} (h : b₁ ≤ b₂) :
    TINT_DEF_00059_extMid a b₁ c ≤ TINT_DEF_00059_extMid a b₂ c :=
  max_le_max_right a (min_le_min_right c h)

private lemma extIndicator_nonneg {X : Type*} (E : Set X) (x : X) :
    TINT_DEF_00015_ExtReal.finite 0 ≤ extIndicator E x := by
  unfold extIndicator TINT_DEF_00024_indicator
  split_ifs <;> show (0 : ℝ) ≤ _ <;> norm_num

private lemma extIndicator_le_one {X : Type*} (E : Set X) (x : X) :
    extIndicator E x ≤ TINT_DEF_00015_ExtReal.finite 1 := by
  unfold extIndicator TINT_DEF_00024_indicator
  split_ifs <;> show _ ≤ (1 : ℝ) <;> norm_num

/-! ### `TINT-LEM-00022` (§15.5.2, `AC_omega`): Herencia de Stone, superniveles y estabilidad -/

/-- `TINT-LEM-00022` (Parte 1, `AC_omega`): Herencia de la condición de Stone a `ℰ_↑`, `ℰ_↓`
y `ℒ¹(I)` (`f ∧ c ∈ ℒ¹(I)` para `c > 0`, y `(f - t)^+ ∈ ℒ¹(I)^+` para `f ∈ ℒ¹(I)^+`, `t > 0`). -/
theorem TINT_LEM_00022_stone_hereditary {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (hS : TINT_DEF_00059_SatisfiesStone D.lattice) :
    (∀ u ∈ TINT_DEF_00057_UpCone D,
      (fun x => min (u x) (.finite 1)) ∈ TINT_DEF_00057_UpCone D) ∧
    (∀ v ∈ TINT_DEF_00057_DownCone D,
      (fun x => min (v x) (.finite 1)) ∈ TINT_DEF_00057_DownCone D) ∧
    (∀ f ∈ TINT_DEF_00058_DaniellL1 D, ∀ c : ℝ, 0 < c →
      (fun x => min (f x) (.finite c)) ∈ TINT_DEF_00058_DaniellL1 D) ∧
    (∀ f ∈ TINT_DEF_00058_DaniellL1 D,
      (∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ f x) → ∀ t : ℝ, 0 < t →
      (fun x => extSubPos (f x) t) ∈ TINT_DEF_00058_DaniellL1 D ∧
      (∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ extSubPos (f x) t)) := by
  have hup := TINT_PRO_00067_upCone_props D
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  -- (a) Herencia a ℰ_↑
  have hUp1 : ∀ u ∈ TINT_DEF_00057_UpCone D,
      (fun x => min (u x) (.finite 1)) ∈ TINT_DEF_00057_UpCone D := by
    rintro u ⟨f, hfE, hfmono, hfu⟩
    refine ⟨fun n x => min (f n x) 1, fun n => hS (f n) (hfE n),
      fun n x => min_le_min_right 1 (hfmono n x), fun x => ?_⟩
    dsimp only
    rw [hfu x]
    refine le_antisymm ?_ ?_
    · by_cases hlt1 : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x)) ≤ .finite 1
      · rw [min_eq_left hlt1]
        refine extSup_le' ?_
        rintro _ ⟨n, rfl⟩
        have hfn1 : f n x ≤ 1 := by
          have h1 := le_trans (le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (f k x)) ⟨n, rfl⟩) hlt1
          exact h1
        have heq : TINT_DEF_00015_ExtReal.finite (f n x) = .finite (min (f n x) 1) := by
          rw [min_eq_left hfn1]
        dsimp only
        rw [heq]
        exact le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (min (f k x) 1)) ⟨n, rfl⟩
      · have hgt1 : TINT_DEF_00015_ExtReal.finite 1 <
            TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x)) :=
          lt_of_not_ge hlt1
        rw [min_eq_right (le_of_lt hgt1)]
        obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_extSup' hgt1
        have h1 : (1 : ℝ) < f n x := hn
        have heq : TINT_DEF_00015_ExtReal.finite 1 = .finite (min (f n x) 1) := by
          rw [min_eq_right (le_of_lt h1)]
        rw [heq]
        exact le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (min (f k x) 1)) ⟨n, rfl⟩
    · refine le_min ?_ ?_
      · refine extSup_le' ?_
        rintro _ ⟨n, rfl⟩
        exact le_trans (TINT_DEF_00015_ExtReal.finite_le_finite.mpr (min_le_left (f n x) 1))
          (le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (f k x)) ⟨n, rfl⟩)
      · refine extSup_le' ?_
        rintro _ ⟨n, rfl⟩
        exact TINT_DEF_00015_ExtReal.finite_le_finite.mpr (min_le_right (f n x) 1)
  -- (b) Herencia a ℰ_↓
  have hDn1 : ∀ v ∈ TINT_DEF_00057_DownCone D,
      (fun x => min (v x) (.finite 1)) ∈ TINT_DEF_00057_DownCone D := by
    rintro v ⟨g, hgE, hgmono, hgv⟩
    -- `-v = sup_n g_n`, luego `v = inf_n (-g_n)` y `-(v ∧ 1) = (-v) ∨ (-1) = sup_n (max (g_n) (-1))`
    -- Como `g_n ∈ ℰ`, `-g_n ∈ ℰ`, `(-g_n) ∧ 1 ∈ ℰ`, luego `-((-g_n) ∧ 1) = max (g_n) (-1) ∈ ℰ`!
    refine ⟨fun n x => -(min (-(g n x)) 1),
      fun n => D.lattice.neg_mem (hS (fun x => -(g n x)) (D.lattice.neg_mem (hgE n))),
      fun n x => by
        have h1 : -(g (n + 1) x) ≤ -(g n x) := neg_le_neg (hgmono n x)
        exact neg_le_neg (min_le_min_right 1 h1),
      fun x => ?_⟩
    have hneg_min : ∀ a : TINT_DEF_00015_ExtReal, -(min a (.finite 1)) = max (-a) (.finite (-1)) := by
      intro a
      cases a with
      | negInf =>
        rw [min_eq_left (TINT_DEF_00015_ExtReal.negInf_le _)]
        change TINT_DEF_00015_ExtReal.posInf = max .posInf (.finite (-1))
        rw [max_eq_left (TINT_DEF_00015_ExtReal.le_posInf _)]
      | posInf =>
        rw [min_eq_right (TINT_DEF_00015_ExtReal.le_posInf _)]
        change TINT_DEF_00015_ExtReal.finite (-1) = max .negInf (.finite (-1))
        rw [max_eq_right (TINT_DEF_00015_ExtReal.negInf_le _)]
      | finite r =>
        rw [extReal_min_finite]
        change TINT_DEF_00015_ExtReal.finite (-(min r 1)) = max (.finite (-r)) (.finite (-1))
        rw [extReal_max_finite]
        apply congrArg TINT_DEF_00015_ExtReal.finite
        by_cases h : r ≤ 1
        · rw [min_eq_left h, max_eq_left (by linarith)]
        · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]
    have hneg_min_r : ∀ r : ℝ, -(min (-r) 1) = max r (-1) := fun r => by
      by_cases h : -r ≤ 1
      · rw [min_eq_left h, neg_neg, max_eq_left (by linarith)]
      · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]
    dsimp only
    simp_rw [hneg_min_r]
    have hvx := hgv x
    dsimp only at hvx
    rw [hneg_min (v x), hvx]
    refine le_antisymm ?_ ?_
    · refine max_le ?_ ?_
      · refine extSup_le' ?_
        rintro _ ⟨n, rfl⟩
        exact le_trans (TINT_DEF_00015_ExtReal.finite_le_finite.mpr (le_max_left (g n x) (-1)))
          (le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (max (g k x) (-1))) ⟨n, rfl⟩)
      · exact le_trans (TINT_DEF_00015_ExtReal.finite_le_finite.mpr (le_max_right (g 0 x) (-1)))
          (le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (max (g k x) (-1))) ⟨0, rfl⟩)
    · refine extSup_le' ?_
      rintro _ ⟨n, rfl⟩
      dsimp only
      by_cases h : -1 ≤ g n x
      · rw [max_eq_left h]
        exact le_trans (le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (g k x)) ⟨n, rfl⟩)
          (le_max_left _ _)
      · rw [max_eq_right (le_of_not_ge h)]
        exact le_max_right _ _
  -- (c) Herencia a ℒ¹(I) para `f ∧ 1` y `f ∧ c` (`c > 0`)
  have hL1_1 : ∀ f ∈ TINT_DEF_00058_DaniellL1 D,
      (fun x => min (f x) (.finite 1)) ∈ TINT_DEF_00058_DaniellL1 D := by
    intro f hf
    rw [h80.1]
    intro ε hε
    obtain ⟨v, hv, u, hu, rv, ru, hIv, hIu, hbd, hgap⟩ := (h80.1 f).mp hf ε hε
    have hu1 : (fun x => min (u x) (.finite 1)) ∈ TINT_DEF_00057_UpCone D := hUp1 u hu
    have hv1 : (fun x => min (v x) (.finite 1)) ∈ TINT_DEF_00057_DownCone D := hDn1 v hv
    have hneg_v_up : (fun x => -v x) ∈ TINT_DEF_00057_UpCone D := hv
    have hneg_v1_up : (fun x => -min (v x) (.finite 1)) ∈ TINT_DEF_00057_UpCone D := hv1
    have hIu_fin : TINT_DEF_00057_upIntegral D (fun x => min (u x) (.finite 1)) ≤ .finite ru := by
      rw [← hIu]
      exact hup.2.2.1 hu1 hu fun x => min_le_left _ _
    have hsum_le_common : ∀ x, extAddD (min (u x) (.finite 1)) (-min (v x) (.finite 1)) ≤
        extAddD (u x) (-v x) := by
      intro x
      have hvux : v x ≤ u x := le_trans (hbd x).1 (hbd x).2
      have hu_ne : u x ≠ .negInf := (upCone_ne_negInf D hu).1 x
      have hv_ne : v x ≠ .posInf := fun h => by
        have := (upCone_ne_negInf D hv).1 x
        change -v x ≠ .negInf at this
        rw [h] at this; exact this rfl
      cases hux : u x with
      | negInf => exact False.elim (hu_ne hux)
      | posInf =>
        cases hvx : v x with
        | negInf => rw [extReal_min_posInf, extReal_min_negInf]; simp [extAddD]
        | posInf => exact False.elim (hv_ne hvx)
        | finite s =>
          rw [extReal_min_posInf, extReal_min_finite]
          change extAddD (.finite 1) (.finite (-min s 1)) ≤ extAddD .posInf (.finite (-s))
          simp [extAddD]
      | finite r =>
        cases hvx : v x with
        | negInf =>
          rw [extReal_min_finite, extReal_min_negInf]
          change extAddD (.finite (min r 1)) .posInf ≤ extAddD (.finite r) .posInf
          simp [extAddD]
        | posInf => exact False.elim (hv_ne hvx)
        | finite s =>
          have hsr : s ≤ r := by rw [hux, hvx] at hvux; exact hvux
          rw [extReal_min_finite, extReal_min_finite]
          change extAddD (.finite (min r 1)) (.finite (-min s 1)) ≤ extAddD (.finite r) (.finite (-s))
          rw [extAddD_finite, extAddD_finite]
          show min r 1 + -min s 1 ≤ r + -s
          by_cases h1 : r ≤ 1
          · rw [min_eq_left h1, min_eq_left (le_trans hsr h1)]
          · rw [min_eq_right (le_of_not_ge h1)]
            by_cases h2 : s ≤ 1
            · rw [min_eq_left h2]; linarith
            · rw [min_eq_right (le_of_not_ge h2)]; linarith
    have hIv_up : TINT_DEF_00057_upIntegral D (fun x => -v x) = .finite (-rv) := by
      unfold TINT_DEF_00057_downIntegral at hIv
      have := congrArg (fun z : TINT_DEF_00015_ExtReal => -z) hIv
      simpa [TINT_DEF_00015_ExtReal.neg_neg] using this
    have hadd_u1v1 := hup.2.2.2.1 hu1 hneg_v1_up le_rfl
    have hadd_uv := hup.2.2.2.1 hu hneg_v_up le_rfl
    have hIv_fin : TINT_DEF_00057_upIntegral D (fun x => -min (v x) (.finite 1)) < .posInf := by
      have hI_le : TINT_DEF_00057_upIntegral D (fun x => extAddD (min (u x) (.finite 1)) (-min (v x) (.finite 1))) ≤
          .finite (ru + (-rv)) := by
        calc TINT_DEF_00057_upIntegral D (fun x => extAddD (min (u x) (.finite 1)) (-min (v x) (.finite 1)))
            ≤ TINT_DEF_00057_upIntegral D (fun x => extAddD (u x) (-v x)) :=
                hup.2.2.1 hadd_u1v1.1 hadd_uv.1 hsum_le_common
          _ = extAddD (TINT_DEF_00057_upIntegral D u) (TINT_DEF_00057_upIntegral D (fun x => -v x)) :=
                hadd_uv.2.1
          _ = .finite (ru + (-rv)) := by rw [hIu, hIv_up, extAddD_finite]
      rw [hadd_u1v1.2.1] at hI_le
      cases h1 : TINT_DEF_00057_upIntegral D (fun x => -min (v x) (.finite 1)) with
      | posInf =>
        have hne : TINT_DEF_00057_upIntegral D (fun x => min (u x) (.finite 1)) ≠ .negInf :=
          (upCone_ne_negInf D hu1).2
        rw [h1] at hI_le
        cases h2 : TINT_DEF_00057_upIntegral D (fun x => min (u x) (.finite 1)) with
        | negInf => exact False.elim (hne h2)
        | finite _ => rw [h2] at hI_le; exact False.elim hI_le
        | posInf => rw [h2] at hI_le; exact False.elim hI_le
      | negInf => exact False.elim ((upCone_ne_negInf D hneg_v1_up).2 h1)
      | finite _ => trivial
    -- Extraer los valores finitos de `I_↑(u ∧ 1)` y `I_↓(v ∧ 1)`
    cases hIu1 : TINT_DEF_00057_upIntegral D (fun x => min (u x) (.finite 1)) with
    | posInf => rw [hIu1] at hIu_fin; exact False.elim hIu_fin
    | negInf => exact False.elim ((upCone_ne_negInf D hu1).2 hIu1)
    | finite ru1 =>
      cases hIv1n : TINT_DEF_00057_upIntegral D (fun x => -min (v x) (.finite 1)) with
      | posInf => rw [hIv1n] at hIv_fin; exact False.elim hIv_fin
      | negInf => exact False.elim ((upCone_ne_negInf D hneg_v1_up).2 hIv1n)
      | finite rv1n =>
        have hIv1 : TINT_DEF_00057_downIntegral D (fun x => min (v x) (.finite 1)) = .finite (-rv1n) := by
          unfold TINT_DEF_00057_downIntegral; rw [hIv1n]; rfl
        have hI_le : TINT_DEF_00015_ExtReal.finite (ru1 + rv1n) ≤ .finite (ru + (-rv)) := by
          rw [← extAddD_finite, ← hIu1, ← hIv1n, ← hadd_u1v1.2.1,
              ← extAddD_finite, ← hIu, ← hIv_up, ← hadd_uv.2.1]
          exact hup.2.2.1 hadd_u1v1.1 hadd_uv.1 hsum_le_common
        have hreal : ru1 + rv1n ≤ ru + (-rv) := hI_le
        refine ⟨fun x => min (v x) (.finite 1), hv1, fun x => min (u x) (.finite 1), hu1,
          -rv1n, ru1, hIv1, hIu1, fun x => ⟨min_le_min_right _ (hbd x).1, min_le_min_right _ (hbd x).2⟩,
          by linarith⟩
  have hL1_c : ∀ f ∈ TINT_DEF_00058_DaniellL1 D, ∀ c : ℝ, 0 < c →
      (fun x => min (f x) (.finite c)) ∈ TINT_DEF_00058_DaniellL1 D := by
    intro f hf c hc
    have h1 := (daniell_smul_mem hf c⁻¹).1
    have h2 := hL1_1 _ h1
    have h3 := (daniell_smul_mem h2 c).1
    have heq : (fun x => min (f x) (.finite c)) =
        (fun x => extSmul c (min (extSmul c⁻¹ (f x)) (.finite 1))) := by
      funext x
      rw [extSmul_min_of_pos hc, extSmul_mul, mul_inv_cancel₀ (ne_of_gt hc), extSmul_one,
        extSmul_finite, mul_one]
    rwa [heq]
  have hSubPos : ∀ f ∈ TINT_DEF_00058_DaniellL1 D,
      (∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ f x) → ∀ t : ℝ, 0 < t →
      (fun x => extSubPos (f x) t) ∈ TINT_DEF_00058_DaniellL1 D ∧
      (∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ extSubPos (f x) t) := by
    intro f hf hnn t ht
    have hft := hL1_c f hf t ht
    have hsub := (daniell_sub_mem hf hft).1
    have hfin_ae := (h80.2.2.1 1 0 hf hf).2.2.2.1
    have hae : TINT_DEF_00058_DaniellAE D
        (fun x => extSubPos (f x) t = TINT_DEF_00028_l1Sub f (fun y => min (f y) (.finite t)) x) := by
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hfin_ae
      by_contra hnot; simp only [Set.mem_setOf_eq, not_not] at hnot
      obtain ⟨r, hr⟩ := hnot
      apply hx
      unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add
      dsimp only
      rw [hr, extReal_min_finite]
      show TINT_DEF_00015_ExtReal.finite (max (r - t) 0) = .finite (r + -(min r t))
      congr 1
      by_cases h : r ≤ t
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    refine ⟨(h80.2.1 hsub hae).1, fun x => ?_⟩
    cases f x with
    | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
    | negInf => exact le_rfl
    | finite r => exact le_max_right (r - t) 0
  exact ⟨hUp1, hDn1, hL1_c, hSubPos⟩

/-- `TINT-LEM-00022` (Parte 2, `AC_omega`): Truncación de superniveles `g_n := (n(f - t)^+) ∧ 1 ↑ 1_{f > t}`,
integrabilidad de `{f > t}` y desigualdad de Markov funcional `Î(1_{f > t}) ≤ t⁻¹ Î(f)`. -/
theorem TINT_LEM_00022_superlevel_integrable {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (hS : TINT_DEF_00059_SatisfiesStone D.lattice)
    {f : X → TINT_DEF_00015_ExtReal} (hf : f ∈ TINT_DEF_00058_DaniellL1 D)
    (hnn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    let g : ℕ → X → TINT_DEF_00015_ExtReal :=
      fun n x => min (extSmul ((n : ℝ) + 1) (extSubPos (f x) t)) (.finite 1)
    (∀ n, g n ∈ TINT_DEF_00058_DaniellL1 D ∧
      ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ g n x) ∧
    (∀ n x, g n x ≤ g (n + 1) x) ∧
    (∀ x, TINT_PRO_00023_extSup (Set.range fun n => g n x) =
      extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y } x) ∧
    TINT_DEF_00059_IsDaniellIntegrableSet D { y | TINT_DEF_00015_ExtReal.finite t < f y } ∧
    TINT_DEF_00058_daniellIntegral D
      (extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y }) ≤
      t⁻¹ * TINT_DEF_00058_daniellIntegral D f := by
  have hher := TINT_LEM_00022_stone_hereditary D hS
  have hmct := (TINT_THM_00081_daniell_mct D).1
  have hsub := hher.2.2.2 f hf hnn t ht
  intro g
  have hg_mem : ∀ n, g n ∈ TINT_DEF_00058_DaniellL1 D := fun n =>
    hher.2.2.1 _ (daniell_smul_mem hsub.1 ((n : ℝ) + 1)).1 1 zero_lt_one
  have hg_nn : ∀ n x, TINT_DEF_00015_ExtReal.finite 0 ≤ g n x := fun n x => by
    refine le_min ?_ (by show (0 : ℝ) ≤ 1; norm_num)
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    cases hfx : f x with
    | posInf =>
      dsimp only [extSubPos]; rw [extSmul_posInf hnpos]; exact TINT_DEF_00015_ExtReal.le_posInf _
    | negInf =>
      dsimp only [extSubPos]; rw [extSmul_finite]; show (0 : ℝ) ≤ ((n : ℝ) + 1) * 0; simp
    | finite r =>
      dsimp only [extSubPos]; rw [extSmul_finite]
      exact mul_nonneg (le_of_lt hnpos) (le_max_right _ _)
  have hg_inc : ∀ n x, g n x ≤ g (n + 1) x := fun n x => by
    refine min_le_min_right _ ?_
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    cases hfx : f x with
    | posInf =>
      dsimp only [extSubPos]; rw [extSmul_posInf hnpos, extSmul_posInf hnpos1]
    | negInf =>
      dsimp only [extSubPos]; rw [extSmul_finite, extSmul_finite]; simp
    | finite r =>
      dsimp only [extSubPos]; rw [extSmul_finite, extSmul_finite]
      show ((n : ℝ) + 1) * max (r - t) 0 ≤ (((n + 1 : ℕ) : ℝ) + 1) * max (r - t) 0
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (le_max_right _ _)
  have hg_sup : ∀ x, TINT_PRO_00023_extSup (Set.range fun n => g n x) =
      extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y } x := by
    intro x
    by_cases hgt : TINT_DEF_00015_ExtReal.finite t < f x
    · have hind : extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y } x = .finite 1 := by
        unfold extIndicator TINT_DEF_00024_indicator; simp [hgt]
      rw [hind]
      refine le_antisymm ?_ ?_
      · refine extSup_le' ?_
        rintro _ ⟨n, rfl⟩
        exact min_le_right _ _
      · cases hfx : f x with
        | negInf => rw [hfx] at hgt; exact False.elim hgt
        | posInf =>
          have h0 : g 0 x = .finite 1 := by
            dsimp only [g, extSubPos]; rw [hfx, extSmul_posInf (by positivity)]
            exact min_eq_right (TINT_DEF_00015_ExtReal.le_posInf _)
          rw [← h0]
          exact le_extSup' (A := Set.range fun k => g k x) ⟨0, rfl⟩
        | finite r =>
          rw [hfx] at hgt
          have hrt : 0 < r - t := sub_pos.mpr hgt
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - t))
          have hgn : g N x = .finite 1 := by
            dsimp only [g]
            rw [hfx, extSubPos_finite, max_eq_left (le_of_lt hrt), extSmul_finite, extReal_min_finite]
            have hge1 : 1 ≤ ((N : ℝ) + 1) * (r - t) := by
              have h1 := (div_lt_iff₀ hrt).mp hN
              nlinarith
            exact congrArg TINT_DEF_00015_ExtReal.finite (min_eq_right hge1)
          rw [← hgn]
          exact le_extSup' (A := Set.range fun k => g k x) ⟨N, rfl⟩
    · have hind : extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y } x = .finite 0 := by
        unfold extIndicator TINT_DEF_00024_indicator; simp [hgt]
      rw [hind]
      have hg0 : ∀ n, g n x = .finite 0 := fun n => by
        have hle : f x ≤ .finite t := le_of_not_gt hgt
        cases hfx : f x with
        | posInf => rw [hfx] at hle; exact False.elim hle
        | negInf =>
          dsimp only [g]; rw [hfx, extSubPos_negInf, extSmul_finite, mul_zero, extReal_min_finite]
          exact congrArg TINT_DEF_00015_ExtReal.finite (min_eq_left zero_le_one)
        | finite r =>
          have hrt : r ≤ t := by rw [hfx] at hle; exact hle
          dsimp only [g]
          rw [hfx, extSubPos_finite, max_eq_right (sub_nonpos.mpr hrt), extSmul_finite, mul_zero, extReal_min_finite]
          exact congrArg TINT_DEF_00015_ExtReal.finite (min_eq_left zero_le_one)
      refine le_antisymm ?_ ?_
      · refine extSup_le' ?_; rintro _ ⟨n, rfl⟩; dsimp only; rw [hg0 n]
      · rw [← hg0 0]; exact le_extSup' (A := Set.range fun k => g k x) ⟨0, rfl⟩
  have hg_le_tf : ∀ n x, g n x ≤ extSmul t⁻¹ (f x) := fun n x => by
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht
    by_cases hgt : TINT_DEF_00015_ExtReal.finite t < f x
    · refine le_trans (min_le_right _ _) ?_
      cases hfx : f x with
      | negInf => rw [hfx] at hgt; exact False.elim hgt
      | posInf => rw [extSmul_posInf htinv]; exact TINT_DEF_00015_ExtReal.le_posInf _
      | finite r =>
        rw [hfx] at hgt; rw [extSmul_finite]
        have h1 : t < r := hgt
        show (1 : ℝ) ≤ t⁻¹ * r
        rw [inv_mul_eq_div, one_le_div ht]; exact le_of_lt h1
    · have hle : f x ≤ .finite t := le_of_not_gt hgt
      have hg0 : g n x = .finite 0 := by
        cases hfx : f x with
        | posInf => rw [hfx] at hle; exact False.elim hle
        | negInf =>
          dsimp only [g]; rw [hfx, extSubPos_negInf, extSmul_finite, mul_zero, extReal_min_finite]
          exact congrArg TINT_DEF_00015_ExtReal.finite (min_eq_left zero_le_one)
        | finite r =>
          have hrt : r ≤ t := by rw [hfx] at hle; exact hle
          dsimp only [g]
          rw [hfx, extSubPos_finite, max_eq_right (sub_nonpos.mpr hrt), extSmul_finite, mul_zero, extReal_min_finite]
          exact congrArg TINT_DEF_00015_ExtReal.finite (min_eq_left zero_le_one)
      rw [hg0]
      cases hfx : f x with
      | negInf => have := hnn x; rw [hfx] at this; exact False.elim this
      | posInf => rw [extSmul_posInf htinv]; exact TINT_DEF_00015_ExtReal.le_posInf _
      | finite r =>
        have hr : 0 ≤ r := by have := hnn x; rw [hfx] at this; exact this
        rw [extSmul_finite]; exact mul_nonneg (le_of_lt htinv) hr
  have htf := daniell_smul_mem hf t⁻¹
  have hbd : ∀ n, TINT_DEF_00058_daniellIntegral D (g n) ≤
      t⁻¹ * TINT_DEF_00058_daniellIntegral D f := fun n => by
    rw [← htf.2]
    exact daniell_mono_of_all (hg_mem n) htf.1 (hg_le_tf n)
  have hres := hmct g (extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y }) hg_mem
    (fun n => daniell_ae_of_all D (hg_inc n))
    (daniell_ae_of_all D fun x => (hg_sup x).symm)
    ⟨t⁻¹ * TINT_DEF_00058_daniellIntegral D f, hbd⟩
  have hmarkov : TINT_DEF_00058_daniellIntegral D
      (extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y }) ≤
      t⁻¹ * TINT_DEF_00058_daniellIntegral D f :=
    le_of_tendsto hres.2 (Eventually.of_forall hbd)
  exact ⟨fun n => ⟨hg_mem n, hg_nn n⟩, hg_inc, hg_sup, hres.1, hmarkov⟩

/-- Auxiliar: máximo finito `F_m(x) := max_{0 ≤ k ≤ m} f_k(x)` en `ℝ̄`. -/
private noncomputable def finMaxExt {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal) :
    ℕ → X → TINT_DEF_00015_ExtReal
  | 0, x => f 0 x
  | m + 1, x => max (finMaxExt f m x) (f (m + 1) x)

private lemma finMaxExt_mono {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal) (m : ℕ) (x : X) :
    finMaxExt f m x ≤ finMaxExt f (m + 1) x :=
  le_max_left _ _

private lemma finMaxExt_le_sup {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal) (m : ℕ) (x : X) :
    finMaxExt f m x ≤ extSeqSup f x := by
  induction m with
  | zero => exact le_extSup' (A := Set.range fun k => f k x) ⟨0, rfl⟩
  | succ m ih => exact max_le ih (le_extSup' (A := Set.range fun k => f k x) ⟨m + 1, rfl⟩)

private lemma le_finMaxExt {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal) {k m : ℕ}
    (hkm : k ≤ m) (x : X) : f k x ≤ finMaxExt f m x := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases Nat.le_succ_iff.mp hkm with h | rfl
    · exact le_trans (ih h) (le_max_left _ _)
    · exact le_max_right _ _

private lemma extMid_finMax_sup {X : Type*} (f : ℕ → X → TINT_DEF_00015_ExtReal)
    (g : X → TINT_DEF_00015_ExtReal) (x : X) :
    TINT_PRO_00023_extSup (Set.range fun m => TINT_DEF_00059_extMid (-g x) (finMaxExt f m x) (g x)) =
      TINT_DEF_00059_extMid (-g x) (extSeqSup f x) (g x) := by
  refine le_antisymm ?_ ?_
  · refine extSup_le' ?_
    rintro _ ⟨m, rfl⟩
    exact extMid_mono_mid (finMaxExt_le_sup f m x)
  · unfold TINT_DEF_00059_extMid
    refine max_le ?_ ?_
    · -- `min (extSeqSup f x) (g x) ≤ sup_m max (min (finMaxExt f m x) (g x)) (-g x)`
      by_contra hlt
      have hgt : TINT_PRO_00023_extSup
          (Set.range fun m => max (min (finMaxExt f m x) (g x)) (-g x)) <
          min (extSeqSup f x) (g x) := lt_of_not_ge hlt
      have hlt_sup : TINT_PRO_00023_extSup
          (Set.range fun m => max (min (finMaxExt f m x) (g x)) (-g x)) < extSeqSup f x :=
        lt_of_lt_of_le hgt (min_le_left _ _)
      have hlt_g : TINT_PRO_00023_extSup
          (Set.range fun m => max (min (finMaxExt f m x) (g x)) (-g x)) < g x :=
        lt_of_lt_of_le hgt (min_le_right _ _)
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_extSup' hlt_sup
      have hk1 : TINT_PRO_00023_extSup
          (Set.range fun m => max (min (finMaxExt f m x) (g x)) (-g x)) < finMaxExt f k x :=
        lt_of_lt_of_le hk (le_finMaxExt f le_rfl x)
      have hk2 : TINT_PRO_00023_extSup
          (Set.range fun m => max (min (finMaxExt f m x) (g x)) (-g x)) <
          min (finMaxExt f k x) (g x) := lt_min hk1 hlt_g
      have hk3 := le_trans (le_max_left (min (finMaxExt f k x) (g x)) (-g x))
        (le_extSup' (A := Set.range fun m => max (min (finMaxExt f m x) (g x)) (-g x)) ⟨k, rfl⟩)
      exact not_lt_of_ge hk3 hk2
    · exact le_trans (le_max_right (min (finMaxExt f 0 x) (g x)) (-g x))
        (le_extSup' (A := Set.range fun m => max (min (finMaxExt f m x) (g x)) (-g x)) ⟨0, rfl⟩)

/-- `TINT-LEM-00022` (Parte 3, `AC_omega`): Estabilidad de las funciones `I`-medibles bajo
constantes reales, elementos de `ℒ¹(I)`, múltiplos escalares, `f⁺`, `f⁻`, `|f|`, `∨`, `∧` y
límites numerables (`sup`, `inf`, `limsup`, `liminf`). -/
theorem TINT_LEM_00022_measurable_stability {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (hS : TINT_DEF_00059_SatisfiesStone D.lattice) :
    (∀ c : ℝ, TINT_DEF_00059_IsDaniellMeasurable D (fun _ => .finite c)) ∧
    (∀ f ∈ TINT_DEF_00058_DaniellL1 D, TINT_DEF_00059_IsDaniellMeasurable D f) ∧
    (∀ {f : X → TINT_DEF_00015_ExtReal}, TINT_DEF_00059_IsDaniellMeasurable D f →
      ∀ α : ℝ, TINT_DEF_00059_IsDaniellMeasurable D (fun x => extSmul α (f x))) ∧
    (∀ {f h : X → TINT_DEF_00015_ExtReal},
      TINT_DEF_00059_IsDaniellMeasurable D f → TINT_DEF_00059_IsDaniellMeasurable D h →
      TINT_DEF_00059_IsDaniellMeasurable D (fun x => max (f x) (h x)) ∧
      TINT_DEF_00059_IsDaniellMeasurable D (fun x => min (f x) (h x))) ∧
    (∀ {f : X → TINT_DEF_00015_ExtReal}, TINT_DEF_00059_IsDaniellMeasurable D f →
      TINT_DEF_00059_IsDaniellMeasurable D (extPos f) ∧
      TINT_DEF_00059_IsDaniellMeasurable D (extNeg f) ∧
      TINT_DEF_00059_IsDaniellMeasurable D (extAbsE f)) ∧
    (∀ f : ℕ → X → TINT_DEF_00015_ExtReal,
      (∀ n, TINT_DEF_00059_IsDaniellMeasurable D (f n)) →
      TINT_DEF_00059_IsDaniellMeasurable D (extSeqSup f) ∧
      TINT_DEF_00059_IsDaniellMeasurable D (extSeqInf f) ∧
      TINT_DEF_00059_IsDaniellMeasurable D (extLimSup f) ∧
      TINT_DEF_00059_IsDaniellMeasurable D (extLimInf f)) := by
  have hher := TINT_LEM_00022_stone_hereditary D hS
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hmct := (TINT_THM_00081_daniell_mct D).1
  -- Constantes reales
  have hconst : ∀ c : ℝ, TINT_DEF_00059_IsDaniellMeasurable D (fun _ => .finite c) := by
    intro c g hg hgnn
    rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · have heq : (fun x => TINT_DEF_00059_extMid (-g x) (.finite c) (g x)) =
          (fun x => -(min (g x) (.finite (-c)))) := by
        funext x
        have h1 : TINT_DEF_00059_extMid (-g x) (.finite c) (g x) =
            -(TINT_DEF_00059_extMid (-g x) (.finite (-c)) (g x)) := by
          have := extMid_symm_neg (TINT_DEF_00015_ExtReal.finite (-c)) (g x) (hgnn x)
          simpa using this
        rw [h1, extMid_of_nonneg (show TINT_DEF_00015_ExtReal.finite 0 ≤ .finite (-c) from
          le_of_lt (neg_pos.mpr hneg)) (hgnn x)]
        rw [min_comm]
      rw [heq]
      exact (daniell_neg_mem (hher.2.2.1 g hg (-c) (neg_pos.mpr hneg))).1
    · have heq : (fun x => TINT_DEF_00059_extMid (-g x) (.finite 0) (g x)) =
          (fun _ => .finite 0) := by
        funext x
        rw [extMid_of_nonneg le_rfl (hgnn x), min_eq_left (hgnn x)]
      rw [heq]; exact daniell_zero_mem D
    · have heq : (fun x => TINT_DEF_00059_extMid (-g x) (.finite c) (g x)) =
          (fun x => min (g x) (.finite c)) := by
        funext x
        rw [extMid_of_nonneg (show TINT_DEF_00015_ExtReal.finite 0 ≤ .finite c from le_of_lt hpos)
          (hgnn x), min_comm]
      rw [heq]; exact hher.2.2.1 g hg c hpos
  -- Elementos de ℒ¹(I)
  have hL1 : ∀ f ∈ TINT_DEF_00058_DaniellL1 D, TINT_DEF_00059_IsDaniellMeasurable D f := by
    intro f hf g hg _
    have hmin : (fun x => min (f x) (g x)) ∈ TINT_DEF_00058_DaniellL1 D :=
      (h80.2.2.1 1 1 hf hg).2.2.2.2.2.2.2.1
    have hneg : (fun x => -g x) ∈ TINT_DEF_00058_DaniellL1 D := (daniell_neg_mem hg).1
    exact (h80.2.2.1 1 1 hmin hneg).2.2.2.2.2.2.1
  -- Negación y múltiplos escalares
  have hneg_m : ∀ {f : X → TINT_DEF_00015_ExtReal},
      TINT_DEF_00059_IsDaniellMeasurable D f →
      TINT_DEF_00059_IsDaniellMeasurable D (fun x => -f x) := by
    intro f hf g hg hgnn
    have heq : (fun x => TINT_DEF_00059_extMid (-g x) (-f x) (g x)) =
        (fun x => -(TINT_DEF_00059_extMid (-g x) (f x) (g x))) := by
      funext x; exact extMid_symm_neg (f x) (g x) (hgnn x)
    rw [heq]; exact (daniell_neg_mem (hf g hg hgnn)).1
  have hsmul_pos : ∀ {f : X → TINT_DEF_00015_ExtReal},
      TINT_DEF_00059_IsDaniellMeasurable D f → ∀ {α : ℝ}, 0 < α →
      TINT_DEF_00059_IsDaniellMeasurable D (fun x => extSmul α (f x)) := by
    intro f hf α hα g hg hgnn
    have hgi : (fun x => extSmul α⁻¹ (g x)) ∈ TINT_DEF_00058_DaniellL1 D :=
      (daniell_smul_mem hg α⁻¹).1
    have hginn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ extSmul α⁻¹ (g x) := fun x => by
      cases hgx : g x with
      | negInf => have := hgnn x; rw [hgx] at this; exact False.elim this
      | posInf => rw [extSmul_posInf (inv_pos.mpr hα)]; exact TINT_DEF_00015_ExtReal.le_posInf _
      | finite r =>
        have hr : 0 ≤ r := by have := hgnn x; rw [hgx] at this; exact this
        rw [extSmul_finite]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hα)) hr
    have hm := hf _ hgi hginn
    have hsc := (daniell_smul_mem hm α).1
    have heq : (fun x => TINT_DEF_00059_extMid (-g x) (extSmul α (f x)) (g x)) =
        (fun x => extSmul α (TINT_DEF_00059_extMid (-extSmul α⁻¹ (g x)) (f x) (extSmul α⁻¹ (g x)))) := by
      funext x
      unfold TINT_DEF_00059_extMid
      rw [extSmul_max_of_pos hα, extSmul_min_of_pos hα, extSmul_neg,
        extSmul_mul, mul_inv_cancel₀ (ne_of_gt hα), extSmul_one]
    rwa [heq]
  have hsmul : ∀ {f : X → TINT_DEF_00015_ExtReal},
      TINT_DEF_00059_IsDaniellMeasurable D f → ∀ α : ℝ,
      TINT_DEF_00059_IsDaniellMeasurable D (fun x => extSmul α (f x)) := by
    intro f hf α
    rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · have h1 := hsmul_pos (hneg_m hf) (neg_pos.mpr hneg)
      have heq : (fun x => extSmul α (f x)) = (fun x => extSmul (-α) (-f x)) := by
        funext x
        rw [extSmul_neg, ← extSmul_neg_one, extSmul_mul]; simp
      rwa [heq]
    · have heq : (fun x => extSmul 0 (f x)) = fun _ => .finite 0 := by
        funext x; exact extSmul_zero (f x)
      rw [heq]; exact hconst 0
    · exact hsmul_pos hf hpos
  -- Máximo y mínimo
  have hmax_min : ∀ {f h : X → TINT_DEF_00015_ExtReal},
      TINT_DEF_00059_IsDaniellMeasurable D f → TINT_DEF_00059_IsDaniellMeasurable D h →
      TINT_DEF_00059_IsDaniellMeasurable D (fun x => max (f x) (h x)) ∧
      TINT_DEF_00059_IsDaniellMeasurable D (fun x => min (f x) (h x)) := by
    intro f h hf hh
    refine ⟨fun g hg hgnn => ?_, fun g hg hgnn => ?_⟩
    · have heq : (fun x => TINT_DEF_00059_extMid (-g x) (max (f x) (h x)) (g x)) =
          (fun x => max (TINT_DEF_00059_extMid (-g x) (f x) (g x))
            (TINT_DEF_00059_extMid (-g x) (h x) (g x))) := by
        funext x; exact extMid_max _ _ _ _
      rw [heq]; exact (h80.2.2.1 1 1 (hf g hg hgnn) (hh g hg hgnn)).2.2.2.2.2.2.1
    · have heq : (fun x => TINT_DEF_00059_extMid (-g x) (min (f x) (h x)) (g x)) =
          (fun x => min (TINT_DEF_00059_extMid (-g x) (f x) (g x))
            (TINT_DEF_00059_extMid (-g x) (h x) (g x))) := by
        funext x; exact extMid_min _ _ _ _
      rw [heq]; exact (h80.2.2.1 1 1 (hf g hg hgnn) (hh g hg hgnn)).2.2.2.2.2.2.2.1
  -- f⁺, f⁻, |f|
  have hparts : ∀ {f : X → TINT_DEF_00015_ExtReal},
      TINT_DEF_00059_IsDaniellMeasurable D f →
      TINT_DEF_00059_IsDaniellMeasurable D (extPos f) ∧
      TINT_DEF_00059_IsDaniellMeasurable D (extNeg f) ∧
      TINT_DEF_00059_IsDaniellMeasurable D (extAbsE f) := by
    intro f hf
    have hp : TINT_DEF_00059_IsDaniellMeasurable D (extPos f) := (hmax_min hf (hconst 0)).1
    have hn : TINT_DEF_00059_IsDaniellMeasurable D (extNeg f) := (hmax_min (hneg_m hf) (hconst 0)).1
    have ha : TINT_DEF_00059_IsDaniellMeasurable D (extAbsE f) := by
      have heq : extAbsE f = fun x => max (extPos f x) (extNeg f x) := by
        funext x
        unfold extAbsE extPos extNeg
        cases f x with
        | posInf =>
          change TINT_DEF_00015_ExtReal.posInf = max (max .posInf (.finite 0)) (max .negInf (.finite 0))
          rw [max_eq_left (TINT_DEF_00015_ExtReal.le_posInf _),
            max_eq_right (TINT_DEF_00015_ExtReal.negInf_le _),
            max_eq_left (TINT_DEF_00015_ExtReal.le_posInf _)]
        | negInf =>
          change TINT_DEF_00015_ExtReal.posInf = max (max .negInf (.finite 0)) (max .posInf (.finite 0))
          rw [max_eq_right (TINT_DEF_00015_ExtReal.negInf_le _),
            max_eq_left (TINT_DEF_00015_ExtReal.le_posInf _),
            max_eq_right (TINT_DEF_00015_ExtReal.le_posInf _)]
        | finite r =>
          change TINT_DEF_00015_ExtReal.finite |r| =
            max (max (.finite r) (.finite 0)) (max (.finite (-r)) (.finite 0))
          rw [extReal_max_finite, extReal_max_finite, extReal_max_finite]
          congr 1
          by_cases hr : 0 ≤ r
          · rw [abs_of_nonneg hr, max_eq_left hr, max_eq_right (by linarith : -r ≤ 0), max_eq_left hr]
          · have hlt : r < 0 := not_le.mp hr
            rw [abs_of_neg hlt, max_eq_right (le_of_lt hlt), max_eq_left (by linarith : (0 : ℝ) ≤ -r),
              max_eq_right (by linarith : (0 : ℝ) ≤ -r)]
      rw [heq]; exact (hmax_min hp hn).1
    exact ⟨hp, hn, ha⟩
  -- Sup, inf, limsup, liminf
  have hsup : ∀ f : ℕ → X → TINT_DEF_00015_ExtReal,
      (∀ n, TINT_DEF_00059_IsDaniellMeasurable D (f n)) →
      TINT_DEF_00059_IsDaniellMeasurable D (extSeqSup f) := by
    intro f hf g hg hgnn
    have hFm_meas : ∀ m, TINT_DEF_00059_IsDaniellMeasurable D (finMaxExt f m) := by
      intro m
      induction m with
      | zero => exact hf 0
      | succ m ih => exact (hmax_min ih (hf (m + 1))).1
    let seq : ℕ → X → TINT_DEF_00015_ExtReal :=
      fun m x => TINT_DEF_00059_extMid (-g x) (finMaxExt f m x) (g x)
    have hseq_mem : ∀ m, seq m ∈ TINT_DEF_00058_DaniellL1 D := fun m => hFm_meas m g hg hgnn
    have hseq_inc : ∀ m x, seq m x ≤ seq (m + 1) x := fun m x =>
      extMid_mono_mid (finMaxExt_mono f m x)
    have hseq_le_g : ∀ m x, seq m x ≤ g x := fun m x => by
      unfold seq TINT_DEF_00059_extMid
      refine max_le (min_le_right _ _) ?_
      have hneg : -g x ≤ TINT_DEF_00015_ExtReal.finite 0 := by
        have := TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr (hgnn x); simpa using this
      exact le_trans hneg (hgnn x)
    have hbd : ∀ m, TINT_DEF_00058_daniellIntegral D (seq m) ≤
        TINT_DEF_00058_daniellIntegral D g := fun m =>
      daniell_mono_of_all (hseq_mem m) hg (hseq_le_g m)
    exact (hmct seq (fun x => TINT_DEF_00059_extMid (-g x) (extSeqSup f x) (g x))
      hseq_mem
      (fun m => daniell_ae_of_all D (hseq_inc m))
      (daniell_ae_of_all D fun x => (extMid_finMax_sup f g x).symm)
      ⟨TINT_DEF_00058_daniellIntegral D g, hbd⟩).1
  have hinf : ∀ f : ℕ → X → TINT_DEF_00015_ExtReal,
      (∀ n, TINT_DEF_00059_IsDaniellMeasurable D (f n)) →
      TINT_DEF_00059_IsDaniellMeasurable D (extSeqInf f) := by
    intro f hf
    have heq : extSeqInf f = fun x => -(extSeqSup (fun k y => -(f k y)) x) := by
      funext x
      unfold extSeqInf extSeqSup TINT_PRO_00023_extInf
      congr 2; ext z; simp only [Set.mem_setOf_eq, Set.mem_range]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk, TINT_DEF_00015_ExtReal.neg_neg]⟩
      · rintro ⟨k, rfl⟩; exact ⟨k, (TINT_DEF_00015_ExtReal.neg_neg (f k x)).symm⟩
    rw [heq]; exact hneg_m (hsup (fun k y => -(f k y)) fun k => hneg_m (hf k))
  refine ⟨hconst, hL1, hsmul, hmax_min, hparts, fun f hf => ?_⟩
  refine ⟨hsup f hf, hinf f hf, ?_, ?_⟩
  · exact hinf (fun m x => extSeqSup (fun k y => f (m + k) y) x)
      fun m => hsup (fun k y => f (m + k) y) fun k => hf (m + k)
  · exact hsup (fun m x => extSeqInf (fun k y => f (m + k) y) x)
      fun m => hinf (fun k y => f (m + k) y) fun k => hf (m + k)

/-! ### `TINT-THM-00082` (§15.5.3, `AC_omega`): Teorema de representación de Daniell–Stone -/

/-- `σ`-álgebra `ℳ_I` de los conjuntos `I`-medibles de Daniell–Stone. -/
def TINT_THM_00082_daniellSigma {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (hS : TINT_DEF_00059_SatisfiesStone D.lattice) : TINT_DEF_00017_SigmaAlgebra X where
  sets := TINT_DEF_00059_daniellMeasurableSets D
  univ_mem := by
    have heq : extIndicator (Set.univ : Set X) = fun _ => .finite 1 := by
      funext x; simp [extIndicator, TINT_DEF_00024_indicator]
    change TINT_DEF_00059_IsDaniellMeasurable D (extIndicator Set.univ)
    rw [heq]
    exact (TINT_LEM_00022_measurable_stability D hS).1 1
  compl_mem := by
    intro E hE g hg hgnn
    have hher := TINT_LEM_00022_stone_hereditary D hS
    have hg1 : (fun x => min (g x) (.finite 1)) ∈ TINT_DEF_00058_DaniellL1 D :=
      hher.2.2.1 g hg 1 zero_lt_one
    have hg1_nn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ min (g x) (.finite 1) := fun x =>
      le_min (hgnn x) (by show (0 : ℝ) ≤ 1; norm_num)
    have hE1 : (fun x => min (extIndicator E x) (min (g x) (.finite 1))) ∈
        TINT_DEF_00058_DaniellL1 D := by
      have hmid := hE _ hg1 hg1_nn
      have heq : (fun x => min (extIndicator E x) (min (g x) (.finite 1))) =
          (fun x => TINT_DEF_00059_extMid (-min (g x) (.finite 1)) (extIndicator E x)
            (min (g x) (.finite 1))) := by
        funext x; exact (extMid_of_nonneg (extIndicator_nonneg E x) (hg1_nn x)).symm
      rwa [heq]
    have hsub := (daniell_sub_mem hg1 hE1).1
    have heq : (fun x => TINT_DEF_00059_extMid (-g x) (extIndicator Eᶜ x) (g x)) =
        TINT_DEF_00028_l1Sub (fun x => min (g x) (.finite 1))
          (fun x => min (extIndicator E x) (min (g x) (.finite 1))) := by
      funext x
      rw [extMid_of_nonneg (extIndicator_nonneg Eᶜ x) (hgnn x)]
      unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add
      dsimp only
      have hgx_nn := hgnn x
      cases hgx : g x with
      | negInf => rw [hgx] at hgx_nn; exact False.elim hgx_nn
      | posInf =>
        rw [extReal_min_posInf]
        by_cases hx : x ∈ E
        · have h1 : extIndicator E x = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
          have h2 : extIndicator Eᶜ x = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
          rw [h1, h2, min_eq_left (TINT_DEF_00015_ExtReal.le_posInf _), min_self]
          show TINT_DEF_00015_ExtReal.finite 0 = .finite (1 + -1); ring_nf
        · have h1 : extIndicator E x = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
          have h2 : extIndicator Eᶜ x = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
          rw [h1, h2, min_eq_left (TINT_DEF_00015_ExtReal.le_posInf _),
            min_eq_left (show TINT_DEF_00015_ExtReal.finite 0 ≤ .finite 1 by show (0 : ℝ) ≤ 1; norm_num)]
          show TINT_DEF_00015_ExtReal.finite 1 = .finite (1 + -0); ring_nf
      | finite r =>
        have hr : 0 ≤ r := by rw [hgx] at hgx_nn; exact hgx_nn
        rw [extReal_min_finite]
        by_cases hx : x ∈ E
        · have h1 : extIndicator E x = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
          have h2 : extIndicator Eᶜ x = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
          rw [h1, h2, extReal_min_finite, extReal_min_finite, min_eq_left hr,
            min_eq_right (min_le_right r 1)]
          show TINT_DEF_00015_ExtReal.finite 0 = .finite (min r 1 + -min r 1); ring_nf
        · have h1 : extIndicator E x = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
          have h2 : extIndicator Eᶜ x = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
          rw [h1, h2, extReal_min_finite, extReal_min_finite,
            min_eq_left (le_min hr zero_le_one), min_comm 1 r]
          show TINT_DEF_00015_ExtReal.finite (min r 1) = .finite (min r 1 + -0); ring_nf
    rwa [heq]
  iUnion_mem := by
    intro E hE
    have hsup := (TINT_LEM_00022_measurable_stability D hS).2.2.2.2.2
      (fun k => extIndicator (E k)) hE
    have heq : extIndicator (⋃ k, E k) = extSeqSup (fun k => extIndicator (E k)) := by
      funext x
      by_cases hx : x ∈ ⋃ k, E k
      · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
        have h1 : extIndicator (⋃ j, E j) x = .finite 1 := by
          simp [extIndicator, TINT_DEF_00024_indicator, hx]
        rw [h1]
        refine le_antisymm ?_ ?_
        · have hk : extIndicator (E k) x = .finite 1 := by
            simp [extIndicator, TINT_DEF_00024_indicator, hxk]
          rw [← hk]; exact le_extSup' (A := Set.range fun j => extIndicator (E j) x) ⟨k, rfl⟩
        · refine extSup_le' ?_; rintro _ ⟨j, rfl⟩; exact extIndicator_le_one (E j) x
      · have h0 : extIndicator (⋃ j, E j) x = .finite 0 := by
          simp [extIndicator, TINT_DEF_00024_indicator, hx]
        rw [h0]
        have hall : ∀ j, extIndicator (E j) x = .finite 0 := fun j => by
          have hj : x ∉ E j := fun h => hx (Set.mem_iUnion.mpr ⟨j, h⟩)
          simp [extIndicator, TINT_DEF_00024_indicator, hj]
        refine le_antisymm ?_ ?_
        · rw [← hall 0]; exact le_extSup' (A := Set.range fun j => extIndicator (E j) x) ⟨0, rfl⟩
        · refine extSup_le' ?_; rintro _ ⟨j, rfl⟩; dsimp only; rw [hall j]
    change TINT_DEF_00059_IsDaniellMeasurable D (extIndicator (⋃ k, E k))
    rw [heq]; exact hsup.1

/-- Medida `μ_I` de Daniell–Stone sobre `(X, ℳ_I)`. -/
noncomputable def TINT_THM_00082_daniellMeasureObj {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) (hS : TINT_DEF_00059_SatisfiesStone D.lattice) :
    TINT_DEF_00020_Measure (TINT_THM_00082_daniellSigma D hS) where
  toFun := TINT_DEF_00059_daniellMeasure D
  empty := by
    have h0E : extIndicator (∅ : Set X) = fun _ => .finite 0 := by
      funext x; simp [extIndicator, TINT_DEF_00024_indicator]
    have hmem : TINT_DEF_00059_IsDaniellIntegrableSet D ∅ := by
      unfold TINT_DEF_00059_IsDaniellIntegrableSet; rw [h0E]; exact daniell_zero_mem D
    unfold TINT_DEF_00059_daniellMeasure
    rw [if_pos hmem, h0E, daniell_zero_integral D, ofReal_of_nonneg le_rfl]; rfl
  iUnion_disjoint := by
    intro E hE hdisj
    have hmct2 := (TINT_THM_00081_daniell_mct D).2
    by_cases hex : ∃ k₀, ¬ TINT_DEF_00059_IsDaniellIntegrableSet D (E k₀)
    · obtain ⟨k₀, hk₀⟩ := hex
      have hU_not : ¬ TINT_DEF_00059_IsDaniellIntegrableSet D (⋃ k, E k) := by
        intro hU
        have hEk0_eq : extIndicator (E k₀) =
            fun x => TINT_DEF_00059_extMid (-extIndicator (⋃ k, E k) x)
              (extIndicator (E k₀) x) (extIndicator (⋃ k, E k) x) := by
          funext x
          rw [extMid_of_nonneg (extIndicator_nonneg _ x) (extIndicator_nonneg _ x)]
          by_cases hx : x ∈ E k₀
          · have hxU : x ∈ ⋃ k, E k := Set.mem_iUnion.mpr ⟨k₀, hx⟩
            simp [extIndicator, TINT_DEF_00024_indicator, hx, hxU]
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx]
            exact (min_eq_left (extIndicator_nonneg (⋃ k, E k) x)).symm
        apply hk₀
        unfold TINT_DEF_00059_IsDaniellIntegrableSet
        rw [hEk0_eq]
        exact hE k₀ _ hU (extIndicator_nonneg _)
      have hL : TINT_DEF_00059_daniellMeasure D (⋃ k, E k) = posInf := by
        unfold TINT_DEF_00059_daniellMeasure; rw [if_neg hU_not]
      have hR : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00059_daniellMeasure D (E k)) = posInf := by
        refine le_antisymm (le_posInf _) ?_
        have hk0_val : TINT_DEF_00059_daniellMeasure D (E k₀) = posInf := by
          unfold TINT_DEF_00059_daniellMeasure; rw [if_neg hk₀]
        rw [← hk0_val]
        exact TINT_DEF_00016_term_le_extSeries (fun k => TINT_DEF_00059_daniellMeasure D (E k)) k₀
      rw [hL, hR]
    · push Not at hex
      -- Todos los `E k` son `I`-integrables
      have hval_k : ∀ k, TINT_DEF_00059_daniellMeasure D (E k) =
          ofReal (TINT_DEF_00058_daniellIntegral D (extIndicator (E k))) := fun k => by
        unfold TINT_DEF_00059_daniellMeasure; rw [if_pos (hex k)]
      have hnn_k : ∀ k, 0 ≤ TINT_DEF_00058_daniellIntegral D (extIndicator (E k)) := fun k =>
        daniell_integral_nonneg (hex k) (extIndicator_nonneg (E k))
      have hser_eq : extSeriesNN (fun k x => extPos (extIndicator (E k)) x) =
          extIndicator (⋃ k, E k) := by
        funext x
        have hpos_ind : ∀ k, extPos (extIndicator (E k)) x = extIndicator (E k) x := fun k =>
          max_eq_left (extIndicator_nonneg (E k) x)
        have hpart : ∀ m, partialSumExt (fun k => extPos (extIndicator (E k)) x) m =
            .finite (∑ k ∈ Finset.range m, TINT_DEF_00024_indicator (E k) x) := by
          intro m
          induction m with
          | zero => simp [partialSumExt]
          | succ m ih =>
            simp only [partialSumExt, ih, hpos_ind m, extIndicator, extAddD_finite,
              Finset.sum_range_succ]
        by_cases hx : x ∈ ⋃ k, E k
        · obtain ⟨k₀, hxk₀⟩ := Set.mem_iUnion.mp hx
          have h1 : extIndicator (⋃ k, E k) x = .finite 1 := by
            simp [extIndicator, TINT_DEF_00024_indicator, hx]
          rw [h1]
          have hsum_le1 : ∀ m, ∑ k ∈ Finset.range m, TINT_DEF_00024_indicator (E k) x ≤ 1 := by
            intro m
            by_cases hm : k₀ < m
            · rw [Finset.sum_eq_single k₀]
              · simp [TINT_DEF_00024_indicator, hxk₀]
              · intro k _ hne
                have hnot : x ∉ E k := fun hxk =>
                  Set.disjoint_left.mp (hdisj hne) hxk hxk₀
                simp [TINT_DEF_00024_indicator, hnot]
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hm))
            · have h0 : ∑ k ∈ Finset.range m, TINT_DEF_00024_indicator (E k) x = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hne : k ≠ k₀ := by have := Finset.mem_range.mp hk; omega
                have hnot : x ∉ E k := fun hxk =>
                  Set.disjoint_left.mp (hdisj hne) hxk hxk₀
                simp [TINT_DEF_00024_indicator, hnot]
              rw [h0]; exact zero_le_one
          have hsum_at : ∑ k ∈ Finset.range (k₀ + 1), TINT_DEF_00024_indicator (E k) x = 1 := by
            rw [Finset.sum_eq_single k₀]
            · simp [TINT_DEF_00024_indicator, hxk₀]
            · intro k _ hne
              have hnot : x ∉ E k := fun hxk =>
                Set.disjoint_left.mp (hdisj hne) hxk hxk₀
              simp [TINT_DEF_00024_indicator, hnot]
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k₀)))
          refine le_antisymm ?_ ?_
          · refine extSup_le' ?_
            rintro _ ⟨m, rfl⟩
            dsimp only; rw [hpart m]; exact hsum_le1 m
          · have hk : partialSumExt (fun k => extPos (extIndicator (E k)) x) (k₀ + 1) = .finite 1 := by
              rw [hpart (k₀ + 1), hsum_at]
            rw [← hk]
            exact le_extSup' (A := Set.range fun m => partialSumExt (fun k => extPos (extIndicator (E k)) x) m) ⟨k₀ + 1, rfl⟩
        · have h0 : extIndicator (⋃ k, E k) x = .finite 0 := by
            simp [extIndicator, TINT_DEF_00024_indicator, hx]
          rw [h0]
          have hsum0 : ∀ m, partialSumExt (fun k => extPos (extIndicator (E k)) x) m = .finite 0 := by
            intro m; rw [hpart m]
            congr 1
            refine Finset.sum_eq_zero fun k _ => ?_
            have hnot : x ∉ E k := fun hxk => hx (Set.mem_iUnion.mpr ⟨k, hxk⟩)
            simp [TINT_DEF_00024_indicator, hnot]
          refine le_antisymm ?_ ?_
          · refine extSup_le' ?_; rintro _ ⟨m, rfl⟩; dsimp only; rw [hsum0 m]
          · rw [← hsum0 0]
            exact le_extSup' (A := Set.range fun m => partialSumExt (fun k => extPos (extIndicator (E k)) x) m) ⟨0, rfl⟩
      by_cases hfin : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00059_daniellMeasure D (E k)) < posInf
      · obtain ⟨S, hS_nn, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
        have hbd : ∀ m : ℕ, ∑ k ∈ Finset.range m,
            TINT_DEF_00058_daniellIntegral D (extIndicator (E k)) ≤ S := by
          intro m
          have hle : ∑ k ∈ Finset.range m, TINT_DEF_00059_daniellMeasure D (E k) ≤
              finite S hS_nn := by
            rw [← hSeq]; exact finset_sum_le_extSeries _ (Finset.range m)
          simp_rw [hval_k] at hle
          rw [sum_finite (Finset.range m) _ (fun k _ => hnn_k k),
            ofReal_of_nonneg (Finset.sum_nonneg fun k _ => hnn_k k)] at hle
          exact hle
        have hres := hmct2 (fun k => extIndicator (E k)) hex
          (fun k => daniell_ae_of_all D (extIndicator_nonneg (E k))) ⟨S, hbd⟩
        rw [hser_eq] at hres
        have hU_mem : TINT_DEF_00059_IsDaniellIntegrableSet D (⋃ k, E k) := hres.1
        unfold TINT_DEF_00059_daniellMeasure
        classical
        rw [if_pos hU_mem]
        have hval_fun : (fun k => if TINT_DEF_00059_IsDaniellIntegrableSet D (E k) then
            ofReal (TINT_DEF_00058_daniellIntegral D (extIndicator (E k))) else posInf) =
            (fun k => ofReal (TINT_DEF_00058_daniellIntegral D (extIndicator (E k)))) :=
          funext fun k => if_pos (hex k)
        rw [hval_fun, extSeries_ofReal_eq_tsum hnn_k hres.2.summable, hres.2.tsum_eq]
      · have hinf : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00059_daniellMeasure D (E k)) = posInf :=
          le_antisymm (le_posInf _) (le_of_not_gt hfin)
        have hU_not : ¬ TINT_DEF_00059_IsDaniellIntegrableSet D (⋃ k, E k) := by
          intro hU
          -- Si `1_U ∈ ℒ¹(I)`, entonces `∑_{k < m} Î(1_{E_k}) ≤ Î(1_U)` para todo `m`
          have hfin_sum : ∀ m : ℕ,
              TINT_DEF_00016_partialSum (fun k => TINT_DEF_00059_daniellMeasure D (E k)) m ≤
                ofReal (TINT_DEF_00058_daniellIntegral D (extIndicator (⋃ k, E k))) := by
            intro m
            unfold TINT_DEF_00016_partialSum
            simp_rw [hval_k]
            rw [sum_finite (Finset.range (m + 1)) _ (fun k _ => hnn_k k)]
            -- Inducción para `∑_{k < N} 1_{E_k} ∈ ℒ¹(I)` con integral `∑ Î(1_{E_k})`
            have hfin_add : ∀ N : ℕ,
                (fun x => TINT_DEF_00015_ExtReal.finite
                  (∑ k ∈ Finset.range N, TINT_DEF_00024_indicator (E k) x)) ∈
                  TINT_DEF_00058_DaniellL1 D ∧
                TINT_DEF_00058_daniellIntegral D
                  (fun x => TINT_DEF_00015_ExtReal.finite
                    (∑ k ∈ Finset.range N, TINT_DEF_00024_indicator (E k) x)) =
                  ∑ k ∈ Finset.range N, TINT_DEF_00058_daniellIntegral D (extIndicator (E k)) := by
              intro N
              induction N with
              | zero =>
                simpa using ⟨daniell_zero_mem D, daniell_zero_integral D⟩
              | succ N ih =>
                have ha := daniell_add_mem ih.1 (hex N)
                have heq : (fun x => TINT_DEF_00015_ExtReal.finite
                    (∑ k ∈ Finset.range (N + 1), TINT_DEF_00024_indicator (E k) x)) =
                    TINT_DEF_00028_l1Add
                      (fun x => .finite (∑ k ∈ Finset.range N, TINT_DEF_00024_indicator (E k) x))
                      (extIndicator (E N)) := by
                  funext x
                  unfold TINT_DEF_00028_l1Add extIndicator
                  rw [Finset.sum_range_succ]
                rw [heq, Finset.sum_range_succ, ← ih.2]
                exact ha
            have hle_pt : ∀ x,
                TINT_DEF_00015_ExtReal.finite
                  (∑ k ∈ Finset.range (m + 1), TINT_DEF_00024_indicator (E k) x) ≤
                extIndicator (⋃ k, E k) x := by
              intro x
              by_cases hx : x ∈ ⋃ k, E k
              · obtain ⟨k₀, hxk₀⟩ := Set.mem_iUnion.mp hx
                have h1 : extIndicator (⋃ k, E k) x = .finite 1 := by
                  simp [extIndicator, TINT_DEF_00024_indicator, hx]
                rw [h1]
                show ∑ k ∈ Finset.range (m + 1), TINT_DEF_00024_indicator (E k) x ≤ 1
                by_cases hm : k₀ < m + 1
                · rw [Finset.sum_eq_single k₀]
                  · simp [TINT_DEF_00024_indicator, hxk₀]
                  · intro k _ hne
                    have hnot : x ∉ E k := fun hxk =>
                      Set.disjoint_left.mp (hdisj hne) hxk hxk₀
                    simp [TINT_DEF_00024_indicator, hnot]
                  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hm))
                · have h0 : ∑ k ∈ Finset.range (m + 1), TINT_DEF_00024_indicator (E k) x = 0 := by
                    refine Finset.sum_eq_zero fun k hk => ?_
                    have hne : k ≠ k₀ := by have := Finset.mem_range.mp hk; omega
                    have hnot : x ∉ E k := fun hxk =>
                      Set.disjoint_left.mp (hdisj hne) hxk hxk₀
                    simp [TINT_DEF_00024_indicator, hnot]
                  rw [h0]; exact zero_le_one
              · have h0 : extIndicator (⋃ k, E k) x = .finite 0 := by
                  simp [extIndicator, TINT_DEF_00024_indicator, hx]
                rw [h0]
                have hs0 : ∑ k ∈ Finset.range (m + 1), TINT_DEF_00024_indicator (E k) x = 0 := by
                  refine Finset.sum_eq_zero fun k _ => ?_
                  have hnot : x ∉ E k := fun hxk => hx (Set.mem_iUnion.mpr ⟨k, hxk⟩)
                  simp [TINT_DEF_00024_indicator, hnot]
                rw [hs0]
            have hle_r := daniell_mono_of_all (hfin_add (m + 1)).1 hU hle_pt
            rw [(hfin_add (m + 1)).2] at hle_r
            rw [ofReal_of_nonneg (Finset.sum_nonneg fun k _ => hnn_k k),
              ofReal_of_nonneg (daniell_integral_nonneg hU (extIndicator_nonneg _))]
            exact hle_r
          have hser_le : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00059_daniellMeasure D (E k)) ≤
              ofReal (TINT_DEF_00058_daniellIntegral D (extIndicator (⋃ k, E k))) := by
            refine nnSup_le ?_
            rintro _ ⟨m, rfl⟩
            exact hfin_sum m
          rw [hinf] at hser_le
          exact not_lt_of_ge hser_le (ofReal_lt_posInf _)
        have hL : TINT_DEF_00059_daniellMeasure D (⋃ k, E k) = posInf := by
          unfold TINT_DEF_00059_daniellMeasure; rw [if_neg hU_not]
        rw [hL, hinf]

/-- `TINT-THM-00082` (Parte 1, `AC_omega`): `ℳ_I` es una `σ`-álgebra, `μ_I` es una medida
completa sobre `(X, ℳ_I)` cuyos conjuntos nulos coinciden exactamente con los conjuntos
`I`-nulos. -/
theorem TINT_THM_00082_daniell_stone_measure {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) (hS : TINT_DEF_00059_SatisfiesStone D.lattice) :
    (TINT_THM_00082_daniellSigma D hS).sets = TINT_DEF_00059_daniellMeasurableSets D ∧
    (∀ E, TINT_THM_00082_daniellMeasureObj D hS E = TINT_DEF_00059_daniellMeasure D E) ∧
    TINT_DEF_00020_IsComplete (TINT_THM_00082_daniellMeasureObj D hS) ∧
    (∀ N : Set X,
      (N ∈ (TINT_THM_00082_daniellSigma D hS).sets ∧
        TINT_THM_00082_daniellMeasureObj D hS N = 0) ↔
      TINT_DEF_00058_IsDaniellNull D N) := by
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have hstab := TINT_LEM_00022_measurable_stability D hS
  have hnull_iff : ∀ N : Set X,
      (N ∈ (TINT_THM_00082_daniellSigma D hS).sets ∧
        TINT_THM_00082_daniellMeasureObj D hS N = 0) ↔
      TINT_DEF_00058_IsDaniellNull D N := by
    intro N
    constructor
    · rintro ⟨_, hμ0⟩
      change TINT_DEF_00059_daniellMeasure D N = 0 at hμ0
      unfold TINT_DEF_00059_daniellMeasure at hμ0
      by_cases hI : TINT_DEF_00059_IsDaniellIntegrableSet D N
      · rw [if_pos hI] at hμ0
        have hnn := daniell_integral_nonneg hI (extIndicator_nonneg N)
        rw [ofReal_of_nonneg hnn] at hμ0
        have hr0 : TINT_DEF_00058_daniellIntegral D (extIndicator N) = 0 := finite.inj hμ0
        unfold TINT_DEF_00058_IsDaniellNull
        rw [(upperIntegral_eq_daniellIntegral hI).1, hr0]
      · rw [if_neg hI] at hμ0
        exact False.elim (ne_of_gt (finite_lt_posInf 0 le_rfl) hμ0)
    · intro hN
      have h0_le_lo : TINT_DEF_00015_ExtReal.finite 0 ≤
          TINT_DEF_00058_lowerIntegral D (extIndicator N) := by
        have h0lo := (upperIntegral_eq_daniellIntegral (daniell_zero_mem D)).2
        rw [daniell_zero_integral D] at h0lo
        rw [← h0lo]
        exact (hp68.2.2.1 (extIndicator_nonneg N)).2
      have hlo_le_0 : TINT_DEF_00058_lowerIntegral D (extIndicator N) ≤ .finite 0 := by
        rw [← hN]; exact hp68.2.1 _
      have hI : TINT_DEF_00059_IsDaniellIntegrableSet D N :=
        ⟨0, le_antisymm hlo_le_0 h0_le_lo, hN⟩
      have hval0 : TINT_DEF_00058_daniellIntegral D (extIndicator N) = 0 := by
        unfold TINT_DEF_00058_daniellIntegral; rw [hN]; rfl
      refine ⟨hstab.2.1 (extIndicator N) hI, ?_⟩
      change TINT_DEF_00059_daniellMeasure D N = 0
      unfold TINT_DEF_00059_daniellMeasure
      rw [if_pos hI, hval0, ofReal_of_nonneg le_rfl]; rfl
  refine ⟨rfl, fun _ => rfl, ?_, hnull_iff⟩
  intro N hN hμN A hAN
  have hNn : TINT_DEF_00058_IsDaniellNull D N := (hnull_iff N).mp ⟨hN, hμN⟩
  have hAn : TINT_DEF_00058_IsDaniellNull D A := hp68.2.2.2.2.2.2.1.2.1 hAN hNn
  exact ((hnull_iff A).mpr hAn).1

/-- `TINT-THM-00082` (Parte 2, `AC_omega`): Una función `f : X → ℝ̄` es `I`-medible si y solo si
es `ℳ_I`-medible (`TINT_DEF_00023_ExtMeasurable`). -/
theorem TINT_THM_00082_measurable_equiv {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) (hS : TINT_DEF_00059_SatisfiesStone D.lattice)
    (f : X → TINT_DEF_00015_ExtReal) :
    TINT_DEF_00059_IsDaniellMeasurable D f ↔
      TINT_DEF_00023_ExtMeasurable (TINT_THM_00082_daniellSigma D hS) f := by
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hmct := (TINT_THM_00081_daniell_mct D).1
  constructor
  · intro hf t g hg hgnn
    -- Para cada `m : ℕ`, `A_m := { g > 1/(m+1) }` es `I`-integrable
    let A : ℕ → Set X := fun m => { x | TINT_DEF_00015_ExtReal.finite (1 / ((m : ℝ) + 1)) < g x }
    have hA_int : ∀ m, TINT_DEF_00059_IsDaniellIntegrableSet D (A m) := fun m =>
      (TINT_LEM_00022_superlevel_integrable D hS hg hgnn (by positivity)).2.2.2.1
    -- Paso 1: para cada `m`, `A_m ∩ { f > t }` es `I`-integrable
    have hAm_ft : ∀ m, TINT_DEF_00059_IsDaniellIntegrableSet D
        (A m ∩ { x | TINT_DEF_00015_ExtReal.finite t < f x }) := by
      intro m
      let w : X → TINT_DEF_00015_ExtReal := extIndicator (A m)
      have hw : w ∈ TINT_DEF_00058_DaniellL1 D := hA_int m
      let M : ℝ := |t| + 1
      have hMpos : 0 < M := by positivity
      have hMw : (fun x => extSmul M (w x)) ∈ TINT_DEF_00058_DaniellL1 D :=
        (daniell_smul_mem hw M).1
      have hMw_nn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ extSmul M (w x) := fun x => by
        dsimp only [w, extIndicator]; rw [extSmul_finite]
        exact mul_nonneg (le_of_lt hMpos) (by unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num)
      let ftilde : X → TINT_DEF_00015_ExtReal :=
        fun x => TINT_DEF_00059_extMid (-extSmul M (w x)) (f x) (extSmul M (w x))
      have hftilde : ftilde ∈ TINT_DEF_00058_DaniellL1 D := hf _ hMw hMw_nn
      have htw : (fun x => extSmul t (w x)) ∈ TINT_DEF_00058_DaniellL1 D :=
        (daniell_smul_mem hw t).1
      let r : X → TINT_DEF_00015_ExtReal :=
        extPos (TINT_DEF_00028_l1Sub ftilde (fun x => extSmul t (w x)))
      have hr_mem : r ∈ TINT_DEF_00058_DaniellL1 D :=
        (h80.2.2.1 1 1 (daniell_sub_mem hftilde htw).1 (daniell_sub_mem hftilde htw).1).1
      -- Verificamos `{ r > 0 } = A m ∩ { f > t }` puntualmente
      have hr_pos_iff : ∀ x, TINT_DEF_00015_ExtReal.finite 0 < r x ↔
          x ∈ A m ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y } := by
        intro x
        by_cases hxA : x ∈ A m
        · have hwx : w x = .finite 1 := by simp [w, extIndicator, TINT_DEF_00024_indicator, hxA]
          have hMwx : extSmul M (w x) = .finite M := by rw [hwx, extSmul_finite, mul_one]
          have htwx : extSmul t (w x) = .finite t := by rw [hwx, extSmul_finite, mul_one]
          have hft_val : ftilde x = TINT_DEF_00059_extMid (.finite (-M)) (f x) (.finite M) := by
            dsimp only [ftilde]; rw [hMwx]; rfl
          have hltM : -M < t := by have := neg_abs_le t; dsimp only [M]; linarith
          have htltM : t < M := by have := le_abs_self t; dsimp only [M]; linarith
          cases hfx : f x with
          | negInf =>
            have h1 : ftilde x = .finite (-M) := by
              rw [hft_val, hfx]
              unfold TINT_DEF_00059_extMid
              rw [min_eq_left (TINT_DEF_00015_ExtReal.negInf_le _),
                max_eq_right (TINT_DEF_00015_ExtReal.negInf_le _)]
            have hr0 : r x = .finite 0 := by
              unfold r extPos TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add
              dsimp only; rw [h1, htwx]
              show max (TINT_DEF_00015_ExtReal.finite (-M + -t)) (.finite 0) = .finite 0
              rw [extReal_max_finite]
              exact congrArg TINT_DEF_00015_ExtReal.finite (max_eq_right (by linarith))
            rw [hr0]; simp [hxA, hfx]
          | posInf =>
            have h1 : ftilde x = .finite M := by
              rw [hft_val, hfx]
              unfold TINT_DEF_00059_extMid
              rw [min_eq_right (TINT_DEF_00015_ExtReal.le_posInf _),
                max_eq_left (show TINT_DEF_00015_ExtReal.finite (-M) ≤ .finite M by show -M ≤ M; linarith)]
            have hrp : r x = .finite (M - t) := by
              unfold r extPos TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add
              dsimp only; rw [h1, htwx]
              show max (TINT_DEF_00015_ExtReal.finite (M + -t)) (.finite 0) = .finite (M - t)
              rw [extReal_max_finite]
              congr 1; rw [max_eq_left (by linarith)]; ring
            rw [hrp]
            have hpos : (0 : ℝ) < M - t := sub_pos.mpr htltM
            simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hxA, true_and, hfx]
            exact ⟨fun _ => trivial, fun _ => hpos⟩
          | finite s =>
            have h1 : ftilde x = .finite (max (min s M) (-M)) := by
              rw [hft_val, hfx]
              unfold TINT_DEF_00059_extMid
              rw [extReal_min_finite, extReal_max_finite]
            have hrp : r x = .finite (max (max (min s M) (-M) - t) 0) := by
              unfold r extPos TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add
              dsimp only; rw [h1, htwx]
              show max (TINT_DEF_00015_ExtReal.finite (max (min s M) (-M) + -t)) (.finite 0) = _
              rw [extReal_max_finite]
              congr 1
            rw [hrp]
            simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hxA, true_and, hfx,
              TINT_DEF_00015_ExtReal.finite_lt_finite]
            rw [lt_max_iff]; simp only [lt_self_iff_false, or_false, sub_pos, lt_max_iff]
            constructor
            · rintro (h | h)
              · exact (lt_min_iff.mp h).1
              · linarith
            · intro hts
              left; exact lt_min hts htltM
        · have hwx : w x = .finite 0 := by simp [w, extIndicator, TINT_DEF_00024_indicator, hxA]
          have hMwx : extSmul M (w x) = .finite 0 := by rw [hwx, extSmul_finite, mul_zero]
          have htwx : extSmul t (w x) = .finite 0 := by rw [hwx, extSmul_finite, mul_zero]
          have hft0 : ftilde x = .finite 0 := by
            dsimp only [ftilde]; rw [hMwx]
            unfold TINT_DEF_00059_extMid
            have hz : -(TINT_DEF_00015_ExtReal.finite 0) = .finite 0 := by
              show TINT_DEF_00015_ExtReal.finite (-0) = .finite 0; simp
            rw [hz]
            rcases le_total (f x) (.finite 0) with h | h
            · rw [min_eq_left h, max_eq_right h]
            · rw [min_eq_right h, max_eq_left le_rfl]
          have hr0 : r x = .finite 0 := by
            unfold r extPos TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add
            dsimp only; rw [hft0, htwx]
            show max (TINT_DEF_00015_ExtReal.finite (0 + -0)) (.finite 0) = .finite 0
            simp
          rw [hr0]; simp [hxA]
      -- `q_k := min ((k+1) • r) w ↑ 1_{A_m ∩ {f > t}}`
      let q : ℕ → X → TINT_DEF_00015_ExtReal :=
        fun k x => min (extSmul ((k : ℝ) + 1) (r x)) (w x)
      have hq_mem : ∀ k, q k ∈ TINT_DEF_00058_DaniellL1 D := fun k =>
        (h80.2.2.1 1 1 (daniell_smul_mem hr_mem ((k : ℝ) + 1)).1 hw).2.2.2.2.2.2.2.1
      have hr_nn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ r x := fun x => le_max_right _ _
      have hq_inc : ∀ k x, q k x ≤ q (k + 1) x := fun k x => by
        refine min_le_min_right _ ?_
        cases hrx : r x with
        | negInf => have := hr_nn x; rw [hrx] at this; exact False.elim this
        | posInf => rw [extSmul_posInf (by positivity), extSmul_posInf (by positivity)]
        | finite s =>
          have hs : 0 ≤ s := by have := hr_nn x; rw [hrx] at this; exact this
          rw [extSmul_finite, extSmul_finite]
          exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hs
      have hq_sup : ∀ x, TINT_PRO_00023_extSup (Set.range fun k => q k x) =
          extIndicator (A m ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y }) x := by
        intro x
        by_cases hx : x ∈ A m ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y }
        · have hwx : w x = .finite 1 := by simp [w, extIndicator, TINT_DEF_00024_indicator, hx.1]
          have hind : extIndicator (A m ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y }) x = .finite 1 := by
            simp [extIndicator, TINT_DEF_00024_indicator, hx]
          rw [hind]
          have hrpos := (hr_pos_iff x).mpr hx
          refine le_antisymm ?_ ?_
          · refine extSup_le' ?_; rintro _ ⟨k, rfl⟩; exact hwx ▸ min_le_right _ _
          · cases hrx : r x with
            | negInf => rw [hrx] at hrpos; exact False.elim hrpos
            | posInf =>
              have h0 : q 0 x = .finite 1 := by
                dsimp only [q]; rw [hrx, hwx, extSmul_posInf (by positivity)]
                exact min_eq_right (TINT_DEF_00015_ExtReal.le_posInf _)
              rw [← h0]; exact le_extSup' (A := Set.range fun k => q k x) ⟨0, rfl⟩
            | finite s =>
              rw [hrx] at hrpos
              have hs : 0 < s := hrpos
              obtain ⟨K, hK⟩ := exists_nat_gt (1 / s)
              have hqK : q K x = .finite 1 := by
                dsimp only [q]; rw [hrx, hwx, extSmul_finite, extReal_min_finite]
                have h1 : 1 ≤ ((K : ℝ) + 1) * s := by
                  have := (div_lt_iff₀ hs).mp hK; nlinarith
                exact congrArg TINT_DEF_00015_ExtReal.finite (min_eq_right h1)
              rw [← hqK]; exact le_extSup' (A := Set.range fun k => q k x) ⟨K, rfl⟩
        · have hind : extIndicator (A m ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y }) x = .finite 0 := by
            simp [extIndicator, TINT_DEF_00024_indicator, hx]
          rw [hind]
          have hr0 : r x = .finite 0 :=
            le_antisymm (le_of_not_gt (fun h => hx ((hr_pos_iff x).mp h))) (hr_nn x)
          have hq0 : ∀ k, q k x = .finite 0 := fun k => by
            dsimp only [q]; rw [hr0, extSmul_finite, mul_zero]
            exact min_eq_left (extIndicator_nonneg (A m) x)
          refine le_antisymm ?_ ?_
          · refine extSup_le' ?_; rintro _ ⟨k, rfl⟩; dsimp only; rw [hq0 k]
          · rw [← hq0 0]; exact le_extSup' (A := Set.range fun k => q k x) ⟨0, rfl⟩
      have hq_bd : ∀ k, TINT_DEF_00058_daniellIntegral D (q k) ≤
          TINT_DEF_00058_daniellIntegral D w := fun k =>
        daniell_mono_of_all (hq_mem k) hw fun x => min_le_right _ _
      exact (hmct q (extIndicator (A m ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y })) hq_mem
        (fun k => daniell_ae_of_all D (hq_inc k))
        (daniell_ae_of_all D fun x => (hq_sup x).symm)
        ⟨TINT_DEF_00058_daniellIntegral D w, hq_bd⟩).1
    -- Paso 2: `1_{A_m ∩ {f > t}} ∧ g ↑ 1_{{f > t}} ∧ g`
    let seq : ℕ → X → TINT_DEF_00015_ExtReal :=
      fun m x => min (extIndicator (A m ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y }) x) (g x)
    have hseq_mem : ∀ m, seq m ∈ TINT_DEF_00058_DaniellL1 D := fun m =>
      (h80.2.2.1 1 1 (hAm_ft m) hg).2.2.2.2.2.2.2.1
    have hseq_inc : ∀ m x, seq m x ≤ seq (m + 1) x := fun m x => by
      refine min_le_min_right _ ?_
      unfold extIndicator TINT_DEF_00024_indicator
      by_cases h1 : x ∈ A m ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y }
      · have h2 : x ∈ A (m + 1) ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y } := by
          refine ⟨lt_trans (b := TINT_DEF_00015_ExtReal.finite (1 / ((m : ℝ) + 1))) ?_ h1.1, h1.2⟩
          show (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) < 1 / ((m : ℝ) + 1)
          exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
        simp [h1, h2]
      · rw [if_neg h1]; split_ifs <;> show (0 : ℝ) ≤ _ <;> norm_num
    have hseq_sup : ∀ x, TINT_PRO_00023_extSup (Set.range fun m => seq m x) =
        TINT_DEF_00059_extMid (-g x) (extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y } x) (g x) := by
      intro x
      rw [extMid_of_nonneg (extIndicator_nonneg _ x) (hgnn x)]
      by_cases hft : TINT_DEF_00015_ExtReal.finite t < f x
      · by_cases hg0 : g x = .finite 0
        · have hR : min (extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y } x) (g x) = .finite 0 := by
            rw [hg0]; exact min_eq_right (extIndicator_nonneg _ x)
          rw [hR]
          have hall : ∀ m, seq m x = .finite 0 := fun m => by
            dsimp only [seq]; rw [hg0]; exact min_eq_right (extIndicator_nonneg _ x)
          refine le_antisymm ?_ ?_
          · refine extSup_le' ?_; rintro _ ⟨m, rfl⟩; dsimp only; rw [hall m]
          · rw [← hall 0]; exact le_extSup' (A := Set.range fun m => seq m x) ⟨0, rfl⟩
        · have hgpos : TINT_DEF_00015_ExtReal.finite 0 < g x :=
            lt_of_le_of_ne (hgnn x) (Ne.symm hg0)
          have h1 : extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y } x = .finite 1 := by
            simp [extIndicator, TINT_DEF_00024_indicator, hft]
          rw [h1]
          refine le_antisymm ?_ ?_
          · refine extSup_le' ?_
            rintro _ ⟨m, rfl⟩
            exact min_le_min_right _ (extIndicator_le_one _ x)
          · have hex_m : ∃ m : ℕ, x ∈ A m := by
              cases hgx : g x with
              | negInf => rw [hgx] at hgpos; exact False.elim hgpos
              | posInf => exact ⟨0, by dsimp only [A, Set.mem_setOf_eq]; rw [hgx]; trivial⟩
              | finite r =>
                rw [hgx] at hgpos
                have hrpos : (0 : ℝ) < r := hgpos
                obtain ⟨m, hm⟩ := exists_nat_one_div_lt hrpos
                exact ⟨m, by change TINT_DEF_00015_ExtReal.finite (1 / ((m : ℝ) + 1)) < g x; rw [hgx]; exact hm⟩
            obtain ⟨m, hm⟩ := hex_m
            have hseqm : seq m x = min (.finite 1) (g x) := by
              dsimp only [seq]
              have : extIndicator (A m ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y }) x = .finite 1 := by
                simp [extIndicator, TINT_DEF_00024_indicator, hm, hft]
              rw [this]
            rw [← hseqm]; exact le_extSup' (A := Set.range fun k => seq k x) ⟨m, rfl⟩
      · have h0 : extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y } x = .finite 0 := by
          simp [extIndicator, TINT_DEF_00024_indicator, hft]
        rw [h0, min_eq_left (hgnn x)]
        have hall : ∀ m, seq m x = .finite 0 := fun m => by
          dsimp only [seq]
          have : extIndicator (A m ∩ { y | TINT_DEF_00015_ExtReal.finite t < f y }) x = .finite 0 := by
            simp [extIndicator, TINT_DEF_00024_indicator, hft]
          rw [this, min_eq_left (hgnn x)]
        refine le_antisymm ?_ ?_
        · refine extSup_le' ?_; rintro _ ⟨m, rfl⟩; dsimp only; rw [hall m]
        · rw [← hall 0]; exact le_extSup' (A := Set.range fun k => seq k x) ⟨0, rfl⟩
    have hseq_bd : ∀ m, TINT_DEF_00058_daniellIntegral D (seq m) ≤
        TINT_DEF_00058_daniellIntegral D g := fun m =>
      daniell_mono_of_all (hseq_mem m) hg fun x => min_le_right _ _
    exact (hmct seq
      (fun x => TINT_DEF_00059_extMid (-g x)
        (extIndicator { y | TINT_DEF_00015_ExtReal.finite t < f y } x) (g x))
      hseq_mem
      (fun m => daniell_ae_of_all D (hseq_inc m))
      (daniell_ae_of_all D fun x => (hseq_sup x).symm)
      ⟨TINT_DEF_00058_daniellIntegral D g, hseq_bd⟩).1
  · -- Recíproca: `ℳ_I`-medible ⇒ `I`-medible
    intro hf g hg hgnn
    have hnn_step : ∀ (h : X → TINT_DEF_00015_NNExtReal),
        TINT_DEF_00023_NNMeasurable (TINT_THM_00082_daniellSigma D hS) h →
        (fun x => min (h x).toExtReal (g x)) ∈ TINT_DEF_00058_DaniellL1 D := by
      intro h hh
      let s := TINT_THM_00028_dyadicApprox h hh
      have hs := TINT_THM_00028_simple_approximation h hh
      -- Cada `(s k) ∧ g ∈ ℒ¹(I)` porque `s k = ∑_{c ∈ vals} c · 1_{fiber c}` con fibras disjuntas en `ℳ_I`
      have hsk_mem : ∀ k, (fun x => min ((s k).toNNFun x).toExtReal (g x)) ∈
          TINT_DEF_00058_DaniellL1 D := by
        intro k
        have hterm : ∀ c ∈ (s k).canonicalValues,
            (fun x => min (extSmul c (extIndicator ((s k).fiber c) x)) (g x)) ∈
              TINT_DEF_00058_DaniellL1 D := by
          intro c hc
          have hc_nn := (s k).mem_canonicalValues_nonneg hc
          rcases eq_or_lt_of_le hc_nn with rfl | hcpos
          · have heq : (fun x => min (extSmul 0 (extIndicator ((s k).fiber 0) x)) (g x)) =
                fun _ => .finite 0 := by
              funext x; rw [extSmul_zero, min_eq_left (hgnn x)]
            rw [heq]; exact daniell_zero_mem D
          · have hfib : (s k).fiber c ∈ (TINT_THM_00082_daniellSigma D hS).sets :=
              (s k).fiber_measurable c
            have hgi := (daniell_smul_mem hg c⁻¹).1
            have hgi_nn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ extSmul c⁻¹ (g x) := fun x => by
              cases hgx : g x with
              | negInf => have := hgnn x; rw [hgx] at this; exact False.elim this
              | posInf => rw [extSmul_posInf (inv_pos.mpr hcpos)]; exact TINT_DEF_00015_ExtReal.le_posInf _
              | finite r =>
                have hr : 0 ≤ r := by have := hgnn x; rw [hgx] at this; exact this
                rw [extSmul_finite]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hcpos)) hr
            have hmid := hfib _ hgi hgi_nn
            have hsc := (daniell_smul_mem hmid c).1
            have heq : (fun x => min (extSmul c (extIndicator ((s k).fiber c) x)) (g x)) =
                (fun x => extSmul c (TINT_DEF_00059_extMid (-extSmul c⁻¹ (g x))
                  (extIndicator ((s k).fiber c) x) (extSmul c⁻¹ (g x)))) := by
              funext x
              rw [extMid_of_nonneg (extIndicator_nonneg _ x) (hgi_nn x),
                extSmul_min_of_pos hcpos, extSmul_mul, mul_inv_cancel₀ (ne_of_gt hcpos), extSmul_one]
            rwa [heq]
        -- Suma finita sobre `canonicalValues` (fibras disjuntas, luego `(∑ c 1_{F_c}) ∧ g = ∑ ((c 1_{F_c}) ∧ g)`)
        have hfin_sum : ∀ (S : Finset ℝ), S ⊆ (s k).canonicalValues →
            (fun x => min (TINT_DEF_00015_ExtReal.finite
              (∑ c ∈ S, c * TINT_DEF_00024_indicator ((s k).fiber c) x)) (g x)) ∈
              TINT_DEF_00058_DaniellL1 D := by
          intro S
          classical
          induction S using Finset.induction with
          | empty =>
            intro _
            have heq : (fun x => min (TINT_DEF_00015_ExtReal.finite 0) (g x)) = fun _ => .finite 0 := by
              funext x; exact min_eq_left (hgnn x)
            simpa [heq] using daniell_zero_mem D
          | insert c₀ S hc₀ ih =>
            intro hsub
            have hc₀_mem : c₀ ∈ (s k).canonicalValues := hsub (Finset.mem_insert_self c₀ S)
            have hS_sub : S ⊆ (s k).canonicalValues := fun c hc => hsub (Finset.mem_insert_of_mem hc)
            have h1 := hterm c₀ hc₀_mem
            have h2 := ih hS_sub
            have hadd := (daniell_add_mem h1 h2).1
            -- En cada `x`, a lo sumo uno de `c₀` o un elemento de `S` contiene a `x` en su fibra
            have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
            have hae : TINT_DEF_00058_DaniellAE D
                (fun x =>
                  min (TINT_DEF_00015_ExtReal.finite
                    (∑ c ∈ insert c₀ S, c * TINT_DEF_00024_indicator ((s k).fiber c) x)) (g x) =
                  TINT_DEF_00028_l1Add
                    (fun y => min (extSmul c₀ (extIndicator ((s k).fiber c₀) y)) (g y))
                    (fun y => min (TINT_DEF_00015_ExtReal.finite
                      (∑ c ∈ S, c * TINT_DEF_00024_indicator ((s k).fiber c) y)) (g y)) x) := by
              have hfin_ae := (h80.2.2.1 1 0 hg hg).2.2.2.1
              refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hfin_ae
              by_contra hnot; simp only [Set.mem_setOf_eq, not_not] at hnot
              obtain ⟨rg, hrg⟩ := hnot
              have hrg_nn : 0 ≤ rg := by have := hgnn x; rw [hrg] at this; exact this
              apply hx
              rw [Finset.sum_insert hc₀]
              unfold TINT_DEF_00028_l1Add extIndicator
              dsimp only
              rw [hrg, extSmul_finite, extReal_min_finite, extReal_min_finite, extReal_min_finite]
              by_cases hxc : x ∈ (s k).fiber c₀
              · have hS0 : ∑ c ∈ S, c * TINT_DEF_00024_indicator ((s k).fiber c) x = 0 := by
                  refine Finset.sum_eq_zero fun c hc => ?_
                  have hne : c ≠ c₀ := fun h => hc₀ (h ▸ hc)
                  have hnotf : x ∉ (s k).fiber c := fun hxf => hne (hxf.symm.trans hxc)
                  simp [TINT_DEF_00024_indicator, hnotf]
                rw [hS0, add_zero, min_eq_left hrg_nn]
                show TINT_DEF_00015_ExtReal.finite _ = .finite (_ + 0); rw [add_zero]
              · have hc00 : c₀ * TINT_DEF_00024_indicator ((s k).fiber c₀) x = 0 := by
                  simp [TINT_DEF_00024_indicator, hxc]
                rw [hc00, zero_add, min_eq_left hrg_nn]
                show TINT_DEF_00015_ExtReal.finite _ = .finite (0 + _); rw [zero_add]
            exact (h80.2.1 hadd hae).1
        have heq_sk : (fun x => min ((s k).toNNFun x).toExtReal (g x)) =
            (fun x => min (TINT_DEF_00015_ExtReal.finite
              (∑ c ∈ (s k).canonicalValues, c * TINT_DEF_00024_indicator ((s k).fiber c) x)) (g x)) := by
          funext x
          have hcr := (s k).canonical_repr x
          change min (.finite ((s k) x)) (g x) = _
          rw [hcr]
        rw [heq_sk]; exact hfin_sum (s k).canonicalValues (Finset.Subset.refl _)
      have hsk_inc : ∀ k x, min ((s k).toNNFun x).toExtReal (g x) ≤
          min ((s (k + 1)).toNNFun x).toExtReal (g x) := fun k x =>
        min_le_min_right _ (hs.2.1 k x)
      have hsk_sup : ∀ x,
          TINT_PRO_00023_extSup (Set.range fun k => min ((s k).toNNFun x).toExtReal (g x)) =
          min (h x).toExtReal (g x) := by
        intro x
        refine le_antisymm ?_ ?_
        · refine extSup_le' ?_
          rintro _ ⟨k, rfl⟩
          exact min_le_min_right _ (by
            have hle := hs.2.2.1 k x
            cases hfx : h x with
            | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
            | finite r hr => rw [hfx] at hle; exact hle)
        · by_contra hlt
          have hgt : TINT_PRO_00023_extSup (Set.range fun k => min ((s k).toNNFun x).toExtReal (g x)) <
              min (h x).toExtReal (g x) := lt_of_not_ge hlt
          have hlt_h : TINT_PRO_00023_extSup (Set.range fun k => min ((s k).toNNFun x).toExtReal (g x)) <
              (h x).toExtReal := lt_of_lt_of_le hgt (min_le_left _ _)
          have hlt_g : TINT_PRO_00023_extSup (Set.range fun k => min ((s k).toNNFun x).toExtReal (g x)) <
              g x := lt_of_lt_of_le hgt (min_le_right _ _)
          -- Como `nnSup_k (s k x) = h x`, existe `k` con `L < (s k x)`
          have hL_nn : TINT_DEF_00015_ExtReal.finite 0 ≤
              TINT_PRO_00023_extSup (Set.range fun k => min ((s k).toNNFun x).toExtReal (g x)) := by
            refine le_trans ?_ (le_extSup' (A := Set.range fun k => min ((s k).toNNFun x).toExtReal (g x)) ⟨0, rfl⟩)
            exact le_min (hs.1 0 x) (hgnn x)
          cases hL : TINT_PRO_00023_extSup (Set.range fun k => min ((s k).toNNFun x).toExtReal (g x)) with
          | negInf => rw [hL] at hL_nn; exact False.elim hL_nn
          | posInf => rw [hL] at hlt_h; exact False.elim hlt_h
          | finite L =>
            have hL0 : 0 ≤ L := by rw [hL] at hL_nn; exact hL_nn
            have hL_lt_nn : finite L hL0 < TINT_PRO_00023_nnSup (Set.range fun k => (s k).toNNFun x) := by
              rw [hs.2.2.2.1 x]
              rw [hL] at hlt_h
              cases hfx : h x with
              | posInf => exact finite_lt_posInf _ _
              | finite r hr => rw [hfx] at hlt_h; exact hlt_h
            obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_nnSup hL_lt_nn
            have hk_ext : TINT_DEF_00015_ExtReal.finite L < ((s k).toNNFun x).toExtReal := hk
            have hk_min : TINT_DEF_00015_ExtReal.finite L < min ((s k).toNNFun x).toExtReal (g x) :=
              lt_min hk_ext (hL ▸ hlt_g)
            have hle := le_extSup' (A := Set.range fun j => min ((s j).toNNFun x).toExtReal (g x)) ⟨k, rfl⟩
            rw [hL] at hle
            exact not_lt_of_ge hle hk_min
      have hsk_bd : ∀ k, TINT_DEF_00058_daniellIntegral D (fun x => min ((s k).toNNFun x).toExtReal (g x)) ≤
          TINT_DEF_00058_daniellIntegral D g := fun k =>
        daniell_mono_of_all (hsk_mem k) hg fun x => min_le_right _ _
      exact (hmct (fun k x => min ((s k).toNNFun x).toExtReal (g x))
        (fun x => min (h x).toExtReal (g x))
        hsk_mem
        (fun k => daniell_ae_of_all D (hsk_inc k))
        (daniell_ae_of_all D fun x => (hsk_sup x).symm)
        ⟨TINT_DEF_00058_daniellIntegral D g, hsk_bd⟩).1
    have hpos_m : TINT_DEF_00023_NNMeasurable (TINT_THM_00082_daniellSigma D hS) (fun x => extPosPart (f x)) :=
      (TINT_PRO_00030_algebra _ hf hf).2.2.2.2.1
    have hneg_m : TINT_DEF_00023_NNMeasurable (TINT_THM_00082_daniellSigma D hS) (fun x => extNegPart (f x)) :=
      (TINT_PRO_00030_algebra _ hf hf).2.2.2.2.2.1
    have h1 := hnn_step _ hpos_m
    have h2 := hnn_step _ hneg_m
    have hsub := (daniell_sub_mem h1 h2).1
    have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
    have hfin_ae := (h80.2.2.1 1 0 hg hg).2.2.2.1
    have hae : TINT_DEF_00058_DaniellAE D
        (fun x => TINT_DEF_00059_extMid (-g x) (f x) (g x) =
          TINT_DEF_00028_l1Sub
            (fun y => min (extPosPart (f y)).toExtReal (g y))
            (fun y => min (extNegPart (f y)).toExtReal (g y)) x) := by
      refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hfin_ae
      by_contra hnot; simp only [Set.mem_setOf_eq, not_not] at hnot
      obtain ⟨rg, hrg⟩ := hnot
      have hrg_nn : 0 ≤ rg := by have := hgnn x; rw [hrg] at this; exact this
      apply hx
      unfold TINT_DEF_00059_extMid TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add
      dsimp only; rw [hrg]
      cases hfx : f x with
      | posInf =>
        change max (min TINT_DEF_00015_ExtReal.posInf (.finite rg)) (.finite (-rg)) =
          match min TINT_DEF_00015_ExtReal.posInf (.finite rg),
            -(min (TINT_DEF_00015_ExtReal.finite 0) (.finite rg)) with
          | .finite r, .finite s => .finite (r + s)
          | _, _ => .finite 0
        rw [extReal_min_posInf, extReal_min_finite, min_eq_left hrg_nn, extReal_max_finite,
          max_eq_left (by linarith)]
        show TINT_DEF_00015_ExtReal.finite rg = .finite (rg + -0); ring_nf
      | negInf =>
        change max (min TINT_DEF_00015_ExtReal.negInf (.finite rg)) (.finite (-rg)) =
          match min (TINT_DEF_00015_ExtReal.finite 0) (.finite rg),
            -(min TINT_DEF_00015_ExtReal.posInf (.finite rg)) with
          | .finite r, .finite s => .finite (r + s)
          | _, _ => .finite 0
        rw [extReal_min_negInf, max_eq_right (TINT_DEF_00015_ExtReal.negInf_le _),
          extReal_min_finite, min_eq_left hrg_nn, extReal_min_posInf]
        show TINT_DEF_00015_ExtReal.finite (-rg) = .finite (0 + -rg); ring_nf
      | finite r =>
        rw [extPosPart_eq_max, extNegPart_eq_posPart_neg, extPosPart_eq_max,
          TINT_DEF_00015_ExtReal.neg_finite, TINT_DEF_00015_ExtReal.neg_finite]
        rw [extReal_min_finite, extReal_max_finite, extReal_max_finite,
          extReal_max_finite, extReal_min_finite, extReal_min_finite]
        show TINT_DEF_00015_ExtReal.finite (max (min r rg) (-rg)) =
          .finite (min (max r 0) rg + -min (max (-r) 0) rg)
        congr 1
        by_cases hr : 0 ≤ r
        · have hmr : max (-r) 0 = 0 := max_eq_right (by linarith)
          rw [max_eq_left hr, hmr, min_eq_left hrg_nn,
            max_eq_left (le_trans (by linarith) (le_min hr hrg_nn))]; ring
        · have hlt : r < 0 := not_le.mp hr
          have hr0 : max r 0 = 0 := max_eq_right (le_of_lt hlt)
          have hmr : max (-r) 0 = -r := max_eq_left (by linarith)
          rw [hr0, hmr, min_eq_left hrg_nn,
            min_eq_left (le_trans (le_of_lt hlt) hrg_nn), zero_add]
          by_cases h2 : -r ≤ rg
          · rw [min_eq_left h2, max_eq_left (by linarith)]; ring
          · rw [min_eq_right (le_of_not_ge h2), max_eq_right (by linarith)]
    exact (h80.2.1 hsub hae).1

private lemma nn_single_le_sum {ι : Type*} {s : Finset ι} {f : ι → TINT_DEF_00015_NNExtReal}
    {i : ι} (hi : i ∈ s) : f i ≤ ∑ j ∈ s, f j := by
  simpa using sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hi) f

private lemma extPos_eq_extPosPart {X : Type*} (f : X → TINT_DEF_00015_ExtReal) :
    extPos f = fun x => (extPosPart (f x)).toExtReal := by
  funext x; exact (extPosPart_eq_max (f x)).symm

private lemma extNeg_eq_extNegPart {X : Type*} (f : X → TINT_DEF_00015_ExtReal) :
    extNeg f = fun x => (extNegPart (f x)).toExtReal := by
  funext x
  rw [extNegPart_eq_posPart_neg, extPosPart_eq_max]; rfl

private lemma l1_rep_simple {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (hS : TINT_DEF_00059_SatisfiesStone D.lattice)
    (s : TINT_DEF_00024_SimpleNNFun (TINT_THM_00082_daniellSigma D hS))
    (hsfin : TINT_DEF_00025_simpleIntegral (TINT_THM_00082_daniellMeasureObj D hS) s < posInf) :
    (fun x => (s.toNNFun x).toExtReal) ∈ TINT_DEF_00058_DaniellL1 D ∧
    TINT_DEF_00058_daniellIntegral D (fun x => (s.toNNFun x).toExtReal) =
      (TINT_DEF_00025_simpleIntegral (TINT_THM_00082_daniellMeasureObj D hS) s).toReal := by
  let μ := TINT_THM_00082_daniellMeasureObj D hS
  have hfib_int : ∀ c ∈ s.canonicalValues, 0 < c →
      TINT_DEF_00059_IsDaniellIntegrableSet D (s.fiber c) := by
    intro c hc hcpos
    have hterm_le : ofReal c * μ (s.fiber c) ≤ TINT_DEF_00025_simpleIntegral μ s := by
      unfold TINT_DEF_00025_simpleIntegral
      exact nn_single_le_sum (f := fun b => ofReal b * μ (s.fiber b)) hc
    have hterm_fin : ofReal c * μ (s.fiber c) < posInf := lt_of_le_of_lt hterm_le hsfin
    by_contra hnot
    have hinf : μ (s.fiber c) = posInf := by
      change TINT_DEF_00059_daniellMeasure D (s.fiber c) = posInf
      unfold TINT_DEF_00059_daniellMeasure; rw [if_neg hnot]
    rw [hinf, ofReal_of_nonneg (le_of_lt hcpos), finite_mul_posInf_of_pos hcpos] at hterm_fin
    exact lt_irrefl _ hterm_fin
  have hind : ∀ (S : Finset ℝ), S ⊆ s.canonicalValues →
      (fun x => TINT_DEF_00015_ExtReal.finite
        (∑ c ∈ S, c * TINT_DEF_00024_indicator (s.fiber c) x)) ∈ TINT_DEF_00058_DaniellL1 D ∧
      TINT_DEF_00058_daniellIntegral D
        (fun x => TINT_DEF_00015_ExtReal.finite
          (∑ c ∈ S, c * TINT_DEF_00024_indicator (s.fiber c) x)) =
        (∑ c ∈ S, ofReal c * μ (s.fiber c)).toReal := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      intro _
      simpa using ⟨daniell_zero_mem D, daniell_zero_integral D⟩
    | insert c₀ S hc₀ ih =>
      intro hsub
      have hc₀_mem : c₀ ∈ s.canonicalValues := hsub (Finset.mem_insert_self c₀ S)
      have hS_sub : S ⊆ s.canonicalValues := fun c hc => hsub (Finset.mem_insert_of_mem hc)
      have hS_res := ih hS_sub
      have hS_fin : ∑ c ∈ S, ofReal c * μ (s.fiber c) < posInf :=
        lt_of_le_of_lt (sum_le_sum_of_subset hS_sub _) hsfin
      have hc₀_fin : ofReal c₀ * μ (s.fiber c₀) < posInf :=
        lt_of_le_of_lt (nn_single_le_sum (f := fun b => ofReal b * μ (s.fiber b)) hc₀_mem) hsfin
      have hc₀_term :
          (fun x => TINT_DEF_00015_ExtReal.finite (c₀ * TINT_DEF_00024_indicator (s.fiber c₀) x)) ∈
            TINT_DEF_00058_DaniellL1 D ∧
          TINT_DEF_00058_daniellIntegral D
            (fun x => TINT_DEF_00015_ExtReal.finite (c₀ * TINT_DEF_00024_indicator (s.fiber c₀) x)) =
            (ofReal c₀ * μ (s.fiber c₀)).toReal := by
        rcases eq_or_lt_of_le (s.mem_canonicalValues_nonneg hc₀_mem) with rfl | hcpos
        · simp only [zero_mul]
          refine ⟨daniell_zero_mem D, ?_⟩
          rw [daniell_zero_integral D, ofReal_of_nonneg le_rfl]
          change (0 : ℝ) = (0 * μ (s.fiber 0)).toReal
          rw [zero_mul]; rfl
        · have hI := hfib_int c₀ hc₀_mem hcpos
          have hsc := daniell_smul_mem hI c₀
          have heq : (fun x => TINT_DEF_00015_ExtReal.finite
              (c₀ * TINT_DEF_00024_indicator (s.fiber c₀) x)) =
              (fun x => extSmul c₀ (extIndicator (s.fiber c₀) x)) := by
            funext x; rfl
          rw [heq]
          refine ⟨hsc.1, ?_⟩
          rw [hsc.2]
          have hμv : μ (s.fiber c₀) = ofReal (TINT_DEF_00058_daniellIntegral D (extIndicator (s.fiber c₀))) := by
            change TINT_DEF_00059_daniellMeasure D (s.fiber c₀) = _
            unfold TINT_DEF_00059_daniellMeasure; rw [if_pos hI]
          rw [hμv, toReal_mul (ofReal_lt_posInf c₀) (ofReal_lt_posInf _),
            toReal_ofReal_of_nonneg (le_of_lt hcpos),
            toReal_ofReal_of_nonneg (daniell_integral_nonneg hI (extIndicator_nonneg _))]
      have hadd := daniell_add_mem hc₀_term.1 hS_res.1
      have heq_ins : (fun x => TINT_DEF_00015_ExtReal.finite
          (∑ c ∈ insert c₀ S, c * TINT_DEF_00024_indicator (s.fiber c) x)) =
          TINT_DEF_00028_l1Add
            (fun x => .finite (c₀ * TINT_DEF_00024_indicator (s.fiber c₀) x))
            (fun x => .finite (∑ c ∈ S, c * TINT_DEF_00024_indicator (s.fiber c) x)) := by
        funext x; unfold TINT_DEF_00028_l1Add; rw [Finset.sum_insert hc₀]
      rw [heq_ins, Finset.sum_insert hc₀, toReal_add hc₀_fin hS_fin, ← hc₀_term.2, ← hS_res.2]
      exact hadd
  have heq : (fun x => (s.toNNFun x).toExtReal) =
      (fun x => TINT_DEF_00015_ExtReal.finite
        (∑ c ∈ s.canonicalValues, c * TINT_DEF_00024_indicator (s.fiber c) x)) := by
    funext x
    change TINT_DEF_00015_ExtReal.finite (s x) = _
    rw [s.canonical_repr x]
  rw [heq]; exact hind s.canonicalValues (Finset.Subset.refl _)

private lemma l1_rep_nn {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    (hS : TINT_DEF_00059_SatisfiesStone D.lattice)
    (h : X → TINT_DEF_00015_NNExtReal) :
    ((fun x => (h x).toExtReal) ∈ TINT_DEF_00058_DaniellL1 D ↔
      TINT_DEF_00023_NNMeasurable (TINT_THM_00082_daniellSigma D hS) h ∧
      TINT_DEF_00026_nnIntegral (TINT_THM_00082_daniellMeasureObj D hS) h < posInf) ∧
    ((fun x => (h x).toExtReal) ∈ TINT_DEF_00058_DaniellL1 D →
      TINT_DEF_00058_daniellIntegral D (fun x => (h x).toExtReal) =
        (TINT_DEF_00026_nnIntegral (TINT_THM_00082_daniellMeasureObj D hS) h).toReal) := by
  let M := TINT_THM_00082_daniellSigma D hS
  let μ := TINT_THM_00082_daniellMeasureObj D hS
  have hmct := (TINT_THM_00081_daniell_mct D).1
  have hstab := TINT_LEM_00022_measurable_stability D hS
  have hsup_ext_of : ∀ (hmeas : TINT_DEF_00023_NNMeasurable M h) (x : X),
      (h x).toExtReal =
        TINT_PRO_00023_extSup (Set.range fun k => ((TINT_THM_00028_dyadicApprox h hmeas k).toNNFun x).toExtReal) := by
    intro hmeas x
    let s := TINT_THM_00028_dyadicApprox h hmeas
    have hs := TINT_THM_00028_simple_approximation h hmeas
    refine le_antisymm ?_ ?_
    · by_contra hlt
      have hgt : TINT_PRO_00023_extSup (Set.range fun k => ((s k).toNNFun x).toExtReal) <
          (h x).toExtReal := lt_of_not_ge hlt
      have hnn0 : TINT_DEF_00015_ExtReal.finite 0 ≤
          TINT_PRO_00023_extSup (Set.range fun k => ((s k).toNNFun x).toExtReal) :=
        le_trans (hs.1 0 x) (le_extSup' (A := Set.range fun k => ((s k).toNNFun x).toExtReal) ⟨0, rfl⟩)
      cases hL : TINT_PRO_00023_extSup (Set.range fun k => ((s k).toNNFun x).toExtReal) with
      | negInf => rw [hL] at hnn0; exact False.elim hnn0
      | posInf => rw [hL] at hgt; exact False.elim hgt
      | finite L =>
        have hL0 : 0 ≤ L := by rw [hL] at hnn0; exact hnn0
        have hLlt : finite L hL0 < TINT_PRO_00023_nnSup (Set.range fun k => (s k).toNNFun x) := by
          rw [hs.2.2.2.1 x]; rw [hL] at hgt
          cases hfx : h x with
          | posInf => exact finite_lt_posInf _ _
          | finite r hr => rw [hfx] at hgt; exact hgt
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_nnSup hLlt
        have hk' : TINT_DEF_00015_ExtReal.finite L < ((s k).toNNFun x).toExtReal := hk
        have hle := le_extSup' (A := Set.range fun j => ((s j).toNNFun x).toExtReal) ⟨k, rfl⟩
        rw [hL] at hle; exact not_lt_of_ge hle hk'
    · refine extSup_le' ?_; rintro _ ⟨k, rfl⟩
      have hle := hs.2.2.1 k x
      cases hfx : h x with
      | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
      | finite r hr => rw [hfx] at hle; exact hle
  have hfwd : (fun x => (h x).toExtReal) ∈ TINT_DEF_00058_DaniellL1 D →
      TINT_DEF_00023_NNMeasurable M h ∧ TINT_DEF_00026_nnIntegral μ h < posInf ∧
      TINT_DEF_00058_daniellIntegral D (fun x => (h x).toExtReal) =
        (TINT_DEF_00026_nnIntegral μ h).toReal := by
    intro hh
    have hmeas : TINT_DEF_00023_NNMeasurable M h :=
      (TINT_THM_00082_measurable_equiv D hS _).mp (hstab.2.1 _ hh)
    let s := TINT_THM_00028_dyadicApprox h hmeas
    have hs := TINT_THM_00028_simple_approximation h hmeas
    have hsk_fin : ∀ k, TINT_DEF_00025_simpleIntegral μ (s k) < posInf := by
      intro k
      unfold TINT_DEF_00025_simpleIntegral
      have hterm_fin : ∀ c ∈ (s k).canonicalValues, ofReal c * μ ((s k).fiber c) < posInf := by
        intro c hc
        rcases eq_or_lt_of_le ((s k).mem_canonicalValues_nonneg hc) with rfl | hcpos
        · rw [ofReal_of_nonneg le_rfl]
          change 0 * μ ((s k).fiber 0) < posInf
          rw [zero_mul]; exact finite_lt_posInf 0 le_rfl
        · have hsup_int := (TINT_LEM_00022_superlevel_integrable D hS hh
            (fun x => by cases h x <;> trivial) (half_pos hcpos)).2.2.2.1
          have hsub : (s k).fiber c ⊆ { x | TINT_DEF_00015_ExtReal.finite (c / 2) < (h x).toExtReal } := by
            intro x hxc
            have hle := hs.2.2.1 k x
            have h1 : TINT_DEF_00015_ExtReal.finite (c / 2) < ((s k).toNNFun x).toExtReal := by
              change c / 2 < s k x; rw [hxc]; linarith
            refine lt_of_lt_of_le h1 ?_
            cases hfx : h x with
            | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
            | finite r hr => rw [hfx] at hle; exact hle
          have hfib_int : TINT_DEF_00059_IsDaniellIntegrableSet D ((s k).fiber c) := by
            have hmid := ((s k).fiber_measurable c) _ hsup_int (extIndicator_nonneg _)
            have heq : extIndicator ((s k).fiber c) =
                fun x => TINT_DEF_00059_extMid
                  (-extIndicator { y | TINT_DEF_00015_ExtReal.finite (c / 2) < (h y).toExtReal } x)
                  (extIndicator ((s k).fiber c) x)
                  (extIndicator { y | TINT_DEF_00015_ExtReal.finite (c / 2) < (h y).toExtReal } x) := by
              funext x
              rw [extMid_of_nonneg (extIndicator_nonneg _ x) (extIndicator_nonneg _ x)]
              by_cases hx : x ∈ (s k).fiber c
              · simp [extIndicator, TINT_DEF_00024_indicator, hx, hsub hx]
              · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx]
                exact (min_eq_left (extIndicator_nonneg _ x)).symm
            unfold TINT_DEF_00059_IsDaniellIntegrableSet; rwa [heq]
          have hμv : μ ((s k).fiber c) = ofReal (TINT_DEF_00058_daniellIntegral D (extIndicator ((s k).fiber c))) := by
            change TINT_DEF_00059_daniellMeasure D ((s k).fiber c) = _
            unfold TINT_DEF_00059_daniellMeasure; rw [if_pos hfib_int]
          rw [hμv, ofReal_of_nonneg (le_of_lt hcpos),
            ofReal_of_nonneg (daniell_integral_nonneg hfib_int (extIndicator_nonneg _)),
            finite_mul_finite]
          exact finite_lt_posInf _ _
      have hsum_fin : ∀ (S : Finset ℝ), (∀ c ∈ S, ofReal c * μ ((s k).fiber c) < posInf) →
          ∑ c ∈ S, ofReal c * μ ((s k).fiber c) < posInf := by
        intro S
        classical
        induction S using Finset.induction with
        | empty => intro _; exact finite_lt_posInf 0 le_rfl
        | insert c₀ S hc₀ ih =>
          intro hall
          rw [Finset.sum_insert hc₀]
          obtain ⟨a, ha, hae⟩ := (lt_posInf_iff_exists_finite _).mp (hall c₀ (Finset.mem_insert_self c₀ S))
          obtain ⟨b, hb, hbe⟩ := (lt_posInf_iff_exists_finite _).mp
            (ih fun c hc => hall c (Finset.mem_insert_of_mem hc))
          rw [hae, hbe, finite_add_finite]; exact finite_lt_posInf _ _
      exact hsum_fin _ hterm_fin
    have hbl := (TINT_THM_00029_monotone_convergence μ (fun k => (s k).toNNFun)
      (fun k => (s k).measurable) (fun k x => hs.2.1 k x)).2
    have hsup_eq : nnSeqSup (fun k => (s k).toNNFun) = h := by funext x; exact hs.2.2.2.1 x
    rw [hsup_eq] at hbl
    have hsk_eq : ∀ k, TINT_DEF_00058_daniellIntegral D (fun x => ((s k).toNNFun x).toExtReal) =
        (TINT_DEF_00025_simpleIntegral μ (s k)).toReal := fun k => (l1_rep_simple D hS (s k) (hsk_fin k)).2
    have hsk_le_h : ∀ k x, ((s k).toNNFun x).toExtReal ≤ (h x).toExtReal := fun k x => by
      have hle := hs.2.2.1 k x
      cases hfx : h x with
      | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
      | finite r hr => rw [hfx] at hle; exact hle
    have hsk_bd : ∀ k, TINT_DEF_00058_daniellIntegral D (fun x => ((s k).toNNFun x).toExtReal) ≤
        TINT_DEF_00058_daniellIntegral D (fun x => (h x).toExtReal) := fun k =>
      daniell_mono_of_all (l1_rep_simple D hS (s k) (hsk_fin k)).1 hh (hsk_le_h k)
    have hmct_res := hmct (fun k x => ((s k).toNNFun x).toExtReal) (fun x => (h x).toExtReal)
      (fun k => (l1_rep_simple D hS (s k) (hsk_fin k)).1)
      (fun k => daniell_ae_of_all D fun x => hs.2.1 k x)
      (daniell_ae_of_all D (hsup_ext_of hmeas))
      ⟨TINT_DEF_00058_daniellIntegral D (fun x => (h x).toExtReal), hsk_bd⟩
    have hnn_le : TINT_DEF_00026_nnIntegral μ h ≤
        ofReal (TINT_DEF_00058_daniellIntegral D (fun x => (h x).toExtReal)) := by
      rw [hbl]
      refine nnSup_le ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [TINT_PRO_00032_consistent_simple μ (s k)]
      obtain ⟨rk, hrk, hrkeq⟩ := (lt_posInf_iff_exists_finite _).mp (hsk_fin k)
      have h1 := hsk_bd k
      rw [hsk_eq k, hrkeq] at h1
      rw [hrkeq, ofReal_of_nonneg (daniell_integral_nonneg hh (fun x => by cases h x <;> trivial))]
      exact h1
    have hnn_fin : TINT_DEF_00026_nnIntegral μ h < posInf :=
      lt_of_le_of_lt hnn_le (ofReal_lt_posInf _)
    have hle1 : (TINT_DEF_00026_nnIntegral μ h).toReal ≤
        TINT_DEF_00058_daniellIntegral D (fun x => (h x).toExtReal) := by
      have h1 := toReal_le_toReal (ofReal_lt_posInf _) hnn_le
      rwa [toReal_ofReal_of_nonneg (daniell_integral_nonneg hh (fun x => by cases h x <;> trivial))] at h1
    have hle2 : TINT_DEF_00058_daniellIntegral D (fun x => (h x).toExtReal) ≤
        (TINT_DEF_00026_nnIntegral μ h).toReal := by
      refine le_of_tendsto hmct_res.2 (Eventually.of_forall fun k => ?_)
      rw [hsk_eq k, ← TINT_PRO_00032_consistent_simple μ (s k)]
      exact toReal_le_toReal hnn_fin (hbl ▸ le_nnSup ⟨k, rfl⟩)
    exact ⟨hmeas, hnn_fin, le_antisymm hle2 hle1⟩
  refine ⟨⟨fun hh => ⟨(hfwd hh).1, (hfwd hh).2.1⟩, ?_⟩, fun hh => (hfwd hh).2.2⟩
  rintro ⟨hmeas, hfin⟩
  let s := TINT_THM_00028_dyadicApprox h hmeas
  have hs := TINT_THM_00028_simple_approximation h hmeas
  have hsk_fin : ∀ k, TINT_DEF_00025_simpleIntegral μ (s k) < posInf := fun k => by
    have hle : TINT_DEF_00025_simpleIntegral μ (s k) ≤ TINT_DEF_00026_nnIntegral μ h := by
      rw [← TINT_PRO_00032_consistent_simple μ (s k)]
      exact (TINT_PRO_00032_mono_homog_null μ _ _).1 (hs.2.2.1 k)
    exact lt_of_le_of_lt hle hfin
  have hsk_bd : ∀ k, TINT_DEF_00058_daniellIntegral D (fun x => ((s k).toNNFun x).toExtReal) ≤
      (TINT_DEF_00026_nnIntegral μ h).toReal := fun k => by
    rw [(l1_rep_simple D hS (s k) (hsk_fin k)).2, ← TINT_PRO_00032_consistent_simple μ (s k)]
    exact toReal_le_toReal hfin ((TINT_PRO_00032_mono_homog_null μ _ _).1 (hs.2.2.1 k))
  exact (hmct (fun k x => ((s k).toNNFun x).toExtReal) (fun x => (h x).toExtReal)
    (fun k => (l1_rep_simple D hS (s k) (hsk_fin k)).1)
    (fun k => daniell_ae_of_all D fun x => hs.2.1 k x)
    (daniell_ae_of_all D (hsup_ext_of hmeas))
    ⟨(TINT_DEF_00026_nnIntegral μ h).toReal, hsk_bd⟩).1

/-- `TINT-THM-00082` (Parte 3, `AC_omega`): Igualdad exacta de espacios `ℒ¹(I) = ℒ¹(X, ℳ_I, μ_I)`
y coincidencia de integrales `Î(f) = ∫_X f dμ_I` para toda `f ∈ ℒ¹(I)`. -/
theorem TINT_THM_00082_l1_representation {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) (hS : TINT_DEF_00059_SatisfiesStone D.lattice)
    (f : X → TINT_DEF_00015_ExtReal) :
    (f ∈ TINT_DEF_00058_DaniellL1 D ↔
      TINT_DEF_00028_L1Integrable (TINT_THM_00082_daniellMeasureObj D hS) f) ∧
    (f ∈ TINT_DEF_00058_DaniellL1 D →
      TINT_DEF_00058_daniellIntegral D f =
        TINT_DEF_00028_l1Integral (TINT_THM_00082_daniellMeasureObj D hS) f) := by
  let M := TINT_THM_00082_daniellSigma D hS
  let μ := TINT_THM_00082_daniellMeasureObj D hS
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hstab := TINT_LEM_00022_measurable_stability D hS
  have hp_eq := extPos_eq_extPosPart f
  have hn_eq := extNeg_eq_extNegPart f
  have hiff : f ∈ TINT_DEF_00058_DaniellL1 D ↔ TINT_DEF_00028_L1Integrable μ f := by
    constructor
    · intro hf
      have hp : (fun x => (extPosPart (f x)).toExtReal) ∈ TINT_DEF_00058_DaniellL1 D :=
        hp_eq ▸ (h80.2.2.1 1 0 hf hf).1
      have hn : (fun x => (extNegPart (f x)).toExtReal) ∈ TINT_DEF_00058_DaniellL1 D :=
        hn_eq ▸ (h80.2.2.1 1 0 hf hf).2.1
      have hf_meas : TINT_DEF_00023_ExtMeasurable M f :=
        (TINT_THM_00082_measurable_equiv D hS f).mp (hstab.2.1 f hf)
      exact ⟨hf_meas, ((l1_rep_nn D hS (fun x => extPosPart (f x))).1.mp hp).2,
        ((l1_rep_nn D hS (fun x => extNegPart (f x))).1.mp hn).2⟩
    · rintro ⟨hf_meas, hp_fin, hn_fin⟩
      have hpm : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (f x)) :=
        (TINT_PRO_00030_algebra M hf_meas hf_meas).2.2.2.2.1
      have hnm : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (f x)) :=
        (TINT_PRO_00030_algebra M hf_meas hf_meas).2.2.2.2.2.1
      have hp : extPos f ∈ TINT_DEF_00058_DaniellL1 D :=
        hp_eq.symm ▸ (l1_rep_nn D hS (fun x => extPosPart (f x))).1.mpr ⟨hpm, hp_fin⟩
      have hn : extNeg f ∈ TINT_DEF_00058_DaniellL1 D :=
        hn_eq.symm ▸ (l1_rep_nn D hS (fun x => extNegPart (f x))).1.mpr ⟨hnm, hn_fin⟩
      have hsub := daniell_sub_mem hp hn
      have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
      have hfin_p := (h80.2.2.1 1 0 hp hp).2.2.2.1
      have hfin_n := (h80.2.2.1 1 0 hn hn).2.2.2.1
      have hfin_both : TINT_DEF_00058_IsDaniellNull D
          ({ x | ¬ ∃ r : ℝ, extPos f x = .finite r } ∪
           { x | ¬ ∃ r : ℝ, extNeg f x = .finite r }) := by
        have hseq := hp68.2.2.2.2.2.2.1.2.2
          (fun k => if k = 0 then { x | ¬ ∃ r : ℝ, extPos f x = .finite r }
            else if k = 1 then { x | ¬ ∃ r : ℝ, extNeg f x = .finite r } else ∅)
          (fun k => by split_ifs; exact hfin_p; exact hfin_n; exact hp68.2.2.2.2.2.2.1.1)
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hseq
        rcases hx with h | h
        · exact Set.mem_iUnion.mpr ⟨0, by simpa using h⟩
        · exact Set.mem_iUnion.mpr ⟨1, by simpa using h⟩
      have hae : TINT_DEF_00058_DaniellAE D (fun x => f x = TINT_DEF_00028_l1Sub (extPos f) (extNeg f) x) := by
        refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hfin_both
        by_contra hnot; simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hnot
        obtain ⟨⟨rp, hrp⟩, ⟨rn, hrn⟩⟩ := hnot
        apply hx
        cases hfx : f x with
        | posInf =>
          have : extPos f x = .posInf := by
            unfold extPos; rw [hfx]; exact max_eq_left (TINT_DEF_00015_ExtReal.le_posInf _)
          rw [this] at hrp; exact absurd hrp (by simp)
        | negInf =>
          have : extNeg f x = .posInf := by
            unfold extNeg; rw [hfx]; exact max_eq_left (TINT_DEF_00015_ExtReal.le_posInf _)
          rw [this] at hrn; exact absurd hrn (by simp)
        | finite r =>
          unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add extPos extNeg
          dsimp only; rw [hfx, TINT_DEF_00015_ExtReal.neg_finite, extReal_max_finite, extReal_max_finite]
          show TINT_DEF_00015_ExtReal.finite r = .finite (max r 0 + -max (-r) 0)
          congr 1
          by_cases hr : 0 ≤ r
          · rw [max_eq_left hr, max_eq_right (by linarith)]; ring
          · rw [max_eq_right (le_of_not_ge hr), max_eq_left (by linarith)]; ring
      exact (h80.2.1 hsub.1 hae).1
  refine ⟨hiff, fun hf => ?_⟩
  have hp : extPos f ∈ TINT_DEF_00058_DaniellL1 D := (h80.2.2.1 1 0 hf hf).1
  have hn : extNeg f ∈ TINT_DEF_00058_DaniellL1 D := (h80.2.2.1 1 0 hf hf).2.1
  have hsub := daniell_sub_mem hp hn
  have hfin_ae := (h80.2.2.1 1 0 hf hf).2.2.2.1
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have hae : TINT_DEF_00058_DaniellAE D (fun x => f x = TINT_DEF_00028_l1Sub (extPos f) (extNeg f) x) := by
    refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hfin_ae
    by_contra hnot; simp only [Set.mem_setOf_eq, not_not] at hnot
    obtain ⟨r, hr⟩ := hnot; apply hx
    unfold TINT_DEF_00028_l1Sub TINT_DEF_00028_l1Add extPos extNeg
    dsimp only; rw [hr, TINT_DEF_00015_ExtReal.neg_finite, extReal_max_finite, extReal_max_finite]
    show TINT_DEF_00015_ExtReal.finite r = .finite (max r 0 + -max (-r) 0)
    congr 1
    by_cases h0 : 0 ≤ r
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge h0), max_eq_left (by linarith)]; ring
  rw [(h80.2.1 hsub.1 hae).2, hsub.2]
  have hp_v := (l1_rep_nn D hS (fun x => extPosPart (f x))).2 (hp_eq ▸ hp)
  have hn_v := (l1_rep_nn D hS (fun x => extNegPart (f x))).2 (hn_eq ▸ hn)
  rw [hp_eq, hn_eq, hp_v, hn_v]
  rfl

/-! ### `TINT-THM-00083` (§15.5.4, `AC_omega`): Unicidad de la medida representante en `σ(ℰ)` -/

/-- `σ`-álgebra `σ(ℰ)` generada por las preimágenes `{ f > t }` de un retículo elemental `ℰ`. -/
def TINT_THM_00083_sigmaGenerated {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X) :
    TINT_DEF_00017_SigmaAlgebra X :=
  TINT_DEF_00017_generateSigmaAlgebra { A | ∃ f ∈ E.carrier, ∃ t : ℝ, A = { x | t < f x } }

/-- `TINT-THM-00083` (Parte 1, `AC_omega`): `σ(ℰ) ⊆ ℳ_I`. -/
theorem TINT_THM_00083_sigma_generated_subset {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) (hS : TINT_DEF_00059_SatisfiesStone D.lattice) :
    (TINT_THM_00083_sigmaGenerated D.lattice).sets ⊆
      (TINT_THM_00082_daniellSigma D hS).sets := by
  refine (TINT_PRO_00024_generate_minimal _ (∅ : Set _) (∅ : Set _)
    (TINT_THM_00082_daniellSigma D hS)).2.1 ?_
  rintro A ⟨f, hfE, t, rfl⟩
  have hfL1 := (daniell_ofReal_mem D hfE).1
  have hfm := (TINT_THM_00082_measurable_equiv D hS (ofRealFun f)).mp
    ((TINT_LEM_00022_measurable_stability D hS).2.1 _ hfL1)
  exact hfm t

/-- Restricción de `μ_I` a `σ(ℰ)`. -/
noncomputable def TINT_THM_00083_restrictedMeasure {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) (hS : TINT_DEF_00059_SatisfiesStone D.lattice) :
    TINT_DEF_00020_Measure (TINT_THM_00083_sigmaGenerated D.lattice) where
  toFun := TINT_DEF_00059_daniellMeasure D
  empty := (TINT_THM_00082_daniellMeasureObj D hS).empty
  iUnion_disjoint f hf hdisj :=
    (TINT_THM_00082_daniellMeasureObj D hS).iUnion_disjoint f
      (fun n => TINT_THM_00083_sigma_generated_subset D hS (hf n)) hdisj

/-- `TINT-THM-00083` (Parte 2, `AC_omega`): Si existe `(e_n) ⊆ ℰ⁺` con `⋃_n {e_n > 0} = X`,
entonces `μ_I|_{σ(ℰ)}` es `σ`-finita y es la única medida `ν` sobre `(X, σ(ℰ))` que representa
a `I` sobre `ℰ`. -/
theorem TINT_THM_00083_uniqueness_sigma_finite {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) (hS : TINT_DEF_00059_SatisfiesStone D.lattice)
    (e : ℕ → X → ℝ) (he_mem : ∀ n, e n ∈ D.lattice.carrier)
    (he_nn : ∀ n x, 0 ≤ e n x) (he_cov : (⋃ n, { x | 0 < e n x }) = Set.univ) :
    TINT_DEF_00020_IsSigmaFinite (TINT_THM_00083_restrictedMeasure D hS) ∧
    ∀ ν : TINT_DEF_00020_Measure (TINT_THM_00083_sigmaGenerated D.lattice),
      (∀ f ∈ D.lattice.carrier, L1IntegrableR ν f ∧ l1IntegralR ν f = D.integral f) →
      ∀ E ∈ (TINT_THM_00083_sigmaGenerated D.lattice).sets,
        ν E = TINT_THM_00083_restrictedMeasure D hS E := by
  let P : Set (Set X) := { A | ∃ f ∈ D.lattice.carrier, (∀ x, 0 ≤ f x) ∧ A = { x | 0 < f x } }
  -- 1. `P` es un sistema `π`
  have hpi : TINT_DEF_00029_IsPiSystem P := by
    rintro A B ⟨f, hfE, hfnn, rfl⟩ ⟨g, hgE, hgnn, rfl⟩
    refine ⟨fun x => min (f x) (g x), D.lattice.inf_mem hfE hgE, fun x => le_min (hfnn x) (hgnn x), ?_⟩
    ext x; simp
  -- Auxiliar: `f ∧ c ∈ ℰ` para `c > 0`
  have hstone_c : ∀ {f : X → ℝ}, f ∈ D.lattice.carrier → ∀ c : ℝ, 0 < c →
      (fun x => min (f x) c) ∈ D.lattice.carrier := by
    intro f hfE c hc
    have h1 : (fun x => c⁻¹ * f x) ∈ D.lattice.carrier := by
      simpa using D.lattice.linear_mem hfE D.lattice.zero_mem c⁻¹ 0
    have h2 := hS _ h1
    have h3 : (fun x => c * min (c⁻¹ * f x) 1) ∈ D.lattice.carrier := by
      simpa using D.lattice.linear_mem h2 D.lattice.zero_mem c 0
    have heq : (fun x => min (f x) c) = (fun x => c * min (c⁻¹ * f x) 1) := by
      funext x
      rw [mul_min_of_nonneg _ _ (le_of_lt hc), ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul, mul_one]
    rwa [heq]
  -- 2. `σ(P) = σ(ℰ)`
  have hsigEq : TINT_DEF_00017_generateSigmaAlgebra P = TINT_THM_00083_sigmaGenerated D.lattice := by
    apply (TINT_PRO_00024_generate_minimal P P _ (TINT_THM_00083_sigmaGenerated D.lattice)).2.2.2.2
    · rintro _ ⟨f, hfE, _, rfl⟩
      exact fun _ hM => hM ⟨f, hfE, 0, rfl⟩
    · rintro _ ⟨f, hfE, t, rfl⟩
      have hfpE : (fun x => max (f x) 0) ∈ D.lattice.carrier :=
        D.lattice.sup_mem hfE D.lattice.zero_mem
      have hfnE : (fun x => max (-f x) 0) ∈ D.lattice.carrier :=
        D.lattice.sup_mem (D.lattice.neg_mem hfE) D.lattice.zero_mem
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · -- `t < 0`: `{f ≤ t} = ⋂_m {f⁻ > -t - 1/(m + m₀ + 1)}`
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (-t))
        have hEq : { x | t < f x } =
            (⋂ m : ℕ, { x | -t - 1 / ((m + m₀ + 1 : ℕ) : ℝ) < max (-f x) 0 })ᶜ := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter, not_forall, not_lt]
          constructor
          · intro htf
            by_cases hfx0 : 0 ≤ f x
            · refine ⟨0, ?_⟩
              rw [max_eq_right (by linarith)]
              have h1 : 1 / ((0 + m₀ + 1 : ℕ) : ℝ) < -t := by
                have hm1 : 1 / (-t) < ((m₀ + 1 : ℕ) : ℝ) := lt_trans hm₀ (by push_cast; linarith)
                have h2 := (div_lt_iff₀ (neg_pos.mpr ht_neg)).mp hm1
                rw [div_lt_iff₀ (by positivity)]
                push_cast at h2 ⊢; linarith
              linarith
            · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr htf)
              refine ⟨k, ?_⟩
              rw [max_eq_left (by linarith)]
              have h1 : 1 / ((k + m₀ + 1 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
              linarith
          · rintro ⟨m, hm⟩
            have h1 : -f x ≤ max (-f x) 0 := le_max_left _ _
            have hpos : (0 : ℝ) < 1 / ((m + m₀ + 1 : ℕ) : ℝ) := by positivity
            linarith
        rw [hEq]
        refine (TINT_DEF_00017_generateSigmaAlgebra P).compl_mem ?_
        refine (TINT_DEF_00017_generateSigmaAlgebra P).iInter_mem _ fun m => ?_
        set s : ℝ := -t - 1 / ((m + m₀ + 1 : ℕ) : ℝ)
        have hs : 0 < s := by
          have hm1 : 1 / (-t) < ((m + m₀ + 1 : ℕ) : ℝ) := lt_trans hm₀ (by push_cast; linarith)
          have h2 := (div_lt_iff₀ (neg_pos.mpr ht_neg)).mp hm1
          have h3 : 1 / ((m + m₀ + 1 : ℕ) : ℝ) < -t := (div_lt_iff₀ (by positivity)).mpr (by linarith)
          dsimp only [s]; linarith
        have hmemP : { x | s < max (-f x) 0 } ∈ P := by
          refine ⟨fun x => max (-f x) 0 - min (max (-f x) 0) s,
            D.lattice.sub_mem hfnE (hstone_c hfnE s hs),
            fun x => sub_nonneg.mpr (min_le_left _ _), ?_⟩
          ext x; simp only [Set.mem_setOf_eq, sub_pos]
          constructor
          · intro h; exact lt_of_eq_of_lt (min_eq_right (le_of_lt h)) h
          · intro h; by_contra hle; rw [min_eq_left (le_of_not_gt hle)] at h; exact lt_irrefl _ h
        exact fun _ hM => hM hmemP
      · have hEq : { x | (0 : ℝ) < f x } = { x | 0 < max (f x) 0 } := by
          ext x; simp
        rw [hEq]
        exact fun _ hM => hM ⟨fun x => max (f x) 0, hfpE, fun x => le_max_right _ _, rfl⟩
      · have hmemP : { x | t < f x } ∈ P := by
          refine ⟨fun x => max (f x) 0 - min (max (f x) 0) t,
            D.lattice.sub_mem hfpE (hstone_c hfpE t ht_pos),
            fun x => sub_nonneg.mpr (min_le_left _ _), ?_⟩
          ext x; simp only [Set.mem_setOf_eq, sub_pos]
          constructor
          · intro h
            have h0 : 0 < f x := lt_trans ht_pos h
            rw [max_eq_left (le_of_lt h0), min_eq_right (le_of_lt h)]; exact h
          · intro h
            by_contra hle
            have h1 : max (f x) 0 ≤ t := max_le (le_of_not_gt hle) (le_of_lt ht_pos)
            rw [min_eq_left h1] at h; exact lt_irrefl _ h
        exact fun _ hM => hM hmemP
  -- 3. Construcción de la exhaución creciente `W_N ∈ P` con `μ_I(W_N) < +∞`
  let hnm : ℕ → ℕ → X → ℝ := fun n m x =>
    e n x - min (e n x) (1 / ((m : ℝ) + 1))
  have hhnm_mem : ∀ n m, hnm n m ∈ D.lattice.carrier := fun n m =>
    D.lattice.sub_mem (he_mem n) (hstone_c (he_mem n) (1 / ((m : ℝ) + 1)) (by positivity))
  have hhnm_nn : ∀ n m x, 0 ≤ hnm n m x := fun n m x =>
    sub_nonneg.mpr (min_le_left _ _)
  have hhnm_set : ∀ n m, { x | 0 < hnm n m x } = { x | 1 / ((m : ℝ) + 1) < e n x } := by
    intro n m; ext x; simp only [Set.mem_setOf_eq, hnm, sub_pos]
    constructor
    · intro h; by_contra hle; rw [min_eq_left (le_of_not_gt hle)] at h; exact lt_irrefl _ h
    · intro h; rw [min_eq_right (le_of_lt h)]; exact h
  -- Auxiliar: máximo finito de funciones en `ℰ` pertenece a `ℰ`
  have hfinMaxE : ∀ (S : Finset (ℕ × ℕ)),
      ∃ g ∈ D.lattice.carrier, (∀ x, 0 ≤ g x) ∧
        { x | 0 < g x } = ⋃ p ∈ S, { x | 0 < hnm p.1 p.2 x } := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      refine ⟨fun _ => 0, D.lattice.zero_mem, fun _ => le_rfl, ?_⟩
      ext x; simp
    | insert p₀ S _ ih =>
      obtain ⟨g, hgE, hgnn, hgset⟩ := ih
      refine ⟨fun x => max (hnm p₀.1 p₀.2 x) (g x),
        D.lattice.sup_mem (hhnm_mem p₀.1 p₀.2) hgE,
        fun x => le_trans (hgnn x) (le_max_right _ _), ?_⟩
      ext x
      simp only [Set.mem_setOf_eq, lt_max_iff, Set.mem_iUnion, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact ⟨p₀, Or.inl rfl, h⟩
        · have hx : x ∈ ⋃ p ∈ S, { y | 0 < hnm p.1 p.2 y } := hgset ▸ h
          obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
          obtain ⟨hpS, hxp⟩ := Set.mem_iUnion.mp hp
          exact ⟨p, Or.inr hpS, hxp⟩
      · rintro ⟨p, rfl | hpS, hxp⟩
        · exact Or.inl hxp
        · right
          rw [show (0 < g x) ↔ x ∈ { y | 0 < g y } from Iff.rfl, hgset]
          exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hpS, hxp⟩⟩
  let boxN : ℕ → Finset (ℕ × ℕ) := fun N => Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  let W : ℕ → Set X := fun N => ⋃ p ∈ boxN N, { x | 0 < hnm p.1 p.2 x }
  have hW_P : ∀ N, W N ∈ P := fun N => by
    obtain ⟨g, hgE, hgnn, hgset⟩ := hfinMaxE (boxN N)
    exact ⟨g, hgE, hgnn, hgset.symm⟩
  have hW_mono : Monotone W := by
    intro M N hMN x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hpM, hxp⟩ := Set.mem_iUnion.mp hp
    have hpN : p ∈ boxN N := by
      have ⟨h1, h2⟩ := Finset.mem_product.mp hpM
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp h1) (Nat.add_le_add_right hMN 1)),
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp h2) (Nat.add_le_add_right hMN 1))⟩
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hpN, hxp⟩⟩
  have hW_cov : (⋃ N, W N) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hxU : x ∈ ⋃ n, { y | 0 < e n y } := he_cov.symm ▸ Set.mem_univ x
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxU
    have hxn' : 0 < e n x := hxn
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hxn'
    refine ⟨max n m, ?_⟩
    unfold W
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨(n, m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left n m)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right n m))⟩, ?_⟩
    rw [show (0 < hnm n m x) ↔ x ∈ { y | 0 < hnm n m y } from Iff.rfl, hhnm_set n m]
    exact hm
  have hW_fin : ∀ N, TINT_THM_00083_restrictedMeasure D hS (W N) < posInf := by
    intro N
    have hμ_sub : ∀ p ∈ boxN N,
        TINT_THM_00083_restrictedMeasure D hS { x | 0 < hnm p.1 p.2 x } < posInf := by
      intro p _
      rw [hhnm_set p.1 p.2]
      have hsup : TINT_DEF_00059_IsDaniellIntegrableSet D { y | 1 / ((p.2 : ℝ) + 1) < e p.1 y } :=
        (TINT_LEM_00022_superlevel_integrable D hS (daniell_ofReal_mem D (he_mem p.1)).1
          (fun x => he_nn p.1 x) (by positivity : (0 : ℝ) < 1 / ((p.2 : ℝ) + 1))).2.2.2.1
      change TINT_DEF_00059_daniellMeasure D _ < posInf
      unfold TINT_DEF_00059_daniellMeasure
      rw [if_pos hsup]; exact ofReal_lt_posInf _
    -- Finitud de la unión finita por inducción sobre `S`
    have hfinU : ∀ (S : Finset (ℕ × ℕ)),
        (∀ p ∈ S, TINT_THM_00083_restrictedMeasure D hS { x | 0 < hnm p.1 p.2 x } < posInf) →
        TINT_THM_00083_restrictedMeasure D hS (⋃ p ∈ S, { x | 0 < hnm p.1 p.2 x }) < posInf := by
      intro S
      classical
      induction S using Finset.induction with
      | empty =>
        intro _
        have h0 : (⋃ p ∈ (∅ : Finset (ℕ × ℕ)), { x | 0 < hnm p.1 p.2 x }) = ∅ := by simp
        rw [h0, (TINT_THM_00083_restrictedMeasure D hS).empty]
        exact finite_lt_posInf 0 le_rfl
      | insert p₀ S _ ih =>
        intro hall
        have hU : (⋃ p ∈ insert p₀ S, { x | 0 < hnm p.1 p.2 x }) =
            { x | 0 < hnm p₀.1 p₀.2 x } ∪ (⋃ p ∈ S, { x | 0 < hnm p.1 p.2 x }) := by
          ext x; simp
        rw [hU]
        have hA_m : { x | 0 < hnm p₀.1 p₀.2 x } ∈ (TINT_THM_00083_sigmaGenerated D.lattice).sets :=
          fun _ hM => hM ⟨hnm p₀.1 p₀.2, hhnm_mem p₀.1 p₀.2, 0, rfl⟩
        have hB_m : (⋃ p ∈ S, { x | 0 < hnm p.1 p.2 x }) ∈
            (TINT_THM_00083_sigmaGenerated D.lattice).sets :=
          (TINT_THM_00083_sigmaGenerated D.lattice).biUnion_finset_mem S _
            fun p _ _ hM => hM ⟨hnm p.1 p.2, hhnm_mem p.1 p.2, 0, rfl⟩
        have hsplit : { x | 0 < hnm p₀.1 p₀.2 x } ∪ (⋃ p ∈ S, { x | 0 < hnm p.1 p.2 x }) =
            { x | 0 < hnm p₀.1 p₀.2 x } ∪
              ((⋃ p ∈ S, { x | 0 < hnm p.1 p.2 x }) \ { x | 0 < hnm p₀.1 p₀.2 x }) := by
          ext x; simp
        rw [hsplit, TINT_PRO_00026_union_disjoint _ hA_m
          ((TINT_THM_00083_sigmaGenerated D.lattice).sdiff_mem hB_m hA_m)
          (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1)]
        have h1 := hall p₀ (Finset.mem_insert_self p₀ S)
        have h2 := lt_of_le_of_lt
          (TINT_PRO_00026_mono_and_sdiff _
            ((TINT_THM_00083_sigmaGenerated D.lattice).sdiff_mem hB_m hA_m) hB_m Set.sdiff_subset).2.1
          (ih fun p hp => hall p (Finset.mem_insert_of_mem hp))
        obtain ⟨a, ha, hae⟩ := (lt_posInf_iff_exists_finite _).mp h1
        obtain ⟨b, hb, hbe⟩ := (lt_posInf_iff_exists_finite _).mp h2
        rw [hae, hbe, finite_add_finite]; exact finite_lt_posInf _ _
    exact hfinU (boxN N) hμ_sub
  have hP_sub_sig : P ⊆ (TINT_THM_00083_sigmaGenerated D.lattice).sets := by
    rintro _ ⟨f, hfE, _, rfl⟩ _ hM; exact hM ⟨f, hfE, 0, rfl⟩
  refine ⟨⟨W, fun N => hP_sub_sig (hW_P N), hW_cov, hW_fin⟩, ?_⟩
  intro ν hν
  -- 4. Acuerdo de `ν` y `μ_I|_{σ(ℰ)}` sobre `P` vía Beppo Levi
  have hagree : ∀ A ∈ P, TINT_THM_00083_restrictedMeasure D hS A = ν A := by
    rintro A ⟨f, hfE, hfnn, rfl⟩
    let q : ℕ → X → ℝ := fun k x => min (((k : ℝ) + 1) * f x) 1
    have hq_mem : ∀ k, q k ∈ D.lattice.carrier := fun k => by
      have h1 : (fun x => ((k : ℝ) + 1) * f x) ∈ D.lattice.carrier := by
        simpa using D.lattice.linear_mem hfE D.lattice.zero_mem ((k : ℝ) + 1) 0
      exact hS _ h1
    have hq_nn : ∀ k x, 0 ≤ q k x := fun k x =>
      le_min (mul_nonneg (by positivity) (hfnn x)) zero_le_one
    have hq_inc : ∀ k x, q k x ≤ q (k + 1) x := fun k x =>
      min_le_min_right 1 (mul_le_mul_of_nonneg_right (by push_cast; linarith) (hfnn x))
    let qNN : ℕ → X → TINT_DEF_00015_NNExtReal := fun k x => ofReal (q k x)
    have hqNN_sup : nnSeqSup qNN = TINT_DEF_00024_nnIndicator { x | 0 < f x } := by
      funext x
      by_cases hfx : 0 < f x
      · have h1 : TINT_DEF_00024_nnIndicator { y | 0 < f y } x = 1 := by
          simp [TINT_DEF_00024_nnIndicator, hfx]
        rw [h1]
        refine le_antisymm ?_ ?_
        · refine nnSup_le ?_
          rintro _ ⟨k, rfl⟩
          dsimp only [qNN]
          rw [ofReal_of_nonneg (hq_nn k x)]
          show q k x ≤ 1
          exact min_le_right _ _
        · obtain ⟨K, hK⟩ := exists_nat_gt (1 / f x)
          have hqK : qNN K x = 1 := by
            dsimp only [qNN, q]
            have hge1 : 1 ≤ ((K : ℝ) + 1) * f x := by
              have := (div_lt_iff₀ hfx).mp hK; nlinarith
            rw [min_eq_right hge1, ofReal_of_nonneg zero_le_one]; rfl
          rw [← hqK]; exact le_nnSup (A := Set.range fun k => qNN k x) ⟨K, rfl⟩
      · have hf0 : f x = 0 := le_antisymm (le_of_not_gt hfx) (hfnn x)
        have h0 : TINT_DEF_00024_nnIndicator { y | 0 < f y } x = 0 := by
          simp [TINT_DEF_00024_nnIndicator, hfx]
        rw [h0]
        refine le_antisymm ?_ (zero_le _)
        refine nnSup_le ?_
        rintro _ ⟨k, rfl⟩
        dsimp only [qNN, q]; rw [hf0, mul_zero, min_eq_left zero_le_one, ofReal_of_nonneg le_rfl]; rfl
    have hq_meas : ∀ k, TINT_DEF_00023_NNMeasurable (TINT_THM_00083_sigmaGenerated D.lattice) (qNN k) := by
      intro k a
      have heq : { x | TINT_DEF_00015_ExtReal.finite a < (qNN k x).toExtReal } = { x | a < q k x } := by
        ext x; simp only [Set.mem_setOf_eq, qNN, ofReal_of_nonneg (hq_nn k x)]; rfl
      rw [heq]; exact fun _ hM => hM ⟨q k, hq_mem k, a, rfl⟩
    have hqNN_mono : ∀ k x, qNN k x ≤ qNN (k + 1) x := fun k x => by
      dsimp only [qNN]
      rw [ofReal_of_nonneg (hq_nn k x), ofReal_of_nonneg (hq_nn (k + 1) x)]
      exact hq_inc k x
    -- `∫ qNN k dν = ofReal (I (q k))` y `∫ qNN k dμ_res = ofReal (I (q k))`
    have hbl_ν := (TINT_THM_00029_monotone_convergence ν qNN hq_meas hqNN_mono).2
    have hbl_μ := (TINT_THM_00029_monotone_convergence (TINT_THM_00083_restrictedMeasure D hS)
      qNN hq_meas hqNN_mono).2
    rw [hqNN_sup] at hbl_ν hbl_μ
    have hA_sig : { x | 0 < f x } ∈ (TINT_THM_00083_sigmaGenerated D.lattice).sets :=
      fun _ hM => hM ⟨f, hfE, 0, rfl⟩
    have hind_int : ∀ (τ : TINT_DEF_00020_Measure (TINT_THM_00083_sigmaGenerated D.lattice)),
        TINT_DEF_00026_nnIntegral τ (TINT_DEF_00024_nnIndicator { x | 0 < f x }) =
          τ { x | 0 < f x } := by
      intro τ
      let sA : TINT_DEF_00024_SimpleNNFun (TINT_THM_00083_sigmaGenerated D.lattice) :=
        { toFun := TINT_DEF_00024_indicator { x | 0 < f x }
          nonneg := fun x => by unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num
          finite_range := by
            refine Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) ?_
            rintro _ ⟨x, rfl⟩; unfold TINT_DEF_00024_indicator; split_ifs <;> simp
          measurable := realMeasurable_indicator hA_sig }
      have heq : TINT_DEF_00024_nnIndicator { x | 0 < f x } = sA.toNNFun := by
        funext x
        dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_SimpleNNFun.toNNFun, sA,
          TINT_DEF_00024_indicator]
        split_ifs <;> rfl
      rw [heq, TINT_PRO_00032_consistent_simple τ sA]
      rw [TINT_PRO_00031_repr_independent τ sA ({0} : Finset ℕ) (fun _ => 1)
        (fun _ => { x | 0 < f x }) (fun _ _ => zero_le_one) (fun _ _ => hA_sig)
        (fun x => by simp [sA])]
      simp only [Finset.sum_singleton]
      rw [ofReal_of_nonneg zero_le_one]
      cases hval : τ { x | 0 < f x } with
      | posInf => exact finite_mul_posInf_of_pos zero_lt_one
      | finite r hr =>
        rw [finite_mul_finite]
        have hfeq : ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b), a = b →
            TINT_DEF_00015_NNExtReal.finite a ha = .finite b hb := fun _ _ h => by subst h; rfl
        exact hfeq _ _ (one_mul r)
    have hq_ν : ∀ k, TINT_DEF_00026_nnIntegral ν (qNN k) = ofReal (D.integral (q k)) := by
      intro k
      have h1 := hν (q k) (hq_mem k)
      have hfin_k : TINT_DEF_00026_nnIntegral ν (qNN k) < posInf := by
        have hpos_eq : (fun x => extPosPart (ofRealFun (q k) x)) = qNN k := by
          funext x; simp only [ofRealFun, extPosPart_finite, max_eq_left (hq_nn k x), qNN]
        rw [← hpos_eq]; exact h1.1.2.1
      have hreal_eq : (TINT_DEF_00026_nnIntegral ν (qNN k)).toReal = D.integral (q k) := by
        rw [← h1.2]
        unfold l1IntegralR
        rw [← l1Integral_of_nn ν (qNN k)]
        congr 1; funext x
        simp only [qNN, ofReal_of_nonneg (hq_nn k x), ofRealFun]; rfl
      obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_k
      rw [hreq] at hreal_eq ⊢
      change r = D.integral (q k) at hreal_eq
      rw [← hreal_eq, ofReal_of_nonneg hr]
    have hq_μ : ∀ k, TINT_DEF_00026_nnIntegral (TINT_THM_00083_restrictedMeasure D hS) (qNN k) =
        ofReal (D.integral (q k)) := by
      intro k
      have hI_k := daniell_ofReal_mem D (hq_mem k)
      have hrep := TINT_THM_00082_l1_representation D hS (ofRealFun (q k))
      have hμ_int : TINT_DEF_00028_L1Integrable (TINT_THM_00082_daniellMeasureObj D hS) (ofRealFun (q k)) :=
        hrep.1.mp hI_k.1
      have hμ_val : TINT_DEF_00028_l1Integral (TINT_THM_00082_daniellMeasureObj D hS) (ofRealFun (q k)) =
          D.integral (q k) := (hrep.2 hI_k.1).symm.trans hI_k.2
      -- Como `qNN k` es `σ(ℰ)`-medible, su integral respecto de `μ_res` coincide con la de `μ_I`
      -- porque las aproximaciones diádicas simples viven ya en `σ(ℰ)` y coinciden en valor
      have hnn_eq : TINT_DEF_00026_nnIntegral (TINT_THM_00083_restrictedMeasure D hS) (qNN k) =
          TINT_DEF_00026_nnIntegral (TINT_THM_00082_daniellMeasureObj D hS) (qNN k) := by
        let s := TINT_THM_00028_dyadicApprox (qNN k) (hq_meas k)
        have hs := TINT_THM_00028_simple_approximation (qNN k) (hq_meas k)
        have h1 := (TINT_THM_00029_monotone_convergence (TINT_THM_00083_restrictedMeasure D hS)
          (fun j => (s j).toNNFun) (fun j => (s j).measurable) (fun j x => hs.2.1 j x)).2
        have h2 := (TINT_THM_00029_monotone_convergence (TINT_THM_00082_daniellMeasureObj D hS)
          (fun j => (s j).toNNFun)
          (fun j a => TINT_THM_00083_sigma_generated_subset D hS ((s j).measurable a))
          (fun j x => hs.2.1 j x)).2
        have hsu : nnSeqSup (fun j => (s j).toNNFun) = qNN k := by funext x; exact hs.2.2.2.1 x
        rw [hsu] at h1 h2
        rw [h1, h2]
        congr 1; ext v; simp only [Set.mem_range]
        have hterm : ∀ j,
            TINT_DEF_00026_nnIntegral (TINT_THM_00083_restrictedMeasure D hS) (s j).toNNFun =
            TINT_DEF_00026_nnIntegral (TINT_THM_00082_daniellMeasureObj D hS) (s j).toNNFun := by
          intro j
          rw [TINT_PRO_00032_consistent_simple _ (s j)]
          let sj' : TINT_DEF_00024_SimpleNNFun (TINT_THM_00082_daniellSigma D hS) :=
            { toFun := (s j).toFun
              nonneg := (s j).nonneg
              finite_range := (s j).finite_range
              measurable := fun a => TINT_THM_00083_sigma_generated_subset D hS ((s j).measurable a) }
          have hto : (s j).toNNFun = sj'.toNNFun := rfl
          rw [hto, TINT_PRO_00032_consistent_simple _ sj']
          rfl
        simp_rw [hterm]
      rw [hnn_eq]
      have hpos_eq : (fun x => extPosPart (ofRealFun (q k) x)) = qNN k := by
        funext x; simp only [ofRealFun, extPosPart_finite, max_eq_left (hq_nn k x), qNN]
      have hfin_k : TINT_DEF_00026_nnIntegral (TINT_THM_00082_daniellMeasureObj D hS) (qNN k) < posInf :=
        hpos_eq ▸ hμ_int.2.1
      have hreal_eq : (TINT_DEF_00026_nnIntegral (TINT_THM_00082_daniellMeasureObj D hS) (qNN k)).toReal =
          D.integral (q k) := by
        rw [← hμ_val, ← l1Integral_of_nn _ (qNN k)]
        congr 1; funext x
        simp only [qNN, ofReal_of_nonneg (hq_nn k x), ofRealFun]; rfl
      obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_k
      rw [hreq] at hreal_eq ⊢
      change r = D.integral (q k) at hreal_eq
      rw [← hreal_eq, ofReal_of_nonneg hr]
    rw [← hind_int (TINT_THM_00083_restrictedMeasure D hS), ← hind_int ν, hbl_μ, hbl_ν]
    simp_rw [hq_μ, hq_ν]
  -- 5. Aplicar `TINT_COR_00010_uniqueness_pi_system` transfiriendo por `hsigEq`
  let μP : TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra P) :=
    { toFun := (TINT_THM_00083_restrictedMeasure D hS).toFun
      empty := (TINT_THM_00083_restrictedMeasure D hS).empty
      iUnion_disjoint := fun f hf hdisj =>
        (TINT_THM_00083_restrictedMeasure D hS).iUnion_disjoint f (fun n => hsigEq ▸ hf n) hdisj }
  let νP : TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra P) :=
    { toFun := ν.toFun
      empty := ν.empty
      iUnion_disjoint := fun f hf hdisj =>
        ν.iUnion_disjoint f (fun n => hsigEq ▸ hf n) hdisj }
  intro E hE
  exact (TINT_COR_00010_uniqueness_pi_system hpi μP νP hagree W hW_P hW_mono hW_cov hW_fin
    E (hsigEq.symm ▸ hE)).symm

/-! ### `TINT-CEX-00038` (§15.5.5, `none`): Necesidad estricta de la condición de Stone -/

/-- `TINT-CEX-00038` (`none`): Sobre `X = Fin 2` con `h = (1, 2)`, `ℰ = ℝ · h` e `I(c · h) = c`,
`(ℰ, I)` es un sistema elemental de Daniell con `ℒ¹(I) = ℰ` que viola la condición de Stone,
no posee ninguna medida representante sobre `(Fin 2, ℳ)` con `ℒ¹(μ) = ℒ¹(I)`, y tiene una familia
infinita de medidas `μ_t` (`t ∈ [0, 1/2]`) que coinciden con `I` sobre `ℰ` con `ℒ¹(μ_t) ⊃neq ℒ¹(I)`. -/
theorem TINT_CEX_00038_stone_essential :
    let h : Fin 2 → ℝ := ![1, 2]
    ∃ D : TINT_DEF_00056_DaniellSystem (Fin 2),
      D.lattice.carrier = { f | ∃ c : ℝ, f = fun x => c * h x } ∧
      (∀ c : ℝ, D.integral (fun x => c * h x) = c) ∧
      ¬ TINT_DEF_00059_SatisfiesStone D.lattice ∧
      (∀ f : Fin 2 → TINT_DEF_00015_ExtReal,
        f ∈ TINT_DEF_00058_DaniellL1 D ↔ ∃ c : ℝ, f = ofRealFun (fun x => c * h x)) ∧
      (∀ c : ℝ, TINT_DEF_00058_daniellIntegral D (ofRealFun (fun x => c * h x)) = c) ∧
      (¬ ∃ (M : TINT_DEF_00017_SigmaAlgebra (Fin 2)) (μ : TINT_DEF_00020_Measure M),
        (∀ f, TINT_DEF_00028_L1Integrable μ f ↔ f ∈ TINT_DEF_00058_DaniellL1 D) ∧
        (∀ f ∈ TINT_DEF_00058_DaniellL1 D,
          TINT_DEF_00028_l1Integral μ f = TINT_DEF_00058_daniellIntegral D f)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
        ∃ μ : TINT_DEF_00020_Measure (TINT_DEF_00020_powersetSigma (Fin 2)),
          μ {(0 : Fin 2)} = ofReal (1 - 2 * t) ∧
          μ {(1 : Fin 2)} = ofReal t ∧
          (∀ f ∈ D.lattice.carrier, L1IntegrableR μ f ∧ l1IntegralR μ f = D.integral f) ∧
          (∃ g : Fin 2 → TINT_DEF_00015_ExtReal,
            TINT_DEF_00028_L1Integrable μ g ∧ g ∉ TINT_DEF_00058_DaniellL1 D)) := by
  intro h
  have hh0 : h 0 = 1 := rfl
  have hh1 : h 1 = 2 := rfl
  have hh_pos : ∀ x : Fin 2, 0 < h x := fun x => by fin_cases x <;> norm_num [h]
  let L : TINT_DEF_00056_ElementaryLattice (Fin 2) :=
    { carrier := { f | ∃ c : ℝ, f = fun x => c * h x }
      nonempty := ⟨fun _ => 0, 0, by funext x; simp⟩
      linear_mem := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩ α β
        exact ⟨α * c₁ + β * c₂, by funext x; ring⟩
      sup_mem := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨max c₁ c₂, by funext x; exact (max_mul_of_nonneg c₁ c₂ (le_of_lt (hh_pos x))).symm⟩
      inf_mem := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨min c₁ c₂, by funext x; exact (min_mul_of_nonneg c₁ c₂ (le_of_lt (hh_pos x))).symm⟩ }
  let D : TINT_DEF_00056_DaniellSystem (Fin 2) :=
    { lattice := L
      integral := fun f => f 0
      d1_linear := by intro f g _ _ α β; rfl
      d2_pos := by intro f _ hf; exact hf 0
      d3_mono_zero := by intro f _ _ _ hlim; exact hlim 0 }
  have hI_val : ∀ c : ℝ, D.integral (fun x => c * h x) = c := fun c => by
    change c * h 0 = c; rw [hh0, mul_one]
  -- Violación de Stone: `h ∈ ℰ`, `min h 1 = (1, 1) ∉ ℰ`
  have hnoStone : ¬ TINT_DEF_00059_SatisfiesStone D.lattice := by
    intro hS
    have hh_mem : h ∈ D.lattice.carrier := ⟨1, by funext x; simp⟩
    obtain ⟨c, hc⟩ := hS h hh_mem
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [hh0, hh1, min_self] at h0 h1
    have hmin : min (2 : ℝ) 1 = 1 := min_eq_right (by norm_num)
    rw [hmin] at h1
    linarith
  -- Descripción exacta de `UpCone D` y `ℒ¹(I)`
  have hup_char : ∀ u ∈ TINT_DEF_00057_UpCone D,
      (u = fun _ => .posInf) ∨ (∃ c : ℝ, u = ofRealFun (fun x => c * h x)) := by
    rintro u ⟨f, hfE, hfmono, hfu⟩
    have hcoeff : ∀ n, f n = fun x => f n 0 * h x := fun n => by
      obtain ⟨c, hc⟩ := hfE n
      have hc0 : f n 0 = c := by have := congrFun hc 0; simp [hh0] at this; exact this
      rw [hc0]; exact hc
    by_cases hbdd : ∃ M : ℝ, ∀ n, f n 0 ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      have hne : (Set.range fun n => f n 0).Nonempty := ⟨f 0 0, 0, rfl⟩
      have hba : BddAbove (Set.range fun n => f n 0) := ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
      let c := sSup (Set.range fun n => f n 0)
      right; refine ⟨c, ?_⟩
      funext x
      rw [hfu x]
      refine le_antisymm ?_ ?_
      · refine extSup_le' ?_
        rintro _ ⟨n, rfl⟩
        dsimp only
        rw [hcoeff n]
        show f n 0 * h x ≤ c * h x
        exact mul_le_mul_of_nonneg_right (le_csSup hba ⟨n, rfl⟩) (le_of_lt (hh_pos x))
      · by_contra hlt
        have hgt : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x)) <
            .finite (c * h x) := lt_of_not_ge hlt
        cases hS : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x)) with
        | posInf => rw [hS] at hgt; exact False.elim hgt
        | negInf =>
          have h0 := le_extSup' (A := Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x)) ⟨0, rfl⟩
          rw [hS] at h0; exact False.elim h0
        | finite S =>
          rw [hS] at hgt
          have hSlt : S < c * h x := hgt
          have hSdiv : S / h x < c := (div_lt_iff₀ (hh_pos x)).mpr hSlt
          obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup hne hSdiv
          have hfn : S < f n x := by
            rw [hcoeff n]; exact (div_lt_iff₀ (hh_pos x)).mp hn
          have hle := le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (f k x)) ⟨n, rfl⟩
          rw [hS] at hle
          exact not_lt_of_ge hle hfn
    · push Not at hbdd
      left; funext x
      rw [hfu x]
      refine le_antisymm (TINT_DEF_00015_ExtReal.le_posInf _) ?_
      by_contra hlt
      have hgt : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x)) < .posInf :=
        lt_of_not_ge hlt
      cases hS : TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x)) with
      | posInf => rw [hS] at hgt; exact False.elim hgt
      | negInf =>
        have h0 := le_extSup' (A := Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x)) ⟨0, rfl⟩
        rw [hS] at h0; exact False.elim h0
      | finite S =>
        obtain ⟨n, hn⟩ := hbdd (S / h x)
        have hfn : S < f n x := by rw [hcoeff n]; exact (div_lt_iff₀ (hh_pos x)).mp hn
        have hle := le_extSup' (A := Set.range fun k => TINT_DEF_00015_ExtReal.finite (f k x)) ⟨n, rfl⟩
        rw [hS] at hle; exact not_lt_of_ge hle hfn
  have hup_posInf : TINT_DEF_00057_upIntegral D (fun _ => .posInf) = .posInf := by
    by_cases hmem : (fun _ : Fin 2 => TINT_DEF_00015_ExtReal.posInf) ∈ TINT_DEF_00057_UpCone D
    · have hup := TINT_PRO_00067_upCone_props D
      refine le_antisymm (TINT_DEF_00015_ExtReal.le_posInf _) ?_
      by_contra hlt
      have hgt : TINT_DEF_00057_upIntegral D (fun _ => .posInf) < .posInf := lt_of_not_ge hlt
      cases hI : TINT_DEF_00057_upIntegral D (fun _ => .posInf) with
      | posInf => rw [hI] at hgt; exact False.elim hgt
      | negInf => exact False.elim ((upCone_ne_negInf D hmem).2 hI)
      | finite R =>
        have hR1 : (fun x : Fin 2 => (R + 1) * h x) ∈ D.lattice.carrier := ⟨R + 1, rfl⟩
        have hle := hup.2.2.1 (hup.2.1 hR1).1 hmem fun _ => TINT_DEF_00015_ExtReal.le_posInf _
        rw [(hup.2.1 hR1).2, hI_val (R + 1), hI] at hle
        have : R + 1 ≤ R := hle
        linarith
    · unfold TINT_DEF_00057_upIntegral; rw [dif_neg hmem]
  have hL1_char : ∀ f : Fin 2 → TINT_DEF_00015_ExtReal,
      f ∈ TINT_DEF_00058_DaniellL1 D ↔ ∃ c : ℝ, f = ofRealFun (fun x => c * h x) := by
    intro f
    constructor
    · rintro ⟨L, hlo, hupf⟩
      have hup_p := TINT_PRO_00067_upCone_props D
      -- Existen `u ∈ UpCone` con `f ≤ u`, `I_↑(u) < L + 1` y `v ∈ DownCone` con `v ≤ f`, `L - 1 < I_↓(v)`
      obtain ⟨_, ⟨u, hu, hfu, rfl⟩, hult⟩ := exists_lt_of_extInf_lt'
        (show TINT_DEF_00058_upperIntegral D f < .finite (L + 1) by rw [hupf]; show L < L + 1; linarith)
      have hlo_sup := lowerIntegral_eq_extSup_downCone D f
      obtain ⟨_, ⟨v, hv, hvf, rfl⟩, hvgt⟩ := exists_lt_of_lt_extSup'
        (show TINT_DEF_00015_ExtReal.finite (L - 1) < _ by rw [← hlo_sup, hlo]; show L - 1 < L; linarith)
      rcases hup_char u hu with rfl | ⟨cu, rfl⟩
      · rw [hup_posInf] at hult; exact False.elim hult
      rcases hup_char (fun x => -v x) hv with hvn | ⟨cv, hveq⟩
      · have : TINT_DEF_00057_downIntegral D v = .negInf := by
          unfold TINT_DEF_00057_downIntegral; rw [hvn, hup_posInf]; rfl
        rw [this] at hvgt; exact False.elim hvgt
      -- `f 0` y `f 1` son finitos
      have hf_fin : ∀ x : Fin 2, ∃ r : ℝ, f x = .finite r := fun x => by
        have h1 := hfu x
        have h2 := hvf x
        have hvx : v x = .finite (-(cv * h x)) := by
          have := congrFun hveq x
          have hneg := congrArg (fun z : TINT_DEF_00015_ExtReal => -z) this
          simpa [TINT_DEF_00015_ExtReal.neg_neg, ofRealFun] using hneg
        rw [hvx] at h2
        cases hfx : f x with
        | posInf => rw [hfx] at h1; exact False.elim h1
        | negInf => rw [hfx] at h2; exact False.elim h2
        | finite r => exact ⟨r, rfl⟩
      obtain ⟨r0, hr0⟩ := hf_fin 0
      obtain ⟨r1, hr1⟩ := hf_fin 1
      -- `Ī(f) ≤ max r0 (r1 / 2)` y `min r0 (r1 / 2) ≤ I̲(f)`, pero también recíprocamente:
      -- todo `u = c h ≥ f` satisface `max r0 (r1 / 2) ≤ c`, luego `max r0 (r1 / 2) ≤ L`
      -- y todo `v = c h ≤ f` satisface `c ≤ min r0 (r1 / 2)`, luego `L ≤ min r0 (r1 / 2)`
      have hmax_le : max r0 (r1 / 2) ≤ L := by
        have hle : TINT_DEF_00015_ExtReal.finite (max r0 (r1 / 2)) ≤ TINT_DEF_00058_upperIntegral D f := by
          refine le_extInf' ?_
          rintro _ ⟨w, hw, hfw, rfl⟩
          rcases hup_char w hw with rfl | ⟨cw, rfl⟩
          · rw [hup_posInf]; exact TINT_DEF_00015_ExtReal.le_posInf _
          · rw [(hup_p.2.1 ⟨cw, rfl⟩).2, hI_val cw]
            have h0 : r0 ≤ cw := by
              have := hfw 0; rw [hr0] at this; change r0 ≤ cw * h 0 at this; rwa [hh0, mul_one] at this
            have h1 : r1 / 2 ≤ cw := by
              have := hfw 1; rw [hr1] at this; change r1 ≤ cw * h 1 at this; rw [hh1] at this; linarith
            exact max_le h0 h1
        rw [hupf] at hle; exact hle
      have hle_min : L ≤ min r0 (r1 / 2) := by
        have hle : TINT_DEF_00058_lowerIntegral D f ≤ .finite (min r0 (r1 / 2)) := by
          rw [lowerIntegral_eq_extSup_downCone D f]
          refine extSup_le' ?_
          rintro _ ⟨w, hw, hwf, rfl⟩
          rcases hup_char (fun x => -w x) hw with hwn | ⟨cw, hweq⟩
          · unfold TINT_DEF_00057_downIntegral; rw [hwn, hup_posInf]; exact TINT_DEF_00015_ExtReal.negInf_le _
          · have hIv : TINT_DEF_00057_downIntegral D w = .finite (-cw) := by
              unfold TINT_DEF_00057_downIntegral; rw [hweq, (hup_p.2.1 ⟨cw, rfl⟩).2, hI_val cw]; rfl
            rw [hIv]
            have hwx : ∀ x, w x = .finite (-(cw * h x)) := fun x => by
              have := congrFun hweq x
              have hneg := congrArg (fun z : TINT_DEF_00015_ExtReal => -z) this
              simpa [TINT_DEF_00015_ExtReal.neg_neg, ofRealFun] using hneg
            have h0 : -cw ≤ r0 := by
              have := hwf 0; rw [hr0, hwx 0] at this; change -(cw * h 0) ≤ r0 at this
              rwa [hh0, mul_one] at this
            have h1 : -cw ≤ r1 / 2 := by
              have := hwf 1; rw [hr1, hwx 1] at this; change -(cw * h 1) ≤ r1 at this
              rw [hh1] at this; linarith
            exact le_min h0 h1
        rw [hlo] at hle; exact hle
      have heq_r : r1 = 2 * r0 := by
        have h1 : r0 ≤ r1 / 2 := le_trans (le_max_left _ _) (le_trans hmax_le (le_trans hle_min (min_le_right _ _)))
        have h2 : r1 / 2 ≤ r0 := le_trans (le_max_right _ _) (le_trans hmax_le (le_trans hle_min (min_le_left _ _)))
        linarith
      refine ⟨r0, ?_⟩
      funext x; fin_cases x
      · simp [ofRealFun, hr0, hh0]
      · simp [ofRealFun, hr1, hh1, heq_r]; ring
    · rintro ⟨c, rfl⟩
      exact (daniell_ofReal_mem D ⟨c, rfl⟩).1
  have hI_ext : ∀ c : ℝ, TINT_DEF_00058_daniellIntegral D (ofRealFun (fun x => c * h x)) = c := fun c => by
    rw [(daniell_ofReal_mem D ⟨c, rfl⟩).2, hI_val c]
  -- Parte (2): ninguna `(M, μ)` representa `ℒ¹(I)`
  have hnoRep : ¬ ∃ (M : TINT_DEF_00017_SigmaAlgebra (Fin 2)) (μ : TINT_DEF_00020_Measure M),
      (∀ f, TINT_DEF_00028_L1Integrable μ f ↔ f ∈ TINT_DEF_00058_DaniellL1 D) ∧
      (∀ f ∈ TINT_DEF_00058_DaniellL1 D,
        TINT_DEF_00028_l1Integral μ f = TINT_DEF_00058_daniellIntegral D f) := by
    rintro ⟨M, μ, hiff, hint⟩
    have hh_L1 : ofRealFun h ∈ TINT_DEF_00058_DaniellL1 D :=
      (hL1_char _).mpr ⟨1, by funext x; simp [ofRealFun]⟩
    have hh_μ : TINT_DEF_00028_L1Integrable μ (ofRealFun h) := (hiff _).mpr hh_L1
    -- `1 = fun _ => .finite 1` es `M`-medible y `0 ≤ 1 ≤ h`, luego `1 ∈ ℒ¹(μ) = ℒ¹(I)`
    have h1_le_h : ∀ x : Fin 2, extPosPart (.finite 1) ≤ extPosPart (ofRealFun h x) := fun x => by
      fin_cases x
      · simp [ofRealFun, h, extPosPart_finite]
      · have hh1' : h ⟨1, by omega⟩ = 2 := hh1
        simp only [ofRealFun, extPosPart_finite, hh1']
        rw [max_eq_left zero_le_one, max_eq_left (by norm_num : (0 : ℝ) ≤ 2),
          ofReal_of_nonneg zero_le_one, ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        show (1 : ℝ) ≤ 2; norm_num
    have h1_pos_fin : TINT_DEF_00026_nnIntegral μ (fun _ : Fin 2 => extPosPart (.finite 1)) < posInf :=
      lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 h1_le_h) hh_μ.2.1
    have h1_neg_fin : TINT_DEF_00026_nnIntegral μ (fun _ : Fin 2 => extNegPart (.finite 1)) < posInf := by
      have h0 : (fun _ : Fin 2 => extNegPart (.finite 1)) = fun _ => 0 := by
        funext x; rw [extNegPart_finite, max_eq_right (by norm_num), ofReal_of_nonneg le_rfl]; rfl
      rw [h0]
      have hzero : TINT_DEF_00026_nnIntegral μ (fun _ : Fin 2 => 0) = 0 :=
        (TINT_PRO_00032_zero_and_finite_ae μ
          (show TINT_DEF_00023_NNMeasurable M (fun _ => 0) from extMeasurable_const M (.finite 0))).1.mpr
          (ae_of_all μ fun _ => rfl)
      rw [hzero]; exact finite_lt_posInf 0 le_rfl
    have h1_μ : TINT_DEF_00028_L1Integrable μ (fun _ : Fin 2 => .finite 1) :=
      ⟨extMeasurable_const M (.finite 1), h1_pos_fin, h1_neg_fin⟩
    have h1_D : (fun _ : Fin 2 => TINT_DEF_00015_ExtReal.finite 1) ∈ TINT_DEF_00058_DaniellL1 D :=
      (hiff _).mp h1_μ
    obtain ⟨c, hc⟩ := (hL1_char _).mp h1_D
    have h0 := TINT_DEF_00015_ExtReal.finite.inj (congrFun hc 0)
    have h1 := TINT_DEF_00015_ExtReal.finite.inj (congrFun hc 1)
    simp only [hh0, hh1, mul_one] at h0 h1
    linarith
  -- Parte (3): familia infinita `μ_t` en `𝒫(Fin 2)` para `t ∈ [0, 1/2]`
  have hfam : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      ∃ μ : TINT_DEF_00020_Measure (TINT_DEF_00020_powersetSigma (Fin 2)),
        μ {(0 : Fin 2)} = ofReal (1 - 2 * t) ∧
        μ {(1 : Fin 2)} = ofReal t ∧
        (∀ f ∈ D.lattice.carrier, L1IntegrableR μ f ∧ l1IntegralR μ f = D.integral f) ∧
        (∃ g : Fin 2 → TINT_DEF_00015_ExtReal,
          TINT_DEF_00028_L1Integrable μ g ∧ g ∉ TINT_DEF_00058_DaniellL1 D) := by
    intro t ht0 ht1
    classical
    let w : Fin 2 → ℝ := ![1 - 2 * t, t]
    have hw_nn : ∀ x : Fin 2, 0 ≤ w x := fun x => by fin_cases x <;> dsimp [w] <;> linarith
    let μt : TINT_DEF_00020_Measure (TINT_DEF_00020_powersetSigma (Fin 2)) :=
      { toFun := fun A => ∑ x : Fin 2, if x ∈ A then ofReal (w x) else 0
        empty := by simp
        iUnion_disjoint := by
          intro E _ hdisj
          -- Cada `x : Fin 2` pertenece a lo sumo a un `E n`
          have hterm_x : ∀ x : Fin 2,
              (if x ∈ ⋃ n, E n then ofReal (w x) else 0) =
                TINT_DEF_00016_extSeries (fun n => if x ∈ E n then ofReal (w x) else 0) := by
            intro x
            by_cases hx : x ∈ ⋃ n, E n
            · rw [if_pos hx]
              obtain ⟨n₀, hxn₀⟩ := Set.mem_iUnion.mp hx
              have hvan : ∀ n, n₀ + 1 ≤ n → (if x ∈ E n then ofReal (w x) else 0) = 0 := by
                intro n hn
                have hnot : x ∉ E n := fun hxn =>
                  Set.disjoint_left.mp (hdisj (by omega : n ≠ n₀)) hxn hxn₀
                rw [if_neg hnot]
              rw [extSeries_eq_finset_sum_of_vanish hvan, Finset.sum_eq_single n₀]
              · rw [if_pos hxn₀]
              · intro n _ hne
                have hnot : x ∉ E n := fun hxn =>
                  Set.disjoint_left.mp (hdisj hne) hxn hxn₀
                rw [if_neg hnot]
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n₀)))
            · rw [if_neg hx]
              have hall : ∀ n, (if x ∈ E n then ofReal (w x) else 0) = 0 := fun n => by
                have hnot : x ∉ E n := fun hxn => hx (Set.mem_iUnion.mpr ⟨n, hxn⟩)
                rw [if_neg hnot]
              simp [hall, TINT_DEF_00016_extSeries_zero]
          rw [Finset.sum_congr rfl fun x _ => hterm_x x, TINT_THM_00022_finset_sum_extSeries] }
    have hμ0 : μt {(0 : Fin 2)} = ofReal (1 - 2 * t) := by
      dsimp only [μt]
      rw [Fin.sum_univ_two]; simp [w]
    have hμ1 : μt {(1 : Fin 2)} = ofReal t := by
      dsimp only [μt]
      rw [Fin.sum_univ_two]; simp [w]
    -- Integral de cualquier función no negativa `u : Fin 2 → ℝ` respecto de `μt`
    have hnn_fin2 : ∀ (u : Fin 2 → ℝ), (∀ x, 0 ≤ u x) →
        TINT_DEF_00026_nnIntegral μt (fun x => ofReal (u x)) =
          ofReal (u 0 * (1 - 2 * t) + u 1 * t) := by
      intro u hu
      let su : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00020_powersetSigma (Fin 2)) :=
        { toFun := u
          nonneg := hu
          finite_range := Set.toFinite _
          measurable := fun _ => trivial }
      have hto : (fun x => ofReal (u x)) = su.toNNFun := by
        funext x; simp [su, TINT_DEF_00024_SimpleNNFun.toNNFun, ofReal_of_nonneg (hu x)]
      rw [hto, TINT_PRO_00032_consistent_simple μt su]
      have hrepr : ∀ x : Fin 2, su x =
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), u i * TINT_DEF_00024_indicator ({i} : Set (Fin 2)) x := by
        intro x
        rw [Finset.sum_eq_single x]
        · simp [su, TINT_DEF_00024_indicator]
        · intro i _ hne; simp [TINT_DEF_00024_indicator, Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ x))
      rw [TINT_PRO_00031_repr_independent μt su Finset.univ u (fun i => {i})
        (fun i _ => hu i) (fun _ _ => trivial) hrepr, Fin.sum_univ_two, hμ0, hμ1,
        ofReal_of_nonneg (hu 0), ofReal_of_nonneg (hu 1),
        ofReal_of_nonneg (by linarith : 0 ≤ 1 - 2 * t), ofReal_of_nonneg ht0,
        finite_mul_finite, finite_mul_finite, finite_add_finite,
        ofReal_of_nonneg (by nlinarith [hu 0, hu 1])]
    refine ⟨μt, hμ0, hμ1, ?_, ?_⟩
    · rintro _ ⟨c, rfl⟩
      have hpos_eq : (fun x : Fin 2 => extPosPart (ofRealFun (fun y => c * h y) x)) =
          fun x => ofReal (max (c * h x) 0) := by
        funext x; exact extPosPart_finite (c * h x)
      have hneg_eq : (fun x : Fin 2 => extNegPart (ofRealFun (fun y => c * h y) x)) =
          fun x => ofReal (max (-(c * h x)) 0) := by
        funext x; exact extNegPart_finite (c * h x)
      have hpv := hnn_fin2 (fun x => max (c * h x) 0) (fun x => le_max_right _ _)
      have hnv := hnn_fin2 (fun x => max (-(c * h x)) 0) (fun x => le_max_right _ _)
      refine ⟨⟨fun _ => trivial, by rw [hpos_eq, hpv]; exact ofReal_lt_posInf _,
        by rw [hneg_eq, hnv]; exact ofReal_lt_posInf _⟩, ?_⟩
      unfold l1IntegralR TINT_DEF_00028_l1Integral
      rw [hpos_eq, hneg_eq, hpv, hnv,
        toReal_ofReal_of_nonneg (by nlinarith [le_max_right (c * h 0) 0, le_max_right (c * h 1) 0]),
        toReal_ofReal_of_nonneg (by nlinarith [le_max_right (-(c * h 0)) 0, le_max_right (-(c * h 1)) 0]),
        hI_val c, hh0, hh1]
      by_cases hc : 0 ≤ c
      · rw [max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · -- `g = fun _ => .finite 1 ∈ ℒ¹(μ_t) \ ℒ¹(I)`
      refine ⟨fun _ => .finite 1, ?_, ?_⟩
      · have hp : (fun _ : Fin 2 => extPosPart (.finite 1)) = fun _ => ofReal 1 := by
          funext _; rw [extPosPart_finite, max_eq_left zero_le_one]
        have hn : (fun _ : Fin 2 => extNegPart (.finite 1)) = fun _ => ofReal 0 := by
          funext _; rw [extNegPart_finite, max_eq_right (by norm_num)]
        refine ⟨fun _ => trivial, ?_, ?_⟩
        · rw [hp, hnn_fin2 (fun _ => 1) (fun _ => zero_le_one)]; exact ofReal_lt_posInf _
        · rw [hn, hnn_fin2 (fun _ => 0) (fun _ => le_rfl)]; exact ofReal_lt_posInf _
      · intro hmem
        obtain ⟨c, hc⟩ := (hL1_char _).mp hmem
        have h0 := TINT_DEF_00015_ExtReal.finite.inj (congrFun hc 0)
        have h1 := TINT_DEF_00015_ExtReal.finite.inj (congrFun hc 1)
        simp only [hh0, hh1, mul_one] at h0 h1
        linarith
  exact ⟨D, rfl, hI_val, hnoStone, hL1_char, hI_ext, hnoRep, hfam⟩

/-! ### `TINT-THM-00084` (§15.6.1, `AC_omega`): Reconstrucción exacta de Lebesgue en `ℝⁿ` -/

/-- Auxiliar: envoltura boreliana exterior con igual medida `λ_n` para conjuntos de medida
exterior finita en `ℝⁿ` (prueba directa vía `AC_omega`). -/
private lemma lebesgue_borel_cover_of_finite {n : ℕ} {E : Set (Fin n → ℝ)}
    (hfin : TINT_PRO_00027_lebesgueOuter n E < posInf) :
    ∃ G ∈ (TINT_DEF_00019_borelSigma n).sets, E ⊆ G ∧
      TINT_DEF_00022_lebesgueMeasure n G = TINT_PRO_00027_lebesgueOuter n E := by
  classical
  obtain ⟨L, hL, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  have hex : ∀ m : ℕ, ∃ U : ℕ → Option (TINT_DEF_00008_Rect n),
      E ⊆ ⋃ k, TINT_DEF_00022_boxSet (U k) ∧
      TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) <
        finite (L + 1 / ((m : ℝ) + 1)) (by positivity) := by
    intro m
    have hlt : TINT_DEF_00022_lebesgueOuterVal E < finite (L + 1 / ((m : ℝ) + 1)) (by positivity) := by
      change TINT_PRO_00027_lebesgueOuter n E < _
      rw [hLeq]
      show L < L + 1 / ((m : ℝ) + 1)
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨U, hcov, rfl⟩, hUlt⟩ := exists_lt_of_nnInf_lt hlt
    exact ⟨U, hcov, hUlt⟩
  let V : ℕ → Set (Fin n → ℝ) := fun m => ⋃ k, TINT_DEF_00022_boxSet ((hex m).choose k)
  have hV_open : ∀ m, TINT_DEF_00018_IsOpenN (V m) := fun m =>
    isOpenN_iUnion _ fun k => by
      cases (hex m).choose k with
      | none => exact isOpenN_empty n
      | some R => exact isOpenN_openBox R.lower R.upper
  have hV_borel : ∀ m, V m ∈ (TINT_DEF_00019_borelSigma n).sets := fun m =>
    TINT_DEF_00019_open_mem_borel (hV_open m)
  let G : Set (Fin n → ℝ) := ⋂ m, V m
  have hG_borel : G ∈ (TINT_DEF_00019_borelSigma n).sets :=
    (TINT_DEF_00019_borelSigma n).iInter_mem V hV_borel
  have hEG : E ⊆ G := Set.subset_iInter fun m => (hex m).choose_spec.1
  have hle_m : ∀ m : ℕ, TINT_DEF_00022_lebesgueMeasure n G ≤
      finite (L + 1 / ((m : ℝ) + 1)) (by linarith [hL, show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]) := fun m => by
    have h1 : TINT_PRO_00027_lebesgueOuter n G ≤ TINT_PRO_00027_lebesgueOuter n (V m) :=
      (TINT_PRO_00027_lebesgueOuter n).mono (Set.iInter_subset V m)
    have h2 : TINT_PRO_00027_lebesgueOuter n (V m) ≤
        TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol ((hex m).choose k)) :=
      nnInf_le ⟨(hex m).choose, Set.Subset.rfl, rfl⟩
    exact le_trans h1 (le_trans h2 (le_of_lt (hex m).choose_spec.2))
  have hG_eq : TINT_DEF_00022_lebesgueMeasure n G = TINT_PRO_00027_lebesgueOuter n E := by
    refine le_antisymm ?_ ((TINT_PRO_00027_lebesgueOuter n).mono hEG)
    have hG_fin : TINT_DEF_00022_lebesgueMeasure n G < posInf :=
      lt_of_le_of_lt (hle_m 0) (finite_lt_posInf _ _)
    obtain ⟨rG, hrG, hGeq⟩ := (lt_posInf_iff_exists_finite _).mp hG_fin
    rw [hGeq, hLeq]
    show rG ≤ L
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have h1 := hle_m m; rw [hGeq] at h1
    have h2 : rG ≤ L + 1 / ((m : ℝ) + 1) := h1
    linarith
  exact ⟨G, hG_borel, hEG, hG_eq⟩

/-- Auxiliar: encierro boreliano `F ⊆ E ⊆ G` con `λ_n(G \ F) = 0` para todo `E ∈ ℒ(ℝⁿ)`. -/
private lemma lebesgue_borel_sandwich {n : ℕ} {E : Set (Fin n → ℝ)}
    (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) :
    ∃ F G : Set (Fin n → ℝ),
      F ∈ (TINT_DEF_00019_borelSigma n).sets ∧ G ∈ (TINT_DEF_00019_borelSigma n).sets ∧
      F ⊆ E ∧ E ⊆ G ∧ TINT_DEF_00022_lebesgueMeasure n (G \ F) = 0 := by
  classical
  let Q : ℕ → Set (Fin n → ℝ) := fun k =>
    TINT_DEF_00018_closedBox (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1)
  have hQ_borel : ∀ k, Q k ∈ (TINT_DEF_00019_borelSigma n).sets := fun k =>
    TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _)
  have hQ_meas : ∀ k, Q k ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun k =>
    TINT_THM_00025_borel_subset_lebesgue n (hQ_borel k)
  have hQ_fin : ∀ k, TINT_DEF_00022_lebesgueMeasure n (Q k) < posInf := fun k => by
    change TINT_PRO_00027_lebesgueOuter n (Q k) < posInf
    rw [TINT_THM_00025_box_vol.1 _ _ (fun _ => by linarith)]
    exact finite_lt_posInf _ _
  have hQ_cov : (⋃ k, Q k) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q, TINT_DEF_00018_closedBox, Set.mem_setOf_eq]
    by_cases hn : n = 0
    · subst hn; exact ⟨0, fun i => Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let M := Finset.univ.sup' hne (fun i : Fin n => |x i|)
      obtain ⟨k, hk⟩ := exists_nat_gt M
      refine ⟨k, fun i => abs_le.mp (by linarith [Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)])⟩
  have hstep : ∀ k : ℕ, ∃ Fk Gk : Set (Fin n → ℝ),
      Fk ∈ (TINT_DEF_00019_borelSigma n).sets ∧ Gk ∈ (TINT_DEF_00019_borelSigma n).sets ∧
      Fk ⊆ E ∩ Q k ∧ E ∩ Q k ⊆ Gk ∧ TINT_DEF_00022_lebesgueMeasure n (Gk \ Fk) = 0 := by
    intro k
    have hEk_meas := (TINT_DEF_00022_lebesgueSigma n).inter_mem hE (hQ_meas k)
    have hEk_fin : TINT_PRO_00027_lebesgueOuter n (E ∩ Q k) < posInf :=
      lt_of_le_of_lt ((TINT_PRO_00027_lebesgueOuter n).mono Set.inter_subset_right) (hQ_fin k)
    obtain ⟨Gk, hGk_b, hEk_sub_Gk, hGk_eq⟩ := lebesgue_borel_cover_of_finite hEk_fin
    have hCk_meas := (TINT_DEF_00022_lebesgueSigma n).sdiff_mem (hQ_meas k) hEk_meas
    have hCk_fin : TINT_PRO_00027_lebesgueOuter n (Q k \ (E ∩ Q k)) < posInf :=
      lt_of_le_of_lt ((TINT_PRO_00027_lebesgueOuter n).mono Set.sdiff_subset) (hQ_fin k)
    obtain ⟨Hk, hHk_b, hCk_sub_Hk, hHk_eq⟩ := lebesgue_borel_cover_of_finite hCk_fin
    let Fk := Q k \ Hk
    have hFk_b : Fk ∈ (TINT_DEF_00019_borelSigma n).sets :=
      (TINT_DEF_00019_borelSigma n).sdiff_mem (hQ_borel k) hHk_b
    have hFk_sub : Fk ⊆ E ∩ Q k := by
      intro x ⟨hxQ, hxnotH⟩
      refine ⟨?_, hxQ⟩
      by_contra hnotE
      exact hxnotH (hCk_sub_Hk ⟨hxQ, fun h => hnotE h.1⟩)
    -- `λ_n(Gk \ (E ∩ Q k)) = 0` y `λ_n((E ∩ Q k) \ Fk) ≤ λ_n(Hk \ (Q k \ (E ∩ Q k))) = 0`
    have hdiff1 : TINT_DEF_00022_lebesgueMeasure n (Gk \ (E ∩ Q k)) = 0 := by
      have hsp := (TINT_PRO_00026_mono_and_sdiff (TINT_DEF_00022_lebesgueMeasure n)
        hEk_meas (TINT_THM_00025_borel_subset_lebesgue n hGk_b) hEk_sub_Gk).2.2 hEk_fin
      have hGk_eq' : TINT_DEF_00022_lebesgueMeasure n Gk =
          TINT_DEF_00022_lebesgueMeasure n (E ∩ Q k) := hGk_eq
      rw [hsp, hGk_eq']
      obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hEk_fin
      have hreq' : TINT_DEF_00022_lebesgueMeasure n (E ∩ Q k) = finite r hr := hreq
      rw [hreq']
      change ofReal (r - r) = 0
      rw [sub_self, ofReal_of_nonneg le_rfl]; rfl
    have hdiff2 : TINT_DEF_00022_lebesgueMeasure n (Hk \ (Q k \ (E ∩ Q k))) = 0 := by
      have hsp := (TINT_PRO_00026_mono_and_sdiff (TINT_DEF_00022_lebesgueMeasure n)
        hCk_meas (TINT_THM_00025_borel_subset_lebesgue n hHk_b) hCk_sub_Hk).2.2 hCk_fin
      have hHk_eq' : TINT_DEF_00022_lebesgueMeasure n Hk =
          TINT_DEF_00022_lebesgueMeasure n (Q k \ (E ∩ Q k)) := hHk_eq
      rw [hsp, hHk_eq']
      obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hCk_fin
      have hreq' : TINT_DEF_00022_lebesgueMeasure n (Q k \ (E ∩ Q k)) = finite r hr := hreq
      rw [hreq']
      change ofReal (r - r) = 0
      rw [sub_self, ofReal_of_nonneg le_rfl]; rfl
    have hsub_union : Gk \ Fk ⊆ (Gk \ (E ∩ Q k)) ∪ (Hk \ (Q k \ (E ∩ Q k))) := by
      intro x ⟨hxG, hxnotF⟩
      by_cases hxEk : x ∈ E ∩ Q k
      · right
        have hxH : x ∈ Hk := by
          by_contra hnotH; exact hxnotF ⟨hxEk.2, hnotH⟩
        exact ⟨hxH, fun h => h.2 hxEk⟩
      · exact Or.inl ⟨hxG, hxEk⟩
    have hGF0 : TINT_DEF_00022_lebesgueMeasure n (Gk \ Fk) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      calc TINT_PRO_00027_lebesgueOuter n (Gk \ Fk)
          ≤ TINT_PRO_00027_lebesgueOuter n ((Gk \ (E ∩ Q k)) ∪ (Hk \ (Q k \ (E ∩ Q k)))) :=
              (TINT_PRO_00027_lebesgueOuter n).mono hsub_union
        _ ≤ TINT_PRO_00027_lebesgueOuter n (Gk \ (E ∩ Q k)) +
              TINT_PRO_00027_lebesgueOuter n (Hk \ (Q k \ (E ∩ Q k))) :=
              (TINT_PRO_00027_lebesgueOuter n).union_le _ _
        _ = 0 := by change TINT_DEF_00022_lebesgueMeasure n _ + TINT_DEF_00022_lebesgueMeasure n _ = 0; rw [hdiff1, hdiff2, add_zero]
    exact ⟨Fk, Gk, hFk_b, hGk_b, hFk_sub, hEk_sub_Gk, hGF0⟩
  let F : Set (Fin n → ℝ) := ⋃ k, (hstep k).choose
  let G : Set (Fin n → ℝ) := ⋃ k, (hstep k).choose_spec.choose
  have hF_b : F ∈ (TINT_DEF_00019_borelSigma n).sets :=
    (TINT_DEF_00019_borelSigma n).iUnion_mem _ fun k => (hstep k).choose_spec.choose_spec.1
  have hG_b : G ∈ (TINT_DEF_00019_borelSigma n).sets :=
    (TINT_DEF_00019_borelSigma n).iUnion_mem _ fun k => (hstep k).choose_spec.choose_spec.2.1
  have hFE : F ⊆ E := by
    intro x hx; obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    exact ((hstep k).choose_spec.choose_spec.2.2.1 hxk).1
  have hEG : E ⊆ G := by
    intro x hx
    have hxU : x ∈ ⋃ k, Q k := hQ_cov.symm ▸ Set.mem_univ x
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
    exact Set.mem_iUnion.mpr ⟨k, (hstep k).choose_spec.choose_spec.2.2.2.1 ⟨hx, hxk⟩⟩
  have hGF_sub : G \ F ⊆ ⋃ k, ((hstep k).choose_spec.choose \ (hstep k).choose) := by
    intro x ⟨hxG, hxnotF⟩
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxG
    exact Set.mem_iUnion.mpr ⟨k, hxk, fun h => hxnotF (Set.mem_iUnion.mpr ⟨k, h⟩)⟩
  have hGF0 : TINT_DEF_00022_lebesgueMeasure n (G \ F) = 0 := by
    refine le_antisymm ?_ (zero_le _)
    calc TINT_PRO_00027_lebesgueOuter n (G \ F)
        ≤ TINT_PRO_00027_lebesgueOuter n (⋃ k, ((hstep k).choose_spec.choose \ (hstep k).choose)) :=
            (TINT_PRO_00027_lebesgueOuter n).mono hGF_sub
      _ ≤ TINT_DEF_00016_extSeries (fun k => TINT_PRO_00027_lebesgueOuter n
            ((hstep k).choose_spec.choose \ (hstep k).choose)) :=
            (TINT_PRO_00027_lebesgueOuter n).iUnion_le _
      _ = 0 := by
            have h0 : ∀ k, TINT_PRO_00027_lebesgueOuter n
                ((hstep k).choose_spec.choose \ (hstep k).choose) = 0 :=
              fun k => (hstep k).choose_spec.choose_spec.2.2.2.2
            have hfun : (fun k => TINT_PRO_00027_lebesgueOuter n
                ((hstep k).choose_spec.choose \ (hstep k).choose)) = fun _ => 0 := funext h0
            rw [hfun]; exact TINT_DEF_00016_extSeries_zero
  exact ⟨F, G, hF_b, hG_b, hFE, hEG, hGF0⟩

/-- Auxiliar: para toda `g ∈ C_c(ℝⁿ)` no negativa y cualquier caja envolvente `Q`,
`∫_{ℝⁿ} g dλ_n = TINT_DEF_00008_integral Q g`, probado directamente por sumas de Darboux
y `TINT_THM_00025_box_vol` (prueba directa sin Fubini). -/
private lemma lebesgue_integral_eq_riemann_of_ccRn_nonneg {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} (hg : CcRn g) (hgnn : ∀ x, 0 ≤ g x)
    (Q : TINT_DEF_00008_Rect n) (hQ : suppN g ⊆ Q.toSet) :
    L1IntegrableR (TINT_DEF_00022_lebesgueMeasure n) g ∧
    l1IntegralR (TINT_DEF_00022_lebesgueMeasure n) g = TINT_DEF_00008_integral Q g := by
  classical
  have hg_cont : Continuous g := hg.1
  -- 1. `g` es Borel-medible, luego Lebesgue-medible
  have hg_borel : TINT_DEF_00023_RealMeasurable (TINT_DEF_00019_borelSigma n) g := by
    refine (TINT_PRO_00029_continuous_borel_measurable (n := n)).2.1 g fun x ε hε => ?_
    have hnhds : { y : Fin n → ℝ | |g y - g x| < ε } ∈ nhds x :=
      (isOpen_lt ((hg_cont.sub continuous_const).abs) continuous_const).mem_nhds (by simp [hε])
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hsub⟩ := hnhds
    refine ⟨δ, hδ, fun y hy => hsub ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i; simpa [Real.dist_eq] using hy i
  have hg_meas : TINT_DEF_00023_RealMeasurable (TINT_DEF_00022_lebesgueSigma n) g :=
    fun a => TINT_THM_00025_borel_subset_lebesgue n (hg_borel a)
  -- 2. `g` es Riemann-integrable sobre `Q` (con acotación `0 ≤ g ≤ M`)
  have hQ_riem : g ∈ TINT_DEF_00008_RiemannSet Q := by
    -- Aprovechamos `TINT_EXA_00008_ccRn_riemann` o directamente la continuidad uniforme en `Q`
    -- (ya sabemos `g` continua en `ℝⁿ`, acotada en `Q` compacto por `TINT_THM_00023_heine_borel_box`)
    have hQ_comp : TINT_DEF_00018_IsCompactN Q.toSet :=
      TINT_THM_00023_heine_borel_box Q.lower Q.upper (fun i => le_of_lt (Q.lt i))
    have hunif : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Q.toSet, ∀ z ∈ Q.toSet,
        (∀ i, |y i - z i| < δ) → |g y - g z| < ε := by
      intro ε hε
      let 𝒰 : Set (Set (Fin n → ℝ)) :=
        { U | ∃ (x : Fin n → ℝ) (r : ℝ), x ∈ Q.toSet ∧ 0 < r ∧
          U = TINT_DEF_00008_ballInf x (r / 2) ∧
          ∀ y, y ∈ TINT_DEF_00008_ballInf x r → |g y - g x| < ε / 2 }
      have h𝒰_open : ∀ U ∈ 𝒰, TINT_DEF_00018_IsOpenN U := by
        rintro U ⟨x, r, _, _, rfl, _⟩; exact isOpenN_ballInf x (r / 2)
      have h𝒰_cov : Q.toSet ⊆ ⋃₀ 𝒰 := by
        intro x hx
        have hnhds : { y : Fin n → ℝ | |g y - g x| < ε / 2 } ∈ nhds x :=
          (isOpen_lt ((hg_cont.sub continuous_const).abs) continuous_const).mem_nhds (by simp [half_pos hε])
        rw [Metric.mem_nhds_iff] at hnhds
        obtain ⟨r, hr, hsub⟩ := hnhds
        refine ⟨TINT_DEF_00008_ballInf x (r / 2), ⟨x, r, hx, hr, rfl, fun y hy => hsub ?_⟩, ?_⟩
        · rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; simpa [Real.dist_eq] using hy i
        · intro i; simp [half_pos hr]
      obtain ⟨ℱ, hℱ_sub, hℱ_cov⟩ := hQ_comp 𝒰 h𝒰_open h𝒰_cov
      have hℱ_ne : ℱ.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := Q.toSet_nonempty
        obtain ⟨U, hU⟩ := Set.mem_iUnion.mp (hℱ_cov hx₀)
        exact ⟨U, (Set.mem_iUnion.mp hU).1⟩
      let radOf : Set (Fin n → ℝ) → ℝ := fun U =>
        if h : U ∈ 𝒰 then h.choose_spec.choose / 2 else 1
      have hrad_pos : ∀ U ∈ ℱ, 0 < radOf U := fun U hU => by
        have hm := hℱ_sub hU; simp only [radOf, dif_pos hm]; exact half_pos hm.choose_spec.choose_spec.2.1
      let δ : ℝ := ℱ.inf' hℱ_ne radOf
      have hδ : 0 < δ := (Finset.lt_inf'_iff hℱ_ne).mpr hrad_pos
      refine ⟨δ, hδ, fun y hy z hz hyz => ?_⟩
      obtain ⟨U, hU⟩ := Set.mem_iUnion.mp (hℱ_cov hy)
      obtain ⟨hUℱ, hyU⟩ := Set.mem_iUnion.mp hU
      have hU𝒰 := hℱ_sub hUℱ
      set x := hU𝒰.choose
      set r := hU𝒰.choose_spec.choose
      have hspec := hU𝒰.choose_spec.choose_spec
      have hr2 : δ ≤ r / 2 := by
        have hle := Finset.inf'_le radOf hUℱ; dsimp only [radOf] at hle; rwa [dif_pos hU𝒰] at hle
      have hyB : y ∈ TINT_DEF_00008_ballInf x (r / 2) := hspec.2.2.1 ▸ hyU
      have hyBr : y ∈ TINT_DEF_00008_ballInf x r := fun i => lt_trans (hyB i) (half_lt_self hspec.2.1)
      have hzBr : z ∈ TINT_DEF_00008_ballInf x r := fun i => by
        have htri : |z i - x i| ≤ |z i - y i| + |y i - x i| := by
          simpa [sub_add_sub_cancel] using abs_add_le (z i - y i) (y i - x i)
        have hzy : |z i - y i| < δ := by rw [abs_sub_comm]; exact hyz i
        linarith [hyB i]
      have htri : |g y - g z| ≤ |g y - g x| + |g z - g x| := by
        calc |g y - g z| = |(g y - g x) + -(g z - g x)| := by ring_nf
          _ ≤ |g y - g x| + |-(g z - g x)| := abs_add_le _ _
          _ = |g y - g x| + |g z - g x| := by rw [abs_neg]
      linarith [hspec.2.2.2 y hyBr, hspec.2.2.2 z hzBr]
    have hbd : ∃ m M : ℝ, ∀ y ∈ Q.toSet, m ≤ g y ∧ g y ≤ M := by
      let 𝒰 : Set (Set (Fin n → ℝ)) :=
        { U | ∃ (x : Fin n → ℝ) (r : ℝ), x ∈ Q.toSet ∧ 0 < r ∧
          U = TINT_DEF_00008_ballInf x r ∧ ∀ y, y ∈ U → |g y - g x| < 1 }
      have h𝒰_open : ∀ U ∈ 𝒰, TINT_DEF_00018_IsOpenN U := by
        rintro U ⟨x, r, _, _, rfl, _⟩; exact isOpenN_ballInf x r
      have h𝒰_cov : Q.toSet ⊆ ⋃₀ 𝒰 := by
        intro x hx
        have hnhds : { y : Fin n → ℝ | |g y - g x| < 1 } ∈ nhds x :=
          (isOpen_lt ((hg_cont.sub continuous_const).abs) continuous_const).mem_nhds (by simp)
        rw [Metric.mem_nhds_iff] at hnhds
        obtain ⟨r, hr, hsub⟩ := hnhds
        refine ⟨TINT_DEF_00008_ballInf x r, ⟨x, r, hx, hr, rfl, fun y hy => hsub ?_⟩, fun i => by simp [hr]⟩
        rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; simpa [Real.dist_eq] using hy i
      obtain ⟨ℱ, hℱ_sub, hℱ_cov⟩ := hQ_comp 𝒰 h𝒰_open h𝒰_cov
      let M : ℝ := 1 + ∑ U ∈ ℱ, (if h : U ∈ 𝒰 then |g h.choose| else 0)
      refine ⟨-M, M, fun y hy => ?_⟩
      obtain ⟨U, hU⟩ := Set.mem_iUnion.mp (hℱ_cov hy)
      obtain ⟨hUℱ, hyU⟩ := Set.mem_iUnion.mp hU
      have hU𝒰 := hℱ_sub hUℱ
      have h1 : |g y - g hU𝒰.choose| < 1 := hU𝒰.choose_spec.choose_spec.2.2.2 y hyU
      have h2 : |g hU𝒰.choose| ≤ ∑ V ∈ ℱ, (if h : V ∈ 𝒰 then |g h.choose| else 0) := by
        have hle := Finset.single_le_sum (f := fun V => if h : V ∈ 𝒰 then |g h.choose| else 0)
          (fun V _ => by split_ifs <;> positivity) hUℱ
        rwa [dif_pos hU𝒰] at hle
      have habs : |g y| ≤ M := by
        have htri : |g y| ≤ |g y - g hU𝒰.choose| + |g hU𝒰.choose| := by
          simpa [sub_add_cancel] using abs_add_le (g y - g hU𝒰.choose) (g hU𝒰.choose)
        dsimp only [M]; linarith
      exact abs_le.mp habs
    obtain ⟨m, M, hbd'⟩ := hbd
    refine (TINT_PRO_00016_darboux_criterion hbd').mpr fun ε hε => ?_
    have hVpos : 0 < Q.vol := Q.vol_pos
    obtain ⟨δ, hδ, hosc⟩ := hunif (ε / (2 * Q.vol)) (by positivity)
    let Lmax : ℝ := 1 + ∑ i : Fin n, (Q.upper i - Q.lower i)
    obtain ⟨N, hN⟩ := exists_nat_gt (Lmax / δ)
    have hNpos : 0 < N := by
      by_contra h0; have : N = 0 := by omega
      subst this
      have hLpos : 0 < Lmax := by
        dsimp only [Lmax]; have : (0 : ℝ) ≤ ∑ i : Fin n, (Q.upper i - Q.lower i) :=
          Finset.sum_nonneg fun i _ => le_of_lt (sub_pos.mpr (Q.lt i))
        linarith
      have : (0 : ℝ) < Lmax / δ := by positivity
      linarith
    have hNwid : ∀ i : Fin n, (Q.upper i - Q.lower i) / (N : ℝ) < δ := fun i => by
      have hle : Q.upper i - Q.lower i < Lmax := by
        have h1 : Q.upper i - Q.lower i ≤ ∑ j : Fin n, (Q.upper j - Q.lower j) :=
          Finset.single_le_sum (fun j _ => le_of_lt (sub_pos.mpr (Q.lt j))) (Finset.mem_univ i)
        dsimp only [Lmax]; linarith
      have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      rw [div_lt_iff₀ hNposR]
      have h2 := (div_lt_iff₀ hδ).mp hN
      linarith
    let P : TINT_DEF_00008_ProdPartition Q := fun i =>
      TINT_LEM_00003_equidistant (Q.lt i) N hNpos
    refine ⟨P, ?_⟩
    unfold TINT_DEF_00008_upperSum TINT_DEF_00008_lowerSum
    rw [← Finset.sum_sub_distrib]
    have hsub_le : ∀ k : TINT_DEF_00008_SubIdx P,
        TINT_DEF_00008_subSup g P k * (TINT_DEF_00008_subRect P k).vol -
          TINT_DEF_00008_subInf g P k * (TINT_DEF_00008_subRect P k).vol ≤
        (ε / (2 * Q.vol)) * (TINT_DEF_00008_subRect P k).vol := by
      intro k
      have hvpos : 0 ≤ (TINT_DEF_00008_subRect P k).vol := le_of_lt (TINT_DEF_00008_subRect P k).vol_pos
      have hne : (g '' (TINT_DEF_00008_subRect P k).toSet).Nonempty :=
        (TINT_DEF_00008_subRect P k).toSet_nonempty.image g
      have hdiff_le : ∀ y ∈ (TINT_DEF_00008_subRect P k).toSet,
          ∀ z ∈ (TINT_DEF_00008_subRect P k).toSet, g y - g z ≤ ε / (2 * Q.vol) := by
        intro y hy z hz
        have hdist : ∀ i, |y i - z i| < δ := fun i => by
          have hw := (TINT_LEM_00003_equidistant_mesh (Q.lt i) N hNpos).2.1 (k i)
          have hyi : (P i).leftPt (k i) ≤ y i ∧ y i ≤ (P i).rightPt (k i) := hy i
          have hzi : (P i).leftPt (k i) ≤ z i ∧ z i ≤ (P i).rightPt (k i) := hz i
          have hle : |y i - z i| ≤ (P i).width (k i) := by
            unfold TratadoIntegracion.Chapter2.Partitions.TINT_DEF_00003_Partition.width
            exact abs_le.mpr ⟨by linarith [hyi.1, hzi.2], by linarith [hyi.2, hzi.1]⟩
          exact lt_of_le_of_lt (hw ▸ hle) (hNwid i)
        exact le_of_lt (lt_of_le_of_lt (le_abs_self _)
          (hosc y (subRect_subset P k hy) z (subRect_subset P k hz) hdist))
      have hsup_le : TINT_DEF_00008_subSup g P k ≤ TINT_DEF_00008_subInf g P k + ε / (2 * Q.vol) := by
        refine csSup_le hne ?_
        rintro _ ⟨y, hy, rfl⟩
        have hinf_ge : g y - ε / (2 * Q.vol) ≤ TINT_DEF_00008_subInf g P k := by
          refine le_csInf hne ?_; rintro _ ⟨z, hz, rfl⟩; linarith [hdiff_le y hy z hz]
        linarith
      nlinarith
    calc ∑ k : TINT_DEF_00008_SubIdx P,
          (TINT_DEF_00008_subSup g P k * (TINT_DEF_00008_subRect P k).vol -
            TINT_DEF_00008_subInf g P k * (TINT_DEF_00008_subRect P k).vol)
        ≤ ∑ k : TINT_DEF_00008_SubIdx P, (ε / (2 * Q.vol)) * (TINT_DEF_00008_subRect P k).vol :=
          Finset.sum_le_sum fun k _ => hsub_le k
      _ = (ε / (2 * Q.vol)) * Q.vol := by rw [← Finset.mul_sum, TINT_PRO_00016_vol_decomp P]
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  -- 3. Para toda partición en rejilla `P` de `Q`: `lowerSum g P ≤ ∫ g dλ_n ≤ upperSum g P`
  have hbounds : ∀ P : TINT_DEF_00008_ProdPartition Q,
      ofReal (TINT_DEF_00008_lowerSum g P) ≤
        TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) (fun x => ofReal (g x)) ∧
      TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) (fun x => ofReal (g x)) ≤
        ofReal (TINT_DEF_00008_upperSum g P) := by
    intro P
    have hinf_nn : ∀ k : TINT_DEF_00008_SubIdx P, 0 ≤ TINT_DEF_00008_subInf g P k := fun k => by
      refine le_csInf ((TINT_DEF_00008_subRect P k).toSet_nonempty.image g) ?_
      rintro _ ⟨x, _, rfl⟩; exact hgnn x
    have hsup_nn : ∀ k : TINT_DEF_00008_SubIdx P, 0 ≤ TINT_DEF_00008_subSup g P k := fun k => by
      obtain ⟨x, hx⟩ := (TINT_DEF_00008_subRect P k).toSet_nonempty
      obtain ⟨_, M, hbd'⟩ := hQ_riem.1
      have hba : BddAbove (g '' (TINT_DEF_00008_subRect P k).toSet) :=
        ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hbd' y (subRect_subset P k hy)).2⟩
      exact le_trans (hgnn x) (le_csSup hba ⟨x, hx, rfl⟩)
    -- Cota inferior vía subrectángulos abiertos disjuntos `R_k^\circ`
    have hopen_meas : ∀ k : TINT_DEF_00008_SubIdx P,
        (TINT_DEF_00008_subRect P k).toOpenSet ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun k =>
      TINT_THM_00025_borel_subset_lebesgue n
        (TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _))
    have hopen_vol : ∀ k : TINT_DEF_00008_SubIdx P,
        TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00008_subRect P k).toOpenSet =
          ofReal (TINT_DEF_00008_subRect P k).vol := fun k => by
      change TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox _ _) = _
      exact TINT_THM_00025_box_vol.2.1 _ _ (TINT_DEF_00008_subRect P k).lt
    have hopen_disj : ∀ {k₁ k₂ : TINT_DEF_00008_SubIdx P}, k₁ ≠ k₂ →
        Disjoint (TINT_DEF_00008_subRect P k₁).toOpenSet (TINT_DEF_00008_subRect P k₂).toOpenSet := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hex : ∃ i, k₁ i ≠ k₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have h1 : (P i).leftPt (k₁ i) < x i ∧ x i < (P i).rightPt (k₁ i) := hx1 i
      have h2 : (P i).leftPt (k₂ i) < x i ∧ x i < (P i).rightPt (k₂ i) := hx2 i
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle : (P i).rightPt (k₁ i) ≤ (P i).leftPt (k₂ i) := by
          have : (k₁ i).val + 1 ≤ (k₂ i).val := hlt
          exact (P i).pts_strictMono.monotone (show (k₁ i).succ ≤ (k₂ i).castSucc from this)
        linarith [h1.2, h2.1]
      · have hle : (P i).rightPt (k₂ i) ≤ (P i).leftPt (k₁ i) := by
          have : (k₂ i).val + 1 ≤ (k₁ i).val := hgt
          exact (P i).pts_strictMono.monotone (show (k₂ i).succ ≤ (k₁ i).castSucc from this)
        linarith [h2.2, h1.1]
    let sLow : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00022_lebesgueSigma n) :=
      TINT_DEF_00024_SimpleNNFun.ofFinsetSum Finset.univ
        (fun k => TINT_DEF_00008_subInf g P k)
        (fun k => (TINT_DEF_00008_subRect P k).toOpenSet)
        (fun k _ => hinf_nn k) (fun k _ => hopen_meas k)
    have hsLow_le : ∀ x, sLow.toNNFun x ≤ ofReal (g x) := by
      intro x
      change finite (∑ k : TINT_DEF_00008_SubIdx P,
        TINT_DEF_00008_subInf g P k * TINT_DEF_00024_indicator (TINT_DEF_00008_subRect P k).toOpenSet x) _ ≤
        ofReal (g x)
      rw [ofReal_of_nonneg (hgnn x)]
      show (∑ k : TINT_DEF_00008_SubIdx P,
        TINT_DEF_00008_subInf g P k * TINT_DEF_00024_indicator (TINT_DEF_00008_subRect P k).toOpenSet x) ≤ g x
      by_cases hex : ∃ k₀, x ∈ (TINT_DEF_00008_subRect P k₀).toOpenSet
      · obtain ⟨k₀, hxk₀⟩ := hex
        rw [Finset.sum_eq_single k₀]
        · simp only [TINT_DEF_00024_indicator, if_pos hxk₀, mul_one]
          obtain ⟨m, _, hbd'⟩ := hQ_riem.1
          have hbb : BddBelow (g '' (TINT_DEF_00008_subRect P k₀).toSet) :=
            ⟨m, by rintro _ ⟨y, hy, rfl⟩; exact (hbd' y (subRect_subset P k₀ hy)).1⟩
          exact csInf_le hbb ⟨x, fun i => ⟨le_of_lt (hxk₀ i).1, le_of_lt (hxk₀ i).2⟩, rfl⟩
        · intro k _ hne
          have hnot : x ∉ (TINT_DEF_00008_subRect P k).toOpenSet := fun hxk =>
            Set.disjoint_left.mp (hopen_disj hne) hxk hxk₀
          simp [TINT_DEF_00024_indicator, hnot]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ k₀))
      · push Not at hex
        have h0 : (∑ k : TINT_DEF_00008_SubIdx P,
            TINT_DEF_00008_subInf g P k * TINT_DEF_00024_indicator (TINT_DEF_00008_subRect P k).toOpenSet x) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [TINT_DEF_00024_indicator, hex k]
        rw [h0]; exact hgnn x
    have hlow_int : TINT_DEF_00025_simpleIntegral (TINT_DEF_00022_lebesgueMeasure n) sLow =
        ofReal (TINT_DEF_00008_lowerSum g P) := by
      rw [TINT_PRO_00031_repr_independent (TINT_DEF_00022_lebesgueMeasure n) sLow Finset.univ
        (fun k => TINT_DEF_00008_subInf g P k) (fun k => (TINT_DEF_00008_subRect P k).toOpenSet)
        (fun k _ => hinf_nn k) (fun k _ => hopen_meas k) (fun _ => rfl)]
      simp_rw [hopen_vol]
      unfold TINT_DEF_00008_lowerSum
      rw [← sum_finite Finset.univ _ (fun k _ => mul_nonneg (hinf_nn k) (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ofReal_of_nonneg (hinf_nn k), ofReal_of_nonneg (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos),
        ofReal_of_nonneg (mul_nonneg (hinf_nn k) (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)),
        finite_mul_finite]
    have hlow_le : ofReal (TINT_DEF_00008_lowerSum g P) ≤
        TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) (fun x => ofReal (g x)) := by
      rw [← hlow_int, ← TINT_PRO_00032_consistent_simple _ sLow]
      exact (TINT_PRO_00032_mono_homog_null _ _ _).1 hsLow_le
    -- Cota superior vía subrectángulos cerrados `R_k` (no requiere disjunción gracias a `TINT_PRO_00031_repr_independent`!)
    have hclosed_meas : ∀ k : TINT_DEF_00008_SubIdx P,
        (TINT_DEF_00008_subRect P k).toSet ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun k =>
      TINT_THM_00025_borel_subset_lebesgue n
        (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _))
    have hclosed_vol : ∀ k : TINT_DEF_00008_SubIdx P,
        TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00008_subRect P k).toSet =
          ofReal (TINT_DEF_00008_subRect P k).vol := fun k => by
      change TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox _ _) = _
      exact TINT_THM_00025_box_vol.1 _ _ (fun i => le_of_lt ((TINT_DEF_00008_subRect P k).lt i))
    let sUp : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00022_lebesgueSigma n) :=
      TINT_DEF_00024_SimpleNNFun.ofFinsetSum Finset.univ
        (fun k => TINT_DEF_00008_subSup g P k)
        (fun k => (TINT_DEF_00008_subRect P k).toSet)
        (fun k _ => hsup_nn k) (fun k _ => hclosed_meas k)
    have hle_sUp : ∀ x, ofReal (g x) ≤ sUp.toNNFun x := by
      intro x
      change ofReal (g x) ≤ finite (∑ k : TINT_DEF_00008_SubIdx P,
        TINT_DEF_00008_subSup g P k * TINT_DEF_00024_indicator (TINT_DEF_00008_subRect P k).toSet x) _
      rw [ofReal_of_nonneg (hgnn x)]
      show g x ≤ ∑ k : TINT_DEF_00008_SubIdx P,
        TINT_DEF_00008_subSup g P k * TINT_DEF_00024_indicator (TINT_DEF_00008_subRect P k).toSet x
      by_cases hxQ : x ∈ Q.toSet
      · -- Existe algún `k₀` con `x ∈ (subRect P k₀).toSet`
        have hex_i : ∀ i : Fin n, ∃ j : Fin (P i).n,
            x i ∈ Set.Icc ((P i).leftPt j) ((P i).rightPt j) := fun i => by
          let Si := Finset.univ.filter (fun t : Fin ((P i).n + 1) => (P i).pts t ≤ x i)
          have h0 : (0 : Fin ((P i).n + 1)) ∈ Si :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(P i).pts_zero]; exact (hxQ i).1⟩
          let t₀ := Si.max' ⟨0, h0⟩
          have ht₀ : (P i).pts t₀ ≤ x i := (Finset.mem_filter.mp (Finset.max'_mem Si _)).2
          by_cases hlast : t₀ = Fin.last (P i).n
          · refine ⟨⟨(P i).n - 1, by have := (P i).n_pos; omega⟩, ?_, ?_⟩
            · have hle : (P i).leftPt ⟨(P i).n - 1, by have := (P i).n_pos; omega⟩ ≤
                  (P i).pts (Fin.last (P i).n) :=
                (P i).pts_strictMono.monotone (Fin.le_last (⟨(P i).n - 1, by have := (P i).n_pos; omega⟩ : Fin (P i).n).castSucc)
              linarith [hlast ▸ ht₀]
            · have h1 : (⟨(P i).n - 1, by have := (P i).n_pos; omega⟩ : Fin (P i).n).succ = Fin.last (P i).n := by
                ext; simp; have := (P i).n_pos; omega
              rw [TratadoIntegracion.Chapter2.Partitions.TINT_DEF_00003_Partition.rightPt, h1, (P i).pts_last]
              exact (hxQ i).2
          · have ht_lt : t₀.val < (P i).n := by
              have := t₀.isLt; have hne : t₀.val ≠ (P i).n := fun h => hlast (Fin.ext h); omega
            refine ⟨⟨t₀.val, ht_lt⟩, ht₀, ?_⟩
            by_contra hgt; push Not at hgt
            have hmem : (⟨t₀.val, ht_lt⟩ : Fin (P i).n).succ ∈ Si :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
            have hle := Finset.le_max' Si _ hmem
            change t₀.val + 1 ≤ t₀.val at hle; omega
        let k₀ : TINT_DEF_00008_SubIdx P := fun i => (hex_i i).choose
        have hxk₀ : x ∈ (TINT_DEF_00008_subRect P k₀).toSet := fun i => (hex_i i).choose_spec
        obtain ⟨_, M, hbd'⟩ := hQ_riem.1
        have hba : BddAbove (g '' (TINT_DEF_00008_subRect P k₀).toSet) :=
          ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hbd' y (subRect_subset P k₀ hy)).2⟩
        have hle1 : g x ≤ TINT_DEF_00008_subSup g P k₀ := le_csSup hba ⟨x, hxk₀, rfl⟩
        have hle2 : TINT_DEF_00008_subSup g P k₀ =
            TINT_DEF_00008_subSup g P k₀ * TINT_DEF_00024_indicator (TINT_DEF_00008_subRect P k₀).toSet x := by
          simp [TINT_DEF_00024_indicator, hxk₀]
        rw [hle2] at hle1
        exact le_trans hle1 (Finset.single_le_sum
          (f := fun k => TINT_DEF_00008_subSup g P k *
            TINT_DEF_00024_indicator (TINT_DEF_00008_subRect P k).toSet x)
          (fun k _ => mul_nonneg (hsup_nn k) (indicator_nonneg _ x))
          (Finset.mem_univ k₀))
      · have hgx0 : g x = 0 := by
          by_contra hne
          have hxsupp : x ∈ suppN g := by
            simp only [suppN, Set.mem_iInter]
            intro F _ hsub; exact hsub hne
          exact hxQ (hQ hxsupp)
        rw [hgx0]
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (hsup_nn k) (by unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num)
    have hup_int : TINT_DEF_00025_simpleIntegral (TINT_DEF_00022_lebesgueMeasure n) sUp =
        ofReal (TINT_DEF_00008_upperSum g P) := by
      rw [TINT_PRO_00031_repr_independent (TINT_DEF_00022_lebesgueMeasure n) sUp Finset.univ
        (fun k => TINT_DEF_00008_subSup g P k) (fun k => (TINT_DEF_00008_subRect P k).toSet)
        (fun k _ => hsup_nn k) (fun k _ => hclosed_meas k) (fun _ => rfl)]
      simp_rw [hclosed_vol]
      unfold TINT_DEF_00008_upperSum
      rw [← sum_finite Finset.univ _ (fun k _ => mul_nonneg (hsup_nn k) (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ofReal_of_nonneg (hsup_nn k), ofReal_of_nonneg (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos),
        ofReal_of_nonneg (mul_nonneg (hsup_nn k) (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)),
        finite_mul_finite]
    have hup_le : TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) (fun x => ofReal (g x)) ≤
        ofReal (TINT_DEF_00008_upperSum g P) := by
      rw [← hup_int, ← TINT_PRO_00032_consistent_simple _ sUp]
      exact (TINT_PRO_00032_mono_homog_null _ _ _).1 hle_sUp
    exact ⟨hlow_le, hup_le⟩
  -- 4. Concluir `L1IntegrableR` e igualdad exacta con `TINT_DEF_00008_integral Q g`
  obtain ⟨m, M, hbd'⟩ := hQ_riem.1
  obtain ⟨P₀, _⟩ := (TINT_PRO_00016_darboux_criterion hbd').mp hQ_riem 1 zero_lt_one
  have hpos_eq : (fun x => extPosPart (ofRealFun g x)) = fun x => ofReal (g x) := by
    funext x; simp only [ofRealFun, extPosPart_finite, max_eq_left (hgnn x)]
  have hneg_eq : (fun x => extNegPart (ofRealFun g x)) = fun _ => 0 := by
    funext x; simp only [ofRealFun, extNegPart_finite, max_eq_right (neg_nonpos.mpr (hgnn x)),
      ofReal_of_nonneg le_rfl]; rfl
  have hpos_fin : TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
      (fun x => extPosPart (ofRealFun g x)) < posInf := by
    rw [hpos_eq]
    exact lt_of_le_of_lt (hbounds P₀).2 (ofReal_lt_posInf _)
  have hneg_zero : TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
      (fun x => extNegPart (ofRealFun g x)) = 0 := by
    rw [hneg_eq]
    exact (TINT_PRO_00032_zero_and_finite_ae _
      (show TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) (fun _ => 0) from
        extMeasurable_const _ (.finite 0))).1.mpr (ae_of_all _ fun _ => rfl)
  have hL1 : L1IntegrableR (TINT_DEF_00022_lebesgueMeasure n) g :=
    ⟨hg_meas, hpos_fin, by rw [hneg_zero]; exact finite_lt_posInf 0 le_rfl⟩
  have heq : l1IntegralR (TINT_DEF_00022_lebesgueMeasure n) g = TINT_DEF_00008_integral Q g := by
    obtain ⟨Lval, hLval, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp (hpos_eq ▸ hpos_fin)
    have hl1_eq : l1IntegralR (TINT_DEF_00022_lebesgueMeasure n) g = Lval := by
      unfold l1IntegralR TINT_DEF_00028_l1Integral
      rw [hpos_eq, hLeq, hneg_zero]
      change Lval - 0 = Lval; rw [sub_zero]
    rw [hl1_eq]
    by_contra hne
    have hpos : 0 < |Lval - TINT_DEF_00008_integral Q g| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbd').mp hQ_riem _ hpos
    have ⟨hL1b, hL2b⟩ := hbounds P
    rw [hLeq] at hL1b hL2b
    have hlow_nn : 0 ≤ TINT_DEF_00008_lowerSum g P :=
      Finset.sum_nonneg fun k _ => mul_nonneg (le_csInf ((TINT_DEF_00008_subRect P k).toSet_nonempty.image g)
        (by rintro _ ⟨x, _, rfl⟩; exact hgnn x)) (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)
    have hup_nn : 0 ≤ TINT_DEF_00008_upperSum g P :=
      le_trans hlow_nn ((TINT_PRO_00016_lower_le_upper hbd').1 P P)
    rw [ofReal_of_nonneg hlow_nn] at hL1b
    rw [ofReal_of_nonneg hup_nn] at hL2b
    have h1 : TINT_DEF_00008_lowerSum g P ≤ Lval := hL1b
    have h2 : Lval ≤ TINT_DEF_00008_upperSum g P := hL2b
    have hJ1 : TINT_DEF_00008_lowerSum g P ≤ TINT_DEF_00008_integral Q g :=
      ((TINT_PRO_00016_lower_le_upper hbd').2.1 P).1
    have hJ2 : TINT_DEF_00008_integral Q g ≤ TINT_DEF_00008_upperSum g P := by
      unfold TINT_DEF_00008_integral; rw [hQ_riem.2]
      exact ((TINT_PRO_00016_lower_le_upper hbd').2.1 P).2
    have habs : |Lval - TINT_DEF_00008_integral Q g| ≤
        TINT_DEF_00008_upperSum g P - TINT_DEF_00008_lowerSum g P :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact ⟨hL1, heq⟩

/-- `TINT-THM-00084` (`AC_omega`): Reconstrucción exacta de la medida y la integral de
Lebesgue en `ℝⁿ` a partir del sistema elemental de Daniell `(C_c(ℝⁿ), I_Riem)`. -/
theorem TINT_THM_00084_lebesgue_from_ccRn (n : ℕ)
    (D : TINT_DEF_00056_DaniellSystem (Fin n → ℝ))
    (hcar : D.lattice.carrier = { g | CcRn g })
    (hint : ∀ g, CcRn g → ∀ Q : TINT_DEF_00008_Rect n, suppN g ⊆ Q.toSet →
      D.integral g = TINT_DEF_00008_integral Q g) :
    ∃ hS : TINT_DEF_00059_SatisfiesStone D.lattice,
      TINT_THM_00083_sigmaGenerated D.lattice = TINT_DEF_00019_borelSigma n ∧
      TINT_THM_00082_daniellSigma D hS = TINT_DEF_00022_lebesgueSigma n ∧
      (∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets,
        TINT_DEF_00059_daniellMeasure D E = TINT_DEF_00022_lebesgueMeasure n E) ∧
      (∀ f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal,
        (f ∈ TINT_DEF_00058_DaniellL1 D ↔
          TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n) f) ∧
        (f ∈ TINT_DEF_00058_DaniellL1 D →
          TINT_DEF_00058_daniellIntegral D f =
            TINT_DEF_00028_l1Integral (TINT_DEF_00022_lebesgueMeasure n) f)) := by
  classical
  -- Helper: caracterización de `CcRn` por caja cerrada
  have hcc_of_box : ∀ {g : (Fin n → ℝ) → ℝ}, Continuous g →
      ∀ R > 0, (∀ x, x ∉ TINT_DEF_00018_closedBox (fun _ => -R) (fun _ => R) → g x = 0) →
      CcRn g := by
    intro g hcg R hR hzero
    refine ⟨hcg, (TINT_THM_00023_heine_borel (suppN g)).mpr ⟨?_, R, hR, ?_⟩⟩
    · -- `suppN g` es cerrado
      unfold TINT_DEF_00018_IsClosedN suppN
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hx
      obtain ⟨F, hF, hsub, hxF⟩ := hx
      obtain ⟨r, hr, hball⟩ := hF x hxF
      refine ⟨r, hr, fun y hy hmem => ?_⟩
      simp only [Set.mem_iInter] at hmem
      exact hball hy (hmem F hF hsub)
    · intro x hx i
      have hxbox : x ∈ TINT_DEF_00018_closedBox (fun _ => -R) (fun _ => R) := by
        simp only [suppN, Set.mem_iInter] at hx
        refine hx _ (isClosedN_closedBox _ _) fun y hy => ?_
        by_contra hnot; exact hy (hzero y hnot)
      exact abs_le.mpr (hxbox i)
  -- (1a) Condición de Stone
  have hS : TINT_DEF_00059_SatisfiesStone D.lattice := by
    intro f hf
    rw [hcar] at hf ⊢
    have hf1_cont : Continuous (fun x => min (f x) 1) := hf.1.min continuous_const
    obtain ⟨_, M, hM, hbdd⟩ := (TINT_THM_00023_heine_borel (suppN f)).mp hf.2
    refine hcc_of_box hf1_cont M hM fun x hx => ?_
    have hf0 : f x = 0 := by
      by_contra hne
      have hxsupp : x ∈ suppN f := by
        simp only [suppN, Set.mem_iInter]
        intro F _ hsub; exact hsub hne
      exact hx fun i => abs_le.mp (hbdd x hxsupp i)
    rw [hf0, min_eq_left zero_le_one]
  -- (1b) `σ(C_c(ℝⁿ)) = ℬ(ℝⁿ)`
  have htent : ∀ (a b : Fin n → ℝ), (∀ i, a i < b i) →
      ∃ h : (Fin n → ℝ) → ℝ, CcRn h ∧ (∀ x, 0 ≤ h x) ∧
        { x | 0 < h x } = TINT_DEF_00018_openBox a b := by
    intro a b hab
    let h : (Fin n → ℝ) → ℝ := fun x =>
      ∏ i : Fin n, max 0 (min (x i - a i) (b i - x i))
    have hcont : Continuous h := by
      refine continuous_finsetProd Finset.univ fun i _ => ?_
      exact continuous_const.max
        (((continuous_apply i).sub continuous_const).min (continuous_const.sub (continuous_apply i)))
    have hnn : ∀ x, 0 ≤ h x := fun x => Finset.prod_nonneg fun i _ => le_max_left _ _
    let R : ℝ := 1 + ∑ i : Fin n, (|a i| + |b i|)
    have hRpos : 0 < R := by
      dsimp only [R]; have : (0 : ℝ) ≤ ∑ i : Fin n, (|a i| + |b i|) :=
        Finset.sum_nonneg fun i _ => by positivity
      linarith
    have hcc : CcRn h := by
      refine hcc_of_box hcont R hRpos fun x hx => ?_
      simp only [TINT_DEF_00018_closedBox, Set.mem_setOf_eq, not_forall, not_and_or, not_le] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      have hterm0 : max 0 (min (x i₀ - a i₀) (b i₀ - x i₀)) = 0 := by
        have hleR : |a i₀| + |b i₀| < R := by
          have h1 : |a i₀| + |b i₀| ≤ ∑ j : Fin n, (|a j| + |b j|) :=
            Finset.single_le_sum (f := fun j => |a j| + |b j|) (fun j _ => by positivity) (Finset.mem_univ i₀)
          dsimp only [R]; linarith
        refine max_eq_left ?_
        rcases hi₀ with hlt | hgt
        · exact le_trans (min_le_left _ _) (by linarith [neg_abs_le (a i₀), abs_nonneg (b i₀)])
        · exact le_trans (min_le_right _ _) (by linarith [le_abs_self (b i₀), abs_nonneg (a i₀)])
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) hterm0
    have hset : { x | 0 < h x } = TINT_DEF_00018_openBox a b := by
      ext x
      simp only [Set.mem_setOf_eq, TINT_DEF_00018_openBox, h]
      constructor
      · intro hpos i
        have hi : 0 < max 0 (min (x i - a i) (b i - x i)) := by
          by_contra hle
          have h0 : max 0 (min (x i - a i) (b i - x i)) = 0 :=
            le_antisymm (le_of_not_gt hle) (le_max_left _ _)
          rw [Finset.prod_eq_zero (Finset.mem_univ i) h0] at hpos
          exact lt_irrefl _ hpos
        have hmin : 0 < min (x i - a i) (b i - x i) := by
          rcases lt_max_iff.mp hi with h | h
          · exact False.elim (lt_irrefl _ h)
          · exact h
        exact ⟨sub_pos.mp (lt_min_iff.mp hmin).1, sub_pos.mp (lt_min_iff.mp hmin).2⟩
      · intro hx
        exact Finset.prod_pos fun i _ =>
          lt_of_lt_of_le (lt_min (sub_pos.mpr (hx i).1) (sub_pos.mpr (hx i).2)) (le_max_right _ _)
    exact ⟨h, hcc, hnn, hset⟩
  have hsigEq : TINT_THM_00083_sigmaGenerated D.lattice = TINT_DEF_00019_borelSigma n := by
    have h1 : ∀ E ∈ (TINT_THM_00083_sigmaGenerated D.lattice).sets,
        E ∈ (TINT_DEF_00019_borelSigma n).sets := by
      intro E hE
      refine hE (TINT_DEF_00019_borelSigma n) ?_
      rintro _ ⟨f, hf, t, rfl⟩
      rw [hcar] at hf
      have hfb : TINT_DEF_00023_RealMeasurable (TINT_DEF_00019_borelSigma n) f := by
        refine (TINT_PRO_00029_continuous_borel_measurable (n := n)).2.1 f fun x ε hε => ?_
        have hnhds : { y : Fin n → ℝ | |f y - f x| < ε } ∈ nhds x :=
          (isOpen_lt ((hf.1.sub continuous_const).abs) continuous_const).mem_nhds (by simp [hε])
        rw [Metric.mem_nhds_iff] at hnhds
        obtain ⟨δ, hδ, hsub⟩ := hnhds
        refine ⟨δ, hδ, fun y hy => hsub ?_⟩
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; simpa [Real.dist_eq] using hy i
      exact hfb t
    have h2 : ∀ E ∈ (TINT_DEF_00019_borelSigma n).sets,
        E ∈ (TINT_THM_00083_sigmaGenerated D.lattice).sets := by
      have hsub_open : TINT_DEF_00018_openBoxes n ⊆ (TINT_THM_00083_sigmaGenerated D.lattice).sets := by
        rintro _ ⟨a, b, hab, rfl⟩
        obtain ⟨h, hcc, _, hset⟩ := htent a b hab
        rw [← hset]
        exact fun _ hM => hM ⟨h, by rw [hcar]; exact hcc, 0, rfl⟩
      intro E hE
      rw [← (TINT_PRO_00025_borel_generators_Rn n).2.1] at hE
      exact hE (TINT_THM_00083_sigmaGenerated D.lattice) hsub_open
    exact TINT_DEF_00017_SigmaAlgebra.ext (Set.Subset.antisymm h1 h2)
  -- (2) Acuerdo de `μ_I` y `λ_n` sobre `ℬ(ℝⁿ)` vía `TINT_THM_00083_uniqueness_sigma_finite`
  let lebB : TINT_DEF_00020_Measure (TINT_THM_00083_sigmaGenerated D.lattice) :=
    { toFun := (TINT_DEF_00022_lebesgueMeasure n).toFun
      empty := (TINT_DEF_00022_lebesgueMeasure n).empty
      iUnion_disjoint := fun E hE hdisj =>
        (TINT_DEF_00022_lebesgueMeasure n).iUnion_disjoint E
          (fun k => TINT_THM_00025_borel_subset_lebesgue n (hsigEq ▸ hE k)) hdisj }
  have hlebB_agrees_L1 : ∀ f ∈ D.lattice.carrier,
      L1IntegrableR lebB f ∧ l1IntegralR lebB f = D.integral f := by
    intro f hf
    -- Descomponer `f = f⁺ - f⁻` con `f⁺, f⁻ ∈ C_c(ℝⁿ)⁺`
    have hf_cc : CcRn f := by rwa [hcar] at hf
    have hfp_mem : (fun x => max (f x) 0) ∈ D.lattice.carrier :=
      D.lattice.sup_mem hf D.lattice.zero_mem
    have hfn_mem : (fun x => max (-f x) 0) ∈ D.lattice.carrier :=
      D.lattice.sup_mem (D.lattice.neg_mem hf) D.lattice.zero_mem
    have hfp_cc : CcRn (fun x => max (f x) 0) := by rwa [hcar] at hfp_mem
    have hfn_cc : CcRn (fun x => max (-f x) 0) := by rwa [hcar] at hfn_mem
    have hbox_of_cc : ∀ {g : (Fin n → ℝ) → ℝ}, CcRn g → ∃ Q : TINT_DEF_00008_Rect n, suppN g ⊆ Q.toSet := by
      intro g hg
      obtain ⟨_, M, hM, hbdd⟩ := (TINT_THM_00023_heine_borel (suppN g)).mp hg.2
      exact ⟨⟨fun _ => -M, fun _ => M, fun _ => by linarith⟩, fun x hx i => abs_le.mp (hbdd x hx i)⟩
    obtain ⟨Qp, hQp⟩ := hbox_of_cc hfp_cc
    obtain ⟨Qn, hQn⟩ := hbox_of_cc hfn_cc
    have hp_res := lebesgue_integral_eq_riemann_of_ccRn_nonneg hfp_cc (fun x => le_max_right _ _) Qp hQp
    have hn_res := lebesgue_integral_eq_riemann_of_ccRn_nonneg hfn_cc (fun x => le_max_right _ _) Qn hQn
    -- Transferir `nnIntegral` entre `λB` y `λ_n` para funciones `σ(ℰ)`-medibles no negativas
    have hnn_transfer : ∀ (u : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal),
        TINT_DEF_00023_NNMeasurable (TINT_THM_00083_sigmaGenerated D.lattice) u →
        TINT_DEF_00026_nnIntegral lebB u =
          TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) u := by
      intro u hu
      let s := TINT_THM_00028_dyadicApprox u hu
      have hs := TINT_THM_00028_simple_approximation u hu
      have h1 := (TINT_THM_00029_monotone_convergence lebB (fun k => (s k).toNNFun)
        (fun k => (s k).measurable) (fun k x => hs.2.1 k x)).2
      have h2 := (TINT_THM_00029_monotone_convergence (TINT_DEF_00022_lebesgueMeasure n)
        (fun k => (s k).toNNFun)
        (fun k a => TINT_THM_00025_borel_subset_lebesgue n (hsigEq ▸ (s k).measurable a))
        (fun k x => hs.2.1 k x)).2
      have hsu : nnSeqSup (fun k => (s k).toNNFun) = u := by funext x; exact hs.2.2.2.1 x
      rw [hsu] at h1 h2; rw [h1, h2]
      congr 1; ext v; simp only [Set.mem_range]
      have hterm : ∀ k,
          TINT_DEF_00026_nnIntegral lebB (s k).toNNFun =
          TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) (s k).toNNFun := by
        intro k
        rw [TINT_PRO_00032_consistent_simple lebB (s k)]
        let sk' : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00022_lebesgueSigma n) :=
          { toFun := (s k).toFun
            nonneg := (s k).nonneg
            finite_range := (s k).finite_range
            measurable := fun a => TINT_THM_00025_borel_subset_lebesgue n (hsigEq ▸ (s k).measurable a) }
        have hto : (s k).toNNFun = sk'.toNNFun := rfl
        rw [hto, TINT_PRO_00032_consistent_simple _ sk']; rfl
      simp_rw [hterm]
    have hf_sig_meas : TINT_DEF_00023_RealMeasurable (TINT_THM_00083_sigmaGenerated D.lattice) f :=
      fun a _ hM => hM ⟨f, hf, a, rfl⟩
    have hpm : TINT_DEF_00023_NNMeasurable (TINT_THM_00083_sigmaGenerated D.lattice)
        (fun x => extPosPart (ofRealFun f x)) :=
      (TINT_PRO_00030_algebra _ hf_sig_meas hf_sig_meas).2.2.2.2.1
    have hnm : TINT_DEF_00023_NNMeasurable (TINT_THM_00083_sigmaGenerated D.lattice)
        (fun x => extNegPart (ofRealFun f x)) :=
      (TINT_PRO_00030_algebra _ hf_sig_meas hf_sig_meas).2.2.2.2.2.1
    have hp_eq : (fun x => extPosPart (ofRealFun f x)) =
        (fun x => extPosPart (ofRealFun (fun y => max (f y) 0) x)) := by
      funext x; simp [ofRealFun, extPosPart_finite]
    have hn_eq : (fun x => extNegPart (ofRealFun f x)) =
        (fun x => extPosPart (ofRealFun (fun y => max (-f y) 0) x)) := by
      funext x; simp [ofRealFun, extNegPart_finite, extPosPart_finite]
    have hpos_val : TINT_DEF_00026_nnIntegral lebB (fun x => extPosPart (ofRealFun f x)) =
        TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
          (fun x => extPosPart (ofRealFun (fun y => max (f y) 0) x)) := by
      rw [hnn_transfer _ hpm, hp_eq]
    have hneg_val : TINT_DEF_00026_nnIntegral lebB (fun x => extNegPart (ofRealFun f x)) =
        TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
          (fun x => extPosPart (ofRealFun (fun y => max (-f y) 0) x)) := by
      rw [hnn_transfer _ hnm, hn_eq]
    refine ⟨⟨hf_sig_meas, by rw [hpos_val]; exact hp_res.1.2.1,
      by rw [hneg_val]; exact hn_res.1.2.1⟩, ?_⟩
    unfold l1IntegralR TINT_DEF_00028_l1Integral
    rw [hpos_val, hneg_val]
    have hp_r : (TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
        (fun x => extPosPart (ofRealFun (fun y => max (f y) 0) x))).toReal =
        D.integral (fun y => max (f y) 0) := by
      rw [hint _ hfp_cc Qp hQp, ← hp_res.2]
      unfold l1IntegralR TINT_DEF_00028_l1Integral
      have h0 : TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
          (fun x => extNegPart (ofRealFun (fun y => max (f y) 0) x)) = 0 := by
        have hEq : (fun x => extNegPart (ofRealFun (fun y => max (f y) 0) x)) = fun _ => 0 := by
          funext x; rw [ofRealFun, extNegPart_finite, max_eq_right (neg_nonpos.mpr (le_max_right _ _)),
            ofReal_of_nonneg le_rfl]; rfl
        rw [hEq]
        exact (TINT_PRO_00032_zero_and_finite_ae _
          (show TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) (fun _ => 0) from
            extMeasurable_const _ (.finite 0))).1.mpr (ae_of_all _ fun _ => rfl)
      rw [h0]; change _ = _ - 0; rw [sub_zero]
    have hn_r : (TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
        (fun x => extPosPart (ofRealFun (fun y => max (-f y) 0) x))).toReal =
        D.integral (fun y => max (-f y) 0) := by
      rw [hint _ hfn_cc Qn hQn, ← hn_res.2]
      unfold l1IntegralR TINT_DEF_00028_l1Integral
      have h0 : TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
          (fun x => extNegPart (ofRealFun (fun y => max (-f y) 0) x)) = 0 := by
        have hEq : (fun x => extNegPart (ofRealFun (fun y => max (-f y) 0) x)) = fun _ => 0 := by
          funext x; rw [ofRealFun, extNegPart_finite, max_eq_right (neg_nonpos.mpr (le_max_right _ _)),
            ofReal_of_nonneg le_rfl]; rfl
        rw [hEq]
        exact (TINT_PRO_00032_zero_and_finite_ae _
          (show TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) (fun _ => 0) from
            extMeasurable_const _ (.finite 0))).1.mpr (ae_of_all _ fun _ => rfl)
      rw [h0]; change _ = _ - 0; rw [sub_zero]
    rw [hp_r, hn_r]
    have hf_decomp : f = fun x => 1 * max (f x) 0 + (-1) * max (-f x) 0 := by
      funext x
      by_cases hx : 0 ≤ f x
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge hx), max_eq_left (by linarith)]; ring
    conv_rhs => rw [hf_decomp]
    rw [D.d1_linear hfp_mem hfn_mem 1 (-1)]; ring
  -- Exhaución `e_k := h_{(-(k+1), k+1)^n}`
  have hexh : ∀ k : ℕ, ∃ ek : (Fin n → ℝ) → ℝ,
      ek ∈ D.lattice.carrier ∧ (∀ x, 0 ≤ ek x) ∧
      { x | 0 < ek x } = TINT_DEF_00018_openBox (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1) := by
    intro k
    obtain ⟨ek, hcc, hnn, hset⟩ := htent (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1) (fun _ => by linarith)
    exact ⟨ek, by rw [hcar]; exact hcc, hnn, hset⟩
  let e : ℕ → (Fin n → ℝ) → ℝ := fun k => (hexh k).choose
  have he_mem : ∀ k, e k ∈ D.lattice.carrier := fun k => (hexh k).choose_spec.1
  have he_nn : ∀ k x, 0 ≤ e k x := fun k => (hexh k).choose_spec.2.1
  have he_cov : (⋃ k, { x | 0 < e k x }) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hn : n = 0
    · subst hn
      refine ⟨0, ?_⟩
      change x ∈ { y | 0 < e 0 y }
      rw [(hexh 0).choose_spec.2.2]
      intro i; exact Fin.elim0 i
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let M := Finset.univ.sup' hne (fun i : Fin n => |x i|)
      obtain ⟨k, hk⟩ := exists_nat_gt M
      refine ⟨k, ?_⟩
      change x ∈ { y | 0 < e k y }
      rw [(hexh k).choose_spec.2.2]
      intro i
      have hi : |x i| ≤ M := Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)
      exact abs_lt.mp (by linarith)
  have hborel_agree : ∀ B ∈ (TINT_DEF_00019_borelSigma n).sets,
      TINT_DEF_00059_daniellMeasure D B = TINT_DEF_00022_lebesgueMeasure n B := by
    intro B hB
    have hu := (TINT_THM_00083_uniqueness_sigma_finite D hS e he_mem he_nn he_cov).2 lebB hlebB_agrees_L1
      B (hsigEq.symm ▸ hB)
    exact hu.symm
  -- (2a) `ℒ(ℝⁿ) ⊆ ℳ_I` y coincidencia en `ℒ(ℝⁿ)`
  have hcomp_D := (TINT_THM_00082_daniell_stone_measure D hS).2.2.1
  have hleb_sub_D : (TINT_DEF_00022_lebesgueSigma n).sets ⊆ (TINT_THM_00082_daniellSigma D hS).sets ∧
      ∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets,
        TINT_DEF_00059_daniellMeasure D E = TINT_DEF_00022_lebesgueMeasure n E := by
    have hmem_and_eq : ∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets,
        E ∈ (TINT_THM_00082_daniellSigma D hS).sets ∧
        TINT_DEF_00059_daniellMeasure D E = TINT_DEF_00022_lebesgueMeasure n E := by
      intro E hE
      obtain ⟨F, G, hFb, hGb, hFE, hEG, hGF0⟩ := lebesgue_borel_sandwich hE
      have hFD : F ∈ (TINT_THM_00082_daniellSigma D hS).sets :=
        TINT_THM_00083_sigma_generated_subset D hS (hsigEq.symm ▸ hFb)
      have hGD : G ∈ (TINT_THM_00082_daniellSigma D hS).sets :=
        TINT_THM_00083_sigma_generated_subset D hS (hsigEq.symm ▸ hGb)
      have hGFb : G \ F ∈ (TINT_DEF_00019_borelSigma n).sets :=
        (TINT_DEF_00019_borelSigma n).sdiff_mem hGb hFb
      have hGF_D0 : TINT_THM_00082_daniellMeasureObj D hS (G \ F) = 0 := by
        change TINT_DEF_00059_daniellMeasure D (G \ F) = 0
        rw [hborel_agree (G \ F) hGFb, hGF0]
      have hEF_D : E \ F ∈ (TINT_THM_00082_daniellSigma D hS).sets :=
        hcomp_D (G \ F) ((TINT_THM_00082_daniellSigma D hS).sdiff_mem hGD hFD) hGF_D0
          (E \ F) (Set.sdiff_subset_sdiff_left hEG)
      have hED : E ∈ (TINT_THM_00082_daniellSigma D hS).sets := by
        rw [← Set.union_sdiff_cancel hFE]
        exact (TINT_THM_00082_daniellSigma D hS).union_mem hFD hEF_D
      have hEF_D0 : TINT_THM_00082_daniellMeasureObj D hS (E \ F) = 0 :=
        le_antisymm (hGF_D0 ▸ (TINT_PRO_00026_mono_and_sdiff _ hEF_D
          ((TINT_THM_00082_daniellSigma D hS).sdiff_mem hGD hFD)
          (Set.sdiff_subset_sdiff_left hEG)).2.1) (zero_le _)
      have hEF_L0 : TINT_DEF_00022_lebesgueMeasure n (E \ F) = 0 :=
        le_antisymm (hGF0 ▸ (TINT_PRO_00026_mono_and_sdiff _
          ((TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE (TINT_THM_00025_borel_subset_lebesgue n hFb))
          (TINT_THM_00025_borel_subset_lebesgue n hGFb)
          (Set.sdiff_subset_sdiff_left hEG)).2.1) (zero_le _)
      have hDE : TINT_DEF_00059_daniellMeasure D E = TINT_DEF_00059_daniellMeasure D F := by
        change TINT_THM_00082_daniellMeasureObj D hS E = TINT_THM_00082_daniellMeasureObj D hS F
        rw [(TINT_PRO_00026_mono_and_sdiff _ hFD hED hFE).1, hEF_D0, add_zero]
      have hLE : TINT_DEF_00022_lebesgueMeasure n E = TINT_DEF_00022_lebesgueMeasure n F := by
        rw [(TINT_PRO_00026_mono_and_sdiff _ (TINT_THM_00025_borel_subset_lebesgue n hFb) hE hFE).1,
          hEF_L0, add_zero]
      exact ⟨hED, by rw [hDE, hLE, hborel_agree F hFb]⟩
    exact ⟨fun E hE => (hmem_and_eq E hE).1, fun E hE => (hmem_and_eq E hE).2⟩
  -- (2b) Inclusión recíproca `ℳ_I ⊆ ℒ(ℝⁿ)`
  have hD_sub_leb : (TINT_THM_00082_daniellSigma D hS).sets ⊆ (TINT_DEF_00022_lebesgueSigma n).sets := by
    intro E hE
    let Qk : ℕ → Set (Fin n → ℝ) := fun k =>
      TINT_DEF_00018_openBox (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1)
    have hE_eq : E = ⋃ k, (E ∩ Qk k) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx
        have hxU : x ∈ ⋃ k, { y | 0 < e k y } := he_cov.symm ▸ Set.mem_univ x
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
        exact ⟨k, hx, by
          change x ∈ TINT_DEF_00018_openBox _ _
          rw [← (hexh k).choose_spec.2.2]; exact hxk⟩
      · rintro ⟨_, hx, _⟩; exact hx
    rw [hE_eq]
    refine (TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun k => ?_
    set Ek := E ∩ Qk k
    -- Meseta `ψ_k ∈ C_c(ℝⁿ)⁺` con `ψ_k = 1` en `[-(k+1), k+1]^n`
    let ψ : (Fin n → ℝ) → ℝ := fun x =>
      ∏ i : Fin n, max 0 (min 1 (((k : ℝ) + 2) - |x i|))
    have hψ_cont : Continuous ψ :=
      continuous_finsetProd Finset.univ fun i _ =>
        continuous_const.max (continuous_const.min (continuous_const.sub (continuous_apply i).abs))
    have hψ_cc : CcRn ψ := by
      refine hcc_of_box hψ_cont ((k : ℝ) + 2) (by positivity) fun x hx => ?_
      simp only [TINT_DEF_00018_closedBox, Set.mem_setOf_eq, not_forall, not_and_or, not_le] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      have hterm0 : max 0 (min 1 (((k : ℝ) + 2) - |x i₀|)) = 0 := by
        refine max_eq_left (le_trans (min_le_right _ _) ?_)
        rcases hi₀ with hlt | hgt
        · linarith [neg_abs_le (x i₀)]
        · linarith [le_abs_self (x i₀)]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) hterm0
    have hψ_mem : ψ ∈ D.lattice.carrier := by rw [hcar]; exact hψ_cc
    have hψ_nn : ∀ x, 0 ≤ ψ x := fun x => Finset.prod_nonneg fun i _ => le_max_left _ _
    have hψ_one : ∀ x ∈ Qk k, ψ x = 1 := fun x hx => by
      refine Finset.prod_eq_one fun i _ => ?_
      have habs : |x i| ≤ (k : ℝ) + 1 := abs_le.mpr ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hEk_D : Ek ∈ (TINT_THM_00082_daniellSigma D hS).sets :=
      (TINT_THM_00082_daniellSigma D hS).inter_mem hE
        (TINT_THM_00083_sigma_generated_subset D hS (hsigEq.symm ▸
          TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _)))
    have hEk_int : TINT_DEF_00059_IsDaniellIntegrableSet D Ek := by
      have hmid := hEk_D (ofRealFun ψ) (daniell_ofReal_mem D hψ_mem).1 (fun x => hψ_nn x)
      have heq : extIndicator Ek =
          fun x => TINT_DEF_00059_extMid (-ofRealFun ψ x) (extIndicator Ek x) (ofRealFun ψ x) := by
        funext x
        rw [extMid_of_nonneg (extIndicator_nonneg Ek x) (hψ_nn x)]
        by_cases hx : x ∈ Ek
        · have h1 : extIndicator Ek x = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
          have h2 : ofRealFun ψ x = .finite 1 := by unfold ofRealFun; rw [hψ_one x hx.2]
          rw [h1, h2, min_self]
        · have h0 : extIndicator Ek x = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
          rw [h0, min_eq_left (show TINT_DEF_00015_ExtReal.finite 0 ≤ ofRealFun ψ x from hψ_nn x)]
      unfold TINT_DEF_00059_IsDaniellIntegrableSet; rwa [heq]
    -- Sándwich por `v_m ∈ ℰ_↓`, `u_m ∈ ℰ_↑` con brecha `< 1/(m+1)`
    have hsand := ((TINT_THM_00080_sandwich_lattice_density D).1 (extIndicator Ek)).mp hEk_int
    have hseq : ∀ m : ℕ, ∃ (vm um : (Fin n → ℝ) → TINT_DEF_00015_ExtReal),
        vm ∈ TINT_DEF_00057_DownCone D ∧ um ∈ TINT_DEF_00057_UpCone D ∧
        ∃ rv ru : ℝ, TINT_DEF_00057_downIntegral D vm = .finite rv ∧
          TINT_DEF_00057_upIntegral D um = .finite ru ∧
          (∀ x, vm x ≤ extIndicator Ek x ∧ extIndicator Ek x ≤ um x) ∧
          ru - rv < 1 / ((m : ℝ) + 1) := fun m => by
      obtain ⟨v, hv, u, hu, rest⟩ := hsand (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨v, u, hv, hu, rest⟩
    let vm : ℕ → (Fin n → ℝ) → TINT_DEF_00015_ExtReal := fun m => (hseq m).choose
    let um : ℕ → (Fin n → ℝ) → TINT_DEF_00015_ExtReal := fun m => (hseq m).choose_spec.choose
    have hvm_dn : ∀ m, vm m ∈ TINT_DEF_00057_DownCone D := fun m => (hseq m).choose_spec.choose_spec.1
    have hum_up : ∀ m, um m ∈ TINT_DEF_00057_UpCone D := fun m => (hseq m).choose_spec.choose_spec.2.1
    -- Cada `um m` y `vm m` es Borel-medible
    have hup_borel : ∀ u ∈ TINT_DEF_00057_UpCone D,
        TINT_DEF_00023_ExtMeasurable (TINT_DEF_00019_borelSigma n) u := by
      rintro u ⟨f, hfE, _, hfu⟩
      have heq : u = extSeqSup (fun j x => .finite (f j x)) := by funext x; exact hfu x
      rw [heq]
      refine (TINT_PRO_00030_countable_limits (TINT_DEF_00019_borelSigma n) _ fun j => ?_).1
      have hf_cc : CcRn (f j) := by have := hfE j; rwa [hcar] at this
      refine (TINT_PRO_00029_continuous_borel_measurable (n := n)).2.1 (f j) fun x ε hε => ?_
      have hnhds : { y : Fin n → ℝ | |f j y - f j x| < ε } ∈ nhds x :=
        (isOpen_lt ((hf_cc.1.sub continuous_const).abs) continuous_const).mem_nhds (by simp [hε])
      rw [Metric.mem_nhds_iff] at hnhds
      obtain ⟨δ, hδ, hsub⟩ := hnhds
      refine ⟨δ, hδ, fun y hy => hsub ?_⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; simpa [Real.dist_eq] using hy i
    have hdn_borel : ∀ v ∈ TINT_DEF_00057_DownCone D,
        TINT_DEF_00023_ExtMeasurable (TINT_DEF_00019_borelSigma n) v := by
      intro v hv
      have hneg := hup_borel (fun x => -v x) hv
      have heq : v = fun x => extSmul (-1) (-v x) := by
        funext x; rw [extSmul_neg_one, TINT_DEF_00015_ExtReal.neg_neg]
      rw [heq]; exact extMeasurable_smul hneg (-1)
    let v : (Fin n → ℝ) → TINT_DEF_00015_ExtReal := extSeqSup vm
    let u : (Fin n → ℝ) → TINT_DEF_00015_ExtReal := extSeqInf um
    have hv_b : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00019_borelSigma n) v :=
      (TINT_PRO_00030_countable_limits _ vm fun m => hdn_borel (vm m) (hvm_dn m)).1
    have hu_b : TINT_DEF_00023_ExtMeasurable (TINT_DEF_00019_borelSigma n) u :=
      (TINT_PRO_00030_countable_limits _ um fun m => hup_borel (um m) (hum_up m)).2.1
    let B1 : Set (Fin n → ℝ) := { x | TINT_DEF_00015_ExtReal.finite 0 < v x }
    let B2 : Set (Fin n → ℝ) := { x | TINT_DEF_00015_ExtReal.finite 1 ≤ u x }
    have hB1_b : B1 ∈ (TINT_DEF_00019_borelSigma n).sets := hv_b 0
    have hB2_b : B2 ∈ (TINT_DEF_00019_borelSigma n).sets :=
      (TINT_PRO_00029_ray_equivalences _ u).1.mp hu_b 1
    have hv_le_ind : ∀ x, v x ≤ extIndicator Ek x := fun x =>
      extSup_le' (by rintro _ ⟨m, rfl⟩; exact ((hseq m).choose_spec.choose_spec.2.2.choose_spec.choose_spec.2.2.1 x).1)
    have hind_le_u : ∀ x, extIndicator Ek x ≤ u x := fun x =>
      le_extInf' (by rintro _ ⟨m, rfl⟩; exact ((hseq m).choose_spec.choose_spec.2.2.choose_spec.choose_spec.2.2.1 x).2)
    have hB1_sub : B1 ⊆ Ek := by
      intro x hx
      by_contra hnot
      have h0 : extIndicator Ek x = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hnot]
      exact not_lt_of_ge (h0 ▸ hv_le_ind x) hx
    have hEk_sub_B2 : Ek ⊆ B2 := by
      intro x hx
      have h1 : extIndicator Ek x = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hx]
      show TINT_DEF_00015_ExtReal.finite 1 ≤ u x
      rw [← h1]; exact hind_le_u x
    -- `λ_n(B2 \ B1) = μ_I(B2 \ B1) = 0` porque `1_{B2 \ B1} ≤ u_m + (-v_m)` en todo punto
    have hB21_b : B2 \ B1 ∈ (TINT_DEF_00019_borelSigma n).sets :=
      (TINT_DEF_00019_borelSigma n).sdiff_mem hB2_b hB1_b
    have hB21_D0 : TINT_DEF_00059_daniellMeasure D (B2 \ B1) = 0 := by
      have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
      have hup_p := TINT_PRO_00067_upCone_props D
      -- `Ī(1_{B2 \ B1}) ≤ 1/(m+1)` para todo `m`
      have hle_m : ∀ m : ℕ, TINT_DEF_00058_upperIntegral D (extIndicator (B2 \ B1)) ≤
          .finite (1 / ((m : ℝ) + 1)) := by
        intro m
        set spec := (hseq m).choose_spec.choose_spec.2.2
        set rv := spec.choose
        set ru := spec.choose_spec.choose
        have hIv : TINT_DEF_00057_downIntegral D (vm m) = .finite rv := spec.choose_spec.choose_spec.1
        have hIu : TINT_DEF_00057_upIntegral D (um m) = .finite ru := spec.choose_spec.choose_spec.2.1
        have hgap : ru - rv < 1 / ((m : ℝ) + 1) := spec.choose_spec.choose_spec.2.2.2
        have hbdm := spec.choose_spec.choose_spec.2.2.1
        have hadd := hup_p.2.2.2.1 (hum_up m) (hvm_dn m) le_rfl
        have hIv_up : TINT_DEF_00057_upIntegral D (fun x => -vm m x) = .finite (-rv) := by
          unfold TINT_DEF_00057_downIntegral at hIv
          have := congrArg (fun z : TINT_DEF_00015_ExtReal => -z) hIv
          simpa [TINT_DEF_00015_ExtReal.neg_neg] using this
        have hind_le : ∀ x, extIndicator (B2 \ B1) x ≤ extAddD (um m x) (-vm m x) := by
          intro x
          have hne_u : um m x ≠ .negInf := (upCone_ne_negInf D (hum_up m)).1 x
          have hne_v : -vm m x ≠ .negInf := (upCone_ne_negInf D (hvm_dn m)).1 x
          by_cases hx : x ∈ B2 \ B1
          · have h1 : extIndicator (B2 \ B1) x = .finite 1 := by
              simp [extIndicator, TINT_DEF_00024_indicator, hx]
            rw [h1]
            have hu1 : TINT_DEF_00015_ExtReal.finite 1 ≤ um m x :=
              le_trans hx.1 (extInf_le' (A := Set.range fun j => um j x) ⟨m, rfl⟩)
            have hv0 : vm m x ≤ .finite 0 :=
              le_trans (le_extSup' (A := Set.range fun j => vm j x) ⟨m, rfl⟩) (le_of_not_gt hx.2)
            have hnv0 : TINT_DEF_00015_ExtReal.finite 0 ≤ -vm m x := by
              have := TINT_DEF_00015_ExtReal.neg_le_neg_iff.mpr hv0; simpa using this
            simpa [extAddD_zero_right] using
              extAddD_mono hu1 hnv0 trivial (addDefined_of_ne_negInf hne_u hne_v)
          · have h0 : extIndicator (B2 \ B1) x = .finite 0 := by
              simp [extIndicator, TINT_DEF_00024_indicator, hx]
            rw [h0]
            have hvu : vm m x ≤ um m x := le_trans (hbdm x).1 (hbdm x).2
            cases hux : um m x with
            | negInf => exact False.elim (hne_u hux)
            | posInf =>
              cases hnvx : -vm m x with
              | negInf => exact False.elim (hne_v hnvx)
              | posInf => simp [extAddD]
              | finite _ => simp [extAddD]
            | finite ru_x =>
              cases hnvx : -vm m x with
              | negInf => exact False.elim (hne_v hnvx)
              | posInf => simp [extAddD]
              | finite rv_x =>
                have hvx : vm m x = .finite (-rv_x) := by
                  have := congrArg (fun z : TINT_DEF_00015_ExtReal => -z) hnvx
                  simpa [TINT_DEF_00015_ExtReal.neg_neg] using this
                rw [hux, hvx] at hvu
                have : -rv_x ≤ ru_x := hvu
                rw [extAddD_finite]; show (0 : ℝ) ≤ ru_x + rv_x; linarith
        calc TINT_DEF_00058_upperIntegral D (extIndicator (B2 \ B1))
            ≤ TINT_DEF_00058_upperIntegral D (fun x => extAddD (um m x) (-vm m x)) :=
                (hp68.2.2.1 hind_le).1
          _ = TINT_DEF_00057_upIntegral D (fun x => extAddD (um m x) (-vm m x)) :=
                (hp68.1 hadd.1).1
          _ = .finite (ru + (-rv)) := by rw [hadd.2.1, hIu, hIv_up, extAddD_finite]
          _ ≤ .finite (1 / ((m : ℝ) + 1)) := by show ru + -rv ≤ _; linarith
      have h0_le : TINT_DEF_00015_ExtReal.finite 0 ≤
          TINT_DEF_00058_upperIntegral D (extIndicator (B2 \ B1)) := by
        have h0u := (upperIntegral_eq_daniellIntegral (daniell_zero_mem D)).1
        rw [daniell_zero_integral D] at h0u
        rw [← h0u]; exact (hp68.2.2.1 (extIndicator_nonneg (B2 \ B1))).1
      have hnull : TINT_DEF_00058_IsDaniellNull D (B2 \ B1) := by
        unfold TINT_DEF_00058_IsDaniellNull
        cases hI : TINT_DEF_00058_upperIntegral D (extIndicator (B2 \ B1)) with
        | negInf => rw [hI] at h0_le; exact False.elim h0_le
        | posInf => have h0 := hle_m 0; rw [hI] at h0; exact False.elim h0
        | finite r =>
          have hr0 : 0 ≤ r := by rw [hI] at h0_le; exact h0_le
          have hr_le : r ≤ 0 := by
            refine le_of_forall_pos_le_add fun ε hε => ?_
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
            have h1 := hle_m m; rw [hI] at h1
            have h2 : r ≤ 1 / ((m : ℝ) + 1) := h1
            linarith
          exact congrArg TINT_DEF_00015_ExtReal.finite (le_antisymm hr_le hr0)
      exact ((TINT_THM_00082_daniell_stone_measure D hS).2.2.2 (B2 \ B1)).mpr hnull |>.2
    have hB21_L0 : TINT_DEF_00022_lebesgueMeasure n (B2 \ B1) = 0 := by
      rw [← hborel_agree (B2 \ B1) hB21_b]; exact hB21_D0
    have hcomp_L := (TINT_THM_00025_complete_and_sigmaFinite n).1
    have hEk_diff_L : Ek \ B1 ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      hcomp_L (B2 \ B1) (TINT_THM_00025_borel_subset_lebesgue n hB21_b) hB21_L0
        (Ek \ B1) (Set.sdiff_subset_sdiff_left hEk_sub_B2)
    rw [← Set.union_sdiff_cancel hB1_sub]
    exact (TINT_DEF_00022_lebesgueSigma n).union_mem
      (TINT_THM_00025_borel_subset_lebesgue n hB1_b) hEk_diff_L
  -- Igualdad de `σ`-álgebras y medidas
  have hsig_eq_L : TINT_THM_00082_daniellSigma D hS = TINT_DEF_00022_lebesgueSigma n := by
    ext E; exact ⟨fun hE => hD_sub_leb hE, fun hE => hleb_sub_D.1 hE⟩
  -- (3) Transferencia de `ℒ¹` e integral de `μ_I` a `λ_n`
  have hL1_eq : ∀ f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal,
      (f ∈ TINT_DEF_00058_DaniellL1 D ↔
        TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n) f) ∧
      (f ∈ TINT_DEF_00058_DaniellL1 D →
        TINT_DEF_00058_daniellIntegral D f =
          TINT_DEF_00028_l1Integral (TINT_DEF_00022_lebesgueMeasure n) f) := by
    intro f
    have hrep := TINT_THM_00082_l1_representation D hS f
    -- Como `daniellSigma D hS = lebesgueSigma n` y las medidas coinciden en todo conjunto medible,
    -- sus integrales `nnIntegral` coinciden en toda función no negativa
    have hnn_eq : ∀ u : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal,
        TINT_DEF_00026_nnIntegral (TINT_THM_00082_daniellMeasureObj D hS) u =
          TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) u := by
      intro u
      unfold TINT_DEF_00026_nnIntegral
      congr 1; ext v; simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨s, hsle, rfl⟩
        let s' : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00022_lebesgueSigma n) :=
          { toFun := s.toFun
            nonneg := s.nonneg
            finite_range := s.finite_range
            measurable := fun a => hsig_eq_L ▸ s.measurable a }
        refine ⟨s', hsle, ?_⟩
        unfold TINT_DEF_00025_simpleIntegral
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        exact hleb_sub_D.2 (s.fiber c) (hsig_eq_L ▸ s.fiber_measurable c)
      · rintro ⟨s, hsle, rfl⟩
        let s' : TINT_DEF_00024_SimpleNNFun (TINT_THM_00082_daniellSigma D hS) :=
          { toFun := s.toFun
            nonneg := s.nonneg
            finite_range := s.finite_range
            measurable := fun a => hsig_eq_L.symm ▸ s.measurable a }
        refine ⟨s', hsle, ?_⟩
        unfold TINT_DEF_00025_simpleIntegral
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        exact (hleb_sub_D.2 (s.fiber c) (s.fiber_measurable c)).symm
    have hmeas_iff : TINT_DEF_00023_ExtMeasurable (TINT_THM_00082_daniellSigma D hS) f ↔
        TINT_DEF_00023_ExtMeasurable (TINT_DEF_00022_lebesgueSigma n) f := by
      rw [hsig_eq_L]
    refine ⟨?_, fun hf => ?_⟩
    · rw [hrep.1]
      unfold TINT_DEF_00028_L1Integrable
      rw [hmeas_iff, hnn_eq, hnn_eq]
    · rw [hrep.2 hf]
      unfold TINT_DEF_00028_l1Integral
      rw [hnn_eq, hnn_eq]
  exact ⟨hS, hsigEq, hsig_eq_L, hleb_sub_D.2, hL1_eq⟩

/-! ### `TINT-PRO-00069` (§15.6.2, `AC_omega`): Medida exterior `μ_I^*` y Carathéodory -/

/-- `TINT-PRO-00069` (Parte 1, `AC_omega`): Medida exterior variacional de Daniell
`μ_I^*(A) := Ī(1_A) ∈ [0, +∞]`. -/
noncomputable def TINT_PRO_00069_daniellOuterMeasure {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) : TINT_DEF_00021_OuterMeasure X where
  toFun A := extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator A))
  empty := by
    have h0 : extIndicator (∅ : Set X) = fun _ => .finite 0 := by
      funext x; simp [extIndicator, TINT_DEF_00024_indicator]
    rw [h0, (upperIntegral_eq_daniellIntegral (daniell_zero_mem D)).1, daniell_zero_integral D,
      extPosPart_finite, max_self, ofReal_of_nonneg le_rfl]; rfl
  mono := by
    intro A B hAB
    have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
    have hle : ∀ x, extIndicator A x ≤ extIndicator B x := fun x => by
      unfold extIndicator TINT_DEF_00024_indicator
      by_cases hx : x ∈ A
      · rw [if_pos hx, if_pos (hAB hx)]
      · rw [if_neg hx]; split_ifs <;> show (0 : ℝ) ≤ _ <;> norm_num
    exact extPosPart_mono (hp68.2.2.1 hle).1
  iUnion_le := by
    intro A
    have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
    have hle_pt : ∀ x, extIndicator (⋃ k, A k) x ≤ extSeriesNN (fun k => extIndicator (A k)) x := by
      intro x
      by_cases hx : x ∈ ⋃ k, A k
      · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
        have h1 : extIndicator (⋃ j, A j) x = .finite 1 := by
          simp [extIndicator, TINT_DEF_00024_indicator, hx]
        rw [h1]
        have hpart : ∀ m, partialSumExt (fun j => extIndicator (A j) x) m =
            .finite (∑ j ∈ Finset.range m, TINT_DEF_00024_indicator (A j) x) := by
          intro m
          induction m with
          | zero => simp [partialSumExt]
          | succ m ih =>
            rw [partialSumExt, ih]
            change extAddD (.finite (∑ j ∈ Finset.range m, TINT_DEF_00024_indicator (A j) x))
              (.finite (TINT_DEF_00024_indicator (A m) x)) = _
            rw [extAddD_finite, Finset.sum_range_succ]
        have hle_k : TINT_DEF_00015_ExtReal.finite 1 ≤
            partialSumExt (fun j => extIndicator (A j) x) (k + 1) := by
          rw [hpart (k + 1)]
          show (1 : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), TINT_DEF_00024_indicator (A j) x
          have h1k : TINT_DEF_00024_indicator (A k) x = 1 := by simp [TINT_DEF_00024_indicator, hxk]
          rw [← h1k]
          exact Finset.single_le_sum (f := fun j => TINT_DEF_00024_indicator (A j) x)
            (fun j _ => by unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num)
            (Finset.mem_range.mpr (Nat.lt_succ_self k))
        exact le_trans hle_k
          (le_extSup' (A := Set.range fun m => partialSumExt (fun j => extIndicator (A j) x) m) ⟨k + 1, rfl⟩)
      · have h0 : extIndicator (⋃ j, A j) x = .finite 0 := by
          simp [extIndicator, TINT_DEF_00024_indicator, hx]
        rw [h0]
        have h0p : partialSumExt (fun j => extIndicator (A j) x) 0 = .finite 0 := rfl
        rw [← h0p]
        exact le_extSup' (A := Set.range fun m => partialSumExt (fun j => extIndicator (A j) x) m) ⟨0, rfl⟩
    have hsub := le_trans (hp68.2.2.1 hle_pt).1
      (hp68.2.2.2.2.2.1 (fun k => extIndicator (A k)) (fun k x => extIndicator_nonneg (A k) x))
    -- Convertir el supremo en `ExtReal` a `TINT_DEF_00016_extSeries` en `NNExtReal`
    have hnn_k : ∀ k, TINT_DEF_00015_ExtReal.finite 0 ≤
        TINT_DEF_00058_upperIntegral D (extIndicator (A k)) := fun k => by
      have h0u := (upperIntegral_eq_daniellIntegral (daniell_zero_mem D)).1
      rw [daniell_zero_integral D] at h0u
      rw [← h0u]; exact (hp68.2.2.1 (extIndicator_nonneg (A k))).1
    have hpart_eq : ∀ m,
        partialSumExt (fun k => TINT_DEF_00058_upperIntegral D (extIndicator (A k))) m =
          (∑ k ∈ Finset.range m,
            extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator (A k)))).toExtReal := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [partialSumExt, ih, Finset.sum_range_succ]
        have hadd_nn : ∀ (a b : TINT_DEF_00015_NNExtReal),
            extAddD a.toExtReal b.toExtReal = (a + b).toExtReal := by
          intro a b
          cases a with
          | posInf => cases b <;> rfl
          | finite ra hra =>
            cases b with
            | posInf => rfl
            | finite rb hrb => rfl
        have hk : TINT_DEF_00058_upperIntegral D (extIndicator (A m)) =
            (extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator (A m)))).toExtReal := by
          rw [extPosPart_eq_max, max_eq_left (hnn_k m)]
        conv_lhs => rw [hk]
        exact hadd_nn _ _
    have hsup_le_ser :
        TINT_PRO_00023_extSup (Set.range fun m =>
          partialSumExt (fun k => TINT_DEF_00058_upperIntegral D (extIndicator (A k))) m) ≤
        (TINT_DEF_00016_extSeries
          (fun k => extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator (A k))))).toExtReal := by
      refine extSup_le' ?_
      rintro _ ⟨m, rfl⟩
      dsimp only
      rw [hpart_eq m]
      have hle := finset_sum_le_extSeries
        (fun k => extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator (A k)))) (Finset.range m)
      cases h1 : (∑ k ∈ Finset.range m,
        extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator (A k)))) with
      | posInf =>
        rw [h1] at hle
        have h2 : TINT_DEF_00016_extSeries
            (fun k => extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator (A k)))) = posInf :=
          le_antisymm (le_posInf _) hle
        rw [h2]
      | finite r hr =>
        cases h2 : TINT_DEF_00016_extSeries
            (fun k => extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator (A k)))) with
        | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
        | finite s hs => rw [h1, h2] at hle; exact hle
    have hcomb := le_trans hsub hsup_le_ser
    have h1 := extPosPart_mono hcomb
    have hpos_id : ∀ x : TINT_DEF_00015_NNExtReal, extPosPart x.toExtReal = x := fun x => by
      cases x with
      | posInf => rfl
      | finite r hr => exact ext_finite (by simp [max_eq_left hr])
    rwa [hpos_id] at h1

/-- `TINT-PRO-00069` (Partes 2–3, `AC_omega`): Fórmula variacional exterior
`μ_I(E) = μ_I^*(E)` para todo `E ∈ ℳ_I` (finito o infinito), y coincidencia exacta de la
`σ`-álgebra y medida de Carathéodory de `μ_I^*` con `(ℳ_I, μ_I)`. -/
theorem TINT_PRO_00069_outer_variational_caratheodory {X : Type*}
    (D : TINT_DEF_00056_DaniellSystem X) (hS : TINT_DEF_00059_SatisfiesStone D.lattice) :
    (∀ E ∈ (TINT_THM_00082_daniellSigma D hS).sets,
      TINT_DEF_00059_daniellMeasure D E = TINT_PRO_00069_daniellOuterMeasure D E) ∧
    TINT_THM_00024_caratheodorySigma (TINT_PRO_00069_daniellOuterMeasure D) =
      TINT_THM_00082_daniellSigma D hS ∧
    (∀ E ∈ (TINT_THM_00082_daniellSigma D hS).sets,
      TINT_THM_00024_caratheodoryMeasure (TINT_PRO_00069_daniellOuterMeasure D) E =
        TINT_DEF_00059_daniellMeasure D E) := by
  let μstar := TINT_PRO_00069_daniellOuterMeasure D
  let M := TINT_THM_00082_daniellSigma D hS
  let μ := TINT_THM_00082_daniellMeasureObj D hS
  have hp68 := TINT_PRO_00068_upper_lower_and_null_props D
  have hup_p := TINT_PRO_00067_upCone_props D
  have h80 := TINT_THM_00080_sandwich_lattice_density D
  have hmct := (TINT_THM_00081_daniell_mct D).1
  -- Helper: `μstar A = extPosPart (Ī(1_A))` y `(μstar A).toExtReal = Ī(1_A)`
  have hμstar_ext : ∀ A : Set X,
      (μstar A).toExtReal = TINT_DEF_00058_upperIntegral D (extIndicator A) := fun A => by
    change (extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator A))).toExtReal = _
    rw [extPosPart_eq_max, max_eq_left]
    have h0u := (upperIntegral_eq_daniellIntegral (daniell_zero_mem D)).1
    rw [daniell_zero_integral D] at h0u
    rw [← h0u]; exact (hp68.2.2.1 (extIndicator_nonneg A)).1
  -- Parte (2): `μ_I(E) = μ_I^*(E)` para todo `E ∈ ℳ_I`
  have hagree_M : ∀ E ∈ M.sets, TINT_DEF_00059_daniellMeasure D E = μstar E := by
    intro E hE
    unfold TINT_DEF_00059_daniellMeasure
    by_cases hI : TINT_DEF_00059_IsDaniellIntegrableSet D E
    · rw [if_pos hI]
      change ofReal (TINT_DEF_00058_daniellIntegral D (extIndicator E)) =
        extPosPart (TINT_DEF_00058_upperIntegral D (extIndicator E))
      rw [(upperIntegral_eq_daniellIntegral hI).1, extPosPart_finite,
        max_eq_left (daniell_integral_nonneg hI (extIndicator_nonneg E))]
    · rw [if_neg hI]
      by_contra hne
      have hfin : μstar E < posInf := ne_posInf_iff_lt_posInf.mp (Ne.symm hne)
      obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
      have hlt : TINT_DEF_00058_upperIntegral D (extIndicator E) < .finite (r + 1) := by
        rw [← hμstar_ext E, hreq]; show r < r + 1; linarith
      obtain ⟨_, ⟨u, hu, hEu, rfl⟩, hult⟩ := exists_lt_of_extInf_lt' hlt
      have hu_L1 : u ∈ TINT_DEF_00058_DaniellL1 D :=
        ((hp68.1 hu).2 (lt_trans hult (by trivial))).1
      have hu_nn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ u x := fun x =>
        le_trans (extIndicator_nonneg E x) (hEu x)
      have hmid := hE u hu_L1 hu_nn
      have heq : extIndicator E = fun x => TINT_DEF_00059_extMid (-u x) (extIndicator E x) (u x) := by
        funext x; rw [extMid_of_nonneg (extIndicator_nonneg E x) (hu_nn x), min_eq_left (hEu x)]
      exact hI (by unfold TINT_DEF_00059_IsDaniellIntegrableSet; rwa [heq])
  -- Parte (3a): `ℳ_I ⊆ ℳ_Car(μ_I^*)`
  have hM_sub_car : M.sets ⊆ (TINT_THM_00024_caratheodorySigma μstar).sets := by
    intro E hE
    change TINT_DEF_00021_CaratheodoryMeasurable μstar E
    rw [caratheodory_iff_le]
    intro T
    by_cases hinf : μstar T = posInf
    · rw [hinf]; exact le_posInf _
    · have hfin : μstar T < posInf := ne_posInf_iff_lt_posInf.mp hinf
      obtain ⟨rT, hrT, hTeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
      have hle_eps : ∀ ε > 0, μstar (T ∩ E) + μstar (T \ E) ≤ ofReal (rT + ε) := by
        intro ε hε
        have hlt : TINT_DEF_00058_upperIntegral D (extIndicator T) < .finite (rT + ε) := by
          rw [← hμstar_ext T, hTeq]; show rT < rT + ε; linarith
        obtain ⟨_, ⟨u, hu, hTu, rfl⟩, hult⟩ := exists_lt_of_extInf_lt' hlt
        have hu_L1 : u ∈ TINT_DEF_00058_DaniellL1 D :=
          ((hp68.1 hu).2 (lt_trans hult (by trivial))).1
        have hu_nn : ∀ x, TINT_DEF_00015_ExtReal.finite 0 ≤ u x := fun x =>
          le_trans (extIndicator_nonneg T x) (hTu x)
        have hrep := TINT_THM_00082_l1_representation D hS
        have hu_μ := (hrep u).1.mp hu_L1
        -- `u1 := u · 1_E` y `u2 := u · 1_{Eᶜ}` son `ℳ_I`-medibles, dominadas por `u`, luego en `ℒ¹(μ) = ℒ¹(I)`
        let u1 : X → TINT_DEF_00015_ExtReal := fun x => TINT_CNV_00002_mulMeasure (u x) (extIndicator E x)
        let u2 : X → TINT_DEF_00015_ExtReal := fun x => TINT_CNV_00002_mulMeasure (u x) (extIndicator Eᶜ x)
        have hu1_le_u : ∀ x, extPosPart (u1 x) ≤ extPosPart (u x) := fun x => by
          rw [extPosPart_mulIndicator]
          unfold TINT_DEF_00024_nnIndicator
          split_ifs
          · rw [mul_one]
          · rw [mul_zero]; exact zero_le _
        have hu2_le_u : ∀ x, extPosPart (u2 x) ≤ extPosPart (u x) := fun x => by
          rw [extPosPart_mulIndicator]
          unfold TINT_DEF_00024_nnIndicator
          split_ifs
          · rw [mul_one]
          · rw [mul_zero]; exact zero_le _
        have hu1_neg0 : ∀ x, extNegPart (u1 x) = 0 := fun x => by
          rw [extNegPart_mulIndicator]
          have h0 : extNegPart (u x) = 0 := by
            have := hu_nn x
            cases hux : u x with
            | negInf => rw [hux] at this; exact False.elim this
            | posInf => rfl
            | finite r =>
              have hr : 0 ≤ r := by rw [hux] at this; exact this
              rw [extNegPart_finite, max_eq_right (neg_nonpos.mpr hr), ofReal_of_nonneg le_rfl]; rfl
          rw [h0, zero_mul]
        have hu2_neg0 : ∀ x, extNegPart (u2 x) = 0 := fun x => by
          rw [extNegPart_mulIndicator]
          have h0 : extNegPart (u x) = 0 := by
            have := hu_nn x
            cases hux : u x with
            | negInf => rw [hux] at this; exact False.elim this
            | posInf => rfl
            | finite r =>
              have hr : 0 ≤ r := by rw [hux] at this; exact this
              rw [extNegPart_finite, max_eq_right (neg_nonpos.mpr hr), ofReal_of_nonneg le_rfl]; rfl
          rw [h0, zero_mul]
        have hu1_meas : TINT_DEF_00023_ExtMeasurable M u1 :=
          (TINT_PRO_00030_algebra M hu_μ.1 (extMeasurable_extIndicator hE)).2.2.1
        have hu2_meas : TINT_DEF_00023_ExtMeasurable M u2 :=
          (TINT_PRO_00030_algebra M hu_μ.1 (extMeasurable_extIndicator (M.compl_mem hE))).2.2.1
        have hneg_zero_int : ∀ (w : X → TINT_DEF_00015_ExtReal), (∀ x, extNegPart (w x) = 0) →
            TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (w x)) < posInf := fun w hw => by
          have hEq : (fun x => extNegPart (w x)) = fun _ => 0 := funext hw
          rw [hEq]
          have hz : TINT_DEF_00026_nnIntegral μ (fun _ => 0) = 0 :=
            (TINT_PRO_00032_zero_and_finite_ae μ
              (show TINT_DEF_00023_NNMeasurable M (fun _ => 0) from extMeasurable_const M (.finite 0))).1.mpr
              (ae_of_all μ fun _ => rfl)
          rw [hz]; exact finite_lt_posInf 0 le_rfl
        have hu1_L1 : u1 ∈ TINT_DEF_00058_DaniellL1 D :=
          (hrep u1).1.mpr ⟨hu1_meas, lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 hu1_le_u) hu_μ.2.1,
            hneg_zero_int u1 hu1_neg0⟩
        have hu2_L1 : u2 ∈ TINT_DEF_00058_DaniellL1 D :=
          (hrep u2).1.mpr ⟨hu2_meas, lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 hu2_le_u) hu_μ.2.1,
            hneg_zero_int u2 hu2_neg0⟩
        have hsum_eq : TINT_DEF_00058_daniellIntegral D u1 + TINT_DEF_00058_daniellIntegral D u2 =
            TINT_DEF_00058_daniellIntegral D u := by
          rw [← (daniell_add_mem hu1_L1 hu2_L1).2]
          have hfin_ae := (h80.2.2.1 1 0 hu_L1 hu_L1).2.2.2.1
          have hae : TINT_DEF_00058_DaniellAE D (fun x => TINT_DEF_00028_l1Add u1 u2 x = u x) := by
            refine hp68.2.2.2.2.2.2.1.2.1 (fun x hx => ?_) hfin_ae
            by_contra hnot; simp only [Set.mem_setOf_eq, not_not] at hnot
            obtain ⟨r, hr⟩ := hnot; apply hx
            unfold TINT_DEF_00028_l1Add u1 u2 extIndicator TINT_DEF_00024_indicator
            rw [hr]
            by_cases hxE : x ∈ E
            · simp [hxE, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
            · simp [hxE, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
          exact (h80.2.1 hu_L1 hae).2
        have hTE_le : ∀ x, extIndicator (T ∩ E) x ≤ u1 x := fun x => by
          unfold u1 extIndicator TINT_DEF_00024_indicator
          by_cases hxE : x ∈ E
          · simp only [Set.mem_inter_iff, hxE, and_true, if_true]
            have h1 : TINT_CNV_00002_mulMeasure (u x) (.finite 1) = u x := by
              cases u x with
              | negInf => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
              | posInf => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
              | finite r => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
            rw [h1]
            by_cases hxT : x ∈ T
            · rw [if_pos ⟨hxT, hxE⟩]
              have h := hTu x; simp [extIndicator, TINT_DEF_00024_indicator, hxT] at h; exact h
            · rw [if_neg (fun h => hxT h.1)]
              have h := hTu x; simp [extIndicator, TINT_DEF_00024_indicator, hxT] at h; exact h
          · simp only [Set.mem_inter_iff, hxE, and_false, if_false]
            have h0 : TINT_CNV_00002_mulMeasure (u x) (.finite 0) = .finite 0 := by
              cases u x with
              | negInf => exact TINT_CNV_00002_negInf_mul_zero
              | posInf => exact TINT_CNV_00002_posInf_mul_zero
              | finite r => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
            rw [h0]
        have hTdiff_le : ∀ x, extIndicator (T \ E) x ≤ u2 x := fun x => by
          unfold u2 extIndicator TINT_DEF_00024_indicator
          by_cases hxE : x ∈ E
          · simp only [Set.mem_sdiff, hxE, not_true_eq_false, and_false, Set.mem_compl_iff, if_false]
            have h0 : TINT_CNV_00002_mulMeasure (u x) (.finite 0) = .finite 0 := by
              cases u x with
              | negInf => exact TINT_CNV_00002_negInf_mul_zero
              | posInf => exact TINT_CNV_00002_posInf_mul_zero
              | finite r => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
            rw [h0]
          · simp only [Set.mem_sdiff, hxE, not_false_eq_true, and_true, Set.mem_compl_iff, if_true]
            have h1 : TINT_CNV_00002_mulMeasure (u x) (.finite 1) = u x := by
              cases u x with
              | negInf => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
              | posInf => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; rw [if_pos one_pos]
              | finite r => dsimp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; simp
            rw [h1]
            by_cases hxT : x ∈ T
            · rw [if_pos ⟨hxT, hxE⟩]
              have h := hTu x; simp [extIndicator, TINT_DEF_00024_indicator, hxT] at h; exact h
            · rw [if_neg (fun h => hxT h.1)]
              have h := hTu x; simp [extIndicator, TINT_DEF_00024_indicator, hxT] at h; exact h
        have h1 : μstar (T ∩ E) ≤ ofReal (TINT_DEF_00058_daniellIntegral D u1) := by
          have h := extPosPart_mono (hp68.2.2.1 hTE_le).1
          rw [(upperIntegral_eq_daniellIntegral hu1_L1).1, extPosPart_finite,
            max_eq_left (daniell_integral_nonneg hu1_L1 (fun x => le_trans (extIndicator_nonneg _ x) (hTE_le x)))] at h
          exact h
        have h2 : μstar (T \ E) ≤ ofReal (TINT_DEF_00058_daniellIntegral D u2) := by
          have h := extPosPart_mono (hp68.2.2.1 hTdiff_le).1
          rw [(upperIntegral_eq_daniellIntegral hu2_L1).1, extPosPart_finite,
            max_eq_left (daniell_integral_nonneg hu2_L1 (fun x => le_trans (extIndicator_nonneg _ x) (hTdiff_le x)))] at h
          exact h
        have hu_lt_r : TINT_DEF_00058_daniellIntegral D u < rT + ε := by
          have hIu := (upperIntegral_eq_daniellIntegral hu_L1).1
          rw [(hp68.1 hu).1] at hIu
          rw [hIu] at hult; exact hult
        have hnn1 := daniell_integral_nonneg hu1_L1 (fun x => le_trans (extIndicator_nonneg _ x) (hTE_le x))
        have hnn2 := daniell_integral_nonneg hu2_L1 (fun x => le_trans (extIndicator_nonneg _ x) (hTdiff_le x))
        calc μstar (T ∩ E) + μstar (T \ E)
            ≤ ofReal (TINT_DEF_00058_daniellIntegral D u1) +
                ofReal (TINT_DEF_00058_daniellIntegral D u2) := add_le_add' h1 h2
          _ = ofReal (TINT_DEF_00058_daniellIntegral D u) := by
                rw [ofReal_of_nonneg hnn1, ofReal_of_nonneg hnn2, finite_add_finite,
                  ofReal_of_nonneg (by linarith)]
                have hfeq : ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b), a = b →
                    TINT_DEF_00015_NNExtReal.finite a ha = .finite b hb := fun _ _ h => by
                  subst h; rfl
                exact hfeq _ _ hsum_eq
          _ ≤ ofReal (rT + ε) := by
                rw [ofReal_of_nonneg (by linarith), ofReal_of_nonneg (by linarith)]
                exact le_of_lt hu_lt_r
      have hsum_fin : μstar (T ∩ E) + μstar (T \ E) < posInf :=
        lt_of_le_of_lt (hle_eps 1 zero_lt_one) (ofReal_lt_posInf _)
      obtain ⟨rS, hrS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hsum_fin
      rw [hSeq, hTeq]
      show rS ≤ rT
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := hle_eps ε hε; rw [hSeq, ofReal_of_nonneg (by linarith)] at h1
      exact h1
  -- Parte (3b): `ℳ_Car(μ_I^*) ⊆ ℳ_I`
  have hcar_sub_M : (TINT_THM_00024_caratheodorySigma μstar).sets ⊆ M.sets := by
    intro A hA g hg hgnn
    let B : ℕ → Set X := fun m => { x | TINT_DEF_00015_ExtReal.finite (1 / ((m : ℝ) + 1)) < g x }
    have hB_int : ∀ m, TINT_DEF_00059_IsDaniellIntegrableSet D (B m) := fun m =>
      (TINT_LEM_00022_superlevel_integrable D hS hg hgnn (by positivity)).2.2.2.1
    have hB_M : ∀ m, B m ∈ M.sets := fun m =>
      (TINT_LEM_00022_measurable_stability D hS).2.1 _ (hB_int m)
    -- Para cada `m`, `A ∩ B m` es `I`-integrable usando el criterio de Carathéodory sobre `T := B m`
    have hAB_int : ∀ m, TINT_DEF_00059_IsDaniellIntegrableSet D (A ∩ B m) := by
      intro m
      set Em := A ∩ B m
      have hBm_val : μstar (B m) = ofReal (TINT_DEF_00058_daniellIntegral D (extIndicator (B m))) := by
        rw [← hagree_M (B m) (hB_M m)]
        unfold TINT_DEF_00059_daniellMeasure; rw [if_pos (hB_int m)]
      have hBm_fin : μstar (B m) < posInf := by rw [hBm_val]; exact ofReal_lt_posInf _
      have hcar_Bm : μstar (B m ∩ A) + μstar (B m \ A) = μstar (B m) := (hA (B m)).symm
      have hBA_eq : B m ∩ A = Em := Set.inter_comm (B m) A
      have hBdiff_eq : B m \ A = B m \ Em := by ext x; simp [Em]
      rw [hBA_eq, hBdiff_eq] at hcar_Bm
      have hEm_fin : μstar Em < posInf :=
        lt_of_le_of_lt (le_trans (le_add_right _ _) (le_of_eq hcar_Bm)) hBm_fin
      have hDm_fin : μstar (B m \ Em) < posInf :=
        lt_of_le_of_lt (le_trans (le_add_left _ _) (le_of_eq hcar_Bm)) hBm_fin
      obtain ⟨r1, hr1, hr1eq⟩ := (lt_posInf_iff_exists_finite _).mp hEm_fin
      obtain ⟨r2, hr2, hr2eq⟩ := (lt_posInf_iff_exists_finite _).mp hDm_fin
      have hsum_r : r1 + r2 = TINT_DEF_00058_daniellIntegral D (extIndicator (B m)) := by
        rw [hr1eq, hr2eq, hBm_val, finite_add_finite,
          ofReal_of_nonneg (daniell_integral_nonneg (hB_int m) (extIndicator_nonneg _))] at hcar_Bm
        exact finite.inj hcar_Bm
      unfold TINT_DEF_00059_IsDaniellIntegrableSet
      rw [h80.1]
      intro ε hε
      obtain ⟨_, ⟨u1, hu1, hEu1, rfl⟩, hu1_lt⟩ := exists_lt_of_extInf_lt'
        (show TINT_DEF_00058_upperIntegral D (extIndicator Em) < .finite (r1 + ε / 3) by
          rw [← hμstar_ext Em, hr1eq]; show r1 < r1 + ε / 3; linarith)
      obtain ⟨_, ⟨u2, hu2, hDu2, rfl⟩, hu2_lt⟩ := exists_lt_of_extInf_lt'
        (show TINT_DEF_00058_upperIntegral D (extIndicator (B m \ Em)) < .finite (r2 + ε / 3) by
          rw [← hμstar_ext (B m \ Em), hr2eq]; show r2 < r2 + ε / 3; linarith)
      have hlo_eq := (upperIntegral_eq_daniellIntegral (hB_int m)).2
      have hlo_sup := lowerIntegral_eq_extSup_downCone D (extIndicator (B m))
      obtain ⟨_, ⟨v0, hv0, hv0_le, rfl⟩, hv0_gt⟩ := exists_lt_of_lt_extSup'
        (show TINT_DEF_00015_ExtReal.finite (TINT_DEF_00058_daniellIntegral D (extIndicator (B m)) - ε / 3) < _ by
          rw [← hlo_sup, hlo_eq, TINT_DEF_00015_ExtReal.finite_lt_finite]; linarith)
      cases hIu1 : TINT_DEF_00057_upIntegral D u1 with
      | posInf => rw [hIu1] at hu1_lt; exact False.elim hu1_lt
      | negInf => exact False.elim ((upCone_ne_negInf D hu1).2 hIu1)
      | finite ru1 =>
        cases hIu2 : TINT_DEF_00057_upIntegral D u2 with
        | posInf => rw [hIu2] at hu2_lt; exact False.elim hu2_lt
        | negInf => exact False.elim ((upCone_ne_negInf D hu2).2 hIu2)
        | finite ru2 =>
          cases hIv0 : TINT_DEF_00057_downIntegral D v0 with
          | negInf => rw [hIv0] at hv0_gt; exact False.elim hv0_gt
          | posInf =>
            exfalso
            have h1 : TINT_DEF_00057_upIntegral D (fun x => -v0 x) = .negInf := by
              unfold TINT_DEF_00057_downIntegral at hIv0
              cases h' : TINT_DEF_00057_upIntegral D (fun x => -v0 x) with
              | negInf => rfl
              | posInf => rw [h'] at hIv0; exact absurd hIv0 (by simp)
              | finite _ => rw [h'] at hIv0; exact absurd hIv0 (by simp)
            exact (upCone_ne_negInf D hv0).2 h1
          | finite rv0 =>
            rw [hIu1] at hu1_lt; rw [hIu2] at hu2_lt; rw [hIv0] at hv0_gt
            have hru1 : ru1 < r1 + ε / 3 := hu1_lt
            have hru2 : ru2 < r2 + ε / 3 := hu2_lt
            have hrv0 : TINT_DEF_00058_daniellIntegral D (extIndicator (B m)) - ε / 3 < rv0 := hv0_gt
            -- Definimos `v1 := -( (-v0) + u2 ) ∈ DownCone D` con `I_↓(v1) = rv0 - ru2`
            have hadd_up := hup_p.2.2.2.1 hv0 hu2 le_rfl
            let v1 : X → TINT_DEF_00015_ExtReal := fun x => -(extAddD (-v0 x) (u2 x))
            have hv1_dn : v1 ∈ TINT_DEF_00057_DownCone D := by
              change (fun x => -v1 x) ∈ TINT_DEF_00057_UpCone D
              simp_rw [v1, TINT_DEF_00015_ExtReal.neg_neg]
              exact hadd_up.1
            have hIv0_up : TINT_DEF_00057_upIntegral D (fun x => -v0 x) = .finite (-rv0) := by
              unfold TINT_DEF_00057_downIntegral at hIv0
              have := congrArg (fun z : TINT_DEF_00015_ExtReal => -z) hIv0
              simpa [TINT_DEF_00015_ExtReal.neg_neg] using this
            have hIv1 : TINT_DEF_00057_downIntegral D v1 = .finite (rv0 - ru2) := by
              unfold TINT_DEF_00057_downIntegral
              simp_rw [v1, TINT_DEF_00015_ExtReal.neg_neg]
              rw [hadd_up.2.1, hIv0_up, hIu2, extAddD_finite]
              show TINT_DEF_00015_ExtReal.finite (-(-rv0 + ru2)) = .finite (rv0 - ru2); ring_nf
            have hv1_le : ∀ x, v1 x ≤ extIndicator Em x := fun x => by
              have hne_v : -v0 x ≠ .negInf := (upCone_ne_negInf D hv0).1 x
              have hne_u : u2 x ≠ .negInf := (upCone_ne_negInf D hu2).1 x
              dsimp only [v1]
              cases hnvx : -v0 x with
              | negInf => exact False.elim (hne_v hnvx)
              | posInf =>
                cases hu2x : u2 x with
                | negInf => exact False.elim (hne_u hu2x)
                | posInf => change TINT_DEF_00015_ExtReal.negInf ≤ _; exact TINT_DEF_00015_ExtReal.negInf_le _
                | finite _ => change TINT_DEF_00015_ExtReal.negInf ≤ _; exact TINT_DEF_00015_ExtReal.negInf_le _
              | finite rnv =>
                cases hu2x : u2 x with
                | negInf => exact False.elim (hne_u hu2x)
                | posInf => change TINT_DEF_00015_ExtReal.negInf ≤ _; exact TINT_DEF_00015_ExtReal.negInf_le _
                | finite ru2x =>
                  rw [extAddD_finite]
                  have hv0x : v0 x = .finite (-rnv) := by
                    have := congrArg (fun z : TINT_DEF_00015_ExtReal => -z) hnvx
                    simpa [TINT_DEF_00015_ExtReal.neg_neg] using this
                  have h1 : -rnv ≤ TINT_DEF_00024_indicator (B m) x := by
                    have := hv0_le x; rw [hv0x] at this; exact this
                  have h2 : TINT_DEF_00024_indicator (B m \ Em) x ≤ ru2x := by
                    have := hDu2 x; rw [hu2x] at this; exact this
                  have hdiff_ind : TINT_DEF_00024_indicator (B m) x -
                      TINT_DEF_00024_indicator (B m \ Em) x = TINT_DEF_00024_indicator Em x := by
                    unfold TINT_DEF_00024_indicator
                    by_cases hxB : x ∈ B m
                    · by_cases hxA : x ∈ A
                      · simp [Em, hxA, hxB]
                      · simp [Em, hxA, hxB]
                    · simp [Em, hxB]
                  show -(rnv + ru2x) ≤ TINT_DEF_00024_indicator Em x
                  linarith
            refine ⟨v1, hv1_dn, u1, hu1, rv0 - ru2, ru1, hIv1, hIu1,
              fun x => ⟨hv1_le x, hEu1 x⟩, by linarith⟩
    -- `1_{A ∩ B_m} ∧ g ↑ 1_A ∧ g`
    let seq : ℕ → X → TINT_DEF_00015_ExtReal := fun m x => min (extIndicator (A ∩ B m) x) (g x)
    have hseq_mem : ∀ m, seq m ∈ TINT_DEF_00058_DaniellL1 D := fun m =>
      (h80.2.2.1 1 1 (hAB_int m) hg).2.2.2.2.2.2.2.1
    have hseq_inc : ∀ m x, seq m x ≤ seq (m + 1) x := fun m x => by
      refine min_le_min_right _ ?_
      unfold extIndicator TINT_DEF_00024_indicator
      by_cases h1 : x ∈ A ∩ B m
      · have h2 : x ∈ A ∩ B (m + 1) := by
          refine ⟨h1.1, lt_trans (b := TINT_DEF_00015_ExtReal.finite (1 / ((m : ℝ) + 1))) ?_ h1.2⟩
          show (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) < 1 / ((m : ℝ) + 1)
          exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
        simp [h1, h2]
      · rw [if_neg h1]; split_ifs <;> show (0 : ℝ) ≤ _ <;> norm_num
    have hseq_sup : ∀ x, TINT_PRO_00023_extSup (Set.range fun m => seq m x) =
        TINT_DEF_00059_extMid (-g x) (extIndicator A x) (g x) := by
      intro x
      rw [extMid_of_nonneg (extIndicator_nonneg A x) (hgnn x)]
      by_cases hxA : x ∈ A
      · by_cases hg0 : g x = .finite 0
        · rw [hg0, min_eq_right (extIndicator_nonneg A x)]
          have hall : ∀ m, seq m x = .finite 0 := fun m => by
            dsimp only [seq]; rw [hg0]; exact min_eq_right (extIndicator_nonneg _ x)
          refine le_antisymm ?_ ?_
          · refine extSup_le' ?_; rintro _ ⟨m, rfl⟩; dsimp only; rw [hall m]
          · rw [← hall 0]; exact le_extSup' (A := Set.range fun m => seq m x) ⟨0, rfl⟩
        · have hgpos : TINT_DEF_00015_ExtReal.finite 0 < g x :=
            lt_of_le_of_ne (hgnn x) (Ne.symm hg0)
          have h1 : extIndicator A x = .finite 1 := by simp [extIndicator, TINT_DEF_00024_indicator, hxA]
          rw [h1]
          refine le_antisymm ?_ ?_
          · refine extSup_le' ?_; rintro _ ⟨m, rfl⟩; exact min_le_min_right _ (extIndicator_le_one _ x)
          · have hex_m : ∃ m : ℕ, x ∈ B m := by
              cases hgx : g x with
              | negInf => rw [hgx] at hgpos; exact False.elim hgpos
              | posInf => exact ⟨0, by dsimp only [B, Set.mem_setOf_eq]; rw [hgx]; trivial⟩
              | finite r =>
                rw [hgx] at hgpos
                have hrpos : (0 : ℝ) < r := hgpos
                obtain ⟨m, hm⟩ := exists_nat_one_div_lt hrpos
                exact ⟨m, by change TINT_DEF_00015_ExtReal.finite (1 / ((m : ℝ) + 1)) < g x; rw [hgx]; exact hm⟩
            obtain ⟨m, hm⟩ := hex_m
            have hsm : seq m x = min (.finite 1) (g x) := by
              dsimp only [seq]
              have : extIndicator (A ∩ B m) x = .finite 1 := by
                simp [extIndicator, TINT_DEF_00024_indicator, hxA, hm]
              rw [this]
            rw [← hsm]; exact le_extSup' (A := Set.range fun k => seq k x) ⟨m, rfl⟩
      · have h0 : extIndicator A x = .finite 0 := by simp [extIndicator, TINT_DEF_00024_indicator, hxA]
        rw [h0, min_eq_left (hgnn x)]
        have hall : ∀ m, seq m x = .finite 0 := fun m => by
          dsimp only [seq]
          have : extIndicator (A ∩ B m) x = .finite 0 := by
            simp [extIndicator, TINT_DEF_00024_indicator, hxA]
          rw [this, min_eq_left (hgnn x)]
        refine le_antisymm ?_ ?_
        · refine extSup_le' ?_; rintro _ ⟨m, rfl⟩; dsimp only; rw [hall m]
        · rw [← hall 0]; exact le_extSup' (A := Set.range fun k => seq k x) ⟨0, rfl⟩
    have hseq_bd : ∀ m, TINT_DEF_00058_daniellIntegral D (seq m) ≤
        TINT_DEF_00058_daniellIntegral D g := fun m =>
      daniell_mono_of_all (hseq_mem m) hg fun x => min_le_right _ _
    exact (hmct seq (fun x => TINT_DEF_00059_extMid (-g x) (extIndicator A x) (g x))
      hseq_mem
      (fun m => daniell_ae_of_all D (hseq_inc m))
      (daniell_ae_of_all D fun x => (hseq_sup x).symm)
      ⟨TINT_DEF_00058_daniellIntegral D g, hseq_bd⟩).1
  have hsig_eq : TINT_THM_00024_caratheodorySigma μstar = M := by
    ext E; exact ⟨fun hE => hcar_sub_M hE, fun hE => hM_sub_car hE⟩
  refine ⟨hagree_M, hsig_eq, fun E hE => (hagree_M E hE).symm⟩

end TratadoIntegracion.Chapter15.DaniellStoneRepresentation
