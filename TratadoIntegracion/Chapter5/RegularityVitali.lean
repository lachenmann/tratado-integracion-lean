import TratadoIntegracion.Chapter5.LebesgueMeasure

/-!
# Capítulo 5, Secciones 5.6–5.7 — Invariancia geométrica, regularidad y teorema de Vitali

Certificación en nivel `lean-structural` sobre `ℝ` de los tres resultados finales de
`TINT-C05 v1.0.0`:

- `TINT-PRO-00028` (§5.6.1, `choice-use: AC_omega`): Invariancia por traslaciones,
  homogeneidad de escalado `λ_n*(c E) = |c|^n λ_n*(E)` (bajo `TINT-CNV-00002`) y
  reflexiones `-E` en `ℝⁿ`.
- `TINT-THM-00026` (§5.6.2, `choice-use: AC_omega`): Caracterización quíntuple de los
  conjuntos Lebesgue-medibles por abiertos, `G_δ`, cerrados y `F_σ`, y fórmulas de
  regularidad exterior por abiertos e interior por compactos (para medidas finitas e
  infinitas vía `σ`-finitud).
- `TINT-THM-00027` (§5.7.1, `choice-use: AC`): Teorema de Vitali (1905) — existencia
  de un subconjunto no Lebesgue-medible `V ⊆ [0, 1]` bajo elección plena `AC`, rigidez
  interna (`λ₁(A) = 0` para todo medible `A ⊆ V`, `λ₁*(V) > 0`, supremo interior por
  compactos `0`) y teorema de imposibilidad de una medida universal `σ`-aditiva,
  invariante por traslaciones y normalizada sobre `𝒫(ℝ)`.

Sin importaciones de teoría de la medida, reales extendidos preconstruidos ni integración
de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter5.RegularityVitali

open Function
open TratadoIntegracion.Chapter3.MultipleRiemann
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure

/-! ### `TINT-PRO-00028` (§5.6.1, `choice-use: AC_omega`): Traslaciones, escalado y reflexiones -/

/-- Traslación `E + v := {x + v : x ∈ E}` en `ℝⁿ`. -/
def TINT_PRO_00028_translateSet {n : ℕ} (E : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  (fun x : Fin n → ℝ => fun i => x i + v i) '' E

/-- Homotecia `c E := {c x : x ∈ E}` en `ℝⁿ`. -/
def TINT_PRO_00028_scaleSet {n : ℕ} (c : ℝ) (E : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  (fun x : Fin n → ℝ => fun i => c * x i) '' E

private def translateRect {n : ℕ} (v : Fin n → ℝ) (R : TINT_DEF_00008_Rect n) :
    TINT_DEF_00008_Rect n where
  lower i := R.lower i + v i
  upper i := R.upper i + v i
  lt i := by linarith [R.lt i]

private lemma translateRect_vol {n : ℕ} (v : Fin n → ℝ) (R : TINT_DEF_00008_Rect n) :
    (translateRect v R).vol = R.vol := by
  unfold TINT_DEF_00008_Rect.vol translateRect
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

private lemma translateRect_openSet {n : ℕ} (v : Fin n → ℝ) (R : TINT_DEF_00008_Rect n) :
    (translateRect v R).toOpenSet = TINT_PRO_00028_translateSet R.toOpenSet v := by
  ext y
  simp only [TINT_DEF_00008_Rect.toOpenSet, translateRect, TINT_PRO_00028_translateSet,
    Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro hy
    refine ⟨fun i => y i - v i, fun i => ?_, funext fun i => by ring⟩
    exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  · rintro ⟨x, hx, rfl⟩ i
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private lemma translateSet_le {n : ℕ} (E : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_translateSet E v) ≤
      TINT_PRO_00027_lebesgueOuter n E := by
  refine le_nnInf ?_
  rintro _ ⟨U, hcov, rfl⟩
  let U' : ℕ → Option (TINT_DEF_00008_Rect n) := fun k => (U k).map (translateRect v)
  have hcov' : TINT_PRO_00028_translateSet E v ⊆ ⋃ k, TINT_DEF_00022_boxSet (U' k) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hx)
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    dsimp only [U']
    cases hU : U k with
    | none => rw [hU] at hxk; exact False.elim hxk
    | some R =>
      rw [hU] at hxk
      simp only [Option.map_some, TINT_DEF_00022_boxSet, translateRect_openSet]
      exact ⟨x, hxk, rfl⟩
  have hvol : (fun k => TINT_DEF_00022_boxVol (U' k)) =
      (fun k => TINT_DEF_00022_boxVol (U k)) := by
    ext k
    dsimp only [U']
    cases U k with
    | none => rfl
    | some R =>
      simp only [Option.map_some, TINT_DEF_00022_boxVol]
      exact ext_finite (translateRect_vol v R)
  rw [← hvol]
  exact nnInf_le ⟨U', hcov', rfl⟩

private lemma translateSet_add {n : ℕ} (E : Set (Fin n → ℝ)) (v w : Fin n → ℝ) :
    TINT_PRO_00028_translateSet (TINT_PRO_00028_translateSet E v) w =
      TINT_PRO_00028_translateSet E (fun i => v i + w i) := by
  ext y
  simp only [TINT_PRO_00028_translateSet, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, funext fun i => by ring⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => x i + v i, ⟨x, hx, rfl⟩, funext fun i => by ring⟩

private lemma translateSet_zero {n : ℕ} (E : Set (Fin n → ℝ)) :
    TINT_PRO_00028_translateSet E (fun _ => 0) = E := by
  ext y
  simp [TINT_PRO_00028_translateSet]

private lemma translateSet_neg_cancel {n : ℕ} (E : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    TINT_PRO_00028_translateSet (TINT_PRO_00028_translateSet E v) (fun i => -v i) = E := by
  rw [translateSet_add]
  have h0 : (fun i => v i + -v i) = (fun _ => 0) := funext fun i => add_neg_cancel (v i)
  rw [h0, translateSet_zero]

private lemma translate_inj {n : ℕ} (v : Fin n → ℝ) :
    Function.Injective (fun x : Fin n → ℝ => fun i => x i + v i) := by
  intro x y hxy
  ext i
  have := congrFun hxy i
  linarith

/-- `TINT-PRO-00028` (Parte 1, `choice-use: AC_omega`): Invariancia por traslaciones de
`λ_n*`, `ℒ(ℝⁿ)` y `λ_n` en `ℝⁿ`. -/
theorem TINT_PRO_00028_translation_invariance {n : ℕ} (E : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_translateSet E v) =
      TINT_PRO_00027_lebesgueOuter n E ∧
    (E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
      TINT_PRO_00028_translateSet E v ∈ (TINT_DEF_00022_lebesgueSigma n).sets) ∧
    TINT_DEF_00022_lebesgueMeasure n (TINT_PRO_00028_translateSet E v) =
      TINT_DEF_00022_lebesgueMeasure n E := by
  have houter : TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_translateSet E v) =
      TINT_PRO_00027_lebesgueOuter n E := by
    refine le_antisymm (translateSet_le E v) ?_
    have h2 := translateSet_le (TINT_PRO_00028_translateSet E v) (fun i => -v i)
    rwa [translateSet_neg_cancel] at h2
  have hmeas_imp : ∀ (F : Set (Fin n → ℝ)) (w : Fin n → ℝ),
      F ∈ (TINT_DEF_00022_lebesgueSigma n).sets →
      TINT_PRO_00028_translateSet F w ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
    intro F w hF A
    have houter_w : ∀ S : Set (Fin n → ℝ),
        TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_translateSet S (fun i => -w i)) =
          TINT_PRO_00027_lebesgueOuter n S := fun S => by
      refine le_antisymm (translateSet_le S _) ?_
      have h2 := translateSet_le (TINT_PRO_00028_translateSet S (fun i => -w i)) w
      have hc : TINT_PRO_00028_translateSet (TINT_PRO_00028_translateSet S (fun i => -w i)) w = S := by
        rw [translateSet_add]
        have h0 : (fun i => -w i + w i) = (fun _ => 0) := funext fun i => neg_add_cancel (w i)
        rw [h0, translateSet_zero]
      rwa [hc] at h2
    have h1 : TINT_PRO_00028_translateSet (A ∩ TINT_PRO_00028_translateSet F w) (fun i => -w i) =
        TINT_PRO_00028_translateSet A (fun i => -w i) ∩ F := by
      unfold TINT_PRO_00028_translateSet
      rw [Set.image_inter (translate_inj _)]
      congr 1
      exact translateSet_neg_cancel F w
    have h2 : TINT_PRO_00028_translateSet (A \ TINT_PRO_00028_translateSet F w) (fun i => -w i) =
        TINT_PRO_00028_translateSet A (fun i => -w i) \ F := by
      unfold TINT_PRO_00028_translateSet
      rw [Set.image_sdiff (translate_inj _)]
      congr 1
      exact translateSet_neg_cancel F w
    rw [← houter_w A, ← houter_w (A ∩ TINT_PRO_00028_translateSet F w),
        ← houter_w (A \ TINT_PRO_00028_translateSet F w), h1, h2]
    exact hF (TINT_PRO_00028_translateSet A (fun i => -w i))
  refine ⟨houter, ⟨hmeas_imp E v, fun hEv => ?_⟩, houter⟩
  have := hmeas_imp (TINT_PRO_00028_translateSet E v) (fun i => -v i) hEv
  rwa [translateSet_neg_cancel] at this

private noncomputable def scaleRect {n : ℕ} {c : ℝ} (hc : c ≠ 0) (R : TINT_DEF_00008_Rect n) :
    TINT_DEF_00008_Rect n where
  lower i := if 0 < c then c * R.lower i else c * R.upper i
  upper i := if 0 < c then c * R.upper i else c * R.lower i
  lt i := by
    split_ifs with hpos
    · exact mul_lt_mul_of_pos_left (R.lt i) hpos
    · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc
      exact mul_lt_mul_of_neg_left (R.lt i) hneg

private lemma scaleRect_vol {n : ℕ} {c : ℝ} (hc : c ≠ 0) (R : TINT_DEF_00008_Rect n) :
    (scaleRect hc R).vol = |c| ^ n * R.vol := by
  unfold TINT_DEF_00008_Rect.vol scaleRect
  have hterm : ∀ i : Fin n,
      ((if 0 < c then c * R.upper i else c * R.lower i) -
       (if 0 < c then c * R.lower i else c * R.upper i)) = |c| * (R.upper i - R.lower i) := by
    intro i
    split_ifs with hpos
    · rw [abs_of_pos hpos]; ring
    · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc
      rw [abs_of_neg hneg]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma scaleRect_openSet {n : ℕ} {c : ℝ} (hc : c ≠ 0) (R : TINT_DEF_00008_Rect n) :
    (scaleRect hc R).toOpenSet = TINT_PRO_00028_scaleSet c R.toOpenSet := by
  ext y
  simp only [TINT_DEF_00008_Rect.toOpenSet, scaleRect, TINT_PRO_00028_scaleSet,
    Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro hy
    refine ⟨fun i => c⁻¹ * y i, fun i => ?_, funext fun i => by field_simp⟩
    have hyi := hy i
    split_ifs at hyi with hpos
    · have hinv : 0 < c⁻¹ := inv_pos.mpr hpos
      have h1 : c⁻¹ * (c * R.lower i) < c⁻¹ * y i := mul_lt_mul_of_pos_left hyi.1 hinv
      have h2 : c⁻¹ * y i < c⁻¹ * (c * R.upper i) := mul_lt_mul_of_pos_left hyi.2 hinv
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h1 h2
      exact ⟨h1, h2⟩
    · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc
      have hinv : c⁻¹ < 0 := inv_lt_zero.mpr hneg
      have h1 : c⁻¹ * y i < c⁻¹ * (c * R.upper i) := mul_lt_mul_of_neg_left hyi.1 hinv
      have h2 : c⁻¹ * (c * R.lower i) < c⁻¹ * y i := mul_lt_mul_of_neg_left hyi.2 hinv
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h1 h2
      exact ⟨h2, h1⟩
  · rintro ⟨x, hx, rfl⟩ i
    split_ifs with hpos
    · exact ⟨mul_lt_mul_of_pos_left (hx i).1 hpos, mul_lt_mul_of_pos_left (hx i).2 hpos⟩
    · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc
      exact ⟨mul_lt_mul_of_neg_left (hx i).2 hneg, mul_lt_mul_of_neg_left (hx i).1 hneg⟩

private lemma scaleSet_le {n : ℕ} {c : ℝ} (hc : c ≠ 0) (E : Set (Fin n → ℝ)) :
    TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_scaleSet c E) ≤
      ofReal (|c| ^ n) * TINT_PRO_00027_lebesgueOuter n E := by
  have hinv_le : ofReal (|c⁻¹| ^ n) * TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_scaleSet c E) ≤
      TINT_PRO_00027_lebesgueOuter n E := by
    refine le_nnInf ?_
    rintro _ ⟨U, hcov, rfl⟩
    let U' : ℕ → Option (TINT_DEF_00008_Rect n) := fun k => (U k).map (scaleRect hc)
    have hcov' : TINT_PRO_00028_scaleSet c E ⊆ ⋃ k, TINT_DEF_00022_boxSet (U' k) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hx)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      dsimp only [U']
      cases hU : U k with
      | none => rw [hU] at hxk; exact False.elim hxk
      | some R =>
        rw [hU] at hxk
        simp only [Option.map_some, TINT_DEF_00022_boxSet, scaleRect_openSet]
        exact ⟨x, hxk, rfl⟩
    have hvol : ∀ k, TINT_DEF_00022_boxVol (U' k) =
        ofReal (|c| ^ n) * TINT_DEF_00022_boxVol (U k) := fun k => by
      dsimp only [U']
      cases U k with
      | none => simp [TINT_DEF_00022_boxVol]
      | some R =>
        simp only [Option.map_some, TINT_DEF_00022_boxVol]
        rw [ofReal_of_nonneg (by positivity), finite_mul_finite]
        exact ext_finite (scaleRect_vol hc R)
    have h1 : TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_scaleSet c E) ≤
        ofReal (|c| ^ n) * TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) := by
      calc TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_scaleSet c E)
          ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U' k)) :=
              nnInf_le ⟨U', hcov', rfl⟩
        _ = TINT_DEF_00016_extSeries (fun k => ofReal (|c| ^ n) * TINT_DEF_00022_boxVol (U k)) := by
              simp_rw [hvol]
        _ = ofReal (|c| ^ n) * TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) :=
              TINT_THM_00022_mul_const _ _
    have hmul := mul_le_mul' (le_refl (ofReal (|c⁻¹| ^ n))) h1
    rw [← mul_assoc] at hmul
    have hprod1 : ofReal (|c⁻¹| ^ n) * ofReal (|c| ^ n) = 1 := by
      rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity), finite_mul_finite]
      have heq : |c⁻¹| ^ n * |c| ^ n = 1 := by
        rw [← mul_pow, ← abs_mul, inv_mul_cancel₀ hc, abs_one, one_pow]
      exact ext_finite heq
    rw [hprod1, one_mul] at hmul
    exact hmul
  have hmul := mul_le_mul' (le_refl (ofReal (|c| ^ n))) hinv_le
  rw [← mul_assoc] at hmul
  have hprod1 : ofReal (|c| ^ n) * ofReal (|c⁻¹| ^ n) = 1 := by
    rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity), finite_mul_finite]
    have heq : |c| ^ n * |c⁻¹| ^ n = 1 := by
      rw [← mul_pow, ← abs_mul, mul_inv_cancel₀ hc, abs_one, one_pow]
    exact ext_finite heq
  rw [hprod1, one_mul] at hmul
  exact hmul

private lemma scaleSet_mul {n : ℕ} (c d : ℝ) (E : Set (Fin n → ℝ)) :
    TINT_PRO_00028_scaleSet c (TINT_PRO_00028_scaleSet d E) =
      TINT_PRO_00028_scaleSet (c * d) E := by
  ext y
  simp only [TINT_PRO_00028_scaleSet, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, funext fun i => by ring⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => d * x i, ⟨x, hx, rfl⟩, funext fun i => by ring⟩

private lemma scaleSet_one {n : ℕ} (E : Set (Fin n → ℝ)) :
    TINT_PRO_00028_scaleSet 1 E = E := by
  ext y
  simp [TINT_PRO_00028_scaleSet]

private lemma scale_inj {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun x : Fin n → ℝ => fun i => c * x i) := by
  intro x y hxy
  ext i
  have h := congrFun hxy i
  exact mul_left_cancel₀ hc h

/-- `TINT-PRO-00028` (Parte 2, `choice-use: AC_omega`): Homogeneidad de escalado
`λ_n*(c E) = |c|^n λ_n*(E)` (bajo `TINT-CNV-00002`), preservación de medibilidad y
reflexión `-E` en `ℝⁿ` (`n ≥ 1`). -/
theorem TINT_PRO_00028_scaling_and_reflection {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (E : Set (Fin n → ℝ)) :
    TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_scaleSet c E) =
      ofReal (|c| ^ n) * TINT_PRO_00027_lebesgueOuter n E ∧
    (E ∈ (TINT_DEF_00022_lebesgueSigma n).sets →
      TINT_PRO_00028_scaleSet c E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) ∧
    (c ≠ 0 →
      (E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
        TINT_PRO_00028_scaleSet c E ∈ (TINT_DEF_00022_lebesgueSigma n).sets)) ∧
    (E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
      TINT_PRO_00028_scaleSet (-1) E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) ∧
    TINT_DEF_00022_lebesgueMeasure n (TINT_PRO_00028_scaleSet (-1) E) =
      TINT_DEF_00022_lebesgueMeasure n E := by
  have houter_nz : ∀ {d : ℝ}, d ≠ 0 → ∀ F : Set (Fin n → ℝ),
      TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_scaleSet d F) =
        ofReal (|d| ^ n) * TINT_PRO_00027_lebesgueOuter n F := by
    intro d hd F
    refine le_antisymm (scaleSet_le hd F) ?_
    have h1 := scaleSet_le (inv_ne_zero hd) (TINT_PRO_00028_scaleSet d F)
    rw [scaleSet_mul, inv_mul_cancel₀ hd, scaleSet_one] at h1
    have hmul := mul_le_mul' (le_refl (ofReal (|d| ^ n))) h1
    rw [← mul_assoc] at hmul
    have hprod1 : ofReal (|d| ^ n) * ofReal (|d⁻¹| ^ n) = 1 := by
      rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity), finite_mul_finite]
      have heq : |d| ^ n * |d⁻¹| ^ n = 1 := by
        rw [← mul_pow, ← abs_mul, mul_inv_cancel₀ hd, abs_one, one_pow]
      exact ext_finite heq
    rw [hprod1, one_mul] at hmul
    exact hmul
  have hmeas_nz : ∀ {d : ℝ}, d ≠ 0 → ∀ F : Set (Fin n → ℝ),
      F ∈ (TINT_DEF_00022_lebesgueSigma n).sets →
      TINT_PRO_00028_scaleSet d F ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
    intro d hd F hF A
    have h1 : TINT_PRO_00028_scaleSet d⁻¹ (A ∩ TINT_PRO_00028_scaleSet d F) =
        TINT_PRO_00028_scaleSet d⁻¹ A ∩ F := by
      unfold TINT_PRO_00028_scaleSet
      rw [Set.image_inter (scale_inj (inv_ne_zero hd))]
      congr 1
      change TINT_PRO_00028_scaleSet d⁻¹ (TINT_PRO_00028_scaleSet d F) = F
      rw [scaleSet_mul, inv_mul_cancel₀ hd, scaleSet_one]
    have h2 : TINT_PRO_00028_scaleSet d⁻¹ (A \ TINT_PRO_00028_scaleSet d F) =
        TINT_PRO_00028_scaleSet d⁻¹ A \ F := by
      unfold TINT_PRO_00028_scaleSet
      rw [Set.image_sdiff (scale_inj (inv_ne_zero hd))]
      congr 1
      change TINT_PRO_00028_scaleSet d⁻¹ (TINT_PRO_00028_scaleSet d F) = F
      rw [scaleSet_mul, inv_mul_cancel₀ hd, scaleSet_one]
    have hback : ∀ S : Set (Fin n → ℝ),
        TINT_PRO_00027_lebesgueOuter n S =
          ofReal (|d| ^ n) * TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_scaleSet d⁻¹ S) := fun S => by
      have hEq := houter_nz hd (TINT_PRO_00028_scaleSet d⁻¹ S)
      rw [scaleSet_mul, mul_inv_cancel₀ hd, scaleSet_one] at hEq
      exact hEq
    rw [hback A, hback (A ∩ TINT_PRO_00028_scaleSet d F), hback (A \ TINT_PRO_00028_scaleSet d F),
        h1, h2, ← mul_add, ← hF (TINT_PRO_00028_scaleSet d⁻¹ A)]
  have hrefl_iff : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
      TINT_PRO_00028_scaleSet (-1) E ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
    have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
    constructor
    · exact hmeas_nz hm1 E
    · intro h
      have h2 := hmeas_nz hm1 _ h
      rw [scaleSet_mul, show (-1 : ℝ) * -1 = 1 by norm_num, scaleSet_one] at h2
      exact h2
  have hrefl_val : TINT_DEF_00022_lebesgueMeasure n (TINT_PRO_00028_scaleSet (-1) E) =
      TINT_DEF_00022_lebesgueMeasure n E := by
    change TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_scaleSet (-1) E) =
      TINT_PRO_00027_lebesgueOuter n E
    rw [houter_nz (by norm_num : (-1 : ℝ) ≠ 0) E]
    simp [show finite 1 zero_le_one = (1 : TINT_DEF_00015_NNExtReal) from rfl]
  by_cases hc : c = 0
  · subst hc
    have hsub0 : TINT_PRO_00028_scaleSet 0 E ⊆ ({fun _ : Fin n => (0 : ℝ)} : Set (Fin n → ℝ)) := by
      rintro _ ⟨x, _, rfl⟩
      ext i; simp
    have hnull0 := (TINT_PRO_00027_countable_null hn (Set.countable_singleton (fun _ : Fin n => (0 : ℝ)))).1
    have h0E : TINT_PRO_00027_lebesgueOuter n (TINT_PRO_00028_scaleSet 0 E) = 0 :=
      le_antisymm (hnull0 ▸ (TINT_PRO_00027_lebesgueOuter n).mono hsub0) (zero_le _)
    have hpow0 : |(0 : ℝ)| ^ n = 0 := by
      rw [abs_zero]
      exact zero_pow (by omega)
    have hrhs0 : ofReal (|(0 : ℝ)| ^ n) * TINT_PRO_00027_lebesgueOuter n E = 0 := by
      rw [hpow0, ofReal_of_nonneg (le_refl 0), ← zero_def, zero_mul]
    have hmeas0 : TINT_PRO_00028_scaleSet 0 E ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter n)).1 _ h0E
    exact ⟨h0E.trans hrhs0.symm, fun _ => hmeas0, fun h => False.elim (h rfl), hrefl_iff, hrefl_val⟩
  · refine ⟨houter_nz hc E, hmeas_nz hc E, fun _ => ⟨hmeas_nz hc E, fun h => ?_⟩, hrefl_iff, hrefl_val⟩
    have h2 := hmeas_nz (inv_ne_zero hc) _ h
    rwa [scaleSet_mul, inv_mul_cancel₀ hc, scaleSet_one] at h2

/-- Corolario 1D de `TINT-PRO-00028`: invariancia por traslaciones de `λ₁*`, `ℒ(ℝ)` y `λ₁`. -/
theorem TINT_PRO_00028_translation_invariance_1D (E : Set ℝ) (t : ℝ) :
    TINT_DEF_00022_lebesgueOuter1D ((fun x => x + t) '' E) =
      TINT_DEF_00022_lebesgueOuter1D E ∧
    (E ∈ TINT_DEF_00022_lebesgueSigma1D.sets ↔
      (fun x => x + t) '' E ∈ TINT_DEF_00022_lebesgueSigma1D.sets) ∧
    TINT_DEF_00022_lebesgueMeasure1D ((fun x => x + t) '' E) =
      TINT_DEF_00022_lebesgueMeasure1D E := by
  have himg : TINT_DEF_00022_embed1D '' ((fun x => x + t) '' E) =
      TINT_PRO_00028_translateSet (TINT_DEF_00022_embed1D '' E) (fun _ => t) := by
    ext v
    simp only [Set.mem_image, TINT_PRO_00028_translateSet]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨TINT_DEF_00022_embed1D x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x + t, ⟨x, hx, rfl⟩, rfl⟩
  have h1 := TINT_PRO_00028_translation_invariance (TINT_DEF_00022_embed1D '' E) (fun _ => t)
  have houter : TINT_DEF_00022_lebesgueOuter1D ((fun x => x + t) '' E) =
      TINT_DEF_00022_lebesgueOuter1D E := by
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' ((fun x => x + t) '' E)) = _
    rw [himg]
    exact h1.1
  have hmeas_iff_1D : ∀ F : Set ℝ,
      F ∈ TINT_DEF_00022_lebesgueSigma1D.sets ↔
        TINT_DEF_00022_embed1D '' F ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := by
    intro F
    constructor
    · intro hF A
      have hA : A = TINT_DEF_00022_embed1D '' (TINT_DEF_00022_embed1D.symm '' A) := by
        ext v; simp
      rw [hA]
      have hspec := hF (TINT_DEF_00022_embed1D.symm '' A)
      change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (TINT_DEF_00022_embed1D.symm '' A)) =
        TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' ((TINT_DEF_00022_embed1D.symm '' A) ∩ F)) +
        TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' ((TINT_DEF_00022_embed1D.symm '' A) \ F)) at hspec
      rwa [Set.image_inter TINT_DEF_00022_embed1D.injective,
           Set.image_sdiff TINT_DEF_00022_embed1D.injective] at hspec
    · intro hF A
      change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) =
        TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A ∩ F)) +
        TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A \ F))
      rw [Set.image_inter TINT_DEF_00022_embed1D.injective,
          Set.image_sdiff TINT_DEF_00022_embed1D.injective]
      exact hF (TINT_DEF_00022_embed1D '' A)
  refine ⟨houter, ?_, houter⟩
  rw [hmeas_iff_1D E, hmeas_iff_1D ((fun x => x + t) '' E), himg]
  exact h1.2.1

/-! ### `TINT-THM-00026` (§5.6.2, `choice-use: AC_omega`): Regularidad exterior e interior -/

/-- Caso finito de `(1) ⇒ (2)`: si `E ∈ ℒ(ℝⁿ)` y `λ_n(E) < +∞`, existe un abierto `U ⊇ E`
con `λ_n*(U \ E) < ε`. -/
private lemma exists_open_approx_of_finite {n : ℕ} {E : Set (Fin n → ℝ)}
    (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets)
    (hfin : TINT_DEF_00022_lebesgueMeasure n E < posInf)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧ E ⊆ U ∧
      TINT_PRO_00027_lebesgueOuter n (U \ E) < ofReal ε := by
  obtain ⟨r, hr, hrEq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
  have hlt : TINT_DEF_00022_lebesgueOuterVal E < finite (r + ε) (by linarith) := by
    change TINT_DEF_00022_lebesgueMeasure n E < finite (r + ε) (by linarith)
    rw [hrEq]
    show r < r + ε
    linarith
  obtain ⟨_, ⟨U, hcov, rfl⟩, hUlt⟩ := exists_lt_of_nnInf_lt hlt
  let W : Set (Fin n → ℝ) := ⋃ k, TINT_DEF_00022_boxSet (U k)
  have hW_open : TINT_DEF_00018_IsOpenN W := by
    refine isOpenN_iUnion _ fun k => ?_
    cases U k with
    | none => exact isOpenN_empty n
    | some R => exact isOpenN_openBox R.lower R.upper
  have hW_meas : W ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel hW_open)
  have hW_le : TINT_DEF_00022_lebesgueMeasure n W ≤
      TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) := by
    have hsub := (TINT_PRO_00027_lebesgueOuter n).iUnion_le (fun k => TINT_DEF_00022_boxSet (U k))
    have hterm : ∀ k, TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00022_boxSet (U k)) =
        TINT_DEF_00022_boxVol (U k) := fun k => by
      cases U k with
      | none => exact (TINT_PRO_00027_lebesgueOuter n).empty
      | some R =>
        simp only [TINT_DEF_00022_boxSet, TINT_DEF_00022_boxVol]
        change TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox R.lower R.upper) =
          finite R.vol (le_of_lt R.vol_pos)
        rw [TINT_THM_00025_box_vol.2.1 R.lower R.upper R.lt]
        exact ofReal_of_nonneg (le_of_lt R.vol_pos)
    simp_rw [hterm] at hsub
    exact hsub
  have hW_lt : TINT_DEF_00022_lebesgueMeasure n W < finite (r + ε) (by linarith) :=
    lt_of_le_of_lt hW_le hUlt
  have hsplit := (TINT_PRO_00026_mono_and_sdiff (TINT_DEF_00022_lebesgueMeasure n) hE hW_meas hcov).1
  have hdiff_fin : TINT_DEF_00022_lebesgueMeasure n (W \ E) < posInf := by
    have hle : TINT_DEF_00022_lebesgueMeasure n (W \ E) ≤ TINT_DEF_00022_lebesgueMeasure n W :=
      (TINT_PRO_00027_lebesgueOuter n).mono Set.sdiff_subset
    exact lt_of_le_of_lt hle (lt_trans hW_lt (finite_lt_posInf _ _))
  obtain ⟨d, hd, hdEq⟩ := (lt_posInf_iff_exists_finite _).mp hdiff_fin
  refine ⟨W, hW_open, hcov, ?_⟩
  change TINT_DEF_00022_lebesgueMeasure n (W \ E) < ofReal ε
  rw [hdEq, ofReal_of_nonneg (le_of_lt hε)]
  rw [hsplit, hrEq, hdEq, finite_add_finite] at hW_lt
  have hlt_real : r + d < r + ε := hW_lt
  show d < ε
  linarith

/-- `TINT-THM-00026` (Parte 1, `choice-use: AC_omega`): Equivalencia de las cinco
caracterizaciones topológicas y de regularidad de `E ∈ ℒ(ℝⁿ)`. -/
theorem TINT_THM_00026_regularity_characterization {n : ℕ} (E : Set (Fin n → ℝ)) :
    (E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
      ∀ ε : ℝ, 0 < ε → ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧ E ⊆ U ∧
        TINT_PRO_00027_lebesgueOuter n (U \ E) < ofReal ε) ∧
    (E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
      ∃ G : Set (Fin n → ℝ), TINT_DEF_00019_IsGDelta G ∧ E ⊆ G ∧
        TINT_PRO_00027_lebesgueOuter n (G \ E) = 0) ∧
    (E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
      ∀ ε : ℝ, 0 < ε → ∃ F : Set (Fin n → ℝ), TINT_DEF_00018_IsClosedN F ∧ F ⊆ E ∧
        TINT_PRO_00027_lebesgueOuter n (E \ F) < ofReal ε) ∧
    (E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
      ∃ F : Set (Fin n → ℝ), TINT_DEF_00019_IsFSigma F ∧ F ⊆ E ∧
        TINT_PRO_00027_lebesgueOuter n (E \ F) = 0) := by
  -- Probamos el ciclo `(1) ⇒ (2) ⇒ (3) ⇒ (1)` para cualquier conjunto `A ⊆ ℝⁿ`
  have h123 : ∀ A : Set (Fin n → ℝ),
      (A ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
        ∀ ε : ℝ, 0 < ε → ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧ A ⊆ U ∧
          TINT_PRO_00027_lebesgueOuter n (U \ A) < ofReal ε) ∧
      (A ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
        ∃ G : Set (Fin n → ℝ), TINT_DEF_00019_IsGDelta G ∧ A ⊆ G ∧
          TINT_PRO_00027_lebesgueOuter n (G \ A) = 0) := by
    intro A
    have h1_to_2 : A ∈ (TINT_DEF_00022_lebesgueSigma n).sets →
        ∀ ε : ℝ, 0 < ε → ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧ A ⊆ U ∧
          TINT_PRO_00027_lebesgueOuter n (U \ A) < ofReal ε := by
      intro hA ε hε
      let Q : ℕ → Set (Fin n → ℝ) := fun m =>
        TINT_DEF_00018_closedBox (fun _ => -((m : ℝ) + 1)) (fun _ => (m : ℝ) + 1)
      have hQ_meas : ∀ m, Q m ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun m =>
        TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _))
      have hQ_fin : ∀ m, TINT_DEF_00022_lebesgueMeasure n (Q m) < posInf := fun m => by
        change TINT_PRO_00027_lebesgueOuter n (Q m) < posInf
        rw [TINT_THM_00025_box_vol.1 _ _ (fun _ => by linarith)]
        exact finite_lt_posInf _ _
      have hQ_cov : (⋃ m, Q m) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q, TINT_DEF_00018_closedBox, Set.mem_setOf_eq]
        by_cases hn : n = 0
        · subst hn; exact ⟨0, fun i => Fin.elim0 i⟩
        · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
            ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
          let M := Finset.univ.sup' hne (fun i : Fin n => |x i|)
          obtain ⟨m, hm⟩ := exists_nat_gt M
          refine ⟨m, fun i => ?_⟩
          have hi : |x i| ≤ M := Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)
          exact abs_le.mp (by linarith)
      let Am : ℕ → Set (Fin n → ℝ) := fun m => A ∩ Q m
      have hAm_meas : ∀ m, Am m ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun m =>
        (TINT_DEF_00022_lebesgueSigma n).inter_mem hA (hQ_meas m)
      have hAm_fin : ∀ m, TINT_DEF_00022_lebesgueMeasure n (Am m) < posInf := fun m =>
        lt_of_le_of_lt ((TINT_PRO_00027_lebesgueOuter n).mono Set.inter_subset_right) (hQ_fin m)
      -- Invocación de `AC_omega`: para cada `m`, elegir un abierto `U_m ⊇ A_m` con `λ*(U_m \ A_m) < ε / 2^(m+2)`
      have hex : ∀ m : ℕ, ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧ Am m ⊆ U ∧
          TINT_PRO_00027_lebesgueOuter n (U \ Am m) < ofReal (ε * (1 / 2 : ℝ) ^ (m + 2)) :=
        fun m => exists_open_approx_of_finite (hAm_meas m) (hAm_fin m) (by positivity)
      classical
      let U : ℕ → Set (Fin n → ℝ) := fun m => (hex m).choose
      have hU_open : ∀ m, TINT_DEF_00018_IsOpenN (U m) := fun m => (hex m).choose_spec.1
      have hU_sub : ∀ m, Am m ⊆ U m := fun m => (hex m).choose_spec.2.1
      have hU_lt : ∀ m, TINT_PRO_00027_lebesgueOuter n (U m \ Am m) ≤
          ofReal (ε * (1 / 2 : ℝ) ^ (m + 2)) := fun m => le_of_lt (hex m).choose_spec.2.2
      refine ⟨⋃ m, U m, isOpenN_iUnion U hU_open, ?_, ?_⟩
      · intro x hx
        have hxQ : x ∈ ⋃ m, Q m := by rw [hQ_cov]; trivial
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxQ
        exact Set.mem_iUnion.mpr ⟨m, hU_sub m ⟨hx, hxm⟩⟩
      · have hdiff_sub : (⋃ m, U m) \ A ⊆ ⋃ m, (U m \ Am m) := by
          rintro x ⟨hxU, hxnotA⟩
          obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxU
          exact Set.mem_iUnion.mpr ⟨m, hxm, fun h => hxnotA h.1⟩
        have hgeo : TINT_DEF_00016_extSeries (fun m => ofReal (ε * (1 / 2 : ℝ) ^ (m + 2))) =
            ofReal (ε / 2) := by
          have hhas : HasSum (fun m : ℕ => ε * (1 / 2 : ℝ) ^ (m + 2)) (ε / 2) := by
            have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)
            have hv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
            rw [hv] at h0
            have h1 := h0.mul_left (ε / 4)
            have h2 : (ε / 4) * 2 = ε / 2 := by ring
            rw [h2] at h1
            refine h1.congr_fun fun m => ?_
            rw [pow_succ, pow_succ]; ring
          rw [extSeries_ofReal_eq_tsum (fun m => by positivity) hhas.summable, hhas.tsum_eq]
        calc TINT_PRO_00027_lebesgueOuter n ((⋃ m, U m) \ A)
            ≤ TINT_PRO_00027_lebesgueOuter n (⋃ m, (U m \ Am m)) :=
                (TINT_PRO_00027_lebesgueOuter n).mono hdiff_sub
          _ ≤ TINT_DEF_00016_extSeries (fun m => TINT_PRO_00027_lebesgueOuter n (U m \ Am m)) :=
                (TINT_PRO_00027_lebesgueOuter n).iUnion_le _
          _ ≤ TINT_DEF_00016_extSeries (fun m => ofReal (ε * (1 / 2 : ℝ) ^ (m + 2))) :=
                TINT_THM_00022_mono hU_lt
          _ = ofReal (ε / 2) := hgeo
          _ < ofReal ε := by
                rw [ofReal_of_nonneg (by linarith), ofReal_of_nonneg (le_of_lt hε)]
                show ε / 2 < ε; linarith
    have h2_to_3 :
        (∀ ε : ℝ, 0 < ε → ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧ A ⊆ U ∧
          TINT_PRO_00027_lebesgueOuter n (U \ A) < ofReal ε) →
        ∃ G : Set (Fin n → ℝ), TINT_DEF_00019_IsGDelta G ∧ A ⊆ G ∧
          TINT_PRO_00027_lebesgueOuter n (G \ A) = 0 := by
      intro h2
      have hex : ∀ k : ℕ, ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧ A ⊆ U ∧
          TINT_PRO_00027_lebesgueOuter n (U \ A) < ofReal (1 / ((k : ℝ) + 1)) :=
        fun k => h2 (1 / ((k : ℝ) + 1)) (by positivity)
      classical
      let U : ℕ → Set (Fin n → ℝ) := fun k => (hex k).choose
      have hU_open : ∀ k, TINT_DEF_00018_IsOpenN (U k) := fun k => (hex k).choose_spec.1
      have hU_sub : ∀ k, A ⊆ U k := fun k => (hex k).choose_spec.2.1
      have hU_lt : ∀ k, TINT_PRO_00027_lebesgueOuter n (U k \ A) <
          ofReal (1 / ((k : ℝ) + 1)) := fun k => (hex k).choose_spec.2.2
      refine ⟨⋂ k, U k, ⟨U, hU_open, rfl⟩, Set.subset_iInter hU_sub, ?_⟩
      refine le_antisymm ?_ (zero_le _)
      have hfin : TINT_PRO_00027_lebesgueOuter n ((⋂ k, U k) \ A) < posInf := by
        have hsub : (⋂ k, U k) \ A ⊆ U 0 \ A := Set.sdiff_subset_sdiff_left (Set.iInter_subset U 0)
        exact lt_of_le_of_lt ((TINT_PRO_00027_lebesgueOuter n).mono hsub)
          (lt_trans (hU_lt 0) (finite_lt_posInf _ _))
      obtain ⟨r, hr, hrEq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
      rw [hrEq, zero_def]
      show r ≤ 0
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hsub : (⋂ j, U j) \ A ⊆ U k \ A := Set.sdiff_subset_sdiff_left (Set.iInter_subset U k)
      have hle := lt_of_le_of_lt ((TINT_PRO_00027_lebesgueOuter n).mono hsub) (hU_lt k)
      rw [hrEq, ofReal_of_nonneg (by positivity)] at hle
      have hrk : r < 1 / ((k : ℝ) + 1) := hle
      linarith
    have h3_to_1 :
        (∃ G : Set (Fin n → ℝ), TINT_DEF_00019_IsGDelta G ∧ A ⊆ G ∧
          TINT_PRO_00027_lebesgueOuter n (G \ A) = 0) →
        A ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
      rintro ⟨G, hG, hAG, hnull⟩
      have hG_meas : G ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
        TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_gDelta_mem_borel hG)
      have hN_meas : G \ A ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
        (TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter n)).1 _ hnull
      have hEq : A = G \ (G \ A) := by
        ext x; simp only [Set.mem_sdiff, not_and, not_not]
        exact ⟨fun hx => ⟨hAG hx, fun _ => hx⟩, fun ⟨h1, h2⟩ => h2 h1⟩
      rw [hEq]
      exact (TINT_DEF_00022_lebesgueSigma n).sdiff_mem hG_meas hN_meas
    exact ⟨⟨h1_to_2, fun h2 => h3_to_1 (h2_to_3 h2)⟩, ⟨fun h1 => h2_to_3 (h1_to_2 h1), h3_to_1⟩⟩
  have h12 := (h123 E).1
  have h13 := (h123 E).2
  have h12c := (h123 Eᶜ).1
  have h13c := (h123 Eᶜ).2
  have hcompl_iff : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
      Eᶜ ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    ⟨(TINT_DEF_00022_lebesgueSigma n).compl_mem, fun h => by
      simpa using (TINT_DEF_00022_lebesgueSigma n).compl_mem h⟩
  have h14 : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
      ∀ ε : ℝ, 0 < ε → ∃ F : Set (Fin n → ℝ), TINT_DEF_00018_IsClosedN F ∧ F ⊆ E ∧
        TINT_PRO_00027_lebesgueOuter n (E \ F) < ofReal ε := by
    rw [hcompl_iff, h12c]
    constructor
    · intro h ε hε
      obtain ⟨U, hUopen, hEcU, hlt⟩ := h ε hε
      have hcl : TINT_DEF_00018_IsClosedN Uᶜ := by
        unfold TINT_DEF_00018_IsClosedN; simpa using hUopen
      have hsub : Uᶜ ⊆ E := fun x hx => by by_contra hnot; exact hx (hEcU hnot)
      have hdiff : E \ Uᶜ = U \ Eᶜ := by ext x; simp [and_comm]
      exact ⟨Uᶜ, hcl, hsub, hdiff ▸ hlt⟩
    · intro h ε hε
      obtain ⟨F, hFcl, hFE, hlt⟩ := h ε hε
      have hsub : Eᶜ ⊆ Fᶜ := fun x hx hF => hx (hFE hF)
      have hdiff : Fᶜ \ Eᶜ = E \ F := by ext x; simp [and_comm]
      exact ⟨Fᶜ, hFcl, hsub, hdiff ▸ hlt⟩
  have h15 : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ↔
      ∃ F : Set (Fin n → ℝ), TINT_DEF_00019_IsFSigma F ∧ F ⊆ E ∧
        TINT_PRO_00027_lebesgueOuter n (E \ F) = 0 := by
    rw [hcompl_iff, h13c]
    constructor
    · rintro ⟨G, ⟨U, hUopen, rfl⟩, hEcG, hnull⟩
      have hCcl : ∀ k, TINT_DEF_00018_IsClosedN (U k)ᶜ := fun k => by
        unfold TINT_DEF_00018_IsClosedN; simpa using hUopen k
      have hEq : (⋂ k, U k)ᶜ = ⋃ k, (U k)ᶜ := Set.compl_iInter U
      have hsub : (⋃ k, (U k)ᶜ) ⊆ E := by
        rw [← hEq]; intro x hx; by_contra hnot; exact hx (hEcG hnot)
      have hdiff : E \ (⋃ k, (U k)ᶜ) = (⋂ k, U k) \ Eᶜ := by
        rw [← hEq]; ext x; simp [and_comm]
      exact ⟨⋃ k, (U k)ᶜ, ⟨fun k => (U k)ᶜ, hCcl, rfl⟩, hsub, hdiff ▸ hnull⟩
    · rintro ⟨F, ⟨C, hCcl, rfl⟩, hFE, hnull⟩
      have hEq : (⋃ k, C k)ᶜ = ⋂ k, (C k)ᶜ := Set.compl_iUnion C
      have hsub : Eᶜ ⊆ ⋂ k, (C k)ᶜ := by
        rw [← hEq]; intro x hx hF; exact hx (hFE hF)
      have hdiff : (⋂ k, (C k)ᶜ) \ Eᶜ = E \ (⋃ k, C k) := by
        rw [← hEq]; ext x; simp [and_comm]
      exact ⟨⋂ k, (C k)ᶜ, ⟨fun k => (C k)ᶜ, hCcl, rfl⟩, hsub, hdiff ▸ hnull⟩
  exact ⟨h12, h13, h14, h15⟩

/-- `TINT-THM-00026` (Parte 2, `choice-use: AC_omega`): Regularidad exterior por abiertos
y regularidad interior por compactos para todo `E ∈ ℒ(ℝⁿ)` (finito o infinito). -/
theorem TINT_THM_00026_outer_inner_regularity {n : ℕ} {E : Set (Fin n → ℝ)}
    (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) :
    TINT_DEF_00022_lebesgueMeasure n E =
      TINT_PRO_00023_nnInf { s | ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧
        E ⊆ U ∧ s = TINT_DEF_00022_lebesgueMeasure n U } ∧
    TINT_DEF_00022_lebesgueMeasure n E =
      TINT_PRO_00023_nnSup { s | ∃ K : Set (Fin n → ℝ), TINT_DEF_00018_IsCompactN K ∧
        K ⊆ E ∧ s = TINT_DEF_00022_lebesgueMeasure n K } := by
  let Q : ℕ → Set (Fin n → ℝ) := fun m =>
    TINT_DEF_00018_closedBox (fun _ => -((m : ℝ) + 1)) (fun _ => (m : ℝ) + 1)
  have hQ_closed : ∀ m, TINT_DEF_00018_IsClosedN (Q m) := fun _ => isClosedN_closedBox _ _
  have hQ_meas : ∀ m, Q m ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun m =>
    TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (hQ_closed m))
  have hQ_fin : ∀ m, TINT_DEF_00022_lebesgueMeasure n (Q m) < posInf := fun m => by
    change TINT_PRO_00027_lebesgueOuter n (Q m) < posInf
    rw [TINT_THM_00025_box_vol.1 _ _ (fun _ => by linarith)]
    exact finite_lt_posInf _ _
  have hQ_mono : Monotone Q := by
    intro m₁ m₂ hm x hx i
    have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hQ_cov : (⋃ m, Q m) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q, TINT_DEF_00018_closedBox, Set.mem_setOf_eq]
    by_cases hn : n = 0
    · subst hn; exact ⟨0, fun i => Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let M := Finset.univ.sup' hne (fun i : Fin n => |x i|)
      obtain ⟨m, hm⟩ := exists_nat_gt M
      refine ⟨m, fun i => ?_⟩
      have hi : |x i| ≤ M := Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)
      exact abs_le.mp (by linarith)
  -- Parte A: regularidad exterior por abiertos
  have houter : TINT_DEF_00022_lebesgueMeasure n E =
      TINT_PRO_00023_nnInf { s | ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧
        E ⊆ U ∧ s = TINT_DEF_00022_lebesgueMeasure n U } := by
    refine le_antisymm ?_ ?_
    · refine le_nnInf ?_
      rintro _ ⟨U, _, hEU, rfl⟩
      exact (TINT_PRO_00027_lebesgueOuter n).mono hEU
    · by_cases hinf : TINT_DEF_00022_lebesgueMeasure n E = posInf
      · rw [hinf]; exact le_posInf _
      · obtain ⟨r, hr, hrEq⟩ :=
          (lt_posInf_iff_exists_finite _).mp (ne_posInf_iff_lt_posInf.mp hinf)
        have hle_eps : ∀ ε : ℝ, 0 < ε →
            TINT_PRO_00023_nnInf { s | ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧
              E ⊆ U ∧ s = TINT_DEF_00022_lebesgueMeasure n U } ≤ ofReal (r + ε) := by
          intro ε hε
          obtain ⟨U, hUopen, hEU, hlt⟩ :=
            (TINT_THM_00026_regularity_characterization E).1.mp hE ε hε
          have hU_meas := TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel hUopen)
          have hsplit := (TINT_PRO_00026_mono_and_sdiff (TINT_DEF_00022_lebesgueMeasure n) hE hU_meas hEU).1
          calc TINT_PRO_00023_nnInf { s | ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧
                E ⊆ U ∧ s = TINT_DEF_00022_lebesgueMeasure n U }
              ≤ TINT_DEF_00022_lebesgueMeasure n U := nnInf_le ⟨U, hUopen, hEU, rfl⟩
            _ = TINT_DEF_00022_lebesgueMeasure n E + TINT_DEF_00022_lebesgueMeasure n (U \ E) :=
                  hsplit
            _ ≤ finite r hr + ofReal ε := by
                  rw [hrEq]
                  exact add_le_add' (le_refl _) (le_of_lt hlt)
            _ = ofReal (r + ε) := by
                  rw [ofReal_of_nonneg (le_of_lt hε), ofReal_of_nonneg (by linarith)]; rfl
        have hfinI : TINT_PRO_00023_nnInf { s | ∃ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U ∧
            E ⊆ U ∧ s = TINT_DEF_00022_lebesgueMeasure n U } < posInf :=
          lt_of_le_of_lt (hle_eps 1 zero_lt_one) (finite_lt_posInf _ _)
        obtain ⟨Ival, hIval, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hfinI
        rw [hIeq, hrEq]
        show Ival ≤ r
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have h1 := hle_eps ε hε
        rw [hIeq, ofReal_of_nonneg (by linarith)] at h1
        exact h1
  -- Parte B: regularidad interior por compactos (primero para cualquier `A ∈ ℒ` con `λ_n(A) < +∞`)
  have hinner_fin : ∀ (A : Set (Fin n → ℝ)),
      A ∈ (TINT_DEF_00022_lebesgueSigma n).sets →
      TINT_DEF_00022_lebesgueMeasure n A < posInf →
      ∀ ε : ℝ, 0 < ε → ∃ K : Set (Fin n → ℝ), TINT_DEF_00018_IsCompactN K ∧ K ⊆ A ∧
        TINT_DEF_00022_lebesgueMeasure n A ≤ TINT_DEF_00022_lebesgueMeasure n K + ofReal ε := by
    intro A hA hAfin ε hε
    obtain ⟨r, hr, hrEq⟩ := (lt_posInf_iff_exists_finite _).mp hAfin
    obtain ⟨F, hFcl, hFA, hFlt⟩ :=
      (TINT_THM_00026_regularity_characterization A).2.2.1.mp hA (ε / 2) (half_pos hε)
    have hF_meas : F ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel hFcl)
    have hF_split := (TINT_PRO_00026_mono_and_sdiff (TINT_DEF_00022_lebesgueMeasure n) hF_meas hA hFA).1
    have hF_fin : TINT_DEF_00022_lebesgueMeasure n F < posInf :=
      lt_of_le_of_lt ((TINT_PRO_00027_lebesgueOuter n).mono hFA) hAfin
    obtain ⟨rF, hrF, hrFeq⟩ := (lt_posInf_iff_exists_finite _).mp hF_fin
    have hdiff_fin : TINT_DEF_00022_lebesgueMeasure n (A \ F) < posInf :=
      lt_trans hFlt (finite_lt_posInf _ _)
    obtain ⟨d, hd, hdEq⟩ := (lt_posInf_iff_exists_finite _).mp hdiff_fin
    have hd_lt : d < ε / 2 := by
      change TINT_DEF_00022_lebesgueMeasure n (A \ F) < ofReal (ε / 2) at hFlt
      rw [hdEq, ofReal_of_nonneg (by linarith)] at hFlt
      exact hFlt
    have hr_eq : rF + d = r := by
      rw [hrFeq, hdEq, hrEq, finite_add_finite] at hF_split
      exact (finite.inj hF_split).symm
    let K : ℕ → Set (Fin n → ℝ) := fun m => F ∩ Q m
    have hK_comp : ∀ m, TINT_DEF_00018_IsCompactN (K m) := fun m => by
      rw [TINT_THM_00023_heine_borel]
      have hclK : TINT_DEF_00018_IsClosedN (K m) := by
        show TINT_DEF_00018_IsOpenN (F ∩ Q m)ᶜ
        rw [Set.compl_inter]
        rintro x (hx | hx)
        · obtain ⟨r', hr', hsub⟩ := hFcl x hx
          exact ⟨r', hr', hsub.trans Set.subset_union_left⟩
        · obtain ⟨r', hr', hsub⟩ := hQ_closed m x hx
          exact ⟨r', hr', hsub.trans Set.subset_union_right⟩
      refine ⟨hclK, (m : ℝ) + 1, by positivity, fun x hx i => ?_⟩
      exact abs_le.mpr (hx.2 i)
    have hK_meas : ∀ m, K m ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun m =>
      (TINT_DEF_00022_lebesgueSigma n).inter_mem hF_meas (hQ_meas m)
    have hK_mono : Monotone K := fun m₁ m₂ hm x hx => ⟨hx.1, hQ_mono hm hx.2⟩
    have hK_union : (⋃ m, K m) = F := by
      ext x
      simp only [Set.mem_iUnion, K, Set.mem_inter_iff]
      constructor
      · rintro ⟨_, hxF, _⟩; exact hxF
      · intro hxF
        have hxQ : x ∈ ⋃ m, Q m := by rw [hQ_cov]; trivial
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxQ
        exact ⟨m, hxF, hxm⟩
    have hcont := TINT_PRO_00026_continuity_from_below (TINT_DEF_00022_lebesgueMeasure n) K hK_meas hK_mono
    rw [hK_union, hrFeq] at hcont
    by_cases hsmall : r ≤ ε
    · refine ⟨∅, ?_, Set.empty_subset _, ?_⟩
      · rw [TINT_THM_00023_heine_borel]
        have hcl0 : TINT_DEF_00018_IsClosedN (∅ : Set (Fin n → ℝ)) := by
          show TINT_DEF_00018_IsOpenN (∅ : Set (Fin n → ℝ))ᶜ
          rw [Set.compl_empty]
          exact isOpenN_univ n
        exact ⟨hcl0, 1, zero_lt_one, fun _ h => False.elim h⟩
      · rw [(TINT_DEF_00022_lebesgueMeasure n).empty, zero_add, hrEq, ofReal_of_nonneg (le_of_lt hε)]
        exact hsmall
    · push Not at hsmall
      have hlt_sup : finite (r - ε) (by linarith) <
          TINT_PRO_00023_nnSup (Set.range fun m => TINT_DEF_00022_lebesgueMeasure n (K m)) := by
        rw [← hcont]
        show r - ε < rF
        linarith
      obtain ⟨_, ⟨m₀, rfl⟩, hm₀⟩ := exists_lt_of_lt_nnSup hlt_sup
      refine ⟨K m₀, hK_comp m₀, Set.inter_subset_left.trans hFA, ?_⟩
      have hKm_fin : TINT_DEF_00022_lebesgueMeasure n (K m₀) < posInf :=
        lt_of_le_of_lt ((TINT_PRO_00027_lebesgueOuter n).mono (Set.inter_subset_left.trans hFA)) hAfin
      obtain ⟨v, hv, hvEq⟩ := (lt_posInf_iff_exists_finite _).mp hKm_fin
      rw [hrEq, hvEq, ofReal_of_nonneg (le_of_lt hε), finite_add_finite]
      dsimp only at hm₀
      rw [hvEq] at hm₀
      have hv_gt : r - ε < v := hm₀
      show r ≤ v + ε
      linarith
  have hinner : TINT_DEF_00022_lebesgueMeasure n E =
      TINT_PRO_00023_nnSup { s | ∃ K : Set (Fin n → ℝ), TINT_DEF_00018_IsCompactN K ∧
        K ⊆ E ∧ s = TINT_DEF_00022_lebesgueMeasure n K } := by
    refine le_antisymm ?_ ?_
    · by_cases hinf : TINT_DEF_00022_lebesgueMeasure n E = posInf
      · -- Caso infinito: `E_m := E ∩ Q_m` crece a `E` con `λ_n(E_m) → +∞`
        let Em : ℕ → Set (Fin n → ℝ) := fun m => E ∩ Q m
        have hEm_meas : ∀ m, Em m ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun m =>
          (TINT_DEF_00022_lebesgueSigma n).inter_mem hE (hQ_meas m)
        have hEm_mono : Monotone Em := fun m₁ m₂ hm x hx => ⟨hx.1, hQ_mono hm hx.2⟩
        have hEm_union : (⋃ m, Em m) = E := by
          ext x; simp only [Set.mem_iUnion, Em, Set.mem_inter_iff]
          exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => by
            have : x ∈ ⋃ m, Q m := by rw [hQ_cov]; trivial
            obtain ⟨m, hm⟩ := Set.mem_iUnion.mp this; exact ⟨m, hx, hm⟩⟩
        have hcont := TINT_PRO_00026_continuity_from_below (TINT_DEF_00022_lebesgueMeasure n) Em hEm_meas hEm_mono
        rw [hEm_union, hinf] at hcont
        rw [hinf]
        by_contra hlt
        have hS_lt : TINT_PRO_00023_nnSup { s | ∃ K : Set (Fin n → ℝ), TINT_DEF_00018_IsCompactN K ∧
            K ⊆ E ∧ s = TINT_DEF_00022_lebesgueMeasure n K } < posInf := lt_of_not_ge hlt
        obtain ⟨M, hM, hMeq⟩ := (lt_posInf_iff_exists_finite _).mp hS_lt
        have hlt_inf : finite (M + 2) (by linarith) <
            TINT_PRO_00023_nnSup (Set.range fun m => TINT_DEF_00022_lebesgueMeasure n (Em m)) := by
          rw [← hcont]; exact finite_lt_posInf _ _
        obtain ⟨_, ⟨m₀, rfl⟩, hm₀⟩ := exists_lt_of_lt_nnSup hlt_inf
        have hEm₀_fin : TINT_DEF_00022_lebesgueMeasure n (Em m₀) < posInf :=
          lt_of_le_of_lt ((TINT_PRO_00027_lebesgueOuter n).mono Set.inter_subset_right) (hQ_fin m₀)
        obtain ⟨K, hKcomp, hKEm, hKle⟩ := hinner_fin (Em m₀) (hEm_meas m₀) hEm₀_fin 1 zero_lt_one
        have hKS : TINT_DEF_00022_lebesgueMeasure n K ≤ finite M hM := by
          rw [← hMeq]
          exact le_nnSup ⟨K, hKcomp, hKEm.trans Set.inter_subset_left, rfl⟩
        have hcomb : finite (M + 2) (by linarith) < finite M hM + ofReal 1 :=
          lt_of_lt_of_le hm₀ (le_trans hKle (add_le_add' hKS (le_refl _)))
        rw [ofReal_of_nonneg zero_le_one, finite_add_finite] at hcomb
        have hcontra : M + 2 < M + 1 := hcomb
        linarith
      · obtain ⟨r, hr, hrEq⟩ :=
          (lt_posInf_iff_exists_finite _).mp (ne_posInf_iff_lt_posInf.mp hinf)
        have hS_le : TINT_PRO_00023_nnSup { s | ∃ K : Set (Fin n → ℝ), TINT_DEF_00018_IsCompactN K ∧
            K ⊆ E ∧ s = TINT_DEF_00022_lebesgueMeasure n K } ≤ finite r hr := by
          rw [← hrEq]
          refine nnSup_le ?_
          rintro _ ⟨K, _, hKE, rfl⟩
          exact (TINT_PRO_00027_lebesgueOuter n).mono hKE
        obtain ⟨Sval, hSval, hSeq⟩ :=
          (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hS_le (finite_lt_posInf _ _))
        rw [hrEq, hSeq]
        show r ≤ Sval
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨K, hKcomp, hKE, hKle⟩ := hinner_fin E hE (ne_posInf_iff_lt_posInf.mp hinf) ε hε
        have hKS : TINT_DEF_00022_lebesgueMeasure n K ≤ finite Sval hSval := by
          rw [← hSeq]; exact le_nnSup ⟨K, hKcomp, hKE, rfl⟩
        have h1 := le_trans hKle (add_le_add' hKS (le_refl _))
        rw [hrEq, ofReal_of_nonneg (le_of_lt hε), finite_add_finite] at h1
        exact h1
    · refine nnSup_le ?_
      rintro _ ⟨K, _, hKE, rfl⟩
      exact (TINT_PRO_00027_lebesgueOuter n).mono hKE
  exact ⟨houter, hinner⟩

/-! ### `TINT-THM-00027` (§5.7.1, `choice-use: AC`): Teorema de Vitali (1905) -/

/-- Relación de equivalencia de Vitali sobre `[0, 1]`: `x ~ y ↔ x - y ∈ ℚ`. -/
private def vitaliRel (x y : Set.Icc (0 : ℝ) 1) : Prop :=
  ∃ q : ℚ, x.val - y.val = (q : ℝ)

private lemma vitaliRel_equiv : Equivalence vitaliRel where
  refl x := ⟨0, by simp⟩
  symm := by rintro x y ⟨q, hq⟩; exact ⟨-q, by push_cast; linarith⟩
  trans := by
    rintro x y z ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    exact ⟨q₁ + q₂, by push_cast; linarith⟩

private def vitaliSetoid : Setoid (Set.Icc (0 : ℝ) 1) :=
  ⟨vitaliRel, vitaliRel_equiv⟩

/-- `TINT-THM-00027` (`choice-use: AC`): Conjunto de Vitali `V ⊆ [0, 1]` construido
seleccionando exactamente un representante de cada clase de `[0, 1] / ~` mediante
elección plena (`Quotient.out`). -/
noncomputable def TINT_THM_00027_vitaliSet : Set ℝ :=
  Set.range (fun c : Quotient vitaliSetoid => (Quotient.out c).val)

private lemma vitaliSet_subset_Icc : TINT_THM_00027_vitaliSet ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro _ ⟨c, rfl⟩
  exact (Quotient.out c).property

private lemma vitaliSet_unique_rep {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ TINT_THM_00027_vitaliSet)
    (hv₂ : v₂ ∈ TINT_THM_00027_vitaliSet) (hdiff : ∃ q : ℚ, v₁ - v₂ = (q : ℝ)) :
    v₁ = v₂ := by
  obtain ⟨c₁, rfl⟩ := hv₁
  obtain ⟨c₂, rfl⟩ := hv₂
  have heq : c₁ = c₂ := by
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    exact Quotient.sound hdiff
  rw [heq]

private lemma vitaliSet_exists_rep {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v ∈ TINT_THM_00027_vitaliSet, ∃ q : ℚ, x - v = (q : ℝ) := by
  let c : Quotient vitaliSetoid := Quotient.mk vitaliSetoid ⟨x, hx⟩
  refine ⟨(Quotient.out c).val, ⟨c, rfl⟩, ?_⟩
  have hrel : vitaliRel ⟨x, hx⟩ (Quotient.out c) :=
    Quotient.exact (Quotient.out_eq c).symm
  exact hrel

/-- Enumeración inyectiva `r : ℕ → ℝ` de `ℚ ∩ [-1, 1]` usando sobreyección canónica de `ℕ` en `ℚ`
y selección por buen orden (recursión fuerte), fiel a §5.7.1 de `TINT-C05`. -/
private lemma exists_rat_Icc_enum :
    ∃ r : ℕ → ℝ, Function.Injective r ∧
      (∀ k : ℕ, r k ∈ Set.Icc (-1 : ℝ) 1 ∧ ∃ q : ℚ, r k = (q : ℝ)) ∧
      (∀ q : ℚ, (q : ℝ) ∈ Set.Icc (-1 : ℝ) 1 → ∃ k : ℕ, r k = (q : ℝ)) := by
  classical
  have hsurj : ∃ ψ : ℕ → ℚ, Function.Surjective ψ := by
    have hne : Nonempty ℚ := ⟨0⟩
    exact exists_surjective_nat ℚ
  obtain ⟨ψ, hψ⟩ := hsurj
  -- Auxiliar: para todo conjunto finito `S ⊂ ℚ`, siempre hay `m > bound` con `ψ m ∈ [-1, 1] \ S`
  have hex_fresh : ∀ (bound : ℕ) (S : Finset ℚ),
      ∃ m : ℕ, bound < m ∧ ((ψ m : ℝ) ∈ Set.Icc (-1 : ℝ) 1) ∧ ψ m ∉ S := by
    intro bound S
    -- Los racionales `1 / (k + 1)` (`k ≥ 1`) son infinitos en `[-1, 1]`
    let T : Finset ℚ := S ∪ (Finset.range (bound + 1)).image ψ
    -- Existe `k : ℕ` tal que `(1 / ((k : ℚ) + 1)) ∉ T`
    have hex_q : ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ q ∉ T := by
      let f : ℕ → ℚ := fun k => 1 / ((k : ℚ) + 1)
      have hf_inj : Function.Injective f := by
        intro a b hab
        dsimp only [f] at hab
        have ha : (a : ℚ) + 1 ≠ 0 := by positivity
        have hb : (b : ℚ) + 1 ≠ 0 := by positivity
        have h1 : (a : ℚ) + 1 = (b : ℚ) + 1 := by
          have := congrArg (fun z : ℚ => z⁻¹) hab
          simpa [one_div] using this
        have h2 : (a : ℚ) = (b : ℚ) := by linarith
        exact_mod_cast h2
      have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
      obtain ⟨q, ⟨k, rfl⟩, hqnot⟩ := (hinf.sdiff T.finite_toSet).nonempty
      refine ⟨f k, ?_, hqnot⟩
      dsimp only [f]
      push_cast
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact ⟨by linarith [div_pos zero_lt_one hpos], (div_le_one hpos).mpr hge1⟩
    obtain ⟨q, hqI, hqnotT⟩ := hex_q
    obtain ⟨m, hm⟩ := hψ q
    have hm_gt : bound < m := by
      by_contra hle; push Not at hle
      apply hqnotT
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), hm⟩)
    have hnotS : ψ m ∉ S := fun h => hqnotT (Finset.mem_union_left _ (hm ▸ h))
    exact ⟨m, hm_gt, hm ▸ hqI, hnotS⟩
  -- Definimos por recursión estructural `(idx k, vistos_≤_k)`
  have h0_ex : ∃ m : ℕ, ((ψ m : ℝ) ∈ Set.Icc (-1 : ℝ) 1) := by
    obtain ⟨m, _, hm, _⟩ := hex_fresh 0 ∅
    exact ⟨m, hm⟩
  let idxPair : ℕ → ℕ × Finset ℚ :=
    Nat.rec (let m := Nat.find h0_ex; (m, {ψ m}))
      (fun _ p => let m := Nat.find (hex_fresh p.1 p.2); (m, insert (ψ m) p.2))
  let idx : ℕ → ℕ := fun k => (idxPair k).1
  have hseen : ∀ k : ℕ, (idxPair k).2 = (Finset.range (k + 1)).image (fun j => ψ (idx j)) := by
    intro k
    induction k with
    | zero =>
      simp [idxPair, idx]
    | succ k ih =>
      show insert (ψ (idx (k + 1))) (idxPair k).2 =
        (Finset.range ((k + 1) + 1)).image (fun j => ψ (idx j))
      rw [Finset.range_add_one, Finset.image_insert, ih]
  have hidx_0 : ((ψ (idx 0) : ℝ) ∈ Set.Icc (-1 : ℝ) 1) := Nat.find_spec h0_ex
  have hidx_succ : ∀ k : ℕ,
      idx k < idx (k + 1) ∧
      ((ψ (idx (k + 1)) : ℝ) ∈ Set.Icc (-1 : ℝ) 1) ∧
      ψ (idx (k + 1)) ∉ (idxPair k).2 := fun k =>
    Nat.find_spec (hex_fresh (idxPair k).1 (idxPair k).2)
  have hidx_strictMono : StrictMono idx := strictMono_nat_of_lt_succ fun k => (hidx_succ k).1
  have hidx_ge : ∀ k : ℕ, k ≤ idx k := fun k => hidx_strictMono.id_le k
  let r : ℕ → ℝ := fun k => (ψ (idx k) : ℝ)
  have hr_inj : Function.Injective r := by
    intro a b hab
    have hqeq : ψ (idx a) = ψ (idx b) := Rat.cast_injective hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have hmem : ψ (idx (k + 1)) ∈ (idxPair k).2 := by
        rw [hseen k]
        exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), hqeq⟩
      exact (hidx_succ k).2.2 hmem
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      have hmem : ψ (idx (k + 1)) ∈ (idxPair k).2 := by
        rw [hseen k]
        exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by omega), hqeq.symm⟩
      exact (hidx_succ k).2.2 hmem
  have hr_mem : ∀ k : ℕ, r k ∈ Set.Icc (-1 : ℝ) 1 ∧ ∃ q : ℚ, r k = (q : ℝ) := fun k => by
    refine ⟨?_, ψ (idx k), rfl⟩
    cases k with
    | zero => exact hidx_0
    | succ k => exact (hidx_succ k).2.1
  have hr_surj : ∀ q : ℚ, (q : ℝ) ∈ Set.Icc (-1 : ℝ) 1 → ∃ k : ℕ, r k = (q : ℝ) := by
    intro q hqI
    obtain ⟨m₀, hm₀⟩ := hψ q
    by_contra hnot
    push Not at hnot
    -- Todo `k` cumple `ψ (idx k) ≠ q`
    have hne_q : ∀ k : ℕ, ψ (idx k) ≠ q := fun k hEq => hnot k (by dsimp only [r]; rw [hEq])
    -- Caso 1: `m₀ < idx 0` contradice `Nat.find_min h0_ex`
    by_cases hlt0 : m₀ < idx 0
    · exact Nat.find_min h0_ex hlt0 (hm₀ ▸ hqI)
    · push Not at hlt0
      -- `S := {k ≤ m₀ + 1 | idx k ≤ m₀}` es no vacío (contiene a `0`) y acotado
      let S := (Finset.range (m₀ + 2)).filter (fun k => idx k ≤ m₀)
      have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt0⟩
      let k₀ := S.max' ⟨0, h0S⟩
      have hk₀_le : idx k₀ ≤ m₀ := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
      have hk₀_ne : idx k₀ ≠ m₀ := fun hEq => hne_q k₀ (hEq ▸ hm₀)
      have hk₀_lt : idx k₀ < m₀ := lt_of_le_of_ne hk₀_le hk₀_ne
      have hk₀_lt_next : m₀ < idx (k₀ + 1) := by
        by_contra hge; push Not at hge
        have hk1_range : k₀ + 1 ∈ Finset.range (m₀ + 2) := by
          have := hidx_ge (k₀ + 1)
          exact Finset.mem_range.mpr (by omega)
        have hk1_mem : k₀ + 1 ∈ S := Finset.mem_filter.mpr ⟨hk1_range, hge⟩
        have := Finset.le_max' S (k₀ + 1) hk1_mem
        omega
      have hprev : ψ m₀ ∉ (idxPair k₀).2 := by
        rw [hseen k₀]
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        exact hne_q j (hj.trans hm₀)
      exact Nat.find_min (hex_fresh (idxPair k₀).1 (idxPair k₀).2)
        hk₀_lt_next ⟨hk₀_lt, hm₀ ▸ hqI, hprev⟩
  exact ⟨r, hr_inj, hr_mem, hr_surj⟩

/-- Lema auxiliar en `[0, +∞]`: si `∑_{k=0}^∞ c ≤ 3` para una constante `c`, entonces `c = 0`. -/
private lemma const_eq_zero_of_extSeries_le_three {c : TINT_DEF_00015_NNExtReal}
    (hle : TINT_DEF_00016_extSeries (fun _ : ℕ => c) ≤ ofReal 3) : c = 0 := by
  cases c with
  | posInf =>
    have h0 : posInf ≤ TINT_DEF_00016_extSeries (fun _ : ℕ => posInf) :=
      TINT_DEF_00016_term_le_extSeries (fun _ => posInf) 0
    rw [ofReal_of_nonneg (by norm_num)] at hle
    have hcontra := lt_of_le_of_lt (le_trans h0 hle) (finite_lt_posInf 3 (by norm_num))
    exact False.elim (lt_irrefl _ hcontra)
  | finite x hx =>
    by_contra hne
    have hxpos : 0 < x := lt_of_le_of_ne hx fun h => hne (ext_finite h.symm)
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / x)
    have hsum_le : TINT_DEF_00016_partialSum (fun _ : ℕ => finite x hx) N ≤ ofReal 3 :=
      le_trans (TINT_DEF_00016_partialSum_le_extSeries _ N) hle
    have hps : TINT_DEF_00016_partialSum (fun _ : ℕ => finite x hx) N =
        finite (((N + 1 : ℕ) : ℝ) * x) (by positivity) := by
      unfold TINT_DEF_00016_partialSum
      have hrew : (fun _ : ℕ => finite x hx) = fun _ => ofReal x :=
        funext fun _ => (ofReal_of_nonneg hx).symm
      rw [hrew, sum_finite (Finset.range (N + 1)) (fun _ => x) (fun _ _ => hx)]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact ofReal_of_nonneg (by positivity)
    rw [hps, ofReal_of_nonneg (by norm_num)] at hsum_le
    have hreal : ((N + 1 : ℕ) : ℝ) * x ≤ 3 := hsum_le
    have h1 : 3 < (N : ℝ) * x := by
      have := (div_lt_iff₀ hxpos).mp hN; linarith
    have h2 : (N : ℝ) * x ≤ ((N + 1 : ℕ) : ℝ) * x := by
      push_cast; nlinarith
    linarith

/-- Núcleo de obstrucción de Vitali: para toda medida `μ` sobre una `σ`-álgebra `ℳ` que
contenga `[0, 1]` y `[-1, 2]`, sea invariante por traslaciones (en `ℳ` y `μ`) y cumpla
`μ([0, 1]) = 1`, se tiene `V ∉ ℳ`. -/
private lemma vitali_obstruction {M : TINT_DEF_00017_SigmaAlgebra ℝ}
    (μ : TINT_DEF_00020_Measure M)
    (hIcc : ∀ a b : ℝ, a ≤ b → Set.Icc a b ∈ M.sets)
    (htrans_mem : ∀ E ∈ M.sets, ∀ t : ℝ, (fun x => x + t) '' E ∈ M.sets)
    (htrans_val : ∀ E ∈ M.sets, ∀ t : ℝ, μ ((fun x => x + t) '' E) = μ E)
    (hnorm : μ (Set.Icc (0 : ℝ) 1) = 1) :
    TINT_THM_00027_vitaliSet ∉ M.sets := by
  intro hV
  obtain ⟨r, hr_inj, hr_mem, hr_surj⟩ := exists_rat_Icc_enum
  let Tr : ℕ → Set ℝ := fun k => (fun x => x + r k) '' TINT_THM_00027_vitaliSet
  have hTr_mem : ∀ k, Tr k ∈ M.sets := fun k => htrans_mem _ hV (r k)
  have hTr_disj : Pairwise (Disjoint on Tr) := by
    intro j k hjk
    dsimp only [Function.onFun, Tr]
    rw [Set.disjoint_left]
    rintro z ⟨v₁, hv₁, hz₁⟩ ⟨v₂, hv₂, hz₂⟩
    obtain ⟨qj, hqj⟩ := (hr_mem j).2
    obtain ⟨qk, hqk⟩ := (hr_mem k).2
    have hv_eq : v₁ = v₂ := vitaliSet_unique_rep hv₁ hv₂ ⟨qk - qj, by push_cast; linarith⟩
    subst hv_eq
    have hr_eq : r j = r k := by linarith
    exact hjk (hr_inj hr_eq)
  have hcov_low : Set.Icc (0 : ℝ) 1 ⊆ ⋃ k, Tr k := by
    intro x hx
    obtain ⟨v, hv, q, hq⟩ := vitaliSet_exists_rep hx
    have hvI := vitaliSet_subset_Icc hv
    have hqI : (q : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1, hvI.2], by linarith [hx.2, hvI.1]⟩
    obtain ⟨k, hk⟩ := hr_surj q hqI
    exact Set.mem_iUnion.mpr ⟨k, v, hv, by linarith⟩
  have hcov_high : (⋃ k, Tr k) ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro z hz
    obtain ⟨k, v, hv, rfl⟩ := Set.mem_iUnion.mp hz
    have hvI := vitaliSet_subset_Icc hv
    have hrI := (hr_mem k).1
    exact ⟨by linarith [hvI.1, hrI.1], by linarith [hvI.2, hrI.2]⟩
  -- `μ([-1, 2]) ≤ 3` usando `[-1, 2] = [-1, 0] ∪ [0, 1] ∪ [1, 2]`
  have hI_le_3 : μ (Set.Icc (-1 : ℝ) 2) ≤ ofReal 3 := by
    have hEq : Set.Icc (-1 : ℝ) 2 =
        Set.Icc (-1 : ℝ) 0 ∪ (Set.Icc (0 : ℝ) 1 ∪ Set.Icc (1 : ℝ) 2) := by
      ext x; simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hx0 : x ≤ 0
        · exact Or.inl ⟨h1, hx0⟩
        · by_cases hx1 : x ≤ 1
          · exact Or.inr (Or.inl ⟨by linarith, hx1⟩)
          · exact Or.inr (Or.inr ⟨by linarith, h2⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    have hshift_m1 : Set.Icc (-1 : ℝ) 0 = (fun x => x + (-1 : ℝ)) '' Set.Icc (0 : ℝ) 1 := by
      ext y; simp only [Set.mem_Icc, Set.mem_image]
      exact ⟨fun ⟨h1, h2⟩ => ⟨y + 1, ⟨by linarith, by linarith⟩, by ring⟩,
             fun ⟨x, ⟨h1, h2⟩, hEq⟩ => ⟨by linarith, by linarith⟩⟩
    have hshift_p1 : Set.Icc (1 : ℝ) 2 = (fun x => x + (1 : ℝ)) '' Set.Icc (0 : ℝ) 1 := by
      ext y; simp only [Set.mem_Icc, Set.mem_image]
      exact ⟨fun ⟨h1, h2⟩ => ⟨y - 1, ⟨by linarith, by linarith⟩, by ring⟩,
             fun ⟨x, ⟨h1, h2⟩, hEq⟩ => ⟨by linarith, by linarith⟩⟩
    have hm1 : μ (Set.Icc (-1 : ℝ) 0) = 1 := by
      rw [hshift_m1, htrans_val _ (hIcc 0 1 zero_le_one) (-1), hnorm]
    have hp1 : μ (Set.Icc (1 : ℝ) 2) = 1 := by
      rw [hshift_p1, htrans_val _ (hIcc 0 1 zero_le_one) 1, hnorm]
    have hsub1 := TINT_PRO_00026_countable_subadditivity μ
      (fun k => if k = 0 then Set.Icc (-1 : ℝ) 0 else if k = 1 then Set.Icc (0 : ℝ) 1
                else if k = 2 then Set.Icc (1 : ℝ) 2 else ∅)
      (fun k => by split_ifs <;> first | exact hIcc _ _ (by norm_num) | exact M.empty_mem)
    have hU3 : (⋃ k : ℕ, if k = 0 then Set.Icc (-1 : ℝ) 0 else if k = 1 then Set.Icc (0 : ℝ) 1
                else if k = 2 then Set.Icc (1 : ℝ) 2 else ∅) = Set.Icc (-1 : ℝ) 2 := by
      rw [hEq]; ext x; simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨k, hk⟩
        by_cases h0 : k = 0
        · subst h0; exact Or.inl hk
        · by_cases h1 : k = 1
          · subst h1; exact Or.inr (Or.inl hk)
          · by_cases h2 : k = 2
            · subst h2; exact Or.inr (Or.inr hk)
            · simp [h0, h1, h2] at hk
      · rintro (h | h | h)
        · exact ⟨0, by simpa⟩
        · exact ⟨1, by simpa⟩
        · exact ⟨2, by simpa⟩
    rw [hU3] at hsub1
    rw [extSeries_eq_finset_sum_of_vanish (m := 3) (fun k hk => by
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      have h2 : k ≠ 2 := by omega
      simp [h0, h1, h2, μ.empty])] at hsub1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsub1
    simp only [↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, hm1, hnorm, hp1] at hsub1
    have h3 : (1 : TINT_DEF_00015_NNExtReal) + 1 + 1 = ofReal 3 := by
      rw [ofReal_of_nonneg (by norm_num)]
      exact ext_finite (by norm_num)
    rwa [h3] at hsub1
  -- Cadena de desigualdades `1 ≤ ∑_{k=0}^∞ μ(V) ≤ 3`
  have hU_mem : (⋃ k, Tr k) ∈ M.sets := M.iUnion_mem Tr hTr_mem
  have hge1 : (1 : TINT_DEF_00015_NNExtReal) ≤ μ (⋃ k, Tr k) := by
    rw [← hnorm]
    exact (TINT_PRO_00026_mono_and_sdiff μ (hIcc 0 1 zero_le_one) hU_mem hcov_low).2.1
  have hle3 : μ (⋃ k, Tr k) ≤ ofReal 3 :=
    le_trans (TINT_PRO_00026_mono_and_sdiff μ hU_mem (hIcc (-1) 2 (by norm_num)) hcov_high).2.1 hI_le_3
  rw [μ.iUnion_disjoint Tr hTr_mem hTr_disj] at hge1 hle3
  have hconst : (fun k => μ (Tr k)) = fun _ => μ TINT_THM_00027_vitaliSet :=
    funext fun k => htrans_val _ hV (r k)
  rw [hconst] at hge1 hle3
  have hV0 : μ TINT_THM_00027_vitaliSet = 0 := const_eq_zero_of_extSeries_le_three hle3
  rw [hV0, TINT_DEF_00016_extSeries_zero] at hge1
  have hcontra : (1 : ℝ) ≤ 0 := hge1
  linarith

/-- `TINT-THM-00027` (Parte 1, `choice-use: AC`): El conjunto de Vitali `V ⊆ [0, 1]` no es
Lebesgue-medible (`V ∉ ℒ(ℝ)`). -/
theorem TINT_THM_00027_vitali_nonmeasurable :
    TINT_THM_00027_vitaliSet ⊆ Set.Icc (0 : ℝ) 1 ∧
    TINT_THM_00027_vitaliSet ∉ TINT_DEF_00022_lebesgueSigma1D.sets := by
  refine ⟨vitaliSet_subset_Icc, ?_⟩
  refine vitali_obstruction TINT_DEF_00022_lebesgueMeasure1D
    (fun a b hab => (lebesgueMeasure1D_Icc hab).1)
    (fun E hE t => (TINT_PRO_00028_translation_invariance_1D E t).2.1.mp hE)
    (fun E _ t => (TINT_PRO_00028_translation_invariance_1D E t).2.2)
    ?_
  rw [(lebesgueMeasure1D_Icc zero_le_one).2, sub_zero, ofReal_of_nonneg zero_le_one]
  rfl

/-- `TINT-THM-00027` (Parte 2, `choice-use: AC`): Rigidez interna de `V`: todo subconjunto
Lebesgue-medible `A ⊆ V` cumple `λ₁(A) = 0`, mientras que `λ₁*(V) > 0` y el supremo
interior sobre compactos contenidos en `V` es `0`. -/
theorem TINT_THM_00027_vitali_rigidity :
    (∀ A : Set ℝ, A ⊆ TINT_THM_00027_vitaliSet → A ∈ TINT_DEF_00022_lebesgueSigma1D.sets →
      TINT_DEF_00022_lebesgueMeasure1D A = 0) ∧
    (0 < TINT_DEF_00022_lebesgueOuter1D TINT_THM_00027_vitaliSet) ∧
    TINT_PRO_00023_nnSup { s | ∃ K : Set ℝ, IsCompact K ∧ K ⊆ TINT_THM_00027_vitaliSet ∧
      s = TINT_DEF_00022_lebesgueMeasure1D K } = 0 := by
  have hA0 : ∀ A : Set ℝ, A ⊆ TINT_THM_00027_vitaliSet →
      A ∈ TINT_DEF_00022_lebesgueSigma1D.sets →
      TINT_DEF_00022_lebesgueMeasure1D A = 0 := by
    intro A hAV hAmeas
    obtain ⟨r, hr_inj, hr_mem, _⟩ := exists_rat_Icc_enum
    let Tr : ℕ → Set ℝ := fun k => (fun x => x + r k) '' A
    have hTr_mem : ∀ k, Tr k ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun k =>
      (TINT_PRO_00028_translation_invariance_1D A (r k)).2.1.mp hAmeas
    have hTr_disj : Pairwise (Disjoint on Tr) := by
      intro j k hjk
      dsimp only [Function.onFun, Tr]
      rw [Set.disjoint_left]
      rintro z ⟨a₁, ha₁, hz₁⟩ ⟨a₂, ha₂, hz₂⟩
      obtain ⟨qj, hqj⟩ := (hr_mem j).2
      obtain ⟨qk, hqk⟩ := (hr_mem k).2
      have ha_eq : a₁ = a₂ := vitaliSet_unique_rep (hAV ha₁) (hAV ha₂) ⟨qk - qj, by push_cast; linarith⟩
      subst ha_eq
      exact hjk (hr_inj (by linarith))
    have hTr_sub : (⋃ k, Tr k) ⊆ Set.Icc (-1 : ℝ) 2 := by
      intro z hz
      obtain ⟨k, a, ha, rfl⟩ := Set.mem_iUnion.mp hz
      have haI := vitaliSet_subset_Icc (hAV ha)
      have hrI := (hr_mem k).1
      exact ⟨by linarith [haI.1, hrI.1], by linarith [haI.2, hrI.2]⟩
    have hle3 : TINT_DEF_00022_lebesgueMeasure1D (⋃ k, Tr k) ≤ ofReal 3 := by
      calc TINT_DEF_00022_lebesgueMeasure1D (⋃ k, Tr k)
          ≤ TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (-1 : ℝ) 2) :=
              TINT_DEF_00022_lebesgueOuter1D.mono hTr_sub
        _ = ofReal 3 := by
              rw [(lebesgueMeasure1D_Icc (by norm_num : (-1 : ℝ) ≤ 2)).2]
              norm_num
    rw [TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint Tr hTr_mem hTr_disj] at hle3
    have hconst : (fun k => TINT_DEF_00022_lebesgueMeasure1D (Tr k)) =
        fun _ => TINT_DEF_00022_lebesgueMeasure1D A :=
      funext fun k => (TINT_PRO_00028_translation_invariance_1D A (r k)).2.2
    rw [hconst] at hle3
    exact const_eq_zero_of_extSeries_le_three hle3
  have hpos : 0 < TINT_DEF_00022_lebesgueOuter1D TINT_THM_00027_vitaliSet := by
    by_contra hnot
    have h0 : TINT_DEF_00022_lebesgueOuter1D TINT_THM_00027_vitaliSet = 0 :=
      le_antisymm (le_of_not_gt hnot) (zero_le _)
    have hmeas := (TINT_THM_00024_caratheodory TINT_DEF_00022_lebesgueOuter1D).1 _ h0
    exact TINT_THM_00027_vitali_nonmeasurable.2 hmeas
  have hsup0 : TINT_PRO_00023_nnSup { s | ∃ K : Set ℝ, IsCompact K ∧
      K ⊆ TINT_THM_00027_vitaliSet ∧ s = TINT_DEF_00022_lebesgueMeasure1D K } = 0 := by
    refine le_antisymm ?_ (zero_le _)
    refine nnSup_le ?_
    rintro _ ⟨K, hKcomp, hKV, rfl⟩
    have hKcl : IsClosed K := hKcomp.isClosed
    have hKborel : K ∈ TINT_DEF_00019_borelSigmaR.sets := by
      have hco : Kᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
        fun _ hM => hM (Set.mem_setOf_eq.mpr hKcl.isOpen_compl)
      simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco
    have hKmeas : K ∈ TINT_DEF_00022_lebesgueSigma1D.sets := borelR_subset_lebesgue1D hKborel
    rw [hA0 K hKV hKmeas]
  exact ⟨hA0, hpos, hsup0⟩

/-- `TINT-THM-00027` (Parte 3, `choice-use: AC`): Teorema de imposibilidad general — no existe
ninguna medida `σ`-aditiva sobre `𝒫(ℝ)` que sea invariante por traslaciones y normalizada
con `μ([0, 1]) = 1`. -/
theorem TINT_THM_00027_impossibility_universal_measure :
    ¬ ∃ μ : TINT_DEF_00020_Measure (TINT_DEF_00020_powersetSigma ℝ),
      (∀ E : Set ℝ, ∀ t : ℝ, μ ((fun x => x + t) '' E) = μ E) ∧
      μ (Set.Icc (0 : ℝ) 1) = 1 := by
  rintro ⟨μ, htrans, hnorm⟩
  have hnot := vitali_obstruction μ
    (fun _ _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun E _ t => htrans E t)
    hnorm
  exact hnot trivial

end TratadoIntegracion.Chapter5.RegularityVitali
